"""One-shot patcher: apply Brief-3 viewer updates to viewer/index.html.

Kept as a record of the transformation; run once.
"""

import re
from pathlib import Path

path = Path("viewer/index.html")
src = path.read_text(encoding="utf-8")

# 1. parse lean fields
src = src.replace(
    'realizations: r[8] || null, alignLabel: r[9] || "", alignConf: r[10], alignJust: r[11] || ""',
    'realizations: r[8] || null, alignLabel: r[9] || "", alignConf: r[10], alignJust: r[11] || "",'
    ' leanVerified: r[12] || "", leanLemma: r[13] || ""'
)

# 2. concepts-source checks cover both versions
src = src.replace('data.source === "concepts"', 'data.source.startsWith("concepts")')

# 3. version switch next to the concepts button
src = src.replace(
    '<button id="ds-concepts">concepts</button>',
    '<button id="ds-concepts">concepts</button>\n'
    '        <select id="concepts-version" style="display:none">\n'
    '          <option value="concepts">alignment v2</option>\n'
    '          <option value="concepts_v3">alignment v3</option>\n'
    '        </select>'
)

# 4. lean filter fieldset after fs-agreement
m = re.search(r'(<fieldset id="fs-agreement"[^>]*>.*?</fieldset>)', src, re.S)
assert m, "fs-agreement fieldset not found"
lean_block = m.group(1) + (
    '\n    <fieldset id="fs-lean" style="display:none">\n'
    '      <legend>lean_verified</legend>\n'
    '      <select id="lean-filter">\n'
    '        <option value="">(all)</option>\n'
    '        <option value="verified">verified</option>\n'
    '        <option value="failed">failed</option>\n'
    '        <option value="not_formalised">not_formalised</option>\n'
    '        <option value="not_applicable">not_applicable</option>\n'
    '      </select>\n'
    '    </fieldset>'
)
src = src.replace(m.group(1), lean_block)

# 5. lean filter logic in nodePass
src = src.replace(
    'function nodePass(node) { return kindPass(node.kind) && tierPass(node) && groupPass(node); }',
    'function leanPass(node) {\n'
    '  if (!data.source.startsWith("concepts")) return true;\n'
    '  const v = $("lean-filter").value;\n'
    '  return !v || node.leanVerified === v;\n'
    '}\n'
    'function nodePass(node) { return kindPass(node.kind) && tierPass(node) && groupPass(node) && leanPass(node); }'
)

# 6. wire controls in setupFilters
src = src.replace(
    '$("fs-agreement").style.display = data.source.startsWith("concepts") ? "" : "none";',
    '$("fs-agreement").style.display = data.source.startsWith("concepts") ? "" : "none";\n'
    '  $("fs-lean").style.display = data.source.startsWith("concepts") ? "" : "none";\n'
    '  $("concepts-version").style.display = data.source.startsWith("concepts") ? "" : "none";\n'
    '  $("concepts-version").value = data.source;'
)
src = src.replace(
    '$("agree-color").onchange = render;',
    '$("agree-color").onchange = render;\n'
    '  $("lean-filter").onchange = render;\n'
    '  $("concepts-version").onchange = e => loadDataset(e.target.value);'
)

# 7. details panel: lean status + check file link
old_align = '`\\nalignment: ${n.alignLabel || "(mathlib-only concept)"}` +'
new_align = (
    '`\\nalignment: ${n.alignLabel || "(mathlib-only concept)"}` +\n'
    '      (n.leanVerified ? `\\nlean_verified: ${n.leanVerified}` +\n'
    '        (n.leanLemma ? ` via ${n.leanLemma}` : "") +\n'
    '        ((n.leanVerified === "verified" || n.leanVerified === "failed") ?\n'
    '          `\\n  check file: <a href="/lean/alignment_checks/${n.id}.lean" target="_blank">lean/alignment_checks/${n.id}.lean</a>` : "") : "") +'
)
assert old_align in src, "align line not found"
src = src.replace(old_align, new_align)

path.write_text(src, encoding="utf-8", newline="\n")
print("viewer patched")
