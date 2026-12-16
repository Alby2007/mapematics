"""Insert the full dictionary table into findings-8.md after the Part B section."""
import json

rows = [json.loads(l) for l in open('data/predictions_v2/dictionary.jsonl', encoding='utf-8')]

lines = ['', '### The dictionary in full', '',
         '| pair | tier | evidence | ambient change | key substitutions |', '|---|---|---|---|---|']
for r in rows:
    ev = r.get('evidence') or {}
    evstr = f"{ev.get('channel', '?')} score {ev.get('best_score', '?')}" if ev else '—'
    amb = f"{r['ambient'][0]} → {r['ambient'][1]}" if len(r.get('ambient', [])) == 2 else '—'
    subs = '; '.join((s[0] + '→' + s[1]) if isinstance(s, list) else s for s in r.get('substitutions', [])[:4])
    if len(subs) > 90:
        subs = subs[:87] + '…'
    lines.append(f"| `{r['pair_id']}` | {r['tier']} | {evstr} | {amb} | {subs} |")
lines.append('')
lines.append('Full substitution lists, notes, and tier-2 justifications: '
             '`data/predictions_v2/dictionary.jsonl` and '
             '`extract/predictions_v2/translation_maps.py`.')
lines.append('')
table = '\n'.join(lines)

text = open('docs/findings-8.md', encoding='utf-8').read()
anchor = '## Pre-freeze attrition'
assert anchor in text
text = text.replace(anchor, table + '\n' + anchor)
open('docs/findings-8.md', 'w', encoding='utf-8', newline='\n').write(text)
print('dictionary table inserted,', len(rows), 'rows')
