// Export "paper/Sophie Germain primes and the arithmetic input.md" to docx.
// Handles headings, paragraphs, blockquotes, bullet lists, tables, bold,
// italic, inline code and <sub>/<sup> tags.  Uses only the already-installed
// docx package.  Does not share code with export_docx.js (which is hard-wired
// to paper/report.md and left unchanged).
const fs = require('fs');
const {
  Document, Packer, Paragraph, TextRun, HeadingLevel, Table, TableRow,
  TableCell, WidthType,
} = require('docx');

// Unescape the markdown escapes used in the source: \|  \[  \]
function unescapeMd(text) {
  return text.replace(/\\([|\[\]])/g, '$1');
}

// Inline scanner: walks the text once, tracking cumulative style state, and
// emits TextRuns.  Handles **bold**, *italic*, `code`, <sub>, </sub>, <sup>,
// </sup>.  Styles combine freely (e.g. italic superscript).  Nested sub/sup
// (e.g. <sup>...<sub>2</sub>...</sup>) cannot be represented in a flat run,
// so the OUTERMOST open alignment wins for the whole nested region: the
// script keeps a stack and the bottom of the stack decides.
function inlineRuns(text) {
  const runs = [];
  let cur = '';
  const state = { bold: false, italics: false, code: false, vstack: [] };
  const flush = () => {
    if (cur.length) {
      const opts = { text: unescapeMd(cur) };
      if (state.bold) opts.bold = true;
      if (state.italics) opts.italics = true;
      if (state.code) opts.font = 'Consolas';
      if (state.vstack.length && state.vstack[0] === 'sub') opts.subScript = true;
      if (state.vstack.length && state.vstack[0] === 'sup') opts.superScript = true;
      runs.push(new TextRun(opts));
      cur = '';
    }
  };
  const closeTag = (tag) => {
    flush();
    const idx = state.vstack.lastIndexOf(tag);
    if (idx !== -1) state.vstack.splice(idx, 1);
  };
  let i = 0;
  while (i < text.length) {
    if (text.startsWith('**', i)) { flush(); state.bold = !state.bold; i += 2; continue; }
    if (text[i] === '*') { flush(); state.italics = !state.italics; i += 1; continue; }
    if (text[i] === '`') { flush(); state.code = !state.code; i += 1; continue; }
    if (text.startsWith('<sub>', i)) { flush(); state.vstack.push('sub'); i += 5; continue; }
    if (text.startsWith('</sub>', i)) { closeTag('sub'); i += 6; continue; }
    if (text.startsWith('<sup>', i)) { flush(); state.vstack.push('sup'); i += 5; continue; }
    if (text.startsWith('</sup>', i)) { closeTag('sup'); i += 6; continue; }
    cur += text[i];
    i += 1;
  }
  flush();
  return runs.length ? runs : [new TextRun({ text: '' })];
}

function convert(md) {
  const lines = md.split('\n');
  const children = [];
  let i = 0;
  let listBuffer = [];
  const flushList = () => {
    for (const item of listBuffer) {
      children.push(new Paragraph({ children: inlineRuns(item), bullet: { level: 0 } }));
    }
    listBuffer = [];
  };
  while (i < lines.length) {
    const line = lines[i];
    // tables: a row line followed by a separator line
    if (line.trim().startsWith('|') && i + 1 < lines.length && /^\|[\s:-]+\|/.test(lines[i + 1])) {
      flushList();
      const rows = [];
      let j = i;
      while (j < lines.length && lines[j].trim().startsWith('|')) {
        if (!/^\|[\s:-]+\|/.test(lines[j])) {
          rows.push(lines[j].trim().slice(1, -1).split('|').map(c => c.trim()));
        }
        j++;
      }
      if (rows.length) {
        const ncol = Math.max(...rows.map(r => r.length));
        children.push(new Table({
          width: { size: 100, type: WidthType.PERCENTAGE },
          rows: rows.map((r, ri) => new TableRow({
            children: Array.from({ length: ncol }, (_, ci) => new TableCell({
              children: [new Paragraph({
                children: inlineRuns(r[ci] || '').map(run => {
                  if (ri === 0) run.bold = true;
                  return run;
                }),
              })],
            })),
          })),
        }));
        children.push(new Paragraph({ children: [new TextRun({ text: '' })] }));
      }
      i = j;
      continue;
    }
    // headings
    const hm = line.match(/^(#{1,4})\s+(.*)/);
    if (hm) {
      flushList();
      const lvl = hm[1].length === 1 ? HeadingLevel.TITLE
        : hm[1].length === 2 ? HeadingLevel.HEADING_1
        : hm[1].length === 3 ? HeadingLevel.HEADING_2 : HeadingLevel.HEADING_3;
      children.push(new Paragraph({ children: inlineRuns(hm[2]), heading: lvl }));
      i++;
      continue;
    }
    // blockquote
    if (line.trim().startsWith('>')) {
      flushList();
      const text = line.trim().replace(/^>\s?/, '');
      children.push(new Paragraph({
        children: inlineRuns(text),
        indent: { left: 720 },
      }));
      i++;
      continue;
    }
    // bullet list items
    const lm = line.match(/^\s*-\s+(.*)/);
    if (lm) {
      listBuffer.push(lm[1]);
      i++;
      continue;
    }
    flushList();
    if (line.trim() === '') { i++; continue; }
    children.push(new Paragraph({ children: inlineRuns(line.trim()) }));
    i++;
  }
  flushList();
  return children;
}

const src = 'paper/Sophie Germain primes and the arithmetic input.md';
const out = 'paper/Sophie Germain primes and the arithmetic input.docx';
const md = fs.readFileSync(src, 'utf-8');
const doc = new Document({
  title: 'Sophie Germain primes and the arithmetic input',
  creator: 'Albert Jemmett',
  sections: [{ children: convert(md) }],
});
Packer.toBuffer(doc).then(buf => {
  fs.writeFileSync(out, buf);
  console.log('wrote ' + out + ', ' + buf.length + ' bytes');
});
