// Export paper/report.md to paper/report.docx using the docx package.
// Handles headings, paragraphs, tables, bold/italic inline, lists.
const fs = require('fs');
const {
  Document, Packer, Paragraph, TextRun, HeadingLevel, Table, TableRow,
  TableCell, WidthType, AlignmentType,
} = require('docx');

function inlineRuns(text) {
  // bold **x**, italic *x*, code `x` — simple non-nested parsing
  const runs = [];
  const re = /(\*\*[^*]+\*\*|\*[^*]+\*|`[^`]+`)/g;
  let last = 0;
  let m;
  while ((m = re.exec(text)) !== null) {
    if (m.index > last) runs.push(new TextRun({ text: text.slice(last, m.index) }));
    const tok = m[0];
    if (tok.startsWith('**')) runs.push(new TextRun({ text: tok.slice(2, -2), bold: true }));
    else if (tok.startsWith('`')) runs.push(new TextRun({ text: tok.slice(1, -1), font: 'Consolas' }));
    else runs.push(new TextRun({ text: tok.slice(1, -1), italics: true }));
    last = m.index + tok.length;
  }
  if (last < text.length) runs.push(new TextRun({ text: text.slice(last) }));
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
    // tables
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
        const table = new Table({
          width: { size: 100, type: WidthType.PERCENTAGE },
          rows: rows.map((r, ri) => new TableRow({
            children: Array.from({ length: ncol }, (_, ci) => new TableCell({
              children: [new Paragraph({
                children: inlineRuns(r[ci] || '').map(run => {
                  if (ri === 0) { run.bold = true; }
                  return run;
                }),
              })],
            })),
          })),
        });
        children.push(table);
        children.push(new Paragraph({ children: [new TextRun({ text: '' })] }));
      }
      i = j;
      continue;
    }
    // headings
    const hm = line.match(/^(#{1,4})\s+(.*)/);
    if (hm) {
      flushList();
      const level = [HeadingLevel.TITLE, HeadingLevel.HEADING_1, HeadingLevel.HEADING_2,
        HeadingLevel.HEADING_3, HeadingLevel.HEADING_4][Math.min(hm[1].length - 1 + (hm[1].length === 1 ? 0 : 0), 4)];
      const lvl = hm[1].length === 1 ? HeadingLevel.TITLE : hm[1].length === 2 ? HeadingLevel.HEADING_1
        : hm[1].length === 3 ? HeadingLevel.HEADING_2 : HeadingLevel.HEADING_3;
      children.push(new Paragraph({ children: inlineRuns(hm[2]), heading: lvl }));
      i++;
      continue;
    }
    // list items
    const lm = line.match(/^\s*([-*]|\d+\.)\s+(.*)/);
    if (lm) {
      listBuffer.push(lm[2]);
      i++;
      continue;
    }
    flushList();
    // blank / paragraph
    if (line.trim() === '') {
      i++;
      continue;
    }
    children.push(new Paragraph({ children: inlineRuns(line.trim()) }));
    i++;
  }
  flushList();
  return children;
}

const md = fs.readFileSync('paper/report.md', 'utf-8');
const doc = new Document({
  title: 'Mapping mathematics with an AI',
  creator: 'Math Atlas project',
  sections: [{ children: convert(md) }],
});
Packer.toBuffer(doc).then(buf => {
  fs.writeFileSync('paper/report.docx', buf);
  console.log('wrote paper/report.docx,', buf.length, 'bytes');
});
