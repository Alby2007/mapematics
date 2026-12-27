// Export a paper markdown source to docx.  The paper is selected by the
// first command-line argument, defaulting to the Sophie Germain paper:
//   node paper/export_docx_sg.js
//   node paper/export_docx_sg.js "Sharp bound sums of element orders odd order"
// Handles headings, paragraphs, blockquotes, bullet lists, tables, embedded
// PNG images, bold, italic, inline code and <sub>/<sup> tags.  Uses only the
// already-installed docx package.  Does not share code with export_docx.js
// (which is hard-wired to paper/report.md and left unchanged).
//
// The output format follows the circulated versions of the paper (the
// "… input N.docx" series): Cambria throughout at 11pt, A4 with 1-inch
// margins, centred title block, centred bold "Abstract" label with the
// abstract text justified and indented both sides, justified body text at
// 1.15 line spacing, black bold 12pt section headings, tables with single
// borders, and a centred page number in the footer.
const fs = require('fs');
const {
  Document, Packer, Paragraph, TextRun, HeadingLevel, Table, TableRow,
  TableCell, WidthType, AlignmentType, Footer, PageNumber, BorderStyle,
  LineRuleType, ImageRun,
} = require('docx');

const FONT = 'Cambria';
// Images are sized in pixels at 96 dpi; the text column is 6.27 inches wide,
// and a small inset gives a maximum embedded width of 6.0 inches.
const IMAGE_MAX_WIDTH_PX = 6.0 * 96;

// Read the PNG dimensions directly from the fixed-width IHDR header.  The
// width and height are big-endian uint32s at byte offsets 16 and 20.
function pngDimensions(data, imagePath) {
  const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
  if (data.length < 24 || signature.some((byte, index) => data[index] !== byte)
      || data.toString('ascii', 12, 16) !== 'IHDR') {
    throw new Error(`${imagePath} is not a PNG file`);
  }
  const width = data.readUInt32BE(16);
  const height = data.readUInt32BE(20);
  if (!width || !height) throw new Error(`${imagePath} has invalid PNG dimensions`);
  return { width, height };
}

function imageTransformation(data, imagePath) {
  const natural = pngDimensions(data, imagePath);
  if (natural.width <= IMAGE_MAX_WIDTH_PX) return natural;
  return {
    width: IMAGE_MAX_WIDTH_PX,
    height: Math.max(1, Math.round(natural.height * IMAGE_MAX_WIDTH_PX / natural.width)),
  };
}

// Embed one repo-root-relative PNG centred in the text column, optionally
// followed by a centred italic caption using the ordinary inline scanner.
function imageParagraphs(caption, imagePath) {
  const data = fs.readFileSync(imagePath);
  const paragraphs = [new Paragraph({
    children: [new ImageRun({
      data,
      transformation: imageTransformation(data, imagePath),
      type: 'png',
    })],
    alignment: AlignmentType.CENTER,
    spacing: { after: caption ? 60 : 120, line: 276, lineRule: LineRuleType.AUTO },
  })];
  if (caption) {
    paragraphs.push(new Paragraph({
      children: inlineRuns(caption, { italics: true }),
      alignment: AlignmentType.CENTER,
      spacing: { after: 120, line: 276, lineRule: LineRuleType.AUTO },
    }));
  }
  return paragraphs;
}

// Unescape the markdown escapes used in the source: \|  \[  \]  \<  \>  \#
function unescapeMd(text) {
  return text.replace(/\\([|\[\]<>#])/g, '$1');
}

// Inline scanner: walks the text once, tracking cumulative style state, and
// emits TextRuns.  Handles **bold**, *italic*, `code`, <sub>, </sub>, <sup>,
// </sup>.  Styles combine freely (e.g. italic superscript).  Nested sub/sup
// (e.g. <sup>...<sub>2</sub>...</sup>) cannot be represented in a flat run,
// so the OUTERMOST open alignment wins for the whole nested region: the
// script keeps a stack and the bottom of the stack decides.
function inlineRuns(text, extra = {}) {
  const runs = [];
  let cur = '';
  const state = { bold: false, italics: false, code: false, vstack: [] };
  const flush = () => {
    if (cur.length) {
      const opts = { text: unescapeMd(cur), font: FONT, ...extra };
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
  return runs.length ? runs : [new TextRun({ text: '', font: FONT, ...extra })];
}

// Body paragraph defaults: justified, spacing after 120, line spacing 276
// (1.15).  Front-matter and special paragraphs override these.
function bodyPara(text, extra = {}) {
  return new Paragraph({
    children: inlineRuns(text),
    alignment: AlignmentType.JUSTIFIED,
    spacing: { after: 120, line: 276, lineRule: LineRuleType.AUTO },
    ...extra,
  });
}

function convert(md) {
  const lines = md.split('\n');
  const children = [];
  let i = 0;
  let listBuffer = [];
  // Front matter: the title is the first `#` line; every plain line between
  // it and the first `##` heading is centred front matter (author, draft
  // line).  The `## Abstract` heading itself becomes the centred bold label.
  let inFrontMatter = true;
  const flushList = () => {
    for (const item of listBuffer) {
      children.push(new Paragraph({
        children: inlineRuns(item),
        bullet: { level: 0 },
        alignment: AlignmentType.JUSTIFIED,
        spacing: { after: 80, line: 276, lineRule: LineRuleType.AUTO },
      }));
    }
    listBuffer = [];
  };
  while (i < lines.length) {
    const line = lines[i];
    // fenced code blocks: ```lang ... ``` - Consolas, indented, not
    // justified, content verbatim (no markdown scanning or unescaping)
    if (line.trim().startsWith('```')) {
      flushList();
      let j = i + 1;
      const codeLines = [];
      while (j < lines.length && !lines[j].trim().startsWith('```')) {
        codeLines.push(lines[j]);
        j++;
      }
      while (codeLines.length && codeLines[0].trim() === '') codeLines.shift();
      while (codeLines.length && codeLines[codeLines.length - 1].trim() === '') codeLines.pop();
      for (const cl of codeLines) {
        children.push(new Paragraph({
          children: [new TextRun({ text: cl === '' ? ' ' : cl, font: 'Consolas', size: 20 })],
          indent: { left: 360 },
          spacing: { after: 40, line: 240, lineRule: LineRuleType.AUTO },
        }));
      }
      children.push(bodyPara(''));
      i = j + 1;
      continue;
    }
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
        const border = { style: BorderStyle.SINGLE, size: 4, color: 'auto' };
        // full text width on A4 with 1-inch margins, split evenly —
        // matches the circulated versions' tables
        const totalW = 9024;
        const colW = Math.floor(totalW / ncol);
        const colWidths = Array.from({ length: ncol }, (_, ci) => ci === 0 ? totalW - colW * (ncol - 1) : colW);
        children.push(new Table({
          width: { size: totalW, type: WidthType.DXA },
          columnWidths: colWidths,
          borders: {
            top: border, bottom: border, left: border, right: border,
            insideHorizontal: border, insideVertical: border,
          },
          rows: rows.map((r, ri) => new TableRow({
            children: Array.from({ length: ncol }, (_, ci) => new TableCell({
              children: [new Paragraph({
                children: inlineRuns(r[ci] || '', ri === 0 ? { bold: true } : {}),
              })],
            })),
          })),
        }));
        children.push(bodyPara(''));
      }
      i = j;
      continue;
    }
    // image on its own line: ![caption text](repo/root/relative/path.png)
    const im = line.trim().match(/^!\[(.*)\]\(([^)]+)\)$/);
    if (im) {
      flushList();
      children.push(...imageParagraphs(im[1], im[2].trim()));
      i++;
      continue;
    }
    // headings
    const hm = line.match(/^(#{1,4})\s+(.*)/);
    if (hm) {
      flushList();
      const level = hm[1].length;
      const text = hm[2];
      if (level === 1) {
        // the paper title: centred, bold, 16pt
        children.push(new Paragraph({
          children: inlineRuns(text, { bold: true, size: 32 }),
          alignment: AlignmentType.CENTER,
          spacing: { after: 160 },
        }));
      } else if (level === 2 && text.trim() === 'Abstract') {
        inFrontMatter = false;
        children.push(new Paragraph({
          children: inlineRuns(text, { bold: true }),
          alignment: AlignmentType.CENTER,
          spacing: { before: 120, after: 80 },
        }));
      } else {
        inFrontMatter = false;
        const lvl = level === 2 ? HeadingLevel.HEADING_1
          : level === 3 ? HeadingLevel.HEADING_2 : HeadingLevel.HEADING_3;
        const sz = level === 2 ? 24 : 22;
        const before = level === 2 ? 280 : level === 3 ? 240 : 200;
        children.push(new Paragraph({
          children: inlineRuns(text, { bold: true, size: sz }),
          heading: lvl,
          spacing: { before, after: 120 },
        }));
      }
      i++;
      continue;
    }
    // blockquote (the abstract body): justified, indented both sides
    if (line.trim().startsWith('>')) {
      flushList();
      const text = line.trim().replace(/^>\s?/, '');
      children.push(new Paragraph({
        children: inlineRuns(text),
        alignment: AlignmentType.JUSTIFIED,
        indent: { left: 567, right: 567 },
        spacing: { after: 240, line: 276, lineRule: LineRuleType.AUTO },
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
    if (inFrontMatter) {
      // author line (regular) and draft line (italic in the source):
      // centred; the italic line gets the larger gap after it
      const isDraftLine = line.trim().startsWith('*');
      children.push(new Paragraph({
        children: inlineRuns(line.trim()),
        alignment: AlignmentType.CENTER,
        spacing: { after: isDraftLine ? 240 : 60, line: 276, lineRule: LineRuleType.AUTO },
      }));
    } else {
      children.push(bodyPara(line.trim()));
    }
    i++;
  }
  flushList();
  return children;
}

const paperName = process.argv[2] || 'Sophie Germain primes and the arithmetic input';
const src = `paper/${paperName}.md`;
const out = `paper/${paperName}.docx`;
const md = fs.readFileSync(src, 'utf-8');
const doc = new Document({
  title: paperName,
  creator: 'Albert Jemmett',
  styles: {
    default: {
      document: {
        run: { font: FONT, size: 22 },
      },
    },
    paragraphStyles: [
      {
        id: 'Heading1',
        name: 'Heading 1',
        basedOn: 'Normal',
        next: 'Normal',
        quickFormat: true,
        run: { font: FONT, bold: true, size: 24 },
        paragraph: {
          keepNext: true,
          spacing: { before: 280, after: 120 },
          outlineLevel: 0,
        },
      },
      {
        id: 'Heading2',
        name: 'Heading 2',
        basedOn: 'Normal',
        next: 'Normal',
        quickFormat: true,
        run: { font: FONT, bold: true, size: 24 },
        paragraph: {
          keepNext: true,
          spacing: { before: 240, after: 120 },
          outlineLevel: 1,
        },
      },
      {
        id: 'Heading3',
        name: 'Heading 3',
        basedOn: 'Normal',
        next: 'Normal',
        quickFormat: true,
        run: { font: FONT, bold: true, size: 22 },
        paragraph: {
          keepNext: true,
          spacing: { before: 200, after: 100 },
          outlineLevel: 2,
        },
      },
    ],
  },
  sections: [{
    properties: {
      page: {
        size: { width: 11906, height: 16838 },
        margin: { top: 1440, right: 1440, bottom: 1440, left: 1440, header: 708, footer: 708 },
      },
    },
    footers: {
      default: new Footer({
        children: [new Paragraph({
          alignment: AlignmentType.CENTER,
          children: [new TextRun({ children: [PageNumber.CURRENT], font: FONT, size: 18 })],
        })],
      }),
    },
    children: convert(md),
  }],
});
Packer.toBuffer(doc).then(buf => {
  fs.writeFileSync(out, buf);
  console.log('wrote ' + out + ', ' + buf.length + ' bytes');
});
