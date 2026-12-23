"""Give older XeTeX Fandol PDFs explicit ToUnicode tables.

Usage: python unicode_map.py input.pdf output.pdf
Requires PyMuPDF. Uses the PDF's Adobe-GB1 character identities as
reported by MuPDF. Only the used character pairs are emitted.
Text operators, spacing and glyph programs are never rewritten.
"""
from pathlib import Path
from collections import defaultdict
import sys,shutil
import pymupdf as pdf

def make_map(pairs):
    lines=['/CIDInit /ProcSet findresource begin','12 dict begin','begincmap',
      '/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def',
      '/CMapName /WeavingUCS def','/CMapType 2 def',
      '1 begincodespacerange','<0000> <FFFF>','endcodespacerange']
    codes=sorted(pairs.items())
    for start in range(0,len(codes),90):
        batch=codes[start:start+90]
        lines.append(f'{len(batch)} beginbfchar')
        for cid,ch in batch:
            lines.append(f'<{cid:04X}> <{chr(ch).encode("utf-16be").hex().upper()}>')
        lines.append('endbfchar')
    lines+=['endcmap','CMapName currentdict /CMap defineresource pop','end','end']
    return ('\n'.join(lines)+'\n').encode('ascii')

def main(before,after):
    if before.resolve()==after.resolve():raise ValueError("Use a new output name")
    shutil.copyfile(before,after)
    with pdf.open(after) as doc:
        fonts={}
        mapping=defaultdict(dict)
        for page in doc:
            for ref,_,typ,bname,_,enc,*_ in page.get_fonts():
                tag=bname.split('+')[-1].removesuffix('-Identity-H')
                if tag.startswith('Fandol') and typ=='Type0' and enc=='Identity-H' and doc.xref_get_key(ref,'ToUnicode')[0]=='null':
                    fonts[ref]=tag
            for span in page.get_texttrace():
                tag=span['font']
                if tag not in fonts.values():continue
                pairs=mapping[tag]
                for ch,cid,*_ in span['chars']:
                    if cid<0:continue
                    if not (0<cid<65536 and 0<ch<=0x10ffff and ch!=0xfffd):
                        raise ValueError((tag,cid,ch))
                    if pairs.setdefault(cid,ch)!=ch:raise ValueError("Non-unique glyph mapping")
        for fontid,tag in fonts.items():
            if not mapping[tag]:raise ValueError("No decoded glyphs for "+tag)
            x=doc.get_new_xref()
            doc.update_object(x,'<<>>')
            doc.update_stream(x,make_map(mapping[tag]))
            doc.xref_set_key(fontid,'ToUnicode',f'{x} 0 R')
        if fonts:doc.saveIncr()
    print('Explicit Unicode maps:',dict((tag,len(mapping[tag])) for tag in fonts.values()))

if __name__=='__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))
