"""Check the references and navigation against this edition's proof snapshot."""
import gzip
import hashlib
import sys
import html
import re
from pathlib import Path
from pypdf import PdfReader
verify = Path(__file__).resolve().parent
base = verify.parent
sys.path.insert(0, str(base/'paper'))
import index

def file_digest(stream):
    h = hashlib.sha256()
    for block in iter(lambda: stream.read(1024 * 1024), b''):
        h.update(block)
    return h.hexdigest()

def check_hashes():
    for line in (verify/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ',1)
        with (base/name).open('rb') as fp:
            assert file_digest(fp)==digest, name
    expected=(verify/'checker.log').read_text().split()[0]
    with gzip.open(verify/'theorem-one.export.gz', 'rb') as fp:
        assert file_digest(fp)==expected, 'Uncompressed export differs from checker log'

def check_html():
    reader=(base/'paper/lean-index.html').read_text()
    ids=re.findall(r' id="([^"]+)"',reader)
    assert len(ids)==len(set(ids))
    assert not (set(re.findall(r'href="#([^"]+)"',reader))-set(ids))
    for key,title,refs in index.groups:
        assert f'id="{key}"' in reader
        for mod,n,name in refs:
            assert f'<a href="#{mod}-{n}">{name}</a>' in reader
    for mod,lines in index.files.items():
        source=reader.split(f'<article id="{mod}">')[1].split('<pre>')[1].split('</pre>')[0]
        shown=[html.unescape(s) for s in re.findall(r'</a>(.*?)</span>',source)]
        assert shown==lines, mod

def check_pdf():
    report=PdfReader(base/'report/report-lean.pdf')
    paper=PdfReader(base/'paper/galvin-simultaneous-lean.pdf')
    def target(doc,name):
        dst=doc.named_destinations[name]
        return doc.get_destination_page_number(dst)
    def links(pg):
        return [action['/D'] for a in pg.get('/Annots',[])
                if (action:=a.get_object()['/A'])['/S']=='/GoTo']
    assert len(report.pages)==2
    for doc in (report,paper):
        for pg in doc.pages:
            assert all(0<=target(doc,dst)<len(doc.pages) for dst in links(pg))
        assert all(0<=doc.get_destination_page_number(x)<len(doc.pages) for x in doc.outline)
    assert target(report,'sources')==1
    assert all(f'theorem.{i}' in paper.named_destinations for i in range(1,14))
    assert all(f'section.{i}' in paper.named_destinations for i in range(1,12))
    equations=sorted(int(k.split('.')[-1]) for k in paper.named_destinations if k.startswith('equation.'))
    assert equations==list(range(1,12)),equations
    table=report.pages[-1].extract_text()
    # Read the line numbers from the PDF so a fresh checkout needs no TeX sources.
    for name in ('Direct.theoremOne','Direct.Ladder.Run.completion','Direct.FinalOrder.gap',
                 'corollary7','Direct.relativeConsistency'):
        assert name+' '+index.loc[name] in table, name
    for i,(key,title,refs) in enumerate(index.groups,1):
        code='code'+key
        pno=target(paper,code)
        assert pno==len(paper.pages)-(2 if i<=8 else 1)
        menu=paper.pages[pno]
        backlink=[v for v in links(menu) if v.startswith('section*.')][(i-1)%8]
        body=target(paper,backlink)
        assert code in links(paper.pages[body])
        assert f'p. {body+1}' in menu.extract_text().split('\n'+key+' ')[1].split('\n')[0]
        for stem,n,name in refs:
            assert name+' '+index.loc[name] in menu.extract_text(),name

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without Python optimization so assertions are enabled.')
    check_hashes()
    check_html()
    check_pdf()
    print(f'Checked the Lean snapshot, {len(index.loc)} declarations, {len(index.groups)} reference groups and both PDFs.')
