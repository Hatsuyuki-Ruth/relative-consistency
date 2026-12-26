"""Build the paper's Lean references from the Erdos739 source tree."""
import csv, html, re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN = ROOT.parent / 'lean'
groups, files, marks, loc = [], {}, {}, {}
log = (ROOT.parent/'verification/checked.txt').read_text()
checks = set(re.findall(r"^'Erdos739\.([^']+)' (?:does not depend on any axioms|depends on axioms: )", log,re.M))
assert len(checks)==414
assert 'Checked 12327 declarations with no errors' in log
for row in csv.reader((ROOT/'references.tsv').open(),delimiter='\t'):
    stem,name = row
    if re.fullmatch(r'L\d+',stem):
        groups.append((stem,name,[]))
        continue
    if stem not in files:
        files[stem]=(LEAN/'Erdos739'/(stem+'.lean')).read_text().splitlines()
    namespaces=[]
    found=[]
    for n,line in enumerate(files[stem],1):
        if m:=re.match(r'^namespace (\S+)',line):
            namespaces.append(m[1])
        elif m:=re.match(r'^end (\S+)',line):
            if namespaces and namespaces[-1]==m[1]: namespaces.pop()
        elif m:=re.match(r'^(?:noncomputable )?(def|theorem|abbrev) ([\w.]+)',line):
            if '.'.join(namespaces+[m[2]])=='Erdos739.'+name:
                found.append((n,m[1]))
    assert len(found)==1,(stem,name,found)
    n,kind=found[0]
    if kind=='theorem': assert name in checks, name
    groups[-1][2].append((stem,n,name))
    marks.setdefault((stem,n),[]).append(groups[-1][0])
    loc[name]=f'{stem}.lean:{n}'
assert len(groups)==16
def make_html():
    e=html.escape
    out=['''<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Chromatic gaps under GCH | Lean source index</title>
<style>
* {box-sizing:border-box}html{scroll-padding-top:4rem}body{margin:0;color:#182e40;font:16px/1.55 -apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif}main,nav{width:min(95%,74rem);margin:auto}header{position:sticky;top:0;z-index:4;background:#13384c;color:#fff;padding:.7rem 0;font-size:.9rem}
header a,header a:visited{color:#fff}nav{display:flex;justify-content:space-between;gap:1rem}
h1{font:clamp(2rem,4vw,3rem)/1.1 Georgia,serif;letter-spacing:-.04em;margin:1em 0 .55em}
p{max-width:50rem}a{color:#006862;text-underline-offset:3px}a:hover{color:#bb4f1e}
a:focus-visible{outline:3px #cb6423 solid}h2{font-size:1.05rem;margin:1.8em 0 .6em;color:#143f57}
h2 b{color:#007065;display:inline-block;width:3em}
table{border-collapse:collapse;width:100%}td{border-top:1px solid #dae2e9;padding:.26rem .5rem;overflow-wrap:anywhere}
code,pre,td{font:14px/1.6 'SFMono-Regular',Menlo,Consolas,"DejaVu Sans Mono",monospace}
td:nth-child(1){width:65%}td a{text-decoration:none}td a:hover{text-decoration:underline}
td:nth-child(2){color:#52687c}tr:hover{background:#ebf6f4}
details{margin:1rem 0}summary{cursor:pointer;color:#006862}
.modules{display:flex;gap:5px 16px;flex-wrap:wrap}article>h2{background:#eaf4f3;border-top:2px solid #07776c;padding:.65em;display:flex;justify-content:space-between;flex-wrap:wrap;gap:.4em}
pre{margin:0;tab-size:2;white-space:pre-wrap;overflow-wrap:anywhere;counter-reset:n}
pre span{display:block;padding-left:4.8em;text-indent:-4.7em}pre span:target{background:#ffe5ad;box-shadow:inset 3px 0 #ca6412}pre span a{display:inline-block;width:3.9em;text-align:right;padding-right:.55em;text-indent:0;color:#728390;text-decoration:none;user-select:none;border-right:1px solid #e2e8ec;margin-right:.8em}pre .decl{background:#eaf6f2;color:#015957;font-weight:600}pre .cm{color:#587280}li{margin:.6em 0}
@media(max-width:700px){pre,td{font-size:12px}nav span{display:none}td:nth-child(1){width:58%}}
</style>
<body><header><nav><a href="#index">Erdős 739 &nbsp; / &nbsp; Lean index</a><span>Chromatic gaps at double successors under GCH</span><a href="#verify">Verification</a></nav></header>
<main id="index"><h1>From the paper to the proof</h1>
<p>Select a declaration to jump to its first line in the full Lean module. The L numbers match the references in the paper and report. Use your browser’s Back button to return to the index.</p>
<p>The formalization covers Theorem 1 and Corollary 7. The graph equivalence in L3 also applies in Section 8. The Lean proofs do not cover the forcing arguments for Theorems 8 and 9 or the positive result in the constructible universe L.</p>
<details><summary>Browse the cited modules</summary><div class="modules">''']
    for stem in sorted(files):out.append(f'<a href="#{stem}">{stem}</a>')
    out.append('</div></details><h2>Declarations in the Erdos739 namespace</h2>')
    for key,title,refs in groups:
        out.append(f'<h2 id="{key}"><b>{key}</b> {e(title)}</h2><table>')
        for stem,n,name in refs:
            out.append(f'<tr><td><a href="#{stem}-{n}">{e(name)}</a></td><td>{stem}.lean:{n}</td></tr>')
        out.append('</table>')
    out.append('''<section id="verify"><h2>Verification</h2><p>From <code>erdos-739-gch/</code>, use <code>./lean/check.sh --replay</code> to build and check the proof, or <code>./verification/verify.sh</code> to check the saved proof directly. See <code>verification/README.md</code> for prerequisites. Source paths are relative to <code>lean/Erdos739/</code>.</p>
<p>Lean 4.36.0 · Local module port of YesMetaZFC at <code>fdf328e5e071457225cbe981b98f7091b7e341b5</code>. The saved export contains eight named results and their dependencies. Lean and Nanoda accepted 12,327 declarations with only <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code> as axioms. The 414 axiom reports are in <code>verification/checked.txt</code>.</p>
<p>GPT-6.3 Astra prepared the paper, report and Lean formalization. Ruth Wang provided general guidelines and maintains the project.</p></section>''')
    for stem in sorted(files):
        links=' &nbsp; '.join(f'<a href="#{k}">{k}</a>' for k,t,refs in groups if any(a==stem for a,b,c in refs))
        out.append(f'<article id="{stem}"><h2>Erdos739/{stem}.lean <small>Back to {links}</small></h2><pre>')
        for n,line in enumerate(files[stem],1):
            cls='decl' if (stem,n) in marks else 'cm' if line.lstrip().startswith(('--','/-')) else ''
            out.append(f'<span id="{stem}-{n}" class="{cls}"><a href="#{stem}-{n}">{n}</a>{e(line)}</span>')
        out.append('</pre></article>')
    out.append('</main></body></html>')
    (ROOT/'lean-index.html').write_text(''.join(out))
if __name__=='__main__':
    make_html()
    print(len(loc),'different source locations in',len(files),'modules')
    for k,t,refs in groups:
        print(k,', '.join(f'{name} ({stem}:{n})' for stem,n,name in refs))
