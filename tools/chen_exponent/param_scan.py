# Brief 97, WS0. A text scan (not a proof): for each file of the Chen chain, count the
# declarations whose text mentions a parameter of the frozen chain. Heuristic; notes 52.0
# classifies the hits by hand. Run from lean/PsiQ2/SophieGermain/LowerBound:
#   python3 ../../../../tools/chen_exponent/param_scan.py <files>
import re,sys,os,collections
files=sys.argv[1:]
pat={'alpha(1/10)':r'1 / 10\b|\(1 : ℝ\) / 10|zChen|zN\b','beta(997/3000)':r'997 / 3000|yN\b|997\b','eps(499/100,2994,1/1000)':r'499 / 100|2994|1 / 1000|499 / 1000','J/eta':r'\b697\b|1 / 400|1 / 1200|E / 1200|5 - 10','switched(1/6,3/5)':r'1 / 6\b|3 / 5\b|ySw'}
for f in files:
    s=open(f,encoding='utf-8').read()
    decls=re.split(r'\n(?=(?:private )?(?:theorem|lemma|noncomputable def|def|abbrev) )',s)
    tot=0; hits=collections.Counter(); names=[]
    for d in decls[1:]:
        m=re.match(r'(?:private )?(?:theorem|lemma|noncomputable def|def|abbrev) (\S+)',d)
        if not m: continue
        tot+=1; used=[k for k,p in pat.items() if re.search(p,d)]
        if used:
            names.append((m.group(1),used))
            for k in used: hits[k]+=1
    print(f"{f}: {tot} decls, {len(names)} use a parameter; {dict(hits)}")
