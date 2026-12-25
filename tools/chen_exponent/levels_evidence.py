# Brief 96, WS2. EVIDENCE ONLY (floating point): margin scans over the three levels.
# Run from the repository root: python3 tools/chen_exponent/levels_evidence.py
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from margin_levels import *
from mpmath import mpf, nstr
th=mpf('0.499'); h=mpf(1)/2
print('1/8, beta=1/3, theta=0.499:', nstr(M_ev(mpf(1)/8, mpf(1)/3, th,th,th),6))
b=best_beta_ev(mpf(1)/8, th,th,th); print('1/8 best beta', nstr(b[0],6), nstr(b[1],6))
def amax(t1,t2,t3):
    lo,hi=mpf('0.1'),mpf('0.33')
    def pos(a):
        r=best_beta_ev(a,t1,t2,t3,40); return r is not None and r[1]>0
    if not pos(lo): return None
    for _ in range(22):
        m=(lo+hi)/2
        if pos(m): lo=m
        else: hi=m
    return lo
L={'1/2':th,'4/7':mpf(4)/7,'3/5':mpf(3)/5}
for k1 in L:
  for k2 in L:
    for k3 in L:
      a=amax(L[k1],L[k2],L[k3])
      r=best_beta_ev(mpf(3)/11,L[k1],L[k2],L[k3],40)
      print(f"t1={k1} t2={k2} t3={k3}: alpha_max~{nstr(a,5) if a else None}  M(3/11,best beta)={nstr(r[1],5) if r else 'inadmissible'}")

# --- part 2: 3/11 in detail ---
a=mpf(3)/11
for lv in [(mpf(4)/7,)*3, (mpf(4)/7,mpf(4)/7,mpf('0.499'))]:
    r=best_beta_ev(a,*lv,120); print('levels',[nstr(x,5) for x in lv],'best beta',nstr(r[0],6),'M',nstr(r[1],6))
# minimal common level for 3/11, and minimal theta1=theta2 with theta3=0.499
def pos(t1,t2,t3):
    r=best_beta_ev(a,t1,t2,t3,60); return r is not None and r[1]>0
for mode in ['common','t3half']:
    lo,hi=mpf(6)/11,mpf(4)/7
    for _ in range(25):
        m=(lo+hi)/2
        ok=pos(m,m,m) if mode=='common' else pos(m,m,mpf('0.499'))
        if ok: hi=m
        else: lo=m
    print(mode,'minimal level for 3/11 ~', nstr(hi,7))
# largest alpha at common 4/7 and 3/5 (start at 0.15)
def amax(t):
    lo,hi=mpf('0.15'),mpf('0.33')
    for _ in range(22):
        m=(lo+hi)/2; r=best_beta_ev(m,t,t,t,40)
        if r is not None and r[1]>0: lo=m
        else: hi=m
    return lo
for t in [mpf(4)/7, mpf(3)/5]: print('common',nstr(t,5),'alpha_max~',nstr(amax(t),6))
