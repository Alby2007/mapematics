import numpy as np
ln2 = np.log(2)
exec(open('scripts/brief39_step2_fast.py').read().split("if __name__")[0])

LO, HI = 0.6931471803, 0.6931471808
achieved = simulate(8, 0.46)
KS = list(range(0, 90))
AV = {k: achieved(k) for k in KS}
# note: achieved(k) at k=0 is the base 1.0. Print a few reference values
print("achieved at small k:", {k: round(AV[k],3) for k in range(0,8)})

def bestf0(f2, f1, poskmin=3):
    # max c0 such that form <= achieved for all k AND form(k) >= 0 for k >= poskmin
    c0 = min(AV[k] - f2*(k*ln2)**2 - f1*(k*ln2) for k in KS)
    # positivity: f2 L^2 + f1 L + c0 >= 0 for all k >= poskmin:
    # most restrictive at the vertex; scan
    for k in range(poskmin, 200):
        L = k*ln2
        need = -(f2*L*L + f1*L)
        # c0 must satisfy form >= 0 i.e. c0 >= need... only binds when need > c0
    # scan positivity: find max over k of -(f2 L^2 + f1 L), but that's negative of
    # an upward parabola -- minimum of form over k in range. just scan numerically.
    worstpos = min(f2*(k*ln2)**2 + f1*(k*ln2) for k in range(poskmin, 90))
    # form + c0 >= 0 requires c0 >= -worstpos
    return c0, -worstpos

for f1x in (0.1, 0.15, 0.17, 0.2):
    c0v, posreq = bestf0(1/3, f1x)
    print(f"f2=1/3 f1={f1x}: max valid c0 = {c0v:+.3f}, positivity requires c0 >= {posreq:+.3f}")
    # binding k for c0
    diffs = [(AV[k] - (k*ln2)**2/3 - f1x*(k*ln2), k) for k in KS]
    print("   binding k:", min(diffs), " values at k=7,12,19 with c0 valid:",
          [round((k*ln2)**2/3 + f1x*(k*ln2) + c0v, 3) for k in (7,12,19)])
