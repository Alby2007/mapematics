# Reviewer test (2026-12-22): lower bound for the LHS of typeIICharacterSum_obligation with g = delta_1, N = 1,
# f = sum over primes p <= Q of the nontrivial characters mod p, using LHS >= sum_p |sum_{chi != chi0} S_chi|.
# The ratio against the frozen sqrt(MQ) bracket grows with Q; against the Q*sqrt(M) bracket it stays flat.
import numpy as np, math, sys
def primes(n):
    s=np.ones(n+1,bool); s[:2]=False
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
for Q,M in [(20,160000),(40,2_560_000),(60,12_960_000),(80,30_000_000)]:
    P=primes(Q); n=np.arange(1,M+1)
    f=np.zeros(M)
    for p in P:
        f+= (p-1)*(n%p==1) - (n%p!=0)
    T=0.0
    for p in P:
        w=(p-1)*(n%p==1) - (n%p!=0)
        T+=abs(float(np.dot(f,w)))
    nf=math.sqrt(float(np.dot(f,f))); L=math.log(M)
    tgt=(math.sqrt(M)+math.sqrt(M*Q)+math.sqrt(Q)+Q*Q)*L*nf
    std=(math.sqrt(M)+Q*math.sqrt(M)+math.sqrt(Q)+Q+Q*Q)*L*nf
    print(Q,M,"LHS>=%.3g"%T," ratio vs frozen(√MQ): %.3f"%(T/tgt)," ratio vs Q√M form: %.4f"%(T/std))
