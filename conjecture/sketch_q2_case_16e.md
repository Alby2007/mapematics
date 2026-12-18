# Proof sketch: residual q² case of the ψ′ > 85/301 entry (AI-generated, unverified reduction)

**Provenance.** Produced on 2026-12-18 by an external AI model given only
question 1 of the expert email (no project context, no access to the data or
repo). Received by Alby and filed here verbatim below the line.

**Status (independent reviewer, 2026-12-18).**
- Semidirect formula ψ(G) = ψ(P)ψ(Z) + |P|ψ(F∖Z), the rearrangement
  ψ′ = (1−u)z + uc, and the three bounds c ≤ 1, u ≤ 7/43, z ≤ 7/61: checked by hand, correct.
- The q ≥ 5 shortcut uses HLM's f(q) bound (Theorem 9 in 1905.12291, from
  "The second maximal groups...", arXiv:1901.09662, JPAA 225 (2021); corrected
  2026-12-18, previously misattributed to arXiv:1610.03669):
  non-cyclic G with smallest prime q has ψ′ ≤ f(q) = [(q²−1)q+1](q+1)/(q⁵+1);
  f(5) = 121/521. Checked.
- The reduction (minimal counterexample → cyclic normal Sylow r-subgroup,
  including the "index < 2r" step and the HLM trichotomy in the q² setting):
  **asserted, not proved. Unverified.**
- Nothing here is a proof. Candidate, pending expert review.

---

Yes — but not verbatim. I do **not** see a fatal obstruction. In fact, the \(q^2\) hypothesis strengthens the central estimate enough that the natural extension gives the sharp residual constant

\[
\boxed{\psi'(G)\le \frac{679}{2623}}
\]

for non-nilpotent odd-order \(G\) with \(q^2\mid |G|\). Since

\[
\frac{679}{2623}<\frac{85}{301}
\qquad\left(\text{difference }=\frac{432}{18361}\right),
\]

your \(85/301\) nilpotency statement follows with room.

## The key improvement

Suppose \(G=P\rtimes F\), where \(P\) is a cyclic Sylow \(r\)-subgroup for the largest prime \(r\mid |G|\), and put \(Z=C_F(P)\). HLM’s exact formula is

\[
\psi(G)=\psi(P)\psi(Z)+|P|\,\psi(F\setminus Z).
\]

Write \(s=|F|\), \(u=|P|/\psi(P)\),

\[
c=\frac{\psi(F)}{\psi(C_s)},\qquad
z=\frac{\psi(Z)}{\psi(C_s)}.
\]

Because \(P\) is cyclic,

\[
\psi'(G)=z+u(c-z)=(1-u)z+uc.
\]

The new input in the \(3^2\)-case is:

\[
\boxed{z\le \frac{7}{61}}.
\]

Indeed, if \(9\mid s\) and \(d\) is a proper divisor of \(s\), then

\[
\frac{\psi(C_d)}{\psi(C_s)}\le \frac{7}{61}.
\]

The worst case is exactly the exponent drop \(3^2\to3\): one-step cyclic-\(\psi\) ratios are

\[
\frac{\psi(C_{\ell^{j-1}})}{\psi(C_{\ell^j})}
=\frac{\ell^{2j-1}+1}{\ell^{2j+1}+1},
\]

and the largest admissible one is

\[
\frac{\psi(C_3)}{\psi(C_9)}=\frac7{61}.
\]

Also \(c\le1\). If the action of \(F\) on \(P\) is nontrivial, then some odd prime divisor of \(|F|\) divides \(r-1\); hence \(r\ge7\), and

\[
u=\frac{|P|}{\psi(P)}\le \frac7{43}.
\]

Consequently

\[
\psi'(G)
\le
\left(1-\frac7{43}\right)\frac7{61}+\frac7{43}
=
\boxed{\frac{679}{2623}}.
\]

This is precisely realized by \(C_7\rtimes C_9\): there \(P=C_7\), \(F=C_9\), \(Z=C_3\), \(u=7/43\), \(z=7/61\), and \(c=1\).

## Why the rest of the HLM reduction still works

Only \(q=3\) matters: for \(q\ge5\), the general non-cyclic bound already gives

\[
\psi'(G)\le f(q)\le f(5)=\frac{121}{521}<\frac{679}{2623}.
\]

For \(q=3\), take a hypothetical minimal counterexample and let \(r\) be the largest prime divisor of \(|G|\). Since \(G\) is non-nilpotent, \(r\ge5\). The same averaging argument as in HLM gives an element \(x\) with

\[
[G:\langle x\rangle]<\frac{r+1}{3(679/2623)}<2r.
\]

Then:

- If \(r\nmid[G:\langle x\rangle]\), a cyclic Sylow \(r\)-subgroup \(P\) is normal.
- If \(r\mid[G:\langle x\rangle]\), the index is exactly \(r\), and the structural trichotomy used by HLM applies. Its exceptional noncyclic-\(P\) case is bounded by
  \[
  f(r)\le f(5)=\frac{121}{521}<\frac{679}{2623}.
  \]

Thus the cyclic normal Sylow case is the only substantial one. If \(F\) acts trivially on \(P\), then \(G=P\times F\); coprime multiplicativity and minimality reduce to \(F\). Otherwise the centralizer estimate above applies.

## What fails in a literal adaptation

There are two genuine obstructions to copying HLM line-by-line:

1. **No canonical decomposition \(G=M\rtimes C_q\).**  
   When \(q\) occurs only once, the prime-order Sylow \(q\)-subgroup and normal complement control everything. For \(q^2\mid |G|\), the Sylow \(q\)-subgroup may be larger or noncyclic.

2. **Their quotient induction is unavailable in the same form.**  
   In the exactly-once case, every noncyclic quotient satisfies the relevant bound. Here nilpotent noncyclic groups can be large: for example
   \[
   \psi'(C_3\times C_3)=\frac{25}{61}\approx0.4098.
   \]
   So one cannot inductively conclude that a noncyclic quotient is cyclic merely because it has large \(\psi'\). The workaround is to induct only after peeling off central cyclic Sylow factors, and otherwise use the exact semidirect formula rather than a quotient induction.

## Your growth data is exactly what the formula predicts

For

\[
G_j=C_7\rtimes C_{3^j},
\]

with action through the order-\(3\) quotient, put

\[
t_j=\frac{\psi(C_{3^{j-1}})}{\psi(C_{3^j})}.
\]

Then

\[
\psi'(G_j)
=
\left(1-\frac7{43}\right)t_j+\frac7{43}.
\]

Since \(t_j\) decreases from \(7/61\) toward \(1/9\), the ratios decrease from \(679/2623\) toward

\[
\frac{11}{43}\approx0.255814.
\]

So \(C_7\rtimes C_9\) is not merely empirically isolated: it is the first and maximal point of the natural centralizer-ratio family.

**Bottom line:** no hidden obstruction is indicated. The correct residual target appears to be the sharp bound \(679/2623\), with equality essentially for \(C_7\rtimes C_9\) and its coprime cyclic echoes. A literal HLM extension fails at the two structural points above, but a reorganized HLM argument plausibly proves the stronger theorem.