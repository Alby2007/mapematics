# Q8 : C_(3^k) and V4 : C_(3^k) — non-faithful action through the C3 quotient.
# For each k in {2,3,4}: psi, psi', involutions, derived length, supersolvability.
outfile := "conjecture/gap/verify_grow16d.csv";
PrintTo(outfile, "");

PsiSum := function(G)
  return Sum(List(Elements(G), Order));
end;
PhiInt := function(d)
  return Phi(d);
end;
PsiCyclic := function(n)
  return Sum(List(DivisorsInt(n), d -> d * Phi(d)));
end;

DoOne := function(K, q, label)
  local A, gens, a3, Cq, hom, G, n, psi, psic, inv, cnt, x;
  A := AutomorphismGroup(K);
  a3 := First(Elements(A), a -> Order(a) = 3);
  if a3 = fail then
    AppendTo(outfile, label, "\tERROR no order-3 automorphism\n");
    return;
  fi;
  Cq := CyclicGroup(IsPcGroup, q);
  hom := GroupHomomorphismByImages(Cq, A, [Cq.1], [a3]);
  G := SemidirectProduct(Cq, hom, K);
  n := Size(G);
  psi := PsiSum(G);
  psic := PsiCyclic(n);
  inv := 0;
  for x in Elements(G) do
    if Order(x) = 2 then inv := inv + 1; fi;
  od;
  AppendTo(outfile, label,
    "\torder=", String(n),
    "\tpsi=", String(psi),
    "\tpsic=", String(psic),
    "\tpsiratio=", String(psi), "/", String(psic),
    "\treduced=", String(psi/GcdInt(psi,psic)), "/", String(psic/GcdInt(psi,psic)),
    "\tinv=", String(inv),
    "\tinvratio=", String(inv), "/", String(n-1),
    "\tderlen=", String(DerivedLength(G)),
    "\tsupersolvable=", String(IsSupersolvableGroup(G)),
    "\tnilpotent=", String(IsNilpotentGroup(G)), "\n");
end;

for k in [2,3,4] do
  DoOne(SmallGroup(8,4), 3^k, Concatenation("q8s3^", String(k)));
  DoOne(SmallGroup(4,2), 3^k, Concatenation("v4s3^", String(k)));
od;
# base cases k=1 for reference
DoOne(SmallGroup(8,4), 3, "q8s3^1");
DoOne(SmallGroup(4,2), 3, "v4s3^1");
Print("done\n");
