# Verify: C3 : C_(2^k) with inversion action — normality degree (2k+1)/(2k+4).
outfile := "conjecture/gap/verify_nsub16c.csv";
PrintTo(outfile, "");

for k in [3..8] do
  n2 := 2^k;
  C3 := CyclicGroup(IsPcGroup, 3);
  C2k := CyclicGroup(IsPcGroup, n2);
  A := AutomorphismGroup(C3);
  inv := First(Elements(A), x -> Order(x) = 2);
  hom := GroupHomomorphismByImages(C2k, A, [C2k.1], [inv]);
  G := SemidirectProduct(C2k, hom, C3);
  # count subgroups and normal subgroups
  cls := ConjugacyClassesSubgroups(G);
  nsub := 0; nnorm := 0;
  for c in cls do
    H := Representative(c);
    sz := Size(c);
    nsub := nsub + sz;
    if IsNormal(G, H) then nnorm := nnorm + sz; fi;
  od;
  # identify library id if possible
  idstr := "na";
  if Size(G) <= 2048 then
    id := IdSmallGroup(G);
    idstr := Concatenation(String(id[1]), ",", String(id[2]));
  fi;
  AppendTo(outfile, "c3sc", String(n2),
    "\tk=", String(k),
    "\torder=", String(Size(G)),
    "\tnsub=", String(nsub),
    "\tnnorm=", String(nnorm),
    "\tratio=", String(nnorm), "/", String(nsub),
    "\tpred=", String(2*k+1), "/", String(2*k+4),
    "\tmatch=", String(nnorm*(2*k+4) = nsub*(2*k+1)),
    "\tnilpotent=", String(IsNilpotentGroup(G)),
    "\tid=", idstr, "\n");
od;
Print("done\n");
