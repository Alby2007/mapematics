# Property verification for the refutation witness C3 : C128 (k=7), plus
# the whole family k in [3..8]: supersolvable/solvable/dl/Sylow normality.
outfile := "conjecture/gap/verify_nsub16c_props.csv";
PrintTo(outfile, "");
for k in [3..8] do
  n2 := 2^k;
  C3 := CyclicGroup(IsPcGroup, 3);
  C2k := CyclicGroup(IsPcGroup, n2);
  A := AutomorphismGroup(C3);
  inv := First(Elements(A), x -> Order(x) = 2);
  hom := GroupHomomorphismByImages(C2k, A, [C2k.1], [inv]);
  G := SemidirectProduct(C2k, hom, C3);
  syl2 := SylowSubgroup(G, 2);
  syl3 := SylowSubgroup(G, 3);
  AppendTo(outfile, "k", String(k),
    "\torder=", String(Size(G)),
    "\tsolvable=", String(IsSolvableGroup(G)),
    "\tsupersolvable=", String(IsSupersolvableGroup(G)),
    "\tderlen=", String(DerivedLength(G)),
    "\tsyl2_normal=", String(IsNormal(G, syl2)),
    "\tsyl3_normal=", String(IsNormal(G, syl3)),
    "\tabelian=", String(IsAbelian(G)),
    "\tnilpotent=", String(IsNilpotentGroup(G)),
    "\t2generated=", String(Length(MinimalGeneratingSet(G)) <= 2), "\n");
od;
Print("done\n");
