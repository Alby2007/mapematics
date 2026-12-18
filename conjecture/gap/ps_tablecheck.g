Read("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/stress_lib.g");
# generation rank + key properties for representatives of each PS family with psi' > 15/43
# families are parameter-monotone; test small and large parameter representatives
tests := [
  # two-parameter family C_{3^(b-1)} x (C3 . C2^a): b >= 2 members are the d-risk
  ["cycl,3|semiu,3,2,2", "C3 x D6 (a=1,b=2)"],
  ["cycl,9|semiu,3,2,2", "C9 x D6 (a=1,b=3)"],
  ["cycl,3|semiu,3,2,4", "C3 x (C3.C4) (a=2,b=2)"],
  ["cycl,9|semiu,3,2,8", "C9 x (C3.C8) (a=3,b=3)"],
  ["semiu,3,2,2", "D6 (a=1,b=1)"],
  # (C2^2) . C3^b series: action through order 3
  ["frobpow,2,2,3", "A4 (b=1)"],
  # C_{2^(a-1)} x D6
  ["cycl,2|lib,6,1", "C2 x D6 (a=2)"],
  ["cycl,4|lib,6,1", "C4 x D6 (a=3)"],
  ["cycl,16|lib,6,1", "C16 x D6 (a=5)"],
  # C3 . M_{2^a}
  ["semiu,3,2,2|mod,2,4", "wrong-shape placeholder"]
];
Check := function(spec, label, out)
  local G, dg;
  G := BuildGroup(spec);
  dg := Length(MinimalGeneratingSet(G));
  WriteAll(out, Concatenation(label, "\t", spec, "\torder ", String(Size(G)),
    "\td ", String(dg), "\tnilp ", String(IsNilpotentGroup(G)),
    "\tmetabelian dl ", String(DerivedLength(G)), "\n"));
end;
out := OutputTextFile("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/ps_check_out.txt", false);
for t in tests do
  if t[1] <> "semiu,3,2,2|mod,2,4" then Check(t[1], t[2], out); fi;
od;
# C3 . M_{2^a} needs custom: C3 semidirect over modular — skip if hard; note
# sporadic table-2 groups: d-check directly from library
spor := [[8,4],[8,3],[16,9],[24,11],[16,8],[20,3],[8,5],[60,6],[16,7],[44,3],[40,10],[32,20],[24,3]];
for id in spor do
  local G, dg;
  G := SmallGroup(id[1], id[2]);
  dg := Length(MinimalGeneratingSet(G));
  WriteAll(out, Concatenation("sporadic\t", String(id), "\td ", String(dg),
    "\tab ", String(IsAbelianGroup(G)), "\n"));
od;
CloseStream(out);
quit;
