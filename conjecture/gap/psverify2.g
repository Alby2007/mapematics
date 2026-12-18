# C3 : Q8 with C3 normal: action of Q8 on C3 factors through inversion
# construct as (C3 x Q8) subgroup or directly via semidirect with kernel
# simplest: all order-24 groups, compute psi and d, find which match paper values
out := OutputTextFile("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/ps_verify24.csv", false);
PrintTo(out, "id,d,psi,psiC,ratio,struct\n");
psiC := Sum(List(Elements(CyclicGroup(24)), Order));
for i in [1..NrSmallGroups(24)] do
  G := SmallGroup(24, i);
  d := Length(MinimalGeneratingSet(G));
  ps := Sum(List(Elements(G), Order));
  PrintTo(out, "[24,", i, "],", d, ",", ps, ",", psiC, ",", ps/psiC, ",", StructureDescription(G), "\n");
od;
Print("done\n");
quit;
