out := OutputTextFile("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/ps_verify.csv", false);
PrintTo(out, "name,id,d,psi,psiC,ratio\n");
Check := function(name, id)
  local G, d, ps, pc, r;
  G := SmallGroup(id[1], id[2]);
  d := Length(MinimalGeneratingSet(G));
  ps := Sum(List(Elements(G), Order));
  pc := Sum(List(Elements(CyclicGroup(Size(G))), Order));
  PrintTo(out, name, ",", id, ",", d, ",", ps, ",", pc, ",", ps/pc, "\n");
end;
Check("Q8", [8,4]);
Check("D8", [8,3]);
Check("Q16", [16,9]);
Check("SL23", [24,3]);
Check("SD16", [16,8]);
Check("D20", [20,4]);
Check("C2^3", [8,5]);
Print("done\n");
quit;
