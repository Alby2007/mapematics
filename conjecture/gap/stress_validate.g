Read("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/stress_lib.g");
specs := [
  "mod,2,4", "mod,2,5", "mod,2,6", "mod,3,3", "mod,3,4", "mod,5,3",
  "dih,16", "dih,32", "dih,64",
  "quat,16", "quat,32", "quat,64",
  "sd,4", "sd,5", "sd,6",
  "semi,2,2", "semi,2,3", "semi,3,2",
  "frob,7,3", "frob,13,3", "frob,11,5",
  "heis,3", "heis,5",
  "extra,2,+", "extra,2,-", "extra,3,+", "extra,3,-",
  "s3|cycl,4", "a4|cycl,3", "dih,10", "dih,14"
];
ValidateOne := function(spec, out)
  local G, idstr, elts, inv2, psi, distinctOrders, x, cnt, k, z, gp, nc, dl;
  G := BuildGroup(spec);
  if Size(G) <= 2048 then idstr := String(IdGroup(G)); else idstr := "out-of-library"; fi;
  elts := Elements(G);
  inv2 := 0; psi := 0; distinctOrders := [];
  for x in elts do
    cnt := Order(x);
    psi := psi + cnt;
    if cnt = 2 then inv2 := inv2 + 1; fi;
    if not (cnt in distinctOrders) then Add(distinctOrders, cnt); fi;
  od;
  k := NrConjugacyClasses(G); z := Size(Centre(G)); gp := Size(DerivedSubgroup(G));
  if IsNilpotentGroup(G) then nc := NilpotencyClassOfGroup(G); else nc := 99; fi;
  if IsSolvableGroup(G) then dl := DerivedLength(G); else dl := 99; fi;
  WriteAll(out, Concatenation(spec, "\t", idstr, "\t", String(Size(G)), ",",
    String(k), ",", String(z), ",", String(gp), ",", String(Length(distinctOrders)), ",",
    String(inv2), ",", String(psi), ",", String(Exponent(G)), ",", String(nc), ",", String(dl), "\n"));
end;
RunValidate := function()
  local out, spec;
  out := OutputTextFile("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/validate_out.csv", false);
  WriteAll(out, "spec\tid\tsize,k,z,gprime,nord,inv2,psi,exp,nc,dl\n");
  for spec in specs do ValidateOne(spec, out); od;
  CloseStream(out);
end;
RunValidate();
quit;
