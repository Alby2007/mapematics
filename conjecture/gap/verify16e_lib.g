# verify16e_lib.g — exact structural checks for Brief 16e.
# Drivers call RunT1Ids / RunT4Ids / RunEqualityIds with explicit ID CSV files.

V16E_BoolString := function(b)
  if b then return "true"; else return "false"; fi;
end;

V16E_PsiSum := function(H)
  local x, s;
  s := 0;
  for x in Elements(H) do
    s := s + Order(x);
  od;
  return s;
end;

V16E_PsiCyclic := function(n)
  local d, s;
  s := 0;
  for d in DivisorsInt(n) do
    s := s + d * Phi(d);
  od;
  return s;
end;

V16E_T1_HEADER := "order,idx,r,p_order,p_cyclic,p_normal,f_order,z_order,action_nontrivial,psiG,psiP,psiZ,psiF,psiFminusZ,rhs,formula_match\n";

V16E_ScanT1One := function(o, i, out)
  local G, n, primes, r, P, pcyc, pnorm, comps, F, cent,
        psiG, psiP, psiZ, psiF, fmz, rhs, action, row;
  G := SmallGroup(o, i);
  n := Size(G);
  primes := PrimeDivisors(n);
  if Length(primes) = 0 then
    return;
  fi;
  r := primes[Length(primes)];
  P := SylowSubgroup(G, r);
  pcyc := IsCyclic(P);
  pnorm := IsNormal(G, P);
  if not (pcyc and pnorm) then
    return;
  fi;

  if Size(P) = n then
    F := TrivialSubgroup(G);
  else
    comps := ComplementClassesRepresentatives(G, P);
    if Length(comps) = 0 then
      Error("no complement found for SmallGroup(", o, ",", i, ")");
    fi;
    F := comps[1];
  fi;
  cent := Centralizer(F, P);

  psiG := V16E_PsiSum(G);
  psiP := V16E_PsiSum(P);
  psiZ := V16E_PsiSum(cent);
  psiF := V16E_PsiSum(F);
  fmz := psiF - psiZ;
  rhs := psiP * psiZ + Size(P) * fmz;
  action := Size(cent) <> Size(F);

  row := Concatenation(
    String(o), ",", String(i), ",", String(r), ",", String(Size(P)), ",",
    V16E_BoolString(pcyc), ",", V16E_BoolString(pnorm), ",",
    String(Size(F)), ",", String(Size(cent)), ",", V16E_BoolString(action), ",",
    String(psiG), ",", String(psiP), ",", String(psiZ), ",", String(psiF), ",",
    String(fmz), ",", String(rhs), ",", V16E_BoolString(psiG = rhs), "\n");
  WriteAll(out, row);
end;

RunT1Ids := function(idsfile, outfile)
  local out, inp, line, parts;
  out := OutputTextFile(outfile, false);
  WriteAll(out, V16E_T1_HEADER);
  inp := InputTextFile(idsfile);
  while true do
    line := ReadLine(inp);
    if line = fail then break; fi;
    line := Chomp(line);
    if Length(line) < 2 then continue; fi;
    parts := SplitString(line, ",");
    V16E_ScanT1One(EvalString(parts[1]), EvalString(parts[2]), out);
  od;
  CloseStream(inp);
  CloseStream(out);
end;

V16E_T4_HEADER := "order,idx,r,psi,psic,sylow_cyclic,sylow_normal,max_element_order,min_cyclic_index,index_lt_2r,r_divides_index,nilpotent\n";

V16E_ScanT4One := function(o, i, out)
  local G, n, primes, r, P, pcyc, pnorm, x, ord, maxord, psi,
        minindex, row;
  G := SmallGroup(o, i);
  n := Size(G);
  primes := PrimeDivisors(n);
  if Length(primes) = 0 then
    return;
  fi;
  r := primes[Length(primes)];
  P := SylowSubgroup(G, r);
  pcyc := IsCyclic(P);
  pnorm := IsNormal(G, P);
  maxord := 1;
  psi := 0;
  for x in Elements(G) do
    ord := Order(x);
    psi := psi + ord;
    if ord > maxord then maxord := ord; fi;
  od;
  minindex := n / maxord;
  row := Concatenation(
    String(o), ",", String(i), ",", String(r), ",", String(psi), ",",
    String(V16E_PsiCyclic(n)), ",",
    V16E_BoolString(pcyc), ",", V16E_BoolString(pnorm), ",",
    String(maxord), ",", String(minindex), ",",
    V16E_BoolString(minindex < 2*r), ",", V16E_BoolString(minindex mod r = 0), ",",
    V16E_BoolString(IsNilpotentGroup(G)), "\n");
  WriteAll(out, row);
end;

RunT4Ids := function(idsfile, outfile)
  local out, inp, line, parts;
  out := OutputTextFile(outfile, false);
  WriteAll(out, V16E_T4_HEADER);
  inp := InputTextFile(idsfile);
  while true do
    line := ReadLine(inp);
    if line = fail then break; fi;
    line := Chomp(line);
    if Length(line) < 2 then continue; fi;
    parts := SplitString(line, ",");
    V16E_ScanT4One(EvalString(parts[1]), EvalString(parts[2]), out);
  od;
  CloseStream(inp);
  CloseStream(out);
end;

V16E_EQ_HEADER := "order,idx,m,gcd_m_63,isomorphic_to_target_form\n";

RunEqualityIds := function(idsfile, outfile)
  local out, inp, line, parts, o, i, G, base, m, iso, H, isiso, gcdm;
  out := OutputTextFile(outfile, false);
  WriteAll(out, V16E_EQ_HEADER);
  inp := InputTextFile(idsfile);
  base := SmallGroup(63, 1);
  while true do
    line := ReadLine(inp);
    if line = fail then break; fi;
    line := Chomp(line);
    if Length(line) < 2 then continue; fi;
    parts := SplitString(line, ",");
    o := EvalString(parts[1]);
    i := EvalString(parts[2]);
    G := SmallGroup(o, i);
    isiso := false;
    m := 0;
    gcdm := 0;
    if o mod 63 = 0 then
      m := QuoInt(o, 63);
      gcdm := GcdInt(m, 63);
      H := DirectProduct(base, CyclicGroup(IsPcGroup, m));
      iso := IsomorphismGroups(G, H);
      isiso := iso <> fail;
    fi;
    WriteAll(out, Concatenation(
      String(o), ",", String(i), ",", String(m), ",", String(gcdm), ",",
      V16E_BoolString(isiso), "\n"));
  od;
  CloseStream(inp);
  CloseStream(out);
end;
