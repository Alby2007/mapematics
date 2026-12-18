# verify19_lib.g — exact vacuity screen for the encoded Brief 19 inputs.
# Drivers call RunVerify19Chunk(order, start, count, aaiOut, thm9Out, thm31Out).

V19_BoolString := function(b)
  if b then return "true"; else return "false"; fi;
end;

V19_PsiCyclic := function(n)
  local d, s;
  s := 0;
  for d in DivisorsInt(n) do
    s := s + d * Phi(d);
  od;
  return s;
end;

V19_HlmF := function(q)
  return (q^4 + q^3 - q^2 + 1) / (q^5 + 1);
end;

V19_IsComplement := function(G, P, F)
  return Size(Intersection(P, F)) = 1 and Size(P) * Size(F) = Size(G);
end;

V19_JoinPositions := function(xs)
  local s, j;
  if Length(xs) = 0 then
    return "";
  fi;
  s := String(xs[1]);
  for j in [2..Length(xs)] do
    s := Concatenation(s, ";", String(xs[j]));
  od;
  return s;
end;

V19_FindPowerExponent := function(b, c, r)
  local k;
  for k in [0..r-1] do
    if b^k = c then
      return k;
    fi;
  od;
  return fail;
end;

# Search for explicit a, b, y, alpha, k witnesses for the internal Lean
# PrimeIndexCase3 definition.  Positions returned in the record refer to
# Elements(P) for a and b and to Elements(F) for y.
V19_SearchCase3 := function(G, P, F, r)
  local psize, alpha, ordA, invs, elsP, elsF, ygens, y, fixedA, eigs,
        b, c, B, kk, a, A, inter, gen, pair;
  if not IsCyclic(F) then
    return rec(found := false, reason := "f_not_cyclic");
  fi;
  psize := Size(P);
  alpha := LogInt(psize, r);
  if r^alpha <> psize then
    return rec(found := false, reason := "p_order_not_r_power");
  fi;
  if alpha <= 1 then
    return rec(found := false, reason := "alpha_le_1");
  fi;
  ordA := r^(alpha - 1);

  # These two shape tests are necessary consequences of the requested
  # decomposition and are used only as search filters.
  if not IsAbelian(P) then
    return rec(found := false, reason := "p_not_abelian");
  fi;
  invs := SortedList(AbelianInvariants(P));
  if invs <> SortedList([r, ordA]) then
    return rec(found := false, reason := "wrong_abelian_invariants");
  fi;

  elsP := Elements(P);
  elsF := Elements(F);
  ygens := Filtered(elsF, z -> Order(z) = Size(F));

  for y in ygens do
    if GcdInt(Order(y), r) <> 1 then
      continue;
    fi;

    fixedA := Filtered(elsP, z -> Order(z) = ordA and y * z * y^-1 = z);
    eigs := [];
    for b in elsP do
      if Order(b) <> r then
        continue;
      fi;
      c := y * b * y^-1;
      B := Group(b);
      if not (c in B) then
        continue;
      fi;
      kk := V19_FindPowerExponent(b, c, r);
      if kk = fail or kk = 1 then
        continue;
      fi;
      Add(eigs, [b, kk]);
    od;

    for a in fixedA do
      A := Group(a);
      for pair in eigs do
        b := pair[1];
        kk := pair[2];
        B := Group(b);
        inter := Intersection(A, B);
        if Size(inter) <> 1 then
          continue;
        fi;
        gen := Group(a, b);
        if Size(gen) <> psize then
          continue;
        fi;
        if a * b <> b * a then
          continue;
        fi;
        if y * b * y^-1 <> b^kk then
          continue;
        fi;
        return rec(
          found := true,
          alpha := alpha,
          k := kk,
          order_a := Order(a),
          order_b := Order(b),
          order_y := Order(y),
          a_pos := Position(elsP, a),
          b_pos := Position(elsP, b),
          y_pos := Position(elsF, y)
        );
      od;
    od;
  od;
  return rec(found := false, reason := "no_explicit_witnesses");
end;

V19_AAI_HEADER := "order,idx,psi,psic,is_cyclic,aai_ok,strict_noncyclic_ok\n";
V19_THM9_HEADER := "order,idx,minfac,is_cyclic,psi_ratio,hlmf,applicable,thm9_ok\n";
V19_THM31_HEADER := "order,idx,r,qualifying_pairs,applicable,p_order,p_normal,p_cyclic,nilpotent,complement_reps,cyclic_complement_exists,case3_needed,case3_found,case3_alpha,case3_k,case3_a_pos,case3_b_pos,case3_y_pos,case3_reason,statement_ok,stronger_true_count,stronger_false_count,stronger_false_x_positions,statement_failure_x_positions,failure_reason\n";

V19_WriteVacuousThm31Row := function(o, i, r, out)
  WriteAll(out, Concatenation(
    String(o), ",", String(i), ",", String(r), ",0,false,,,,,,,,,,,,,,,true,0,0,,,\n"));
end;

V19_ScanGroup := function(o, i, aaiOut, thm9Out, thm31Out)
  local G, n, els, psi, x, ord, psic, cyc, aaiok, strictstr,
        primes, q, ratio, hf, app, t9str, r, target, xpositions,
        pos, P, pnormal, pcyclic, nilpotent, compreps, compcount,
        compcyclic, F, cand, case3needed, case3res, statementok,
        failreason, xord, complementorder, exponent, kgen, K, strongcomp,
        alphaout, kout, aposout, bposout, yposout, reasonout,
        strongtrue, strongfalse, strongfalsepos, failpositions, row;
  G := SmallGroup(o, i);
  n := Size(G);
  els := Elements(G);
  psi := 0;
  primes := PrimeDivisors(n);
  if Length(primes) = 0 then
    r := 0;
    target := -1;
  else
    r := primes[Length(primes)];
    target := n / r;
  fi;
  xpositions := [];
  for pos in [1..Length(els)] do
    x := els[pos];
    ord := Order(x);
    psi := psi + ord;
    if target <> -1 and ord = target then
      Add(xpositions, pos);
    fi;
  od;

  psic := V19_PsiCyclic(n);
  cyc := IsCyclic(G);
  aaiok := psi <= psic;
  if cyc then
    strictstr := "";
  else
    strictstr := V19_BoolString(psi < psic);
  fi;
  WriteAll(aaiOut, Concatenation(
    String(o), ",", String(i), ",", String(psi), ",", String(psic), ",",
    V19_BoolString(cyc), ",", V19_BoolString(aaiok), ",", strictstr, "\n"));

  if Length(primes) = 0 then
    WriteAll(thm9Out, Concatenation(
      String(o), ",", String(i), ",,", V19_BoolString(cyc), ",,,false,\n"));
  else
    q := primes[1];
    ratio := psi / psic;
    hf := V19_HlmF(q);
    app := not cyc;
    if app then
      t9str := V19_BoolString(ratio <= hf);
    else
      t9str := "";
    fi;
    WriteAll(thm9Out, Concatenation(
      String(o), ",", String(i), ",", String(q), ",", V19_BoolString(cyc), ",",
      String(ratio), ",", String(hf), ",", V19_BoolString(app), ",", t9str, "\n"));
  fi;

  if Length(xpositions) = 0 then
    V19_WriteVacuousThm31Row(o, i, r, thm31Out);
    return;
  fi;

  P := SylowSubgroup(G, r);
  pnormal := IsNormal(G, P);
  pcyclic := IsCyclic(P);
  nilpotent := IsNilpotentGroup(G);
  compreps := [];
  compcount := 0;
  compcyclic := false;
  F := fail;

  if pnormal then
    if Size(P) = n then
      compreps := [TrivialSubgroup(G)];
    else
      compreps := ComplementClassesRepresentatives(G, P);
    fi;
    compcount := Length(compreps);
    for cand in compreps do
      if V19_IsComplement(G, P, cand) and IsCyclic(cand) then
        compcyclic := true;
        F := cand;
        break;
      fi;
    od;
  fi;

  case3needed := pnormal and compcyclic and (not pcyclic) and (not nilpotent);
  case3res := rec(found := false, reason := "not_needed");
  if case3needed then
    case3res := V19_SearchCase3(G, P, F, r);
  fi;

  statementok := pnormal and compcyclic and
                 (pcyclic or nilpotent or case3res.found);
  if statementok then
    failreason := "";
  elif not pnormal then
    failreason := "no_normal_sylow";
  elif not compcyclic then
    failreason := "no_cyclic_complement";
  elif case3needed and not case3res.found then
    failreason := Concatenation("case3_", case3res.reason);
  else
    failreason := "trichotomy_false";
  fi;

  if case3res.found then
    alphaout := String(case3res.alpha);
    kout := String(case3res.k);
    aposout := String(case3res.a_pos);
    bposout := String(case3res.b_pos);
    yposout := String(case3res.y_pos);
    reasonout := "";
  elif case3needed then
    alphaout := "";
    kout := "";
    aposout := "";
    bposout := "";
    yposout := "";
    reasonout := case3res.reason;
  else
    alphaout := "";
    kout := "";
    aposout := "";
    bposout := "";
    yposout := "";
    reasonout := "";
  fi;

  strongtrue := 0;
  strongfalse := 0;
  strongfalsepos := [];
  for pos in xpositions do
    x := els[pos];
    xord := Order(x);
    complementorder := QuoInt(n, Size(P));
    strongcomp := false;
    if xord mod complementorder = 0 then
      exponent := QuoInt(xord, complementorder);
      kgen := x^exponent;
      K := Group(kgen);
      strongcomp := V19_IsComplement(G, P, K);
    fi;
    if strongcomp then
      strongtrue := strongtrue + 1;
    else
      strongfalse := strongfalse + 1;
      Add(strongfalsepos, pos);
    fi;
  od;

  if statementok then
    failpositions := "";
  else
    failpositions := V19_JoinPositions(xpositions);
  fi;

  row := Concatenation(
    String(o), ",", String(i), ",", String(r), ",", String(Length(xpositions)), ",true,",
    String(Size(P)), ",", V19_BoolString(pnormal), ",", V19_BoolString(pcyclic), ",",
    V19_BoolString(nilpotent), ",", String(compcount), ",",
    V19_BoolString(compcyclic), ",", V19_BoolString(case3needed), ",",
    V19_BoolString(case3res.found), ",",
    alphaout, ",", kout, ",", aposout, ",", bposout, ",", yposout, ",",
    reasonout, ",", V19_BoolString(statementok), ",",
    String(strongtrue), ",", String(strongfalse), ",",
    V19_JoinPositions(strongfalsepos), ",", failpositions, ",", failreason, "\n");
  WriteAll(thm31Out, row);
end;

RunVerify19Chunk := function(o, start, count, aaiFile, thm9File, thm31File)
  local aaiOut, thm9Out, thm31Out, i;
  aaiOut := OutputTextFile(aaiFile, false);
  thm9Out := OutputTextFile(thm9File, false);
  thm31Out := OutputTextFile(thm31File, false);
  WriteAll(aaiOut, V19_AAI_HEADER);
  WriteAll(thm9Out, V19_THM9_HEADER);
  WriteAll(thm31Out, V19_THM31_HEADER);
  for i in [start..start + count - 1] do
    V19_ScanGroup(o, i, aaiOut, thm9Out, thm31Out);
  od;
  CloseStream(aaiOut);
  CloseStream(thm9Out);
  CloseStream(thm31Out);
end;

RunVerify19Ids := function(idsfile, aaiFile, thm9File, thm31File)
  local aaiOut, thm9Out, thm31Out, inp, line, parts;
  aaiOut := OutputTextFile(aaiFile, false);
  thm9Out := OutputTextFile(thm9File, false);
  thm31Out := OutputTextFile(thm31File, false);
  WriteAll(aaiOut, V19_AAI_HEADER);
  WriteAll(thm9Out, V19_THM9_HEADER);
  WriteAll(thm31Out, V19_THM31_HEADER);
  inp := InputTextFile(idsfile);
  while true do
    line := ReadLine(inp);
    if line = fail then
      break;
    fi;
    line := Chomp(line);
    if Length(line) < 2 then
      continue;
    fi;
    parts := SplitString(line, ",");
    V19_ScanGroup(EvalString(parts[1]), EvalString(parts[2]), aaiOut, thm9Out, thm31Out);
  od;
  CloseStream(inp);
  CloseStream(aaiOut);
  CloseStream(thm9Out);
  CloseStream(thm31Out);
end;
