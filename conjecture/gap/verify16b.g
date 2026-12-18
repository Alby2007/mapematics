# Brief 16b GAP verification: case lists and sharpness for proofs 1-2.
IsSquarefreeInt := function(n)
  local f;
  f := Collected(FactorsInt(n));
  return ForAll(f, p -> p[2] = 1);
end;
outfile := "conjecture/gap/verify16b.csv";
PrintTo(outfile, "");

# 1. Non-abelian groups of order <= 11: should be exactly S3(6), D8(8), Q8(8), D10(10).
na := [];
for n in [2..11] do
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n,i);
    if not IsAbelian(G) then
      Add(na, Concatenation(String(n),",",String(i)));
    fi;
  od;
od;
AppendTo(outfile, "nonabelian_le11\t", JoinStringsWithSeparator(na, ";"), "\n");

# 2. Nonabelian ones of order <= 11 that are nilpotent of class 2: D8 and Q8.
for pair in [[6,1],[8,3],[8,4],[10,1]] do
  G := SmallGroup(pair[1],pair[2]);
  cl := "na";
  if IsNilpotentGroup(G) then cl := String(NilpotencyClassOfGroup(G)); fi;
  Q := G/Center(G);
  AppendTo(outfile, "casecheck\t", pair[1], ",", pair[2],
    "\tnilclass=", cl,
    "\tindexGZ=", String(Index(G,Center(G))),
    "\tderlen=", String(DerivedLength(G)),
    "\tcentralquot_order=", String(Size(Q)), "\n");
od;

# 3. Sharpness: SL(2,3) has center order 2, index 12, derived length 3.
S := SL(2,3);
AppendTo(outfile, "sl23\tz=", String(Size(Center(S))),
  "\tindex=", String(Index(S,Center(S))),
  "\tderlen=", String(DerivedLength(S)),
  "\tcoprime_echo_expected_zratio=1/12\n");

# 4. Spot-check proof 2 mechanism: squarefree noncyclic groups of order <= 255
#    — count how many have ratio > 3/4 (expect 0) and how many exactly 3/4.
cnt_above := 0; cnt_at := 0; cnt_below := 0; cnt_total := 0;
for n in [2..255] do
  if not IsSquarefreeInt(n) then continue; fi;
  tau := Length(DivisorsInt(n));
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n,i);
    if IsCyclic(G) then continue; fi;
    cnt_total := cnt_total + 1;
    nord := Length(Set(List(Elements(G), Order)));
    r := nord / tau;
    if 4*nord > 3*tau then cnt_above := cnt_above + 1;
    elif 4*nord = 3*tau then cnt_at := cnt_at + 1;
    else cnt_below := cnt_below + 1; fi;
  od;
od;
AppendTo(outfile, "proof2_squarefree_le255\ttotal_noncyclic=", cnt_total,
  "\tabove3/4=", cnt_above, "\tat3/4=", cnt_at, "\tbelow=", cnt_below, "\n");

# 5. Same sweep for proof 1 over all groups of order <= 255:
#    |G:Z| <= 11 must imply derived length <= 2.
bad := 0; tot := 0; dist := [];
for n in [2..255] do
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n,i);
    z := Size(Center(G));
    if n / z <= 11 then
      tot := tot + 1;
      if DerivedLength(G) > 2 then
        bad := bad + 1;
        Add(dist, Concatenation(String(n),",",String(i)));
      fi;
    fi;
  od;
od;
AppendTo(outfile, "proof1_le255\ttested=", tot, "\tnonmetabelian=", bad,
  "\tviolations=", JoinStringsWithSeparator(dist,";"), "\n");

# 6. Q8 capability spot check: no group of order <= 255 has central quotient Q8.
cntq8 := 0;
for n in [2..255] do
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n,i);
    z := Size(Center(G));
    if n / z = 8 then
      Q := G/Center(G);
      if IdSmallGroup(Q) = [8,4] then cntq8 := cntq8 + 1; fi;
    fi;
  od;
od;
AppendTo(outfile, "q8_capability\tgroups_le255_with_central_quot_Q8=", cntq8, "\n");
Print("done\n");
