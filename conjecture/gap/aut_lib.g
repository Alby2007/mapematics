# aut_lib.g — compute |Aut(G)| with per-group error tolerance
# driver sets IDSFILE, OUTFILE like compute_lib
AutOne := function(o, i, out)
  local G, a, row;
  G := SmallGroup(o, i);
  a := "";
  # groups of order >2000 are in stress only; still try
  a := Size(AutomorphismGroup(G));
  row := Concatenation(String(o), ",", String(i), ",", String(a), "\n");
  WriteAll(out, row);
end;

AutRange := function()
  local line, parts, outs;
  outs := OutputTextFile(OUTFILE, false);
  WriteAll(outs, "order,idx,aut_order\n");
  for line in SplitString(ReadAll(InputTextFile(ValueGlobal("IDSFILE"))), "\n") do
    line := Chomp(line);
    if Length(line) > 2 then
      parts := SplitString(line, ",");
      AutOne(EvalString(parts[1]), EvalString(parts[2]), outs);
    fi;
  od;
  CloseStream(outs);
end;

AutRange();
