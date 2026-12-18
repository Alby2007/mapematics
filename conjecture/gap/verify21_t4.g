# T4 structure descriptions for Brief 21.
Verify21Describe := function(idsfile, outfile)
  local lines, out, line, parts, o, i, G, desc, comps;
  lines := ReadAsFile(idsfile);
  out := OutputTextFile(outfile, false);
  for line in SplitString(lines, "\n") do
    if Length(line) = 0 then continue; fi;
    parts := SplitString(line, ",");
    o := Int(parts[1]);
    i := Int(parts[2]);
    G := SmallGroup(o, i);
    desc := StructureDescription(G);
    WriteLine(out, Concatenation(String(o), ",", String(i), ",", desc));
  od;
  CloseStream(out);
end;
