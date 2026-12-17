Read("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/compute_lib.g");
# isoclinism stress: G x A for every group of order <= 64, A in fixed list.
# chunk index CHUNK selects a slice of the product list; order<=64 ids enumerated here.
AbelianFactors := function()
  return [CyclicGroup(2), CyclicGroup(3), CyclicGroup(4), CyclicGroup(5),
          CyclicGroup(7), ElementaryAbelianGroup(4), CyclicGroup(8)];
end;

IsoPairs := function()
  local pairs, o, i, a;
  pairs := [];
  for o in [2..64] do
    for i in [1..NrSmallGroups(o)] do
      for a in [1..7] do
        Add(pairs, [o, i, a]);
      od;
    od;
  od;
  return pairs;
end;

RunIso := function()
  local pairs, per, start, stop, k, trip, G, A, GAxA, outs, tag;
  pairs := IsoPairs();
  per := 200;
  start := (CHUNK-1)*per + 1;
  stop := Minimum(Length(pairs), CHUNK*per);
  if start > Length(pairs) then return; fi;
  outs := OutputTextFile(OUTFILE, false);
  WriteAll(outs, HEADER);
  for k in [start..stop] do
    trip := pairs[k];
    G := SmallGroup(trip[1], trip[2]);
    A := AbelianFactors()[trip[3]];
    GAxA := DirectProduct(G, A);
    tag := 100000 + k;
    ComputeDirect(GAxA, Size(GAxA), tag, outs);
  od;
  CloseStream(outs);
end;

RunIso();
QUIT;
