Read("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/compute_lib.g");
outs := OutputTextFile("/mnt/c/Users/alber/CascadeProjects/maths/data/groups/stress.csv", false);
WriteAll(outs, HEADER);
DoOne := function(G, tag)  ComputeDirect(G, Size(G), tag, outs); end;
StressAll := function()
  local n, q;
  for n in [3..8] do
    DoOne(SymmetricGroup(n), 900+n);
    DoOne(AlternatingGroup(n), 950+n);
  od;
  for n in [4,5,6,7,8,9,10,16,32] do
    DoOne(DihedralGroup(2*n), 800+n);
  od;
  for n in [8,12,16,24,32,64] do
    DoOne(DicyclicGroup(n), 700+n);
  od;
  for q in [4,5,7,8,9,11] do
    DoOne(PSL(2,q), 600+q);
  od;
  DoOne(DirectProduct(SymmetricGroup(3),SymmetricGroup(3)), 501);
  DoOne(DirectProduct(AlternatingGroup(4),CyclicGroup(2)), 502);
  DoOne(DirectProduct(SymmetricGroup(3),CyclicGroup(4)), 503);
  DoOne(DirectProduct(SmallGroup(8,4),CyclicGroup(2)), 504);
  DoOne(DirectProduct(SmallGroup(8,3),CyclicGroup(2)), 505);
  DoOne(DirectProduct(AlternatingGroup(5),CyclicGroup(2)), 506);
  DoOne(DirectProduct(CyclicGroup(2),CyclicGroup(2),CyclicGroup(2)), 507);
  DoOne(DirectProduct(CyclicGroup(3),CyclicGroup(3),CyclicGroup(5)), 508);
  CloseStream(outs);
end;
StressAll();
QUIT;
