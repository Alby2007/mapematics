# probe constructors
C := CyclicGroup(IsPcGroup, 8);
A := AutomorphismGroup(C);
Print("aut order c8: ", Size(A), "\n");
# test extraspecial signatures
E1 := ExtraspecialGroup(IsPcGroup, 27, '+');
Print("extra 27 +: order ", Size(E1), " exp ", Exponent(E1), "\n");
E2 := ExtraspecialGroup(IsPcGroup, 27, '-');
Print("extra 27 -: order ", Size(E2), " exp ", Exponent(E2), "\n");
E3 := ExtraspecialGroup(IsPcGroup, 32, '+');
Print("extra 32 +: order ", Size(E3), "\n");
Q := QuaternionGroup(IsPcGroup, 32);
Print("Q32 order: ", Size(Q), " id: ", IdGroup(Q), "\n");
Q2 := QuaternionGroup(IsPcGroup, 2^13);
Print("Q2^13 order: ", Size(Q2), "\n");
quit;
