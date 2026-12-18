# M_{2^14}: C_8192 (pc) semidirect C2 acting as x -> x^4097. Then cross-check vs pair arithmetic.
C := CyclicGroup(IsPcGroup, 2^13);
A := AutomorphismGroup(C);
inv := 0; g := MinimalGeneratingSet(C)[1];
for au in Elements(A) do
  if Order(au) = 2 and Image(au, g) = g^(1+2^12) then inv := au; break; fi;
od;
Print("found automorphism: ", inv <> 0, "\n");
C2 := CyclicGroup(IsPcGroup, 2);
hom := GroupHomomorphismByImages(C2, A, [GeneratorsOfGroup(C2)[1]], [inv]);
S := SemidirectProduct(C2, hom, C);
Print("order: ", Size(S), "\n");
Print("abelian: ", IsAbelian(S), "\n");
cl := ConjugacyClasses(S);
ords := Set(List(cl, c -> Order(Representative(c))));
Print("n distinct orders: ", Length(ords), "\n");
Print("max order: ", Maximum(ords), " is 2^13: ", Maximum(ords) = 2^13, "\n");
Print("all powers 1..2^13 present: ", ForAll([0..13], j -> 2^j in ords), "\n");
Print("ratio 14/15 exceeds 13/14: ", Length(ords)*14 > 13*15, "\n");
Print("nilpotency class: ", NilpotencyClassOfGroup(S), " derived length: ", DerivedLength(S), "\n");
quit;
