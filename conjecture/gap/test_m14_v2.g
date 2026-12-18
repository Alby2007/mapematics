# M_{2^14} as semidirect product C_8192 . <x -> x^4097> C2, orders via conjugacy classes
C := CyclicGroup(IsPermGroup, 2^13);
A := AutomorphismGroup(C);
inv := 0; g := MinimalGeneratingSet(C)[1];
for au in Elements(A) do
  if Order(au) = 2 and Image(au, g) = g^(1+2^12) then inv := au; break; fi;
od;
Print("found automorphism: ", inv <> 0, "\n");
K := Group(inv);
hom := GroupHomomorphismByImages(K, A, [inv], [inv]);
S := SemidirectProduct(K, hom, C);
Print("order: ", Size(S), "\n");
Print("abelian: ", IsAbelian(S), "\n");
cl := ConjugacyClasses(S);
Print("n classes: ", Length(cl), "\n");
ords := Set(List(cl, c -> Order(Representative(c))));
Print("n distinct orders: ", Length(ords), "\n");
Print("max order: ", Maximum(ords), " = 2^13: ", Maximum(ords) = 2^13, "\n");
Print("all powers present: ", ForAll([0..13], j -> 2^j in ords), "\n");
Print("distinct orders: ", ords, "\n");
Print("ratio 14/15 exceeds 13/14: ", Length(ords)*14 > 13*15, "\n");
Print("nilpotency class: ", NilpotencyClassOfGroup(S), "\n");
Print("metabelian (derived length 2): ", DerivedLength(S), "\n");
quit;
