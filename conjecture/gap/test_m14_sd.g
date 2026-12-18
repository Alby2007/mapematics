# M_{2^14} as semidirect product C_{8192} . <x -> x^4097> C2
C := CyclicGroup(IsPermGroup, 2^13);
A := AutomorphismGroup(C);
# find the automorphism g -> g^4097 (an involution)
elts := Elements(A);
inv := 0;
for au in elts do
  if Order(au) = 2 then
    g := MinimalGeneratingSet(C)[1];
    if Image(au, g) = g^4097 then inv := au; fi;
  fi;
od;
if inv = 0 then Print("autos not checked by image; fallback\n"); fi;
K := Group(inv);
hom := GroupHomomorphismByImages(K, A, [inv], [inv]);
S := SemidirectProduct(K, hom, C);
Print("order: ", Size(S), "\n");
Print("abelian: ", IsAbelian(S), "\n");
Print("exponent: ", Exponent(S), "\n");
ords := Set(List(Elements(S), Order));
Print("n distinct orders: ", Length(ords), "\n");
Print("max order: ", Maximum(ords), " = 2^13? ", Maximum(ords) = 2^13, "\n");
allpow := ForAll([0..13], j -> 2^j in ords);
Print("all powers 1..2^13 present: ", allpow, "\n");
tau := Length(DivisorsInt(2^14));
Print("tau: ", tau, " ratio: ", Length(ords), "/", tau, "\n");
Print("exceeds 13/14: ", Length(ords)*14 > 13*tau, "\n");
Print("nilpotency class: ", NilpotencyClassOfGroup(S), "\n");
quit;
