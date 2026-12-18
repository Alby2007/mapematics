# M_{2^14} via fp -> pc conversion; orders via conjugacy class representatives
F := FreeGroup("a","b");
a := F.1; b := F.2;
G := F / [ a^(2^13), b^2, b*a*b^(-1)*a^(-(1+2^12)) ];
P := PcGroupFpGroup(G);
Print("order: ", Size(P), "\n");
Print("abelian: ", IsAbelian(P), "\n");
cl := ConjugacyClasses(P);
Print("n classes: ", Length(cl), "\n");
ords := Set(List(cl, c -> Order(Representative(c))));
Print("n distinct orders: ", Length(ords), "\n");
Print("max order: ", Maximum(ords), "\n");
allpow := ForAll([0..13], j -> 2^j in ords);
Print("all powers 2^0..2^13 present: ", allpow, "\n");
Print("orders sorted: ", ords, "\n");
tau := 15;
Print("ratio: ", Length(ords), "/", tau, " exceeds 13/14: ", Length(ords)*14 > 13*tau, "\n");
Print("class: ", NilpotencyClassOfGroup(P), "\n");
quit;
