# Modular group M_{2^14} = <a,b | a^(2^13), b^2, bab^-1 = a^(1+2^12)>, order 16384
F := FreeGroup("a","b");
a := F.1; b := F.2;
rels := [ a^(2^13), b^2, b*a*b^(-1)*a^(-(1+2^12)) ];
G := F / rels;
Print("order: ", Size(G), "\n");
Print("abelian: ", IsAbelian(G), "\n");
Print("exponent: ", Exponent(G), "\n");
# distinct element orders
ords := Set(List(Elements(G), Order));
Print("distinct orders: ", ords, "\n");
Print("count: ", Length(ords), "\n");
tau := Length(DivisorsInt(2^14));
Print("tau: ", tau, " ratio: ", Length(ords), "/", tau, "\n");
Print("exceeds 13/14: ", Length(ords)*14 > 13*tau, "\n");
quit;
