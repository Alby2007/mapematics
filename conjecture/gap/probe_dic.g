# dicyclic Dic_n = <a,b | a^(2n)=1, b^2=a^n, bab^-1=a^-1>, order 4n
DicN := function(n)
  local F, a, b, G, iso;
  F := FreeGroup("a","b");
  a := F.1; b := F.2;
  G := F / [ a^(2*n), b^2*a^(-n), b*a*b^(-1)*a ];
  iso := IsomorphismPcGroup(G);
  return Image(iso);
end;
G := DicN(3);
Print("Dic_3 order: ", Size(G), " id: ", IdGroup(G), "\n");
G := DicN(4);
Print("Dic_4 order: ", Size(G), " id: ", IdGroup(G), " (expect Q16=[16,9])\n");
G := DicN(5);
Print("Dic_5 order: ", Size(G), " id: ", IdGroup(G), "\n");
G := DicN(100);
Print("Dic_100 order: ", Size(G), "\n");
quit;
