# Run four copies, each after setting JJ:=0;; (then 1, 2, 3). Needs the full SmallGrp library.
if LoadPackage("smallgrp")=fail then Print("NO\n"); fi;
psi:=function(G) local c; return Sum(ConjugacyClasses(G),c->Size(c)*Order(Representative(c))); end;;
pc:=function(n) local r,f; r:=1; for f in Collected(Factors(n)) do r:=r*(f[1]^(2*f[2]+1)+1)/(f[1]+1); od; return r; end;;
ci:=G->Size(G)/Exponent(G);;
bad:=[];; k:=[0,0,0];;
for n in Filtered([3,5..1999],x->not IsPrimePowerInt(x) and ((x-1)/2) mod 4 = JJ) do
 q:=Factors(n)[1]; ps:=Reversed(Set(Factors(n)));
 for i in [1..NrSmallGroups(n)] do G:=SmallGroup(n,i);
  if psi(G)*q^2>=pc(n) then H:=G; t:=0;
   for r in ps do P:=SylowSubgroup(H,r);
    if r=q then Q:=P; if ci(Q)<=q^2 and Size(Q)=Size(H) then t:=1; fi; break; fi;
    if IsCyclic(P) and IsNormal(H,P) then H:=H/P; continue; fi;
    K:=H/P;
    if IsNormal(H,P) and IsCyclic(K) and Size(P)/Maximum(List(Elements(P),Order))=r then if IsNilpotentGroup(H) then t:=2; else t:=3; fi; fi; break; od;
   if t=0 then Add(bad,[n,i]); else k[t]:=k[t]+1; fi; fi; od; od;
Print(k,bad,"\n"); QUIT;
