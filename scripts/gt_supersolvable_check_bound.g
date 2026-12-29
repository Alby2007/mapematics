# Run four copies, each after setting JJ:=0;; (then 1, 2, 3). Needs the full SmallGrp library.
if LoadPackage("smallgrp")=fail then Print("NOSMALLGRP\n"); fi;
psi:=function(G) local c; return Sum(ConjugacyClasses(G),c->Size(c)*Order(Representative(c))); end;;
pc:=function(n) local r,f; r:=1; for f in Collected(Factors(n)) do r:=r*(f[1]^(2*f[2]+1)+1)/(f[1]+1); od; return r; end;;
tot:=0;; hi:=0;; bad:=[];; min:=[];; eq:=[];; big:=0;; mon:=[];; 
for n in Filtered([3,5..1999],x->not IsPrimePowerInt(x) and ((x-1)/2) mod 4 = JJ) do
 f:=Factors(n); q:=f[1]; r:=f[Length(f)];
 for i in [1..NrSmallGroups(n)] do G:=SmallGroup(n,i); tot:=tot+1; v:=psi(G)/pc(n);
  ix:=n/Maximum(List(ConjugacyClasses(G),c->Order(Representative(c))));
  P:=SylowSubgroup(G,r);
  if IsCyclic(P) and IsNormal(G,P) then w:=psi(G/P)/pc(n/Size(P)); if v>w then Add(mon,[n,i]); fi; fi;
  if v*q^2>=1 then hi:=hi+1;
   if v*q^2=1 then Add(eq,[n,i]); fi;
   if ix>=q*r then Add(bad,["ix",n,i]); fi;
   if not IsSupersolvableGroup(G) then Add(bad,["ss",n,i]); fi;
   if not ((IsCyclic(P) and IsNormal(G,P)) or ix=r) then Add(bad,["tri",n,i]); fi;
  elif not IsSupersolvableGroup(G) then Add(min,[Float(v*q^2),q,n,i]); fi;
 od; od;
Sort(min); 
Print("groups ",tot," above ",hi," bad ",bad," eq ",eq," mon ",mon,"\n","top ",min{[Maximum(1,Length(min)-5)..Length(min)]},"\n"); QUIT;
