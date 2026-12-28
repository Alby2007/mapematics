# Run four copies in parallel, each after setting KK:=4;; and JJ:=0;; (then 1, 2, 3). Needs the full SmallGrp library.
if LoadPackage("smallgrp")=fail then Print("NOSMALLGRP\n"); fi;
psi:=function(G) local c; return Sum(ConjugacyClasses(G),c->Size(c)*Order(Representative(c))); end;;
pc:=function(n) local r,f; r:=1; for f in Collected(Factors(n)) do r:=r*(f[1]^(2*f[2]+1)+1)/(f[1]+1); od; return r; end;;
u:=p->p/(p^2-p+1);;
A:=function(q,p,a) local R; R:=(q^(2*a-1)+1)/(q^(2*a+1)+1); return (1-u(p))*R+u(p); end;;
p0:=function(q) local p; p:=2*q+1; while not IsPrimeInt(p) do p:=p+2*q; od; return p; end;;
c:=function(q,a) local m,l; m:=A(q,p0(q),a); for l in Filtered([q+2..400],IsPrimeInt) do m:=Maximum(m,(1-u(p0(l)))/(l^2-l+1)+u(p0(l))); od; return m; end;;
best:=[];; bad:=[];; cnt:=0;; ss:=[0,0];; t0:=Runtime();;
for n in Filtered([3,5..1999],x->not IsPrimePowerInt(x) and ((x-1)/2) mod KK = JJ) do
 q:=Factors(n)[1]; a:=Number(Factors(n),x->x=q); cc:=c(q,a);
 for i in [1..NrSmallGroups(n)] do G:=SmallGroup(n,i);
  if not IsNilpotentGroup(G) then cnt:=cnt+1; v:=psi(G)/pc(n);
   if v>cc then Add(bad,[n,i,v]); fi;
   if v=cc then Add(best,[q,a,n,i]); fi;
   if not IsSupersolvableGroup(G) then if v>ss[1] then ss:=[v,[[n,i]]]; elif v=ss[1] then Add(ss[2],[n,i]); fi; fi;
  fi; od; od;
Print("checked ",cnt," violations ",bad,"\nequality count ",Length(best),"\n");
for k in Set(best,x->[x[1],x[2]]) do Print(k,": ",List(Filtered(best,x->[x[1],x[2]]=k),x->[x[3],x[4]]),"\n"); od;
Print("nonsupersolvable max ",ss,"\n"); QUIT;
