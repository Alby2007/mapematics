SizeScreen([4000,24]);;
LoadPackage("primgrp");
SymType:=function(G,z) local m,iso,p; for m in [5..10] do if Size(G)=Factorial(m) then
  iso:=IsomorphismGroups(G,SymmetricGroup(m)); if iso<>fail then p:=Image(iso,z);
  return Concatenation("S",String(m),":",String(SortedList(CycleLengths(p,[1..m])))); fi; fi; od; return "not-symmetric"; end;
ngrp:=0; ncls:=0; neq:=0; nviol:=0; nfail:=0; skipped:=0; almost:=0; lib:=0;
for m in [5..51] do
  for i in [1..NrPrimitiveGroups(m)] do
    G:=PrimitiveGroup(m,i); lib:=lib+1;
    if IsSolvableGroup(G) then continue; fi;
    if m>12 and (IsNaturalSymmetricGroup(G) or IsNaturalAlternatingGroup(G)) then
      skipped:=skipped+1; Print("SKIP natural alt/sym ",m,",",i,"\n"); continue; fi;
    L:=Socle(G);
    if not (IsSimpleGroup(L) and not IsAbelian(L) and Size(Centralizer(G,L))=1) then continue; fi;
    hom:=NaturalHomomorphismByNormalSubgroup(G,L);
    if not IsCyclic(Image(hom)) then continue; fi;
    ngrp:=ngrp+1;
    cc:=ConjugacyClasses(G);
    if Sum(cc,Size)<>Size(G) then nfail:=nfail+1; Print("FAIL classes ",m,",",i,"\n"); continue; fi;
    k:=0;
    for c in cc do
      z:=Representative(c);
      if z=() or Size(c)>51 then continue; fi;
      if Size(NormalClosure(G,Subgroup(G,[z])))<>Size(G) then continue; fi;
      orb:=Orbit(G,z); n:=Length(orb);
      if n<>Size(c) then nfail:=nfail+1; Print("FAIL size ",m,",",i,"\n"); fi;
      s:=Number(orb,x->x*z<>z*x);
      ncls:=ncls+1; k:=k+1;
      if 8*n>(s+2)*(s+4) then nviol:=nviol+1; Print("VIOLATION ",m,",",i," n=",n," s=",s,"\n"); fi;
      if 8*n=(s+2)*(s+4) then neq:=neq+1;
        Print("EQ deg=",m," id=",i," |G|=",Size(G)," ",StructureDescription(G)," n=",n," s=",s," ord=",Order(z),
          " sym_type=",SymType(G,z),"\n"); fi;
    od;
    Print("G ",m,",",i," |G|=",Size(G)," classes=",k,"\n");
  od;
od;
Print("TOTAL library=",lib," almostsimple_cyclic=",ngrp," classes=",ncls," skippedNatural=",skipped," equalities=",neq," violations=",nviol," failures=",nfail,"\nC1DONE\n");
QUIT;
