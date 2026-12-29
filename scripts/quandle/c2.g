SizeScreen([4000,24]);;
ncls:=0; nenum:=0; neq:=0; nviol:=0; nlarge:=0;
for l in [5..25] do
  S:=SymmetricGroup(l); A:=AlternatingGroup(l);
  for p in Partitions(l) do
    if p=ListWithIdenticalEntries(l,1) then continue; fi;
    odd:=(l-Length(p)) mod 2 = 1;
    cnt:=Factorial(l)/Product(Set(p),a->a^Number(p,x->x=a)*Factorial(Number(p,x->x=a)));
    z:=(); pos:=0;
    for a in p do if a>1 then z:=z*CycleFromList([pos+1..pos+a]); fi; pos:=pos+a; od;
    cases:=[];
    if odd then Add(cases,[S,"S",z,cnt]);
    else
      if ForAll(p,a->a mod 2=1) and Length(Set(p))=Length(p) then
        t:=(1,2); if z^t=z then Error("t"); fi;
        Add(cases,[A,"A+",z,cnt/2]); Add(cases,[A,"A-",z^t,cnt/2]);
        if IsConjugate(A,z,z^t) then Error("split"); fi;
      else Add(cases,[A,"A",z,cnt]); fi;
    fi;
    for q in cases do
      ncls:=ncls+1;
      if q[4]>=8*(l-1)^2 then nlarge:=nlarge+1; continue; fi;
      orb:=Orbit(q[1],q[3]); n:=Length(orb); w:=q[3];
      if n<>q[4] then Error("size mismatch ",l," ",p," ",n," ",q[4]); fi;
      s:=Number(orb,x->x*w<>w*x); nenum:=nenum+1;
      if 8*n>(s+2)*(s+4) then nviol:=nviol+1; Print("VIOLATION l=",l," ",q[2]," ",p," n=",n," s=",s,"\n"); fi;
      if 8*n=(s+2)*(s+4) then neq:=neq+1; Print("EQ l=",l," ",q[2]," type=",p," n=",n," s=",s,"\n"); fi;
      Print("row l=",l," ",q[2]," ",p," n=",n," s=",s,"\n");
    od;
  od;
od;
Print("TOTAL classes=",ncls," large(by size only)=",nlarge," enumerated=",nenum," equalities=",neq," violations=",nviol,"\nC2DONE\n");
QUIT;
