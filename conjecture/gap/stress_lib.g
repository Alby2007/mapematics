# stress_lib.g — Brief 16 stress-test constructors + selective invariant computation
# Spec language: factors separated by "|", each factor comma-separated tokens.

StripWS := function(s)
  while Length(s) > 0 and s[1] = ' ' do s := s{[2..Length(s)]}; od;
  while Length(s) > 0 and s[Length(s)] = ' ' do s := s{[1..Length(s)-1]}; od;
  return s;
end;

DicN := function(n)
  local F, a, b, G, iso;
  F := FreeGroup("a","b");
  a := F.1; b := F.2;
  G := F / [ a^(2*n), b^2*a^(-n), b*a*b^(-1)*a ];
  iso := IsomorphismPcGroup(G);
  return Image(iso);
end;

SemidirectCyclicAction := function(n, u, m)
  # C_n (pc) semidirect C_m acting as x -> x^u, requires u^m = 1 mod n
  local C, A, au, a0, g, Km, hom;
  C := CyclicGroup(IsPcGroup, n);
  A := AutomorphismGroup(C);
  g := MinimalGeneratingSet(C)[1];
  a0 := fail;
  for au in Elements(A) do
    if Image(au, g) = g^u then a0 := au; break; fi;
  od;
  if a0 = fail then Error("no automorphism of order ", m, " acting as ", u); fi;
  # note: m need not equal Order(a0) — non-faithful actions are valid semidirects
  Km := CyclicGroup(IsPcGroup, m);
  hom := GroupHomomorphismByImages(Km, A, [GeneratorsOfGroup(Km)[1]], [a0]);
  return SemidirectProduct(Km, hom, C);
end;

FrobeniusAffine := function(p, k, q)
  # requires q | p^k - 1. Matrices [[a,b],[0,1]] over GF(p^k): scaling a in <g>, translations b.
  local F, g, z, gens, basis, b, mat, smat, id2;
  F := GF(p^k);
  z := PrimitiveElement(F);
  g := z^((p^k-1)/q);
  id2 := IdentityMat(2, F);
  gens := [];
  smat := [[g, Zero(F)],[Zero(F), One(F)]];
  Add(gens, smat);
  basis := Basis(F);
  for b in basis do
    mat := [[One(F), b],[Zero(F), One(F)]];
    Add(gens, mat);
  od;
  return Group(gens);
end;

BuildFactor := function(tok)
  local kind, p, k, q, n;
  kind := tok[1];
  if kind = "lib" then
    return SmallGroup(EvalString(tok[2]), EvalString(tok[3]));
  elif kind = "cycl" then
    return CyclicGroup(IsPcGroup, EvalString(tok[2]));
  elif kind = "s3" then
    return SymmetricGroup(3);
  elif kind = "a4" then
    return AlternatingGroup(4);
  elif kind = "mod" then
    p := EvalString(tok[2]); k := EvalString(tok[3]);
    return SemidirectCyclicAction(p^(k-1), 1+p^(k-2), p);
  elif kind = "dih" then
    return DihedralGroup(IsPcGroup, EvalString(tok[2]));
  elif kind = "quat" then
    return QuaternionGroup(IsPcGroup, EvalString(tok[2]));
  elif kind = "sd" then
    k := EvalString(tok[2]);
    return SemidirectCyclicAction(2^(k-1), 2^(k-2)-1, 2);
  elif kind = "semi" then
    p := EvalString(tok[2]); k := EvalString(tok[3]);
    return SemidirectCyclicAction(p^k, 1+p^(k-1), p);
  elif kind = "frob" then
    p := EvalString(tok[2]); q := EvalString(tok[3]);
    n := PrimitiveRootMod(p);
    return SemidirectCyclicAction(p, n^((p-1)/q) mod p, q);
  elif kind = "heis" then
    p := EvalString(tok[2]);
    return Group(
      [[1,1,0],[0,1,0],[0,0,1]]*One(GF(p)),
      [[1,0,0],[0,1,1],[0,0,1]]*One(GF(p)));
  elif kind = "dic" then
    # dicyclic Dic_n order 4n: <a,b | a^(2n), b^2=a^n, bab^-1=a^-1>
    n := EvalString(tok[2]);
    return DicN(n);
  elif kind = "semiu" then
    # semidirect C_n . C_m with action x -> x^u (possibly non-faithful): semiu,n,u,m
    return SemidirectCyclicAction(EvalString(tok[2]), EvalString(tok[3]), EvalString(tok[4]));
  elif kind = "frobpow" then
    # (C_p)^k . C_q as affine group over GF(p^k): translations + scalar mult by order-q element
    p := EvalString(tok[2]); k := EvalString(tok[3]); q := EvalString(tok[4]);
    return FrobeniusAffine(p, k, q);
  elif kind = "extra" then
    p := EvalString(tok[2]);
    return ExtraspecialGroup(IsPcGroup, p^3, tok[3]);
  elif kind = "extra5" then
    p := EvalString(tok[2]);
    return ExtraspecialGroup(IsPcGroup, p^5, tok[3]);
  else
    Error("unknown factor kind: ", kind);
  fi;
end;

BuildGroup := function(spec)
  local factors, toks, G, f, i, built;
  factors := SplitString(spec, "|");
  G := fail;
  for f in factors do
    toks := List(SplitString(f, ","), StripWS);
    built := BuildFactor(toks);
    if G = fail then G := built; else G := DirectProduct(G, built); fi;
  od;
  # normalise to pc representation: MinimalGeneratingSet and friends lack methods
  # for matrix/perm-direct-product mixtes. All constructors here yield solvable groups.
  if IsSolvableGroup(G) and not IsPcGroup(G) then
    G := Image(IsomorphismPcGroup(G));
  fi;
  return G;
end;

# selective computation: lattice-dependent quantities only when order <= LATCAP
# (runner may lower the cap for resource reasons; freeze permits 8192 as the maximum)
if not IsBoundGlobal("LATCAP") then
  LATCAP := 8192;
  BIND_GLOBAL("LATCAP", 8192);
fi;

HEADER := "spec\torder,k,z,gprime,nord,inv2,psi,cycsubs,nsub,nnorm,dg,dl,nc,tau,abelian,cyclic,nilpotent,supersolvable,solvable,p_group,normal_sylow_min,squarefree,cubefree,sp\n";

ComputeStress := function(G, spec, out)
  local o, elts, cnt, inv2, psi, distinctOrders, ordcount, d, x,
        k, z, gprime, dl, nilp, nc, dg, nsub, nnorm, cycsubs,
        primes, P, abelian, cyclic, supersolv, solv, ispg,
        normsylow, row, tau, sqfree, cubefree, expset;
  o := Size(G);
  elts := Elements(G);
  inv2 := 0; psi := 0; distinctOrders := []; ordcount := [];
  for x in elts do
    cnt := Order(x);
    psi := psi + cnt;
    if cnt = 2 then inv2 := inv2 + 1; fi;
    if not (cnt in distinctOrders) then Add(distinctOrders, cnt); fi;
    if IsBound(ordcount[cnt]) then ordcount[cnt] := ordcount[cnt] + 1;
    else ordcount[cnt] := 1; fi;
  od;
  cycsubs := 0;
  for d in distinctOrders do
    if IsBound(ordcount[d]) then cycsubs := cycsubs + ordcount[d] / Phi(d); fi;
  od;
  k := NrConjugacyClasses(G);
  z := Size(Centre(G));
  gprime := Size(DerivedSubgroup(G));
  solv := IsSolvableGroup(G);
  if solv then dl := DerivedLength(G); else dl := 99; fi;
  nilp := IsNilpotentGroup(G);
  if nilp then nc := NilpotencyClassOfGroup(G); else nc := 99; fi;
  if solv then dg := Length(MinimalGeneratingSet(G));
  else dg := Length(SmallGeneratingSet(G)); if dg > 2 then dg := 99; fi; fi;
  if o <= LATCAP then
    nsub := Sum(List(ConjugacyClassesSubgroups(G), Size));
    nnorm := Length(NormalSubgroups(G));
  else
    nsub := -1; nnorm := -1;
  fi;
  primes := PrimeDivisors(o);
  P := SylowSubgroup(G, primes[1]);
  abelian := IsAbelian(G);
  cyclic := IsCyclic(G);
  supersolv := IsSupersolvableGroup(G);
  ispg := IsPGroup(G);
  normsylow := IsNormal(G, P);
  tau := Length(DivisorsInt(o));
  expset := Collected(FactorsInt(o));
  sqfree := ForAll(expset, pe -> pe[2] = 1);
  cubefree := ForAll(expset, pe -> pe[2] <= 2);
  row := Concatenation(String(spec), "\t", String(o), ",",
    String(k), ",", String(z), ",", String(gprime), ",",
    String(Length(distinctOrders)), ",", String(inv2), ",", String(psi), ",",
    String(cycsubs), ",", String(nsub), ",", String(nnorm), ",",
    String(dg), ",", String(dl), ",", String(nc), ",",
    String(tau), ",",
    String(abelian), ",", String(cyclic), ",", String(nilp), ",", String(supersolv), ",",
    String(solv), ",", String(ispg), ",", String(normsylow), ",",
    String(sqfree), ",", String(cubefree), ",", String(primes[1]), "\n");
  WriteAll(out, row);
end;

# batch runner: SPECFILE lines -> OUTFILE rows
RunSpecs := function(specfile, outfile)
  local out, line, G, inp;
  out := OutputTextFile(outfile, false);
  WriteAll(out, HEADER);
  inp := InputTextFile(specfile);
  while true do
    line := ReadLine(inp);
    if line = fail then break; fi;
    line := Chomp(line);
    if Length(line) < 2 then continue; fi;
    G := BuildGroup(line);
    ComputeStress(G, line, out);
  od;
  CloseStream(out);
end;
