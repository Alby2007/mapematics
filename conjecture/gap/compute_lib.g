# compute_invariants.g — library of invariant computation; driven by generated driver files
# expects globals OSTART, OEND, OUTFILE, and optionally IDSFILE set before Read() of this file

ComputeOne := function(o, i, out)
  ComputeDirect(SmallGroup(o, i), o, i, out);
end;

ComputeDirect := function(G, o, i, out)
  local elts, orders, inv2, psi, distinctOrders, cycsubs, d, cnt, ordcount,
        k, z, gprime, ab, ex, nsub, nnorm, nmax, ncyc, ninv, nord, dg, dl, nc, nc0,
        frat, fit, smin, smax, primes, pmin, pmax, P,
        abelian, cyclic, nilp, supersolv, solv, perf, simple, ispg, normsylow, row, cc;
  o := Size(G);
  elts := Elements(G);
  ordcount := [];
  inv2 := 0; psi := 0;
  distinctOrders := [];
  for d in elts do
    cnt := Order(d);
    psi := psi + cnt;
    if cnt = 2 then inv2 := inv2 + 1; fi;
    if not (cnt in distinctOrders) then Add(distinctOrders, cnt); fi;
    if IsBound(ordcount[cnt]) then ordcount[cnt] := ordcount[cnt] + 1;
    else ordcount[cnt] := 1; fi;
  od;
  # cyclic subgroups: sum over d of count(order-d elements)/phi(d)
  cycsubs := 0;
  for d in distinctOrders do
    if IsBound(ordcount[d]) then
      cycsubs := cycsubs + ordcount[d] / Phi(d);
    fi;
  od;
  k := NrConjugacyClasses(G);
  z := Size(Centre(G));
  gprime := Size(DerivedSubgroup(G));
  ab := o / gprime;
  ex := Exponent(G);
  cc := ConjugacyClassesSubgroups(G);
  nsub := Sum(List(cc, Size));
  nnorm := Length(NormalSubgroups(G));
  nmax := Length(MaximalSubgroups(G));
  ncyc := cycsubs;
  ninv := inv2;
  nord := Length(distinctOrders);
  solv := IsSolvableGroup(G);
  if solv then
    dg := Length(MinimalGeneratingSet(G));
  else
    # non-solvable: MinimalGeneratingSet errors. SmallGeneratingSet may be non-minimal;
    # length 2 is certified exact (generating is generating), longer -> NA per junk policy
    dg := Length(SmallGeneratingSet(G));
    if dg > 2 then dg := ""; fi;
  fi;
  if solv then dl := DerivedLength(G); else dl := ""; fi;
  nilp := IsNilpotentGroup(G);
  if nilp then nc := NilpotencyClassOfGroup(G); nc0 := nc; else nc := ""; nc0 := 0; fi;
  frat := Size(FrattiniSubgroup(G));
  fit := Size(FittingSubgroup(G));
  primes := PrimeDivisors(o);
  if Length(primes) = 0 then
    # trivial group: no prime divisors — sylow counts genuinely undefined (NA, never 0)
    smin := ""; smax := "";
  else
    pmin := primes[1]; pmax := primes[Length(primes)];
    P := SylowSubgroup(G, pmin);
    smin := Index(G, Normalizer(G, P));
    P := SylowSubgroup(G, pmax);
    smax := Index(G, Normalizer(G, P));
  fi;
  abelian := IsAbelian(G);
  cyclic := IsCyclic(G);
  supersolv := IsSupersolvableGroup(G);
  perf := IsPerfectGroup(G);
  simple := IsSimpleGroup(G);
  ispg := IsPGroup(G);
  normsylow := false;
  for d in primes do
    if IsNormal(G, SylowSubgroup(G, d)) then normsylow := true; break; fi;
  od;
  row := Concatenation(String(o), ",", String(i), ",", String(o), ",", String(k), ",",
    String(z), ",", String(gprime), ",", String(ab), ",", String(ex), ",",
    String(nsub), ",", String(nnorm), ",", String(nmax), ",", String(ncyc), ",",
    String(ninv), ",", String(nord), ",", String(psi), ",", String(dg), ",",
    String(dl), ",", String(nc), ",", String(nc0), ",",
    String(frat), ",", String(fit), ",", String(smin), ",", String(smax), ",",
    "", ",",
    String(abelian), ",", String(cyclic), ",", String(nilp), ",", String(supersolv), ",",
    String(solv), ",", String(perf), ",", String(simple), ",", String(ispg), ",",
    String(normsylow), "\n");
  WriteAll(out, row);
end;

HEADER := "order,idx,n,k,z,gprime,abelianization,exponent,nr_subgroups,nr_normal_subgroups,nr_maximal_subgroups,nr_cyclic_subgroups,nr_involutions,nr_element_orders,psi,d_g,derived_length,nil_class,nil_class_zero_conv,frattini_order,fitting_order,sylow_min,sylow_max,aut_order,abelian,cyclic,nilpotent,supersolvable,solvable,perfect,simple,p_group,normal_sylow\n";

RunRange := function()
  local o, i, line, parts, outs;
  outs := OutputTextFile(OUTFILE, false);
  WriteAll(outs, HEADER);
  if IsBoundGlobal("IDSFILE") then
    for line in SplitString(ReadAll(InputTextFile(ValueGlobal("IDSFILE"))), "\n") do
      line := Chomp(line);
      if Length(line) > 2 then
        parts := SplitString(line, ",");
        ComputeOne(EvalString(parts[1]), EvalString(parts[2]), outs);
      fi;
    od;
  else
    for o in [OSTART..OEND] do
      for i in [1..NrSmallGroups(o)] do
        ComputeOne(o, i, outs);
      od;
    od;
  fi;
  CloseStream(outs);
end;
