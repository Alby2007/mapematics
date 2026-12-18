# M_{2^14} by explicit construction as affine pairs (i,e): i in Z/8192, e in {0,1}
# multiplication (i,e)*(j,f) = (i + j*4097^e mod 8192, e+f mod 2)  [b acts on a as a^4097]
# This IS the semidirect product C_8192 . C2 with the modular action.
n := 8192;  u := 1+2^12;
mul := function(x, y)
  return [ (x[1] + y[1]*(u^x[2])) mod n, (x[2]+y[3-2]) mod 2 ];
end;
# fix: second component arithmetic
mul := function(x, y)
  return [ (x[1] + y[1]*(u^x[2])) mod n, (x[2]+y[2]) mod 2 ];
end;
ord := function(x)
  local acc, k;
  acc := [0,0]; k := 0;
  repeat
    acc := mul(acc, x); k := k+1;
  until acc = [0,0];
  return k;
end;
# sanity: a=(1,0) should have order 8192; b=(0,1) order 2
Print("order of a=(1,0): ", ord([1,0]), "\n");
Print("order of b=(0,1): ", ord([0,1]), "\n");
Print("conj check b*a*b^-1 vs a^4097: ");
# b a = (0,1)(1,0) = (0 + 1*4097, 1) = (4097,1); a^4097 b = (4097,0)(0,1) = (4097,1) OK
Print(mul([0,1],[1,0]) = mul([4097,0],[0,1]), "\n");
s := 0;;
seen := [];;
ords := [];;
for i in [0..n-1] do
  for e in [0,1] do
    o := ord([i,e]);
    if not o in ords then Add(ords, o); fi;
  od;
od;
Sort(ords);
Print("distinct element orders count: ", Length(ords), "\n");
Print("orders: ", ords, "\n");
Print("max is 2^13: ", Maximum(ords) = 8192, "\n");
Print("ratio 14/15 > 13/14: ", Length(ords)*14 > 13*15, "\n");
quit;
