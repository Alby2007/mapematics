# freeze1_counts.g — report NrSmallGroups for all orders 1..2000; no invariant computation
OUTFILE := "/mnt/c/Users/alber/CascadeProjects/maths/data/groups/order_counts.csv";;
AppendTo(OUTFILE, "order,count\n");
for o in [1..2000] do
  if o <> 1024 then
    AppendTo(OUTFILE, String(o), ",", String(NrSmallGroups(o)), "\n");
  else
    AppendTo(OUTFILE, "1024,NA\n");
  fi;
od;
