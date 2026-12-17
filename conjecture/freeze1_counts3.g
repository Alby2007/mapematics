# counts part 3: orders 1008..2000, skipping excluded orders
OUTFILE := "/mnt/c/Users/alber/CascadeProjects/maths/data/groups/order_counts3.csv";;
excluded := [512, 768, 1024, 1280, 1536];;
AppendTo(OUTFILE, "order,count\n");
for o in [1008..2000] do
  if not (o in excluded) then
    AppendTo(OUTFILE, String(o), ",", String(NrSmallGroups(o)), "\n");
  fi;
od;
Print("counts3 done\n");
QUIT;
