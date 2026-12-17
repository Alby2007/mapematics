# counts part 2: orders 513..2000, skipping excluded orders entirely
OUTFILE := "/mnt/c/Users/alber/CascadeProjects/maths/data/groups/order_counts2.csv";;
excluded := [512, 768, 1024, 1280, 1536];;
AppendTo(OUTFILE, "order,count\n");
for o in [513..2000] do
  if not (o in excluded) then
    AppendTo(OUTFILE, String(o), ",", String(NrSmallGroups(o)), "\n");
  fi;
od;
