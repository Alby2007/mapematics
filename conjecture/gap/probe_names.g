for pair in [[21,1],[24,3],[120,15],[168,22],[192,1],[12,3],[63,1],[105,1],[231,1],[128,928],[48,32],[72,3]] do
  G := SmallGroup(pair[1], pair[2]);
  Print(pair, " = ", StructureDescription(G), "\n");
od;
quit;
