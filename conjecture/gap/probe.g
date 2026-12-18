Print("GAPInfo: ", GAPInfo.Version, "\n");
if IsBoundGlobal("QuaternionGroup") then Print("QuaternionGroup: yes\n"); else Print("QuaternionGroup: no\n"); fi;
if IsBoundGlobal("DihedralGroup") then Print("DihedralGroup: yes\n"); else Print("DihedralGroup: no\n"); fi;
if IsBoundGlobal("ExtraspecialGroup") then Print("ExtraspecialGroup: yes\n"); else Print("ExtraspecialGroup: no\n"); fi;
D := DihedralGroup(IsPcGroup, 16);
Print("D16 pc order: ", Size(D), " id: ", IdGroup(D), "\n");
D2 := DihedralGroup(IsPcGroup, 2^14);
Print("D2^14 pc order: ", Size(D2), "\n");
quit;
