LATCAP := 0;
Read("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/stress_lib.g");
t0 := NanosecondsSinceEpoch();
RunSpecs("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/stress_specs/batch_f2.txt", "/mnt/c/Users/alber/CascadeProjects/maths/data/threshold_atlas/stress_raw/out_f2.csv");
Print("done f2 elapsed: ", (NanosecondsSinceEpoch()-t0)/1000000000., "\n");
quit;
