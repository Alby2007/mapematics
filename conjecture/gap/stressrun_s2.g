LATCAP := 8192;
Read("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/stress_lib.g");
t0 := NanosecondsSinceEpoch();
RunSpecs("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/stress_specs/batch_s2.txt", "/mnt/c/Users/alber/CascadeProjects/maths/data/threshold_atlas/stress_raw/out_s2.csv");
Print("done s2 elapsed: ", (NanosecondsSinceEpoch()-t0)/1000000000., "\n");
quit;
