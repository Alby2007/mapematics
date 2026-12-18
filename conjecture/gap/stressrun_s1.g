LATCAP := 8192;
Read("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/stress_lib.g");
t0 := NanosecondsSinceEpoch();
RunSpecs("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/stress_specs/batch_s1.txt", "/mnt/c/Users/alber/CascadeProjects/maths/data/threshold_atlas/stress_raw/out_s1.csv");
Print("done s1 elapsed: ", (NanosecondsSinceEpoch()-t0)/1000000000., "\n");
quit;
