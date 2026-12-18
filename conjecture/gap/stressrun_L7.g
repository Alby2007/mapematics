LATCAP := 2048;
Read("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/stress_lib.g");
t0 := NanosecondsSinceEpoch();
RunSpecs("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/stress_specs/batch_L7.txt", "/mnt/c/Users/alber/CascadeProjects/maths/data/threshold_atlas/stress_raw/out_L7.csv");
Print("done L7 elapsed: ", (NanosecondsSinceEpoch()-t0)/1000000000., "\n");
quit;
