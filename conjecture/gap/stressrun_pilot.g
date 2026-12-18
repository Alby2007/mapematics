LATCAP := 2048;
Read("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/stress_lib.g");
t0 := NanosecondsSinceEpoch();
RunSpecs("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/stress_specs/batch_pilot.txt", "/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/pilot_out.csv");
Print("done pilot elapsed: ", (NanosecondsSinceEpoch()-t0)/1000000000., "\n");
quit;
