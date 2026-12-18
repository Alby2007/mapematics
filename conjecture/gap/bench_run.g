Read("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/stress_lib.g");
t0 := NanosecondsSinceEpoch();
RunSpecs("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/bench_specs.txt",
         "/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/bench_out.csv");
Print("elapsed seconds: ", (NanosecondsSinceEpoch()-t0)/1000000000., "\n");
quit;
