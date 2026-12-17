#!/bin/bash
# time the probe orders — run inside WSL
for o in 128; do
  t0=$(date +%s)
  timeout 300 gap -q /mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/probe_$o.g </dev/null >/dev/null 2>/tmp/probe_$o.err
  t1=$(date +%s)
  echo "order $o rc=$? time=$((t1-t0))s"
done
# also a 256 sample: first 3 groups of order 256
printf '256,1\n256,2\n256,3\n' > /tmp/probe_ids_256.csv
cat > /tmp/probe_256.g <<'GEOF'
IDSFILE := "/tmp/probe_ids_256.csv";
OUTFILE := "/mnt/c/Users/alber/CascadeProjects/maths/data/groups/probe256.csv";
Read("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/compute_invariants.g");
QUIT;
GEOF
t0=$(date +%s)
timeout 300 gap -q /tmp/probe_256.g </dev/null >/dev/null 2>/tmp/probe_256.err
t1=$(date +%s)
echo "order 256 rc=$? time=$((t1-t0))s"
head -3 /tmp/probe_256.err
