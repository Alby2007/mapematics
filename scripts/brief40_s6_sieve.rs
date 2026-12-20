// Exact computation of S6(y) = sum_{d <= y, d squarefree} 6^{omega(d)}
// at y = 2^j, by a parallel segmented sieve.  Original code written for
// this repository (no external source).
use std::thread;

fn primes_up_to(n: usize) -> Vec<usize> {
    let mut sieve = vec![true; n + 1];
    sieve[0] = false;
    if n >= 1 { sieve[1] = false; }
    let mut i = 2;
    while i * i <= n {
        if sieve[i] {
            let mut j = i * i;
            while j <= n { sieve[j] = false; j += i; }
        }
        i += 1;
    }
    (2..=n).filter(|&i| sieve[i]).collect()
}

fn main() {
    let maxj: u32 = 32;
    let limit: u64 = 1u64 << maxj;
    let seg: u64 = 1 << 24; // 16M per segment
    let primes = primes_up_to(1usize << 16);
    let nseg = (limit + seg - 1) / seg;
    let nthreads = 12usize;
    let mut handles = Vec::new();
    // each thread processes segments t, t+12, ...; returns per-power partial counts
    for t in 0..nthreads {
        let primes = primes.clone();
        handles.push(thread::spawn(move || {
            let mut powsum = vec![0u128; (maxj + 1) as usize]; // sum of 6^omega up to 2^j within this thread's segments
            let mut count = vec![0u64; (maxj + 1) as usize];   // count of squarefree (for checking)
            let mut s = (t as u64) * seg + if t == 0 { 0 } else { 0 };
            let mut segidx = t as u64;
            while segidx * seg < limit {
                let lo = segidx * seg + 1; // integers in [lo, lo+seg)
                if segidx * seg >= limit { break; }
                let lo = if segidx == 0 { 1 } else { segidx * seg };
                // segment covers [base, base+len)
                let base = segidx * seg;
                let hi = std::cmp::min(base + seg, limit);
                let len = (hi - base) as usize;
                if len == 0 { break; }
                let mut omega = vec![0u8; len];
                let mut nonsq = vec![false; len];
                let mut rem = vec![0u32; len];
                for i in 0..len {
                    rem[i] = (base + i as u64) as u32;
                }
                for &p in &primes {
                    let pp = p as u64;
                    // first multiple of p in [base, hi)
                    let start = if base == 0 {
                        pp // start at p itself (index p)
                    } else {
                        ((base + pp - 1) / pp) * pp
                    };
                    let mut m = start;
                    while m < hi {
                        let idx = (m - base) as usize;
                        if m == 0 { m += pp; continue; }
                        // count exponent
                        let mut e = 0u8;
                        while rem[idx] % (p as u32) == 0 {
                            rem[idx] /= p as u32;
                            e += 1;
                        }
                        if e >= 2 { nonsq[idx] = true; }
                        if e >= 1 { omega[idx] += 1; }
                        // handle higher powers of p: exponent count continues
                        m += pp;
                    }
                    // also need multiples of p^2 etc for the exponent count:
                    // handled because we divide repeatedly above.
                }
                // remainder: if rem > 1 it's a single prime factor
                // special case index 0 in segment 0 is n=0 -- exclude; n=1 has omega 0
                let mut local_pow = vec![0u128; (maxj + 1) as usize];
                let mut local_cnt = vec![0u64; (maxj + 1) as usize];
                for i in 0..len {
                    let n = base + i as u64;
                    if n < 1 { continue; }
                    let mut om = omega[i] as u32;
                    if rem[i] > 1 { om += 1; }
                    if nonsq[i] { continue; }
                    // find which powers of 2 this n contributes to: all 2^j >= n
                    let val: u128 = 6u128.pow(om);
                    // n contributes to S6(2^j) for all j with 2^j >= n
                    let mut j = 0u32;
                    while (1u64 << j) < n { j += 1; }
                    for jj in j..=maxj {
                        local_pow[jj as usize] += val;
                        local_cnt[jj as usize] += 1;
                    }
                }
                for jj in 0..=maxj as usize {
                    powsum[jj] += local_pow[jj];
                    count[jj] += local_cnt[jj];
                }
                segidx += nthreads as u64;
                s += 1;
                let _ = s;
            }
            (powsum, count)
        }));
    }
    let mut total = vec![0u128; (maxj + 1) as usize];
    let mut cnt = vec![0u64; (maxj + 1) as usize];
    for h in handles {
        let (p, c) = h.join().unwrap();
        for j in 0..=maxj as usize {
            total[j] += p[j];
            cnt[j] += c[j];
        }
    }
    println!("j,y,S6(y),crude,ratio,squarefree_count");
    for j in 8..=maxj {
        let y = 1u64 << j;
        let s6 = total[j as usize];
        let ly = (y as f64).ln();
        let crude = (y as f64) * (ly + 1.0).powi(5);
        println!("{},{},{},{:.0},{:.3},{}", j, y, s6, crude, crude / s6 as f64, cnt[j as usize]);
    }
}
