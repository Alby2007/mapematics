// Scan the least prime in the progression 2kq+1 for odd primes q.
//
// Usage: brief28_ic_scan BOUND OUTPUT_DIRECTORY
// The primality test is deterministic Miller-Rabin for the range occurring in
// this scan.  Outputs are small reproducible summary tables.

use std::env;
use std::fs::File;
use std::io::Write;
use std::time::Instant;

fn mulmod(a: u64, b: u64, m: u64) -> u64 {
    ((a as u128 * b as u128) % m as u128) as u64
}

fn powmod(mut a: u64, mut d: u64, m: u64) -> u64 {
    let mut x = 1u64;
    while d != 0 {
        if d & 1 != 0 { x = mulmod(x, a, m); }
        a = mulmod(a, a, m);
        d >>= 1;
    }
    x
}

fn is_prime(n: u64) -> bool {
    if n < 2 { return false; }
    for &p in &[2u64,3,5,7,11,13,17,19,23,29,31,37] {
        if n == p { return true; }
        if n % p == 0 { return false; }
    }
    let mut d = n - 1;
    let mut s = 0u32;
    while d & 1 == 0 { s += 1; d >>= 1; }
    // The first seven bases are deterministic well beyond the scan range.
    'bases: for &a in &[2u64,3,5,7,11,13,17] {
        let mut x = powmod(a, d, n);
        if x == 1 || x == n - 1 { continue; }
        for _ in 1..s {
            x = mulmod(x, x, n);
            if x == n - 1 { continue 'bases; }
        }
        return false;
    }
    true
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: brief28_ic_scan BOUND OUTPUT_DIRECTORY");
        std::process::exit(2);
    }
    let bound: u64 = args[1].parse()?;
    let outdir = &args[2];
    let started = Instant::now();
    let n = bound as usize;
    let mut composite = vec![false; n + 1];
    composite[0] = true;
    if n >= 1 { composite[1] = true; }
    let mut p = 2usize;
    while p.saturating_mul(p) <= n {
        if !composite[p] {
            let mut x = p * p;
            while x <= n {
                composite[x] = true;
                x += p;
            }
        }
        p += 1;
    }

    let mut prime_count = 0u64;
    let mut max_k = 0u64;
    let mut max_k_q = 0u64;
    let mut max_k_p = 0u64;
    let mut max_ratio_num = 0u64;
    let mut max_ratio_den = 1u64;
    let mut max_ratio_q = 0u64;
    let mut max_ratio_k = 0u64;
    let mut max_ratio_p = 0u64;
    let mut max_linnik = 0f64;
    let mut max_linnik_q = 0u64;
    let mut max_linnik_k = 0u64;
    let mut max_linnik_p = 0u64;
    let mut failure_count = 0u64;

    let mut maxima = File::create(format!("{}/brief28_ic_maxima.csv", outdir))?;
    writeln!(maxima, "kind,q,k,p_a,value")?;
    let mut failures = File::create(format!("{}/brief28_ic_failures.csv", outdir))?;
    writeln!(failures, "q,k,p_a,ratio_numerator,ratio_denominator")?;

    let mut q = 5u64;
    while q <= bound {
        if !composite[q as usize] {
            prime_count += 1;
            let mut k = 1u64;
            let mut p_a = 2 * k * q + 1;
            while !is_prime(p_a) {
                k += 1;
                p_a = 2 * k * q + 1;
            }
            if k > max_k {
                max_k = k; max_k_q = q; max_k_p = p_a;
                writeln!(maxima, "max_k,{},{},{},{}", q, k, p_a, k)?;
            }
            let rn = 2 * k + 2;
            let rd = q;
            if (rn as u128) * (max_ratio_den as u128) >
               (max_ratio_num as u128) * (rd as u128) {
                max_ratio_num = rn; max_ratio_den = rd;
                max_ratio_q = q; max_ratio_k = k; max_ratio_p = p_a;
                writeln!(maxima, "max_index_ratio,{},{},{},{}/{}", q, k, p_a, rn, rd)?;
            }
            let lq = (q as f64).ln();
            let lratio = p_a as f64 / (q as f64 * lq * lq);
            if lratio > max_linnik {
                max_linnik = lratio;
                max_linnik_q = q; max_linnik_k = k; max_linnik_p = p_a;
                writeln!(maxima, "max_linnik_ratio,{},{},{},{:.15}", q, k, p_a, lratio)?;
            }
            if 2 * k + 2 > q {
                failure_count += 1;
                writeln!(failures, "{},{},{},{},{}", q, k, p_a, 2 * k + 2, q)?;
            }
        }
        q += 2;
    }

    let seconds = started.elapsed().as_secs_f64();
    let mut summary = File::create(format!("{}/brief28_ic_summary.csv", outdir))?;
    writeln!(summary, "metric,value,q,k,p_a")?;
    writeln!(summary, "bound,{},,,", bound)?;
    writeln!(summary, "prime_count,{},,,", prime_count)?;
    writeln!(summary, "max_k,{},{},{},{}", max_k, max_k_q, max_k, max_k_p)?;
    writeln!(summary, "max_index_ratio_exact,{}/{},{},{},{}",
             max_ratio_num, max_ratio_den, max_ratio_q, max_ratio_k, max_ratio_p)?;
    writeln!(summary, "max_index_ratio_decimal,{:.15},{},{},",
             max_ratio_num as f64 / max_ratio_den as f64, max_ratio_q, max_ratio_k)?;
    writeln!(summary, "max_p_a_over_q_log_sq,{:.15},{},{},{}",
             max_linnik, max_linnik_q, max_linnik_k, max_linnik_p)?;
    writeln!(summary, "ic_failure_count,{},,,", failure_count)?;
    writeln!(summary, "seconds,{:.6},,,", seconds)?;

    println!("bound={} primes={} max_k={} at q={} failures={} seconds={:.3}",
             bound, prime_count, max_k, max_k_q, failure_count, seconds);
    Ok(())
}
