// Size-averaged Buchstab shape ratios for Brief 33.
//
// For each prime n <= x, set N = 2n+1 and X = 2x+1.  The roughness exponent
// relative to N is t = theta log(X)/log(N), and the two-prime Buchstab shape
// is log((1-t)/t) when t < 1/2.  The table reports the uniform average over
// prime n and the auxiliary 1/log(N)-weighted average.

use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};

fn build_odd_lpf(high: u64) -> Vec<u32> {
    let max_idx = (high / 2) as usize;
    let mut lpf = vec![0u32; max_idx + 1];
    let mut p = 3u64;
    while p.saturating_mul(p) <= high {
        if lpf[(p / 2) as usize] == 0 {
            let start = p * p;
            if start > high {
                break;
            }
            let step = p as usize;
            let mut j = (start / 2) as usize;
            while j <= max_idx {
                if lpf[j] == 0 {
                    lpf[j] = p as u32;
                }
                j += step;
            }
        }
        p += 2;
    }
    lpf
}

#[inline]
fn is_prime(lpf: &[u32], n: u64) -> bool {
    if n == 2 {
        true
    } else if n < 2 || n % 2 == 0 {
        false
    } else {
        lpf[(n / 2) as usize] == 0
    }
}

fn main() {
    let x: u64 = env::args()
        .nth(1)
        .unwrap_or_else(|| "1000000000".to_string())
        .parse()
        .expect("x must be a positive integer");
    let out_path = env::args()
        .nth(2)
        .unwrap_or_else(|| "data/brief33_size_averaged.csv".to_string());
    let xcap = 2 * x + 1;
    let logxcap = (xcap as f64).ln();
    let lpf = build_odd_lpf(x);
    let thetas = [
        ("1/3", 1.0f64 / 3.0f64),
        ("0.35", 0.35),
        ("0.40", 0.40),
        ("0.45", 0.45),
    ];
    let mut uniform_num = vec![0.0; thetas.len()];
    let mut uniform_den = 0.0f64;
    let mut weighted_num = vec![0.0; thetas.len()];
    let mut weighted_den = 0.0f64;
    for n in 1..=x {
        if !is_prime(&lpf, n) {
            continue;
        }
        let companion = 2 * n + 1;
        let logn = (companion as f64).ln();
        uniform_den += 1.0;
        weighted_den += 1.0 / logn;
        for (j, (_, theta)) in thetas.iter().enumerate() {
            let t = theta * logxcap / logn;
            let shape = if t < 0.5 { ((1.0 - t) / t).ln() } else { 0.0 };
            uniform_num[j] += shape;
            weighted_num[j] += shape / logn;
        }
    }
    let mut out = BufWriter::new(File::create(&out_path).expect("create output csv"));
    writeln!(out, "x,theta,uniform_prime_average,inverse_log_weighted_average").unwrap();
    for (j, (label, _)) in thetas.iter().enumerate() {
        writeln!(
            out,
            "{},{},{:.9},{:.9}",
            x,
            label,
            uniform_num[j] / uniform_den,
            weighted_num[j] / weighted_den
        )
        .unwrap();
    }
}
