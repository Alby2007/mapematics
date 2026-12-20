// Exact finite sieve-denominator comparison data for Brief 34.
//
// The Selberg local density for the Sophie Germain pair is nu(2)=1/2 and
// nu(p)=2/p for odd primes.  Hence the squarefree Selberg term is 1 at 2 and
// 2/(p-2) at odd primes, while the completely multiplicative rad-expansion
// weight h uses nu(p)^k on p^k.  A linear sieve tabulates these quantities for
// every n <= 2^max_k and cumulative sums are printed at dyadic cutoffs.
//
// Usage: brief34_denominator [max_k] [output.csv]

use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};

#[inline]
fn nu(p: usize) -> f64 {
    if p == 2 { 0.5 } else { 2.0 / p as f64 }
}

#[inline]
fn selberg_factor(p: usize) -> f64 {
    if p == 2 { 1.0 } else { 2.0 / (p as f64 - 2.0) }
}

fn main() {
    let max_k: usize = env::args()
        .nth(1)
        .unwrap_or_else(|| "25".to_string())
        .parse()
        .expect("max_k must be a nonnegative integer");
    let out_path = env::args()
        .nth(2)
        .unwrap_or_else(|| "data/brief34_denominator.csv".to_string());
    assert!(max_k >= 1, "max_k must be positive");
    let nmax = 1usize << max_k;

    let mut primes: Vec<usize> = Vec::new();
    let mut composite = vec![false; nmax + 1];
    let mut squarefree = vec![true; nmax + 1];
    let mut tau = vec![0u32; nmax + 1];
    let mut least_exp = vec![0u8; nmax + 1];
    let mut h = vec![0.0f64; nmax + 1];
    let mut selprod = vec![0.0f64; nmax + 1];
    tau[1] = 1;
    h[1] = 1.0;
    selprod[1] = 1.0;

    for i in 2..=nmax {
        if !composite[i] {
            primes.push(i);
            tau[i] = 2;
            least_exp[i] = 1;
            h[i] = nu(i);
            selprod[i] = selberg_factor(i);
        }
        for &p in &primes {
            let ip = i.saturating_mul(p);
            if ip > nmax {
                break;
            }
            composite[ip] = true;
            h[ip] = h[i] * nu(p);
            if i % p == 0 {
                squarefree[ip] = false;
                let e = least_exp[i];
                least_exp[ip] = e + 1;
                tau[ip] = tau[i] / (e as u32 + 1) * (e as u32 + 2);
                selprod[ip] = selprod[i];
                break;
            } else {
                squarefree[ip] = squarefree[i];
                least_exp[ip] = 1;
                tau[ip] = tau[i] * 2;
                selprod[ip] = selprod[i] * selberg_factor(p);
            }
        }
    }

    let mut out = BufWriter::new(File::create(&out_path).expect("create output csv"));
    writeln!(
        out,
        "k,R,D_exact,h_sum,odd_tau_sum,log_sq_div_8,log_sq_div_4,log_sq_div_4_minus_log,log_sq_div_3,log_sq_div_2CSG,odd_tau_linear_coeff,h_sum_minus_log_sq_div_4_plus_half_log_plus_2_5"
    )
    .unwrap();
    let csg = 1.320323631693739f64;
    let mut dsum = 0.0f64;
    let mut hsum = 0.0f64;
    let mut oddtau = 0.0f64;
    let mut next_k = 0usize;
    for n in 1..=nmax {
        if squarefree[n] {
            dsum += selprod[n];
        }
        hsum += h[n];
        if n % 2 == 1 {
            oddtau += tau[n] as f64 / n as f64;
        }
        if next_k <= max_k && n == (1usize << next_k) {
            let l = (n as f64).ln();
            let l2 = l * l;
            let odd_linear = if l > 0.0 { (oddtau - l2 / 8.0) / l } else { 0.0 };
            let clean_margin = hsum - (l2 / 4.0 + l / 2.0 + 2.0 / 5.0);
            writeln!(
                out,
                "{},{},{:.9},{:.9},{:.9},{:.9},{:.9},{:.9},{:.9},{:.9},{:.9},{:.9}",
                next_k,
                n,
                dsum,
                hsum,
                oddtau,
                l2 / 8.0,
                l2 / 4.0,
                l2 / 4.0 - l,
                l2 / 3.0,
                l2 / (2.0 * csg),
                odd_linear,
                clean_margin
            )
            .unwrap();
            next_k += 1;
        }
    }
}
