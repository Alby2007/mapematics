// Rough-companion distribution data for Brief 33.
//
// For each endpoint x, set X = 2x+1.  A prime n <= x is counted at theta when
// the least prime factor of 2n+1 exceeds X^theta.  The scan uses an odd
// least-prime-factor table; at x = 10^9 the largest prime needed while sieving
// is below 2^16.

use std::collections::BTreeMap;
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::time::Instant;

fn build_odd_lpf(high: u64) -> Vec<u16> {
    let max_idx = (high / 2) as usize;
    let mut lpf = vec![0u16; max_idx + 1];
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
                    lpf[j] = p as u16;
                }
                j += step;
            }
        }
        p += 2;
    }
    lpf
}

#[inline]
fn lpf_odd(lpf: &[u16], n: u64) -> u64 {
    debug_assert_eq!(n % 2, 1);
    let lp = lpf[(n / 2) as usize];
    if lp == 0 { n } else { lp as u64 }
}

#[inline]
fn is_prime_any(lpf: &[u16], n: u64) -> bool {
    if n == 2 {
        true
    } else if n < 2 || n % 2 == 0 {
        false
    } else {
        lpf[(n / 2) as usize] == 0
    }
}

/// Least prime factor and Omega of an odd positive integer.
fn lpf_and_omega_odd(lpf: &[u16], mut n: u64) -> (Option<u64>, u32) {
    if n == 1 {
        return (None, 0);
    }
    let first = lpf_odd(lpf, n);
    let mut omega = 0u32;
    while n > 1 {
        let lp = lpf_odd(lpf, n);
        omega += 1;
        n /= lp;
    }
    (Some(first), omega)
}

fn primes_upto(n: u64) -> Vec<u64> {
    let mut composite = vec![false; (n + 1) as usize];
    let mut primes = Vec::new();
    for a in 2..=n {
        if !composite[a as usize] {
            primes.push(a);
            let mut m = a.saturating_mul(a);
            while m <= n {
                composite[m as usize] = true;
                m += a;
            }
        }
    }
    primes
}

fn sqrt_floor(x: u64) -> u64 {
    let mut r = (x as f64).sqrt() as u64;
    while r.saturating_add(1).saturating_mul(r.saturating_add(1)) <= x {
        r += 1;
    }
    while r.saturating_mul(r) > x {
        r -= 1;
    }
    r
}

/// Integrand obtained after evaluating the inner Buchstab-type integral.
fn triple_integrand(u: f64) -> f64 {
    if u >= 1.0 / 3.0 {
        0.0
    } else {
        (((1.0 - 2.0 * u) / u).ln()) / (u * (1.0 - u))
    }
}

/// Composite Simpson rule for the double integral described in the brief.
fn triple_integral_asymptotic(theta: f64) -> f64 {
    if theta >= 1.0 / 3.0 {
        return 0.0;
    }
    let upper = 1.0 / 3.0;
    // The integrand has the removable value zero at u = 1/3.  A million
    // Simpson panels make interpolation error negligible at printed precision.
    let panels = 1_000_000usize;
    let h = (upper - theta) / panels as f64;
    let mut total = triple_integrand(theta) + triple_integrand(upper);
    for i in 1..panels {
        let u = theta + i as f64 * h;
        total += (if i % 2 == 0 { 2.0 } else { 4.0 }) * triple_integrand(u);
    }
    total * h / 3.0
}

/// Finite-x Buchstab prediction for the Omega=2/Omega=1 ratio.
fn finite_ratio2(xcap: u64, theta: f64, primes: &[u64]) -> f64 {
    let xf = xcap as f64;
    let logx = xf.ln();
    let threshold = xf.powf(theta);
    let root = sqrt_floor(xcap);
    let mut sum = 0.0;
    for &p in primes {
        if (p as f64) <= threshold || p > root {
            continue;
        }
        sum += (1.0 / p as f64) * (logx / (xf / p as f64).ln());
    }
    sum
}

/// Finite-x Buchstab prediction for the Omega=3/Omega=1 ratio, using the
/// recursive prime-density factors described in the documentation.
fn finite_ratio3(xcap: u64, theta: f64, primes: &[u64]) -> f64 {
    if theta >= 1.0 / 3.0 {
        return 0.0;
    }
    let xf = xcap as f64;
    let logx = xf.ln();
    let threshold = xf.powf(theta);
    let mut sum = 0.0;
    for (ip, &p) in primes.iter().enumerate() {
        if (p as f64) <= threshold {
            continue;
        }
        if p.saturating_mul(p).saturating_mul(p) > xcap {
            break;
        }
        for &q in primes.iter().skip(ip) {
            if p.saturating_mul(q).saturating_mul(q) > xcap {
                break;
            }
            let pq = p * q;
            sum += (1.0 / pq as f64) * (logx / (xf / pq as f64).ln());
        }
    }
    sum
}

#[derive(Clone, Copy)]
struct ThetaSpec {
    label: &'static str,
    value: f64,
}

const THETAS: [ThetaSpec; 7] = [
    ThetaSpec { label: "0.20", value: 0.20 },
    ThetaSpec { label: "0.25", value: 0.25 },
    ThetaSpec { label: "0.30", value: 0.30 },
    ThetaSpec { label: "1/3", value: 1.0 / 3.0 },
    ThetaSpec { label: "0.35", value: 0.35 },
    ThetaSpec { label: "0.40", value: 0.40 },
    ThetaSpec { label: "0.45", value: 0.45 },
];

struct EndpointStats {
    x: u64,
    xcap: u64,
    counts: Vec<BTreeMap<u32, u64>>,
    totals: Vec<u64>,
}

impl EndpointStats {
    fn new(x: u64) -> Self {
        EndpointStats {
            x,
            xcap: 2 * x + 1,
            counts: (0..THETAS.len()).map(|_| BTreeMap::new()).collect(),
            totals: vec![0; THETAS.len()],
        }
    }

    fn observe(&mut self, least: u64, omega: u32) {
        let xf = self.xcap as f64;
        for (j, spec) in THETAS.iter().enumerate() {
            let threshold = xf.powf(spec.value).floor() as u64;
            if least > threshold {
                self.totals[j] += 1;
                *self.counts[j].entry(omega).or_insert(0) += 1;
            }
        }
    }
}

fn main() {
    let max_x: u64 = env::args()
        .nth(1)
        .unwrap_or_else(|| "100000000".to_string())
        .parse()
        .expect("bound must be a positive integer");
    let dist_path = env::args()
        .nth(2)
        .unwrap_or_else(|| "data/brief33_rough_distribution.csv".to_string());
    let comp_path = env::args()
        .nth(3)
        .unwrap_or_else(|| "data/brief33_rough_comparison.csv".to_string());

    let endpoints: Vec<u64> = [10_000_000u64, 100_000_000u64, 1_000_000_000u64]
        .iter()
        .copied()
        .filter(|x| *x <= max_x)
        .collect();
    if endpoints.is_empty() {
        panic!("maximum x is below the first endpoint 10^7");
    }

    let started = Instant::now();
    let high = 2u64.saturating_mul(max_x) + 1;
    eprintln!("building odd least-prime-factor table to {} ...", high);
    let lpf = build_odd_lpf(high);
    eprintln!("lpf table complete in {:?}; scanning ...", started.elapsed());

    let mut stats: Vec<EndpointStats> = endpoints.iter().map(|x| EndpointStats::new(*x)).collect();
    for n in 1..=max_x {
        if !is_prime_any(&lpf, n) {
            continue;
        }
        let comp = 2 * n + 1;
        let (least, omega) = lpf_and_omega_odd(&lpf, comp);
        let least = least.expect("companion is greater than one");
        for st in &mut stats {
            if n <= st.x {
                st.observe(least, omega);
            }
        }
    }

    let mut dist = BufWriter::new(File::create(&dist_path).expect("create distribution csv"));
    writeln!(dist, "x,X,theta,rough_total,omega,count,share_of_rough").unwrap();
    for st in &stats {
        for (j, spec) in THETAS.iter().enumerate() {
            for (omega, count) in &st.counts[j] {
                writeln!(
                    dist,
                    "{},{},{},{},{},{},{:.12}",
                    st.x,
                    st.xcap,
                    spec.label,
                    st.totals[j],
                    omega,
                    count,
                    (*count as f64) / (st.totals[j] as f64)
                ).unwrap();
            }
        }
    }

    let mut comp = BufWriter::new(File::create(&comp_path).expect("create comparison csv"));
    writeln!(
        comp,
        "x,X,theta,rough_total,omega1,omega2,omega3,observed_ratio2,observed_ratio3,asymptotic_ratio2,finite_ratio2,asymptotic_ratio3,finite_ratio3"
    ).unwrap();
    for st in &stats {
        let primes = primes_upto(sqrt_floor(st.xcap));
        for (j, spec) in THETAS.iter().enumerate() {
            let omega1 = *st.counts[j].get(&1).unwrap_or(&0);
            let omega2 = *st.counts[j].get(&2).unwrap_or(&0);
            let omega3 = *st.counts[j].get(&3).unwrap_or(&0);
            let o1 = omega1 as f64;
            let obs2 = if omega1 == 0 { 0.0 } else { omega2 as f64 / o1 };
            let obs3 = if omega1 == 0 { 0.0 } else { omega3 as f64 / o1 };
            let asym2 = ((1.0 - spec.value) / spec.value).ln();
            let fin2 = finite_ratio2(st.xcap, spec.value, &primes);
            let asym3 = triple_integral_asymptotic(spec.value);
            let fin3 = finite_ratio3(st.xcap, spec.value, &primes);
            writeln!(
                comp,
                "{},{},{},{},{},{},{},{:.12},{:.12},{:.12},{:.12},{:.12},{:.12}",
                st.x, st.xcap, spec.label, st.totals[j], omega1, omega2, omega3,
                obs2, obs3, asym2, fin2, asym3, fin3
            ).unwrap();
        }
    }
    eprintln!("scan complete in {:?}", started.elapsed());
}
