// Full-population companion-factor interval data for Brief 32.
//
// The interval condition is exact for integer primes: x^alpha < l <= x^beta
// is tested as floor(x^alpha) < l <= floor(x^beta).  Least prime factors of
// odd numbers up to 2x+1 are sieved once.

use std::collections::BTreeMap;
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::time::Instant;

fn pow_leq(mut base: u64, mut exp: u32, limit: u64) -> bool {
    let mut acc = 1u64;
    while exp != 0 {
        if exp & 1 != 0 {
            if acc > limit / base {
                return false;
            }
            acc *= base;
        }
        exp >>= 1;
        if exp != 0 {
            if base > limit / base {
                return false;
            }
            base *= base;
        }
    }
    true
}

/// Exact floor of the kth root, with a floating guess corrected exactly.
fn integer_kth_root_floor(x: u64, k: u32) -> u64 {
    let guess = ((x as f64).powf(1.0 / k as f64).floor() as u64).saturating_add(2);
    let mut r = guess.min(x.max(1));
    while r != 0 && !pow_leq(r, k, x) {
        r -= 1;
    }
    while pow_leq(r.saturating_add(1), k, x) {
        r += 1;
    }
    r
}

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
fn spf_odd(lpf: &[u16], n: u64) -> Option<u64> {
    if n == 1 {
        return None;
    }
    debug_assert_eq!(n % 2, 1);
    let lp = lpf[(n / 2) as usize];
    if lp == 0 {
        Some(n)
    } else {
        Some(lp as u64)
    }
}

#[inline]
fn spf_any(lpf: &[u16], n: u64) -> Option<u64> {
    if n == 1 {
        None
    } else if n % 2 == 0 {
        Some(2)
    } else {
        spf_odd(lpf, n)
    }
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

/// Prime factors of an odd number, with multiplicity.
fn prime_factors_odd(lpf: &[u16], mut n: u64) -> Vec<u64> {
    let mut out = Vec::new();
    while n > 1 {
        let lp = lpf[(n / 2) as usize];
        if lp == 0 {
            out.push(n);
            break;
        }
        out.push(lp as u64);
        n /= lp as u64;
    }
    out
}

#[derive(Clone, Copy)]
struct PairSpec {
    label: &'static str,
    alpha_num: u32,
    alpha_den: u32,
    root_low: u32,
}

const PAIRS: [PairSpec; 3] = [
    PairSpec { label: "1/4,1/2", alpha_num: 1, alpha_den: 4, root_low: 4 },
    PairSpec { label: "1/10,1/2", alpha_num: 1, alpha_den: 10, root_low: 10 },
    PairSpec { label: "1/3,1/2", alpha_num: 1, alpha_den: 3, root_low: 3 },
];

struct PairStats {
    low: u64,
    high: u64,
    count: u64,
    survivors_tenth: u64,
    survivors_quarter: u64,
    omega_counts: BTreeMap<u32, u64>,
}

impl PairStats {
    fn new(x: u64, spec: PairSpec) -> Self {
        PairStats {
            low: integer_kth_root_floor(x, spec.root_low),
            high: integer_kth_root_floor(x, 2),
            count: 0,
            survivors_tenth: 0,
            survivors_quarter: 0,
            omega_counts: BTreeMap::new(),
        }
    }
}

struct EndpointStats {
    x: u64,
    z_tenth: u64,
    z_quarter: u64,
    pairs: Vec<PairStats>,
}

impl EndpointStats {
    fn new(x: u64) -> Self {
        EndpointStats {
            x,
            z_tenth: integer_kth_root_floor(x, 10),
            z_quarter: integer_kth_root_floor(x, 4),
            pairs: PAIRS.iter().map(|spec| PairStats::new(x, *spec)).collect(),
        }
    }

    fn observe_prime(&mut self, factors: &[u64], survivor_tenth: bool, survivor_quarter: bool) {
        let omega = factors.len() as u32;
        for pair in &mut self.pairs {
            let hit = factors.iter().any(|p| pair.low < *p && *p <= pair.high);
            if hit {
                pair.count += 1;
                if survivor_tenth {
                    pair.survivors_tenth += 1;
                }
                if survivor_quarter {
                    pair.survivors_quarter += 1;
                }
                *pair.omega_counts.entry(omega).or_insert(0) += 1;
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
    let summary_path = env::args()
        .nth(2)
        .unwrap_or_else(|| "data/brief32_full_interval_summary.csv".to_string());
    let omega_path = env::args()
        .nth(3)
        .unwrap_or_else(|| "data/brief32_full_interval_omega.csv".to_string());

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
        let spf_n = spf_any(&lpf, n).unwrap_or(u64::MAX);
        let spf_c = spf_odd(&lpf, comp).unwrap_or(u64::MAX);
        let factors = prime_factors_odd(&lpf, comp);
        for st in &mut stats {
            if n > st.x {
                continue;
            }
            let survivor_tenth = spf_n > st.z_tenth && spf_c > st.z_tenth;
            let survivor_quarter = spf_n > st.z_quarter && spf_c > st.z_quarter;
            st.observe_prime(&factors, survivor_tenth, survivor_quarter);
        }
    }

    let mut summary = BufWriter::new(File::create(&summary_path).expect("create summary csv"));
    writeln!(
        summary,
        "x,alpha,beta,low_floor,high_floor,N,N_over_x_over_logx,survivors_z_x1_10,survivors_z_x1_4,survivor_share_z_x1_10,survivor_share_z_x1_4,share_times_logx_z_x1_10,share_times_logx_z_x1_4"
    ).unwrap();
    let mut omega_out = BufWriter::new(File::create(&omega_path).expect("create omega csv"));
    writeln!(omega_out, "x,alpha,beta,omega_companion,count,share_in_N").unwrap();

    for st in &stats {
        let lx = (st.x as f64).ln();
        let scale = st.x as f64 / lx;
        println!("x = {}", st.x);
        for (pair, spec) in st.pairs.iter().zip(PAIRS.iter()) {
            let n = pair.count as f64;
            let share10 = pair.survivors_tenth as f64 / n;
            let share4 = pair.survivors_quarter as f64 / n;
            writeln!(
                summary,
                "{},{},{},{},{},{},{:.12},{},{},{:.12},{:.12},{:.12},{:.12}",
                st.x,
                spec.alpha_num as f64 / spec.alpha_den as f64,
                0.5,
                pair.low,
                pair.high,
                pair.count,
                pair.count as f64 / scale,
                pair.survivors_tenth,
                pair.survivors_quarter,
                share10,
                share4,
                share10 * lx,
                share4 * lx
            ).unwrap();
            println!(
                "  ({}) N={} N/(x/log x)={:.6} surv10={} share10*logx={:.6} surv4={} share4*logx={:.6}",
                spec.label,
                pair.count,
                pair.count as f64 / scale,
                pair.survivors_tenth,
                share10 * lx,
                pair.survivors_quarter,
                share4 * lx
            );
            for (omega, count) in &pair.omega_counts {
                writeln!(
                    omega_out,
                    "{},{},{},{},{},{:.12}",
                    st.x,
                    spec.alpha_num as f64 / spec.alpha_den as f64,
                    0.5,
                    omega,
                    count,
                    *count as f64 / n
                ).unwrap();
            }
        }
    }
    eprintln!("complete in {:?}", started.elapsed());
}
