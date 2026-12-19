// Sophie Germain sieve-survivor shape data for Brief 31.
//
// One odd least-prime-factor sieve is used up to 2x+1.  Index i in `lpf`
// represents the odd number 2i+1; zero means 1 or a prime.  Every composite
// odd entry is marked by its least prime factor, which fits in u16 because it
// is at most sqrt(2x+1) for the requested ranges.

use std::collections::BTreeMap;
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::time::Instant;

const HIST_BINS: usize = 48;
const HIST_WIDTH: f64 = 0.025;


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

/// Exact floor of the kth root, using the floating value only as a nearby
/// initial guess and then correcting it with exact integer arithmetic.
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
            // Odd multiples of p advance by 2p in value, hence by p in index.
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
        Some(n) // n itself is prime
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

fn omega_odd(lpf: &[u16], mut n: u64) -> u32 {
    let mut omega = 0u32;
    while n > 1 {
        let lp = lpf[(n / 2) as usize];
        if lp == 0 {
            omega += 1; // n is prime
            break;
        }
        omega += 1;
        n /= lp as u64;
    }
    omega
}

fn omega_any(lpf: &[u16], mut n: u64) -> u32 {
    let mut omega = 0u32;
    while n % 2 == 0 && n != 0 {
        omega += 1;
        n /= 2;
    }
    omega + omega_odd(lpf, n)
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

struct EndpointStats {
    x: u64,
    z_quarter: u64,
    z_ninth: u64,
    shapes_quarter: BTreeMap<(u32, u32), u64>,
    shapes_ninth: BTreeMap<(u32, u32), u64>,
    total_quarter: u64,
    total_ninth: u64,
    both_prime_quarter: u64,
    both_prime_ninth: u64,
    prime_inputs: u64,
    spf_histogram: [u64; HIST_BINS],
}

impl EndpointStats {
    fn new(x: u64) -> Self {
        EndpointStats {
            x,
            z_quarter: integer_kth_root_floor(x, 4),
            z_ninth: integer_kth_root_floor(x, 9),
            shapes_quarter: BTreeMap::new(),
            shapes_ninth: BTreeMap::new(),
            total_quarter: 0,
            total_ninth: 0,
            both_prime_quarter: 0,
            both_prime_ninth: 0,
            prime_inputs: 0,
            spf_histogram: [0; HIST_BINS],
        }
    }

    fn observe(&mut self, lpf: &[u16], n: u64) {
        let comp = 2 * n + 1;
        let spf_n = spf_any(lpf, n);
        let spf_c = spf_odd(lpf, comp);
        let small_n = spf_n.unwrap_or(u64::MAX);
        let small_c = spf_c.unwrap_or(u64::MAX);

        let survives_quarter = small_n > self.z_quarter && small_c > self.z_quarter;
        let survives_ninth = small_n > self.z_ninth && small_c > self.z_ninth;

        if survives_quarter || survives_ninth {
            let on = omega_any(lpf, n);
            let oc = omega_odd(lpf, comp);
            let both_prime = on == 1 && oc == 1;
            if survives_quarter {
                *self.shapes_quarter.entry((on, oc)).or_insert(0) += 1;
                self.total_quarter += 1;
                if both_prime {
                    self.both_prime_quarter += 1;
                }
            }
            if survives_ninth {
                *self.shapes_ninth.entry((on, oc)).or_insert(0) += 1;
                self.total_ninth += 1;
                if both_prime {
                    self.both_prime_ninth += 1;
                }
            }
        }

        if is_prime_any(lpf, n) {
            self.prime_inputs += 1;
            if let Some(q) = spf_c {
                let u = (q as f64).ln() / (self.x as f64).ln();
                let mut bin = (u / HIST_WIDTH).floor() as usize;
                if bin >= HIST_BINS {
                    bin = HIST_BINS - 1;
                }
                self.spf_histogram[bin] += 1;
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
    let shape_path = env::args()
        .nth(2)
        .unwrap_or_else(|| "data/brief31_survivor_shapes.csv".to_string());
    let hist_path = env::args()
        .nth(3)
        .unwrap_or_else(|| "data/brief31_spf_log_histogram.csv".to_string());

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
        for st in &mut stats {
            if n <= st.x {
                st.observe(&lpf, n);
            }
        }
    }

    let shape_file = File::create(&shape_path).expect("cannot create survivor-shape output");
    let mut out = BufWriter::new(shape_file);
    writeln!(
        out,
        "x,z_exponent,z,omega_n,omega_companion,count,share_of_survivors,total_survivors,both_prime_count,both_prime_share"
    )
    .unwrap();
    for st in &stats {
        for (label, z, shapes, total, both) in [
            ("1/4", st.z_quarter, &st.shapes_quarter, st.total_quarter, st.both_prime_quarter),
            ("1/9", st.z_ninth, &st.shapes_ninth, st.total_ninth, st.both_prime_ninth),
        ] {
            for ((on, oc), count) in shapes {
                writeln!(
                    out,
                    "{},{},{},{},{},{},{:.12},{},{},{:.12}",
                    st.x,
                    label,
                    z,
                    on,
                    oc,
                    count,
                    *count as f64 / total as f64,
                    total,
                    both,
                    both as f64 / total as f64
                )
                .unwrap();
            }
        }
    }

    let hist_file = File::create(&hist_path).expect("cannot create spf histogram output");
    let mut hout = BufWriter::new(hist_file);
    writeln!(hout, "x,bin,u_left,u_right,count,share,prime_inputs").unwrap();
    for st in &stats {
        for (bin, count) in st.spf_histogram.iter().enumerate() {
            if *count != 0 {
                writeln!(
                    hout,
                    "{},{},{:.6},{:.6},{},{:.12},{}",
                    st.x,
                    bin,
                    bin as f64 * HIST_WIDTH,
                    (bin + 1) as f64 * HIST_WIDTH,
                    count,
                    *count as f64 / st.prime_inputs as f64,
                    st.prime_inputs
                )
                .unwrap();
            }
        }
    }

    for st in &stats {
        eprintln!(
            "x={}: survivors z=x^(1/4): {} (both prime {:.6}); z=x^(1/9): {} (both prime {:.6}); prime inputs {}",
            st.x,
            st.total_quarter,
            st.both_prime_quarter as f64 / st.total_quarter as f64,
            st.total_ninth,
            st.both_prime_ninth as f64 / st.total_ninth as f64,
            st.prime_inputs
        );
    }
    eprintln!("scan complete in {:?}; wrote {} and {}", started.elapsed(), shape_path, hist_path);
}
