// Sophie Germain prime counting data for Brief 29.
// Odd-only bitset sieve up to twice the requested bound.

use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::time::Instant;

const C_SG: f64 = 1.320_323_631_693_739_0;

#[inline]
fn bit_is_set(bits: &[u64], idx: usize) -> bool {
    (bits[idx >> 6] >> (idx & 63)) & 1 != 0
}

#[inline]
fn clear_bit(bits: &mut [u64], idx: usize) {
    bits[idx >> 6] &= !(1u64 << (idx & 63));
}

#[inline]
fn is_prime(bits: &[u64], n: u64) -> bool {
    if n == 2 {
        true
    } else if n < 2 || n % 2 == 0 {
        false
    } else {
        bit_is_set(bits, (n / 2) as usize)
    }
}

/// Bitset of odd prime candidates up to `high`, inclusive.  Index `i`
/// represents the odd number `2i + 1`.
fn sieve_odd_primes(high: u64) -> Vec<u64> {
    let max_idx = (high / 2) as usize;
    let words = max_idx / 64 + 1;
    let mut bits = vec![u64::MAX; words];
    clear_bit(&mut bits, 0); // 1 is not prime
    let root = (high as f64).sqrt() as u64 + 1;
    let mut p = 3u64;
    while p <= root {
        if is_prime(&bits, p) {
            let start = p.saturating_mul(p);
            if start > high {
                break;
            }
            let step = p as usize; // odd multiples advance by 2p, hence by p indices
            let mut j = (start / 2) as usize;
            while j <= max_idx {
                clear_bit(&mut bits, j);
                j += step;
            }
        }
        p += 2;
    }
    bits
}

/// Simpson approximation to int_2^x dt/(log t)^2.
fn inv_log_sq_integral(x: f64) -> f64 {
    if x <= 2.0 {
        return 0.0;
    }
    let n = 100_000usize;
    let h = (x - 2.0) / n as f64;
    let f = |t: f64| 1.0 / (t.ln() * t.ln());
    let mut sum = f(2.0) + f(x);
    for i in 1..n {
        let t = 2.0 + i as f64 * h;
        sum += if i % 2 == 0 { 2.0 * f(t) } else { 4.0 * f(t) };
    }
    sum * h / 3.0
}

fn main() {
    let max_x: u64 = env::args()
        .nth(1)
        .unwrap_or_else(|| "1000000000".to_string())
        .parse()
        .expect("bound must be a positive integer");
    let out_path = env::args()
        .nth(2)
        .unwrap_or_else(|| "data/brief29_sg_scan.csv".to_string());
    let started = Instant::now();
    eprintln!("sieving odd numbers to {} ...", 2u64.saturating_mul(max_x));
    let bits = sieve_odd_primes(2u64.saturating_mul(max_x));
    eprintln!("sieve complete in {:?}; scanning ...", started.elapsed());

    let mut count = 0u64;
    let mut previous_sg = 0u64;
    let mut largest_gap = 0u64;
    let mut largest_gap_at = 0u64;
    let mut largest_relative = 0f64;
    let mut largest_relative_at = 0u64;

    if max_x >= 2 && is_prime(&bits, 2) && is_prime(&bits, 5) {
        count = 1;
        previous_sg = 2;
    }

    let mut checkpoint = 10u64;
    let mut rows: Vec<(u64, u64, f64, f64, u64, u64, f64, u64)> = Vec::new();

    let mut n = 3u64;
    while n <= max_x {
        // Powers of ten are even, so an odd scan index crossing a checkpoint
        // means that every candidate up to that checkpoint has already been
        // processed.  Record before considering the current larger candidate.
        while checkpoint < n && checkpoint <= max_x {
            let predicted = C_SG * inv_log_sq_integral(checkpoint as f64);
            let ratio = if predicted == 0.0 {
                0.0
            } else {
                count as f64 / predicted
            };
            rows.push(
                (
                    checkpoint,
                    count,
                    predicted,
                    ratio,
                    largest_gap,
                    largest_gap_at,
                    largest_relative,
                    largest_relative_at,
                ),
            );
            checkpoint = checkpoint.saturating_mul(10);
        }
        if is_prime(&bits, n) && is_prime(&bits, 2 * n + 1) {
            count += 1;
            if previous_sg != 0 {
                let gap = n - previous_sg;
                let rel = gap as f64 / previous_sg as f64;
                if gap > largest_gap {
                    largest_gap = gap;
                    largest_gap_at = previous_sg;
                }
                if rel > largest_relative {
                    largest_relative = rel;
                    largest_relative_at = previous_sg;
                }
            }
            previous_sg = n;
        }
        n += 2;
    }

    // If the requested endpoint itself is not a power of ten, append it.
    let mut last_power = 1u64;
    while last_power <= max_x {
        if last_power > u64::MAX / 10 {
            break;
        }
        let next = last_power * 10;
        if next > max_x {
            break;
        }
        last_power = next;
    }
    if rows.last().map_or(true, |row| row.0 != max_x) {
        let predicted = C_SG * inv_log_sq_integral(max_x as f64);
        rows.push(
            (
                max_x,
                count,
                predicted,
                count as f64 / predicted,
                largest_gap,
                largest_gap_at,
                largest_relative,
                largest_relative_at,
            ),
        );
    }

    let file = File::create(&out_path).expect("cannot create output file");
    let mut out = BufWriter::new(file);
    writeln!(
        out,
        "x,piSG,csg_integral,ratio,largest_gap,largest_gap_at,largest_relative_gap,largest_relative_gap_at"
    )
    .unwrap();
    for row in rows {
        writeln!(
            out,
            "{},{},{:.12},{:.12},{},{},{:.12},{}",
            row.0, row.1, row.2, row.3, row.4, row.5, row.6, row.7
        )
        .unwrap();
    }
    eprintln!("scan complete in {:?}; wrote {}", started.elapsed(), out_path);
}
