// Brief 40 independent cover recomputation: brute-force evaluation of the
// piece constants from first principles, no shared code with the Python
// optimiser.  Confirms the headline all-x constant.
use std::f64::consts::LN_2;

fn q6(x: f64) -> f64 {
    x.powi(5)/120.0 + 5.0*x.powi(4)/24.0 + 5.0*x.powi(3)/3.0 + 5.0*x*x + 5.0*x + 1.0
}

fn dlow(k: u32) -> f64 {
    let lo = 0.6931471803f64;
    let hi = 0.6931471808f64;
    (k as f64*lo).powi(2)/3.0 + (-0.2160)*(k as f64*hi) + 2.8400 - 4.0*(0.5f64).powi(k as i32)
}

fn ecand(k: u32) -> f64 {
    let hi = 0.6931471808f64;
    let y = (2f64).powi(2*k as i32);
    y * q6(2.0*k as f64*hi)
}

fn cupper(k: u32, a: u32, b: u32) -> f64 {
    let hi = 0.6931471808f64;
    let main = (b as f64*hi).powi(2) / dlow(k);
    let div = ecand(k) * (b as f64*hi).powi(2) / (2f64).powi(a as i32);
    let height = ((2f64).powi(k as i32) + 1.0) * (b as f64*hi).powi(2) / (2f64).powi(a as i32);
    main + div + height
}

fn best_piece(a: u32, budget: f64) -> Option<(u32, u32, f64)> {
    let mut best: Option<(u32, u32, f64)> = None;
    for k in 7..45u32 {
        for b in (a+1)..100u32 {
            let c = cupper(k, a, b);
            if c <= budget {
                if best.is_none() || b > best.unwrap().1 {
                    best = Some((k, b, c));
                }
            } else {
                break;
            }
        }
    }
    best
}

fn cover(a0: u32, budget: f64) -> Option<Vec<(u32, u32, u32, f64)>> {
    let mut a = a0;
    let mut pieces = Vec::new();
    while a < 99 {
        let bp = best_piece(a, budget)?;
        pieces.push((bp.0, a, bp.1, bp.2));
        a = bp.1;
    }
    Some(pieces)
}

fn cost(a0: u32) -> f64 {
    let (mut lo, mut hi) = (40.0f64, 100.0f64);
    for _ in 0..60 {
        let mid = (lo+hi)/2.0;
        if cover(a0, mid).is_some() { hi = mid; } else { lo = mid; }
    }
    hi
}

fn main() {
    let _ = LN_2;
    let mut results = Vec::new();
    for a0 in 30..42u32 {
        let c = cost(a0);
        let small = (a0 as f64 * 0.6931471808).powi(2)/10.0 + 6.0;
        let total = c.max(small);
        results.push((total, a0, c, small));
        println!("a0={}: worst-piece {:.3} small-x {:.2} -> all-x {:.3}", a0, c, small, total);
    }
    let best = results.iter().cloned().fold((1e9, 0u32, 0.0, 0.0), |acc, r| if r.0 < acc.0 { r } else { acc });
    println!("BEST all-x constant: {:.3} at cutover a0 = {}", best.0, best.1);
    if let Some(pieces) = cover(best.1, best.2 + 0.01) {
        println!("pieces:");
        for (k, a, b, c) in &pieces {
            println!("  ({}; {}, {}) = {:.3}", k, a, b, c);
        }
    }
}
