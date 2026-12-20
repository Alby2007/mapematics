// Brief 41 Workstream 2, Step 2.1: the loss ladder for the denominator.
//
// For R = 2^k, k = 2..24:
//   D_exact(R) = sum_{d <= R, sqfree} g(d),   g(2)=1, g(p)=2/(p-2)
//   sgHsum(R)  = sum_{n <= R} sgH(n),          sgH(p^j) = nu(p)^j, nu(2)=1/2, nu(p)=2/p
//   HA/HB/HC(R) = multiplicative minorants of Brief 39
//   T(M,R)     = sum_{n: rad(n) <= R, n <= M*R} sgH(n)  for M = 1,2,4,8,16,64
//   residuals D_exact - T(M,R)
//   missing-mass decomposition of D_exact - sgHsum by category
//
// T(M,R) algorithm: enumerate squarefree d <= R via the spf sieve, then for
// each d recurse over exponent increments of the primes of d, pruning on
// n <= M*R.  Every exponent vector (e_p >= 1 over p | d) corresponds to exactly
// one n with rad(n) = d, with sgH(n) = prod nu(p)^{e_p}.  NOT a naive scan up
// to M*R.  Cross-checked: T(1,R) must equal sgHsum(R) exactly, and a Python
// brute force up to k = 12 cross-checks the rest.
//
// Output: data/brief41_ladder.csv, data/brief41_gapmass.csv, printed tables.

use std::fs;

const KMAX: u32 = 24;
const MS: [u32; 6] = [1, 2, 4, 8, 16, 64];

fn nu(p: usize) -> f64 {
    if p == 2 { 0.5 } else { 2.0 / p as f64 }
}

// recursion over exponent vectors for one squarefree d.
// primes: prime factors of d; idx: current prime index;
// n: current integer; sgh: current sgH value; lim: M*R bound.
// accumulates into the per-M accumulators.
struct Acc {
    // per M: total T sum; and gap-mass category accumulators (n > R terms only)
    t: [f64; 6],
    gap_total: f64,
    gap_div4: f64,
    gap_div9: f64,
    gap_div25: f64,
    gap_ratio: [f64; 5], // n/rad >= 2,3,4,6,8
}

fn recurse(
    primes: &[usize],
    idx: usize,
    n: u64,
    rad: u64,
    sgh: f64,
    r: u64,
    acc: &mut Acc,
) {
    // the current n (with rad(n) = rad) is a valid term for every M with n <= M*R
    for (mi, &m) in MS.iter().enumerate() {
        if n <= m as u64 * r {
            acc.t[mi] += sgh;
        }
    }
    if n > r {
        // part of the missing mass D_exact - sgHsum
        acc.gap_total += sgh;
        if n % 4 == 0 {
            acc.gap_div4 += sgh;
        }
        if n % 9 == 0 {
            acc.gap_div9 += sgh;
        }
        if n % 25 == 0 {
            acc.gap_div25 += sgh;
        }
        let ratio = n / rad; // integer division is exact here: rad | n
        for (i, &th) in [2u64, 3, 4, 6, 8].iter().enumerate() {
            if ratio >= th {
                acc.gap_ratio[i] += sgh;
            }
        }
    }
    if idx >= primes.len() {
        return;
    }
    let p = primes[idx];
    let nup = nu(p);
    // exponent e >= 1 of p; n already contains p^1 (since p | d | n), so the
    // recursion increments the exponent beyond what d contributes.
    // We handle the increment here: the caller passes n with rad exactly d.
    // Increase exponent of p: multiply n by p, sgh by nu(p), while n*p <= 64*R
    // (the largest truncation).  Then recurse to the next prime at each step.
    let mut nn = n;
    let mut ss = sgh;
    loop {
        if nn > (64u64 * r) / p as u64 {
            break;
        }
        nn = nn.wrapping_mul(p as u64);
        ss *= nup;
        if nn > 64 * r {
            break;
        }
        recurse(primes, idx + 1, nn, rad, ss, r, acc);
    }
    // also continue to the next prime without incrementing this one
    recurse(primes, idx + 1, n, rad, sgh, r, acc);
}

fn main() {
    let n: usize = 1 << KMAX;
    println!("sieving to {}", n);
    let mut spf = vec![0u32; n + 1];
    for i in 2..=n {
        if spf[i] == 0 {
            spf[i] = i as u32;
            if i <= n / i {
                let mut j = i * i;
                while j <= n {
                    if spf[j] == 0 {
                        spf[j] = i as u32;
                    }
                    j += i;
                }
            }
        }
    }
    let mut pp = vec![1u32; n + 1];
    let mut ex = vec![0u8; n + 1];
    for i in 2..=n {
        let p = spf[i] as usize;
        let m = i / p;
        if m > 1 && spf[m] == p as u32 {
            pp[i] = pp[m] * p as u32;
            ex[i] = ex[m] + 1;
        } else {
            pp[i] = p as u32;
            ex[i] = 1;
        }
    }

    let mut gsqf = vec![0f64; n + 1];
    let mut sg = vec![0f64; n + 1];
    let mut ha = vec![0f64; n + 1];
    let mut hb = vec![0f64; n + 1];
    let mut hc = vec![0f64; n + 1];
    gsqf[1] = 1.0;
    sg[1] = 1.0;
    ha[1] = 1.0;
    hb[1] = 1.0;
    hc[1] = 1.0;
    let hpv = |p: usize, j: u32, exact_upto: usize| -> f64 {
        if p <= exact_upto {
            nu(p).powi(j as i32)
        } else {
            (j as f64 + 1.0) / (p as f64).powi(j as i32)
        }
    };
    println!("evaluating multiplicative functions");
    for i in 2..=n {
        let p = spf[i] as usize;
        let j = ex[i] as u32;
        let m = i / pp[i] as usize;
        if j == 1 && (m == 1 || gsqf[m] != 0.0) {
            let gp = if p == 2 { 1.0f64 } else { 2.0 / (p as f64 - 2.0) };
            let gm = if m == 1 { 1.0f64 } else { gsqf[m] };
            gsqf[i] = gp * gm;
        }
        sg[i] = nu(p).powi(j as i32) * sg[m];
        ha[i] = hpv(p, j, 3) * ha[m];
        hb[i] = hpv(p, j, 5) * hb[m];
        hc[i] = hpv(p, j, 7) * hc[m];
    }

    // cumulative sums at powers of 2
    println!("accumulating");
    let l2 = 2.0f64.ln();
    let mut out = String::from(
        "k,R,D_exact,sgHsum,HA,HB,HC,T2,T4,T8,T16,T64,res2,res4,res8,res16,res64,proved\n",
    );
    let mut cd = vec![0f64; n + 1];
    let mut cs = vec![0f64; n + 1];
    let mut ca = vec![0f64; n + 1];
    let mut cb = vec![0f64; n + 1];
    let mut cc = vec![0f64; n + 1];
    cd[1] = gsqf[1];
    cs[1] = sg[1];
    ca[1] = ha[1];
    cb[1] = hb[1];
    cc[1] = hc[1];
    for i in 2..=n {
        cd[i] = cd[i - 1] + gsqf[i];
        cs[i] = cs[i - 1] + sg[i];
        ca[i] = ca[i - 1] + ha[i];
        cb[i] = cb[i - 1] + hb[i];
        cc[i] = cc[i - 1] + hc[i];
    }

    // proved refined form coefficients (real values)
    let log7 = 7.0f64.ln();
    let log11 = 11.0f64.ln();
    let log5 = 5.0f64.ln();
    let log103 = (10.0f64 / 3.0).ln();
    let strip3g1 = 3.0 * (2.0 / 5.0 - (log7 + log11) / 18.0 + 3.0 / 20.0) - (2.0 / 3.0) * log103;
    let strip3g0 = 3.0 * ((log7 * log7 + log11 * log11) / 36.0 - log5 / 15.0 + 81.0 / 400.0)
        + log103 * log103 / 3.0
        - 2.0 * strip3g1 * log103;
    let strip2f1 = 2.0 * (strip3g1 - l2 / 3.0);
    let strip2f0 = 2.0 * strip3g0 + l2 * l2 / 3.0 - strip2f1 * l2;
    println!("strip2f1 = {:.8}, strip2f0 = {:.8}", strip2f1, strip2f0);

    // T(M,R) by radical enumeration, one k at a time.
    // accumulate per-k results
    let mut tvals: Vec<[f64; 6]> = vec![[0.0; 6]; (KMAX + 1) as usize];
    let mut gapmass: Vec<(f64, f64, f64, f64, [f64; 5])> =
        vec![(0.0, 0.0, 0.0, 0.0, [0.0; 5]); (KMAX + 1) as usize];
    println!("radical enumeration");
    // enumerate squarefree d from 1..=n using the sieve data (squarefree <=> ex pattern)
    // iterate d, collect prime factors, recurse.
    for d in 1..=n {
        // squarefree test via spf
        let mut x = d;
        let mut primes: Vec<usize> = Vec::new();
        let mut sqfree = true;
        let mut sgd = 1.0f64;
        while x > 1 {
            let p = spf[x] as usize;
            let mut cnt = 0;
            while x % p == 0 {
                x /= p;
                cnt += 1;
            }
            if cnt > 1 {
                sqfree = false;
                break;
            }
            primes.push(p);
            sgd *= nu(p);
        }
        if !sqfree {
            continue;
        }
        // which k does this d belong to: process contributions for every R = 2^k >= d.
        // cheaper: compute the recursion once with the largest lim (64 * 2^24) is wrong
        // since rad <= R constraint is per-k.  Instead: for each k with 2^k >= d, the
        // same exponent vectors but bounded by M*2^k.  To keep it simple and correct,
        // run the recursion per (d, k) pair only for the smallest k with 2^k >= d is WRONG
        // too -- T(M,R) differs per k.  Simplest correct approach: accumulate per-k
        // inside the recursion via the formula: a term n with rad(n) = d contributes to
        // T(M, 2^k) for every k with 2^k >= d and n <= M*2^k.  We enumerate with the
        // global bound n <= 64 * 2^24 and attribute per k inside the node visit.
        // Recursion once per d:
        enumerate_d(
            &primes,
            0,
            d as u64,
            d as u64,
            sgd,
            &mut tvals,
            &mut gapmass,
        );
    }

    // assemble table
    let mut kidx = 2u32;
    while kidx <= KMAX {
        let r = 1usize << kidx;
        let ll = kidx as f64 * l2;
        let proved = ll * ll / 3.0 + strip2f1 * ll + strip2f0 - 4.0 / r as f64;
        let t = tvals[kidx as usize];
        let d_ex = cd[r];
        let line = format!(
            "{},{},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6}\n",
            kidx, r, d_ex, cs[r], ca[r], cb[r], cc[r],
            t[1], t[2], t[3], t[4], t[5],
            d_ex - t[1], d_ex - t[2], d_ex - t[3], d_ex - t[4], d_ex - t[5],
            proved
        );
        out.push_str(&line);
        kidx += 1;
    }
    fs::write("data/brief41_ladder.csv", &out).expect("write ladder");
    println!("wrote data/brief41_ladder.csv");

    // gap mass table
    let mut gout = String::from("k,R,gap_total,div4,div9,div25,ratio2,ratio3,ratio4,ratio6,ratio8\n");
    for k in 2..=KMAX {
        let r = 1usize << k;
        let (gt, d4, d9, d25, rr) = gapmass[k as usize];
        gout.push_str(&format!(
            "{},{},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6}\n",
            k, r, gt, d4, d9, d25, rr[0], rr[1], rr[2], rr[3], rr[4]
        ));
    }
    fs::write("data/brief41_gapmass.csv", &gout).expect("write gapmass");
    println!("wrote data/brief41_gapmass.csv");

    // console spot values
    for &k in [7u32, 10, 14, 19, 22].iter() {
        let r = 1usize << k;
        println!(
            "k={}: D_exact={:.3} sgHsum={:.3} HA={:.3} HB={:.3} HC={:.3}",
            k, cd[r], cs[r], ca[r], cb[r], cc[r]
        );
        let t = tvals[k as usize];
        println!(
            "   T(M) 1/2/4/8/16/64: {:.3} {:.3} {:.3} {:.3} {:.3} {:.3}",
            t[0], t[1], t[2], t[3], t[4], t[5]
        );
    }
    // self-check: T(1,R) == sgHsum
    for k in 2..=KMAX {
        let r = 1usize << k;
        let t1 = tvals[k as usize][0];
        let diff = (t1 - cs[r]).abs();
        if diff > 1e-6 * cs[r] {
            println!("WARNING: T(1,2^{}) = {:.6} but sgHsum = {:.6}", k, t1, cs[r]);
        }
    }
    println!("self-check T(1,R)=sgHsum done");
}

// enumerate exponent vectors for squarefree d once, attributing each term to
// every k it belongs to.  n starts at d (all exponents 1), rad = d.
fn attribute(
    n: u64,
    rad: u64,
    sgh: f64,
    tvals: &mut Vec<[f64; 6]>,
    gapmass: &mut Vec<(f64, f64, f64, f64, [f64; 5])>,
) {
    // smallest k with 2^k >= rad:
    let mut kmin = 0u32;
    while (1u64 << kmin) < rad {
        kmin += 1;
    }
    for k in kmin..=KMAX {
        let r = 1u64 << k;
        for (mi, &m) in MS.iter().enumerate() {
            if n <= m as u64 * r {
                tvals[k as usize][mi] += sgh;
            }
        }
        if n > r {
            let g = &mut gapmass[k as usize];
            g.0 += sgh;
            if n % 4 == 0 {
                g.1 += sgh;
            }
            if n % 9 == 0 {
                g.2 += sgh;
            }
            if n % 25 == 0 {
                g.3 += sgh;
            }
            let ratio = n / rad;
            for (i, &th) in [2u64, 3, 4, 6, 8].iter().enumerate() {
                if ratio >= th {
                    g.4[i] += sgh;
                }
            }
        }
    }
}

// Each complete exponent vector reaches exactly one leaf (idx == primes.len()):
// at prime index idx the exponent is exactly 1 (skip) or >= 2 (incremented in
// the loop).  Attribution happens only at the leaf, so every n is counted once.
fn enumerate_d(
    primes: &[usize],
    idx: usize,
    n: u64,
    rad: u64,
    sgh: f64,
    tvals: &mut Vec<[f64; 6]>,
    gapmass: &mut Vec<(f64, f64, f64, f64, [f64; 5])>,
) {
    if idx >= primes.len() {
        attribute(n, rad, sgh, tvals, gapmass);
        return;
    }
    let p = primes[idx];
    let nup = nu(p);
    // exponent exactly 1
    enumerate_d(primes, idx + 1, n, rad, sgh, tvals, gapmass);
    // exponent >= 2
    let mut nn = n;
    let mut ss = sgh;
    loop {
        if nn > (64u64 << KMAX) / p as u64 {
            break;
        }
        nn *= p as u64;
        ss *= nup;
        if nn > (64u64 << KMAX) {
            break;
        }
        enumerate_d(primes, idx + 1, nn, rad, ss, tvals, gapmass);
    }
}
