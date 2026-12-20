// Brief 39 numerical feasibility study, part 1: exact tables.
//
// For R = 2^k, k = 0..24, computes:
//   D_exact(R) = sum_{d <= R, d squarefree} g(d), g(2)=1, g(p)=2/(p-2) for odd p
//   sgHsum(R)  = sum_{n <= R} sgH(n), sgH(p^j) = nu(p)^j, nu(2)=1/2, nu(p)=2/p
//   HA/HB/HC(R) = sum_{n <= R} h(n) for the candidate multiplicative minorants
//     A: exact at p in {2,3}   (h(p^j) = nu(p)^j), tau-type (j+1)/p^j for p >= 5
//     B: exact at p in {2,3,5}
//     C: exact at p in {2,3,5,7}
//
// Also reports, for each candidate and each k, the value of H_h(2^k) and the
// ratio H_h(2^k) / (k log 2)^2.
//
// Output: data/brief39_denominator_tables.csv

use std::fs;

fn main() {
    let n: usize = 1 << 24;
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
    // pp[i] = largest power of spf(i) dividing i; ex[i] = its exponent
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

    let mut gsqf = vec![0f32; n + 1]; // g(i) if i squarefree else 0
    let mut sg = vec![0f32; n + 1];
    let mut ha = vec![0f32; n + 1];
    let mut hb = vec![0f32; n + 1];
    let mut hc = vec![0f32; n + 1];
    gsqf[1] = 1.0;
    sg[1] = 1.0;
    ha[1] = 1.0;
    hb[1] = 1.0;
    hc[1] = 1.0;

    let nu = |p: usize| -> f64 {
        if p == 2 { 0.5f64 } else { 2.0 / p as f64 }
    };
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
        let m = i / pp[i] as usize; // coprime to p part
        // squarefree g
        if j == 1 && (m == 1 || gsqf[m] != 0.0) {
            let gp = if p == 2 { 1.0f64 } else { 2.0 / (p as f64 - 2.0) };
            let gm = if m == 1 { 1.0f32 } else { gsqf[m] };
            gsqf[i] = (gp * gm as f64) as f32;
        }
        let sm = sg[m];
        sg[i] = (nu(p).powi(j as i32) * sm as f64) as f32;
        ha[i] = (hpv(p, j, 3) * ha[m] as f64) as f32;
        hb[i] = (hpv(p, j, 5) * hb[m] as f64) as f32;
        hc[i] = (hpv(p, j, 7) * hc[m] as f64) as f32;
    }

    println!("accumulating");
    let l2 = 2.0f64.ln();
    let mut out = String::from("k,R,D_exact,sgHsum,HA,HB,HC,clean_bound,ratio_D,ratio_HA,ratio_HB,ratio_HC\n");
    let mut cd = 0.0f64;
    let mut cs = 0.0f64;
    let mut ca = 0.0f64;
    let mut cb = 0.0f64;
    let mut cc = 0.0f64;
    let mut k = 0u32;
    for i in 1..=n {
        cd += gsqf[i] as f64;
        cs += sg[i] as f64;
        ca += ha[i] as f64;
        cb += hb[i] as f64;
        cc += hc[i] as f64;
        if i == (1usize << k) {
            let ll = k as f64 * l2;
            let clean = ll * ll / 4.0 + ll / 2.0 + 0.4;
            let line = format!(
                "{},{},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6}\n",
                k, i, cd, cs, ca, cb, cc, clean,
                if k >= 1 { cd / (ll * ll) } else { 0.0 },
                if k >= 1 { ca / (ll * ll) } else { 0.0 },
                if k >= 1 { cb / (ll * ll) } else { 0.0 },
                if k >= 1 { cc / (ll * ll) } else { 0.0 },
            );
            out.push_str(&line);
            k += 1;
            if (1usize << k) > n {
                break;
            }
        }
    }
    fs::write("data/brief39_denominator_tables.csv", &out).unwrap();
    println!("written data/brief39_denominator_tables.csv");
}
