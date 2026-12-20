// Brief 42 Step 1: the four-term family bound for the truncated Selberg
// denominator. Computes for k = 2..24:
//   1. exact D(R) = sum_{d <= R, squarefree} g(d), g(2)=1, g(p)=2/(p-2)
//   2. exact four-term family F_exact(R) = C(R) + C(R/2) + 2C(R/3) + 2C(R/6)
//      with C(N) = sum_{m <= N, gcd(m,6)=1} sgH(m), floored arguments
//   3. F_proved(R) with the proved cop6 closed form T(N) substituted for C(N),
//      T(N) = (log N)^2/18 + t1 log N + t0 for N >= 11, 0 below,
//      t1 = 2/5 - (log7 + log11)/18 + 3/20,
//      t0 = ((log7)^2 + (log11)^2)/36 - log5/15 + 81/400
use std::fs::File;
use std::io::Write;

fn nu(p: u64) -> f64 { if p == 2 { 0.5 } else { 2.0 / p as f64 } }

fn main() {
    let n: usize = 1 << 24;
    // smallest prime factor sieve
    let mut spf = vec![0u32; n + 1];
    for i in 2..=n {
        if spf[i] == 0 {
            spf[i] = i as u32;
            if i <= n / i {
                let mut j = i * i;
                while j <= n { if spf[j] == 0 { spf[j] = i as u32; } j += i; }
            }
        }
    }
    // sgH values and squarefree kernel data
    let mut sg = vec![0f64; n + 1];
    sg[1] = 1.0;
    let mut sqf = vec![true; n + 1];
    sqf[0] = false;
    for i in 2..=n {
        let mut x = i;
        let mut val = 1.0f64;
        let mut sf = true;
        while x > 1 {
            let p = spf[x] as usize;
            let mut cnt = 0u32;
            while x % p == 0 { x /= p; cnt += 1; }
            if cnt >= 2 { sf = false; }
            val *= nu(p as u64).powi(cnt as i32);
        }
        sg[i] = val;
        sqf[i] = sf;
    }
    // cop6 sgH prefix sums: Ccop6[N] = sum_{m <= N, gcd(m,6)=1} sgH(m)
    let mut ccop6 = vec![0f64; n + 1];
    for i in 1..=n {
        let add = if i % 2 != 0 && i % 3 != 0 { sg[i] } else { 0.0 };
        ccop6[i] = ccop6[i - 1] + add;
    }
    // exact D via squarefree kernels: g(2)=1, g(p)=2/(p-2); sgH-weight
    // exponent-vector enumeration per squarefree d (radical expansion):
    // D_exact = sum_{d sqfree <= R} prod_{p|d} g(p)
    // (established identity; reconfirmed in Brief 41)

    let log5 = 5f64.ln();
    let log7 = 7f64.ln();
    let log11 = 11f64.ln();
    let t1 = 2.0/5.0 - (log7 + log11)/18.0 + 3.0/20.0;
    let t0 = ((log7*log7) + (log11*log11))/36.0 - log5/15.0 + 81.0/400.0;
    let tclosed = |nn: usize| -> f64 {
        if nn < 11 { return 0.0; }
        let l = (nn as f64).ln();
        l*l/18.0 + t1*l + t0
    };

    println!("t1 = {:.6} t0 = {:.6}", t1, t0);
    let mut csv = File::create("data/brief42_family.csv").unwrap();
    writeln!(csv, "k,R,D_exact,F_exact,F_proved,ratio_Fex_D,ratio_Fpr_Fex,ratio_Fpr_D,C_R,C_R2,C_R3,C_R6").unwrap();
    let show = [7usize, 10, 14, 19, 22];
    for k in 2..=24usize {
        let r = 1usize << k;
        // exact D: sum over squarefree d <= R of prod g(p)
        let mut dexact = 1.0f64; // d = 1 contributes g-empty = 1 (the n=1 term)
        for d in 2..=r {
            if !sqf[d] { continue; }
            let mut x = d;
            let mut val = 1.0f64;
            while x > 1 {
                let p = spf[x] as usize;
                val *= if p == 2 { 1.0 } else { 2.0 / (p as f64 - 2.0) };
                while x % p == 0 { x /= p; }
            }
            dexact += val;
        }
        let cr = ccop6[r];
        let cr2 = ccop6[r/2];
        let cr3 = ccop6[r/3];
        let cr6 = ccop6[r/6];
        let fexact = cr + cr2 + 2.0*cr3 + 2.0*cr6;
        let fproved = tclosed(r) + tclosed(r/2) + 2.0*tclosed(r/3) + 2.0*tclosed(r/6);
        writeln!(csv, "{},{},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.4},{:.4},{:.4},{:.4}",
            k, r, dexact, fexact, fproved,
            fexact/dexact, fproved/fexact, fproved/dexact,
            cr, cr2, cr3, cr6).unwrap();
        if show.contains(&k) {
            println!("k={:>2}: D {:>8.2} F_ex {:>8.2} F_pr {:>8.2} | Fex/D {:.3} Fpr/Fex {:.3} Fpr/D {:.3}",
                k, dexact, fexact, fproved, fexact/dexact, fproved/fexact, fproved/dexact);
        }
    }
    println!("wrote data/brief42_family.csv");
}
