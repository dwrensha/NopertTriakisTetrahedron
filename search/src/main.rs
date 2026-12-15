//! Floating-point feasibility search: a Noperthedron-style ("cayley/DESIGN.md") cover of the
//! reduced triakis domain by fixed-direction balanced certificates.
//!
//! Domain. The outer view is the projective vector `n = (1, p, q)` with `0 ≤ q ≤ p ≤ 1` (the
//! chamber `n₀ ≥ n₁ ≥ n₂ ≥ 0`). Instead of an orthonormal outer frame we project with
//! `a = (-p, 1, 0)`, `b = (-q, 0, 1)`, a basis of `n^⊥`: a common linear map of both shadows
//! does not change the Rupert property, and every quantity becomes polynomial in `p, q`.
//! The relative rotation is `Q = Cay(r)` (chart zero), blown up as `r = ρ c` with `c` on a face
//! of `∂[-1,1]³` and `ρ ∈ [0, 1]`. Domain leaves use the Dirichlet inequalities of `O`.
//!
//! Certificate. Fixed directions `w_k ∈ ℝ²` with `Σ w_k = 0` and inner vertices `S_k`:
//!     Σ_k [ w_k·I(S_k) - max_T w_k·O(T) ] ≥ 0
//! rules out every offset. Times `D = 1 + |r|²`, with `W_k = w_k0 a + w_k1 b`, it is
//!     Σ_k W_k·(N - D) S_k + D W_k·(S_k - T_k)      (N - D = 2[r]× + 2[r]×², a multiple of ρ)
//! for every choice of maximizing `T_k`; each is a polynomial of degree ≤ 2 per variable,
//! bounded below by its Bernstein coefficients on the box.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

const NV: usize = 5;
const WDEN: f64 = 1048576.0; // 2^20

/// `symMatrix` of `Noperts/Triakis/Symmetry.lean` (indices 12..23 are the flips).
const SYM: [[[i32; 3]; 3]; 24] = [
    [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    [[1, 0, 0], [0, -1, 0], [0, 0, -1]],
    [[-1, 0, 0], [0, 1, 0], [0, 0, -1]],
    [[-1, 0, 0], [0, -1, 0], [0, 0, 1]],
    [[0, 1, 0], [0, 0, 1], [1, 0, 0]],
    [[0, 1, 0], [0, 0, -1], [-1, 0, 0]],
    [[0, -1, 0], [0, 0, 1], [-1, 0, 0]],
    [[0, -1, 0], [0, 0, -1], [1, 0, 0]],
    [[0, 0, 1], [1, 0, 0], [0, 1, 0]],
    [[0, 0, 1], [-1, 0, 0], [0, -1, 0]],
    [[0, 0, -1], [1, 0, 0], [0, -1, 0]],
    [[0, 0, -1], [-1, 0, 0], [0, 1, 0]],
    [[1, 0, 0], [0, 0, 1], [0, -1, 0]],
    [[1, 0, 0], [0, 0, -1], [0, 1, 0]],
    [[-1, 0, 0], [0, 0, 1], [0, 1, 0]],
    [[-1, 0, 0], [0, 0, -1], [0, -1, 0]],
    [[0, 1, 0], [1, 0, 0], [0, 0, -1]],
    [[0, 1, 0], [-1, 0, 0], [0, 0, 1]],
    [[0, -1, 0], [1, 0, 0], [0, 0, 1]],
    [[0, -1, 0], [-1, 0, 0], [0, 0, -1]],
    [[0, 0, 1], [0, 1, 0], [-1, 0, 0]],
    [[0, 0, 1], [0, -1, 0], [1, 0, 0]],
    [[0, 0, -1], [0, 1, 0], [1, 0, 0]],
    [[0, 0, -1], [0, -1, 0], [-1, 0, 0]],
];
 // p, q, ca, cb, rho
/// degree caps: the first variable (`ε` in the joint charts) up to 4, the others up to 2
const DEG: [usize; NV] = [4, 2, 2, 2, 2];
const STRIDE: [usize; NV] = [1, 5, 15, 45, 135];
const NC: usize = 405;
type Poly = [f64; NC];
type V3 = [f64; 3];

thread_local!(static CW: std::cell::RefCell<f64> = std::cell::RefCell::new(env("CW", 1.0)));



fn exps(i: usize) -> [usize; NV] {
    let mut e = [0; NV];
    let mut x = i;
    for k in 0..NV {
        e[k] = x % (DEG[k] + 1);
        x /= DEG[k] + 1;
    }
    e
}

struct Tabs {
    ex: Vec<[usize; NV]>,
}

fn zero() -> Poly {
    [0.0; NC]
}
fn cst(x: f64) -> Poly {
    let mut p = zero();
    p[0] = x;
    p
}
fn add(a: &Poly, b: &Poly) -> Poly {
    let mut r = *a;
    for i in 0..NC {
        r[i] += b[i];
    }
    r
}
fn axpy(r: &mut Poly, s: f64, a: &Poly) {
    if s == 0.0 {
        return;
    }
    for i in 0..NC {
        r[i] += s * a[i];
    }
}
fn scale(a: &Poly, s: f64) -> Poly {
    let mut r = *a;
    for x in r.iter_mut() {
        *x *= s;
    }
    r
}
fn mul(t: &Tabs, a: &Poly, b: &Poly) -> Poly {
    let mut r = zero();
    let na: Vec<usize> = (0..NC).filter(|&i| a[i] != 0.0).collect();
    let nb: Vec<usize> = (0..NC).filter(|&i| b[i] != 0.0).collect();
    for &i in &na {
        let ei = &t.ex[i];
        'j: for &j in &nb {
            let ej = &t.ex[j];
            for k in 0..NV {
                if ei[k] + ej[k] > DEG[k] {
                    panic!("degree overflow");
                }
            }
            r[i + j] += a[i] * b[j];
            continue 'j;
        }
    }
    r
}

/// In a joint chart, divide by the largest power of `ε` that divides `f` (numerically).
/// Sound for `ε > 0`; `ε = 0` is the pose `Q = I`.
fn strip_eps(b: &Bx, f: &Poly) -> Poly {
    let mut f = *f;
    if b.jt == 0 {
        return f;
    }
    let scale = f.iter().fold(0.0f64, |m, x| m.max(x.abs())).max(1e-300);
    for _ in 0..4 {
        let c0: f64 = (0..NC).filter(|i| i % 5 == 0).map(|i| f[i].abs()).sum();
        if c0 > 1e-11 * scale {
            break;
        }
        let mut g = zero();
        for i in 0..NC {
            if i % 5 != 0 {
                g[i - 1] = f[i];
            }
        }
        f = g;
    }
    f
}

fn binom(n: usize, k: usize) -> f64 {
    (0..k).fold(1.0, |acc, i| acc * (n - i) as f64 / (i + 1) as f64)
}

/// Least tensor Bernstein coefficient on `[0,1]^5` (degrees `DEG`):
/// `b_k = Σ_{j ≤ k} C(k,j)/C(n,j) a_j` along each axis.
fn bern_min(p: &Poly) -> f64 {
    let mut c = *p;
    for ax in 0..NV {
        let s = STRIDE[ax];
        let n = DEG[ax];
        for b in 0..NC {
            if (b / s) % (n + 1) != 0 {
                continue;
            }
            let a: Vec<f64> = (0..=n).map(|j| c[b + j * s]).collect();
            for k in 0..=n {
                c[b + k * s] = (0..=k).map(|j| binom(k, j) / binom(n, j) * a[j]).sum();
            }
        }
    }
    c.iter().cloned().fold(f64::INFINITY, f64::min)
}

#[derive(Clone, Copy, Debug)]
struct Bx {
    face: usize,
    /// view chart: 0 plain `(p, q)`; `1 + 4 i + k` blow-up `(s, u)` around `VPTS[i]`, side `k`
    vc: usize,
    /// joint blow-up of `(s, ρ)` (only with `vc > 0`): 0 none (`x₀ = s`, `x₄ = ρ`);
    /// 1: `ρ = ε, s = ελ`; 2: `s = ε, ρ = ελ` (`x₀ = ε`, `x₄ = λ`)
    jt: usize,
    lo: [f64; NV],
    hi: [f64; NV],
}

/// Special views blown up in the view coordinates: the edge-on view of `p₀q₁` and the corner.
const VPTS: [(f64, f64); 2] = [(9.0 / 31.0, 9.0 / 31.0), (1.0, 0.0)];

fn side_dir(k: usize, u: f64) -> (f64, f64) {
    match k {
        0 => (1.0, u),
        1 => (-1.0, u),
        2 => (u, 1.0),
        _ => (u, -1.0),
    }
}

impl Bx {
    /// `(s, ρ)` at `x₀, x₄`
    fn s_rho_at(&self, x0: f64, x4: f64) -> (f64, f64) {
        match self.jt {
            0 => (x0, x4),
            1 => (x0 * x4, x0),
            _ => (x0, x0 * x4),
        }
    }
    fn s_rho_polys(&self, t: &Tabs) -> (Poly, Poly) {
        let (a, b) = (self.var(0), self.var(4));
        match self.jt {
            0 => (a, b),
            1 => (mul(t, &a, &b), a),
            _ => (a.clone(), mul(t, &a, &b)),
        }
    }
    fn rho_lo(&self) -> f64 {
        self.s_rho_at(self.lo[0], self.lo[4]).1
    }
    fn rho_hi(&self) -> f64 {
        self.s_rho_at(self.hi[0], self.hi[4]).1
    }
    fn pq_at(&self, x0: f64, x1: f64, x4: f64) -> (f64, f64) {
        if self.vc == 0 {
            return (x0, x1);
        }
        let (pe, qe) = VPTS[(self.vc - 1) / 4];
        let (dp, dq) = side_dir((self.vc - 1) % 4, x1);
        let sv = self.s_rho_at(x0, x4).0;
        (pe + sv * dp, qe + sv * dq)
    }
    fn pq_polys(&self, t: &Tabs) -> (Poly, Poly) {
        if self.vc == 0 {
            return (self.var(0), self.var(1));
        }
        let (pe, qe) = VPTS[(self.vc - 1) / 4];
        let sv = self.s_rho_polys(t).0;
        let u = self.var(1);
        let su = mul(t, &sv, &u);
        let (p, q) = match (self.vc - 1) % 4 {
            0 => (sv, su),
            1 => (scale(&sv, -1.0), su),
            2 => (su, sv),
            _ => (su, scale(&sv, -1.0)),
        };
        let mut p = p;
        let mut q = q;
        p[0] += pe;
        q[0] += qe;
        (p, q)
    }
    /// the views at the corners of the box (`W·T` is multilinear in the box variables)
    fn view_corners(&self) -> Vec<(f64, f64)> {
        let mut out = vec![];
        for &x0 in [self.lo[0], self.hi[0]].iter() {
            for &x1 in [self.lo[1], self.hi[1]].iter() {
                if self.jt == 0 {
                    out.push(self.pq_at(x0, x1, 0.0));
                } else {
                    for &x4 in [self.lo[4], self.hi[4]].iter() {
                        out.push(self.pq_at(x0, x1, x4));
                    }
                }
            }
        }
        out
    }
    fn mid(&self, i: usize) -> f64 {
        0.5 * (self.lo[i] + self.hi[i])
    }
    fn var(&self, i: usize) -> Poly {
        let mut p = cst(self.lo[i]);
        p[STRIDE[i]] = self.hi[i] - self.lo[i];
        p
    }
    /// axes (fixed, a, b) and sign of the face
    fn face_axes(&self) -> (usize, usize, usize, f64) {
        let j = self.face / 2;
        let s = if self.face % 2 == 0 { 1.0 } else { -1.0 };
        let o: Vec<usize> = (0..3).filter(|&k| k != j).collect();
        (j, o[0], o[1], s)
    }
    fn c_at(&self, ca: f64, cb: f64) -> V3 {
        let (j, a, b, s) = self.face_axes();
        let mut c = [0.0; 3];
        c[j] = s;
        c[a] = ca;
        c[b] = cb;
        c
    }
    fn widths(&self) -> [f64; NV] {
        let cw = CW.with(|c| *c.borrow());
        let rh = self.rho_hi().max(cw);
        let sh = if self.vc == 0 { 1.0 } else { self.s_rho_at(self.hi[0], self.hi[4]).0.max(cw) };
        [
            self.hi[0] - self.lo[0],
            (self.hi[1] - self.lo[1]) * sh,
            (self.hi[2] - self.lo[2]) * rh,
            (self.hi[3] - self.lo[3]) * rh,
            self.hi[4] - self.lo[4],
        ]
    }
    fn split(&self, i: usize) -> (Bx, Bx) {
        let m = self.mid(i);
        let mut a = *self;
        let mut b = *self;
        a.hi[i] = m;
        b.lo[i] = m;
        (a, b)
    }
}

// ---------------------------------------------------------------- geometry

fn verts() -> Vec<V3> {
    let a = 11.0 / 20.0;
    let p = [[1.0, 1.0, 1.0], [1.0, -1.0, -1.0], [-1.0, 1.0, -1.0], [-1.0, -1.0, 1.0]];
    let mut v: Vec<V3> = p.to_vec();
    for x in p.iter() {
        v.push([-a * x[0], -a * x[1], -a * x[2]]);
    }
    v
}

type M3 = [[f64; 3]; 3];

/// The 24 rotations that are signed permutations, with a flag `flip` (maps `P` to `-P`).
fn group(vs: &[V3]) -> Vec<(M3, bool, u32)> {
    let perms = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
    let mut out = vec![];
    for (pi, pm) in perms.iter().enumerate() {
        for sg in 0..8 {
            let mut m = [[0.0; 3]; 3];
            for i in 0..3 {
                m[i][pm[i]] = if sg >> i & 1 == 1 { -1.0 } else { 1.0 };
            }
            if det(&m) < 0.0 {
                continue;
            }
            let g0 = mv(&m, &vs[0]);
            let in_t = vs[..4].iter().any(|v| close(v, &g0));
            let idx = (0..24)
                .find(|&k| (0..3).all(|i| (0..3).all(|j| SYM[k][i][j] as f64 == m[i][j])))
                .unwrap();
            assert_eq!(idx >= 12, !in_t);
            let _ = (pi, sg);
            out.push((m, !in_t, idx as u32));
        }
    }
    assert_eq!(out.len(), 24);
    out
}

fn close(a: &V3, b: &V3) -> bool {
    (0..3).all(|i| (a[i] - b[i]).abs() < 1e-12)
}
fn det(m: &M3) -> f64 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}
fn mv(m: &M3, v: &V3) -> V3 {
    [0, 1, 2].map(|i| m[i][0] * v[0] + m[i][1] * v[1] + m[i][2] * v[2])
}
fn cross(a: &V3, b: &V3) -> V3 {
    [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
}
fn dot(a: &V3, b: &V3) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}
/// `Cay(r) v = v + 2 (r×v + r×(r×v)) / (1 + |r|²)`
fn cay_apply(r: &V3, v: &V3) -> V3 {
    let d = 1.0 + dot(r, r);
    let a = cross(r, v);
    let b = cross(r, &a);
    [0, 1, 2].map(|i| v[i] + 2.0 * (a[i] + b[i]) / d)
}

struct Ctx {
    t: Tabs,
    vs: Vec<V3>,
    grp: Vec<(M3, bool, u32)>,
    max_depth: usize,
    ncand: usize,
    ncand2: usize,
    corner: f64,
    look: bool,
    fracs: Vec<f64>,
    vblow: [f64; 2],
}

// ---------------------------------------------------------------- per-box polynomials

struct BoxPolys {
    p: Poly,
    q: Poly,
    d: Poly,
    pd: Poly,
    qd: Poly,
    /// per vertex S: (p·E0, q·E0, E1, E2) with E = (N - D) S
    e: Vec<[Poly; 4]>,
}

fn box_polys(ctx: &Ctx, b: &Bx) -> BoxPolys {
    let t = &ctx.t;
    let (p, q) = b.pq_polys(t);
    let rho = b.s_rho_polys(t).1;
    let (j, ia, ib, s) = b.face_axes();
    let mut c: [Poly; 3] = [zero(), zero(), zero()];
    c[j] = cst(s);
    c[ia] = b.var(2);
    c[ib] = b.var(3);
    let cc = add(&add(&mul(t, &c[0], &c[0]), &mul(t, &c[1], &c[1])), &mul(t, &c[2], &c[2]));
    let rho2 = mul(t, &rho, &rho);
    let d = add(&cst(1.0), &mul(t, &rho2, &cc));
    let pd = mul(t, &p, &d);
    let qd = mul(t, &q, &d);
    let mut e = vec![];
    for sv in ctx.vs.iter() {
        // c×S
        let cx = [
            add(&scale(&c[1], sv[2]), &scale(&c[2], -sv[1])),
            add(&scale(&c[2], sv[0]), &scale(&c[0], -sv[2])),
            add(&scale(&c[0], sv[1]), &scale(&c[1], -sv[0])),
        ];
        // c(c·S) - S|c|²
        let mut cs = zero();
        for k in 0..3 {
            axpy(&mut cs, sv[k], &c[k]);
        }
        let mut ee: [Poly; 3] = [zero(), zero(), zero()];
        for k in 0..3 {
            let mut cc2 = mul(t, &c[k], &cs);
            axpy(&mut cc2, -sv[k], &cc);
            let mut x = mul(t, &rho, &cx[k]);
            axpy(&mut x, 1.0, &mul(t, &rho2, &cc2));
            ee[k] = scale(&x, 2.0);
        }
        e.push([mul(t, &p, &ee[0]), mul(t, &q, &ee[0]), ee[1], ee[2]]);
    }
    BoxPolys { p, q, d, pd, qd, e }
}

/// `W·(S - T)` for `W = (-w0 p - w1 q, w0, w1)` at a point
fn wdot(w: &[f64; 2], p: f64, q: f64, x: &V3) -> f64 {
    -(w[0] * p + w[1] * q) * x[0] + w[0] * x[1] + w[1] * x[2]
}

#[derive(Clone, Debug)]
struct Cand {
    w: Vec<[f64; 2]>,
    s: Vec<usize>,
    score: f64,
    clean: bool,
}

/// Outer vertices that may attain `max_T W·T` somewhere on the box.
fn maximizers(ctx: &Ctx, b: &Bx, w: &[f64; 2]) -> Vec<usize> {
    let n = ctx.vs.len();
    let corners = b.view_corners();
    let nc = corners.len();
    let val: Vec<Vec<f64>> = (0..n).map(|i| corners.iter().map(|&(p, q)| wdot(w, p, q, &ctx.vs[i])).collect()).collect();
    (0..n)
        .filter(|&i| {
            !(0..n).any(|j| {
                j != i
                    && (0..nc).all(|k| val[j][k] >= val[i][k] - 1e-12)
                    && ((0..nc).any(|k| val[j][k] > val[i][k] + 1e-12) || j < i)
            })
        })
        .collect()
}

fn check_cand(ctx: &Ctx, b: &Bx, bp: &BoxPolys, c: &Cand) -> bool {
    // the T-independent part
    let mut base = zero();
    for (k, w) in c.w.iter().enumerate() {
        let e = &bp.e[c.s[k]];
        axpy(&mut base, -w[0], &e[0]);
        axpy(&mut base, -w[1], &e[1]);
        axpy(&mut base, w[0], &e[2]);
        axpy(&mut base, w[1], &e[3]);
    }
    let mx: Vec<Vec<usize>> = c.w.iter().map(|w| maximizers(ctx, b, w)).collect();
    // enumerate combinations
    let mut idx = vec![0usize; c.w.len()];
    loop {
        let mut f = base;
        for (k, w) in c.w.iter().enumerate() {
            let sv = &ctx.vs[c.s[k]];
            let tv = &ctx.vs[mx[k][idx[k]]];
            let x = [sv[0] - tv[0], sv[1] - tv[1], sv[2] - tv[2]];
            axpy(&mut f, -w[0] * x[0], &bp.pd);
            axpy(&mut f, -w[1] * x[0], &bp.qd);
            axpy(&mut f, w[0] * x[1] + w[1] * x[2], &bp.d);
        }
        if b.jt != 0 {
            // every term vanishes at ε = 0 when the constant term does: divide by ε
            let c0: f64 = (0..NC).filter(|i| i % 5 == 0).map(|i| f[i].abs()).sum();
            if c0 < 1e-11 {
                let mut g = zero();
                for i in 0..NC {
                    if i % 5 != 0 {
                        g[i - 1] = f[i];
                    }
                }
                f = g;
            }
        }
        if std::env::var("DEBUG").is_ok() {
            eprintln!("   combo {:?} bern {:.3e} c0 {:.2e}", idx, bern_min(&f), f[0]);
        }
        if bern_min(&f) < -1e-13 {
            return false;
        }
        let mut k = 0;
        loop {
            if k == idx.len() {
                return true;
            }
            idx[k] += 1;
            if idx[k] < mx[k].len() {
                break;
            }
            idx[k] = 0;
            k += 1;
        }
    }
}

fn hull(pts: &[[f64; 2]]) -> Vec<usize> {
    // Andrew's monotone chain, counterclockwise, no collinear points
    let mut idx: Vec<usize> = (0..pts.len()).collect();
    idx.sort_by(|&a, &b| pts[a][0].partial_cmp(&pts[b][0]).unwrap().then(pts[a][1].partial_cmp(&pts[b][1]).unwrap()));
    let cr = |o: usize, a: usize, b: usize| {
        (pts[a][0] - pts[o][0]) * (pts[b][1] - pts[o][1]) - (pts[a][1] - pts[o][1]) * (pts[b][0] - pts[o][0])
    };
    let mut h: Vec<usize> = vec![];
    for &i in idx.iter() {
        while h.len() >= 2 && cr(h[h.len() - 2], h[h.len() - 1], i) <= 1e-12 {
            h.pop();
        }
        h.push(i);
    }
    let lower = h.len() + 1;
    for &i in idx.iter().rev().skip(1) {
        while h.len() >= lower && cr(h[h.len() - 2], h[h.len() - 1], i) <= 1e-12 {
            h.pop();
        }
        h.push(i);
    }
    h.pop();
    h
}

fn candidates(ctx: &Ctx, b: &Bx) -> Vec<Cand> {
    let (p, q) = b.pq_at(b.mid(0), b.mid(1), b.mid(4));
    let c = b.c_at(b.mid(2), b.mid(3));
    let rho = b.s_rho_at(b.mid(0), b.mid(4)).1;
    let r = [rho * c[0], rho * c[1], rho * c[2]];
    let av = [-p, 1.0, 0.0];
    let bv = [-q, 0.0, 1.0];
    let outer: Vec<[f64; 2]> = ctx.vs.iter().map(|v| [dot(&av, v), dot(&bv, v)]).collect();
    let inner: Vec<[f64; 2]> = ctx
        .vs
        .iter()
        .map(|v| {
            let x = cay_apply(&r, v);
            [dot(&av, &x), dot(&bv, &x)]
        })
        .collect();
    let h = hull(&outer);
    let m = h.len();
    let nrm = |e: usize| {
        let a = outer[h[e]];
        let bb = outer[h[(e + 1) % m]];
        let d = [bb[0] - a[0], bb[1] - a[1]];
        let l = (d[0] * d[0] + d[1] * d[1]).sqrt();
        [d[1] / l, -d[0] / l]
    };
    let mut dirs: Vec<[f64; 2]> = vec![];
    let ang = |v: [f64; 2]| v[1].atan2(v[0]);
    let wrap = |x: f64| {
        let tp = 2.0 * std::f64::consts::PI;
        x - tp * ((x + std::f64::consts::PI) / tp).floor()
    };
    // normal cones (as angle intervals) of every outer vertex at the view corners of the box;
    // in the blow-up charts, at `s → 0⁺` rather than at the blown-up view itself
    let mut bn = *b;
    if b.vc != 0 {
        bn.lo[0] += 1e-3 * (b.hi[0] - b.lo[0]);
        if b.jt == 1 {
            bn.lo[4] += 1e-3 * (b.hi[4] - b.lo[4]);
        }
    }
    let corners = bn.view_corners();
    let mut ccones: Vec<Vec<Option<(f64, f64)>>> = vec![];
    for &(cp, cq) in corners.iter() {
        let oa = [-cp, 1.0, 0.0];
        let ob = [-cq, 0.0, 1.0];
        let o: Vec<[f64; 2]> = ctx.vs.iter().map(|v| [dot(&oa, v), dot(&ob, v)]).collect();
        let hh = hull(&o);
        let mm = hh.len();
        let nr = |e: usize| {
            let a = o[hh[e]];
            let bb = o[hh[(e + 1) % mm]];
            [bb[1] - a[1], -(bb[0] - a[0])]
        };
        let mut cones = vec![None; ctx.vs.len()];
        for e in 0..mm {
            cones[hh[e]] = Some((ang(nr((e + mm - 1) % mm)), ang(nr(e))));
        }
        ccones.push(cones);
    }
    for e in 0..m {
        let n0 = nrm((e + m - 1) % m);
        let n1 = nrm(e);
        dirs.push(n1);
        // robust cone of the vertex h[e]: offsets from the center cone's mid direction
        let mid = ang([n0[0] + n1[0], n0[1] + n1[1]]);
        let (mut lo, mut hi) = (-10.0f64, 10.0f64);
        for cones in ccones.iter() {
            match cones[h[e]] {
                None => {
                    lo = 1.0;
                    hi = -1.0;
                }
                Some((a0, a1)) => {
                    lo = lo.max(wrap(a0 - mid));
                    hi = hi.min(wrap(a1 - mid));
                }
            }
        }
        if std::env::var("DEBUG").is_ok() {
            eprintln!("vertex {} mid {:.4} lo {:.4} hi {:.4} cones {:?}", h[e], mid, lo, hi, ccones.iter().map(|c| c[h[e]]).collect::<Vec<_>>());
        }
        if hi > lo {
            for &f in ctx.fracs.iter() {
                let t = mid + lo + f * (hi - lo);
                dirs.push([t.cos(), t.sin()]);
            }
        }
    }
    let sup = |pts: &[[f64; 2]], w: &[f64; 2]| {
        let mut best = (f64::NEG_INFINITY, 0);
        for (i, x) in pts.iter().enumerate() {
            let v = w[0] * x[0] + w[1] * x[1];
            if v > best.0 {
                best = (v, i);
            }
        }
        best
    };
    let info: Vec<(f64, usize)> = dirs
        .iter()
        .map(|w| {
            let (hi, si) = sup(&inner, w);
            let (ho, _) = sup(&outer, w);
            (hi - ho, si)
        })
        .collect();
    let clean: Vec<bool> = dirs.iter().zip(info.iter()).map(|(w, _inf)| maximizers(ctx, b, w).len() == 1).collect();
    if std::env::var("DEBUG").is_ok() { for (i, w) in dirs.iter().enumerate() { eprintln!("dir {:?} gap {:.3e} S {} clean {}", w, info[i].0, info[i].1, clean[i]); } }
    let cr = |a: &[f64; 2], b: &[f64; 2]| a[0] * b[1] - a[1] * b[0];
    let nd = dirs.len();
    let mut cands: Vec<Cand> = vec![];
    for i in 0..nd {
        for j in i + 1..nd {
            for k in j + 1..nd {
                let mut l = [cr(&dirs[j], &dirs[k]), cr(&dirs[k], &dirs[i]), cr(&dirs[i], &dirs[j])];
                if l.iter().all(|&x| x <= 0.0) {
                    l = l.map(|x| -x);
                }
                if !l.iter().all(|&x| x >= 0.0) {
                    continue;
                }
                let sm = l[0] + l[1] + l[2];
                if sm < 1e-9 {
                    continue;
                }
                let l = l.map(|x| x / sm);
                let ids = [i, j, k];
                let score: f64 = (0..3).map(|t| l[t] * info[ids[t]].0).sum();
                let mut w: Vec<[f64; 2]> = vec![];
                let mut s = vec![];
                for t in 0..3 {
                    if l[t] > 1e-12 {
                        w.push([l[t] * dirs[ids[t]][0], l[t] * dirs[ids[t]][1]]);
                        s.push(info[ids[t]].1);
                    }
                }
                // dyadic directions (denominator 2^20) summing to zero exactly
                let m = w.len();
                for t in 0..m - 1 {
                    w[t] = w[t].map(|x| (x * WDEN).round() / WDEN);
                }
                let s0: f64 = (0..m - 1).map(|t| w[t][0]).sum();
                let s1: f64 = (0..m - 1).map(|t| w[t][1]).sum();
                w[m - 1] = [-s0, -s1];
                if w.iter().any(|x| x[0] == 0.0 && x[1] == 0.0) {
                    continue;
                }
                let cl = ids.iter().zip(l.iter()).all(|(&d, &x)| x <= 1e-12 || clean[d]);
                cands.push(Cand { w, s, score, clean: cl });
            }
        }
    }
    cands.sort_by(|a, b| b.score.partial_cmp(&a.score).unwrap());
    let mut out: Vec<Cand> = cands.iter().filter(|c| c.clean).take(ctx.ncand).cloned().collect();
    out.extend(cands.iter().filter(|c| !c.clean).take(ctx.ncand / 2).cloned());
    // fallback: lower-ranked clean candidates (only reached when the others fail)
    out.extend(cands.iter().filter(|c| c.clean).skip(ctx.ncand).take(ctx.ncand2).cloned());
    out
}

// ---------------------------------------------------------------- domain

/// Some Dirichlet inequality `tr(relAct Q g) ≤ tr Q` fails on the whole box.
/// Domain leaf codes: 0 `q > p`, 1 `q < 0`, 2 `p > 1`, 3 outside the octahedron,
/// `4 + b` the flip Dirichlet inequality of `SymIndex b` fails.
fn domain_excluded(ctx: &Ctx, b: &Bx, bp: &BoxPolys) -> Option<u32> {
    // outside the chamber 0 ≤ q ≤ p ≤ 1
    let pos = |f: &Poly| bern_min(&strip_eps(b, f)) > 1e-12;
    if pos(&add(&bp.q, &scale(&bp.p, -1.0))) {
        return Some(0);
    }
    if pos(&scale(&bp.q, -1.0)) {
        return Some(1);
    }
    if pos(&add(&bp.p, &cst(-1.0))) {
        return Some(2);
    }
    // octahedron |r|₁ ≤ 1
    let mn = |lo: f64, hi: f64| if lo > 0.0 { lo } else if hi < 0.0 { -hi } else { 0.0 };
    if b.rho_lo() * (1.0 + mn(b.lo[2], b.hi[2]) + mn(b.lo[3], b.hi[3])) > 1.0 {
        return Some(3);
    }
    let t = &ctx.t;
    // N = D I + 2ρ[c]× + 2ρ²(c cᵀ - |c|² I)
    let rho = b.s_rho_polys(t).1;
    let (j, ia, ib, s) = b.face_axes();
    let mut c: [Poly; 3] = [zero(), zero(), zero()];
    c[j] = cst(s);
    c[ia] = b.var(2);
    c[ib] = b.var(3);
    let rho2 = mul(t, &rho, &rho);
    let rc: Vec<Poly> = c.iter().map(|x| mul(t, &rho, x)).collect();
    let mut nm: Vec<Vec<Poly>> = vec![vec![zero(); 3]; 3];
    for i in 0..3 {
        for k in 0..3 {
            let mut x = mul(t, &rho2, &mul(t, &c[i], &c[k]));
            x = scale(&x, 2.0);
            if i == k {
                // D - 2ρ²|c|² = 1 - ρ²|c|²
                let cc = add(&add(&mul(t, &c[0], &c[0]), &mul(t, &c[1], &c[1])), &mul(t, &c[2], &c[2]));
                axpy(&mut x, 1.0, &cst(1.0));
                axpy(&mut x, -1.0, &mul(t, &rho2, &cc));
            }
            nm[i][k] = x;
        }
    }
    // [r]× = [[0,-r2,r1],[r2,0,-r0],[-r1,r0,0]]
    axpy(&mut nm[0][1], -2.0, &rc[2]);
    axpy(&mut nm[0][2], 2.0, &rc[1]);
    axpy(&mut nm[1][0], 2.0, &rc[2]);
    axpy(&mut nm[1][2], -2.0, &rc[0]);
    axpy(&mut nm[2][0], -2.0, &rc[1]);
    axpy(&mut nm[2][1], 2.0, &rc[0]);
    let trn = add(&add(&nm[0][0], &nm[1][1]), &nm[2][2]);
    let n: [Poly; 3] = [cst(1.0), bp.p, bp.q];
    let mut nn: Vec<Vec<Poly>> = vec![vec![zero(); 3]; 3];
    for i in 0..3 {
        for k in 0..3 {
            nn[i][k] = mul(t, &n[i], &n[k]);
        }
    }
    let n2 = add(&add(&nn[0][0], &nn[1][1]), &nn[2][2]);
    for (g, flip, code) in ctx.grp.iter() {
        if !flip {
            continue;
        }
        // M = N g ; g is a signed permutation
        let mut m: Vec<Vec<Poly>> = vec![vec![zero(); 3]; 3];
        for i in 0..3 {
            for k in 0..3 {
                for l in 0..3 {
                    if g[l][k] != 0.0 {
                        axpy(&mut m[i][k], g[l][k], &nm[i][l]);
                    }
                }
            }
        }
        let trm = add(&add(&m[0][0], &m[1][1]), &m[2][2]);
        let e = if !flip {
            let mut e = trm;
            axpy(&mut e, -1.0, &trn);
            e
        } else {
            let mut e = zero();
            for i in 0..3 {
                for k in 0..3 {
                    axpy(&mut e, 2.0, &mul(t, &nn[i][k], &m[i][k]));
                }
            }
            axpy(&mut e, -1.0, &mul(t, &n2, &add(&trm, &trn)));
            e
        };
        if pos(&e) {
            return Some(4 + code);
        }
    }
    None
}

// ---------------------------------------------------------------- search

#[derive(Default, Clone, Debug)]
struct Stats {
    cert: usize,
    dom: usize,
    hole: usize,
    fail: usize,
}

/// Hole leaves: `Some(0)` the existing corner claim, `Some(1 + i)` the square around `VPTS[i]`
/// (with `ρ ≤ s₀`), covered by the joint charts.
fn hole_kind(ctx: &Ctx, b: &Bx) -> Option<u32> {
    // the corner claim of `AtlasProjectiveSolutionTree.CornerOk` with `cornerEps = e`:
    // views `w = n / (1+p+q)` with `w₀ - w₁ ≤ e`, `2 w₂ ≤ e`, and `|r|∞ ≤ e`
    if b.vc == 0 {
        for (i, &(pe, qe)) in VPTS.iter().enumerate() {
            let s0 = ctx.vblow[i];
            if s0 > 0.0 && b.lo[0] >= pe - s0 && b.hi[0] <= pe + s0 && b.lo[1] >= qe - s0 && b.hi[1] <= qe + s0 && b.hi[4] <= s0 {
                return Some(1 + i as u32);
            }
        }
    }
    let e = ctx.corner;
    let (pl, ql, qh) = (b.lo[0], b.lo[1], b.hi[1]);
    if b.vc == 0 && e > 0.0 && (1.0 - pl) / (1.0 + pl + ql) <= e && 2.0 * qh / (1.0 + pl + qh) <= e && b.hi[4] <= e {
        return Some(0);
    }
    None
}

fn in_corner(ctx: &Ctx, b: &Bx) -> bool {
    hole_kind(ctx, b).is_some()
}

fn leaf_ok(ctx: &Ctx, b: &Bx) -> bool {
    if in_corner(ctx, b) {
        return false;
    }
    let bp = box_polys(ctx, b);
    domain_excluded(ctx, b, &bp).is_some() || candidates(ctx, b).iter().any(|c| check_cand(ctx, b, &bp, c))
}

/// Token stream (preorder): `S<i>` split variable `i` at its midpoint, `H<k>` hole,
/// `D<k>` domain leaf, `C` certificate `w0:w1:S:T,T,…` per term (w numerators over 2^20,
/// `T` the candidate outer maximizers), `F` failure.
fn solve(ctx: &Ctx, b: Bx, depth: usize, st: &mut Stats, fails: &mut Vec<Bx>, out: &mut String) {
    if let Some(h) = hole_kind(ctx, &b) {
        st.hole += 1;
        out.push_str(&format!("H{} ", h));
        return;
    }
    let bp = box_polys(ctx, &b);
    if let Some(code) = domain_excluded(ctx, &b, &bp) {
        st.dom += 1;
        out.push_str(&format!("D{} ", code));
        return;
    }
    for c in candidates(ctx, &b).iter() {
        if check_cand(ctx, &b, &bp, c) {
            st.cert += 1;
            out.push('C');
            for (k, w) in c.w.iter().enumerate() {
                let mx = maximizers(ctx, &b, w);
                let ts: Vec<String> = mx.iter().map(|x| x.to_string()).collect();
                out.push_str(&format!(
                    "{}{}:{}:{}:{}",
                    if k == 0 { "" } else { ";" },
                    (w[0] * WDEN) as i64,
                    (w[1] * WDEN) as i64,
                    c.s[k],
                    ts.join(",")
                ));
            }
            out.push(' ');
            return;
        }
    }
    if depth >= ctx.max_depth {
        st.fail += 1;
        fails.push(b);
        out.push_str("F ");
        return;
    }
    let w = b.widths();
    let mut i = 0;
    for k in 1..NV {
        if w[k] > w[i] {
            i = k;
        }
    }
    out.push_str(&format!("S{} ", i));
    let (l, r) = b.split(i);
    solve(ctx, l, depth + 1, st, fails, out);
    solve(ctx, r, depth + 1, st, fails, out);
}

fn split_var(b: &Bx) -> usize {
    let w = b.widths();
    let mut i = 0;
    for k in 1..NV {
        if w[k] > w[i] {
            i = k;
        }
    }
    i
}

/// Emit the splits of `presplit` with the task outputs at its leaves.
fn emit_presplit(b: Bx, n: usize, res: &mut std::slice::Iter<String>, out: &mut String) {
    if n == 0 {
        out.push_str(res.next().unwrap());
        return;
    }
    let i = split_var(&b);
    out.push_str(&format!("S{} ", i));
    let (l, r) = b.split(i);
    emit_presplit(l, n - 1, res, out);
    emit_presplit(r, n - 1, res, out);
}

fn presplit(b: Bx, n: usize, out: &mut Vec<(Bx, usize)>, d: usize) {
    if n == 0 {
        out.push((b, d));
        return;
    }
    let w = b.widths();
    let mut i = 0;
    for k in 1..NV {
        if w[k] > w[i] {
            i = k;
        }
    }
    let (l, r) = b.split(i);
    presplit(l, n - 1, out, d + 1);
    presplit(r, n - 1, out, d + 1);
}

fn env(k: &str, d: f64) -> f64 {
    std::env::var(k).ok().and_then(|s| s.parse().ok()).unwrap_or(d)
}

fn main() {
    let vs = verts();
    let grp = group(&vs);
    // sanity: Cayley rotation is orthogonal
    let r = [0.3, -0.2, 0.5];
    let x = cay_apply(&r, &[1.0, 0.0, 0.0]);
    let y = cay_apply(&r, &[0.0, 1.0, 0.0]);
    assert!((dot(&x, &x) - 1.0).abs() < 1e-12 && dot(&x, &y).abs() < 1e-12);
    let ctx = Arc::new(Ctx {
        t: Tabs { ex: (0..NC).map(exps).collect() },
        vs,
        grp,
        max_depth: env("DEPTH", 40.0) as usize,
        ncand: env("NCAND", 8.0) as usize,
        ncand2: env("NCAND2", 56.0) as usize,
        corner: env("CORNER", 0.0),
        look: env("LOOK", 0.0) > 0.0,
        vblow: [env("EDGE", 1.0 / 32.0), env("CORNERB", 0.0)],
        fracs: std::env::var("FRACS").unwrap_or("0.03,0.3,0.7,0.97".into()).split(',').map(|x| x.parse().unwrap()).collect(),
    });
    if let Ok(spec) = std::env::var("DEBUG") {
        let v: Vec<f64> = spec.split(',').map(|x| x.parse().unwrap()).collect();
        let b = Bx { face: v[0] as usize, vc: v[11] as usize, jt: v[12] as usize, lo: [v[1], v[3], v[5], v[7], v[9]], hi: [v[2], v[4], v[6], v[8], v[10]] };
        let bp = box_polys(&ctx, &b);
        println!("domain {:?}", domain_excluded(&ctx, &b, &bp));
        for c in candidates(&ctx, &b).iter() {
            let mx: Vec<Vec<usize>> = c.w.iter().map(|w| maximizers(&ctx, &b, w)).collect();
            println!("score {:.3e} w {:?} s {:?} mx {:?} ok {}", c.score, c.w, c.s, mx, check_cand(&ctx, &b, &bp, c));
        }
        if env("SOLVE", 0.0) > 0.0 {
            let mut st = Stats::default();
            let mut fl = vec![];
            let mut o = String::new();
            solve(&ctx, b, 0, &mut st, &mut fl, &mut o);
            println!("solve: {:?}", st);
            for f in fl.iter().take(5) {
                println!("  fail {:?}", f);
            }
        }
        return;
    }
    let faces: Vec<usize> = std::env::var("FACES")
        .ok()
        .map(|s| s.split(',').map(|x| x.parse().unwrap()).collect())
        .unwrap_or((0..6).collect());
    // roots (in this order): per face, the plain root, then for each blown-up view and side the
    // two joint charts; each root is presplit into `2^n` tasks
    let mut tasks = vec![];
    let mut roots: Vec<(Bx, usize)> = vec![];
    for &f in faces.iter() {
        let b = Bx { face: f, vc: 0, jt: 0, lo: [0.0, 0.0, -1.0, -1.0, 0.0], hi: [1.0, 1.0, 1.0, 1.0, 1.0] };
        if env("NOPLAIN", 0.0) == 0.0 {
            presplit(b, 8, &mut tasks, 0);
            roots.push((b, 8));
        }
        for i in 0..VPTS.len() {
            if ctx.vblow[i] > 0.0 {
                for k in 0..4 {
                    let s0 = ctx.vblow[i];
                    let b = Bx { face: f, vc: 1 + 4 * i + k, jt: 0, lo: [0.0, -1.0, -1.0, -1.0, s0], hi: [s0, 1.0, 1.0, 1.0, 1.0] };
                    if env("VIEWONLY", 0.0) > 0.0 {
                        presplit(b, 6, &mut tasks, 0);
                    }
                    for jt in 1..3 {
                        let b = Bx { face: f, vc: 1 + 4 * i + k, jt, lo: [0.0, -1.0, -1.0, -1.0, 0.0], hi: [s0, 1.0, 1.0, 1.0, 1.0] };
                        presplit(b, 4, &mut tasks, 0);
                        roots.push((b, 4));
                    }
                }
            }
        }
    }
    let tasks = Arc::new(tasks);
    let next = Arc::new(AtomicUsize::new(0));
    let total = Arc::new(Mutex::new((Stats::default(), Vec::<Bx>::new())));
    let results = Arc::new(Mutex::new(vec![String::new(); tasks.len()]));
    let nth = env("THREADS", 16.0) as usize;
    let t0 = std::time::Instant::now();
    let hs: Vec<_> = (0..nth)
        .map(|_| {
            let (ctx, tasks, next, total, results) = (ctx.clone(), tasks.clone(), next.clone(), total.clone(), results.clone());
            std::thread::spawn(move || {
                let mut st = Stats::default();
                let mut fl = vec![];
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= tasks.len() {
                        break;
                    }
                    let (b, d) = tasks[i];
                    let mut o = String::new();
                    solve(&ctx, b, d, &mut st, &mut fl, &mut o);
                    results.lock().unwrap()[i] = o;
                }
                let mut t = total.lock().unwrap();
                t.0.cert += st.cert;
                t.0.dom += st.dom;
                t.0.hole += st.hole;
                t.0.fail += st.fail;
                t.1.extend(fl);
            })
        })
        .collect();
    for h in hs {
        h.join().unwrap();
    }
    if let Ok(path) = std::env::var("OUT") {
        let res = results.lock().unwrap();
        let mut it = res.iter();
        let mut out = String::new();
        for &(b, n) in roots.iter() {
            emit_presplit(b, n, &mut it, &mut out);
            out.push('\n');
        }
        std::fs::write(&path, out).unwrap();
    }
    let t = total.lock().unwrap();
    println!(
        "cert {} dom {} hole {} fail {}  ({:.1}s)",
        t.0.cert,
        t.0.dom,
        t.0.hole,
        t.0.fail,
        t0.elapsed().as_secs_f64()
    );
    let mut fl = t.1.clone();
    fl.sort_by(|a, b| a.lo.partial_cmp(&b.lo).unwrap());
    for b in fl.iter().take(env("SHOWFAIL", 20.0) as usize) {
        println!(
            "FAIL face {} vc {} jt {} p [{:.5},{:.5}] q [{:.5},{:.5}] ca [{:.4},{:.4}] cb [{:.4},{:.4}] rho [{:.6},{:.6}]",
            b.face, b.vc, b.jt, b.lo[0], b.hi[0], b.lo[1], b.hi[1], b.lo[2], b.hi[2], b.lo[3], b.hi[3], b.lo[4], b.hi[4]
        );
    }
}
