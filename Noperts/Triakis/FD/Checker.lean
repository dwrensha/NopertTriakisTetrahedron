module

public import Noperts.Triakis.FD.DPoly
public import Noperts.Triakis.Symmetry

@[expose] public section

/-!
# The fixed-direction checker

The reduced domain (views `n = (1, p, q)` with `0 ≤ q ≤ p ≤ 1`, relative rotation `Cay(r)`,
`|r|₁ ≤ 1`) is covered by boxes in five chart variables `x₀ … x₄`; the checker works in the
box coordinates `tᵢ ∈ [0,1]`, `xᵢ = loᵢ + (hiᵢ - loᵢ) tᵢ`.

* `r = ρ c` with `c` on the face `face` of `∂[-1,1]³` (the other two coordinates `x₂, x₃`).
* Plain chart (`vc = 0`): `p = x₀`, `q = x₁`, `ρ = x₄`.
* Around the edge-on view `e = (9/31, 9/31)` (`vc = 1 + k`, side `k` of the square):
  `(p, q) = e + s σₖ(x₁)` with `σ₀ = (1, u)`, `σ₁ = (-1, u)`, `σ₂ = (u, 1)`, `σ₃ = (u, -1)`,
  and `(s, ρ) = (x₀x₄, x₀)` (`jt = 1`) or `(x₀, x₀x₄)` (`jt = 2`).

We project with the basis `a = (-p, 1, 0)`, `b = (-q, 0, 1)` of `n^⊥`. A certificate is a list of
terms `(w, S, Ts)`: `w ∈ ℤ²` with `Σ w = 0`, an inner vertex `S` and candidate outer vertices
`Ts`. With `W = w₀ a + w₁ b`, `N` the Cayley numerator and `D = 1 + |r|²`, the leaf checks

* every vertex outside `Ts` is dominated (`W·(T - V) ≥ 0` on the box) by one in `Ts`;
* for every choice `Tₖ ∈ Tsₖ`, `Σₖ W·(N Sₖ) - D W·Tₖ ≥ 0` on the box (divided by `x₀` in a
  joint chart at `x₀ = 0`, when it vanishes there identically).

Everything is integral: a box has the frame `xᵢ = (Aᵢ + Bᵢ tᵢ) / den`, a polynomial is a pair
`(P, e)` standing for `P / denᵉ`, the vertices are scaled by `40` and, around the edge-on view
(denominator `31`), `p, q` and `W` by `κ = 31`. Only signs are tested, by `nonnegB` and `posB`.
-/

namespace Noperts.Triakis.FD

open DP

abbrev P := DP 5

/-! ### Data -/

/-- `40 · rationalVertex` -/
def vtx (i : ℕ) : ℤ × ℤ × ℤ :=
  match i with
  | 0 => (20, 20, 20) | 1 => (20, -20, -20) | 2 => (-20, 20, -20)
  | 3 => (-20, -20, 20) | 4 => (-11, -11, -11) | 5 => (-11, 11, 11)
  | 6 => (11, -11, 11) | _ => (11, 11, -11)

/-- The edge-on view of the edge `p₀ q₁` and the half-width of its blown-up square. -/
def edgeP : ℚ := 9 / 31
def edgeS : ℚ := 1 / 32
/-- `cornerEps` of `AtlasProjectiveSolutionTree`. -/
def cornerE : ℚ := 3 / 16

structure Box where
  face : ℕ
  vc : ℕ
  jt : ℕ
  lo : List ℚ
  hi : List ℚ
deriving Repr, DecidableEq

namespace Box

def l (b : Box) (i : ℕ) : ℚ := b.lo.getD i 0
def h (b : Box) (i : ℕ) : ℚ := b.hi.getD i 0

def split (b : Box) (i : ℕ) : Box × Box :=
  let m := (b.l i + b.h i) / 2
  ({ b with hi := b.hi.set i m }, { b with lo := b.lo.set i m })

/-- The common denominator of the box: `xᵢ = (Aᵢ + Bᵢ tᵢ) / den`. -/
def den (b : Box) : ℕ :=
  (List.range 5).foldl (fun a i => Nat.lcm a (Nat.lcm (b.l i).den (b.h i).den)) 1

def A (b : Box) (i : ℕ) : ℤ := (b.l i).num * ((b.den / (b.l i).den : ℕ) : ℤ)
def B (b : Box) (i : ℕ) : ℤ := (b.h i).num * ((b.den / (b.h i).den : ℕ) : ℤ) - b.A i

/-- `31` in the charts around the edge-on view (whose `p, q` have denominator `31`). -/
def kappa (b : Box) : ℤ := if b.vc = 0 then 1 else 31

end Box

/-! ### Polynomials over a box frame -/

/-- `P / den^e` -/
abbrev Dy := P × ℕ

section
variable (d : ℕ)

def dshift (k : ℕ) (p : P) : P := if k = 0 then p else smul 5 ((d : ℤ) ^ k) p
def dadd (a b : Dy) : Dy :=
  let m := max a.2 b.2
  (add 5 (dshift d (m - a.2) a.1) (dshift d (m - b.2) b.1), m)
end

def dmul (a b : Dy) : Dy := (mul 5 a.1 b.1, a.2 + b.2)
def dsmul (c : ℤ) (a : Dy) : Dy := (smul 5 c a.1, a.2)
def dconst (c : ℤ) : Dy := (const 5 c, 0)

namespace Box

def var (b : Box) (i : ℕ) : Dy := (affine 5 i (b.A i) (b.B i), 1)

/-- `(s, ρ)` -/
def sRho (b : Box) : Dy × Dy :=
  match b.jt with
  | 0 => (b.var 0, b.var 4)
  | 1 => (dmul (b.var 0) (b.var 4), b.var 0)
  | _ => (b.var 0, dmul (b.var 0) (b.var 4))

/-- `(κ p, κ q)` -/
def pq (b : Box) : Dy × Dy :=
  if b.vc = 0 then (b.var 0, b.var 1) else
  let s := b.sRho.1
  let u := b.var 1
  let (σp, σq) : Dy × Dy := match b.vc - 1 with
    | 0 => (dconst 1, u) | 1 => (dconst (-1), u) | 2 => (u, dconst 1) | _ => (u, dconst (-1))
  (dadd b.den (dconst 9) (dsmul 31 (dmul s σp)), dadd b.den (dconst 9) (dsmul 31 (dmul s σq)))

/-- `c` on the face: coordinate `face / 2` is `±1`, the other two are `x₂, x₃`. -/
def cvec (b : Box) : Dy × Dy × Dy :=
  let s : ℤ := if b.face % 2 = 0 then 1 else -1
  match b.face / 2 with
  | 0 => (dconst s, b.var 2, b.var 3)
  | 1 => (b.var 2, dconst s, b.var 3)
  | _ => (b.var 2, b.var 3, dconst s)

end Box

/-! ### Polynomial geometry -/

structure Geo where
  den : ℕ
  kappa : ℤ
  p : Dy
  q : Dy
  /-- the Cayley numerator, rows -/
  N : (Dy × Dy × Dy) × (Dy × Dy × Dy) × (Dy × Dy × Dy)
  D : Dy

def Geo.of (b : Box) : Geo :=
  let d := b.den
  let (p, q) := b.pq
  let ρ := b.sRho.2
  let (c0, c1, c2) := b.cvec
  let x := dmul ρ c0
  let y := dmul ρ c1
  let z := dmul ρ c2
  let m := dmul
  let a := dadd d
  let sb : Dy → Dy → Dy := fun u v => dadd d u (dsmul (-1) v)
  let two := dsmul 2
  let one := dconst 1
  let xx := m x x
  let yy := m y y
  let zz := m z z
  { den := d, kappa := b.kappa, p, q
    N := ((sb (sb (a one xx) yy) zz, two (sb (m x y) z), two (a (m x z) y)),
          (two (a (m x y) z), sb (a (sb one xx) yy) zz, two (sb (m y z) x)),
          (two (sb (m x z) y), two (a (m y z) x), a (sb (sb one xx) yy) zz))
    D := a (a (a one xx) yy) zz }

def Geo.add (g : Geo) : Dy → Dy → Dy := dadd g.den
def Geo.sub (g : Geo) (u v : Dy) : Dy := dadd g.den u (dsmul (-1) v)

/-- `W·v` for `W = (-w₀ κp - w₁ κq, κ w₀, κ w₁)` and polynomial `v`. -/
def wdot (g : Geo) (w : ℤ × ℤ) (v : Dy × Dy × Dy) : Dy :=
  g.add (dmul (g.add (dsmul (-w.1) g.p) (dsmul (-w.2) g.q)) v.1)
    (g.add (dsmul (g.kappa * w.1) v.2.1) (dsmul (g.kappa * w.2) v.2.2))

def constV (v : ℤ × ℤ × ℤ) : Dy × Dy × Dy := (dconst v.1, dconst v.2.1, dconst v.2.2)

/-- `N v` -/
def Geo.app (g : Geo) (v : ℤ × ℤ × ℤ) : Dy × Dy × Dy :=
  let row : Dy × Dy × Dy → Dy := fun r =>
    g.add (g.add (dsmul v.1 r.1) (dsmul v.2.1 r.2.1)) (dsmul v.2.2 r.2.2)
  (row g.N.1, row g.N.2.1, row g.N.2.2)

def vsub (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

/-- In a joint chart at `x₀ = 0`: drop the `x₀`-free part when it is zero. -/
def stripOnce (b : Box) (f : P) : P :=
  if b.jt ≠ 0 ∧ b.l 0 = 0 then
    match toL f with
    | c :: rest => if isZero 4 c then ofL rest else f
    | [] => f
  else f

def strip (b : Box) : ℕ → P → P
  | 0, f => f
  | k + 1, f => strip b k (stripOnce b f)

/-! ### Leaves -/

structure Term where
  /-- the direction, as numerators over `2^20` -/
  w : ℤ × ℤ
  s : ℕ
  ts : List ℕ
deriving Repr

/-- All choices of one element from each list. -/
def choices : List (List ℕ) → List (List ℕ)
  | [] => [[]]
  | l :: ls => l.flatMap fun x => (choices ls).map (x :: ·)

/-- The certificate's view of a box: `κp, κq`, the face vector `c`, `ρ`, `ρ²` and `ρ²|c|²`. -/
structure CGeo where
  den : ℕ
  kappa : ℤ
  p : Dy
  q : Dy
  c : Dy × Dy × Dy
  ρ : Dy
  ρ2 : Dy
  ρ2cc : Dy

def CGeo.of (b : Box) : CGeo :=
  let d := b.den
  let (p, q) := b.pq
  let ρ := b.sRho.2
  let c := b.cvec
  let ρ2 := dmul ρ ρ
  let cc := dadd d (dadd d (dmul c.1 c.1) (dmul c.2.1 c.2.1)) (dmul c.2.2 c.2.2)
  { den := d, kappa := b.kappa, p, q, c, ρ, ρ2, ρ2cc := dmul ρ2 cc }

namespace CGeo

variable (g : CGeo)

def add : Dy → Dy → Dy := dadd g.den
def lin3 (a b c : ℤ) (u v w : Dy) : Dy := g.add (g.add (dsmul a u) (dsmul b v)) (dsmul c w)

/-- `Wp = -w₀ κp - w₁ κq`, the first coordinate of `W`. -/
def wp (w : ℤ × ℤ) : Dy := g.add (dsmul (-w.1) g.p) (dsmul (-w.2) g.q)

/-- `W·X` for a constant vector `X`: `Wp X₀ + κ (w₀ X₁ + w₁ X₂)`. -/
def wdotC (w : ℤ × ℤ) (X : ℤ × ℤ × ℤ) : Dy :=
  g.add (dsmul X.1 (g.wp w)) (dconst (g.kappa * (w.1 * X.2.1 + w.2 * X.2.2)))

/-- `W·v` for a polynomial vector `v`. -/
def wdotP (w : ℤ × ℤ) (v : Dy × Dy × Dy) : Dy :=
  g.add (dmul (g.wp w) v.1) (g.add (dsmul (g.kappa * w.1) v.2.1) (dsmul (g.kappa * w.2) v.2.2))

/-- `c·S` -/
def cdot (S : ℤ × ℤ × ℤ) : Dy := g.lin3 S.1 S.2.1 S.2.2 g.c.1 g.c.2.1 g.c.2.2

/-- `c × S` -/
def ccross (S : ℤ × ℤ × ℤ) : Dy × Dy × Dy :=
  (g.add (dsmul S.2.2 g.c.2.1) (dsmul (-S.2.1) g.c.2.2),
   g.add (dsmul S.1 g.c.2.2) (dsmul (-S.2.2) g.c.1),
   g.add (dsmul S.2.1 g.c.1) (dsmul (-S.1) g.c.2.1))

/-- The `T`-independent parts of a term: `W·S`, `(W·c)(c·S)` and `W·(c × S)`. -/
def termWS (t : Term) : Dy := g.wdotC t.w (vtx t.s)
def termQuad (t : Term) : Dy := dmul (g.wdotP t.w g.c) (g.cdot (vtx t.s))
def termLin (t : Term) : Dy := g.wdotP t.w (g.ccross (vtx t.s))

def sum (l : List Dy) : Dy := l.foldr g.add (dconst 0)

/-- `Σ W·(N S) - D Σ W·T` for the outer vertices `us`:
`(ws - wt) - ρ²|c|² (ws + wt) + 2ρ² Σ (W·c)(c·S) + 2ρ Σ W·(c×S)`. -/
def disp (ts : List Term) (us : List ℕ) : Dy :=
  let ws := g.sum (ts.map g.termWS)
  let wt := g.sum ((ts.zip us).map fun (t, u) => g.wdotC t.w (vtx u))
  let quad := g.sum (ts.map g.termQuad)
  let lin := g.sum (ts.map g.termLin)
  g.add (g.add (g.add ws (dsmul (-1) wt)) (dsmul (-1) (dmul g.ρ2cc (g.add ws wt))))
    (g.add (dsmul 2 (dmul g.ρ2 quad)) (dsmul 2 (dmul g.ρ lin)))

end CGeo

/-! ### Domination at the corners

`W·X` (`X` constant) is multi-affine in `x₀, x₁, x₄`, so it is nonnegative on the box once it is
at the eight corners. With `Xᵢ = den·xᵢ ∈ {Aᵢ, Aᵢ + Bᵢ}`, `den^e κp` and `den^e κq` are integers
(`e = 1` in the plain chart, `3` and `2` in the joint charts). -/

namespace Box

def cornerX (b : Box) (i : ℕ) (up : Bool) : ℤ := if up then b.A i + b.B i else b.A i

def cornerE (b : Box) : ℕ := if b.vc = 0 then 1 else match b.jt with | 1 => 3 | _ => 2

/-- `den^e (κp, κq)` at a corner. -/
def cornerPQ (b : Box) (u0 u1 u4 : Bool) : ℤ × ℤ :=
  let d : ℤ := b.den
  let x0 := b.cornerX 0 u0
  let x1 := b.cornerX 1 u1
  let x4 := b.cornerX 4 u4
  if b.vc = 0 then (x0, x1) else
  -- `den^(e-1) s` and the side directions times `den`
  let s : ℤ := match b.jt with | 1 => x0 * x4 | _ => x0
  let e : ℕ := b.cornerE
  let (σp, σq) : ℤ × ℤ := match b.vc - 1 with
    | 0 => (d, x1) | 1 => (-d, x1) | 2 => (x1, d) | _ => (x1, -d)
  (9 * d ^ e + 31 * s * σp, 9 * d ^ e + 31 * s * σq)

end Box

/-- `W·X ≥ 0` at the eight corners. -/
def domCorners (b : Box) (w : ℤ × ℤ) (X : ℤ × ℤ × ℤ) : Bool :=
  let de : ℤ := (b.den : ℤ) ^ b.cornerE
  let c : ℤ := b.kappa * (w.1 * X.2.1 + w.2 * X.2.2) * de
  [false, true].all fun u0 => [false, true].all fun u1 => [false, true].all fun u4 =>
    let pq := b.cornerPQ u0 u1 u4
    decide (0 ≤ X.1 * (-w.1 * pq.1 - w.2 * pq.2) + c)

def certOK (b : Box) (ts : List Term) : Bool :=
  let g := CGeo.of b
  -- directions: nonzero, summing to zero
  !ts.isEmpty && ts.all (fun t => t.w ≠ (0, 0)) && ts.length ≤ 3 &&
  (ts.foldl (fun a t => a + t.w.1) 0 == 0) && (ts.foldl (fun a t => a + t.w.2) 0 == 0) &&
  ts.all (fun t => t.s < 8 && t.ts.all (· < 8) && !t.ts.isEmpty) &&
  -- domination
  ts.all (fun t => (List.range 8).all fun v => t.ts.contains v ||
    t.ts.any fun u => domCorners b t.w (vsub (vtx u) (vtx v))) &&
  -- the displacement, for every choice of outer vertices
  (choices (ts.map (·.ts))).all fun us => nonnegB 5 (strip b 1 (g.disp ts us).1)

/-- `symMatrix` entries -/
def symZ (k : ℕ) (i j : ℕ) : ℤ :=
  if h : k < 24 ∧ i < 3 ∧ j < 3 then (symMatrix ⟨k, h.1⟩ ⟨i, h.2.1⟩ ⟨j, h.2.2⟩).num else 0

def entry (r : Dy × Dy × Dy) : ℕ → Dy
  | 0 => r.1 | 1 => r.2.1 | _ => r.2.2

def Geo.Nij (g : Geo) (i j : ℕ) : Dy :=
  entry (match i with | 0 => g.N.1 | 1 => g.N.2.1 | _ => g.N.2.2) j

/-- The flip Dirichlet inequality of `SymIndex k`, times `|n|² D`: it fails where this is positive.
`2 nᵀ (N g) n - |n|² (tr (N g) + tr N)` with `n = κ (1, p, q)`. -/
def flipPoly (g : Geo) (k : ℕ) : Dy :=
  let n : ℕ → Dy := fun i => match i with | 0 => dconst g.kappa | 1 => g.p | _ => g.q
  let Ng : ℕ → ℕ → Dy := fun i j =>
    (List.range 3).foldl (fun a l => g.add a (dsmul (symZ k l j) (g.Nij i l))) (dconst 0)
  let r3 := List.range 3
  let quad := r3.foldl (fun a i => r3.foldl (fun a j =>
    g.add a (dmul (dmul (n i) (n j)) (Ng i j))) a) (dconst 0)
  let n2 := r3.foldl (fun a i => g.add a (dmul (n i) (n i))) (dconst 0)
  let tr := r3.foldl (fun a i => g.add a (g.add (Ng i i) (g.Nij i i))) (dconst 0)
  g.sub (dsmul 2 quad) (dmul n2 tr)

def absLo (lo hi : ℚ) : ℚ := if 0 < lo then lo else if hi < 0 then -hi else 0

def domOK (b : Box) (k : ℕ) : Bool :=
  let g := Geo.of b
  let pos : Dy → Bool := fun f => posB 5 (strip b 6 f.1)
  match k with
  | 0 => pos (g.sub g.q g.p)
  | 1 => pos (dsmul (-1) g.q)
  | 2 => pos (g.sub g.p (dconst g.kappa))
  | 3 =>
    let ρlo := match b.jt with | 0 => b.l 4 | 1 => b.l 0 | _ => b.l 0 * b.l 4
    decide (0 ≤ b.l 0 ∧ 0 ≤ b.l 4 ∧
      1 < ρlo * (1 + absLo (b.l 2) (b.h 2) + absLo (b.l 3) (b.h 3)))
  | k => decide (16 ≤ k ∧ k < 28) && pos (flipPoly g (k - 4))

def holeOK (b : Box) (k : ℕ) : Bool :=
  b.vc = 0 && b.jt = 0 &&
  decide (-1 ≤ b.l 2 ∧ b.h 2 ≤ 1 ∧ -1 ≤ b.l 3 ∧ b.h 3 ≤ 1 ∧ 0 ≤ b.l 4) &&
  match k with
  | 0 => decide ((1 - b.l 0) / (1 + b.l 0 + b.l 1) ≤ cornerE ∧
      2 * b.h 1 / (1 + b.l 0 + b.h 1) ≤ cornerE ∧ b.h 4 ≤ cornerE ∧
      0 ≤ b.l 0 ∧ 0 ≤ b.l 1 ∧ b.h 0 ≤ 1)
  | 1 => decide (edgeP - edgeS ≤ b.l 0 ∧ b.h 0 ≤ edgeP + edgeS ∧
      edgeP - edgeS ≤ b.l 1 ∧ b.h 1 ≤ edgeP + edgeS ∧ b.h 4 ≤ edgeS)
  | _ => false

/-! ### Trees -/

inductive Tree where
  | split (i : ℕ) (l r : Tree)
  | hole (k : ℕ)
  | dom (k : ℕ)
  | cert (ts : List Term)
  | fail
  /-- a subtree checked elsewhere -/
  | ext

def Tree.check (b : Box) : Tree → Bool
  | .split i l r => decide (i < 5) && l.check (b.split i).1 && r.check (b.split i).2
  | .hole k => holeOK b k
  | .dom k => domOK b k
  | .cert ts => certOK b ts
  | .fail => false
  | .ext => true

/-- The boxes of the `ext` leaves. -/
def Tree.exts (b : Box) : Tree → List Box
  | .split i l r => l.exts (b.split i).1 ++ r.exts (b.split i).2
  | .ext => [b]
  | _ => []

/-- A path of splits `(variable, upper half)` from a box. -/
abbrev Path := List (ℕ × Bool)

def Box.follow (b : Box) : Path → Box
  | [] => b
  | (i, up) :: p => (if up then (b.split i).2 else (b.split i).1).follow p

/-- A chunk: the tree checks at the end of the path, with no `ext` leaves. -/
def chunkOK (b : Box) (p : Path) (t : Tree) : Bool :=
  t.check (b.follow p) && (t.exts (b.follow p)).isEmpty

/-- The roots, in the order of the search's export. -/
def roots : List Box :=
  (List.range 6).flatMap fun f =>
    { face := f, vc := 0, jt := 0, lo := [0, 0, -1, -1, 0], hi := [1, 1, 1, 1, 1] } ::
    ((List.range 4).flatMap fun k => [1, 2].map fun jt =>
      { face := f, vc := 1 + k, jt, lo := [0, -1, -1, -1, 0], hi := [edgeS, 1, 1, 1, 1] })

/-- The `r`-th root. -/
def rootBox (r : ℕ) : Box := roots.getD r ⟨0, 0, 0, [], []⟩

/-! ### Parsing the search's token stream -/

def parseInt (s : String) : Option ℤ :=
  if s.startsWith "-" then (s.drop 1).toString.toNat?.map (fun n => -(n : ℤ)) else s.toNat?.map (·)

def parseTerm (s : String) : Option Term := do
  match s.splitOn ":" with
  | [a, b, c, d] =>
    let w0 ← parseInt a
    let w1 ← parseInt b
    let sv ← c.toNat?
    let ts ← (d.splitOn ",").mapM String.toNat?
    pure { w := (w0, w1), s := sv, ts }
  | _ => none

partial def parseTree (toks : Array String) (i : ℕ) : Option (Tree × ℕ) := do
  let t ← toks[i]?
  match t.front with
  | 'S' =>
    let v ← (t.drop 1).toString.toNat?
    let (l, j) ← parseTree toks (i + 1)
    let (r, k) ← parseTree toks j
    pure (.split v l r, k)
  | 'H' => pure (.hole (← (t.drop 1).toString.toNat?), i + 1)
  | 'D' => pure (.dom (← (t.drop 1).toString.toNat?), i + 1)
  | 'C' => pure (.cert (← ((t.drop 1).toString.splitOn ";").mapM parseTerm), i + 1)
  | 'E' => pure (.ext, i + 1)
  | _ => pure (.fail, i + 1)

def parseLine (s : String) : Option Tree :=
  let toks := (s.splitOn " ").filter (· ≠ "") |>.toArray
  (parseTree toks 0).map (·.1)

end Noperts.Triakis.FD
