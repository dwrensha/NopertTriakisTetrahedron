module

public import Noperts.Triakis.FD.Checker
public import Noperts.Triakis.FD.DPolySound
public import Noperts.Triakis.FD.FixedDir

@[expose] public section

/-!
# Semantics of the checker's charts

A point of a box is `x : ℕ → ℝ` with `loᵢ ≤ xᵢ ≤ hiᵢ` (`i < 5`); `Box.unit` maps it to the unit
cube, where the checker's polynomials are evaluated. `pR, qR, ρR, cR` are the real chart maps,
and the checker's polynomials evaluate to them (`eval_pq`, …) and to the Cayley numerator and
denominator of `r = ρ c` (`eval_N`, `eval_D`).
-/

namespace Noperts.Triakis.FD

open DP

namespace Box

def InBox (b : Box) (x : ℕ → ℝ) : Prop := ∀ i < 5, (b.l i : ℝ) ≤ x i ∧ x i ≤ b.h i

noncomputable def unit (b : Box) (x : ℕ → ℝ) : ℕ → ℝ := fun i =>
  if b.h i - b.l i = 0 then 0 else (x i - b.l i) / ((b.h i - b.l i : ℚ) : ℝ)

theorem unit_mem {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) :
    ∀ i < 5, 0 ≤ b.unit x i ∧ b.unit x i ≤ 1 := by
  intro i hi
  obtain ⟨h1, h2⟩ := hx i hi
  simp only [unit]
  split
  · simp
  · rename_i hne
    have hpos : (0 : ℝ) < ((b.h i - b.l i : ℚ) : ℝ) := by
      have : (b.l i : ℝ) ≤ b.h i := le_trans h1 h2
      have hne' : ((b.h i - b.l i : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne
      push_cast at hne' ⊢
      exact lt_of_le_of_ne (by linarith) (Ne.symm hne')
    push_cast at hpos ⊢
    constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_one hpos]; linarith

/-! ### The integer frame -/

theorem den_dvd_aux (f : ℕ → ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    acc ∣ l.foldl (fun a i => Nat.lcm a (f i)) acc ∧
      ∀ i ∈ l, f i ∣ l.foldl (fun a i => Nat.lcm a (f i)) acc
  | [], acc => by simp
  | i :: l, acc => by
    obtain ⟨h1, h2⟩ := den_dvd_aux f l (Nat.lcm acc (f i))
    refine ⟨dvd_trans (Nat.dvd_lcm_left _ _) h1, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact dvd_trans (Nat.dvd_lcm_right _ _) h1
    · exact h2 j h

theorem den_pos (b : Box) : 0 < b.den := by
  have : ∀ (l : List ℕ) (acc : ℕ), 0 < acc →
      0 < l.foldl (fun a i => Nat.lcm a (Nat.lcm (b.l i).den (b.h i).den)) acc := by
    intro l; induction l with
    | nil => intro acc h; simpa
    | cons i l ih =>
      intro acc h
      exact ih _ (Nat.lcm_pos h (Nat.lcm_pos (b.l i).den_pos (b.h i).den_pos))
  exact this _ 1 (by norm_num)

theorem den_dvd {b : Box} {i : ℕ} (hi : i < 5) :
    (b.l i).den ∣ b.den ∧ (b.h i).den ∣ b.den := by
  have h := (den_dvd_aux (fun i => Nat.lcm (b.l i).den (b.h i).den) (List.range 5) 1).2 i
    (List.mem_range.mpr hi)
  exact ⟨dvd_trans (Nat.dvd_lcm_left _ _) h, dvd_trans (Nat.dvd_lcm_right _ _) h⟩

theorem cast_scaled (q : ℚ) (d : ℕ) (h : q.den ∣ d) :
    ((q.num * ((d / q.den : ℕ) : ℤ) : ℤ) : ℝ) = (q : ℝ) * d := by
  have hq : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div h hq]
  rw [show (q : ℝ) = (q.num : ℝ) / q.den by exact_mod_cast (Rat.num_div_den q).symm]
  field_simp

theorem A_eq {b : Box} {i : ℕ} (hi : i < 5) : (b.A i : ℝ) = (b.l i : ℝ) * b.den :=
  cast_scaled _ _ (den_dvd hi).1

theorem B_eq {b : Box} {i : ℕ} (hi : i < 5) :
    (b.B i : ℝ) = ((b.h i : ℝ) - b.l i) * b.den := by
  simp only [B, Int.cast_sub]
  rw [cast_scaled _ _ (den_dvd hi).2, A_eq hi]; ring

end Box

/-! ### Polynomials over a frame -/

/-- The value of `(P, e)`: `P / den^e`. -/
noncomputable def evalD (d : ℕ) (a : Dy) (t : ℕ → ℝ) : ℝ := eval 5 a.1 t / (d : ℝ) ^ a.2

section
variable {d : ℕ} (hd : 0 < d) (t : ℕ → ℝ)
include hd

theorem eval_dshift (k : ℕ) (p : P) : eval 5 (dshift d k p) t = (d : ℝ) ^ k * eval 5 p t := by
  unfold dshift; split
  · rename_i h; subst h; simp
  · simp

theorem evalD_dadd (a c : Dy) : evalD d (dadd d a c) t = evalD d a t + evalD d c t := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have ha : (d : ℝ) ^ (max a.2 c.2) = d ^ (max a.2 c.2 - a.2) * d ^ a.2 := by
    rw [← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
  have hc : (d : ℝ) ^ (max a.2 c.2) = d ^ (max a.2 c.2 - c.2) * d ^ c.2 := by
    rw [← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
  simp only [evalD, dadd, eval_add, eval_dshift hd]
  rw [add_div]
  congr 1
  · rw [ha]; field_simp
  · rw [hc]; field_simp

end

@[simp] theorem evalD_dmul (d : ℕ) (a c : Dy) (t : ℕ → ℝ) :
    evalD d (dmul a c) t = evalD d a t * evalD d c t := by
  simp only [evalD, dmul, eval_mul, pow_add]; ring

@[simp] theorem evalD_dsmul (d : ℕ) (k : ℤ) (a : Dy) (t : ℕ → ℝ) :
    evalD d (dsmul k a) t = k * evalD d a t := by
  simp only [evalD, dsmul, eval_smul]; ring

@[simp] theorem evalD_dconst (d : ℕ) (k : ℤ) (t : ℕ → ℝ) : evalD d (dconst k) t = k := by
  simp [evalD, dconst]

namespace Box

theorem eval_var {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) {i : ℕ} (hi : i < 5) :
    evalD b.den (b.var i) (b.unit x) = x i := by
  obtain ⟨h1, h2⟩ := hx i hi
  have hd : (b.den : ℝ) ≠ 0 := by exact_mod_cast (den_pos b).ne'
  simp only [evalD, var, eval_affine 5 i hi, unit, pow_one, A_eq hi, B_eq hi]
  split
  · rename_i h0
    have : (b.h i : ℝ) = b.l i := by
      have : ((b.h i - b.l i : ℚ) : ℝ) = 0 := by exact_mod_cast h0
      push_cast at this; linarith
    rw [this]; field_simp; linarith
  · rename_i hne
    have hne' : ((b.h i - b.l i : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne
    push_cast at hne' ⊢
    field_simp
    ring

/-! ### Real chart maps -/

noncomputable def sR (b : Box) (x : ℕ → ℝ) : ℝ :=
  match b.jt with
  | 0 => x 0
  | 1 => x 0 * x 4
  | _ => x 0

noncomputable def ρR (b : Box) (x : ℕ → ℝ) : ℝ :=
  match b.jt with
  | 0 => x 4
  | 1 => x 0
  | _ => x 0 * x 4

def sideP (k : ℕ) (u : ℝ) : ℝ := match k with | 0 => 1 | 1 => -1 | _ => u
def sideQ (k : ℕ) (u : ℝ) : ℝ := match k with | 0 => u | 1 => u | 2 => 1 | _ => -1

noncomputable def pR (b : Box) (x : ℕ → ℝ) : ℝ :=
  if b.vc = 0 then x 0 else edgeP + b.sR x * sideP (b.vc - 1) (x 1)

noncomputable def qR (b : Box) (x : ℕ → ℝ) : ℝ :=
  if b.vc = 0 then x 1 else edgeP + b.sR x * sideQ (b.vc - 1) (x 1)

def faceSgn (face : ℕ) : ℝ := if face % 2 = 0 then 1 else -1

noncomputable def cR (b : Box) (x : ℕ → ℝ) : Fin 3 → ℝ :=
  match b.face / 2 with
  | 0 => ![faceSgn b.face, x 2, x 3]
  | 1 => ![x 2, faceSgn b.face, x 3]
  | _ => ![x 2, x 3, faceSgn b.face]

/-- The Cayley vector `r = ρ c`. -/
noncomputable def rR (b : Box) (x : ℕ → ℝ) : Fin 3 → ℝ := fun k => b.ρR x * b.cR x k

/-! ### Evaluation of the chart polynomials -/

/-- `31` around the edge-on view, `1` elsewhere. -/
noncomputable def kR (b : Box) : ℝ := (b.kappa : ℝ)

variable {b : Box} {x : ℕ → ℝ}

theorem eval_sRho (hx : b.InBox x) :
    evalD b.den b.sRho.1 (b.unit x) = b.sR x ∧ evalD b.den b.sRho.2 (b.unit x) = b.ρR x := by
  have h0 := eval_var hx (i := 0) (by norm_num)
  have h4 := eval_var hx (i := 4) (by norm_num)
  unfold sRho sR ρR
  rcases hj : b.jt with _ | _ | j <;> simp [h0, h4]

theorem eval_pq (hx : b.InBox x) :
    evalD b.den b.pq.1 (b.unit x) = b.kR * b.pR x ∧
      evalD b.den b.pq.2 (b.unit x) = b.kR * b.qR x := by
  have hd := den_pos b
  have h0 := eval_var hx (i := 0) (by norm_num)
  have h1 := eval_var hx (i := 1) (by norm_num)
  have hs := (eval_sRho hx).1
  unfold pq pR qR kR kappa
  split
  · rename_i hvc; simp [h0, h1, hvc]
  · rename_i hvc
    simp only [hvc, if_false]
    generalize b.vc - 1 = k
    rcases k with _ | _ | _ | k <;> refine ⟨?_, ?_⟩ <;>
      simp [evalD_dadd hd, hs, h1, sideP, sideQ, edgeP] <;> ring

theorem eval_cvec (hx : b.InBox x) :
    evalD b.den b.cvec.1 (b.unit x) = b.cR x 0 ∧ evalD b.den b.cvec.2.1 (b.unit x) = b.cR x 1 ∧
      evalD b.den b.cvec.2.2 (b.unit x) = b.cR x 2 := by
  have h2 := eval_var hx (i := 2) (by norm_num)
  have h3 := eval_var hx (i := 3) (by norm_num)
  have hs : ((if b.face % 2 = 0 then (1 : ℤ) else -1 : ℤ) : ℝ) = faceSgn b.face := by
    unfold faceSgn; split <;> simp
  unfold cvec cR
  generalize b.face / 2 = k
  rcases k with _ | _ | k <;> simp [h2, h3, hs]

end Box

/-! ### The geometry of a box -/

@[simp] theorem CGeo.of_den (b : Box) : (CGeo.of b).den = b.den := rfl
@[simp] theorem CGeo.of_kappa (b : Box) : (CGeo.of b).kappa = b.kappa := rfl
@[simp] theorem Geo.of_den (b : Box) : (Geo.of b).den = b.den := rfl
@[simp] theorem Geo.of_kappa (b : Box) : (Geo.of b).kappa = b.kappa := rfl

section

variable {b : Box} {x : ℕ → ℝ}

theorem eval_geo (hx : b.InBox x) :
    let g := Geo.of b
    let r := b.rR x
    let N := cayleyNumeratorMatrix (r 0) (r 1) (r 2)
    let t := b.unit x
    let e := evalD b.den
    g.den = b.den ∧ g.kappa = b.kappa ∧
    e g.p t = b.kR * b.pR x ∧ e g.q t = b.kR * b.qR x ∧
      e g.D t = cayleyDenom (r 0) (r 1) (r 2) ∧
      e g.N.1.1 t = N 0 0 ∧ e g.N.1.2.1 t = N 0 1 ∧ e g.N.1.2.2 t = N 0 2 ∧
      e g.N.2.1.1 t = N 1 0 ∧ e g.N.2.1.2.1 t = N 1 1 ∧ e g.N.2.1.2.2 t = N 1 2 ∧
      e g.N.2.2.1 t = N 2 0 ∧ e g.N.2.2.2.1 t = N 2 1 ∧ e g.N.2.2.2.2 t = N 2 2 := by
  intro g r N t e
  have hd := Box.den_pos b
  obtain ⟨hp, hq⟩ := Box.eval_pq hx
  obtain ⟨-, hρ⟩ := Box.eval_sRho hx
  obtain ⟨hc0, hc1, hc2⟩ := Box.eval_cvec hx
  have hr : ∀ k, r k = b.ρR x * b.cR x k := fun k => rfl
  simp only [g, e, Geo.of, N, cayleyNumeratorMatrix, cayleyDenom, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_fin_const, evalD_dadd hd, evalD_dmul, evalD_dsmul, evalD_dconst,
    hp, hq, hρ, hc0, hc1, hc2, hr, t]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try trivial) <;>
    push_cast <;> ring

theorem eval_cgeo (hx : b.InBox x) :
    let g := CGeo.of b
    let t := b.unit x
    let e := evalD b.den
    g.den = b.den ∧ g.kappa = b.kappa ∧
    e g.p t = b.kR * b.pR x ∧ e g.q t = b.kR * b.qR x ∧
      e g.c.1 t = b.cR x 0 ∧ e g.c.2.1 t = b.cR x 1 ∧ e g.c.2.2 t = b.cR x 2 ∧
      e g.ρ t = b.ρR x ∧ e g.ρ2 t = b.ρR x ^ 2 ∧
      e g.ρ2cc t = b.ρR x ^ 2 * (b.cR x 0 ^ 2 + b.cR x 1 ^ 2 + b.cR x 2 ^ 2) := by
  intro g t e
  have hd := Box.den_pos b
  obtain ⟨hp, hq⟩ := Box.eval_pq hx
  obtain ⟨-, hρ⟩ := Box.eval_sRho hx
  obtain ⟨hc0, hc1, hc2⟩ := Box.eval_cvec hx
  simp only [g, e, CGeo.of, evalD_dadd hd, evalD_dmul, hp, hq, hρ, hc0, hc1, hc2, t]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try trivial) <;> ring

end

end Noperts.Triakis.FD
