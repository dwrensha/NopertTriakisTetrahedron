module

public import Noperts.Triakis.FD.CertSound
public import Noperts.Triakis.FD.Kron

@[expose] public section

/-!
# Semantics of the homogenized chart polynomials

For a point `x` of a box and `t ∈ [0,1)⁵`, `b.pt x t` is the point with box coordinates `t`
and `zᵢ = tᵢ / (1 - tᵢ)`. The view and lift expressions of the checker evaluate at `z` to the
chart maps at `b.pt x t`, times powers of `den` and of the `1 / (1 - tᵢ)`.
-/

namespace Noperts.Triakis.FD

open Finset

namespace Box

/-- The point with box coordinates `t` (and the other coordinates of `x`). -/
noncomputable def pt (b : Box) (x t : ℕ → ℝ) : ℕ → ℝ :=
  fun i => if i < 5 then b.l i + (b.h i - b.l i) * t i else x i

theorem pt_unit {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) : b.pt x (b.unit x) = x := by
  funext i
  simp only [pt, unit]
  split
  · rename_i hi
    split
    · rename_i h0
      have h0' : ((b.h i - b.l i : ℚ) : ℝ) = 0 := by exact_mod_cast h0
      push_cast at h0'
      obtain ⟨h1, h2⟩ := hx i hi
      linarith
    · rename_i h0
      have h0' : ((b.h i - b.l i : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h0
      push_cast at h0' ⊢
      field_simp
      ring
  · rfl

theorem pt_mem {b : Box} {x t : ℕ → ℝ} (hx : b.InBox x) (ht : ∀ i < 5, 0 ≤ t i ∧ t i ≤ 1) :
    b.InBox (b.pt x t) := by
  intro i hi
  obtain ⟨h1, h2⟩ := hx i hi
  obtain ⟨t0, t1⟩ := ht i hi
  have hw : (0 : ℝ) ≤ b.h i - b.l i := by linarith
  simp only [pt, hi, ite_true]
  constructor
  · nlinarith
  · nlinarith

end Box

/-- `zᵢ = tᵢ / (1 - tᵢ)` -/
noncomputable def zOf (t : ℕ → ℝ) : ℕ → ℝ := fun i => t i / (1 - t i)

section
variable {b : Box} {x t : ℕ → ℝ}

theorem real_hom {i : ℕ} (hi : i < 5) (ht : t i < 1) :
    (b.hom i).real (zOf t) = b.den * b.pt x t i / (1 - t i) := by
  have h1 : (1 - t i) ≠ 0 := by linarith
  simp only [Box.hom, Ex.real, zOf, Box.pt, hi, ite_true]
  push_cast
  rw [Box.A_eq hi, Box.B_eq hi]
  field_simp
  ring

theorem real_one1 {i : ℕ} (ht : t i < 1) : (one1 i).real (zOf t) = 1 / (1 - t i) := by
  have h1 : (1 - t i) ≠ 0 := by linarith
  simp only [one1, Ex.real, zOf]
  push_cast
  field_simp
  ring

end

/-! ### The view -/

/-- The degrees of the view polynomials. -/
def Box.vdeg (b : Box) (i : ℕ) : ℕ :=
  if b.vc = 0 then (if i = 0 ∨ i = 1 then 1 else 0)
  else match b.jt with
    | 1 => if i = 0 ∨ i = 1 ∨ i = 4 then 1 else 0
    | _ => if i = 0 ∨ i = 1 then 1 else 0

theorem sideP_eq (k : ℕ) (u : ℝ) :
    Box.sideP k u = ((sideC k).1.1 : ℝ) + ((sideC k).1.2 : ℝ) * u := by
  rcases k with _ | _ | _ | k <;> simp [Box.sideP, sideC]

theorem sideQ_eq (k : ℕ) (u : ℝ) :
    Box.sideQ k u = ((sideC k).2.1 : ℝ) + ((sideC k).2.2 : ℝ) * u := by
  rcases k with _ | _ | _ | k <;> simp [Box.sideQ, sideC]

section
variable {b : Box} {x t : ℕ → ℝ}

theorem real_viewH (ht : ∀ i < 5, t i < 1) :
    let y := b.pt x t
    let PV := ∏ i ∈ range 5, (1 - t i) ^ b.vdeg i
    b.viewH.1.real (zOf t) * PV = (b.den : ℝ) ^ b.cornerE * (b.kR * b.pR y) ∧
    b.viewH.2.1.real (zOf t) * PV = (b.den : ℝ) ^ b.cornerE * (b.kR * b.qR y) ∧
    b.viewH.2.2.real (zOf t) * PV = (b.den : ℝ) ^ b.cornerE * b.kR := by
  intro y PV
  have a0 : (1 - t 0) ≠ 0 := by linarith [ht 0 (by norm_num)]
  have a1 : (1 - t 1) ≠ 0 := by linarith [ht 1 (by norm_num)]
  have a4 : (1 - t 4) ≠ 0 := by linarith [ht 4 (by norm_num)]
  have h0 := real_hom (b := b) (x := x) (i := 0) (by norm_num) (ht 0 (by norm_num))
  have h1 := real_hom (b := b) (x := x) (i := 1) (by norm_num) (ht 1 (by norm_num))
  have h4 := real_hom (b := b) (x := x) (i := 4) (by norm_num) (ht 4 (by norm_num))
  have o0 := real_one1 (ht 0 (by norm_num))
  have o1 := real_one1 (ht 1 (by norm_num))
  have o4 := real_one1 (ht 4 (by norm_num))
  by_cases hvc : b.vc = 0
  · simp only [PV, y, Box.viewH, Box.vdeg, Box.cornerE, Box.kR, Box.kappa, Box.pR, Box.qR, hvc,
      ite_true, Ex.real, h0, h1, o0, o1, prod_range_succ, prod_range_zero]
    refine ⟨?_, ?_, ?_⟩ <;> (simp; field_simp)
  · rcases hjt : b.jt with _ | _ | j
    · simp only [PV, y, Box.viewH, Box.vdeg, Box.cornerE, Box.kR, Box.kappa, Box.pR, Box.qR, Box.sR,
        hvc, hjt, ite_false, Ex.real, h0, h1, o0, o1, prod_range_succ, prod_range_zero, sideP_eq,
        sideQ_eq, edgeP]
      refine ⟨?_, ?_, ?_⟩ <;> (simp; field_simp)
    · simp only [PV, y, Box.viewH, Box.vdeg, Box.cornerE, Box.kR, Box.kappa, Box.pR, Box.qR, Box.sR,
        hvc, hjt, ite_false, Ex.real, h0, h1, h4, o0, o1, o4, prod_range_succ, prod_range_zero,
        sideP_eq, sideQ_eq, edgeP]
      refine ⟨?_, ?_, ?_⟩ <;> (simp; field_simp)
    · simp only [PV, y, Box.viewH, Box.vdeg, Box.cornerE, Box.kR, Box.kappa, Box.pR, Box.qR, Box.sR,
        hvc, hjt, ite_false, Ex.real, h0, h1, o0, o1, prod_range_succ, prod_range_zero, sideP_eq,
        sideQ_eq, edgeP]
      refine ⟨?_, ?_, ?_⟩ <;> (simp; field_simp)

end

/-! ### The lift -/

/-- The degrees of the lift polynomials. -/
def Box.ldeg (b : Box) (i : ℕ) : ℕ :=
  match b.jt with
  | 0 => if i = 2 ∨ i = 3 ∨ i = 4 then 1 else 0
  | 1 => if i = 0 ∨ i = 2 ∨ i = 3 then 1 else 0
  | _ => if i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 then 1 else 0

def Box.lexp (b : Box) : ℕ := match b.jt with | 0 => 2 | 1 => 2 | _ => 3

section
variable {b : Box} {x t : ℕ → ℝ}

theorem real_liftH (ht : ∀ i < 5, t i < 1) :
    let y := b.pt x t
    let PL := ∏ i ∈ range 5, (1 - t i) ^ b.ldeg i
    b.liftH.1.real (zOf t) * PL = (b.den : ℝ) ^ b.lexp ∧
    b.liftH.2.1.real (zOf t) * PL = (b.den : ℝ) ^ b.lexp * b.rR y 0 ∧
    b.liftH.2.2.1.real (zOf t) * PL = (b.den : ℝ) ^ b.lexp * b.rR y 1 ∧
    b.liftH.2.2.2.real (zOf t) * PL = (b.den : ℝ) ^ b.lexp * b.rR y 2 := by
  intro y PL
  have a0 : (1 - t 0) ≠ 0 := by linarith [ht 0 (by norm_num)]
  have a2 : (1 - t 2) ≠ 0 := by linarith [ht 2 (by norm_num)]
  have a3 : (1 - t 3) ≠ 0 := by linarith [ht 3 (by norm_num)]
  have a4 : (1 - t 4) ≠ 0 := by linarith [ht 4 (by norm_num)]
  have h0 := real_hom (b := b) (x := x) (i := 0) (by norm_num) (ht 0 (by norm_num))
  have h2 := real_hom (b := b) (x := x) (i := 2) (by norm_num) (ht 2 (by norm_num))
  have h3 := real_hom (b := b) (x := x) (i := 3) (by norm_num) (ht 3 (by norm_num))
  have h4 := real_hom (b := b) (x := x) (i := 4) (by norm_num) (ht 4 (by norm_num))
  have o0 := real_one1 (ht 0 (by norm_num))
  have o2 := real_one1 (ht 2 (by norm_num))
  have o3 := real_one1 (ht 3 (by norm_num))
  have o4 := real_one1 (ht 4 (by norm_num))
  have hs : (((if b.face % 2 = 0 then 1 else -1 : ℤ)) : ℝ) = Box.faceSgn b.face := by
    unfold Box.faceSgn; split <;> simp
  rcases hjt : b.jt with _ | _ | j <;> rcases hf : b.face / 2 with _ | _ | f <;>
    simp only [PL, y, Box.liftH, Box.ldeg, Box.lexp, Box.rR, Box.ρR, Box.cR, hjt, hf, Ex.real,
      h0, h2, h3, h4, o0, o2, o3, o4, prod_range_succ, prod_range_zero, Int.cast_mul, hs] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp; field_simp)

end

/-! ### The displacement -/

/-- The displacement as a function of the view `(κp, κq, κ)`, the lift `(1, r)` and the
constant vectors `α, β, α', β'` (see `gapE`). -/
def gform (pv qv kv lo r0 r1 r2 : ℝ) (α β α' β' : ℝ × ℝ × ℝ) : ℝ :=
  (lo ^ 2 - (r0 ^ 2 + r1 ^ 2 + r2 ^ 2)) * (-α.1 * pv - β.1 * qv + (α.2.1 + β.2.2) * kv) +
    2 * ((-(pv * r0) + kv * r1) * (α.1 * r0 + α.2.1 * r1 + α.2.2 * r2) +
      (-(qv * r0) + kv * r2) * (β.1 * r0 + β.2.1 * r1 + β.2.2 * r2)) +
    2 * lo * ((-(pv * (α.2.2 * r1 - α.2.1 * r2)) + kv * (α.1 * r2 - α.2.2 * r0)) +
      (-(qv * (β.2.2 * r1 - β.2.1 * r2)) + kv * (β.2.1 * r0 - β.1 * r1))) -
    (lo ^ 2 + (r0 ^ 2 + r1 ^ 2 + r2 ^ 2)) * (-α'.1 * pv - β'.1 * qv + (α'.2.1 + β'.2.2) * kv)

def castV (X : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ := (X.1, X.2.1, X.2.2)

theorem real_gapE (b : Box) (ts : List Term) (us : List ℕ) (z : ℕ → ℝ) :
    (gapE b ts us).real z =
      gform (b.viewH.1.real z) (b.viewH.2.1.real z) (b.viewH.2.2.real z) (b.liftH.1.real z)
        (b.liftH.2.1.real z) (b.liftH.2.2.1.real z) (b.liftH.2.2.2.real z)
        (castV (wsum (ts.map (·.w.1)) (ts.map fun t => vtx t.s)))
        (castV (wsum (ts.map (·.w.2)) (ts.map fun t => vtx t.s)))
        (castV (wsum (ts.map (·.w.1)) (us.map vtx)))
        (castV (wsum (ts.map (·.w.2)) (us.map vtx))) := by
  simp only [gapE, Ex.real, Ex.sub, dotE, dotC, gform, castV]
  push_cast
  ring

theorem deg_viewH (b : Box) (i : ℕ) :
    b.viewH.1.deg i = b.vdeg i ∧ b.viewH.2.1.deg i = b.vdeg i ∧ b.viewH.2.2.deg i = b.vdeg i := by
  by_cases hvc : b.vc = 0
  · simp only [Box.viewH, Box.vdeg, hvc, ite_true, Ex.deg, Box.hom, one1]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
  · rcases hjt : b.jt with _ | _ | j <;>
      simp only [Box.viewH, Box.vdeg, hvc, hjt, ite_false, Ex.deg, Box.hom, one1] <;>
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

theorem deg_liftH (b : Box) (i : ℕ) :
    b.liftH.1.deg i = b.ldeg i ∧ b.liftH.2.1.deg i = b.ldeg i ∧
      b.liftH.2.2.1.deg i = b.ldeg i ∧ b.liftH.2.2.2.deg i = b.ldeg i := by
  rcases hjt : b.jt with _ | _ | j <;> rcases hf : b.face / 2 with _ | _ | f <;>
    simp only [Box.liftH, Box.ldeg, hjt, hf, Ex.deg, Box.hom, one1] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

theorem deg_gapE (b : Box) (ts : List Term) (us : List ℕ) (i : ℕ) :
    (gapE b ts us).deg i = b.vdeg i + 2 * b.ldeg i := by
  obtain ⟨v1, v2, v3⟩ := deg_viewH b i
  obtain ⟨l0, l1, l2, l3⟩ := deg_liftH b i
  simp only [gapE, Ex.deg, Ex.sub, dotE, dotC, v1, v2, v3, l0, l1, l2, l3]
  omega

/-! ### The displacement form as a sum over the terms -/

theorem gform_split (pv qv kv lo r0 r1 r2 : ℝ) (α β α' β' : ℝ × ℝ × ℝ) :
    gform pv qv kv lo r0 r1 r2 α β α' β' =
      gform pv qv kv lo r0 r1 r2 α β 0 0 + gform pv qv kv lo r0 r1 r2 0 0 α' β' := by
  simp only [gform, Prod.fst_zero, Prod.snd_zero]; ring

theorem wsum_cons (w : ℤ) (ws : List ℤ) (X : ℤ × ℤ × ℤ) (Xs : List (ℤ × ℤ × ℤ)) :
    wsum (w :: ws) (X :: Xs) = (w * X.1 + (wsum ws Xs).1, w * X.2.1 + (wsum ws Xs).2.1,
      w * X.2.2 + (wsum ws Xs).2.2) := rfl

section
variable {b : Box} {y : ℕ → ℝ}

/-- The inner part: `Σ W·(N S)`. -/
theorem gform_inner (ts : List Term) :
    gform (b.kR * b.pR y) (b.kR * b.qR y) b.kR 1 (b.rR y 0) (b.rR y 1) (b.rR y 2)
        (castV (wsum (ts.map (·.w.1)) (ts.map fun t => vtx t.s)))
        (castV (wsum (ts.map (·.w.2)) (ts.map fun t => vtx t.s))) 0 0 =
      40 * b.kR * (ts.map (termR b y)).sum := by
  induction ts with
  | nil => simp [gform, castV, wsum]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, wsum_cons, mul_add, ← ih]
    obtain ⟨h0, h1, h2⟩ := vtx_cast t.s
    simp only [gform, castV, termR, wsR, quadR, linR, Wvec, dot3, Box.rR, Prod.fst_zero,
      Prod.snd_zero, Int.cast_add, Int.cast_mul, h0, h1, h2]
    simp
    ring

/-- The outer part: `-D Σ W·T`. -/
theorem gform_outer (ts : List Term) (us : List ℕ) :
    gform (b.kR * b.pR y) (b.kR * b.qR y) b.kR 1 (b.rR y 0) (b.rR y 1) (b.rR y 2) 0 0
        (castV (wsum (ts.map (·.w.1)) (us.map vtx)))
        (castV (wsum (ts.map (·.w.2)) (us.map vtx))) =
      -(40 * b.kR * ((1 + b.ρR y ^ 2 * (b.cR y 0 ^ 2 + b.cR y 1 ^ 2 + b.cR y 2 ^ 2)) *
        ((ts.zip us).map (wtR b y)).sum)) := by
  induction ts generalizing us with
  | nil => simp [gform, castV, wsum]
  | cons t ts ih =>
    rcases us with _ | ⟨u, us⟩
    · simp [gform, castV, wsum]
    · have ih' := ih us
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, wsum_cons]
      obtain ⟨h0, h1, h2⟩ := vtx_cast u
      have e : ∀ A : ℝ, -(40 * b.kR * ((1 + b.ρR y ^ 2 * (b.cR y 0 ^ 2 + b.cR y 1 ^ 2 +
          b.cR y 2 ^ 2)) * (wtR b y (t, u) + A))) =
          -(40 * b.kR * ((1 + b.ρR y ^ 2 * (b.cR y 0 ^ 2 + b.cR y 1 ^ 2 + b.cR y 2 ^ 2)) *
            wtR b y (t, u))) + -(40 * b.kR * ((1 + b.ρR y ^ 2 * (b.cR y 0 ^ 2 + b.cR y 1 ^ 2 +
              b.cR y 2 ^ 2)) * A)) := fun A => by ring
      rw [e, ← ih']
      simp only [gform, castV, wtR, Wvec, dot3, Box.rR, Prod.fst_zero, Prod.snd_zero,
        Int.cast_add, Int.cast_mul, h0, h1, h2]
      simp
      ring

end

/-! ### Continuity of the chart maps in the box coordinates -/

section
variable (b : Box) (x : ℕ → ℝ)

theorem continuous_pt (i : ℕ) : Continuous fun t : ℕ → ℝ => b.pt x t i := by
  unfold Box.pt
  split
  · fun_prop
  · fun_prop

theorem continuous_sR : Continuous fun t : ℕ → ℝ => b.sR (b.pt x t) := by
  have := continuous_pt b x
  unfold Box.sR
  split <;> fun_prop

theorem continuous_ρR : Continuous fun t : ℕ → ℝ => b.ρR (b.pt x t) := by
  have := continuous_pt b x
  unfold Box.ρR
  split <;> fun_prop

theorem continuous_pR : Continuous fun t : ℕ → ℝ => b.pR (b.pt x t) := by
  have h := continuous_pt b x
  have hs := continuous_sR b x
  unfold Box.pR Box.sideP
  split
  · fun_prop
  · split <;> fun_prop

theorem continuous_qR : Continuous fun t : ℕ → ℝ => b.qR (b.pt x t) := by
  have h := continuous_pt b x
  have hs := continuous_sR b x
  unfold Box.qR Box.sideQ
  split
  · fun_prop
  · split <;> fun_prop

theorem continuous_rR (k : Fin 3) : Continuous fun t : ℕ → ℝ => b.rR (b.pt x t) k := by
  have h := continuous_pt b x
  have hρ := continuous_ρR b x
  unfold Box.rR Box.cR
  rcases b.face / 2 with _ | _ | f <;> fin_cases k <;> simp <;> fun_prop

end

/-! ### The certificate leaf -/

theorem gap_nonneg {b : Box} {ts : List Term} {us : List ℕ}
    (hok : (gapE b ts us).nonneg = true) {x : ℕ → ℝ} (hx : b.InBox x) :
    0 ≤ (ts.map (termR b x)).sum -
      (1 + b.ρR x ^ 2 * (b.cR x 0 ^ 2 + b.cR x 1 ^ 2 + b.cR x 2 ^ 2)) *
        ((ts.zip us).map (wtR b x)).sum := by
  set α := castV (wsum (ts.map (·.w.1)) (ts.map fun t => vtx t.s))
  set β := castV (wsum (ts.map (·.w.2)) (ts.map fun t => vtx t.s))
  set α' := castV (wsum (ts.map (·.w.1)) (us.map vtx))
  set β' := castV (wsum (ts.map (·.w.2)) (us.map vtx))
  let G : (ℕ → ℝ) → ℝ := fun y =>
    gform (b.kR * b.pR y) (b.kR * b.qR y) b.kR 1 (b.rR y 0) (b.rR y 1) (b.rR y 2) α β α' β'
  let F : (ℕ → ℝ) → ℝ := fun t => (b.den : ℝ) ^ (b.cornerE + 2 * b.lexp) * G (b.pt x t)
  have hF : Continuous F := by
    have hp := continuous_pR b x
    have hq := continuous_qR b x
    have h0 := continuous_rR b x 0
    have h1 := continuous_rR b x 1
    have h2 := continuous_rR b x 2
    simp only [F, G, gform]
    fun_prop
  have hint : ∀ t : ℕ → ℝ, (∀ i < 5, 0 ≤ t i ∧ t i < 1) →
      F t = (∏ i ∈ range 5, (1 - t i) ^ (gapE b ts us).deg i) *
        (gapE b ts us).real (fun i => t i / (1 - t i)) := by
    intro t ht
    have ht' : ∀ i < 5, t i < 1 := fun i hi => (ht i hi).2
    obtain ⟨v1, v2, v3⟩ := real_viewH (b := b) (x := x) ht'
    obtain ⟨l0, l1, l2, l3⟩ := real_liftH (b := b) (x := x) ht'
    have hprod : (∏ i ∈ range 5, (1 - t i) ^ (gapE b ts us).deg i) =
        (∏ i ∈ range 5, (1 - t i) ^ b.vdeg i) * (∏ i ∈ range 5, (1 - t i) ^ b.ldeg i) ^ 2 := by
      rw [← prod_pow, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [deg_gapE, pow_add, pow_mul']
    have hz : (fun i => t i / (1 - t i)) = zOf t := rfl
    rw [hprod, hz, real_gapE]
    simp only [F, G]
    set PV := ∏ i ∈ range 5, (1 - t i) ^ b.vdeg i
    set PL := ∏ i ∈ range 5, (1 - t i) ^ b.ldeg i
    have key : ∀ pv qv kv lo r0 r1 r2 : ℝ, PV * PL ^ 2 * gform pv qv kv lo r0 r1 r2 α β α' β' =
        gform (pv * PV) (qv * PV) (kv * PV) (lo * PL) (r0 * PL) (r1 * PL) (r2 * PL) α β α' β' := by
      intro pv qv kv lo r0 r1 r2; simp only [gform]; ring
    rw [key, v1, v2, v3, l0, l1, l2, l3]
    simp only [gform]
    ring
  have h := Ex.nonneg_sound hok F hF hint (b.unit x) (fun i hi => Box.unit_mem hx i hi)
  simp only [F, G, Box.pt_unit hx] at h
  rw [gform_split, gform_inner, gform_outer] at h
  have hκ : (0 : ℝ) < b.kR := by unfold Box.kR Box.kappa; split <;> norm_num
  have hd : (0 : ℝ) < b.den := by exact_mod_cast Box.den_pos b
  have h' := (mul_nonneg_iff_of_pos_left (pow_pos hd _)).mp h
  nlinarith

open CayleyAtlas in
theorem certOKH_sound {b : Box} {ts : List Term} (hok : certOKH b ts = true) {x : ℕ → ℝ}
    (hx : b.InBox x) : b.Good x := by
  intro P hP hred offset
  simp only [certOKH, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, List.any_eq_true,
    List.contains_iff_mem, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hne, hw0⟩, -⟩, hs1⟩, hs2⟩, hidx⟩, hdomi⟩, hdisp⟩ := hok
  have hm : 0 < ts.length := List.length_pos_iff.mpr hne
  let tm : Fin ts.length → Term := fun i => ts[i]
  have tm_mem : ∀ i, tm i ∈ ts := fun i => List.getElem_mem _
  let W : Fin ts.length → ℝ³ := fun i => Wvec (tm i).w (b.pR x) (b.qR x)
  let S : Fin ts.length → Fin 8 := fun i => ⟨(tm i).s, (hidx _ (tm_mem i)).1.1⟩
  have hT : ∀ i, ∃ u : Fin 8, (u : ℕ) ∈ (tm i).ts ∧ ∀ u' : Fin 8, (u' : ℕ) ∈ (tm i).ts →
      dot3 (W i) (exactVertex u') ≤ dot3 (W i) (exactVertex u) := by
    intro i
    let F : Finset (Fin 8) := Finset.univ.filter (fun u => (u : ℕ) ∈ (tm i).ts)
    have hF : F.Nonempty := by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hidx _ (tm_mem i)).2
      exact ⟨⟨a, (hidx _ (tm_mem i)).1.2 a ha⟩, by simp [F, ha]⟩
    obtain ⟨u, hu, hmax⟩ := F.exists_max_image (fun u => dot3 (W i) (exactVertex u)) hF
    exact ⟨u, by simpa [F] using hu, fun u' hu' => hmax u' (by simp [F, hu'])⟩
  choose T hTmem hTmax using hT
  have hsumR : ∀ f : ℤ × ℤ → ℤ, List.foldl (fun a t => a + f t.w) 0 ts = 0 →
      ∑ i, ((f (tm i).w : ℤ) : ℝ) = 0 := by
    intro f hf
    rw [foldl_add_eq (fun t : Term => f t.w), zero_add] at hf
    have h := Fin.sum_univ_fun_getElem ts (fun t : Term => ((f t.w : ℤ) : ℝ))
    calc _ = (ts.map (fun t : Term => ((f t.w : ℤ) : ℝ))).sum := h
      _ = 0 := by
        rw [show ts.map (fun t : Term => ((f t.w : ℤ) : ℝ)) =
          (ts.map fun t : Term => f t.w).map (fun q : ℤ => (q : ℝ)) by simp [List.map_map],
          ← Int.cast_list_sum, hf, Int.cast_zero]
  apply not_rupertPose_of_fixed P offset W S T hm
  · intro i; exact viewDot_Wvec hP _
  · intro i; exact Wvec_ne (hw0 _ (tm_mem i)) _ _
  · have h1 := hsumR (·.1) hs1
    have h2 := hsumR (·.2) hs2
    ext j
    fin_cases j <;> simp [W, Wvec, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, h2]
  · intro i k
    by_cases hk : (k : ℕ) ∈ (tm i).ts
    · exact hTmax i k hk
    · obtain ⟨u, hu, hdc⟩ := (hdomi (tm i) (tm_mem i) k k.isLt).resolve_left hk
      have hu8 : u < 8 := (hidx _ (tm_mem i)).1.2 u hu
      have h := domCorners_sound hdc hx
      rw [vecR_vsub, dot3_sub_right, vecR_vtx' u, vecR_vtx' k, dot3_smul_right,
        dot3_smul_right, show (u : ℕ) = ((⟨u, hu8⟩ : Fin 8) : ℕ) from rfl, V_eq, V_eq] at h
      have := hTmax i ⟨u, hu8⟩ hu
      change dot3 (W i) (exactVertex k) ≤ _
      simp only [W] at this ⊢
      linarith
  · obtain ⟨-, -, -, hPx, hPy, hPz⟩ := hP
    let c : List ℕ := List.ofFn (fun i => (T i : ℕ))
    have hc : c ∈ choices (ts.map (·.ts)) := by
      apply mem_choices _ c (by simp [c])
      intro i h1 h2
      simpa [c, tm] using hTmem ⟨i, by simpa [c] using h1⟩
    have h1 := gap_nonneg (hdisp c hc) hx
    set D := 1 + b.ρR x ^ 2 * (b.cR x 0 ^ 2 + b.cR x 1 ^ 2 + b.cR x 2 ^ 2) with hDdef
    have hD : 0 < D := by positivity
    have hdenom : cayleyDenom (b.ρR x * b.cR x 0) (b.ρR x * b.cR x 1) (b.ρR x * b.cR x 2) = D := by
      simp only [cayleyDenom, hDdef]; ring
    -- each term
    have hterm : ∀ i, termR b x (tm i) =
        D * dot3 (W i) ((cayleyMatrix P.x P.y P.z).toEuclideanLin (exactVertex (S i))) := by
      intro i
      rw [hPx, hPy, hPz]
      simp only [Box.rR]
      have := denom_dot_cayley (b.ρR x) (b.cR x) (W i) (exactVertex (S i))
      rw [hdenom] at this
      rw [this, termR, wsR, quadR, linR, show V (tm i).s = exactVertex (S i) from V_eq (S i)]
      simp only [W]; ring
    have hz : ((ts.zip c).map (wtR b x)).sum = ∑ i, dot3 (W i) (exactVertex (T i)) := by
      rw [zip_ofFn_sum ts (fun i => (T i : ℕ))]
      apply Finset.sum_congr rfl; intro i _
      simp only [wtR, V_eq]; rfl
    have ht : (ts.map (termR b x)).sum = ∑ i, termR b x (tm i) :=
      (Fin.sum_univ_fun_getElem ts (termR b x)).symm
    rw [hz, ht, Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, ← mul_sub,
      ← Finset.sum_sub_distrib] at h1
    have h2 : 0 ≤ D * ∑ i, dot3 (W i)
        ((cayleyMatrix P.x P.y P.z).toEuclideanLin (exactVertex (S i)) - exactVertex (T i)) := by
      simpa only [dot3_sub_right] using h1
    exact (mul_nonneg_iff_of_pos_left hD).mp h2

end Noperts.Triakis.FD
