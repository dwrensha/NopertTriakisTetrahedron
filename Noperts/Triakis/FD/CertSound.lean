module

public import Noperts.Triakis.FD.Chart

@[expose] public section

/-!
# Soundness of the certificate leaves

`certOK_sound`: if `certOK b ts` holds, no reduced atlas pose with chart coordinates in `b` is
Rupert.
-/

namespace Noperts.Triakis.FD

open DP
open CayleyAtlas

/-- An atlas pose with view `∝ (1, p, q)` and Cayley vector `r`. -/
def Matches (P : AtlasPose ℝ) (p q : ℝ) (r : Fin 3 → ℝ) : Prop :=
  0 < P.view 0 ∧ P.view 1 = p * P.view 0 ∧ P.view 2 = q * P.view 0 ∧
    P.x = r 0 ∧ P.y = r 1 ∧ P.z = r 2

/-- No reduced pose with this data is Rupert. -/
def GoodAt (p q : ℝ) (r : Fin 3 → ℝ) : Prop :=
  ∀ P : AtlasPose ℝ, Matches P p q r → P.Reduced → ∀ offset : ℝ²,
    ¬ RupertPose (P.matrixPoseWithOffset 0 offset) exactPolyhedron.hull

def Box.Good (b : Box) (x : ℕ → ℝ) : Prop := GoodAt (b.pR x) (b.qR x) (b.rR x)

theorem goodAt_of_zero {p q : ℝ} {r : Fin 3 → ℝ} (h : ∀ k, r k = 0) : GoodAt p q r := by
  intro P hP _ offset
  obtain ⟨-, -, -, hx, hy, hz⟩ := hP
  exact CornerHandoff.not_rupert_of_cayley_zero (by rw [hx, h]) (by rw [hy, h]) (by rw [hz, h])
    offset

/-! ### Vectors -/

noncomputable def vecR (v : ℤ × ℤ × ℤ) : ℝ³ := WithLp.toLp 2 ![(v.1 : ℝ), v.2.1, v.2.2]

theorem vecR_vtx (k : Fin 8) : vecR (vtx k) = (40 : ℝ) • exactVertex k := by
  ext j
  fin_cases k <;> fin_cases j <;>
    simp [vecR, vtx, exactVertex, rationalVertex, toR3] <;> norm_num

theorem vecR_vsub (a c : ℤ × ℤ × ℤ) : vecR (vsub a c) = vecR a - vecR c := by
  ext j; fin_cases j <;> simp [vecR, vsub]

noncomputable def Wvec (w : ℤ × ℤ) (p q : ℝ) : ℝ³ :=
  WithLp.toLp 2 ![-(w.1 : ℝ) * p - (w.2 : ℝ) * q, w.1, w.2]

theorem viewDot_Wvec {P : AtlasPose ℝ} {p q : ℝ} {r : Fin 3 → ℝ} (h : Matches P p q r)
    (w : ℤ × ℤ) : viewDot P (Wvec w p q) = 0 := by
  obtain ⟨-, h1, h2, -⟩ := h
  simp only [viewDot, Wvec, h1, h2]
  simp; ring

theorem Wvec_ne {w : ℤ × ℤ} (hw : w ≠ (0, 0)) (p q : ℝ) : Wvec w p q ≠ 0 := by
  intro h
  apply hw
  have h1 := congrArg (fun v : ℝ³ => v 1) h
  have h2 := congrArg (fun v : ℝ³ => v 2) h
  simp [Wvec] at h1 h2
  exact Prod.ext h1 h2

theorem dot3_smul_right (a b : ℝ³) (k : ℝ) : dot3 a (k • b) = k * dot3 a b := by
  simp [dot3]; ring

theorem dot3_sub_right (a b c : ℝ³) : dot3 a (b - c) = dot3 a b - dot3 a c := by
  simp [dot3]; ring

/-! ### The Cayley numerator applied to a vector -/

/-- `D · W·(Cay(ρc) S) = (1 - ρ²|c|²) W·S + 2ρ² (W·c)(c·S) + 2ρ W·(c × S)`. -/
theorem denom_dot_cayley (ρ : ℝ) (c : Fin 3 → ℝ) (W S : ℝ³) :
    cayleyDenom (ρ * c 0) (ρ * c 1) (ρ * c 2) *
        dot3 W ((cayleyMatrix (ρ * c 0) (ρ * c 1) (ρ * c 2)).toEuclideanLin S) =
      (1 - ρ ^ 2 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)) * dot3 W S +
        2 * ρ ^ 2 * (W 0 * c 0 + W 1 * c 1 + W 2 * c 2) * (c 0 * S 0 + c 1 * S 1 + c 2 * S 2) +
        2 * ρ * (W 0 * (c 1 * S 2 - c 2 * S 1) + W 1 * (c 2 * S 0 - c 0 * S 2) +
          W 2 * (c 0 * S 1 - c 1 * S 0)) := by
  have hD := cayleyDenom_pos (ρ * c 0) (ρ * c 1) (ρ * c 2)
  simp only [dot3, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    cayleyMatrix, cayleyDenom, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const, WithLp.ofLp_toLp]
  simp only [cayleyDenom] at hD
  field_simp
  ring

/-! ### Evaluation of the certificate polynomials -/

section

variable {b : Box} {x : ℕ → ℝ}

/-- The real face vector, Cayley vector and directions of a point. -/
theorem eval_wp (hx : b.InBox x) (w : ℤ × ℤ) :
    evalD b.den ((CGeo.of b).wp w) (b.unit x) = b.kR * Wvec w (b.pR x) (b.qR x) 0 := by
  obtain ⟨-, -, hp, hq, -⟩ := eval_cgeo hx
  have hd := Box.den_pos b
  simp only [CGeo.wp, CGeo.add, CGeo.of_den, evalD_dadd hd, evalD_dsmul, hp, hq, Wvec]
  simp; ring

theorem eval_wdotC (hx : b.InBox x) (w : ℤ × ℤ) (X : ℤ × ℤ × ℤ) :
    evalD b.den ((CGeo.of b).wdotC w X) (b.unit x) =
      b.kR * dot3 (Wvec w (b.pR x) (b.qR x)) (vecR X) := by
  have hd := Box.den_pos b
  obtain ⟨-, hk, -⟩ := eval_cgeo hx
  simp only [CGeo.wdotC, CGeo.add, CGeo.of_den, CGeo.of_kappa, evalD_dadd hd, evalD_dsmul, evalD_dconst, eval_wp hx, hk]
  simp [dot3, vecR, Wvec, Box.kR]; ring

theorem eval_wdotP (hx : b.InBox x) (w : ℤ × ℤ) (v : Dy × Dy × Dy) :
    evalD b.den ((CGeo.of b).wdotP w v) (b.unit x) =
      b.kR * (Wvec w (b.pR x) (b.qR x) 0 * evalD b.den v.1 (b.unit x) +
        w.1 * evalD b.den v.2.1 (b.unit x) + w.2 * evalD b.den v.2.2 (b.unit x)) := by
  have hd := Box.den_pos b
  obtain ⟨-, hk, -⟩ := eval_cgeo hx
  simp only [CGeo.wdotP, CGeo.add, CGeo.of_den, CGeo.of_kappa, evalD_dadd hd, evalD_dmul, evalD_dsmul, eval_wp hx, hk,
    Box.kR]
  push_cast; ring

theorem eval_sum (hx : b.InBox x) (l : List Dy) :
    evalD b.den ((CGeo.of b).sum l) (b.unit x) = (l.map (evalD b.den · (b.unit x))).sum := by
  have hd := Box.den_pos b
  induction l with
  | nil => simp [CGeo.sum]
  | cons a l ih =>
    show evalD b.den ((CGeo.of b).add a ((CGeo.of b).sum l)) (b.unit x) = _
    rw [CGeo.add, CGeo.of_den, evalD_dadd hd, ih, List.map_cons, List.sum_cons]

/-- The vertices, unscaled. -/
noncomputable def V (i : ℕ) : ℝ³ := (1 / 40 : ℝ) • vecR (vtx i)

theorem V_eq (k : Fin 8) : V k = exactVertex k := by
  simp only [V, vecR_vtx, smul_smul]; norm_num

theorem vecR_vtx' (i : ℕ) : vecR (vtx i) = (40 : ℝ) • V i := by
  simp only [V, smul_smul]; norm_num

/-- The parts of one term, over `40 κ`: `W·S`, `(W·c)(c·S)`, `W·(c × S)`, and `W·T`. -/
noncomputable def wsR (b : Box) (x : ℕ → ℝ) (t : Term) : ℝ :=
  dot3 (Wvec t.w (b.pR x) (b.qR x)) (V t.s)

noncomputable def quadR (b : Box) (x : ℕ → ℝ) (t : Term) : ℝ :=
  let W := Wvec t.w (b.pR x) (b.qR x)
  let c := b.cR x
  (W 0 * c 0 + W 1 * c 1 + W 2 * c 2) * (c 0 * V t.s 0 + c 1 * V t.s 1 + c 2 * V t.s 2)

noncomputable def linR (b : Box) (x : ℕ → ℝ) (t : Term) : ℝ :=
  let W := Wvec t.w (b.pR x) (b.qR x)
  let c := b.cR x
  W 0 * (c 1 * V t.s 2 - c 2 * V t.s 1) + W 1 * (c 2 * V t.s 0 - c 0 * V t.s 2) +
    W 2 * (c 0 * V t.s 1 - c 1 * V t.s 0)

noncomputable def wtR (b : Box) (x : ℕ → ℝ) (y : Term × ℕ) : ℝ :=
  dot3 (Wvec y.1.w (b.pR x) (b.qR x)) (V y.2)

/-- `W·(N S)` for one term, over `40 κ`. -/
noncomputable def termR (b : Box) (x : ℕ → ℝ) (t : Term) : ℝ :=
  (1 - b.ρR x ^ 2 * (b.cR x 0 ^ 2 + b.cR x 1 ^ 2 + b.cR x 2 ^ 2)) * wsR b x t +
    2 * b.ρR x ^ 2 * quadR b x t + 2 * b.ρR x * linR b x t

theorem vtx_cast (i : ℕ) : ((vtx i).1 : ℝ) = 40 * V i 0 ∧ ((vtx i).2.1 : ℝ) = 40 * V i 1 ∧
    ((vtx i).2.2 : ℝ) = 40 * V i 2 := by
  simp [V, vecR]

theorem eval_termWS (hx : b.InBox x) (t : Term) :
    evalD b.den ((CGeo.of b).termWS t) (b.unit x) = 40 * b.kR * wsR b x t := by
  rw [CGeo.termWS, eval_wdotC hx, vecR_vtx', dot3_smul_right, wsR]; ring

theorem eval_wdotC_V (hx : b.InBox x) (y : Term × ℕ) :
    evalD b.den ((CGeo.of b).wdotC y.1.w (vtx y.2)) (b.unit x) = 40 * b.kR * wtR b x y := by
  rw [eval_wdotC hx, vecR_vtx', dot3_smul_right, wtR]; ring

theorem eval_cdot (hx : b.InBox x) (i : ℕ) :
    evalD b.den ((CGeo.of b).cdot (vtx i)) (b.unit x) =
      40 * (b.cR x 0 * V i 0 + b.cR x 1 * V i 1 + b.cR x 2 * V i 2) := by
  obtain ⟨-, -, -, -, hc0, hc1, hc2, -⟩ := eval_cgeo hx
  have hd := Box.den_pos b
  obtain ⟨h0, h1, h2⟩ := vtx_cast i
  simp only [CGeo.cdot, CGeo.lin3, CGeo.add, CGeo.of_den, evalD_dadd hd, evalD_dsmul, hc0, hc1,
    hc2, h0, h1, h2]
  ring

theorem eval_termQuad (hx : b.InBox x) (t : Term) :
    evalD b.den ((CGeo.of b).termQuad t) (b.unit x) = 40 * b.kR * quadR b x t := by
  obtain ⟨-, -, -, -, hc0, hc1, hc2, -⟩ := eval_cgeo hx
  rw [CGeo.termQuad, evalD_dmul, eval_wdotP hx, eval_cdot hx, hc0, hc1, hc2, quadR]
  simp [Wvec]; ring

theorem eval_termLin (hx : b.InBox x) (t : Term) :
    evalD b.den ((CGeo.of b).termLin t) (b.unit x) = 40 * b.kR * linR b x t := by
  obtain ⟨-, -, -, -, hc0, hc1, hc2, -⟩ := eval_cgeo hx
  have hd := Box.den_pos b
  obtain ⟨h0, h1, h2⟩ := vtx_cast t.s
  rw [CGeo.termLin, eval_wdotP hx]
  simp only [CGeo.ccross, CGeo.add, CGeo.of_den, evalD_dadd hd, evalD_dsmul, Int.cast_neg, hc0,
    hc1, hc2, h0, h1, h2, linR]
  simp [Wvec]; ring

theorem sum_termR (ts : List Term) :
    (ts.map (termR b x)).sum =
      (1 - b.ρR x ^ 2 * (b.cR x 0 ^ 2 + b.cR x 1 ^ 2 + b.cR x 2 ^ 2)) * (ts.map (wsR b x)).sum +
        2 * b.ρR x ^ 2 * (ts.map (quadR b x)).sum + 2 * b.ρR x * (ts.map (linR b x)).sum := by
  show (ts.map fun t => termR b x t).sum = _
  simp only [termR, List.sum_map_add, List.sum_map_mul_left]

theorem eval_disp (hx : b.InBox x) (ts : List Term) (us : List ℕ) :
    evalD b.den ((CGeo.of b).disp ts us) (b.unit x) =
      40 * b.kR * ((ts.map (termR b x)).sum -
        (1 + b.ρR x ^ 2 * (b.cR x 0 ^ 2 + b.cR x 1 ^ 2 + b.cR x 2 ^ 2)) *
        ((ts.zip us).map (wtR b x)).sum) := by
  have hd := Box.den_pos b
  obtain ⟨-, -, -, -, -, -, -, hρ, hρ2, hρ2cc⟩ := eval_cgeo hx
  simp only [CGeo.disp, CGeo.add, CGeo.of_den, evalD_dadd hd, evalD_dsmul, evalD_dmul,
    eval_sum hx, List.map_map, Function.comp_def, eval_termWS hx, eval_wdotC_V hx,
    eval_termQuad hx, eval_termLin hx, hρ, hρ2, hρ2cc, List.sum_map_mul_left, sum_termR]
  push_cast
  ring

end

/-! ### Domination at the corners -/

theorem affine_nonneg {α β l h a : ℝ} (hl : l ≤ a) (ha : a ≤ h) (h1 : 0 ≤ α + β * l)
    (h2 : 0 ≤ α + β * h) : 0 ≤ α + β * a := by
  rcases (le_trans hl ha).lt_or_eq with hlt | heq
  · have key : (h - l) * (α + β * a) = (h - a) * (α + β * l) + (a - l) * (α + β * h) := by ring
    have : 0 ≤ (h - l) * (α + β * a) := by
      rw [key]; exact add_nonneg (mul_nonneg (by linarith) h1) (mul_nonneg (by linarith) h2)
    exact (mul_nonneg_iff_of_pos_left (by linarith)).mp this
  · have : a = l := le_antisymm (heq ▸ ha) hl
    rw [this]; exact h1

/-- A multilinear function of three variables. -/
def ml3 (P : Fin 8 → ℝ) (a b c : ℝ) : ℝ :=
  P 0 + P 1 * a + P 2 * b + P 3 * c + P 4 * a * b + P 5 * a * c + P 6 * b * c + P 7 * a * b * c

theorem ml3_nonneg (P : Fin 8 → ℝ) {la ha lb hb lc hc a b c : ℝ}
    (h : ∀ ua ub uc : Bool, 0 ≤ ml3 P (if ua then ha else la) (if ub then hb else lb)
      (if uc then hc else lc))
    (ha1 : la ≤ a) (ha2 : a ≤ ha) (hb1 : lb ≤ b) (hb2 : b ≤ hb) (hc1 : lc ≤ c) (hc2 : c ≤ hc) :
    0 ≤ ml3 P a b c := by
  have ec : ∀ a b c, ml3 P a b c = (P 0 + P 1 * a + P 2 * b + P 4 * a * b) +
      (P 3 + P 5 * a + P 6 * b + P 7 * a * b) * c := by intros; simp only [ml3]; ring
  have eb : ∀ a b c, ml3 P a b c = (P 0 + P 1 * a + P 3 * c + P 5 * a * c) +
      (P 2 + P 4 * a + P 6 * c + P 7 * a * c) * b := by intros; simp only [ml3]; ring
  have ea : ∀ a b c, ml3 P a b c = (P 0 + P 2 * b + P 3 * c + P 6 * b * c) +
      (P 1 + P 4 * b + P 5 * c + P 7 * b * c) * a := by intros; simp only [ml3]; ring
  -- in `c`, then `b`, then `a`
  have hC : ∀ ua ub : Bool, 0 ≤ ml3 P (if ua then ha else la) (if ub then hb else lb) c := by
    intro ua ub
    rw [ec]
    have h1 := h ua ub false; have h2 := h ua ub true
    rw [ec] at h1 h2
    exact affine_nonneg hc1 hc2 (by simpa using h1) (by simpa using h2)
  have hB : ∀ ua : Bool, 0 ≤ ml3 P (if ua then ha else la) b c := by
    intro ua
    rw [eb]
    have h1 := hC ua false; have h2 := hC ua true
    rw [eb] at h1 h2
    exact affine_nonneg hb1 hb2 (by simpa using h1) (by simpa using h2)
  rw [ea]
  have h1 := hB false; have h2 := hB true
  rw [ea] at h1 h2
  exact affine_nonneg ha1 ha2 (by simpa using h1) (by simpa using h2)

/-- The chart maps at `x₀ = a, x₁ = u, x₄ = c`. -/
noncomputable def pAt (b : Box) (a u c : ℝ) : ℝ := b.pR (fun i => match i with
  | 0 => a | 1 => u | _ => c)
noncomputable def qAt (b : Box) (a u c : ℝ) : ℝ := b.qR (fun i => match i with
  | 0 => a | 1 => u | _ => c)

theorem pR_eq_pAt (b : Box) (x : ℕ → ℝ) : b.pR x = pAt b (x 0) (x 1) (x 4) := by
  simp only [pAt, Box.pR, Box.sR]
theorem qR_eq_qAt (b : Box) (x : ℕ → ℝ) : b.qR x = qAt b (x 0) (x 1) (x 4) := by
  simp only [qAt, Box.qR, Box.sR]

/-- `W·X` is multilinear in `x₀, x₁, x₄`. -/
theorem dom_ml3 (b : Box) (w : ℤ × ℤ) (X : ℤ × ℤ × ℤ) :
    ∃ P : Fin 8 → ℝ, ∀ a u c,
      dot3 (Wvec w (pAt b a u c) (qAt b a u c)) (vecR X) = ml3 P a u c := by
  have base : ∀ p q : ℝ, dot3 (Wvec w p q) (vecR X) =
      (X.1 : ℝ) * (-(w.1 : ℝ) * p - w.2 * q) + (w.1 * X.2.1 + w.2 * X.2.2) := by
    intro p q; simp [dot3, Wvec, vecR]; ring
  simp only [base, pAt, qAt, Box.pR, Box.qR, Box.sR]
  by_cases hvc : b.vc = 0
  · refine ⟨![(w.1 * X.2.1 + w.2 * X.2.2 : ℝ), -(X.1 * w.1), -(X.1 * w.2), 0, 0, 0, 0, 0], ?_⟩
    intro a u c; simp [hvc, ml3]; ring
  · simp only [hvc, ite_false]
    have e : ((edgeP : ℚ) : ℝ) = 9 / 31 := by norm_num [edgeP]
    -- `w₀ σp + w₁ σq = α + β u`
    obtain ⟨α, β, hαβ⟩ : ∃ α β : ℝ, ∀ u, (w.1 : ℝ) * Box.sideP (b.vc - 1) u +
        w.2 * Box.sideQ (b.vc - 1) u = α + β * u := by
      rcases b.vc - 1 with _ | _ | _ | k
      · exact ⟨w.1, w.2, fun u => by simp [Box.sideP, Box.sideQ]⟩
      · exact ⟨-w.1, w.2, fun u => by simp [Box.sideP, Box.sideQ]; try ring⟩
      · exact ⟨w.2, w.1, fun u => by simp [Box.sideP, Box.sideQ]; try ring⟩
      · exact ⟨-w.2, w.1, fun u => by simp [Box.sideP, Box.sideQ]; try ring⟩
    have C0 : ℝ := 0
    rcases hj : b.jt with _ | _ | j
    · refine ⟨![(X.1 : ℝ) * (-(w.1 : ℝ) - w.2) * (9 / 31) + (w.1 * X.2.1 + w.2 * X.2.2),
        -(X.1 * α), 0, 0, -(X.1 * β), 0, 0, 0], ?_⟩
      intro a u c
      have := hαβ u
      simp only [ml3, e]; simp
      linear_combination (-(X.1 : ℝ) * a) * this
    · refine ⟨![(X.1 : ℝ) * (-(w.1 : ℝ) - w.2) * (9 / 31) + (w.1 * X.2.1 + w.2 * X.2.2),
        0, 0, 0, 0, -(X.1 * α), 0, -(X.1 * β)], ?_⟩
      intro a u c
      have := hαβ u
      simp only [ml3, e]; simp
      linear_combination (-(X.1 : ℝ) * a * c) * this
    · refine ⟨![(X.1 : ℝ) * (-(w.1 : ℝ) - w.2) * (9 / 31) + (w.1 * X.2.1 + w.2 * X.2.2),
        -(X.1 * α), 0, 0, -(X.1 * β), 0, 0, 0], ?_⟩
      intro a u c
      have := hαβ u
      simp only [ml3, e]; simp
      linear_combination (-(X.1 : ℝ) * a) * this

/-- The real corners of the box. -/
noncomputable def cornerR (b : Box) (i : ℕ) (u : Bool) : ℝ := if u then (b.h i : ℝ) else b.l i

theorem cornerX_eq {b : Box} {i : ℕ} (hi : i < 5) (u : Bool) :
    (b.cornerX i u : ℝ) = b.den * cornerR b i u := by
  unfold Box.cornerX cornerR
  cases u <;> simp [Box.A_eq hi, Box.B_eq hi] <;> ring

theorem cornerPQ_eq (b : Box) (u0 u1 u4 : Bool) :
    ((b.cornerPQ u0 u1 u4).1 : ℝ) = b.kR * (b.den : ℝ) ^ b.cornerE *
        pAt b (cornerR b 0 u0) (cornerR b 1 u1) (cornerR b 4 u4) ∧
      ((b.cornerPQ u0 u1 u4).2 : ℝ) = b.kR * (b.den : ℝ) ^ b.cornerE *
        qAt b (cornerR b 0 u0) (cornerR b 1 u1) (cornerR b 4 u4) := by
  have h0 := cornerX_eq (b := b) (i := 0) (by norm_num) u0
  have h1 := cornerX_eq (b := b) (i := 1) (by norm_num) u1
  have h4 := cornerX_eq (b := b) (i := 4) (by norm_num) u4
  have e : ((edgeP : ℚ) : ℝ) = 9 / 31 := by norm_num [edgeP]
  unfold Box.cornerPQ pAt qAt Box.pR Box.qR Box.sR Box.kR Box.kappa Box.cornerE
  by_cases hvc : b.vc = 0
  · simp only [hvc, if_true]; push_cast; rw [h0, h1]; constructor <;> ring
  · simp only [hvc, ite_false]
    rcases hj : b.jt with _ | _ | j <;>
    rcases hk : b.vc - 1 with _ | _ | _ | k <;>
      simp only [Box.sideP, Box.sideQ] <;> push_cast <;> simp only [h0, h1, h4, e] <;>
      constructor <;> ring

theorem domCorners_sound {b : Box} {w : ℤ × ℤ} {X : ℤ × ℤ × ℤ}
    (hok : domCorners b w X = true) {x : ℕ → ℝ} (hx : b.InBox x) :
    0 ≤ dot3 (Wvec w (b.pR x) (b.qR x)) (vecR X) := by
  obtain ⟨P, hP⟩ := dom_ml3 b w X
  rw [pR_eq_pAt, qR_eq_qAt, hP]
  have hd : (0 : ℝ) < b.den := by exact_mod_cast Box.den_pos b
  have hκ : (0 : ℝ) < b.kR := by unfold Box.kR Box.kappa; split <;> norm_num
  have hc : ∀ u0 u1 u4 : Bool, 0 ≤ ml3 P (cornerR b 0 u0) (cornerR b 1 u1) (cornerR b 4 u4) := by
    intro u0 u1 u4
    simp only [domCorners, List.all_eq_true, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, decide_eq_true_eq] at hok
    have h := hok u0 (by cases u0 <;> simp) u1 (by cases u1 <;> simp) u4 (by cases u4 <;> simp)
    have hr : (0 : ℝ) ≤ ((X.1 * (-w.1 * (b.cornerPQ u0 u1 u4).1 - w.2 * (b.cornerPQ u0 u1 u4).2) +
        b.kappa * (w.1 * X.2.1 + w.2 * X.2.2) * (b.den : ℤ) ^ b.cornerE : ℤ) : ℝ) := by
      exact_mod_cast h
    obtain ⟨ep, eq⟩ := cornerPQ_eq b u0 u1 u4
    push_cast at hr
    rw [ep, eq] at hr
    rw [← hP]
    have key : (0 : ℝ) ≤ b.kR * (b.den : ℝ) ^ b.cornerE *
        dot3 (Wvec w (pAt b (cornerR b 0 u0) (cornerR b 1 u1) (cornerR b 4 u4))
          (qAt b (cornerR b 0 u0) (cornerR b 1 u1) (cornerR b 4 u4))) (vecR X) := by
      simp only [dot3, Wvec, vecR]; simp only [Box.kR] at hr ⊢; simp; linarith
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp key
  obtain ⟨l0, h0⟩ := hx 0 (by norm_num)
  obtain ⟨l1, h1⟩ := hx 1 (by norm_num)
  obtain ⟨l4, h4⟩ := hx 4 (by norm_num)
  exact ml3_nonneg P (fun ua ub uc => by simpa [cornerR] using hc ua ub uc) l0 h0 l1 h1 l4 h4

/-! ### Stripping a factor `x₀` -/

theorem eval_stripOnce (b : Box) (f : P) (t : ℕ → ℝ) :
    eval 5 f t = eval 5 (stripOnce b f) t ∨
      (b.jt ≠ 0 ∧ b.l 0 = 0 ∧ eval 5 f t = t 0 * eval 5 (stripOnce b f) t) := by
  unfold stripOnce
  split
  · rename_i hc
    obtain ⟨hjt, hl⟩ := hc
    split
    · rename_i c rest hf
      split
      · rename_i hz
        right
        refine ⟨hjt, hl, ?_⟩
        rw [eval_succ, eval_succ, hf, toL_ofL, evalL_cons, eval_of_isZero 4 c hz, zero_add]
      · left; rfl
    · left; rfl
  · left; rfl

theorem eval_strip (b : Box) (t : ℕ → ℝ) : ∀ (k : ℕ) (f : P),
    ∃ j : ℕ, eval 5 f t = t 0 ^ j * eval 5 (strip b k f) t ∧ (0 < j → b.jt ≠ 0 ∧ b.l 0 = 0)
  | 0, f => ⟨0, by simp [strip], by simp⟩
  | k + 1, f => by
    obtain ⟨j, hj, hjc⟩ := eval_strip b t k (stripOnce b f)
    rcases eval_stripOnce b f t with h | ⟨hjt, hl, h⟩
    · exact ⟨j, by rw [h, hj]; rfl, hjc⟩
    · exact ⟨j + 1, by rw [h, hj, pow_succ]; simp only [strip]; ring, fun _ => ⟨hjt, hl⟩⟩

theorem eval_nonneg_of_strip {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) (k : ℕ) (f : Dy)
    (h : nonnegB 5 (strip b k f.1) = true) : 0 ≤ evalD b.den f (b.unit x) := by
  obtain ⟨j, hj, -⟩ := eval_strip b (b.unit x) k f.1
  have h0 := (Box.unit_mem hx 0 (by norm_num)).1
  have := nonnegB_sound 5 _ h (b.unit x) (Box.unit_mem hx)
  have hd : (0 : ℝ) < b.den := by exact_mod_cast Box.den_pos b
  unfold evalD
  rw [hj]
  exact div_nonneg (mul_nonneg (pow_nonneg h0 _) this) (pow_nonneg hd.le _)

/-! ### Lists -/

theorem mem_choices : ∀ (L : List (List ℕ)) (c : List ℕ), c.length = L.length →
    (∀ (i : ℕ) (h1 : i < c.length) (h2 : i < L.length), c[i] ∈ L[i]) → c ∈ choices L
  | [], c, hl, _ => by simp at hl; simp [choices, hl]
  | l :: L, [], hl, _ => by simp at hl
  | l :: L, a :: c, hl, h => by
    simp only [choices, List.mem_flatMap, List.mem_map]
    refine ⟨a, h 0 (by simp) (by simp), c, mem_choices L c (by simpa using hl) ?_, rfl⟩
    intro i h1 h2
    exact h (i + 1) (by simpa using h1) (by simpa using h2)

theorem foldl_add_eq {α : Type} (f : α → ℤ) : ∀ (l : List α) (a : ℤ),
    l.foldl (fun a t => a + f t) a = a + (l.map f).sum
  | [], a => by simp
  | t :: l, a => by simp [foldl_add_eq f l]; ring


/-! ### The certificate leaf -/

theorem zip_ofFn_sum {α β : Type} (ts : List α) (T : Fin ts.length → β) (f : α × β → ℝ) :
    ((ts.zip (List.ofFn T)).map f).sum = ∑ i, f (ts[i], T i) := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n h1 h2; simp

theorem certOK_sound {b : Box} {ts : List Term} (hok : certOK b ts = true) {x : ℕ → ℝ}
    (hx : b.InBox x) : b.Good x := by
  intro P hP hred offset
  simp only [certOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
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
    have h0 := eval_nonneg_of_strip hx 1 _ (hdisp c hc)
    rw [eval_disp hx] at h0
    have hκ : (0 : ℝ) < b.kR := by unfold Box.kR Box.kappa; split <;> norm_num
    have h1 := (mul_nonneg_iff_of_pos_left (by positivity)).mp h0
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

theorem certOKH_sound {b : Box} {ts : List Term} (hok : certOKH b ts = true) {x : ℕ → ℝ}
    (hx : b.InBox x) : b.Good x := by
  sorry

end Noperts.Triakis.FD
