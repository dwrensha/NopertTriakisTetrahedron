module

public import Noperts.Triakis.FD.GapSound
public import Noperts.Triakis.AtlasProjectiveSolutionTree

@[expose] public section

/-!
# Soundness of the domain and hole leaves

A domain leaf shows that one reduction inequality fails on the whole box (or that the pose is
the identity, at `x₀ = 0` of a joint chart). A hole leaf hands the box to the corner theorem
(`H0`) or to the joint charts of the edge-on view (`H1`, the hypothesis `EdgeGood`).
-/

namespace Noperts.Triakis.FD

open DP
open CayleyAtlas
open AtlasProjectiveSolutionTree
open FlipPrune
open scoped Matrix

/-! ### Reduced poses -/

theorem view_pos {P : AtlasPose ℝ} (h : P.InChamber) : 0 < P.view 0 := by
  obtain ⟨h10, h21, h2⟩ := h
  have hn := FlipPrune.view_norm_sq P
  by_contra hc
  push Not at hc
  nlinarith

theorem chamber_pq {P : AtlasPose ℝ} {p q : ℝ} {r : Fin 3 → ℝ} (hP : Matches P p q r)
    (h : P.InChamber) : 0 ≤ q ∧ q ≤ p ∧ p ≤ 1 := by
  obtain ⟨h0, h1, h2, -⟩ := hP
  obtain ⟨h10, h21, h20⟩ := h
  rw [h1] at h10 h21; rw [h2] at h21 h20
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- A positive polynomial (after stripping `x₀`) is positive at the point, unless the point
has relative rotation `I`. -/
theorem pos_or_zero {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) (k : ℕ) (f : Dy)
    (h : posB 5 (strip b k f.1) = true) :
    0 < evalD b.den f (b.unit x) ∨ ∀ i, b.rR x i = 0 := by
  obtain ⟨j, hj, hjc⟩ := eval_strip b (b.unit x) k f.1
  have hpos := posB_sound 5 _ h (b.unit x) (Box.unit_mem hx)
  have hd : (0 : ℝ) < b.den := by exact_mod_cast Box.den_pos b
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · left; unfold evalD; rw [hj]; simpa using div_pos hpos (pow_pos hd _)
  · obtain ⟨hjt, hl0⟩ := hjc hj0
    have h0 := (Box.unit_mem hx 0 (by norm_num)).1
    rcases h0.lt_or_eq with h0 | h0
    · left; unfold evalD; rw [hj]; exact div_pos (mul_pos (pow_pos h0 _) hpos) (pow_pos hd _)
    · right
      have hx0 : x 0 = 0 := by
        have := Box.eval_var hx (i := 0) (by norm_num)
        rw [evalD, Box.var, eval_affine 5 0 (by norm_num), ← h0, Box.A_eq (by norm_num), hl0] at this
        simpa using this.symm
      intro i
      simp only [Box.rR, Box.ρR]
      rcases hj' : b.jt with _ | _ | j'
      · exact absurd hj' hjt
      · simp [hx0]
      · simp [hx0]

/-! ### The flip inequality -/

theorem trace_halfTurnOf_mul (v : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace (halfTurnOf v * M) = 2 * (v ⬝ᵥ (M *ᵥ v)) - Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, halfTurnOf,
    dotProduct, Matrix.mulVec, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  ring

theorem flip_identity (v0 p q D : ℝ) (hv : v0 ^ 2 * (1 + p ^ 2 + q ^ 2) = 1) (hD : D ≠ 0)
    (N G : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 + p ^ 2 + q ^ 2) * D * (Matrix.trace (halfTurnOf (v0 • ![1, p, q]) * (D⁻¹ • N) * G) -
      Matrix.trace (D⁻¹ • N)) =
      2 * (![1, p, q] ⬝ᵥ ((N * G) *ᵥ ![1, p, q])) -
        (1 + p ^ 2 + q ^ 2) * (Matrix.trace (N * G) + Matrix.trace N) := by
  rw [Matrix.mul_assoc, trace_halfTurnOf_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_smul]
  simp only [Matrix.mulVec_smul, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  generalize ![1, p, q] ⬝ᵥ ((N * G) *ᵥ ![1, p, q]) = X
  generalize Matrix.trace (N * G) = T1
  generalize Matrix.trace N = T2
  have hDD : D * D⁻¹ = 1 := mul_inv_cancel₀ hD
  linear_combination ((1 + p ^ 2 + q ^ 2) * (2 * v0 ^ 2 * X - T1 - T2)) * hDD + (2 * X) * hv

theorem symMatrix_den : ∀ (k : SymIndex) (i j : Fin 3), (symMatrix k i j).den = 1 := by decide

theorem symQ_eq (k : ℕ) (hk : k < 24) (l j : ℕ) (hl : l < 3) (hj : j < 3) :
    ((symZ k l j : ℤ) : ℝ) = symReal ⟨k, hk⟩ ⟨l, hl⟩ ⟨j, hj⟩ := by
  have h1 := Rat.coe_int_num_of_den_eq_one (symMatrix_den ⟨k, hk⟩ ⟨l, hl⟩ ⟨j, hj⟩)
  simp only [symZ, hk, hl, hj, and_self, dif_pos, symReal, Matrix.map_apply]
  rw [show ((symMatrix ⟨k, hk⟩ ⟨l, hl⟩ ⟨j, hj⟩).num : ℝ) =
      (((symMatrix ⟨k, hk⟩ ⟨l, hl⟩ ⟨j, hj⟩).num : ℚ) : ℝ) by push_cast; rfl, h1]
  rfl

theorem eval_flipPoly {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) (k : ℕ) (hk : k < 24) :
    let r := b.rR x
    let N := cayleyNumeratorMatrix (r 0) (r 1) (r 2)
    let G := symReal ⟨k, hk⟩
    let n : Fin 3 → ℝ := ![1, b.pR x, b.qR x]
    evalD b.den (flipPoly (Geo.of b) k) (b.unit x) =
      b.kR ^ 2 * (2 * (n ⬝ᵥ ((N * G) *ᵥ n)) - (1 + b.pR x ^ 2 + b.qR x ^ 2) *
        (Matrix.trace (N * G) + Matrix.trace N)) := by
  intro r N G n
  have hd := Box.den_pos b
  obtain ⟨-, hk', hp, hq, -, h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := eval_geo hx
  have e := fun l j hl hj => symQ_eq k hk l j hl hj
  simp only [flipPoly, Geo.add, Geo.sub, Geo.of_den, Geo.of_kappa, List.range_succ,
    List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil, List.cons_append,
    evalD_dadd hd, evalD_dmul, evalD_dsmul, evalD_dconst, Geo.Nij, entry, hp, hq,
    h00, h01, h02, h10, h11, h12, h20, h21, h22,
    e 0 0 (by norm_num) (by norm_num), e 0 1 (by norm_num) (by norm_num),
    e 0 2 (by norm_num) (by norm_num), e 1 0 (by norm_num) (by norm_num),
    e 1 1 (by norm_num) (by norm_num), e 1 2 (by norm_num) (by norm_num),
    e 2 0 (by norm_num) (by norm_num), e 2 1 (by norm_num) (by norm_num),
    e 2 2 (by norm_num) (by norm_num)]
  simp only [n, N, G, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.trace, Matrix.diag,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Box.kR]
  push_cast
  ring

/-! ### Domain leaves -/

theorem absLo_le {lo hi y : ℝ} {l h : ℚ} (hl : (l : ℝ) = lo) (hh : (h : ℝ) = hi)
    (h1 : lo ≤ y) (h2 : y ≤ hi) : ((absLo l h : ℚ) : ℝ) ≤ |y| := by
  unfold absLo
  split
  · rename_i h0
    have : (0 : ℝ) < l := by exact_mod_cast h0
    rw [abs_of_pos (by linarith)]; linarith
  · split
    · rename_i _ h0
      have : (h : ℝ) < 0 := by exact_mod_cast h0
      rw [abs_of_neg (by linarith)]; push_cast; linarith
    · simp

theorem absLo_nonneg (l h : ℚ) : 0 ≤ absLo l h := by
  unfold absLo; split
  · linarith
  · split <;> linarith

theorem matches_view {P : AtlasPose ℝ} {p q : ℝ} {r : Fin 3 → ℝ} (hP : Matches P p q r) :
    P.view = P.view 0 • ![1, p, q] := by
  obtain ⟨-, h1, h2, -⟩ := hP
  funext i; fin_cases i <;> simp [h1, h2, mul_comm]

/-! ### Positive expressions -/

/-- A positive expression is positive at the point, unless the point has relative
rotation `I` (at `x₀ = 0` of a joint chart). -/
theorem pos_or_zero' {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) {e : Ex}
    (hok : e.pos (decide (b.jt ≠ 0 ∧ b.l 0 = 0)) = true) (F : (ℕ → ℝ) → ℝ) (hF : Continuous F)
    (hint : ∀ t : ℕ → ℝ, (∀ i < 5, 0 ≤ t i ∧ t i < 1) →
      F t = (∏ i ∈ Finset.range 5, (1 - t i) ^ e.deg i) * e.real (fun i => t i / (1 - t i))) :
    0 < F (b.unit x) ∨ ∀ i, b.rR x i = 0 := by
  by_cases h0 : (b.jt ≠ 0 ∧ b.l 0 = 0) ∧ b.unit x 0 = 0
  · right
    obtain ⟨⟨hjt, hl0⟩, hu⟩ := h0
    have hx0 : x 0 = 0 := by
      have := congrFun (Box.pt_unit hx) 0
      simp only [Box.pt, hu, hl0] at this
      rw [← this]; simp
    intro i
    simp only [Box.rR, Box.ρR]
    rcases hj' : b.jt with _ | _ | j'
    · exact absurd hj' hjt
    · simp [hx0]
    · simp [hx0]
  · left
    apply Ex.pos_sound hok F hF hint _ (fun i hi => Box.unit_mem hx i hi)
    intro hj
    have hj' := of_decide_eq_true hj
    rcases (Box.unit_mem hx 0 (by norm_num)).1.lt_or_eq with h | h
    · exact h
    · exact absurd ⟨hj', h.symm⟩ h0

/-- A positive combination of the view polynomials. -/
theorem view_pos_or_zero {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) {e : Ex} (c1 c2 c3 : ℝ)
    (hreal : ∀ z, e.real z =
      c1 * b.viewH.1.real z + c2 * b.viewH.2.1.real z + c3 * b.viewH.2.2.real z)
    (hdeg : ∀ i, e.deg i = b.vdeg i)
    (hok : e.pos (decide (b.jt ≠ 0 ∧ b.l 0 = 0)) = true) :
    0 < c1 * b.pR x + c2 * b.qR x + c3 ∨ ∀ i, b.rR x i = 0 := by
  let F : (ℕ → ℝ) → ℝ := fun t => (b.den : ℝ) ^ b.cornerE *
    (b.kR * (c1 * b.pR (b.pt x t) + c2 * b.qR (b.pt x t) + c3))
  have hF : Continuous F := by
    have hp := continuous_pR b x
    have hq := continuous_qR b x
    simp only [F]
    fun_prop
  have hκ : (0 : ℝ) < b.kR := by unfold Box.kR Box.kappa; split <;> norm_num
  have hd : (0 : ℝ) < b.den := by exact_mod_cast Box.den_pos b
  refine (pos_or_zero' hx hok F hF ?_).imp_left fun h => ?_
  · intro t ht
    obtain ⟨v1, v2, v3⟩ := real_viewH (b := b) (x := x) (fun i hi => (ht i hi).2)
    simp only [hdeg, F]
    have hz : (fun i => t i / (1 - t i)) = zOf t := rfl
    rw [hz, hreal]
    linear_combination (-c1) * v1 - c2 * v2 - c3 * v3
  · simp only [F, Box.pt_unit hx] at h
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h (pow_pos hd _).le) hκ.le

/-! ### The flip inequality in terms of the view and the lift -/

/-- The Cayley numerator of the lift `(lo, x, y, z)`. -/
def numR (lo x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![lo * lo + x * x - (y * y + z * z), 2 * (x * y - lo * z), 2 * (x * z + lo * y);
     2 * (x * y + lo * z), lo * lo + y * y - (x * x + z * z), 2 * (y * z - lo * x);
     2 * (x * z - lo * y), 2 * (y * z + lo * x), lo * lo + z * z - (x * x + y * y)]

def fform (n0 n1 n2 lo x y z : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  2 * (![n0, n1, n2] ⬝ᵥ ((numR lo x y z * G) *ᵥ ![n0, n1, n2])) -
    (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) * (Matrix.trace (numR lo x y z * G) + Matrix.trace (numR lo x y z))

theorem fform_expand (n0 n1 n2 lo x y z : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    fform n0 n1 n2 lo x y z G =
      2 * (n0 * ((numR lo x y z 0 0 * G 0 0 + numR lo x y z 0 1 * G 1 0 + numR lo x y z 0 2 * G 2 0) * n0 +
          (numR lo x y z 0 0 * G 0 1 + numR lo x y z 0 1 * G 1 1 + numR lo x y z 0 2 * G 2 1) * n1 +
          (numR lo x y z 0 0 * G 0 2 + numR lo x y z 0 1 * G 1 2 + numR lo x y z 0 2 * G 2 2) * n2) +
        n1 * ((numR lo x y z 1 0 * G 0 0 + numR lo x y z 1 1 * G 1 0 + numR lo x y z 1 2 * G 2 0) * n0 +
          (numR lo x y z 1 0 * G 0 1 + numR lo x y z 1 1 * G 1 1 + numR lo x y z 1 2 * G 2 1) * n1 +
          (numR lo x y z 1 0 * G 0 2 + numR lo x y z 1 1 * G 1 2 + numR lo x y z 1 2 * G 2 2) * n2) +
        n2 * ((numR lo x y z 2 0 * G 0 0 + numR lo x y z 2 1 * G 1 0 + numR lo x y z 2 2 * G 2 0) * n0 +
          (numR lo x y z 2 0 * G 0 1 + numR lo x y z 2 1 * G 1 1 + numR lo x y z 2 2 * G 2 1) * n1 +
          (numR lo x y z 2 0 * G 0 2 + numR lo x y z 2 1 * G 1 2 + numR lo x y z 2 2 * G 2 2) * n2)) -
      (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) *
        ((numR lo x y z 0 0 * G 0 0 + numR lo x y z 0 1 * G 1 0 + numR lo x y z 0 2 * G 2 0) +
          (numR lo x y z 1 0 * G 0 1 + numR lo x y z 1 1 * G 1 1 + numR lo x y z 1 2 * G 2 1) +
          (numR lo x y z 2 0 * G 0 2 + numR lo x y z 2 1 * G 1 2 + numR lo x y z 2 2 * G 2 2) +
          (numR lo x y z 0 0 + numR lo x y z 1 1 + numR lo x y z 2 2)) := by
  simp only [fform, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.trace, Matrix.diag,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

theorem numR_entries (lo x y z : ℝ) :
    numR lo x y z 0 0 = lo * lo + x * x - (y * y + z * z) ∧
    numR lo x y z 0 1 = 2 * (x * y - lo * z) ∧ numR lo x y z 0 2 = 2 * (x * z + lo * y) ∧
    numR lo x y z 1 0 = 2 * (x * y + lo * z) ∧
    numR lo x y z 1 1 = lo * lo + y * y - (x * x + z * z) ∧
    numR lo x y z 1 2 = 2 * (y * z - lo * x) ∧ numR lo x y z 2 0 = 2 * (x * z - lo * y) ∧
    numR lo x y z 2 1 = 2 * (y * z + lo * x) ∧
    numR lo x y z 2 2 = lo * lo + z * z - (x * x + y * y) := by
  simp [numR]

theorem fform_hom (a c n0 n1 n2 lo x y z : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    fform (n0 * a) (n1 * a) (n2 * a) (lo * c) (x * c) (y * c) (z * c) G =
      a ^ 2 * c ^ 2 * fform n0 n1 n2 lo x y z G := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := numR_entries lo x y z
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ := numR_entries (lo * c) (x * c) (y * c) (z * c)
  rw [fform_expand, fform_expand, e0, e1, e2, e3, e4, e5, e6, e7, e8, f0, f1, f2, f3, f4, f5,
    f6, f7, f8]
  ring

theorem continuous_fform {n0 n1 n2 lo x y z : (ℕ → ℝ) → ℝ} (h0 : Continuous n0)
    (h1 : Continuous n1) (h2 : Continuous n2) (hl : Continuous lo) (hx : Continuous x)
    (hy : Continuous y) (hz : Continuous z) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous fun t => fform (n0 t) (n1 t) (n2 t) (lo t) (x t) (y t) (z t) G := by
  simp only [fform_expand, (numR_entries _ _ _ _).1, (numR_entries _ _ _ _).2.1,
    (numR_entries _ _ _ _).2.2.1, (numR_entries _ _ _ _).2.2.2.1,
    (numR_entries _ _ _ _).2.2.2.2.1, (numR_entries _ _ _ _).2.2.2.2.2.1,
    (numR_entries _ _ _ _).2.2.2.2.2.2.1, (numR_entries _ _ _ _).2.2.2.2.2.2.2.1,
    (numR_entries _ _ _ _).2.2.2.2.2.2.2.2]
  fun_prop

theorem numR_one (x y z : ℝ) : numR 1 x y z = cayleyNumeratorMatrix x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [numR, cayleyNumeratorMatrix] <;> ring

theorem real_flipE (b : Box) (k : ℕ) (hk : k < 24) (z : ℕ → ℝ) :
    (flipE b k).real z = fform (b.viewH.2.2.real z) (b.viewH.1.real z) (b.viewH.2.1.real z)
      (b.liftH.1.real z) (b.liftH.2.1.real z) (b.liftH.2.2.1.real z) (b.liftH.2.2.2.real z)
      (symReal ⟨k, hk⟩) := by
  have e : ∀ l j : Fin 3, symReal ⟨k, hk⟩ l j = ((symZ k l j : ℤ) : ℝ) :=
    fun l j => (symQ_eq k hk l j l.2 j.2).symm
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := numR_entries (b.liftH.1.real z)
    (b.liftH.2.1.real z) (b.liftH.2.2.1.real z) (b.liftH.2.2.2.real z)
  rw [fform_expand, e0, e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [e, Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only [flipE, numE, entryE, List.range_succ, List.range_zero, List.nil_append,
    List.foldl_cons, List.foldl_nil, List.cons_append, Ex.real, Ex.sub]
  push_cast
  ring

theorem deg_flipE (b : Box) (k i : ℕ) : (flipE b k).deg i = 2 * b.vdeg i + 2 * b.ldeg i := by
  obtain ⟨v1, v2, v3⟩ := deg_viewH b i
  obtain ⟨l0, l1, l2, l3⟩ := deg_liftH b i
  simp only [flipE, numE, entryE, List.range_succ, List.range_zero, List.nil_append,
    List.foldl_cons, List.foldl_nil, List.cons_append, Ex.deg, Ex.sub, v1, v2, v3, l0, l1, l2, l3]
  omega

theorem flip_pos_or_zero {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) (k : ℕ) (hk : k < 24)
    (hok : (flipE b k).pos (decide (b.jt ≠ 0 ∧ b.l 0 = 0)) = true) :
    0 < 2 * (![1, b.pR x, b.qR x] ⬝ᵥ ((cayleyNumeratorMatrix (b.rR x 0) (b.rR x 1) (b.rR x 2) *
        symReal ⟨k, hk⟩) *ᵥ ![1, b.pR x, b.qR x])) - (1 + b.pR x ^ 2 + b.qR x ^ 2) *
        (Matrix.trace (cayleyNumeratorMatrix (b.rR x 0) (b.rR x 1) (b.rR x 2) * symReal ⟨k, hk⟩) +
          Matrix.trace (cayleyNumeratorMatrix (b.rR x 0) (b.rR x 1) (b.rR x 2))) ∨
      ∀ i, b.rR x i = 0 := by
  let Fy : (ℕ → ℝ) → ℝ := fun y =>
    fform b.kR (b.kR * b.pR y) (b.kR * b.qR y) 1 (b.rR y 0) (b.rR y 1) (b.rR y 2) (symReal ⟨k, hk⟩)
  let F : (ℕ → ℝ) → ℝ := fun t =>
    (b.den : ℝ) ^ (2 * b.cornerE + 2 * b.lexp) * Fy (b.pt x t)
  have hF : Continuous F :=
    continuous_const.mul (continuous_fform continuous_const
      (continuous_const.mul (continuous_pR b x)) (continuous_const.mul (continuous_qR b x))
      continuous_const (continuous_rR b x 0) (continuous_rR b x 1) (continuous_rR b x 2) _)
  have hκ : (0 : ℝ) < b.kR := by unfold Box.kR Box.kappa; split <;> norm_num
  have hd : (0 : ℝ) < b.den := by exact_mod_cast Box.den_pos b
  refine (pos_or_zero' hx hok F hF ?_).imp_left fun h => ?_
  · intro t ht
    have ht' : ∀ i < 5, t i < 1 := fun i hi => (ht i hi).2
    obtain ⟨v1, v2, v3⟩ := real_viewH (b := b) (x := x) ht'
    obtain ⟨l0, l1, l2, l3⟩ := real_liftH (b := b) (x := x) ht'
    have hprod : (∏ i ∈ Finset.range 5, (1 - t i) ^ (flipE b k).deg i) =
        (∏ i ∈ Finset.range 5, (1 - t i) ^ b.vdeg i) ^ 2 *
          (∏ i ∈ Finset.range 5, (1 - t i) ^ b.ldeg i) ^ 2 := by
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [deg_flipE, pow_add, pow_mul', pow_mul']
    have hz : (fun i => t i / (1 - t i)) = zOf t := rfl
    rw [hprod, hz, real_flipE b k hk]
    have e1 := fform_hom (∏ i ∈ Finset.range 5, (1 - t i) ^ b.vdeg i)
      (∏ i ∈ Finset.range 5, (1 - t i) ^ b.ldeg i) (b.viewH.2.2.real (zOf t))
      (b.viewH.1.real (zOf t)) (b.viewH.2.1.real (zOf t)) (b.liftH.1.real (zOf t))
      (b.liftH.2.1.real (zOf t)) (b.liftH.2.2.1.real (zOf t)) (b.liftH.2.2.2.real (zOf t))
      (symReal ⟨k, hk⟩)
    rw [← e1, v1, v2, v3, l0, l1, l2, l3]
    have e2 := fform_hom ((b.den : ℝ) ^ b.cornerE) ((b.den : ℝ) ^ b.lexp) b.kR
      (b.kR * b.pR (b.pt x t)) (b.kR * b.qR (b.pt x t)) 1 (b.rR (b.pt x t) 0)
      (b.rR (b.pt x t) 1) (b.rR (b.pt x t) 2) (symReal ⟨k, hk⟩)
    have e3 : (b.den : ℝ) ^ (2 * b.cornerE + 2 * b.lexp) =
      ((b.den : ℝ) ^ b.cornerE) ^ 2 * ((b.den : ℝ) ^ b.lexp) ^ 2 := by ring
    show (b.den : ℝ) ^ (2 * b.cornerE + 2 * b.lexp) * fform b.kR (b.kR * b.pR (b.pt x t))
      (b.kR * b.qR (b.pt x t)) 1 (b.rR (b.pt x t) 0) (b.rR (b.pt x t) 1) (b.rR (b.pt x t) 2)
      (symReal ⟨k, hk⟩) = _
    rw [e3, ← e2]
    simp only [mul_comm, one_mul]
  · simp only [F, Fy, Box.pt_unit hx] at h
    have h := pos_of_mul_pos_right h (pow_pos hd _).le
    have hh := fform_hom b.kR 1 1 (b.pR x) (b.qR x) 1 (b.rR x 0) (b.rR x 1) (b.rR x 2)
      (symReal ⟨k, hk⟩)
    simp only [one_mul, mul_one, one_pow] at hh
    rw [show b.kR * b.pR x = b.pR x * b.kR by ring, show b.kR * b.qR x = b.qR x * b.kR by ring,
      hh] at h
    have h := pos_of_mul_pos_right h (sq_nonneg _)
    rw [fform, numR_one] at h
    simpa only [one_pow] using h

theorem domOK_sound {b : Box} {k : ℕ} (hok : domOK b k = true) {x : ℕ → ℝ}
    (hx : b.InBox x) : b.Good x := by
  intro P hP hred offset
  have hpq := chamber_pq hP hred.1
  have zero_case : (∀ i, b.rR x i = 0) →
      ¬ RupertPose (P.matrixPoseWithOffset 0 offset) exactPolyhedron.hull :=
    fun h => goodAt_of_zero h P hP hred offset
  have hκ : (0 : ℝ) < b.kR := by unfold Box.kR Box.kappa; split <;> norm_num
  unfold domOK at hok
  match k, hok with
  | 0, hok =>
    rcases view_pos_or_zero hx (-1) 1 0 (by intro z; simp [Ex.sub, Ex.real]; ring)
      (by intro i; simp [Ex.sub, Ex.deg, deg_viewH]) hok with h | h
    · exfalso; linarith [hpq.2.1]
    · exact zero_case h
  | 1, hok =>
    rcases view_pos_or_zero hx 0 (-1) 0 (by intro z; simp [Ex.real])
      (by intro i; simp [Ex.deg, deg_viewH]) hok with h | h
    · exfalso; linarith [hpq.1]
    · exact zero_case h
  | 2, hok =>
    rcases view_pos_or_zero hx 1 0 (-1) (by intro z; simp [Ex.sub, Ex.real])
      (by intro i; simp [Ex.sub, Ex.deg, deg_viewH]) hok with h | h
    · exfalso; linarith [hpq.2.2]
    · exact zero_case h
  | 3, hok =>
    exfalso
    simp only [decide_eq_true_eq] at hok
    obtain ⟨hl0, hl4, hlt⟩ := hok
    have hoct := hred.2.1
    obtain ⟨-, -, -, hPx, hPy, hPz⟩ := hP
    simp only [AtlasPose.InOctahedron, hPx, hPy, hPz] at hoct
    have hb := fun i (hi : i < 5) => hx i hi
    obtain ⟨h0l, h0h⟩ := hb 0 (by norm_num)
    obtain ⟨h2l, h2h⟩ := hb 2 (by norm_num)
    obtain ⟨h3l, h3h⟩ := hb 3 (by norm_num)
    obtain ⟨h4l, h4h⟩ := hb 4 (by norm_num)
    have hl0' : (0 : ℝ) ≤ b.l 0 := by exact_mod_cast hl0
    have hl4' : (0 : ℝ) ≤ b.l 4 := by exact_mod_cast hl4
    have ha2 := absLo_le rfl rfl h2l h2h
    have ha3 := absLo_le rfl rfl h3l h3h
    -- `ρ ≥ ρ_lo ≥ 0`
    have hρ : ((match b.jt with | 0 => b.l 4 | 1 => b.l 0 | _ => b.l 0 * b.l 4 : ℚ) : ℝ) ≤
        b.ρR x ∧ (0 : ℝ) ≤ ((match b.jt with | 0 => b.l 4 | 1 => b.l 0 | _ => b.l 0 * b.l 4 : ℚ) : ℝ) := by
      simp only [Box.ρR]
      rcases b.jt with _ | _ | j
      · exact ⟨h4l, hl4'⟩
      · exact ⟨h0l, hl0'⟩
      · push_cast
        exact ⟨mul_le_mul h0l h4l hl4' (by linarith), mul_nonneg hl0' hl4'⟩
    have hlt' : (1 : ℝ) < ((match b.jt with | 0 => b.l 4 | 1 => b.l 0 | _ => b.l 0 * b.l 4 : ℚ) : ℝ) *
        (1 + absLo (b.l 2) (b.h 2) + absLo (b.l 3) (b.h 3)) := by exact_mod_cast hlt
    have hsum : |b.rR x 0| + |b.rR x 1| + |b.rR x 2| = b.ρR x * (1 + |x 2| + |x 3|) := by
      have hρ0 : 0 ≤ b.ρR x := le_trans hρ.2 hρ.1
      simp only [Box.rR, abs_mul, abs_of_nonneg hρ0]
      have hs : |Box.faceSgn b.face| = 1 := by unfold Box.faceSgn; split <;> simp
      simp only [Box.cR]
      rcases b.face / 2 with _ | _ | j <;> simp [hs] <;> ring
    have : 1 < |b.rR x 0| + |b.rR x 1| + |b.rR x 2| := by
      rw [hsum]
      calc (1 : ℝ) < _ := hlt'
        _ ≤ _ := by
          have n2 : (0 : ℝ) ≤ (absLo (b.l 2) (b.h 2) : ℝ) := by exact_mod_cast absLo_nonneg _ _
          have n3 : (0 : ℝ) ≤ (absLo (b.l 3) (b.h 3) : ℝ) := by exact_mod_cast absLo_nonneg _ _
          push_cast
          apply mul_le_mul hρ.1 (by linarith) (by linarith) (le_trans hρ.2 hρ.1)
    linarith
  | k + 4, hok =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hk1, hk2⟩, hpos⟩ := hok
    simp only [Nat.add_sub_cancel] at hpos
    have hk : k < 24 := by omega
    rcases flip_pos_or_zero hx k hk hpos with h | h
    · exfalso
      have hflip := hred.2.2 ⟨k, hk⟩ (by simp [isFlip]; omega)
      have hview := matches_view hP
      obtain ⟨hv0, h1, h2, hPx, hPy, hPz⟩ := hP
      rw [viewHalfTurn_eq, relAct, if_pos (by simp [isFlip]; omega), hview, hPx, hPy, hPz]
        at hflip
      set r := b.rR x
      set D := cayleyDenom (r 0) (r 1) (r 2)
      set N := cayleyNumeratorMatrix (r 0) (r 1) (r 2)
      have hDpos : 0 < D := cayleyDenom_pos _ _ _
      have hC : cayleyMatrix (r 0) (r 1) (r 2) = D⁻¹ • N := by
        rw [show N = D • cayleyMatrix (r 0) (r 1) (r 2) from
          cayleyNumeratorMatrix_eq_denom_smul _ _ _, smul_smul, inv_mul_cancel₀ hDpos.ne', one_smul]
      have hv : P.view 0 ^ 2 * (1 + b.pR x ^ 2 + b.qR x ^ 2) = 1 := by
        have := FlipPrune.view_norm_sq P
        rw [h1, h2] at this; linear_combination this
      rw [hC] at hflip
      have key := flip_identity (P.view 0) (b.pR x) (b.qR x) D hv hDpos.ne' N (symReal ⟨k, hk⟩)
      rw [← key] at h
      have hn : 0 < (1 + b.pR x ^ 2 + b.qR x ^ 2) * D := by positivity
      have : (1 + b.pR x ^ 2 + b.qR x ^ 2) * D *
          (Matrix.trace (halfTurnOf (P.view 0 • ![1, b.pR x, b.qR x]) * (D⁻¹ • N) *
            symReal ⟨k, hk⟩) - Matrix.trace (D⁻¹ • N)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith)
      linarith
    · exact zero_case h

end Noperts.Triakis.FD
