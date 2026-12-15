module

public import Noperts.Triakis.FD.CertSound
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

theorem domOK_sound {b : Box} {k : ℕ} (hok : domOK b k = true) {x : ℕ → ℝ}
    (hx : b.InBox x) : b.Good x := by
  sorry

end Noperts.Triakis.FD
