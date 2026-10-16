module

public import Noperts.Triakis.AtlasProjectiveGlobalRigidity
public import Noperts.Triakis.FlipPrune
public import Noperts.Triakis.CornerHandoff

@[expose] public section

/-!
# Fixed-direction balanced certificates

At an atlas pose (outer rotation `rotRM θ φ 0`, relative rotation `Cay(x, y, z)`), a family of
vectors `Wᵢ` orthogonal to the view with `Σ Wᵢ = 0` rules out every Rupert passage once
`Σᵢ Wᵢ·(Cay Sᵢ - Tᵢ) ≥ 0`, where each `Tᵢ` maximizes `Wᵢ·V` over the vertices. The projected
directions are `uᵢ = rotM θ φ Wᵢ`: since the rows of `rotM` and the view are orthonormal,
`⟪rotM W, rotM X⟫ = W·X - (v·W)(v·X)`.
-/

namespace Noperts.Triakis.FD

open scoped RealInnerProductSpace
open CayleyAtlas

/-- The dot product of `ℝ³` written out. -/
noncomputable def dot3 (a b : ℝ³) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

theorem rotM_apply_zero (θ φ : ℝ) (a : ℝ³) :
    (rotM θ φ a) 0 = -Real.sin θ * a 0 + Real.cos θ * a 1 := by
  simp [rotM, rotM_mat, Matrix.vecHead, Matrix.vecTail]

theorem rotM_apply_one (θ φ : ℝ) (a : ℝ³) :
    (rotM θ φ a) 1 = -Real.cos θ * Real.cos φ * a 0 - Real.sin θ * Real.cos φ * a 1 +
      Real.sin φ * a 2 := by
  simp [rotM, rotM_mat, Matrix.vecHead, Matrix.vecTail]; ring

theorem inner_two (x y : ℝ²) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [inner, Fin.sum_univ_two]; ring

theorem inner_rotM (θ φ : ℝ) (a b : ℝ³) :
    ⟪rotM θ φ a, rotM θ φ b⟫ =
      dot3 a b - (Real.cos θ * Real.sin φ * a 0 + Real.sin θ * Real.sin φ * a 1 +
        Real.cos φ * a 2) * (Real.cos θ * Real.sin φ * b 0 + Real.sin θ * Real.sin φ * b 1 +
        Real.cos φ * b 2) := by
  have hθ := Real.sin_sq_add_cos_sq θ
  have hφ := Real.sin_sq_add_cos_sq φ
  rw [inner_two, rotM_apply_zero, rotM_apply_one, rotM_apply_zero, rotM_apply_one]
  simp only [dot3]
  linear_combination (a 0 * b 0 + a 1 * b 1) * hθ +
    (a 0 * b 0 * Real.cos θ ^ 2 + a 1 * b 1 * Real.sin θ ^ 2 + a 2 * b 2 +
      (a 0 * b 1 + a 1 * b 0) * Real.sin θ * Real.cos θ) * hφ

/-- The view of an atlas pose, as the dot product with `a`. -/
noncomputable def viewDot (P : AtlasPose ℝ) (a : ℝ³) : ℝ :=
  P.view 0 * a 0 + P.view 1 * a 1 + P.view 2 * a 2

theorem inner_rotM_of_perp (P : AtlasPose ℝ) (a b : ℝ³) (h : viewDot P a = 0) :
    ⟪rotM P.θ P.φ a, rotM P.θ P.φ b⟫ = dot3 a b := by
  rw [inner_rotM]
  have : Real.cos P.θ * Real.sin P.φ * a 0 + Real.sin P.θ * Real.sin P.φ * a 1 +
      Real.cos P.φ * a 2 = 0 := by
    simpa [viewDot, AtlasPose.view] using h
  rw [this, zero_mul, sub_zero]

/-- **Fixed-direction balanced certificate.** -/
theorem not_rupertPose_of_fixed {m : ℕ} (P : AtlasPose ℝ) (offset : ℝ²)
    (W : Fin m → ℝ³) (S T : Fin m → VertexIndex) (hm : 0 < m)
    (hperp : ∀ i, viewDot P (W i) = 0) (hne : ∀ i, W i ≠ 0)
    (hsum : ∑ i, W i = 0)
    (hsup : ∀ i k, dot3 (W i) (exactVertex k) ≤ dot3 (W i) (exactVertex (T i)))
    (hdisp : 0 ≤ ∑ i, dot3 (W i)
      ((cayleyMatrix P.x P.y P.z).toEuclideanLin (exactVertex (S i)) - exactVertex (T i))) :
    ¬ RupertPose (P.matrixPoseWithOffset 0 offset) exactPolyhedron.hull := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let pose := P.matrixPoseWithOffset 0 offset
  have hC : chartMatrix 0 * cayleyMatrix P.x P.y P.z = cayleyMatrix P.x P.y P.z := by
    have : chartMatrix 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [chartMatrix]
    rw [this, Matrix.one_mul]
  have houter : ∀ v : ℝ³, proj_xyL (pose.outerRot.val.toEuclideanLin v) = rotM P.θ P.φ v :=
    fun v => AtlasPose.matrixPoseWithOffset_outer_rotation_project 0 P offset v
  have hinner : ∀ v : ℝ³, proj_xyL (pose.innerRot.val.toEuclideanLin v) =
      rotM P.θ P.φ ((cayleyMatrix P.x P.y P.z).toEuclideanLin v) := by
    intro v
    rw [AtlasPose.matrixPoseWithOffset_inner_rotation_project, hC]
  apply Noperts.BalancedSupport.not_rupertPose_of_balanced_support exactPolyhedron pose
    S T (fun _ => 1) (fun i => rotM P.θ P.φ (W i))
  · intro i h0
    apply hne i
    have h := congrArg (fun z => ⟪z, z⟫) h0
    simp only [inner_zero_left] at h
    rw [inner_rotM_of_perp P _ _ (hperp i)] at h
    have hn : dot3 (W i) (W i) = 0 := h
    have h0' : W i 0 = 0 ∧ W i 1 = 0 ∧ W i 2 = 0 := by
      simp only [dot3] at hn
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (W i 0), sq_nonneg (W i 1), sq_nonneg (W i 2)]
    ext j; fin_cases j <;> simp [h0'.1, h0'.2.1, h0'.2.2]
  · intro i; norm_num
  · exact ⟨⟨0, hm⟩, by norm_num⟩
  · simp only [one_smul]
    rw [← map_sum, hsum, map_zero]
  · intro i y hy
    obtain ⟨v, ⟨k, rfl⟩, rfl⟩ := hy
    have hy' : outerProj pose (exactPolyhedron.v k) =
        rotM P.θ P.φ (exactVertex k) := by
      rw [← houter]; rfl
    rw [hy', houter, inner_rotM_of_perp P _ _ (hperp i), inner_rotM_of_perp P _ _ (hperp i)]
    exact hsup i k
  · simp only [one_mul, exactPolyhedron_vertex, hinner, houter, inner_sub_right,
      inner_rotM_of_perp P _ _ (hperp _)]
    refine le_of_le_of_eq hdisp (Finset.sum_congr rfl fun i _ => ?_)
    simp only [dot3, PiLp.sub_apply]; ring

end Noperts.Triakis.FD
