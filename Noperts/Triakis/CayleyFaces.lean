module

public import Noperts.Triakis.AtlasPose
public import Noperts.Triakis.SelfShadow

@[expose] public section

/-!
# Shared reduction to the faces of the Cayley cube

Both the fixed-direction proof and the original corner tables use this reduction.
-/

namespace Noperts.Triakis.CornerHandoff

/-- `±1` for a face index: even faces are `+1`. -/
def faceSign (face : ℕ) : ℚ := if face % 2 = 0 then 1 else -1

/-! ## Self-shadow: `X = 0` -/

theorem hull_isBounded : Bornology.IsBounded exactPolyhedron.hull := by
  rw [exactPolyhedron_hull]
  exact ((Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ)).isBounded

theorem hull_nonempty : exactPolyhedron.hull.Nonempty := by
  rw [exactPolyhedron_hull, convexHull_nonempty_iff]
  exact ⟨exactVertex 0, by simp [exactVerts]⟩

theorem not_rupert_of_cayley_zero {p : AtlasPose ℝ} (hx : p.x = 0) (hy : p.y = 0)
    (hz : p.z = 0) (offset : ℝ²) :
    ¬ RupertPose (p.matrixPoseWithOffset 0 offset) exactPolyhedron.hull := by
  apply not_rupertPose_of_innerRot_eq_outerRot _ hull_isBounded hull_nonempty
  apply Subtype.ext
  rw [AtlasPose.matrixPoseWithOffset_innerRot_val, AtlasPose.matrixPoseWithOffset_outerRot_val,
    hx, hy, hz]
  have hchart : CayleyAtlas.chartMatrix 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [CayleyAtlas.chartMatrix]
  have hcayley : cayleyMatrix 0 0 0 = 1 := cayleyMatrix_zero
  rw [hchart, hcayley, Matrix.mul_one, Matrix.mul_one]

/-! ## Face selection -/

/-- A nonzero vector, divided by its max norm, lies on a face of the cube. -/
theorem exists_face3 (a b c : ℝ) (hρ : 0 < max (max |a| |b|) |c|) :
    ∃ face : Fin 6, ∀ k : Fin 3,
      let v := ![a, b, c] k / max (max |a| |b|) |c|
      |v| ≤ 1 ∧ (k.val = face.val / 2 → v = faceSign face.val) := by
  set ρ := max (max |a| |b|) |c| with hρdef
  have ha : |a| ≤ ρ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb : |b| ≤ ρ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc : |c| ≤ ρ := le_max_right _ _
  have hbound : ∀ k : Fin 3, |![a, b, c] k / ρ| ≤ 1 := by
    intro k
    rw [abs_div, abs_of_pos hρ, div_le_one hρ]
    fin_cases k <;> simpa
  have hcases : ρ = |a| ∨ ρ = |b| ∨ ρ = |c| := by
    rcases le_total (max |a| |b|) |c| with h | h
    · right; right; rw [hρdef, max_eq_right h]
    · rw [hρdef, max_eq_left h]
      rcases le_total |a| |b| with h' | h'
      · right; left; exact max_eq_right h'
      · left; exact max_eq_left h'
  have hsgn : ∀ t : ℝ, ρ = |t| → (t / ρ = 1 ∨ t / ρ = -1) := by
    intro t ht
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [abs_zero] at ht
      linarith
    rcases le_or_gt 0 t with h | h
    · left; rw [ht, abs_of_nonneg h, div_self ht0]
    · right; rw [ht, abs_of_neg h, div_neg, div_self ht0]
  rcases hcases with h | h | h
  · rcases hsgn a h with hs | hs
    · refine ⟨0, fun k => ⟨hbound k, fun hk => ?_⟩⟩
      fin_cases k <;> first | (norm_num at hk; done) | (norm_num [faceSign]; exact hs)
    · refine ⟨1, fun k => ⟨hbound k, fun hk => ?_⟩⟩
      fin_cases k <;> first | (norm_num at hk; done) | (norm_num [faceSign]; exact hs)
  · rcases hsgn b h with hs | hs
    · refine ⟨2, fun k => ⟨hbound k, fun hk => ?_⟩⟩
      fin_cases k <;> first | (norm_num at hk; done) | (norm_num [faceSign]; exact hs)
    · refine ⟨3, fun k => ⟨hbound k, fun hk => ?_⟩⟩
      fin_cases k <;> first | (norm_num at hk; done) | (norm_num [faceSign]; exact hs)
  · rcases hsgn c h with hs | hs
    · refine ⟨4, fun k => ⟨hbound k, fun hk => ?_⟩⟩
      fin_cases k <;> first | (norm_num at hk; done) | (norm_num [faceSign]; exact hs)
    · refine ⟨5, fun k => ⟨hbound k, fun hk => ?_⟩⟩
      fin_cases k <;> first | (norm_num at hk; done) | (norm_num [faceSign]; exact hs)

end Noperts.Triakis.CornerHandoff
