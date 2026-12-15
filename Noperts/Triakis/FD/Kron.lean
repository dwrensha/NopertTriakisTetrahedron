module

public import Noperts.Triakis.FD.Checker
public import Noperts.Triakis.FD.DPolySound

@[expose] public section

/-!
# Soundness of the Kronecker-packed sign tests

`Ex.nonneg e` and `Ex.pos j0 e` (in `Checker.lean`) read the signs of the coefficients of the
polynomial `e` in `z₀ … z₄` off one integer. Here `zᵢ = tᵢ / (1 - tᵢ)`, so that
`∏ (1 - tᵢ)^{dᵢ} · e(z)` is `e` in tensor Bernstein form; it extends continuously to the closed
cube, where it is nonnegative (positive) once the coefficients are.
-/

namespace Noperts.Triakis.FD

/-- The real value of a polynomial expression. -/
noncomputable def Ex.real (z : ℕ → ℝ) : Ex → ℝ
  | .c k => k
  | .aff i lo w => lo + w * z i
  | .add a b => a.real z + b.real z
  | .mul a b => a.real z * b.real z
  | .smul k a => k * a.real z

/-- A continuous function that is the Bernstein form of `e` on the half-open cube is
nonnegative on the closed cube when `e.nonneg`. -/
theorem Ex.nonneg_sound {e : Ex} (he : e.nonneg = true) (F : (ℕ → ℝ) → ℝ) (hF : Continuous F)
    (h : ∀ t : ℕ → ℝ, (∀ i < 5, 0 ≤ t i ∧ t i < 1) →
      F t = (∏ i ∈ Finset.range 5, (1 - t i) ^ e.deg i) * e.real (fun i => t i / (1 - t i))) :
    ∀ t : ℕ → ℝ, (∀ i < 5, 0 ≤ t i ∧ t i ≤ 1) → 0 ≤ F t := by
  sorry

/-- … and positive when `e.pos j0`, except possibly (if `j0`) on the face `t₀ = 0`. -/
theorem Ex.pos_sound {e : Ex} {j0 : Bool} (he : e.pos j0 = true) (F : (ℕ → ℝ) → ℝ)
    (hF : Continuous F)
    (h : ∀ t : ℕ → ℝ, (∀ i < 5, 0 ≤ t i ∧ t i < 1) →
      F t = (∏ i ∈ Finset.range 5, (1 - t i) ^ e.deg i) * e.real (fun i => t i / (1 - t i))) :
    ∀ t : ℕ → ℝ, (∀ i < 5, 0 ≤ t i ∧ t i ≤ 1) → (j0 = true → 0 < t 0) → 0 < F t := by
  sorry

end Noperts.Triakis.FD
