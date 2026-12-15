module

public import Noperts.Triakis.FD.CornerData
public import Noperts.Triakis.FD.CornerSupport
public import Noperts.Triakis.FD.TreeSound

public section

/-!
# The corner view without subdivision tables

The support inequalities and one flip inequality contradict the polynomial
identities in `CornerData`. This includes exact alignment and the view (1,1,0).
-/

namespace Noperts.Triakis.FD

namespace Corner

open FlipPrune

/-- With d = bt - cs the fourth (zero-based) flip gives
2(1+d)² ≤ 2 + 2s² + t². Drop the square 2d². -/
theorem flip_nonneg {P : AtlasPose ℝ} {x : Point} {m : ℝ}
    (hp : AtPoint P x m) (hf : P.FlipReduced) : 0 ≤ flip.real x := by
  have hn := view_norm_sq P
  have hh := flipForm_sq_le_of_flipReduced hf 4
  rw [hp.v0, hp.v1, hp.v2] at hn
  simp [flipForm, flipCoeff_4, Fin.sum_univ_three, hp.v0, hp.v1, hp.v2,
    hp.rx, hp.ry, hp.rz] at hh
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hp.pos)
  simp [flip, s, t, b, c, Ex.real]
  linarith only [hn, hh, sq_nonneg (m * (x 3 * x 1 - x 4 * x 0))]

theorem choose_sign (x : Point) (e : Ex) : ∃ p, (signed p e).real x = |e.real x| := by
  rcases le_total 0 (e.real x) with h | h
  · exact ⟨true, (abs_of_nonneg h).symm⟩
  · exact ⟨false, by simp [signed, abs_of_nonpos h]⟩

theorem impossible {x : Point} (hx : ∀ i, 5 ≤ i → x i = 0) (h : Bounds x)
    (ha : 4 * |x 2| ≤ 1) (hb : 4 * |x 3| ≤ 1) (hc : 4 * |x 4| ≤ 1)
    (hf : 0 ≤ flip.real x) {high : Bool} (hs : Sector x high)
    (hg : Identity.Positive x (gaps high)) : False := by
  obtain ⟨pa, ea⟩ := choose_sign x a
  obtain ⟨pb, eb⟩ := choose_sign x b
  obtain ⟨pc, ec⟩ := choose_sign x c
  obtain ⟨extra, ee⟩ := choose_sign x (22*b - 9*signed pc c)
  obtain ⟨cert, he⟩ := certificates high pa pb pc extra
  refine Identity.absurd_of_check hx ?_ hg cert he
  have hs0 : 0 ≤ (if high then s else t).real x := by
    cases high <;> simp [s, t, Ex.real, h.s0, h.t0]
  have hs1 : 0 ≤ (signed high (11*t - 9*s)).real x := by
    cases high <;> norm_num [Sector, signed, s, t, Ex.real] at hs ⊢ <;> linarith
  have he' : 0 ≤ (signed extra (22*b - 9*signed pc c)).real x := ee.symm ▸ abs_nonneg _
  simp only [Identity.Nonneg, factors, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨hs0, hs1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, he', hf⟩
  all_goals simp only [real_sub, real_mul, ea, eb, ec]
  all_goals norm_num [a, b, c, s, t, Ex.real]
  all_goals linarith [h.s1, h.t1]

end Corner

open Corner in
theorem corner_good : CornerGood := by
  intro p q r hs ht hr P hP hred o hru
  obtain ⟨hq, hqp, hp⟩ := chamber_pq hP hred.1
  obtain ⟨hv, hv1, hv2, h0, h1, h2⟩ := hP
  have hd : 0 < 1 + p := by linarith
  let x : Point := fun i => match i with
    | 0 => (1 - p) / (1 + p)
    | 1 => 2 * q / (1 + p)
    | 2 => (P.x + P.y) / 2
    | 3 => (P.x - P.y) / 2
    | 4 => P.z
    | _ => 0
  have hx : ∀ i, 5 ≤ i → x i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm]; rfl
  have hpoint : AtPoint P x (P.view 0 * (1+p) / 2) := by
    refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, rfl⟩
    all_goals simp only [x, hv1, hv2]; field_simp
    all_goals ring
  have h : Bounds x := by
    constructor
    · exact div_nonneg (by linarith : 0 ≤ 1 - p) hd.le
    · exact div_nonneg (by positivity : 0 ≤ 2 * q) hd.le
    · simp only [x]; field_simp; linarith
    · simp only [x]; field_simp; linarith
  obtain ⟨high, hh⟩ : ∃ high, Sector x high := by
    rcases le_or_gt (9*x 0) (11*x 1) with hh | hh
    · exact ⟨true, hh⟩
    · exact ⟨false, hh⟩
  apply impossible hx h _ _ _ (flip_nonneg hpoint hred.2.2) hh (gaps_positive hpoint hru h hh)
  all_goals
    simp only [x, h0, h1, h2]
    have a0 := le_abs_self (r 0)
    have a1 := le_abs_self (r 1)
    have b0 := neg_le_abs (r 0)
    have b1 := neg_le_abs (r 1)
    first | exact hr 2 | rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 4), abs_le]
  all_goals constructor <;> linarith [hr 0, hr 1]

end Noperts.Triakis.FD
