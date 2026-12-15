module

public import Noperts.Triakis.FD.CornerGeometry

@[expose] public section

/-!
# Supports of the two corner silhouettes

The supporting values are linear in s and t, even for the lines with variable
normals. For each line it suffices to check eight linear inequalities.
-/

namespace Noperts.Triakis.FD.Corner

variable {x : Point} {P : AtlasPose ℝ} {m : ℝ} {o : ℝ²}

structure Bounds (x : Point) : Prop where
  s0 : 0 ≤ x 0
  t0 : 0 ≤ x 1
  s1 : 4 * x 0 ≤ 1
  t1 : 4 * x 1 ≤ 1

def Sector (x : Point) (high : Bool) : Prop :=
  if high then 9 * x 0 ≤ 11 * x 1 else 11 * x 1 < 9 * x 0

section
variable (h : Bounds x)
include h

private theorem supports_bottom : Supports x 0 (-1) 20 := by
  obtain ⟨hs, ht, hs', ht'⟩ := h
  intro i
  fin_cases i <;> norm_num [dot3, lift, exactVertex, rationalVertex, toR3] <;> linarith

private theorem supports_left : Supports x (-31) 9 440 := by
  obtain ⟨hs, ht, hs', ht'⟩ := h
  intro i
  fin_cases i <;> norm_num [dot3, lift, exactVertex, rationalVertex, toR3] <;> linarith

private theorem supports_right : Supports x 31 9 440 := by
  obtain ⟨hs, ht, hs', ht'⟩ := h
  intro i
  fin_cases i <;> norm_num [dot3, lift, exactVertex, rationalVertex, toR3] <;> linarith

private theorem supports_top_right :
    Supports x (9 + 20*x 1) (11 - 20*x 0) (220 * (1 + x 1 - x 0)) := by
  obtain ⟨hs, ht, hs', ht'⟩ := h
  intro i
  fin_cases i <;> norm_num [dot3, lift, exactVertex, rationalVertex, toR3] <;> linarith

private theorem supports_high (hh : 9*x 0 ≤ 11*x 1) :
    Supports x (-9 - 20*x 1) (11 + 20*x 0) (220 * (1 + x 1 + x 0)) := by
  obtain ⟨hs, ht, hs', ht'⟩ := h
  intro i
  fin_cases i <;> norm_num [dot3, lift, exactVertex, rationalVertex, toR3] <;> linarith

private theorem supports_low (hl : 11*x 1 < 9*x 0) :
    Supports x (-9 + 20*x 1) (11 - 20*x 0) (220 * (1 - x 1 - x 0)) := by
  obtain ⟨hs, ht, hs', ht'⟩ := h
  intro i
  fin_cases i <;> norm_num [dot3, lift, exactVertex, rationalVertex, toR3] <;> linarith

private theorem supports_short (hl : 11*x 1 < 9*x 0) :
    Supports x (-x 1) (x 0) (20 * x 0) := by
  obtain ⟨hs, ht, hs', ht'⟩ := h
  intro i
  fin_cases i <;> norm_num [dot3, lift, exactVertex, rationalVertex, toR3] <;> linarith

end

private theorem v0 : exactVertex 0 = vertex 0 20 20 := by
  ext j; fin_cases j <;> norm_num [vertex, exactVertex, toR3, rationalVertex]

private theorem v1 : exactVertex 1 = vertex 20 (-20) 0 := by
  ext j; fin_cases j <;> norm_num [vertex, exactVertex, toR3, rationalVertex]

private theorem v2 : exactVertex 2 = vertex (-20) (-20) 0 := by
  ext j; fin_cases j <;> norm_num [vertex, exactVertex, toR3, rationalVertex]

private theorem v3 : exactVertex 3 = vertex 0 20 (-20) := by
  ext j; fin_cases j <;> norm_num [vertex, exactVertex, toR3, rationalVertex]

private theorem v5 : exactVertex 5 = vertex (-11) 11 0 := by
  ext j; fin_cases j <;> norm_num [vertex, exactVertex, toR3, rationalVertex]

private theorem v6 : exactVertex 6 = vertex 11 11 0 := by
  ext j; fin_cases j <;> norm_num [vertex, exactVertex, toR3, rationalVertex]

variable (hp : AtPoint P x m)
  (hr : RupertPose (P.matrixPoseWithOffset 0 o) exactPolyhedron.hull) (h : Bounds x)
include hp hr h

private theorem bottom_inside :
    ∀ z ∈ bottom, 0 < z.real x + shift P x o 0 1 := by
  have h0 : Inside x (shift P x o 1 0) (shift P x o 0 1) (contact 0 (-1) 20 (-20) 0) := by
    apply inside hp hr v1
    · norm_num [Ex.real]
    · norm_num [Ex.real]; exact supports_bottom h
  have h1 : Inside x (shift P x o 1 0) (shift P x o 0 1) (contact 0 (-1) (-20) (-20) 0) := by
    apply inside hp hr v2
    · norm_num [Ex.real]
    · norm_num [Ex.real]; exact supports_bottom h
  simp [Inside, contact, Ex.real] at h0 h1
  simp [bottom]
  constructor <;> linarith

private theorem right_inside :
    ∀ r ∈ right, 0 < r.X.real x ∧ 0 ≤ r.Y.real x ∧
      Inside x (shift P x o 1 0) (shift P x o 0 1) r := by
  have ht := h.t0
  have hs := h.s1
  simp only [right, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num [contact, Ex.real], by norm_num [contact, Ex.real], ?_⟩
    apply inside hp hr v1
    · norm_num [Ex.real]
    · norm_num [Ex.real]; exact supports_right h
  · refine ⟨by norm_num [contact, Ex.real], by norm_num [contact, Ex.real], ?_⟩
    apply inside hp hr v6
    · norm_num [Ex.real]
    · norm_num [Ex.real]; exact supports_right h
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · norm_num [contact, t, Ex.real]; linarith
    · norm_num [contact, s, Ex.real]; linarith
  · apply inside hp hr v6
    · norm_num [s, Ex.real]; linarith
    · norm_num [s, t, Ex.real]; convert supports_top_right h using 1; ring
  · apply inside hp hr v3
    · norm_num [s, Ex.real]; linarith
    · norm_num [s, t, Ex.real]; convert supports_top_right h using 1; ring
  · apply inside hp hr v0
    · norm_num [s, Ex.real]; linarith
    · norm_num [s, t, Ex.real]; convert supports_top_right h using 1; ring

set_option maxHeartbeats 800000 in
private theorem left_inside {high : Bool} (sector : Sector x high) :
    ∀ l ∈ left high, l.X.real x ≤ 0 ∧ 0 ≤ l.Y.real x ∧
      Inside x (shift P x o 1 0) (shift P x o 0 1) l := by
  have ht := h.t0
  have hs := h.s1
  have hs0 := h.s0
  have ht1 := h.t1
  simp only [left, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨by norm_num [contact, Ex.real], by norm_num [contact, Ex.real], ?_⟩
    apply inside hp hr v2
    · norm_num [Ex.real]
    · norm_num [Ex.real]; exact supports_left h
  · refine ⟨by norm_num [contact, Ex.real], by norm_num [contact, Ex.real], ?_⟩
    apply inside hp hr v5
    · norm_num [Ex.real]
    · norm_num [Ex.real]; exact supports_left h
  cases high <;> simp [Sector] at sector
  · simp only [Bool.false_eq_true, ite_false, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      refine ⟨?_, ?_, ?_⟩
      · norm_num [contact, t, Ex.real]; linarith
      · norm_num [contact, s, Ex.real]; linarith
    · apply inside hp hr v5
      · norm_num [s, Ex.real]; linarith
      · norm_num [s, t, Ex.real]; convert supports_low h sector using 1; ring
    · apply inside hp hr v3
      · norm_num [s, Ex.real]; linarith
      · norm_num [s, t, Ex.real]; convert supports_low h sector using 1; ring
    · apply inside hp hr v0
      · norm_num [s, Ex.real]; linarith
      · norm_num [s, t, Ex.real]; convert supports_low h sector using 1; ring
    · apply inside hp hr v3
      · norm_num [s, Ex.real]; linarith
      · norm_num [s, t, Ex.real]; convert supports_short h sector using 1; ring
    · apply inside hp hr v0
      · norm_num [s, Ex.real]; linarith
      · norm_num [s, t, Ex.real]; convert supports_short h sector using 1; ring
  · simp only [ite_true, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    refine ⟨?_, ?_, ?_⟩
    all_goals
      refine ⟨?_, ?_, ?_⟩
      · norm_num [contact, t, Ex.real]; linarith
      · norm_num [contact, s, Ex.real]; linarith
    · apply inside hp hr v5
      · norm_num [s, Ex.real]; linarith
      · norm_num [s, t, Ex.real]; convert supports_high h sector using 1; ring
    · apply inside hp hr v3
      · norm_num [s, Ex.real]; linarith
      · norm_num [s, t, Ex.real]; convert supports_high h sector using 1; ring
    · apply inside hp hr v0
      · norm_num [s, Ex.real]; linarith
      · norm_num [s, t, Ex.real]; convert supports_high h sector using 1; ring

theorem gaps_positive {high : Bool} (sector : Sector x high) : Identity.Positive x (gaps high) := by
  intro e he
  simp only [gaps, List.mem_flatMap, List.mem_map] at he
  obtain ⟨l, hl, r, hr', z, hz, rfl⟩ := he
  obtain ⟨lx, ly, li⟩ := left_inside hp hr h sector l hl
  obtain ⟨rx, ry, ri⟩ := right_inside hp hr h r hr'
  have zi := bottom_inside hp hr h z hz
  unfold Inside at li ri
  simp only [gap, real_sub, real_mul]
  linarith only [mul_lt_mul_of_pos_left li rx, mul_le_mul_of_nonpos_left ri.le lx,
    mul_nonneg (mul_nonneg rx.le ly) zi.le, mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg lx ry) zi.le]

end Noperts.Triakis.FD.Corner
