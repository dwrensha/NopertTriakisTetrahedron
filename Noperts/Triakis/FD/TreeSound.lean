module

public import Noperts.Triakis.FD.DomSound
public import Noperts.Triakis.IsNotRupert

@[expose] public section

/-!
# Soundness of the fixed-direction trees, and the main theorem

`Tree.check_sound`: a checked tree covers its box. `reduced_good`: if every root has a checked
tree, no reduced atlas pose is Rupert (the corner claim is the existing `CornerCovered`).
`not_rupert_of_fd`: the triakis tetrahedron is not Rupert.
-/

namespace Noperts.Triakis.FD

open DP
open CayleyAtlas
open AtlasProjectiveSolutionTree
open AtlasProjectiveView

/-- The square around the edge-on view, at small Cayley vectors, is covered. -/
def EdgeGood : Prop :=
  ∀ (p q : ℝ) (r : Fin 3 → ℝ), |p - edgeP| ≤ edgeS → |q - edgeP| ≤ edgeS →
    (∀ i, |r i| ≤ edgeS) → GoodAt p q r

/-! ### Holes -/

theorem cR_abs_le {b : Box} {x : ℕ → ℝ} (h2 : |x 2| ≤ 1) (h3 : |x 3| ≤ 1) (i : Fin 3) :
    |b.cR x i| ≤ 1 := by
  have hs : |Box.faceSgn b.face| = 1 := by unfold Box.faceSgn; split <;> simp
  simp only [Box.cR]
  rcases b.face / 2 with _ | _ | j <;> fin_cases i <;> simp [hs, h2, h3]

theorem holeOK_sound (hcorner : CornerCovered) {b : Box} (hedge : b.vc = 0 → EdgeGood) {k : ℕ}
    (hok : holeOK b k = true) {x : ℕ → ℝ} (hx : b.InBox x) : b.Good x := by
  unfold holeOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨hvc, hjt⟩, hc⟩, hk⟩ := hok
  obtain ⟨hl2, hh2, hl3, hh3, hl4⟩ := hc
  have hb := fun i (hi : i < 5) => hx i hi
  obtain ⟨h0l, h0h⟩ := hb 0 (by norm_num)
  obtain ⟨h1l, h1h⟩ := hb 1 (by norm_num)
  obtain ⟨h2l, h2h⟩ := hb 2 (by norm_num)
  obtain ⟨h3l, h3h⟩ := hb 3 (by norm_num)
  obtain ⟨h4l, h4h⟩ := hb 4 (by norm_num)
  have c2 : |x 2| ≤ 1 := by
    rw [abs_le]; constructor
    · have : (-1 : ℝ) ≤ b.l 2 := by exact_mod_cast hl2
      linarith
    · have : (b.h 2 : ℝ) ≤ 1 := by exact_mod_cast hh2
      linarith
  have c3 : |x 3| ≤ 1 := by
    rw [abs_le]; constructor
    · have : (-1 : ℝ) ≤ b.l 3 := by exact_mod_cast hl3
      linarith
    · have : (b.h 3 : ℝ) ≤ 1 := by exact_mod_cast hh3
      linarith
  have hρ0 : (0 : ℝ) ≤ x 4 := le_trans (by exact_mod_cast hl4) h4l
  have hpx : b.pR x = x 0 := by simp [Box.pR, hvc]
  have hqx : b.qR x = x 1 := by simp [Box.qR, hvc]
  have hρx : b.ρR x = x 4 := by simp [Box.ρR, hjt]
  have hr : ∀ i, |b.rR x i| ≤ x 4 := by
    intro i
    simp only [Box.rR, hρx, abs_mul, abs_of_nonneg hρ0]
    exact mul_le_of_le_one_right hρ0 (cR_abs_le c2 c3 i)
  match k, hk with
  | 0, hk =>
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hk
    obtain ⟨hS, hT, hρe, hl0, hl1, hh0⟩ := hk
    intro P hP hred offset
    have hpq := chamber_pq hP hred.1
    obtain ⟨hv0, hv1, hv2, hPx, hPy, hPz⟩ := hP
    have hscale : 1 ≤ viewScale 0 P := by
      apply one_le_viewScale_of_sign
      intro c
      have h := hred.1
      obtain ⟨a, b', c'⟩ := h
      fin_cases c <;> simp [rootSign, viewVector_eq_view] <;> linarith
    have hσ : viewScale 0 P = P.view 0 * (1 + b.pR x + b.qR x) := by
      simp [viewScale, rootSign, Fin.sum_univ_three, viewVector_eq_view, hv1, hv2]; ring
    have hnv : ∀ c, normalizedView 0 P c = P.view c / viewScale 0 P := by
      intro c; simp [normalizedView, viewVector_eq_view]
    have hden : 0 < 1 + b.pR x + b.qR x := by linarith [hpq.1, hpq.2.1]
    have hS' : normalizedView 0 P 0 - normalizedView 0 P 1 =
        (1 - b.pR x) / (1 + b.pR x + b.qR x) := by
      rw [hnv, hnv, hσ, hv1]; field_simp
    have hT' : 2 * normalizedView 0 P 2 = 2 * b.qR x / (1 + b.pR x + b.qR x) := by
      rw [hnv, hσ, hv2]; field_simp
    have hl0' : (0 : ℝ) ≤ b.l 0 := by exact_mod_cast hl0
    have hl1' : (0 : ℝ) ≤ b.l 1 := by exact_mod_cast hl1
    have hS'' : ((1 - b.l 0) / (1 + b.l 0 + b.l 1) : ℝ) ≤ cornerEps := by exact_mod_cast hS
    have hT'' : (2 * b.h 1 / (1 + b.l 0 + b.h 1) : ℝ) ≤ cornerEps := by exact_mod_cast hT
    have hρe' : (b.h 4 : ℝ) ≤ cornerEps := by exact_mod_cast hρe
    rw [hpx, hqx] at hS' hT' hden hpq
    have hE : ∀ i, |b.rR x i| ≤ cornerEps := fun i => le_trans (hr i) (le_trans h4h hρe')
    apply CornerCoverage.corner_not_rupert cornerEps hcorner.1 hcorner.2 P hred.2.2 hscale
    · rw [hS']; apply div_nonneg <;> linarith
    · rw [hS']
      refine le_trans ?_ hS''
      rw [div_le_div_iff₀ hden (by linarith)]
      nlinarith
    · rw [hT']; apply div_nonneg <;> linarith
    · rw [hT']
      refine le_trans ?_ hT''
      rw [div_le_div_iff₀ hden (by linarith)]
      nlinarith
    · rw [hPx, hPy]
      have := hE 0; have := hE 1
      rw [abs_le] at *; constructor <;> linarith
    · rw [hPx, hPy]
      have := hE 0; have := hE 1
      rw [abs_le] at *; constructor <;> linarith
    · rw [hPz]; exact hE 2
  | 1, hk =>
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hk
    obtain ⟨hl0, hh0, hl1, hh1, hh4⟩ := hk
    apply hedge hvc
    · rw [hpx, abs_le]; constructor
      · have : ((edgeP - edgeS : ℚ) : ℝ) ≤ b.l 0 := by exact_mod_cast hl0
        push_cast at this; linarith
      · have : (b.h 0 : ℝ) ≤ ((edgeP + edgeS : ℚ) : ℝ) := by exact_mod_cast hh0
        push_cast at this; linarith
    · rw [hqx, abs_le]; constructor
      · have : ((edgeP - edgeS : ℚ) : ℝ) ≤ b.l 1 := by exact_mod_cast hl1
        push_cast at this; linarith
      · have : (b.h 1 : ℝ) ≤ ((edgeP + edgeS : ℚ) : ℝ) := by exact_mod_cast hh1
        push_cast at this; linarith
    · intro i
      have : (b.h 4 : ℝ) ≤ edgeS := by exact_mod_cast hh4
      exact le_trans (hr i) (le_trans h4h this)

/-! ### Trees -/

theorem getD_set_cases (l : List ℚ) (i j : ℕ) (m : ℚ) :
    (l.set i m).getD j 0 = l.getD j 0 ∨ (j = i ∧ (l.set i m).getD j 0 = m) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · right; simp [hl]
    · left; simp [hl]
  · left; simp [h]

theorem inBox_split {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) (i : ℕ) :
    (b.split i).1.InBox x ∨ (b.split i).2.InBox x := by
  set m := (b.l i + b.h i) / 2 with hm
  rcases le_total (x i) m with h | h
  · left
    intro j hj
    obtain ⟨h1, h2⟩ := hx j hj
    refine ⟨h1, ?_⟩
    show x j ≤ ((b.hi.set i m).getD j 0 : ℚ)
    rcases getD_set_cases b.hi i j m with e | ⟨rfl, e⟩
    · rw [e]; exact h2
    · rw [e]; exact h
  · right
    intro j hj
    obtain ⟨h1, h2⟩ := hx j hj
    refine ⟨?_, h2⟩
    show (((b.lo.set i m).getD j 0 : ℚ) : ℝ) ≤ x j
    rcases getD_set_cases b.lo i j m with e | ⟨rfl, e⟩
    · rw [e]; exact h1
    · rw [e]; exact h

/-- Every point of the box is good. -/
def BoxGood (b : Box) : Prop := ∀ x, b.InBox x → b.Good x

theorem Tree.check_sound (hcorner : CornerCovered) :
    ∀ (t : Tree) (b : Box), (b.vc = 0 → EdgeGood) → (∀ b' ∈ t.exts b, BoxGood b') →
      t.check b = true → BoxGood b
  | .split i l r, b, hedge, hext, hok, x, hx => by
    simp only [Tree.check, Bool.and_eq_true] at hok
    obtain ⟨⟨-, hl⟩, hr⟩ := hok
    simp only [Tree.exts, List.mem_append] at hext
    rcases inBox_split hx i with h | h
    · exact Tree.check_sound hcorner l (b.split i).1 hedge (fun b' hb => hext b' (Or.inl hb))
        hl x h
    · exact Tree.check_sound hcorner r (b.split i).2 hedge (fun b' hb => hext b' (Or.inr hb))
        hr x h
  | .hole k, b, hedge, _, hok, x, hx => holeOK_sound hcorner hedge hok hx
  | .dom k, b, _, _, hok, x, hx => domOK_sound hok hx
  | .cert ts, b, _, _, hok, x, hx => certOKH_sound hok hx
  | .fail, b, _, _, hok, _, _ => by simp [Tree.check] at hok
  | .ext, b, _, hext, _, x, hx => hext b (by simp [Tree.exts]) x hx


/-! ### Coverage of the reduced domain by the roots -/

def plainRoot (f : ℕ) : Box :=
  { face := f, vc := 0, jt := 0, lo := [0, 0, -1, -1, 0], hi := [1, 1, 1, 1, 1] }

def jointRoot (f k jt : ℕ) : Box :=
  { face := f, vc := 1 + k, jt, lo := [0, -1, -1, -1, 0], hi := [edgeS, 1, 1, 1, 1] }

theorem plainRoot_mem {f : ℕ} (hf : f < 6) : plainRoot f ∈ roots := by
  simp only [roots, List.mem_flatMap, List.mem_range, List.mem_cons]
  exact ⟨f, hf, Or.inl rfl⟩

theorem jointRoot_mem {f k jt : ℕ} (hf : f < 6) (hk : k < 4) (hjt : jt = 1 ∨ jt = 2) :
    jointRoot f k jt ∈ roots := by
  simp only [roots, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map]
  refine ⟨f, hf, Or.inr ⟨k, hk, ?_⟩⟩
  rcases hjt with rfl | rfl <;> simp [jointRoot]

/-- Every root has a checked tree. -/
def RootsOK : Prop := ∀ b ∈ roots, ∃ t : Tree, t.check b = true ∧ t.exts b = []

/-- A nonzero Cayley vector divided by its max norm lies on a face. -/
theorem face_data (r : Fin 3 → ℝ) (hρ : 0 < max (max |r 0| |r 1|) |r 2|) :
    ∃ f < 6, ∃ ca cb : ℝ, |ca| ≤ 1 ∧ |cb| ≤ 1 ∧ ∀ (bx : Box) (x : ℕ → ℝ), bx.face = f →
      x 2 = ca → x 3 = cb → ∀ i, max (max |r 0| |r 1|) |r 2| * bx.cR x i = r i := by
  obtain ⟨face, hface⟩ := CornerHandoff.exists_face3 (r 0) (r 1) (r 2) hρ
  set ρ := max (max |r 0| |r 1|) |r 2| with hρdef
  have hr : ∀ k : Fin 3, ![r 0, r 1, r 2] k = r k := by intro k; fin_cases k <;> rfl
  have hv : ∀ k : Fin 3, |r k / ρ| ≤ 1 := fun k => by simpa [hr] using (hface k).1
  have hs0 : r ⟨face.val / 2, by omega⟩ / ρ = CornerHandoff.faceSign face.val := by
    simpa [hr] using (hface ⟨face.val / 2, by omega⟩).2 rfl
  have hρ0 : ρ ≠ 0 := hρ.ne'
  fin_cases face
  · refine ⟨0, by norm_num, r 1 / ρ, r 2 / ρ, hv 1, hv 2, ?_⟩
    intro bx x hb h2 h3 i
    have hs := hs0
    simp only [Box.cR, hb, Box.faceSgn, CornerHandoff.faceSign] at hs ⊢
    norm_num at hs ⊢
    (try rw [div_eq_iff hρ0] at hs)
    fin_cases i <;> simp [h2, h3] <;> (try field_simp) <;> linarith
  · refine ⟨1, by norm_num, r 1 / ρ, r 2 / ρ, hv 1, hv 2, ?_⟩
    intro bx x hb h2 h3 i
    have hs := hs0
    simp only [Box.cR, hb, Box.faceSgn, CornerHandoff.faceSign] at hs ⊢
    norm_num at hs ⊢
    (try rw [div_eq_iff hρ0] at hs)
    fin_cases i <;> simp [h2, h3] <;> (try field_simp) <;> linarith
  · refine ⟨2, by norm_num, r 0 / ρ, r 2 / ρ, hv 0, hv 2, ?_⟩
    intro bx x hb h2 h3 i
    have hs := hs0
    simp only [Box.cR, hb, Box.faceSgn, CornerHandoff.faceSign] at hs ⊢
    norm_num at hs ⊢
    (try rw [div_eq_iff hρ0] at hs)
    fin_cases i <;> simp [h2, h3] <;> (try field_simp) <;> linarith
  · refine ⟨3, by norm_num, r 0 / ρ, r 2 / ρ, hv 0, hv 2, ?_⟩
    intro bx x hb h2 h3 i
    have hs := hs0
    simp only [Box.cR, hb, Box.faceSgn, CornerHandoff.faceSign] at hs ⊢
    norm_num at hs ⊢
    (try rw [div_eq_iff hρ0] at hs)
    fin_cases i <;> simp [h2, h3] <;> (try field_simp) <;> linarith
  · refine ⟨4, by norm_num, r 0 / ρ, r 1 / ρ, hv 0, hv 1, ?_⟩
    intro bx x hb h2 h3 i
    have hs := hs0
    simp only [Box.cR, hb, Box.faceSgn, CornerHandoff.faceSign] at hs ⊢
    norm_num at hs ⊢
    (try rw [div_eq_iff hρ0] at hs)
    fin_cases i <;> simp [h2, h3] <;> (try field_simp) <;> linarith
  · refine ⟨5, by norm_num, r 0 / ρ, r 1 / ρ, hv 0, hv 1, ?_⟩
    intro bx x hb h2 h3 i
    have hs := hs0
    simp only [Box.cR, hb, Box.faceSgn, CornerHandoff.faceSign] at hs ⊢
    norm_num at hs ⊢
    (try rw [div_eq_iff hρ0] at hs)
    fin_cases i <;> simp [h2, h3] <;> (try field_simp) <;> linarith

theorem side_data (dp dq : ℝ) : ∃ k < 4, ∃ u : ℝ, |u| ≤ 1 ∧
    max |dp| |dq| * Box.sideP k u = dp ∧ max |dp| |dq| * Box.sideQ k u = dq := by
  by_cases hle : |dq| ≤ |dp|
  · have hs : max |dp| |dq| = |dp| := max_eq_left hle
    rw [hs]
    by_cases h0 : dp = 0
    · have : dq = 0 := by rw [h0, abs_zero] at hle; exact abs_nonpos_iff.mp hle
      exact ⟨0, by norm_num, 0, by simp, by simp [h0], by simp [this, Box.sideQ]⟩
    rcases le_or_gt 0 dp with hp | hp
    · refine ⟨0, by norm_num, dq / dp, ?_, ?_, ?_⟩
      · rw [abs_div, div_le_one (abs_pos.mpr h0)]; exact hle
      · simp [Box.sideP, abs_of_nonneg hp]
      · simp only [Box.sideQ, abs_of_nonneg hp]; field_simp
    · refine ⟨1, by norm_num, dq / -dp, ?_, ?_, ?_⟩
      · rw [abs_div, abs_neg, div_le_one (abs_pos.mpr h0)]; exact hle
      · simp [Box.sideP, abs_of_neg hp]
      · simp only [Box.sideQ, abs_of_neg hp]
        have : -dp ≠ 0 := neg_ne_zero.mpr h0
        field_simp
  · push Not at hle
    have hs : max |dp| |dq| = |dq| := max_eq_right hle.le
    rw [hs]
    have h0 : dq ≠ 0 := fun h => by rw [h, abs_zero] at hle; exact absurd hle (not_lt.mpr (abs_nonneg _))
    rcases le_or_gt 0 dq with hq | hq
    · refine ⟨2, by norm_num, dp / dq, ?_, ?_, ?_⟩
      · rw [abs_div, div_le_one (abs_pos.mpr h0)]; exact hle.le
      · simp only [Box.sideP, abs_of_nonneg hq]; field_simp
      · simp [Box.sideQ, abs_of_nonneg hq]
    · refine ⟨3, by norm_num, dp / -dq, ?_, ?_, ?_⟩
      · rw [abs_div, abs_neg, div_le_one (abs_pos.mpr h0)]; exact hle.le
      · simp only [Box.sideP, abs_of_neg hq]
        have : -dq ≠ 0 := neg_ne_zero.mpr h0
        field_simp
      · simp [Box.sideQ, abs_of_neg hq]

theorem max_abs_le_sum (r : Fin 3 → ℝ) :
    max (max |r 0| |r 1|) |r 2| ≤ |r 0| + |r 1| + |r 2| := by
  apply max_le (max_le ?_ ?_) ?_ <;> linarith [abs_nonneg (r 0), abs_nonneg (r 1), abs_nonneg (r 2)]

theorem max_abs_pos {r : Fin 3 → ℝ} (hz : ¬ ∀ i, r i = 0) : 0 < max (max |r 0| |r 1|) |r 2| := by
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  have := abs_pos.mpr hi
  fin_cases i
  · exact lt_of_lt_of_le this (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact lt_of_lt_of_le this (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact lt_of_lt_of_le this (le_max_right _ _)

/-- The joint roots (around the edge-on view) are covered. -/
def JointGood : Prop :=
  ∀ f < 6, ∀ k < 4, ∀ jt, (jt = 1 ∨ jt = 2) → BoxGood (jointRoot f k jt)

/-- The plain roots are covered. -/
def PlainGood : Prop := ∀ f < 6, BoxGood (plainRoot f)

theorem edge_good (hjoint : JointGood) : EdgeGood := by
  intro p q r hp hq hr
  by_cases hz : ∀ i, r i = 0
  · exact goodAt_of_zero hz
  have hρ := max_abs_pos hz
  set ρ := max (max |r 0| |r 1|) |r 2| with hρdef
  have hρs : ρ ≤ edgeS := max_le (max_le (hr 0) (hr 1)) (hr 2)
  obtain ⟨f, hf, ca, cb, hca, hcb, hc⟩ := face_data r hρ
  obtain ⟨k, hk, u, hu, hsp, hsq⟩ := side_data (p - edgeP) (q - edgeP)
  set sv := max |p - edgeP| |q - edgeP| with hsv
  have hs0 : 0 ≤ sv := le_trans (abs_nonneg _) (le_max_left _ _)
  have hss : sv ≤ edgeS := max_le hp hq
  -- the joint chart and its point
  let jt := if sv ≤ ρ then 1 else 2
  let x0 := if sv ≤ ρ then ρ else sv
  let x4 := if sv ≤ ρ then sv / ρ else ρ / sv
  let x : ℕ → ℝ := fun i => match i with | 0 => x0 | 1 => u | 2 => ca | 3 => cb | _ => x4
  let b := jointRoot f k jt
  have hsR : b.sR x = sv ∧ b.ρR x = ρ := by
    by_cases h : sv ≤ ρ
    · refine ⟨?_, ?_⟩ <;> simp [b, jointRoot, jt, Box.sR, Box.ρR, x, x0, x4, h] <;> field_simp
    · have hsv0 : sv ≠ 0 := by intro h0; rw [h0] at h; exact h hρ.le
      refine ⟨?_, ?_⟩ <;> simp [b, jointRoot, jt, Box.sR, Box.ρR, x, x0, x4, h] <;> field_simp
  have hx : b.InBox x := by
    intro i hi
    have hu' := abs_le.mp hu
    have hca' := abs_le.mp hca
    have hcb' := abs_le.mp hcb
    have hes : (0 : ℝ) < edgeS := by norm_num [edgeS]
    interval_cases i <;> simp only [b, jointRoot, Box.l, Box.h, List.getD_cons_zero,
      List.getD_cons_succ, x, x0, x4] <;> push_cast <;> refine ⟨?_, ?_⟩ <;>
      (try split_ifs with h) <;> (try linarith)
    all_goals first
      | exact div_nonneg hs0 hρ.le
      | exact div_nonneg hρ.le hs0
      | exact (div_le_one hρ).mpr ‹sv ≤ ρ›
      | (have h' : ρ < sv := lt_of_not_ge ‹¬sv ≤ ρ›
         exact (div_le_one (lt_of_le_of_lt hρ.le h')).mpr h'.le)
  have hgood := hjoint f hf k hk jt (by simp only [jt]; split_ifs <;> simp) x hx
  have hvc : b.vc = 1 + k := rfl
  have hpx : b.pR x = p := by
    rw [Box.pR, if_neg (by omega), hvc, Nat.add_sub_cancel_left, hsR.1]
    show (edgeP : ℝ) + sv * Box.sideP k u = p
    linarith
  have hqx : b.qR x = q := by
    rw [Box.qR, if_neg (by omega), hvc, Nat.add_sub_cancel_left, hsR.1]
    show (edgeP : ℝ) + sv * Box.sideQ k u = q
    linarith
  have hrx : b.rR x = r := by
    funext i
    simp only [Box.rR, hsR.2]
    exact hc b x rfl rfl rfl i
  rw [Box.Good, hpx, hqx, hrx] at hgood
  exact hgood

theorem point_good (hplain : PlainGood) {p q : ℝ} {r : Fin 3 → ℝ}
    (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1) (hoct : |r 0| + |r 1| + |r 2| ≤ 1) :
    GoodAt p q r := by
  by_cases hz : ∀ i, r i = 0
  · exact goodAt_of_zero hz
  have hρ := max_abs_pos hz
  set ρ := max (max |r 0| |r 1|) |r 2| with hρdef
  have hρ1 : ρ ≤ 1 := le_trans (max_abs_le_sum r) hoct
  obtain ⟨f, hf, ca, cb, hca, hcb, hc⟩ := face_data r hρ
  let x : ℕ → ℝ := fun i => match i with | 0 => p | 1 => q | 2 => ca | 3 => cb | _ => ρ
  have hx : (plainRoot f).InBox x := by
    intro i hi
    have hca' := abs_le.mp hca
    have hcb' := abs_le.mp hcb
    interval_cases i <;> simp only [plainRoot, Box.l, Box.h, x] <;> norm_num <;>
      constructor <;> linarith
  have hgood := hplain f hf x hx
  have hrx : (plainRoot f).rR x = r := by
    funext i
    exact hc (plainRoot f) x rfl rfl rfl i
  rw [Box.Good, hrx] at hgood
  simpa [Box.pR, Box.qR, plainRoot, x] using hgood

theorem reduced_good (hplain : PlainGood) (P : AtlasPose ℝ)
    (hred : P.Reduced) (offset : ℝ²) :
    ¬ RupertPose (P.matrixPoseWithOffset 0 offset) exactPolyhedron.hull := by
  have hv0 := view_pos hred.1
  let p := P.view 1 / P.view 0
  let q := P.view 2 / P.view 0
  have hP : Matches P p q ![P.x, P.y, P.z] :=
    ⟨hv0, by simp only [p]; field_simp, by simp only [q]; field_simp, rfl, rfl, rfl⟩
  have hpq := chamber_pq hP hred.1
  apply point_good hplain hpq.1 hpq.2.1 hpq.2.2 ?_ P hP hred offset
  simpa [AtlasPose.InOctahedron] using hred.2.1

/-- The triakis tetrahedron is not Rupert once the plain roots are covered. -/
theorem not_rupert_of_plainGood (hplain : PlainGood) : ¬ IsRupert exactVerts := by
  intro hrupert
  have hset : IsRupertSet (convexHull ℝ exactVerts) :=
    (rupert_iff_rupert_set exactVerts).mp hrupert
  rw [← exactPolyhedron_hull] at hset
  obtain ⟨inner, innerSO3, offset, outer, outerSO3, hshadow⟩ := hset
  let p : MatrixPose := MatrixPose.mk ⟨inner, innerSO3⟩ ⟨outer, outerSO3⟩ offset
  have hp : RupertPose p exactPolyhedron.hull := by
    change closure (innerShadow p _) ⊆ interior (outerShadow p _)
    rw [p.inner_shadow_lemma, outerShadow]
    repeat rw [← proj_xy_eq_proj_xyL]
    exact hshadow
  obtain ⟨p', hred, hrupert'⟩ := exists_reduced_rupert p hp
  obtain ⟨q, -, hqred, off, hq⟩ := exists_reduced_atlas_pose p' hred hrupert'
  exact reduced_good hplain q hqred off hq

/-- The plain roots are covered once their trees check, given the joint roots. -/
theorem plainGood_of (hcorner : CornerCovered) (hjoint : JointGood)
    (h : ∀ f < 6, ∃ t : Tree, (∀ b' ∈ t.exts (plainRoot f), BoxGood b') ∧
      t.check (plainRoot f) = true) : PlainGood := by
  intro f hf
  obtain ⟨t, hext, hok⟩ := h f hf
  exact Tree.check_sound hcorner t _ (fun _ => edge_good hjoint) hext hok

theorem jointGood_of (hcorner : CornerCovered)
    (h : ∀ f < 6, ∀ k < 4, ∀ jt, (jt = 1 ∨ jt = 2) → ∃ t : Tree,
      (∀ b' ∈ t.exts (jointRoot f k jt), BoxGood b') ∧ t.check (jointRoot f k jt) = true) :
    JointGood := by
  intro f hf k hk jt hjt
  obtain ⟨t, hext, hok⟩ := h f hf k hk jt hjt
  exact Tree.check_sound hcorner t _ (fun h => absurd h (by simp [jointRoot])) hext hok

/-- **The triakis tetrahedron is not Rupert**, given checked fixed-direction trees for the 54
roots and the existing corner tables. -/
theorem not_rupert_of_fd (hroots : RootsOK) (hcorner : CornerCovered) :
    ¬ IsRupert exactVerts := by
  have hj : JointGood := jointGood_of hcorner fun f hf k hk jt hjt => by
    obtain ⟨t, hok, hex⟩ := hroots _ (jointRoot_mem hf hk hjt)
    exact ⟨t, by simp [hex], hok⟩
  refine not_rupert_of_plainGood (plainGood_of hcorner hj fun f hf => ?_)
  obtain ⟨t, hok, hex⟩ := hroots _ (plainRoot_mem hf)
  exact ⟨t, by simp [hex], hok⟩

/-! ### Chunks -/

theorem follow_vc : ∀ (b : Box) (p : Path), (b.follow p).vc = b.vc
  | b, [] => rfl
  | b, (i, up) :: p => by
    simp only [Box.follow]
    rw [follow_vc]
    cases up <;> rfl

theorem chunk_good (hcorner : CornerCovered) {b : Box} {p : Path} {t : Tree}
    (hedge : b.vc = 0 → EdgeGood) (h : chunkOK b p t = true) : BoxGood (b.follow p) := by
  simp only [chunkOK, Bool.and_eq_true, List.isEmpty_iff] at h
  exact Tree.check_sound hcorner t _ (by rw [follow_vc]; exact hedge) (by simp [h.2]) h.1

/-- A root covered by a skeleton tree whose `ext` leaves are covered. -/
theorem root_good (hcorner : CornerCovered) {b : Box} {t : Tree} {paths : List Path}
    (hedge : b.vc = 0 → EdgeGood) (hok : t.check b = true) (hexts : t.exts b = paths.map b.follow)
    (hpaths : ∀ p ∈ paths, BoxGood (b.follow p)) : BoxGood b := by
  apply Tree.check_sound hcorner t b hedge _ hok
  rw [hexts]
  intro b' hb'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb'
  exact hpaths p hp

end Noperts.Triakis.FD
