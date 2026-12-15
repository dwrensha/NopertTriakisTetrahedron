module

public import Noperts.Triakis.FD.Checker
public import Noperts.Triakis.FD.DPolySound
public import Noperts.Triakis.FD.FixedDir

@[expose] public section

/-!
# Semantics of the checker's charts

A point of a box is `x : ℕ → ℝ` with `loᵢ ≤ xᵢ ≤ hiᵢ` (`i < 5`); `Box.unit` maps it to the unit
cube, where the checker's polynomials are evaluated. `pR, qR, ρR, cR` are the real chart maps,
and the checker's polynomials evaluate to them (`eval_pq`, …) and to the Cayley numerator and
denominator of `r = ρ c` (`eval_N`, `eval_D`).
-/

namespace Noperts.Triakis.FD

open DP

namespace Box

def InBox (b : Box) (x : ℕ → ℝ) : Prop := ∀ i < 5, (b.l i : ℝ) ≤ x i ∧ x i ≤ b.h i

noncomputable def unit (b : Box) (x : ℕ → ℝ) : ℕ → ℝ := fun i =>
  if b.h i - b.l i = 0 then 0 else (x i - b.l i) / ((b.h i - b.l i : ℚ) : ℝ)

theorem unit_mem {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) :
    ∀ i < 5, 0 ≤ b.unit x i ∧ b.unit x i ≤ 1 := by
  intro i hi
  obtain ⟨h1, h2⟩ := hx i hi
  simp only [unit]
  split
  · simp
  · rename_i hne
    have hpos : (0 : ℝ) < ((b.h i - b.l i : ℚ) : ℝ) := by
      have : (b.l i : ℝ) ≤ b.h i := le_trans h1 h2
      have hne' : ((b.h i - b.l i : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne
      push_cast at hne' ⊢
      exact lt_of_le_of_ne (by linarith) (Ne.symm hne')
    push_cast at hpos ⊢
    constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_one hpos]; linarith

/-! ### The integer frame -/

theorem den_dvd_aux (f : ℕ → ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    acc ∣ l.foldl (fun a i => Nat.lcm a (f i)) acc ∧
      ∀ i ∈ l, f i ∣ l.foldl (fun a i => Nat.lcm a (f i)) acc
  | [], acc => by simp
  | i :: l, acc => by
    obtain ⟨h1, h2⟩ := den_dvd_aux f l (Nat.lcm acc (f i))
    refine ⟨dvd_trans (Nat.dvd_lcm_left _ _) h1, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact dvd_trans (Nat.dvd_lcm_right _ _) h1
    · exact h2 j h

theorem den_pos (b : Box) : 0 < b.den := by
  have : ∀ (l : List ℕ) (acc : ℕ), 0 < acc →
      0 < l.foldl (fun a i => Nat.lcm a (Nat.lcm (b.l i).den (b.h i).den)) acc := by
    intro l; induction l with
    | nil => intro acc h; simpa
    | cons i l ih =>
      intro acc h
      exact ih _ (Nat.lcm_pos h (Nat.lcm_pos (b.l i).den_pos (b.h i).den_pos))
  exact this _ 1 (by norm_num)

theorem den_dvd {b : Box} {i : ℕ} (hi : i < 5) :
    (b.l i).den ∣ b.den ∧ (b.h i).den ∣ b.den := by
  have h := (den_dvd_aux (fun i => Nat.lcm (b.l i).den (b.h i).den) (List.range 5) 1).2 i
    (List.mem_range.mpr hi)
  exact ⟨dvd_trans (Nat.dvd_lcm_left _ _) h, dvd_trans (Nat.dvd_lcm_right _ _) h⟩

theorem cast_scaled (q : ℚ) (d : ℕ) (h : q.den ∣ d) :
    ((q.num * ((d / q.den : ℕ) : ℤ) : ℤ) : ℝ) = (q : ℝ) * d := by
  have hq : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div h hq]
  rw [show (q : ℝ) = (q.num : ℝ) / q.den by exact_mod_cast (Rat.num_div_den q).symm]
  field_simp

theorem A_eq {b : Box} {i : ℕ} (hi : i < 5) : (b.A i : ℝ) = (b.l i : ℝ) * b.den :=
  cast_scaled _ _ (den_dvd hi).1

theorem B_eq {b : Box} {i : ℕ} (hi : i < 5) :
    (b.B i : ℝ) = ((b.h i : ℝ) - b.l i) * b.den := by
  simp only [B, Int.cast_sub]
  rw [cast_scaled _ _ (den_dvd hi).2, A_eq hi]; ring

/-! ### Real chart maps -/

noncomputable def sR (b : Box) (x : ℕ → ℝ) : ℝ :=
  match b.jt with
  | 0 => x 0
  | 1 => x 0 * x 4
  | _ => x 0

noncomputable def ρR (b : Box) (x : ℕ → ℝ) : ℝ :=
  match b.jt with
  | 0 => x 4
  | 1 => x 0
  | _ => x 0 * x 4

def sideP (k : ℕ) (u : ℝ) : ℝ := match k with | 0 => 1 | 1 => -1 | _ => u
def sideQ (k : ℕ) (u : ℝ) : ℝ := match k with | 0 => u | 1 => u | 2 => 1 | _ => -1

noncomputable def pR (b : Box) (x : ℕ → ℝ) : ℝ :=
  if b.vc = 0 then x 0 else edgeP + b.sR x * sideP (b.vc - 1) (x 1)

noncomputable def qR (b : Box) (x : ℕ → ℝ) : ℝ :=
  if b.vc = 0 then x 1 else edgeP + b.sR x * sideQ (b.vc - 1) (x 1)

def faceSgn (face : ℕ) : ℝ := if face % 2 = 0 then 1 else -1

noncomputable def cR (b : Box) (x : ℕ → ℝ) : Fin 3 → ℝ :=
  match b.face / 2 with
  | 0 => ![faceSgn b.face, x 2, x 3]
  | 1 => ![x 2, faceSgn b.face, x 3]
  | _ => ![x 2, x 3, faceSgn b.face]

/-- The Cayley vector `r = ρ c`. -/
noncomputable def rR (b : Box) (x : ℕ → ℝ) : Fin 3 → ℝ := fun k => b.ρR x * b.cR x k

/-- `31` around the edge-on view, `1` elsewhere. -/
noncomputable def kR (b : Box) : ℝ := (b.kappa : ℝ)

end Box

end Noperts.Triakis.FD
