module

public import Noperts.Triakis.FD.DPoly
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Semantics of `DP` and soundness of the Bernstein bound

`eval n p x` evaluates `p` at `x 0, x 1, …`. Every operation of `DPoly` is a ring operation
on values, and `lb_le_eval`: on the unit cube, `p ≥ lb n p`.
-/

namespace Noperts.Triakis.FD.DP

open Finset

/-- `x` without its first variable. -/
def tail (x : ℕ → ℝ) : ℕ → ℝ := fun i => x (i + 1)

noncomputable def eval : (n : ℕ) → DP n → (ℕ → ℝ) → ℝ
  | 0, a, _ => ((toZ a : ℤ) : ℝ)
  | n + 1, a, x => (toL a).foldr (fun c acc => eval n c (tail x) + x 0 * acc) 0

/-- The first-variable expansion of a coefficient list. -/
noncomputable def evalL (n : ℕ) (l : List (DP n)) (x : ℕ → ℝ) : ℝ :=
  l.foldr (fun c acc => eval n c (tail x) + x 0 * acc) 0

@[simp] theorem evalL_nil (n : ℕ) (x : ℕ → ℝ) : evalL n [] x = 0 := rfl

@[simp] theorem evalL_cons (n : ℕ) (c : DP n) (l : List (DP n)) (x : ℕ → ℝ) :
    evalL n (c :: l) x = eval n c (tail x) + x 0 * evalL n l x := rfl

theorem eval_succ (n : ℕ) (a : DP (n + 1)) (x : ℕ → ℝ) :
    eval (n + 1) a x = evalL n (toL a) x := rfl

theorem eval_zero_vars (a : DP 0) (x : ℕ → ℝ) : eval 0 a x = ((toZ a : ℤ) : ℝ) := rfl

@[simp] theorem toL_ofL {n : ℕ} (l : List (DP n)) : toL (ofL l) = l := rfl
@[simp] theorem toZ_ofZ (q : ℤ) : toZ (ofZ q) = q := rfl

@[simp] theorem eval_zero : ∀ (n : ℕ) (x : ℕ → ℝ), eval n (zero n) x = 0
  | 0, _ => by simp [eval, zero]
  | _ + 1, _ => rfl

@[simp] theorem eval_const : ∀ (n : ℕ) (c : ℤ) (x : ℕ → ℝ), eval n (const n c) x = c
  | 0, c, _ => by simp [eval, const]
  | n + 1, c, x => by
    rw [eval_succ]; simp [const, eval_const n]

theorem evalL_addL (n : ℕ) (ih : ∀ (a b : DP n) (x : ℕ → ℝ),
    eval n (add n a b) x = eval n a x + eval n b x) :
    ∀ (l m : List (DP n)) (x : ℕ → ℝ), evalL n (addL n l m) x = evalL n l x + evalL n m x
  | [], m, x => by simp [addL, zipAdd]
  | a :: l, [], x => by simp [addL, zipAdd]
  | a :: l, b :: m, x => by
    have := evalL_addL n ih l m x
    simp only [addL] at this
    simp only [addL, zipAdd, evalL_cons, ih, this]; ring

@[simp] theorem eval_add : ∀ (n : ℕ) (a b : DP n) (x : ℕ → ℝ),
    eval n (add n a b) x = eval n a x + eval n b x
  | 0, a, b, _ => by simp [eval, add]
  | n + 1, a, b, x => by
    rw [eval_succ, eval_succ, eval_succ]
    simp only [add, toL_ofL]
    exact evalL_addL n (eval_add n) (toL a) (toL b) x

@[simp] theorem eval_smul : ∀ (n : ℕ) (c : ℤ) (a : DP n) (x : ℕ → ℝ),
    eval n (smul n c a) x = c * eval n a x
  | 0, c, a, _ => by simp [eval, smul]
  | n + 1, c, a, x => by
    rw [eval_succ, eval_succ]
    simp only [smul, toL_ofL]
    induction toL a with
    | nil => simp
    | cons d l ih => simp only [List.map_cons, evalL_cons, ih, eval_smul n]; ring

theorem evalL_map_mul (n : ℕ) (a : DP n) (ih : ∀ (b : DP n) (x : ℕ → ℝ),
    eval n (mul n a b) x = eval n a x * eval n b x) (x : ℕ → ℝ) :
    ∀ m : List (DP n), evalL n (m.map (mul n a)) x = eval n a (tail x) * evalL n m x
  | [] => by simp
  | b :: m => by
    simp only [List.map_cons, evalL_cons, ih, evalL_map_mul n a ih x m]; ring

@[simp] theorem eval_mul : ∀ (n : ℕ) (a b : DP n) (x : ℕ → ℝ),
    eval n (mul n a b) x = eval n a x * eval n b x
  | 0, a, b, _ => by simp [eval, mul]
  | n + 1, a, b, x => by
    rw [eval_succ, eval_succ, eval_succ]
    simp only [mul, toL_ofL]
    induction toL a with
    | nil => simp [convMul]
    | cons c l ih =>
      have h := evalL_addL n (eval_add n) ((toL b).map (mul n c)) (zero n :: mulL n l (toL b)) x
      simp only [addL, mulL] at h ih
      simp only [convMul, h, evalL_map_mul n c (eval_mul n c), evalL_cons, eval_zero, ih]
      ring

@[simp] theorem eval_sub (n : ℕ) (a b : DP n) (x : ℕ → ℝ) :
    eval n (sub n a b) x = eval n a x - eval n b x := by
  simp [sub]; ring

theorem eval_X : ∀ (n i : ℕ), i < n → ∀ x : ℕ → ℝ, eval n (X n i) x = x i
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _, x => by rw [eval_succ]; simp [X]
  | n + 1, i + 1, h, x => by
    rw [eval_succ]; simp [X, eval_X n i (by omega), tail]

theorem eval_affine (n i : ℕ) (h : i < n) (lo w : ℤ) (x : ℕ → ℝ) :
    eval n (affine n i lo w) x = lo + w * x i := by
  simp [affine, eval_X n i h]

theorem eval_of_isZero : ∀ (n : ℕ) (a : DP n), isZero n a = true → ∀ x, eval n a x = 0
  | 0, a, h, _ => by
    simp only [isZero, beq_iff_eq] at h; simp [eval, h]
  | n + 1, a, h, x => by
    rw [eval_succ]
    simp only [isZero, List.all_eq_true] at h
    have key : ∀ l : List (DP n), (∀ c ∈ l, isZero n c = true) → evalL n l x = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons c l ih =>
        simp only [List.mem_cons, forall_eq_or_imp] at hl
        simp [eval_of_isZero n c hl.1, ih hl.2]
    exact key _ h

/-! ### The univariate Bernstein identity -/

theorem evalL_eq_sum (n : ℕ) (x : ℕ → ℝ) : ∀ l : List (DP n),
    evalL n l x = ∑ j ∈ range l.length, eval n (l.getD j (zero n)) (tail x) * x 0 ^ j
  | [] => by simp
  | c :: l => by
    rw [evalL_cons, evalL_eq_sum n x l, List.length_cons, sum_range_succ', mul_sum]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ]
    rw [add_comm]; congr 1; apply sum_congr rfl; intro j _; ring

/-- Monomials in the Bernstein basis of degree `d`:
`Σ_k (Σ_{j ≤ k} C(k,j)/C(d,j) e_j) C(d,k) tᵏ (1-t)^(d-k) = Σ_j e_j tʲ`. -/
theorem bernstein_identity (d : ℕ) (e : ℕ → ℝ) (t : ℝ) :
    ∑ k ∈ range (d + 1), (∑ j ∈ range (k + 1),
        ((Nat.choose k j : ℝ) / (Nat.choose d j : ℝ)) * e j) *
        ((Nat.choose d k : ℝ) * t ^ k * (1 - t) ^ (d - k)) =
      ∑ j ∈ range (d + 1), e j * t ^ j := by
  simp only [sum_mul]
  rw [Finset.sum_comm' (t' := range (d + 1)) (s' := fun j => Ico j (d + 1))
    (by intro k j; simp only [mem_range, mem_Ico]; omega)]
  apply sum_congr rfl
  intro j hj
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hc : (Nat.choose d j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjd).ne'
  rw [sum_Ico_eq_sum_range]
  have hdj : d + 1 - j = (d - j) + 1 := by omega
  rw [hdj]
  have key : ∀ m ∈ range (d - j + 1),
      ((Nat.choose (j + m) j : ℝ) / (Nat.choose d j : ℝ)) * e j *
        ((Nat.choose d (j + m) : ℝ) * t ^ (j + m) * (1 - t) ^ (d - (j + m))) =
      e j * t ^ j * (t ^ m * (1 - t) ^ (d - j - m) * (Nat.choose (d - j) m : ℝ)) := by
    intro m hm
    have hm' : j + m ≤ d := by have := mem_range.mp hm; omega
    have hch : (Nat.choose d (j + m) : ℝ) * (Nat.choose (j + m) j : ℝ) =
        (Nat.choose d j : ℝ) * (Nat.choose (d - j) m : ℝ) := by
      have := Nat.choose_mul (n := d) (k := j + m) (s := j) (by omega)
      rw [show j + m - j = m by omega] at this
      exact_mod_cast this
    have hexp : d - (j + m) = d - j - m := by omega
    rw [hexp, pow_add]
    field_simp
    linear_combination (e j * t ^ j * t ^ m * (1 - t) ^ (d - j - m)) * hch
  rw [sum_congr rfl key, ← mul_sum, ← add_pow]
  simp

/-! ### Soundness of `lb` -/

theorem bernL_length (n : ℕ) (l : List (DP n)) : (bernL n l).length = l.length := by
  simp [bernL]

theorem eval_foldr_add (n : ℕ) (f : ℕ → DP n) (y : ℕ → ℝ) : ∀ L : List ℕ,
    eval n (L.foldr (fun j acc => add n (f j) acc) (zero n)) y = (L.map fun j => eval n (f j) y).sum
  | [] => by simp
  | j :: L => by simp [eval_foldr_add n f y L]

theorem list_sum_range (g : ℕ → ℝ) : ∀ m : ℕ, ((List.range m).map g).sum = ∑ j ∈ range m, g j
  | 0 => by simp
  | m + 1 => by rw [List.range_succ, List.map_append, List.sum_append, list_sum_range g m,
      sum_range_succ]; simp

theorem dvd_foldl_lcm (f : ℕ → ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    acc ∣ l.foldl (fun a j => Nat.lcm a (f j)) acc ∧
      ∀ j ∈ l, f j ∣ l.foldl (fun a j => Nat.lcm a (f j)) acc
  | [], acc => by simp
  | j :: l, acc => by
    obtain ⟨h1, h2⟩ := dvd_foldl_lcm f l (Nat.lcm acc (f j))
    refine ⟨dvd_trans (Nat.dvd_lcm_left _ _) h1, ?_⟩
    intro j' hj'
    rcases List.mem_cons.mp hj' with rfl | h
    · exact dvd_trans (Nat.dvd_lcm_right _ _) h1
    · exact h2 j' h

theorem choose_dvd_bscale {d j : ℕ} (hj : j ≤ d) : Nat.choose d j ∣ bscale d :=
  (dvd_foldl_lcm (Nat.choose d) (List.range (d + 1)) 1).2 j (List.mem_range.mpr (by omega))

theorem bscale_pos (d : ℕ) : 0 < bscale d := by
  have hpos : ∀ (l : List ℕ), (∀ j ∈ l, j ≤ d) → ∀ acc : ℕ, 0 < acc →
      0 < l.foldl (fun a j => Nat.lcm a (Nat.choose d j)) acc := by
    intro l
    induction l with
    | nil => intro _ acc h; simpa
    | cons j l ih =>
      intro hl acc h
      exact ih (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj'))
        _ (Nat.lcm_pos h (Nat.choose_pos (hl j List.mem_cons_self)))
  exact hpos _ (fun j hj => by have := List.mem_range.mp hj; omega) 1 (by norm_num)

theorem bcoef_eq {d k j : ℕ} (hj : j ≤ d) :
    (bcoef d k j : ℝ) = (bscale d : ℝ) * ((Nat.choose k j : ℝ) / (Nat.choose d j : ℝ)) := by
  obtain ⟨c, hc⟩ := choose_dvd_bscale hj
  have hpos : (0 : ℝ) < Nat.choose d j := by exact_mod_cast Nat.choose_pos hj
  simp only [bcoef, Int.cast_natCast]
  rw [hc, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.choose_pos hj)]
  push_cast
  field_simp

theorem eval_bernL_get (n : ℕ) (l : List (DP n)) (k : ℕ) (hk : k < l.length) (y : ℕ → ℝ) :
    eval n ((bernL n l).getD k (zero n)) y =
      (bscale (l.length - 1) : ℝ) * ∑ j ∈ range (k + 1),
        ((Nat.choose k j : ℝ) / (Nat.choose (l.length - 1) j : ℝ)) *
        eval n (l.getD j (zero n)) y := by
  simp only [bernL]
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp only [List.getElem_map, List.getElem_range]
  rw [eval_foldr_add, list_sum_range, mul_sum]
  apply sum_congr rfl; intro j hj
  have hjd : j ≤ l.length - 1 := by have := mem_range.mp hj; omega
  rw [eval_smul, bcoef_eq hjd]; ring

/-- The Bernstein basis is a partition of unity on `[0,1]`. -/
theorem bernstein_sum (d : ℕ) (t : ℝ) :
    ∑ k ∈ range (d + 1), (Nat.choose d k : ℝ) * t ^ k * (1 - t) ^ (d - k) = 1 := by
  have h := (add_pow t (1 - t) d).symm
  simp only [add_sub_cancel, one_pow] at h
  calc _ = ∑ m ∈ range (d + 1), t ^ m * (1 - t) ^ (d - m) * (Nat.choose d m : ℝ) :=
        sum_congr rfl (fun k _ => by ring)
    _ = 1 := h

theorem bernstein_nonneg (d k : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ (Nat.choose d k : ℝ) * t ^ k * (1 - t) ^ (d - k) := by
  have : 0 ≤ 1 - t := by linarith
  positivity

/-- `bscale · (polynomial value) = Σ (scaled Bernstein coefficient values) · (Bernstein basis)`. -/
theorem evalL_eq_bernstein (n : ℕ) (l : List (DP n)) (x : ℕ → ℝ) (hl : l ≠ []) :
    (bscale (l.length - 1) : ℝ) * evalL n l x =
      ∑ k ∈ range l.length, eval n ((bernL n l).getD k (zero n)) (tail x) *
        ((Nat.choose (l.length - 1) k : ℝ) * x 0 ^ k * (1 - x 0) ^ (l.length - 1 - k)) := by
  have hlen : l.length = (l.length - 1) + 1 := by
    have := List.length_pos_iff.mpr hl; omega
  rw [evalL_eq_sum]
  have hb := bernstein_identity (l.length - 1) (fun j => eval n (l.getD j (zero n)) (tail x)) (x 0)
  rw [← hlen] at hb
  rw [← hb, mul_sum]
  apply sum_congr rfl; intro k hk
  rw [eval_bernL_get n l k (mem_range.mp hk)]; ring

theorem getD_mem_bernL {n : ℕ} {l : List (DP n)} {k : ℕ} (hk : k ∈ range l.length) :
    (bernL n l).getD k (zero n) ∈ bernL n l := by
  have hk' : k < (bernL n l).length := by rw [bernL_length]; exact mem_range.mp hk
  rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'

theorem bscale_0 : bscale 0 = 1 := by decide
theorem bscale_1 : bscale 1 = 1 := by decide
theorem bscale_2 : bscale 2 = 2 := by decide
theorem bscale_3 : bscale 3 = 3 := by decide
theorem bscale_4 : bscale 4 = 12 := by decide

theorem bernFast_length (n : ℕ) (l : List (DP n)) : (bernFast n l).length = l.length := by
  unfold bernFast; split <;> simp [bernL_length]

theorem eval_bernFast_get (n : ℕ) (l : List (DP n)) (k : ℕ) (hk : k < l.length) (y : ℕ → ℝ) :
    eval n ((bernFast n l).getD k (zero n)) y = eval n ((bernL n l).getD k (zero n)) y := by
  rw [eval_bernL_get n l k hk]
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, l⟩⟩⟩⟩⟩⟩
  · simp at hk
  all_goals try (simp only [List.length_cons, List.length_nil] at hk; interval_cases k <;>
    simp [bernFast, Finset.sum_range_succ, bscale_0, bscale_1, bscale_2, bscale_3, bscale_4,
      Nat.choose] <;> ring)
  rw [← eval_bernL_get n _ k hk]; rfl

theorem getD_mem_bernFast {n : ℕ} {l : List (DP n)} {k : ℕ} (hk : k ∈ range l.length) :
    (bernFast n l).getD k (zero n) ∈ bernFast n l := by
  have hk' : k < (bernFast n l).length := by rw [bernFast_length]; exact mem_range.mp hk
  rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'

theorem evalL_eq_bernFast (n : ℕ) (l : List (DP n)) (x : ℕ → ℝ) (hl : l ≠ []) :
    (bscale (l.length - 1) : ℝ) * evalL n l x =
      ∑ k ∈ range l.length, eval n ((bernFast n l).getD k (zero n)) (tail x) *
        ((Nat.choose (l.length - 1) k : ℝ) * x 0 ^ k * (1 - x 0) ^ (l.length - 1 - k)) := by
  rw [evalL_eq_bernstein n l x hl]
  apply sum_congr rfl; intro k hk
  rw [eval_bernFast_get n l k (mem_range.mp hk)]

/-- **Soundness of the nonnegativity test.** -/
theorem nonnegB_sound : ∀ (n : ℕ) (a : DP n), nonnegB n a = true →
    ∀ x : ℕ → ℝ, (∀ i < n, 0 ≤ x i ∧ x i ≤ 1) → 0 ≤ eval n a x
  | 0, a, h, x, _ => by
    simp only [nonnegB, decide_eq_true_eq] at h; simp only [eval]; exact_mod_cast h
  | n + 1, a, h, x, hx => by
    rw [eval_succ]
    by_cases hl : toL a = []
    · rw [hl]; simp
    simp only [nonnegB, List.all_eq_true] at h
    have htail : ∀ i < n, 0 ≤ tail x i ∧ tail x i ≤ 1 := fun i hi => hx (i + 1) (by omega)
    have h0 := hx 0 (by omega)
    have hM : (0 : ℝ) < bscale ((toL a).length - 1) := by exact_mod_cast bscale_pos _
    have key := evalL_eq_bernFast n _ x hl
    have hsum : 0 ≤ ∑ k ∈ range (toL a).length,
        eval n ((bernFast n (toL a)).getD k (zero n)) (tail x) *
        ((Nat.choose ((toL a).length - 1) k : ℝ) * x 0 ^ k *
          (1 - x 0) ^ ((toL a).length - 1 - k)) := by
      apply sum_nonneg; intro k hk
      exact mul_nonneg (nonnegB_sound n _ (h _ (getD_mem_bernFast hk)) _ htail)
        (bernstein_nonneg _ _ h0.1 h0.2)
    rw [← key] at hsum
    exact (mul_nonneg_iff_of_pos_left hM).mp hsum

/-- **Soundness of the positivity test.** -/
theorem posB_sound : ∀ (n : ℕ) (a : DP n), posB n a = true →
    ∀ x : ℕ → ℝ, (∀ i < n, 0 ≤ x i ∧ x i ≤ 1) → 0 < eval n a x
  | 0, a, h, x, _ => by
    simp only [posB, decide_eq_true_eq] at h; simp only [eval]; exact_mod_cast h
  | n + 1, a, h, x, hx => by
    rw [eval_succ]
    simp only [posB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at h
    obtain ⟨hl, h⟩ := h
    have htail : ∀ i < n, 0 ≤ tail x i ∧ tail x i ≤ 1 := fun i hi => hx (i + 1) (by omega)
    have h0 := hx 0 (by omega)
    have hM : (0 : ℝ) < bscale ((toL a).length - 1) := by exact_mod_cast bscale_pos _
    have key := evalL_eq_bernFast n _ x hl
    have hlen : (toL a).length = ((toL a).length - 1) + 1 := by
      have := List.length_pos_iff.mpr hl; omega
    -- every term is ≥ 0, and they cannot all vanish since the basis sums to `1`
    have hterm : ∀ k ∈ range (toL a).length,
        0 < eval n ((bernFast n (toL a)).getD k (zero n)) (tail x) :=
      fun k hk => posB_sound n _ (h _ (getD_mem_bernFast hk)) _ htail
    have hsum : 0 < ∑ k ∈ range (toL a).length,
        eval n ((bernFast n (toL a)).getD k (zero n)) (tail x) *
        ((Nat.choose ((toL a).length - 1) k : ℝ) * x 0 ^ k *
          (1 - x 0) ^ ((toL a).length - 1 - k)) := by
      by_contra hc
      push Not at hc
      have hnn : ∀ k ∈ range (toL a).length, 0 ≤
          eval n ((bernFast n (toL a)).getD k (zero n)) (tail x) *
          ((Nat.choose ((toL a).length - 1) k : ℝ) * x 0 ^ k *
            (1 - x 0) ^ ((toL a).length - 1 - k)) :=
        fun k hk => mul_nonneg (hterm k hk).le (bernstein_nonneg _ _ h0.1 h0.2)
      have hz := (sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hc (sum_nonneg hnn))
      have hβ : ∀ k ∈ range (toL a).length, (Nat.choose ((toL a).length - 1) k : ℝ) *
          x 0 ^ k * (1 - x 0) ^ ((toL a).length - 1 - k) = 0 := by
        intro k hk
        rcases mul_eq_zero.mp (hz k hk) with h' | h'
        · exact absurd h' (hterm k hk).ne'
        · exact h'
      have hs := bernstein_sum ((toL a).length - 1) (x 0)
      rw [← hlen, sum_eq_zero hβ] at hs
      exact zero_ne_one hs
    rw [← key] at hsum
    exact pos_of_mul_pos_right hsum hM.le

end Noperts.Triakis.FD.DP
