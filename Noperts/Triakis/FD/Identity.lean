module

public import Noperts.Triakis.FD.Kron

@[expose] public section

/-!
# Polynomial certificates of infeasibility

We have a list of nonnegative polynomials and a second list of strictly positive ones.
An identity writes zero as a positive multiple of one strict inequality plus a sum of
nonnegative multiples of products of inequalities. Verify the identity by evaluating at
one Kronecker point. Unlike a coefficient sign test, this needs no digit extraction.
-/

namespace Noperts.Triakis.FD

open DP Finset

private theorem eval_zero_of_dig {H : ℕ} (hH : 0 < H) :
    ∀ (n : ℕ) (p : DP n) (ds : ℕ → ℕ) (x : ℕ → ℝ), degLE n p ds → small H n p →
      dig (2 * H) H n p ds = dig (2 * H) H n (zero n) ds → eval n p x = 0
  | 0, p, ds, x, _, hs, he => by
    simp only [small] at hs
    simp [dig, zero] at he
    have : toZ p = 0 := by omega
    simp [eval, this]
  | n + 1, p, ds, x, hd, hs, he => by
    rw [eval_succ, evalL_eq_sum]
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    have hk := lt_of_lt_of_le hj' hd.1
    have h := dig_digit rfl hH n p ds hs j hk
    rw [he, dig_digit rfl hH n (zero _) ds (small_zero hH _) j hk] at h
    simp only [zero, toL_ofL, List.getD_nil] at h
    rw [List.getD_eq_getElem _ _ hj'] at h ⊢
    rw [eval_zero_of_dig hH n _ _ _ (hd.2 _ (List.getElem_mem hj')) (hs _ (List.getElem_mem hj'))
      h.symm, zero_mul]

def Ex.identicallyZero (e : Ex) : Bool :=
  e.val (kron (2 * (e.nrm + 1)) 5 e.deg) == 0

theorem Ex.identicallyZero_sound {e : Ex} (he : e.identicallyZero = true)
    (x : ℕ → ℝ) (hx : ∀ i, 5 ≤ i → x i = 0) : e.real x = 0 := by
  have h := e.dig_eq (Nat.lt_succ_self _)
  rw [show e.val (kron (2 * (e.nrm + 1)) 5 e.deg) = 0 from eq_of_beq he, zero_add] at h
  have hd := eval_zero_of_dig (Nat.succ_pos e.nrm) 5 e.poly e.deg x e.degLE_poly
    (e.small_poly (Nat.lt_succ_self _)) (by rw [dig_zero (Nat.succ_pos _)]; exact_mod_cast h)
  rw [Ex.eval_poly, show (fun i => if i < 5 then x i else 0) = x from
    funext fun i => by split <;> first | rfl | exact (hx i (by omega)).symm] at hd
  exact hd

namespace Identity

structure Cert where
  strict : ℕ
  coeff : ℕ
  terms : List (ℕ × List ℕ)

def product (fs : List Ex) : List ℕ → Ex
  | [] => .c 1
  | i :: is => .mul (fs.getD i (.c 0)) (product fs is)

def total (fs : List Ex) : List (ℕ × List ℕ) → Ex
  | [] => .c 0
  | (c, is) :: rest => .add (.smul c (product fs is)) (total fs rest)

def Cert.check (cert : Cert) (fs gs : List Ex) : Bool :=
  decide (0 < cert.coeff ∧ cert.strict < gs.length) &&
    (Ex.add (.smul cert.coeff (gs.getD cert.strict (.c 0)))
      (total (fs ++ gs) cert.terms)).identicallyZero

def Nonneg (x : ℕ → ℝ) (fs : List Ex) : Prop := ∀ f ∈ fs, 0 ≤ f.real x
def Positive (x : ℕ → ℝ) (gs : List Ex) : Prop := ∀ g ∈ gs, 0 < g.real x

theorem product_nonneg {x : ℕ → ℝ} {fs : List Ex} (hf : Nonneg x fs) :
    ∀ is, 0 ≤ (product fs is).real x
  | [] => by simp [product, Ex.real]
  | i :: is => by
    apply mul_nonneg _ (product_nonneg hf is)
    by_cases hi : i < fs.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hf _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; simp [Ex.real]

theorem total_nonneg {x : ℕ → ℝ} {fs : List Ex} (hf : Nonneg x fs) :
    ∀ ts, 0 ≤ (total fs ts).real x
  | [] => by simp [total, Ex.real]
  | (c, is) :: rest => by
    simp only [total, Ex.real, Int.cast_natCast]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (product_nonneg hf is)) (total_nonneg hf rest)

theorem absurd_of_check {x : ℕ → ℝ} (hx : ∀ i, 5 ≤ i → x i = 0) {fs gs : List Ex}
    (hf : Nonneg x fs) (hg : Positive x gs) (cert : Cert) (h : cert.check fs gs = true) : False := by
  simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hi⟩, he⟩ := h
  have hz := Ex.identicallyZero_sound he x hx
  rw [Ex.real, Ex.real, List.getD_eq_getElem _ _ hi, Int.cast_natCast] at hz
  have hn : Nonneg x (fs ++ gs) := List.forall_mem_append.mpr ⟨hf, fun g h => (hg g h).le⟩
  exact (add_pos_of_pos_of_nonneg
    (mul_pos (Nat.cast_pos.mpr hc) (hg _ (List.getElem_mem hi)))
    (total_nonneg hn cert.terms)).ne hz.symm

end Identity
end Noperts.Triakis.FD
