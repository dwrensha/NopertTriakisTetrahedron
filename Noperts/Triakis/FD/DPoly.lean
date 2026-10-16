module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Dense nested integer polynomials and their Bernstein sign tests

A polynomial in `n` variables is `DP n`: an integer for `n = 0`, and otherwise the list of its
coefficients in the first variable (`t₀⁰, t₀¹, …`), each a polynomial in the remaining `n - 1`.
Degrees are not fixed in advance: a list of length `m` has degree `< m` in its variable.

`nonnegB n p` (`posB n p`) checks that every coefficient of the tensor Bernstein form of `p` on
`[0,1]ⁿ` (each variable at its own degree, each axis scaled by a positive integer to stay
integral) is nonnegative (positive); then `p ≥ 0` (`p > 0`) on the unit cube (`DPolySound`).
-/

namespace Noperts.Triakis.FD

/-- Polynomials in `n` variables. -/
def DP : ℕ → Type
  | 0 => ℤ
  | n + 1 => List (DP n)

namespace DP

/-- The views of `DP 0` and `DP (n+1)` as `ℤ` and lists. -/
@[inline] def toZ (a : DP 0) : ℤ := a
@[inline] def ofZ (q : ℤ) : DP 0 := q
@[inline] def toL {n : ℕ} (a : DP (n + 1)) : List (DP n) := a
@[inline] def ofL {n : ℕ} (l : List (DP n)) : DP (n + 1) := l

def zero : (n : ℕ) → DP n
  | 0 => ofZ 0
  | _ + 1 => ofL []

def const : (n : ℕ) → ℤ → DP n
  | 0, c => ofZ c
  | n + 1, c => ofL [const n c]

/-- Coefficientwise sum of two coefficient lists. -/
def zipAdd {α : Type} (f : α → α → α) : List α → List α → List α
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => f a b :: zipAdd f l m

def add : (n : ℕ) → DP n → DP n → DP n
  | 0, a, b => ofZ (toZ a + toZ b)
  | n + 1, a, b => ofL (zipAdd (add n) (toL a) (toL b))

abbrev addL (n : ℕ) (l m : List (DP n)) : List (DP n) := zipAdd (add n) l m

def smul : (n : ℕ) → ℤ → DP n → DP n
  | 0, c, a => ofZ (c * toZ a)
  | n + 1, c, a => ofL ((toL a).map (smul n c))

/-- Product of coefficient lists: `(a₀ + t·l) · m = a₀·m + t·(l·m)`. -/
def convMul {α : Type} (z : α) (fa fm : α → α → α) : List α → List α → List α
  | [], _ => []
  | a :: l, m => zipAdd fa (m.map (fm a)) (z :: convMul z fa fm l m)

def mul : (n : ℕ) → DP n → DP n → DP n
  | 0, a, b => ofZ (toZ a * toZ b)
  | n + 1, a, b => ofL (convMul (zero n) (add n) (mul n) (toL a) (toL b))

abbrev mulL (n : ℕ) (l m : List (DP n)) : List (DP n) := convMul (zero n) (add n) (mul n) l m

def sub (n : ℕ) (a b : DP n) : DP n := add n a (smul n (-1) b)

/-- The variable `tᵢ` (`i < n`). -/
def X : (n : ℕ) → ℕ → DP n
  | 0, _ => ofZ 0
  | n + 1, 0 => ofL [zero n, const n 1]
  | n + 1, i + 1 => ofL [X n i]

/-- `lo + w · tᵢ` -/
def affine (n i : ℕ) (lo w : ℤ) : DP n := add n (const n lo) (smul n w (X n i))

/-- Every coefficient is zero. -/
def isZero : (n : ℕ) → DP n → Bool
  | 0, a => toZ a == 0
  | n + 1, a => (toL a).all (isZero n)

/-- `lcm_j C(d, j)`: scaling the Bernstein transform of degree `d` by it keeps it integral. -/
def bscale (d : ℕ) : ℕ := (List.range (d + 1)).foldl (fun a j => Nat.lcm a (d.choose j)) 1

/-- `bscale d · C(k, j) / C(d, j)` (an exact division). -/
def bcoef (d k j : ℕ) : ℤ := ((bscale d * Nat.choose k j / Nat.choose d j : ℕ) : ℤ)

/-- The scaled Bernstein coefficients (in the first variable, degree `l.length - 1`):
`b_k = Σ_{j ≤ k} bscale(d) C(k,j)/C(d,j) · l_j`. -/
def bernL (n : ℕ) (l : List (DP n)) : List (DP n) :=
  let d := l.length - 1
  (List.range l.length).map fun k =>
    (List.range (k + 1)).foldr (fun j acc => add n (smul n (bcoef d k j) (l.getD j (zero n))) acc)
      (zero n)

/-- `bernL` in closed form for degrees `≤ 4` (scales `1, 1, 2, 3, 12`). -/
def bernFast (n : ℕ) : List (DP n) → List (DP n)
  | [a] => [a]
  | [a0, a1] => [a0, add n a0 a1]
  | [a0, a1, a2] =>
    [smul n 2 a0, add n (smul n 2 a0) a1, smul n 2 (add n (add n a0 a1) a2)]
  | [a0, a1, a2, a3] =>
    [smul n 3 a0, add n (smul n 3 a0) a1, add n (add n (smul n 3 a0) (smul n 2 a1)) a2,
      smul n 3 (add n (add n (add n a0 a1) a2) a3)]
  | [a0, a1, a2, a3, a4] =>
    [smul n 12 a0, add n (smul n 12 a0) (smul n 3 a1),
      add n (add n (smul n 12 a0) (smul n 6 a1)) (smul n 2 a2),
      add n (add n (add n (smul n 12 a0) (smul n 9 a1)) (smul n 6 a2)) (smul n 3 a3),
      smul n 12 (add n (add n (add n (add n a0 a1) a2) a3) a4)]
  | l => bernL n l

/-- Every tensor Bernstein coefficient is `≥ 0`. -/
def nonnegB : (n : ℕ) → DP n → Bool
  | 0, a => decide (0 ≤ toZ a)
  | n + 1, a => (bernFast n (toL a)).all (nonnegB n)

/-- Every tensor Bernstein coefficient is `> 0` (and there is at least one at every level). -/
def posB : (n : ℕ) → DP n → Bool
  | 0, a => decide (0 < toZ a)
  | n + 1, a => !(toL a).isEmpty && (bernFast n (toL a)).all (posB n)

end DP

end Noperts.Triakis.FD
