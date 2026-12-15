module

public import Noperts.Triakis.FD.Identity

@[expose] public section

/-!
# The corner inequalities

Write the view as (1+s, 1-s, t), the Cayley vector as (a+b, a-b, c). In coordinates
(d+l, l-d, z), the screen projection is (d-sl, z-tl). Use vertices scaled by 40.
The two top vertices project to (±20s, 20±20t). The left upper edge changes at
11t = 9s. Below that line there is also a short edge joining the two top vertices.

A contact stores an outward normal (X,Y) and the excess of an inner point over
the supporting line, scaled by half the Cayley denominator D. For a strict passage,
adding the (likewise scaled) translation makes each excess strictly negative.
One left, one right and one bottom contact eliminate both translation coordinates.
-/

namespace Noperts.Triakis.FD.Corner

scoped instance : Add Ex := ⟨Ex.add⟩
scoped instance : Sub Ex := ⟨Ex.sub⟩
scoped instance : Neg Ex := ⟨Ex.smul (-1)⟩
scoped instance : Mul Ex := ⟨Ex.mul⟩
scoped instance (n : ℕ) : OfNat Ex n := ⟨.c n⟩

def s : Ex := .aff 0 0 1
def t : Ex := .aff 1 0 1
def a : Ex := .aff 2 0 1
def b : Ex := .aff 3 0 1
def c : Ex := .aff 4 0 1

def D : Ex := 1 + 2*a*a + 2*b*b + c*c

/-- Scaled displacement of a vertex, in the two screen coordinates. -/
def dx (d z l : ℤ) : Ex :=
  .smul d (-2*a*a - c*c - s*(c + 2*a*b)) +
  .smul z (a + b*c + s*(b - a*c)) +
  .smul l (-c + 2*a*b + s*(2*b*b + c*c))

def dy (d z l : ℤ) : Ex :=
  .smul d (-2*a + 2*b*c - t*(c + 2*a*b)) +
  .smul z (-2*a*a - 2*b*b + t*(b - a*c)) +
  .smul l (2*b + 2*a*c + t*(2*b*b + c*c))

structure Contact where
  X : Ex
  Y : Ex
  excess : Ex

/-- `slack` is half the distance in support value from the original vertex to the line. -/
def contact (X Y : Ex) (d z l : ℤ) (slack : Ex := 0) : Contact :=
  ⟨X, Y, X * dx d z l + Y * dy d z l - D * slack⟩

def left (high : Bool) : List Contact :=
  [contact (-31) 9 (-20) (-20) 0, contact (-31) 9 (-11) 11 0] ++
  if high then
    let X := -9 - 20*t
    let Y := 11 + 20*s
    [contact X Y (-11) 11 0, contact X Y 0 20 (-20),
     contact X Y 0 20 20 (20*(11*t - 9*s))]
  else
    let X := -9 + 20*t
    let Y := 11 - 20*s
    [contact X Y (-11) 11 0, contact X Y 0 20 (-20) (20*(9*s - 11*t)),
     contact X Y 0 20 20, contact (-t) s 0 20 (-20), contact (-t) s 0 20 20]

def right : List Contact :=
  let X := 9 + 20*t
  let Y := 11 - 20*s
  [contact 31 9 20 (-20) 0, contact 31 9 11 11 0, contact X Y 11 11 0,
   contact X Y 0 20 (-20), contact X Y 0 20 20 (20*(9*s + 11*t))]

def bottom : List Ex := [dy 20 (-20) 0, dy (-20) (-20) 0]

def gap (l r : Contact) (z : Ex) : Ex :=
  r.X * (l.Y * z - l.excess) - l.X * (r.Y * z - r.excess)

def gaps (high : Bool) : List Ex :=
  (left high).flatMap fun l => right.flatMap fun r => bottom.map (gap l r)

/-- Necessary condition from flip 4, dropping a nonnegative square. -/
def flip : Ex := 2*s*s + t*t - 4*(b*t - c*s)

def signed (pos : Bool) (e : Ex) : Ex := if pos then e else -e

/-- The first ten factors express the sector and box bounds. Two orthants
are split further at 22b = 9|c|. -/
def factors (high pa pb pc extra : Bool) : List Ex :=
  let A := signed pa a
  let B := signed pb b
  let C := signed pc c
  [if high then s else t, signed high (11*t - 9*s), A, B, C,
   1-4*s, 1-4*t, 1-4*A, 1-4*B, 1-4*C, signed extra (22*b - 9*C), flip]

end Noperts.Triakis.FD.Corner
