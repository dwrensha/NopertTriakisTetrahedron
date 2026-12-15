module

public import Noperts.Triakis.FD.CornerForms
public import Noperts.Triakis.FD.GapSound

@[expose] public section

/-!
# Projecting the corner contacts

A Rupert translation would satisfy all the listed strict support inequalities at once.
We keep its two coordinates until the last step, where each triple eliminates them.
-/

namespace Noperts.Triakis.FD.Corner

open scoped RealInnerProductSpace
open Noperts.BalancedSupport

abbrev Point := ℕ → ℝ

@[simp] theorem real_add (x : Point) (f g : Ex) :
    (f + g).real x = f.real x + g.real x := rfl
@[simp] theorem real_sub (x : Point) (f g : Ex) :
    (f - g).real x = f.real x - g.real x := by
  change (Ex.sub f g).real x = _
  simp [Ex.sub, Ex.real, sub_eq_add_neg]
@[simp] theorem real_neg (x : Point) (f : Ex) :
    (-f).real x = -(f.real x) := by
  change (Ex.smul (-1) f).real x = _
  simp [Ex.real]
@[simp] theorem real_mul (x : Point) (f g : Ex) :
    (f * g).real x = f.real x * g.real x := rfl
@[simp] theorem real_nat (x : Point) (n : ℕ) :
    (OfNat.ofNat n : Ex).real x = (n : ℝ) := Int.cast_natCast _

/-- The actual view is a positive multiple of (1+s, 1-s, t). -/
structure AtPoint (P : AtlasPose ℝ) (x : Point) (m : ℝ) : Prop where
  pos : 0 < m
  v0 : P.view 0 = m * (1 + x 0)
  v1 : P.view 1 = m * (1 - x 0)
  v2 : P.view 2 = m * x 1
  rx : P.x = x 2 + x 3
  ry : P.y = x 2 - x 3
  rz : P.z = x 4

/-- Lift a planar normal to the plane orthogonal to the view. -/
noncomputable def lift (x : Point) (X Y : ℝ) : ℝ³ :=
  WithLp.toLp 2 ![((1 - x 0)*X - x 1*Y)/2, ((-1 - x 0)*X - x 1*Y)/2, Y]

noncomputable def shift (P : AtlasPose ℝ) (x : Point) (o : ℝ²) (X Y : ℝ) : ℝ :=
  20 * cayleyDenom P.x P.y P.z * ⟪rotM P.θ P.φ (lift x X Y), o⟫

def Supports (x : Point) (X Y H : ℝ) : Prop :=
  ∀ i, 40 * dot3 (lift x X Y) (exactVertex i) ≤ H

/-- Coordinates before projection (scaled by 40). -/
noncomputable def vertex (d z l : ℤ) : ℝ³ :=
  WithLp.toLp 2 ![((d : ℝ) + l)/40, ((l : ℝ) - d)/40, (z : ℝ)/40]

variable {P : AtlasPose ℝ} {x : Point} {m : ℝ} {o : ℝ²}

theorem shift_linear (P : AtlasPose ℝ) (x : Point) (o : ℝ²) (X Y : ℝ) :
    shift P x o X Y = X * shift P x o 1 0 + Y * shift P x o 0 1 := by
  have he : lift x X Y = X • lift x 1 0 + Y • lift x 0 1 := by
    ext i; fin_cases i <;> simp [lift] <;> ring
  rw [shift, he, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, shift, shift]
  ring

theorem strict_support (hp : AtPoint P x m)
    (hr : RupertPose (P.matrixPoseWithOffset 0 o) exactPolyhedron.hull)
    {X Y H : ℝ} (hy : Y ≠ 0) (hs : Supports x X Y H) (i : VertexIndex) :
    40 * cayleyDenom P.x P.y P.z *
      dot3 (lift x X Y) ((cayleyMatrix P.x P.y P.z).toEuclideanLin (exactVertex i)) +
      2 * (X * shift P x o 1 0 + Y * shift P x o 0 1) < cayleyDenom P.x P.y P.z * H := by
  let W := lift x X Y
  have hperp : viewDot P W = 0 := by
    simp [W, viewDot, lift, hp.v0, hp.v1, hp.v2]; ring
  have hne : rotM P.θ P.φ W ≠ 0 := by
    intro h
    have hrw := inner_rotM_of_perp P W W hperp
    rw [h, inner_zero_left] at hrw
    have h2 : W 2 = Y := rfl
    unfold dot3 at hrw
    rw [h2] at hrw
    nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_pos_of_ne_zero hy]
  have hm := inner_vertex_mem_outer_interior _ exactPolyhedron i hr
  rw [outerShadow_poly_hull_eq, project_inner_apply, exactPolyhedron_vertex] at hm
  have hv : ∀ y ∈ outerVertexSet (P.matrixPoseWithOffset 0 o) exactPolyhedron,
      ⟪rotM P.θ P.φ W, y⟫ ≤ H / 40 := by
    rintro _ ⟨v, ⟨j, rfl⟩, rfl⟩
    change ⟪_, proj_xyL ((P.matrixPoseWithOffset 0 o).outerRot.val.toEuclideanLin
      (exactVertex j))⟫ ≤ _
    rw [AtlasPose.matrixPoseWithOffset_outer_rotation_project, inner_rotM_of_perp P _ _ hperp]
    linarith [hs j]
  have hi := inner_lt_of_mem_interior_convexHull hne hv hm
  have hc : CayleyAtlas.chartMatrix 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [CayleyAtlas.chartMatrix]
  rw [inner_add_right, AtlasPose.matrixPoseWithOffset_inner_rotation_project,
    hc, Matrix.one_mul, inner_rotM_of_perp P _ _ hperp] at hi
  rw [← shift_linear, shift]
  change dot3 W _ + ⟪_, o⟫ < _ at hi
  unfold W at hi
  linarith only [mul_lt_mul_of_pos_left hi (cayleyDenom_pos P.x P.y P.z)]

set_option maxHeartbeats 800000 in
theorem displacement (hp : AtPoint P x m) (X Y : ℝ) (d z l : ℤ) :
    40 * cayleyDenom P.x P.y P.z *
        dot3 (lift x X Y) ((cayleyMatrix P.x P.y P.z).toEuclideanLin (vertex d z l)) =
      D.real x * (X * (d - x 0*l) + Y * (z - x 1*l)) +
      2 * (X * (dx d z l).real x + Y * (dy d z l).real x) := by
  have h := denom_dot_cayley 1 ![P.x, P.y, P.z] (lift x X Y) (vertex d z l)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_mul] at h
  rw [mul_assoc, h, hp.rx, hp.ry, hp.rz]
  simp [dot3, lift, vertex, D, dx, dy, a, b, c, s, t, Ex.real]
  ring

def Inside (x : Point) (U V : ℝ) (e : Contact) : Prop :=
  e.excess.real x + e.X.real x * U + e.Y.real x * V < 0

theorem inside (hp : AtPoint P x m)
    (hr : RupertPose (P.matrixPoseWithOffset 0 o) exactPolyhedron.hull)
    {X Y : Ex} {d z l : ℤ} {slack : Ex} {i : VertexIndex}
    (hi : exactVertex i = vertex d z l) (hy : Y.real x ≠ 0)
    (hs : Supports x (X.real x) (Y.real x)
      (X.real x * (d - x 0*l) + Y.real x * (z - x 1*l) + 2 * slack.real x)) :
    Inside x (shift P x o 1 0) (shift P x o 0 1) (contact X Y d z l slack) := by
  have h := strict_support hp hr hy hs i
  have hd : cayleyDenom P.x P.y P.z = D.real x := by
    rw [hp.rx, hp.ry, hp.rz]
    simp [cayleyDenom, D, a, b, c, Ex.real]; ring
  rw [hi, displacement hp, hd] at h
  simp only [Inside, contact, real_sub, real_mul, real_add]
  linarith only [h]

end Noperts.Triakis.FD.Corner
