module

public import FDChecker

/-!
# Searching for balanced triples

The search uses floating point to choose directions and rank triples. It tries the
same exact predicates as the kernel before accepting a leaf. No floating-point
decision is used in the soundness proof.
-/

namespace Noperts.Triakis.FD.Search

structure V where
  x : Float
  y : Float
  z : Float
deriving Inhabited

structure P where
  x : Float
  y : Float
deriving Inhabited

@[inline] def P.sub (a b : P) : P := ⟨a.x-b.x, a.y-b.y⟩
@[inline] def P.scale (a : P) (s : Float) : P := ⟨a.x*s, a.y*s⟩
@[inline] def P.dot (a b : P) := a.x*b.x + a.y*b.y
@[inline] def P.cross (a b : P) := a.x*b.y - a.y*b.x
@[inline] def P.angle (a : P) := Float.atan2 a.y a.x
@[inline] def V.dot (a b : V) := a.x*b.x + a.y*b.y + a.z*b.z
@[inline] def V.cross (a b : V) : V :=
  ⟨a.y*b.z - a.z*b.y, a.z*b.x - a.x*b.z, a.x*b.y - a.y*b.x⟩

def vertices : Array V := (Array.range 8).map fun i =>
  let (x,y,z) := vtx i
  ⟨x.toFloat/20, y.toFloat/20, z.toFloat/20⟩

def rotate (r v : V) : V :=
  let u := r.cross v
  let w := r.cross u
  let d := 2 / (1 + r.dot r)
  ⟨v.x + d*(u.x + w.x), v.y + d*(u.y + w.y), v.z + d*(u.z + w.z)⟩

def project (view : P) (v : V) : P := ⟨v.y - view.x*v.x, v.z - view.y*v.x⟩

def fl (x : Rat) : Float := x.num.toFloat / x.den.toFloat

def viewAt (b : Box) (x u t : Float) : P :=
  if b.vc == 0 then ⟨x,u⟩ else
  let s := if b.jt == 1 then x*t else x
  let e : Float := 9/31
  match b.vc with
  | 1 => ⟨e+s, e+s*u⟩
  | 2 => ⟨e-s, e+s*u⟩
  | 3 => ⟨e+s*u, e+s⟩
  | _ => ⟨e+s*u, e-s⟩

def rotationAt (b : Box) (x a c t : Float) : V :=
  let ρ := match b.jt with | 0 => t | 1 => x | _ => x*t
  let s := if b.face % 2 == 0 then ρ else -ρ
  match b.face / 2 with
  | 0 => ⟨s,ρ*a,ρ*c⟩
  | 1 => ⟨ρ*a,s,ρ*c⟩
  | _ => ⟨ρ*a,ρ*c,s⟩

structure Pose where
  view : P
  r : V

def pose (b : Box) (x : Nat → Float) : Pose :=
  ⟨viewAt b (x 0) (x 1) (x 4), rotationAt b (x 0) (x 2) (x 3) (x 4)⟩

def midpoint (b : Box) := pose b fun i => (fl (b.l i) + fl (b.h i)) / 2

def corners (b : Box) : Array Pose :=
  let lo := b.lo.toArray.map fl
  let hi := b.hi.toArray.map fl
  (Array.range 32).map fun k =>
    pose b fun i => if k.testBit i then hi[i]! else lo[i]!

/-- Each flip acts by a signed permutation. Cache its three columns. -/
def flips : Array (V × V × V) := (Array.range 12).map fun i =>
  let col := fun j => (⟨(symZ (12+i) 0 j).toFloat, (symZ (12+i) 1 j).toFloat,
                        (symZ (12+i) 2 j).toFloat⟩ : V)
  (col 0, col 1, col 2)

/-- Test the flip score on a few points before trying the packed polynomial. -/
def beats (p : Pose) (k : Nat) : Bool :=
  let (a,b,c) := flips[k]!
  let u := rotate p.r a
  let v := rotate p.r b
  let w := rotate p.r c
  let n : V := ⟨1,p.view.x,p.view.y⟩
  let r2 := p.r.dot p.r
  let tr := (3-r2)/(1+r2)
  2 * (n.dot u + n.y * n.dot v + n.z * n.dot w) >
    n.dot n * (u.x + v.y + w.z + tr) - 1e-12

def domain (b : Box) (mid : Pose) (ps : Array Pose) : Option Nat := Id.run do
  if domOK b 0 then return some 0
  if domOK b 3 then return some 3
  for k in [:12] do
    if beats mid k && ps.all (beats · k) && domOK b (16+k) then return some (16+k)
  return none

/-- Counterclockwise convex hull, with collinear points removed. -/
def hull (pts : Array P) : Array Nat := Id.run do
  let order := (Array.range pts.size).qsort fun i j =>
    let a := pts[i]!
    let b := pts[j]!
    a.x < b.x || (a.x == b.x && a.y < b.y)
  let mut h := #[]
  for pass in [:2] do
    let start := if pass == 0 then 2 else h.size + 1
    for i in (if pass == 0 then order else order.reverse.extract 1) do
      while h.size >= start do
        let o := pts[h[h.size-2]!]!
        if ((pts[h.back!]!.sub o).cross (pts[i]!.sub o)) > 1e-12 then break
        h := h.pop
      h := h.push i
  return h.pop

def normals (pts : Array P) (h : Array Nat) : Array P :=
  (Array.range h.size).map fun i =>
    let d := pts[h[(i+1)%h.size]!]!.sub pts[h[i]!]!
    ⟨d.y, -d.x⟩

def cones (view : P) : Array (Option (Float × Float)) := Id.run do
  let pts := vertices.map (project view)
  let h := hull pts
  let ns := normals pts h
  let mut cs := Array.replicate 8 none
  for i in [:h.size] do
    cs := cs.set! h[i]! (some (ns[(i+h.size-1)%h.size]!.angle, ns[i]!.angle))
  return cs

def wrap (x : Float) :=
  let π := 3.141592653589793
  x - (2*π) * ((x+π)/(2*π)).floor

/-- At the edge-on view use the limiting cones from within the given chart. -/
def views (b : Box) (inset : Bool) : Array P := Id.run do
  let ends := fun i =>
    let l := fl (b.l i)
    let h := fl (b.h i)
    let move := inset && b.vc != 0 && (i == 0 || (i == 4 && b.jt == 1))
    #[if move then l + 0.001*(h-l) else l, h]
  let mut out := #[]
  for x in ends 0 do
    for u in ends 1 do
      for t in (if b.jt == 1 then ends 4 else #[0.0]) do
        out := out.push (viewAt b x u t)
  return out

/-- Edge normals plus directions in the common normal cone at a vertex. -/
def directions (b : Box) (outer : Array P) : Array P := Id.run do
  let h := hull outer
  let ns := (normals outer h).map fun n => n.scale (1 / (n.dot n).sqrt)
  let cs := (views b true).map cones
  let mut out := #[]
  for i in [:h.size] do
    let a := ns[(i+h.size-1)%h.size]!
    let d := ns[i]!
    out := out.push d
    let mid := Float.atan2 (a.y+d.y) (a.x+d.x)
    let mut lo : Float := -10
    let mut hi : Float := 10
    for c in cs do
      let some (l,r) := c[h[i]!]! | do
        hi := -11
        break
      lo := max lo (wrap (l-mid))
      hi := min hi (wrap (r-mid))
    if lo < hi then
      for f in #[0.03, 0.3, 0.7, 0.97] do
        let θ := mid + lo + f*(hi-lo)
        out := out.push ⟨θ.cos, θ.sin⟩
  return out

def support (pts : Array P) (w : P) : Float × Nat := Id.run do
  let mut best := w.dot pts[0]!
  let mut j := 0
  for i in [1:pts.size] do
    let v := w.dot pts[i]!
    if v > best then
      best := v
      j := i
  return (best,j)

/-- The outer scores depend on the view only through w·(p,q).
A vertex dominated at both endpoints can be omitted. -/
def maximizers (vs : Array P) (w : P) : List Nat := Id.run do
  let mut lo := w.dot vs[0]!
  let mut hi := lo
  for v in vs do
    let x := w.dot v
    lo := min lo x
    hi := max hi x
  let scores := vertices.map fun v =>
    let y := w.x*v.y + w.y*v.z
    (y-lo*v.x, y-hi*v.x)
  return (List.range 8).filter fun i =>
    let (l,h) := scores[i]!
    !(List.range 8).any fun j =>
      let (a,b) := scores[j]!
      a >= l-1e-12 && b >= h-1e-12 && (a > l+1e-12 || b > h+1e-12 || j < i)

structure Direction where
  w : P
  s : Nat
  gap : Float
  unique : Bool
deriving Inhabited

structure Candidate where
  i : Nat
  j : Nat
  k : Nat
  a : Float
  b : Float
  c : Float
  score : Float
  unique : Bool
deriving Inhabited

/-- The three cyclic determinants give a linear dependence between the normals.
Keep it when the weights have a common sign. -/
def triples (ds : Array Direction) : Array Candidate := Id.run do
  let mut out := #[]
  for i in [:ds.size] do
    let u := ds[i]!
    for j in [i+1:ds.size] do
      let v := ds[j]!
      let z := u.w.cross v.w
      for k in [j+1:ds.size] do
        let w := ds[k]!
        let x := v.w.cross w.w
        let y := w.w.cross u.w
        if !(x <= 0 && y <= 0 && z <= 0 || x >= 0 && y >= 0 && z >= 0) then continue
        let sum := x+y+z
        if sum.abs < 1e-9 then continue
        let a := x/sum
        let b := y/sum
        let c := z/sum
        let score := a*u.gap + b*v.gap + c*w.gap
        let clean := (a <= 1e-12 || u.unique) && (b <= 1e-12 || v.unique) &&
          (c <= 1e-12 || w.unique)
        out := out.push (⟨i,j,k,a,b,c,score,clean⟩ : Candidate)
  return out.qsort (fun a b => a.score > b.score)

/-- Round all but the last direction to multiples of 2⁻²⁰. Determine the last
by exact balance, then recompute the maximizers of the rounded directions. -/
def terms (vs : Array P) (ds : Array Direction) (t : Candidate) : List Term := Id.run do
  let parts := [(t.i,t.a),(t.j,t.b),(t.k,t.c)].filter (·.2 > 1e-12)
  let mut sx : Int := 0
  let mut sy : Int := 0
  let mut out := []
  for (i,a) in parts, k in [:parts.length] do
    let d := ds[i]!
    let round := fun (v : Float) => (v*a*1048576).round.toInt64.toInt
    let x := if k+1 == parts.length then -sx else round d.w.x
    let y := if k+1 == parts.length then -sy else round d.w.y
    if x == 0 && y == 0 then return []
    sx := sx+x
    sy := sy+y
    let w : P := ⟨x.toFloat/1048576, y.toFloat/1048576⟩
    out := (⟨(x,y),d.s,maximizers vs w⟩ : Term) :: out
  return out.reverse

structure Sample where
  inner : Array P
  outer : Array P

def sample (p : Pose) : Sample :=
  ⟨vertices.map (fun v => project p.view (rotate p.r v)), vertices.map (project p.view)⟩

/-- Reject candidates cheaply at the box corners before checking all coefficients. -/
def plausible (samples : Array Sample) (ts : List Term) : Bool :=
  let ws := ts.map fun t => ((⟨t.w.1.toFloat, t.w.2.toFloat⟩ : P), t.s, t.ts)
  samples.all fun p =>
    let gap := ws.foldl (fun (g : Float) (w,i,us) =>
      let top := us.foldl (fun s u => max s (w.dot p.outer[u]!)) (-1e10 : Float)
      g + (w.dot p.inner[i]! - top)) 0
    gap >= -1e-7

def certificate (b : Box) (mid : Pose) (ps : Array Pose) : Option Tree := Id.run do
  let vs := views b false
  let p := sample mid
  let ds := (directions b p.outer).map fun w =>
    let (v,i) := support p.inner w
    (⟨w,i,v - (support p.outer w).1, (maximizers vs w).length == 1⟩ : Direction)
  let ranked := triples ds
  let clean := ranked.filter (·.unique)
  let mixed := ranked.filter (!·.unique)
  let samples := ps.map sample
  for t in clean.extract 0 8 ++ mixed.extract 0 4 ++ clean.extract 8 64 do
    let ts := terms vs ds t
    if !ts.isEmpty && plausible samples ts && certOKH b ts then return some (.cert ts)
  return none

def leaf (b : Box) : Option Tree := Id.run do
  if holeOK b 1 then return some (.hole 1)
  if holeOK b 0 then return some (.hole 0)
  let mid := midpoint b
  let ps := corners b
  if let some k := domain b mid ps then return some (.dom k)
  return certificate b mid ps

/-- Bisect the widest coordinate, scaling the angular widths by their radius. -/
public def axis (b : Box) : Nat := Id.run do
  let x := fl (b.h 0)
  let t := fl (b.h 4)
  let r := max 0.25 (match b.jt with | 0 => t | 1 => x | _ => x*t)
  let s := if b.vc == 0 then 1 else max 0.25 (if b.jt == 1 then x*t else x)
  let weights := #[1,s,r,r,1]
  let mut best := 0
  let mut width := 0.0
  for i in [:5] do
    let w := weights[i]! * (fl (b.h i) - fl (b.l i))
    if w > width then
      best := i
      width := w
  return best

def solve (b : Box) (depth budget : Nat) : Except String (Tree × Nat) := do
  if budget == 0 then throw "search exceeded leaf budget"
  if let some t := leaf b then return (t, budget-1)
  match depth with
  | 0 => throw s!"search exceeded depth at {repr b}"
  | d+1 =>
    let i := axis b
    let (l,r) := b.split i
    let (a,n) ← solve l d budget
    let (c,m) ← solve r d n
    return (.split i a c, m)

public def search (b : Box) : Except String Tree :=
  (solve b 60 16384).map Prod.fst

end Noperts.Triakis.FD.Search
