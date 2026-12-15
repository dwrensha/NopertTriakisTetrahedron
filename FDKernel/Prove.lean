module

public import FDChecker
public meta import Lean.Elab.Command
public meta import Lean.AddDecl
public meta import FDSearch

/-!
# Searching for a cover and proving it in memory

Each batch independently searches a subset of the boxes. Each small tree
becomes the argument to `certified_chunk`, with a reflexivity proof that
the kernel checks by reduction. Only the existence of a checked tree for
each piece is exported to the other modules.
-/

namespace Noperts.Triakis.FDK

open Lean Elab FD

@[expose] public def AllCertified (bs : List Box) : Prop := ∀ b ∈ bs, Certified b

public theorem certifiedNil : AllCertified [] := by simp [AllCertified]

public theorem certifiedCons (b : Box) (bs : List Box)
    (hb : Certified b) (hs : AllCertified bs) : AllCertified (b :: bs) :=
  List.forall_mem_cons.2 ⟨hb, hs⟩

meta section

private def intE : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

private def listE (ty : Name) (xs : List Expr) : Expr :=
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ty) x t)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ty))

private def ratE (x : Rat) : Expr :=
  mkApp2 (mkConst ``mkRat) (intE x.num) (mkRawNatLit x.den)

private def boxE (b : Box) : Expr :=
  mkApp5 (mkConst ``Box.mk) (mkRawNatLit b.face) (mkRawNatLit b.vc) (mkRawNatLit b.jt)
    (listE ``Rat (b.lo.map ratE)) (listE ``Rat (b.hi.map ratE))

private def termE (t : FD.Term) : Expr :=
  let w := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Int) (mkConst ``Int)
    (intE t.w.1) (intE t.w.2)
  mkApp3 (mkConst ``FD.Term.mk) w (mkRawNatLit t.s) (listE ``Nat (t.ts.map mkRawNatLit))

private def treeE : Tree → Expr
  | .split i l r => mkApp3 (mkConst ``Tree.split) (mkRawNatLit i) (treeE l) (treeE r)
  | .hole k => mkApp (mkConst ``Tree.hole) (mkRawNatLit k)
  | .dom k => mkApp (mkConst ``Tree.dom) (mkRawNatLit k)
  | .cert ts => mkApp (mkConst ``Tree.cert) (listE ``FD.Term (ts.map termE))

private def leaves : Tree → Nat
  | .split _ l r => leaves l + leaves r
  | _ => 1

private def declare (name : Name) (box proof : Expr) : CoreM Unit :=
  addDecl <| .thmDecl {
    name, levelParams := [], type := mkApp (mkConst ``Certified) box, value := proof }

private def reflTrue := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def join (b : Box) (i : Nat) (l r : Expr) : Expr :=
  mkApp5 (mkConst ``certified_split) (boxE b) (mkRawNatLit i) reflTrue l r

/-- Separate declarations let the kernel release its reduction cache between
chunks. Using literal boxes means a join only needs to compute one split. -/
private def proveTree (name : Name) (b : Box) (t : Tree) : CoreM Expr := do
  if let .split i l r := t then
    if leaves t > 16 then
      let (x,y) := b.split i
      return join b i (← proveTree (name.num 0) x l) (← proveTree (name.num 1) y r)
  let box := boxE b
  declare name box (mkApp3 (mkConst ``certified_chunk) box (treeE t) reflTrue)
  return mkConst name

/-- Heap indices start at 1, with children 2i and 2i+1. Four initial
splits suffice on joint charts, eight on plain charts. A few plain boxes
account for thousands of leaves, so also split along the paths to these
nodes. These scheduling hints do not affect what must be proved. -/
private def subdivide (r i : Nat) : Bool :=
  if r % 9 != 0 then i < 16 else
  let extra := match r / 9 with
    | 3 => [14512, 1974]
    | 4 => [8496, 54425, 54427, 27233, 54480, 217928]
    | 5 => [13606, 108965]
    | _ => []
  i < 256 || extra.any (fun n => n >>> (n.log2 - i.log2) == i)

/-- Scatter nearby pieces across the 16 workers. The multipliers were
chosen by comparing per-worker leaf counts on a reference search. -/
private def worker (r i : Nat) := ((41527*r + 37535*i) % 65537) % 16

private def pieceName (r i : Nat) := `Noperts.Triakis.FDK ++ Name.mkSimple s!"piece_{r}_{i}"

/-- Use the same subdivision for finding pieces and for joining their proofs. -/
private partial def walk {α : Type} [Inhabited α] (r i : Nat) (b : Box)
    (piece : Nat → Box → α) (combine : Box → Nat → α → α → α) : α :=
  if subdivide r i then
    let d := Search.axis b
    let (x,y) := b.split d
    combine b d (walk r (2*i) x piece combine) (walk r (2*i+1) y piece combine)
  else piece i b

elab "fd_batch " w:num : command => do
  let mut count := 0
  let mut ms := 0
  for r in [:roots.length] do
    let pieces := walk r 1 (rootBox r)
      (fun i b => if worker r i == w.getNat then [(i,b)] else []) (fun _ _ => List.append)
    for (i,b) in pieces do
      let t0 ← IO.monoMsNow
      let t ← match Search.search b with
        | .ok t => pure t
        | .error e => throwError "root {r}, piece {i}: {e}"
      ms := ms + ((← IO.monoMsNow) - t0)
      count := count + leaves t
      let name := pieceName r i
      Command.liftCoreM do
        let proof ← proveTree (mkPrivateName (← getEnv) (name.str "chunk")) b t
        withExporting <| declare name (boxE b) proof
  logInfo m!"{count} leaves, {ms} ms searching"

/-- Reassemble in geometric order. Checking the type of the final proof
also checks that the list of boxes agrees with the entire root list. -/
elab "fd_roots" : command => Command.liftCoreM do
  let mut boxes := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Box)
  let mut all := mkConst ``certifiedNil
  for r in (List.range roots.length).reverse do
    let proof := walk r 1 (rootBox r) (fun i _ => mkConst (pieceName r i)) join
    let name := mkPrivateName (← getEnv) (`Noperts.Triakis.FDK ++ Name.mkSimple s!"root_{r}")
    let box := mkApp (mkConst ``rootBox) (mkRawNatLit r)
    declare name box proof
    all := mkApp4 (mkConst ``certifiedCons) box boxes (mkConst name) all
    boxes := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Box) box boxes
  withExporting <| addDecl <| .thmDecl {
    name := `Noperts.Triakis.FDK.allCertified, levelParams := [],
    type := mkApp (mkConst ``AllCertified) (mkConst ``roots), value := all }

end
end Noperts.Triakis.FDK
