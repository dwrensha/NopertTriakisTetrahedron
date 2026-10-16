module

public import Lean
public import Noperts.Triakis.FD.TreeSound
public meta import Lean
public meta import Noperts.Triakis.FD.Checker

public section

/-!
# Loading fixed-direction tree chunks for the kernel

`fd_chunks "file" pre` reads a chunk file (`id path tokens…` per line, the tokens of
`search/`'s export) and defines, for every chunk, the literal constants `pre.c<id>.path` and
`pre.c<id>.tree`, and `pre.paths`, the list of the paths. The terms are built directly as
`Expr`s, so that nothing is parsed or elaborated.
-/

open Lean Elab Command Term Meta

namespace Noperts.Triakis.FD.KernelLoad

meta section

def natE (n : ℕ) : Expr := mkRawNatLit n

def intE (z : ℤ) : Expr :=
  if 0 ≤ z then mkApp (Lean.mkConst ``Int.ofNat) (natE z.toNat)
  else mkApp (Lean.mkConst ``Int.negSucc) (natE (-z - 1).toNat)

def boolE (b : Bool) : Expr := Lean.mkConst (if b then ``Bool.true else ``Bool.false)

def listE (τ : Expr) : List Expr → Expr
  | [] => mkApp (Lean.mkConst ``List.nil [Level.zero]) τ
  | e :: es => mkApp3 (Lean.mkConst ``List.cons [Level.zero]) τ e (listE τ es)

def pairE (α β a b : Expr) : Expr := mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) α β a b

def natTy : Expr := Lean.mkConst ``Nat
def intTy : Expr := Lean.mkConst ``Int
def boolTy : Expr := Lean.mkConst ``Bool
def stepTy : Expr := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) natTy boolTy
def pathTy : Expr := mkApp (Lean.mkConst ``List [Level.zero]) stepTy

def pathE (p : Path) : Expr := listE stepTy (p.map fun (i, u) => pairE natTy boolTy (natE i) (boolE u))

def termE (t : Term) : Expr :=
  mkApp3 (Lean.mkConst ``Term.mk)
    (pairE intTy intTy (intE t.w.1) (intE t.w.2)) (natE t.s) (listE natTy (t.ts.map natE))

partial def treeE : Tree → Expr
  | .split i l r => mkApp3 (Lean.mkConst ``Tree.split) (natE i) (treeE l) (treeE r)
  | .hole k => mkApp (Lean.mkConst ``Tree.hole) (natE k)
  | .dom k => mkApp (Lean.mkConst ``Tree.dom) (natE k)
  | .cert ts => mkApp (Lean.mkConst ``Tree.cert) (listE (Lean.mkConst ``Term) (ts.map termE))
  | .fail => Lean.mkConst ``Tree.fail
  | .ext => Lean.mkConst ``Tree.ext

/-- `i.u,i.u,…` or `-` -/
def parsePath (s : String) : Option Path :=
  if s == "-" then some [] else
  (s.splitOn ",").mapM fun st => match st.splitOn "." with
    | [i, u] => do pure (← i.toNat?, u == "1")
    | _ => none

syntax (name := fdChunksCmd) "fd_chunks " str ident : command

@[command_elab fdChunksCmd] def elabFDChunks : CommandElab := fun stx => do
  let file := stx[1].isStrLit?.getD ""
  let pre := stx[2].getId
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter (· ≠ "")
  liftTermElabM do
    let ns := (← getCurrNamespace) ++ pre
    let defn := fun (n : Name) (ty v : Expr) => do
      withExporting <| addDecl <| .defnDecl {
        name := n, levelParams := [], type := ty, value := v, hints := .abbrev,
        safety := .safe }
      modifyEnv (addNoncomputable · n)
    let mut paths : List Expr := []
    for line in lines do
      match line.splitOn " " with
      | id :: ps :: rest =>
        let some p := parsePath ps | throwError "bad path {ps}"
        let some t := parseLine (" ".intercalate rest) | throwError "bad tree in chunk {id}"
        let base := ns ++ Name.mkSimple s!"c{id}"
        defn (base ++ `path) pathTy (pathE p)
        defn (base ++ `tree) (Lean.mkConst ``Tree) (treeE t)
        paths := paths ++ [Lean.mkConst (base ++ `path)]
      | _ => throwError "bad chunk line"
    defn (ns ++ `paths) (mkApp (Lean.mkConst ``List [Level.zero]) pathTy) (listE pathTy paths)

end

end Noperts.Triakis.FD.KernelLoad

end
