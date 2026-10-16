import Noperts.Triakis.FD.Checker

/-!
Check a fixed-direction tree exported by `search/`: `fdCheck tree.txt`.
-/

open Noperts.Triakis.FD

deriving instance Inhabited for Noperts.Triakis.FD.Box
deriving instance Inhabited for Noperts.Triakis.FD.Tree

/-- Count leaves and failing leaves of a tree (for diagnostics). -/
def Noperts.Triakis.FD.Tree.walk (b : Box) : Tree → ℕ × List Box
  | .split i l r =>
    let (a, fa) := l.walk (b.split i).1
    let (c, fc) := r.walk (b.split i).2
    (a + c, fa ++ fc)
  | t => (1, if t.check b then [] else [b])

/-- The leaves of a tree with their boxes. -/
def Noperts.Triakis.FD.Tree.leaves (b : Box) : Tree → List (Box × Tree)
  | .split i l r => l.leaves (b.split i).1 ++ r.leaves (b.split i).2
  | t => [(b, t)]

def showQ (q : ℚ) : String := s!"({q.num} / {q.den} : ℚ)"
def showL (l : List ℚ) : String := "[" ++ ", ".intercalate (l.map showQ) ++ "]"
def showBox (b : Box) : String :=
  s!"⟨{b.face}, {b.vc}, {b.jt}, {showL b.lo}, {showL b.hi}⟩"
def showTerm (t : Term) : String :=
  s!"⟨({t.w.1}, {t.w.2}), {t.s}, {t.ts}⟩"

def main (args : List String) : IO UInt32 := do
  if let [p, "dump", k] := args then
    let lines := ((← IO.FS.readFile p).splitOn "\n").filter (· ≠ "")
    let some t := parseLine lines[0]! | return 1
    let leaves := t.leaves roots[0]!
    match leaves[k.toNat!]! with
    | (b, Tree.cert ts) => IO.println s!"certOK {showBox b} [{", ".intercalate (ts.map showTerm)}]"
    | (b, Tree.dom c) => IO.println s!"domOK {showBox b} {c}"
    | (b, _) => IO.println s!"other {showBox b}"
    return 0
  let path ← match args with
    | [p] => pure p
    | _ => throw (IO.userError "expects a tree file")
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter (· ≠ "")
  if lines.length ≠ roots.length then
    IO.println s!"expected {roots.length} roots, found {lines.length}"
    return 1
  let start ← IO.monoMsNow
  let tasks ← (roots.zip lines).mapM fun (b, line) => IO.asTask do
    match parseLine line with
    | none => pure (0, [b])
    | some t => pure (t.walk b)
  let mut leaves := 0
  let mut fails : List Box := []
  for t in tasks do
    match ← IO.wait t with
    | .ok (n, f) => leaves := leaves + n; fails := fails ++ f
    | .error e => throw e
  let finish ← IO.monoMsNow
  IO.println s!"{leaves} leaves, {fails.length} failing ({finish - start} ms)"
  for b in fails.take 20 do
    IO.println s!"  {repr b}"
  return if fails.isEmpty then 0 else 1
