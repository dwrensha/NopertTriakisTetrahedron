import Noperts.Triakis.NativeExecutable
import Noperts.Triakis.PackedCornerTree
import Noperts.Triakis.FD.TreeSound

/-!
Native executable: checks the fixed-direction tree (`search/` export) and the corner tables
with compiled code, then constructs a proof that the triakis tetrahedron `P_{11/20}` is not
Rupert (`FD.not_rupert_of_fd`). As with `native_decide`, the trust base includes the Lean
compiler.

`constructTriakisFD tree.txt packs/corner-v2.pack`
-/

open Noperts.Triakis
open Noperts.Triakis.FD
open Noperts.Triakis.NativeExecutable

def rootB (ts : Array Tree) (i : ℕ) : Bool :=
  if h : i < roots.length then
    (ts.getD i .fail).check roots[i] && ((ts.getD i .fail).exts roots[i]).isEmpty
  else true

theorem rootsOK_of_parB {ts : Array Tree} {taskCount : ℕ}
    (h : Noperts.ParallelBool.allParB (rootB ts) roots.length taskCount = true) : RootsOK := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have := Noperts.ParallelBool.all_of_parB h i hi
  simp only [rootB, hi, dif_pos, Bool.and_eq_true, List.isEmpty_iff] at this
  exact ⟨_, this⟩

def main (args : List String) : IO Unit := do
  let (treePath, cornerPath) ← match args with
    | [t, c] => pure (t, c)
    | _ => throw (IO.userError "expects a tree file and a corner pack (corner-v2.pack)")
  let lines := ((← IO.FS.readFile treePath).splitOn "\n").filter (· ≠ "")
  let ts : Array Tree := (lines.map fun l => (parseLine l).getD .fail).toArray
  log s!"read {ts.size} fixed-direction trees"
  let start ← IO.monoNanosNow
  let rootsValid : PLift RootsOK ←
    if h : Noperts.ParallelBool.allParB (rootB ts) roots.length roots.length = true then
      pure ⟨rootsOK_of_parB h⟩
    else
      throw (IO.userError "a fixed-direction tree is not valid")
  let finish ← IO.monoNanosNow
  log s!"valid fixed-direction trees: {(finish - start) / 1000000} ms"
  let corner := PackedCornerTree.tablesOf
    (PackedCornerTree.decodeTablesV2 (← IO.FS.readFile cornerPath))
  let cornerValid ← checkCorner 16 corner
  let _proof : ¬ IsRupert exactVerts := not_rupert_of_fd rootsValid.down cornerValid.down
  log "constructed proof: the triakis tetrahedron P_{11/20} is not Rupert"
