import Noperts.ParallelBool
import Noperts.Triakis.FD.Corner

/-!
Check the fixed-direction tree with compiled code, then combine it with the kernel-checked
corner lemma. As with `native_decide`, the trust base includes the Lean compiler.

`constructTriakisFD tree.txt`
-/

open Noperts.Triakis
open Noperts.Triakis.FD

def rootB (ts : Array Tree) (i : ℕ) : Bool :=
  if h : i < roots.length then
    (ts.getD i .fail).check roots[i] && ((ts.getD i .fail).exts roots[i]).isEmpty
  else true

theorem rootsOK_of_parB {ts : Array Tree} {taskCount : ℕ}
    (h : Noperts.ParallelBool.allParB (rootB ts) roots.length taskCount = true) : RootsOK := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have := Noperts.ParallelBool.all_of_parB h i hi
  simp only [rootB, hi, dite_eq_left, Bool.and_eq_true, List.isEmpty_iff] at this
  exact ⟨_, this⟩

def main (args : List String) : IO Unit := do
  let treePath ← match args with
    | [t] => pure t
    | _ => throw (IO.userError "expects a tree file")
  let lines := ((← IO.FS.readFile treePath).splitOn "\n").filter (· ≠ "")
  unless lines.length == roots.length do
    throw (IO.userError s!"expected {roots.length} trees, found {lines.length}")
  let ts : Array Tree := (lines.map fun l => (parseLine l).getD .fail).toArray
  IO.println s!"read {ts.size} fixed-direction trees"
  let start ← IO.monoNanosNow
  let rootsValid : PLift RootsOK ←
    if h : Noperts.ParallelBool.allParB (rootB ts) roots.length roots.length = true then
      pure ⟨rootsOK_of_parB h⟩
    else
      throw (IO.userError "a fixed-direction tree is not valid")
  let finish ← IO.monoNanosNow
  IO.println s!"valid fixed-direction trees: {(finish - start) / 1000000} ms"
  let _proof : ¬ IsRupert exactVerts := not_rupert_of_fd rootsValid.down corner_good
  IO.println "constructed proof: the triakis tetrahedron P_{11/20} is not Rupert"
