import Noperts.Triakis.FD.Checker

/-!
Generate the kernel-checked modules of the fixed-direction proof:
`fdKernelGen tree.txt FDKernel leavesPerChunk chunksPerModule`.

Every root's tree is cut into chunks (maximal subtrees with at most `leavesPerChunk` leaves); the
root keeps a skeleton with `ext` leaves in their place. `FDKernel/R<r>/M<k>.lean` checks a run
of chunks (`decide +kernel`, one declaration per chunk), `FDKernel/R<r>.lean` the skeleton, and
`FDKernel/Main.lean` assembles the theorem. The data lives in `FDKernel/data`.
-/

open Noperts.Triakis.FD

def Noperts.Triakis.FD.Tree.leafCount : Tree → ℕ
  | .split _ l r => l.leafCount + r.leafCount
  | _ => 1

def showTerm (t : Term) : String :=
  s!"{t.w.1}:{t.w.2}:{t.s}:" ++ ",".intercalate (t.ts.map toString)

def Noperts.Triakis.FD.Tree.tokens : Tree → List String
  | .split i l r => s!"S{i}" :: (l.tokens ++ r.tokens)
  | .hole k => [s!"H{k}"]
  | .dom k => [s!"D{k}"]
  | .cert ts => ["C" ++ ";".intercalate (ts.map showTerm)]
  | .fail => ["F"]
  | .ext => ["E"]

def showPath (p : Path) : String :=
  if p.isEmpty then "-" else ",".intercalate (p.map fun (i, u) => s!"{i}.{if u then 1 else 0}")

/-- The skeleton and the chunks (in preorder). -/
partial def cut (L : ℕ) (path : Path) (t : Tree) : Tree × List (Path × Tree) :=
  match t with
  | .split i l r =>
    if t.leafCount ≤ L then (.ext, [(path, t)]) else
    let (sl, cl) := cut L (path ++ [(i, false)]) l
    let (sr, cr) := cut L (path ++ [(i, true)]) r
    (.split i sl sr, cl ++ cr)
  | _ => (.ext, [(path, t)])

partial def groups {α : Type} (n : ℕ) : List α → List (List α)
  | [] => []
  | l => l.take (max n 1) :: groups n (l.drop (max n 1))

def header : String :=
  "import Noperts.Triakis.FD.KernelLoad\n\n" ++
  "open Noperts.Triakis Noperts.Triakis.FD\n\n" ++
  "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n"

def nestCons (items : List String) (nil : String) : String :=
  items.foldr (fun a acc => s!"List.forall_mem_cons.2 ⟨{a}, {acc}⟩") nil

def main (args : List String) : IO Unit := do
  let (treePath, out, L, M) ← match args with
    | [t, o, l, m] => pure (t, o, l.toNat!, m.toNat!)
    | _ => throw (IO.userError "expects tree.txt outdir leavesPerChunk chunksPerModule")
  let lines := ((← IO.FS.readFile treePath).splitOn "\n").filter (· ≠ "")
  unless lines.length == roots.length do
    throw (IO.userError s!"expected {roots.length} trees, found {lines.length}")
  IO.FS.createDirAll s!"{out}/data"
  let mut rootModules : List String := []
  let mut totalChunks := 0
  let mut totalModules := 0
  for (line, r) in lines.zipIdx do
    let some t := parseLine line | throw (IO.userError s!"bad tree {r}")
    let (skel, chunks) := cut L [] t
    totalChunks := totalChunks + chunks.length
    let mods := groups M (chunks.zipIdx)
    IO.FS.createDirAll s!"{out}/R{r}"
    let mut modNames : List String := []
    for (mod, k) in mods.zipIdx do
      totalModules := totalModules + 1
      let dataFile := s!"{out}/data/R{r}M{k}.txt"
      let chunkData := "\n".intercalate
        (mod.map fun ((p, c), i) => s!"{i} {showPath p} " ++ " ".intercalate c.tokens) ++ "\n"
      IO.FS.writeFile dataFile chunkData
      -- Include the data hash in the source so a changed tree invalidates Lake's cache.
      let mut src := header ++ s!"namespace Noperts.Triakis.FDK.R{r}\n\n"
      src := src ++ s!"-- Data hash {hash chunkData}\nfd_chunks \"{dataFile}\" m{k}\n\n"
      for ((_, _), i) in mod do
        src := src ++ s!"theorem m{k}.c{i}.ok : chunkOK (rootBox {r}) m{k}.c{i}.path m{k}.c{i}.tree = true := by\n  decide +kernel\n\n"
      let items := mod.map fun ((_, _), i) => s!"chunk_good hcorner hedge m{k}.c{i}.ok"
      src := src ++ s!"theorem m{k}.good (hcorner : CornerGood) (hedge : (rootBox {r}).vc = 0 → EdgeGood) :\n" ++
        s!"    ∀ p ∈ m{k}.paths, BoxGood ((rootBox {r}).follow p) :=\n  " ++
        nestCons items "List.forall_mem_nil _" ++ "\n\n"
      src := src ++ s!"end Noperts.Triakis.FDK.R{r}\n"
      IO.FS.writeFile s!"{out}/R{r}/M{k}.lean" src
      modNames := modNames ++ [s!"m{k}"]
    -- the root
    let topFile := s!"{out}/data/R{r}.txt"
    let topData := "0 - " ++ " ".intercalate skel.tokens ++ "\n"
    IO.FS.writeFile topFile topData
    let imports := "\n".intercalate ((List.range mods.length).map fun k => s!"import FDKernel.R{r}.M{k}")
    let appended := " ++ ".intercalate (modNames.map (· ++ ".paths"))
    let goods := modNames.map (· ++ ".good hcorner hedge")
    let combined := goods.tail.foldl (fun acc g => s!"List.forall_mem_append.2 ⟨{acc}, {g}⟩") goods.head!
    let src := imports ++ "\n" ++ header ++ s!"namespace Noperts.Triakis.FDK.R{r}\n\n" ++
      s!"-- Data hash {hash topData}\nfd_chunks \"{topFile}\" top\n\n" ++
      s!"theorem top_ok : top.c0.tree.check (rootBox {r}) = true := by decide +kernel\n\n" ++
      s!"theorem exts_ok : top.c0.tree.exts (rootBox {r}) = ({appended}).map (rootBox {r}).follow := by\n  decide +kernel\n\n" ++
      s!"theorem good (hcorner : CornerGood) (hedge : (rootBox {r}).vc = 0 → EdgeGood) :\n" ++
      s!"    BoxGood (rootBox {r}) :=\n  root_good hcorner hedge top_ok exts_ok\n    ({combined})\n\n" ++
      s!"end Noperts.Triakis.FDK.R{r}\n"
    IO.FS.writeFile s!"{out}/R{r}.lean" src
    rootModules := rootModules ++ [s!"FDKernel.R{r}"]
  -- the main module: joint roots first, then plain roots (roots: per face, plain then joint)
  let mut jointCases := ""
  for f in List.range 6 do
    for k in List.range 4 do
      for jt in [1, 2] do
        let r := 9 * f + 1 + 2 * k + (jt - 1)
        jointCases := jointCases ++
          s!"  · rw [show jointRoot {f} {k} {jt} = rootBox {r} by decide +kernel]\n" ++
          s!"    exact FDK.R{r}.good corner_good (fun h => absurd h (by decide))\n"
  let mut plainCases := ""
  for f in List.range 6 do
    plainCases := plainCases ++
      s!"  · rw [show plainRoot {f} = rootBox {9 * f} by decide +kernel]\n" ++
      s!"    exact FDK.R{9 * f}.good corner_good (fun _ => edge_good jointGood)\n"
  let main := "\n".intercalate (rootModules.map (s!"import " ++ ·)) ++
    "\nimport Noperts.Triakis.FD.Corner\n\n" ++
    "/-! The kernel-only proof that the 11/20 triakis tetrahedron is not Rupert, with the\n" ++
    "fixed-direction trees (generated by `fdKernelGen`) and the corner inequalities. -/\n\n" ++
    "open Noperts.Triakis Noperts.Triakis.FD\n\nset_option maxRecDepth 100000\n\n" ++
    "namespace Noperts.Triakis.FDK\n\n" ++
    "theorem jointGood : JointGood := by\n  intro f hf k hk jt hjt\n" ++
    "  interval_cases f <;> interval_cases k <;> rcases hjt with rfl | rfl\n" ++ jointCases ++ "\n" ++
    "theorem plainGood : PlainGood := by\n  intro f hf\n  interval_cases f\n" ++ plainCases ++ "\n" ++
    "/-- The 11/20 triakis tetrahedron is not Rupert: every step checked by the kernel. -/\n" ++
    "theorem triakis_not_rupert_fd : ¬ IsRupert exactVerts := not_rupert_of_plainGood plainGood\n\n" ++
    "end Noperts.Triakis.FDK\n\n#print axioms Noperts.Triakis.FDK.triakis_not_rupert_fd\n"
  IO.FS.writeFile s!"{out}/Main.lean" main
  IO.println s!"{lines.length} roots, {totalChunks} chunks in {totalModules} modules"
