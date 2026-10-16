/-
The final module of the kernel-only proof that the 11/20 triakis tetrahedron is not Rupert.

This is the only checked-in file under `TriakisKernel/`; every module it imports is generated
from the certificate packs and is not in the repository. To produce and check them, run from the
repository root:

    scripts/fetch_packs.sh      # the certificate packs, into packs/
    scripts/gen_kernel.sh       # the generated modules, into TriakisKernel/
    lake build TriakisKernel  # checks everything (several hours; see README.md)

Every certificate here is checked by `decide +kernel`, so the proof does not depend on
`Lean.ofReduceBool` or compiled code; the `#print axioms` at the end confirms this.
-/
import TriakisKernel.Chart.Assembly
import TriakisKernel.Local.Assembly
import Noperts.Triakis.IsNotRupert
import TriakisKernel.Corner

open Noperts.Triakis Noperts.Triakis.CornerTree Noperts.Triakis.CornerCoverage
open Noperts.Triakis.AtlasProjectiveSolutionTree

set_option Elab.async false

namespace Noperts.Triakis

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The 11/20 triakis tetrahedron is not Rupert: every step checked by the kernel. -/
theorem triakis_not_rupert_kernel : ¬ IsRupert exactVerts :=
  not_rupert_of_root (ChartK.chart_root LocalK.headers_covered kernel_cornerCovered)

end Noperts.Triakis

#print axioms Noperts.Triakis.triakis_not_rupert_kernel
