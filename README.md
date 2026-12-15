# The 11/20 triakis tetrahedron is not Rupert

<p align="center">
  <img src="assets/11-20-triakis-tetrahedron.webp" alt="The 11/20 triakis tetrahedron, rotating" width="400">
</p>

This project formally proves that the 11/20 triakis tetrahedron
does not have the [Rupert property](https://en.wikipedia.org/wiki/Prince_Rupert%27s_cube).
This polyhedron was [suggested by Tony Zeng](https://arxiv.org/pdf/2604.26531) as a candidate
for the simplest possible such "Nopert".
(It is not to be confused with the [Catalan triakis tetrahedron](https://en.wikipedia.org/wiki/Triakis_tetrahedron),
which might more verbosely be referred to as the "3/5 triakis tetrahedron".)

Our main formal assertion is `¬ IsRupert exactVerts`, where `IsRupert` is the Mathlib-only definition in
[`Noperts/MainTheorem.lean`](Noperts/MainTheorem.lean) and `exactVerts` are the vertices
defined in [`Noperts/Triakis/Vertices.lean`](Noperts/Triakis/Vertices.lean).

This project grew out of the
[Noperthedron formalization](https://github.com/jcreedcmu/Noperthedron), and shares some of
its infrastructure.

## Checking the proof

Install [Lean](https://lean-lang.org/install/manual/), clone this project, then run

```sh
lake exe cache get
lake build
```

The first command downloads prebuilt Mathlib. The default build runs the search
in Lean and checks the full theorem in [FDKernel/Main.lean](FDKernel/Main.lean).
There are no external certificate files or code generation steps.
Only Lean and its project dependencies are required.

```lean
import FDKernel.Main

#check (Noperts.Triakis.FDK.triakis_not_rupert_fd : ¬ IsRupert Noperts.Triakis.exactVerts)
#print axioms Noperts.Triakis.FDK.triakis_not_rupert_fd
```

The final module prints the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`. The kernel checks all certificates found by floating-point search.

On a 16-core machine, a clean `lake build` took **3 minutes 7 seconds** elapsed
(36.6 CPU-minutes), with peak sampled memory of about 7 GiB across processes
(proportional set size). This includes compiling the Lean search, finding the
certificates, building the library and checking the proof. Mathlib and the
other dependencies were already built.

## How the fixed-direction proof works

* The outer view is `n = (1, p, q)` with `0 ≤ q ≤ p ≤ 1`. Projection uses the basis
  `(-p, 1, 0), (-q, 0, 1)` of `n^⊥`, so everything is polynomial in `p, q`. The relative
  rotation is `Cay(ρ c)` with `c` on a face of the cube.
* The [Lean search](FDSearch.lean) subdivides boxes until it can exclude them from the domain,
  hand them to a special case, or find a balanced certificate with fixed rational
  directions satisfying `Σ wₖ = 0` and `Σₖ Wₖ·(Cay Sₖ - Tₖ) ≥ 0`.
  The [checker](FDChecker.lean) checks outer maximizers at the box corners.
  In homogenized box coordinates `zᵢ = tᵢ / (1 - tᵢ)`, the coefficients of the inequality
  are the tensor Bernstein coefficients up to positive binomial factors.
  [Kronecker substitution](Noperts/Triakis/FD/Kron.lean)
  packs them into one integer. A bit mask checks all coefficient signs at once.
* Around the edge-on view `(1, 9/31, 9/31)` (the edge `p₀q₁`), the view offset and
  `ρ` are blown up jointly.
* Near `(1, 1, 0)`, [a direct proof](Noperts/Triakis/FD/Corner.lean) covers the corner
  including exact alignment. Write the view as `(1+s, 1-s, t)` up to scale, with
  `0 ≤ s,t ≤ 1/4`, and the Cayley vector as `(a+b, a-b, c)`, with `|a|, |b|, |c| ≤ 1/4`.
  [Supporting lines](Noperts/Triakis/FD/CornerForms.lean) on the left, right and bottom
  eliminate translation. A strict passage would make every resulting gap positive.
  The flip reduction also gives `2s² + t² ≥ 4(bt - cs)`.
  The silhouette changes at `11t = 9s`. Splitting at this line and by the signs of
  `a, b, c` gives 16 cases, two of which split again at `22b = 9|c|`.
  In each case an [integer identity](Noperts/Triakis/FD/CornerData.lean) writes zero
  as a positive multiple of a gap plus a sum of nonnegative terms. The
  [identity checker](Noperts/Triakis/FD/Identity.lean) verifies the polynomial equality exactly.

### Parallel kernel checking

The search covered 54 root boxes with 18,721 leaves in a reference run.
Lake compiles [FDSearch.lean](FDSearch.lean) for the elaborator. At each box the
search ranks triples of directions by their projected support gaps at the midpoint.
It rounds all but the last weighted direction to dyadic rationals and chooses the
last to make the sum exactly zero. The search tests the resulting certificate
with the same integer predicate used by the kernel.

[Prove.lean](FDKernel/Prove.lean) splits the work into 16 batches. Each worker
searches one piece at a time, then asks the kernel to check trees of at most
16 leaves by reflexivity. It joins these proofs with `certified_split`.
[All.lean](FDKernel/All.lean) reassembles the pieces and checks coverage of the
entire root list. [TreeSound.lean](Noperts/Triakis/FD/TreeSound.lean) connects
the checked trees and `corner_good` to the geometric statement.

* `lake build Noperts` checks the general soundness proof and the corner argument.
* `lake build FDKernel.Batch0` runs one batch. Lake caches each batch separately.
* `lake build` checks all batches and the final theorem.

### Rediscovering the corner identities

To rediscover the 18 identities, run the optional generator with NumPy and SciPy.
It uses linear programming to select products of inequalities, then solves for the
coefficients over the rationals. Different solver versions may find different identities.

```sh
python3 scripts/corner_identities.py > CornerData.lean &&
  mv CornerData.lean Noperts/Triakis/FD/CornerData.lean &&
  lake build Noperts.Triakis.FD.Corner
```
