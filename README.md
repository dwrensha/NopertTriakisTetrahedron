# The 11/20 triakis tetrahedron is not Rupert

<p align="center">
  <img src="assets/11-20-triakis-tetrahedron.webp" alt="The 11/20 triakis tetrahedron, rotating" width="400">
</p>

This project formally proves that the 11/20 triakis tetrahedron
does not have the [Rupert property](https://en.wikipedia.org/wiki/Prince_Rupert%27s_cube).
This polyhedron was [suggested by Tony Zeng](https://arxiv.org/pdf/2604.26531) as a candidate
for the simplest possible such "Nopert".
(It is not to be confused with the [Catalan triakis tetrahedon](https://en.wikipedia.org/wiki/Triakis_tetrahedron),
which might more verbosely be referred to as the "3/5 triakis tetrahedron".)

Our main formal assertion is `¬ IsRupert exactVerts`, where `IsRupert` is the Mathlib-only definition in
[`Noperts/MainTheorem.lean`](Noperts/MainTheorem.lean) and `exactVerts` are the vertices
defined in [`Noperts/Triakis/Vertices.lean`](Noperts/Triakis/Vertices.lean).

This project grew out of the
[Noperthedron formalization](https://github.com/jcreedcmu/Noperthedron), and shares some of
its infrastructure.

## Checking the proof

Install [Lean](https://lean-lang.org/install/manual/) and Rust with Cargo, then run

```sh
lake exe cache get
scripts/prove_fd.sh
```

The first command downloads prebuilt Mathlib. The script runs the fixed-direction search,
generates Lean modules under `FDKernel/`, and checks the full theorem
`Noperts.Triakis.FDK.triakis_not_rupert_fd : ¬ IsRupert exactVerts`. The final
`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.
The kernel checks all certificates, including the ones found by floating-point search.
No certificate packs or Python installation are needed. Plain `lake build` builds the library.

On a 16-core machine a clean run of `scripts/prove_fd.sh` took **47 CPU-minutes**
(4 minutes 37 seconds elapsed). This includes the Rust build, search, Lean project
build and kernel verification, with Mathlib and other dependencies already built.
Peak sampled memory was about 11 GiB across processes (proportional set size).

## How the fixed-direction proof works

* The outer view is `n = (1, p, q)` with `0 ≤ q ≤ p ≤ 1`. Projection uses the basis
  `(-p, 1, 0), (-q, 0, 1)` of `n^⊥`, so everything is polynomial in `p, q`. The relative
  rotation is `Cay(ρ c)` with `c` on a face of the cube.
* The [Rust search](search) subdivides boxes until it can exclude them from the domain,
  hand them to a special case, or find a balanced certificate with fixed rational
  directions satisfying `Σ wₖ = 0` and `Σₖ Wₖ·(Cay Sₖ - Tₖ) ≥ 0`.
  The [checker](Noperts/Triakis/FD/Checker.lean) checks outer maximizers at the box corners.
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

The search produces 54 roots and 18,721 leaves in `.fd-data/tree.txt` (about 0.9 MB).
[`fdKernelGen`](fdKernelGen.lean) splits the trees into 2,297 chunks across 164 modules
for parallel checking. [TreeSound.lean](Noperts/Triakis/FD/TreeSound.lean) proves that
these checks, together with `corner_good`, suffice.

### Running the stages separately

```sh
mkdir -p .fd-data
cargo build --release --manifest-path search/Cargo.toml
OUT=.fd-data/tree.txt search/target/release/triakis-search
lake build fdKernelGen
.lake/build/bin/fdKernelGen .fd-data/tree.txt FDKernel 16 20
lake build FDKernel.Main
```

For a faster check after the search, the native proof trusts the Lean compiler as
`native_decide` does. Both tools take just the tree file.

```sh
lake build fdCheck constructTriakisFD
.lake/build/bin/fdCheck .fd-data/tree.txt
.lake/build/bin/constructTriakisFD .fd-data/tree.txt
```

To rediscover the 18 identities, run the optional generator with NumPy and SciPy.
It uses linear programming to select products of inequalities, then solves for the
coefficients over the rationals. Different solver versions may find different identities.

```sh
python3 scripts/corner_identities.py > CornerData.lean &&
  mv CornerData.lean Noperts/Triakis/FD/CornerData.lean &&
  lake build Noperts.Triakis.FD.Corner
```
