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

## Structure of the proof

Our strategy is to subdivide the configuration space into many small regions
and then to prove that no Rupert passage exists for any of them.
The soundness of this strategy is formalized as `not_rupert_of_valid_table` and `not_rupert_of_root`
in [`IsNotRupert.lean`](Noperts/Triakis/IsNotRupert.lean).

The data of the subdivision lives in "pack" files (totalling about 1.2 GB, 121 MB compressed),
published as the release [`data-v1`](https://github.com/dwrensha/NopertTriakisTetrahedron/releases/tag/data-v1);
`scripts/fetch_packs.sh` downloads them into `packs/` and verifies their checksums.

There are three different kinds of table holding the data.

* a chart table (`chart0.pack`): projective edge-cycle and balanced-triple certificates over
  a Cayley atlas of rotations;
* local tables (`local-NN.pack`): neighbourhoods of the symmetric poses;
* corner tables (`corner-*.pack`): blow-up coordinates around the corner views where the
  shadows touch at vertices.


## Getting started

[Install Lean](https://lean-lang.org/install/manual/), clone this project, then:

```
lake exe cache get
lake build
```

Run `lake exe cache get` first: it downloads prebuilt Mathlib, which `lake build` would
otherwise compile from source (several hours).


## Levels of trust

### Native proof

[`constructTriakis`](constructTriakis.lean) reads the certificate packs, checks them with
compiled code (trusting the Lean compiler, as `native_decide` does) and constructs the proof:

```
scripts/fetch_packs.sh
lake build constructTriakis
.lake/build/bin/constructTriakis packs
```

On a 16-core machine this takes about 30 minutes (about 6 CPU-hours).

### Kernel-only proof

The same certificates can be checked by the Lean kernel alone, with no trust in compiled code:
the resulting theorem `triakis_not_rupert_kernel : ¬ IsRupert exactVerts` depends only on
the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

This uses integer and packed-`Nat` checkers that the kernel evaluates quickly
(`LocalKernel*`, `CornerKernel*`, `ChartKernel*`, `CornerAffTree`), each proved sound in
`Noperts/Triakis`, and generators that split the certificate data into kernel-checked
modules under `TriakisKernel/`:

| generator | output |
|---|---|
| [`chartKernelGen`](chartKernelGen.lean) | the chart table: 659 modules of `decide +kernel` chunks, and their assembly |
| [`localKernelGen`](localKernelGen.lean) | the 60 local tables, each split into slices checked in parallel |
| [`kernelCorner`](kernelCorner.lean) `ktreegen` | the 70 integer corner tables |
| [`cornerAffGen`](cornerAffGen.lean) | the corner tables that need an affine reparametrization |

To generate and check it:

```
scripts/fetch_packs.sh      # the certificate packs, into packs/
scripts/gen_kernel.sh       # the generated modules, into TriakisKernel/ (about 45 minutes)
lake build TriakisKernel    # checks them (about 2.5 hours)
```

Each generated module stays within a few GB of memory, so Lake can check them all at full
parallelism: on a 16-core, 94 GB machine the whole kernel proof takes about 37 CPU-hours,
roughly 2 hours 25 minutes of wall-clock time. The generated modules are not checked in, and
`TriakisKernel` is not a default target (plain `lake build` builds only the library). They
load their data by repo-relative paths, so run `lake build TriakisKernel` from the repository
root. [`scripts/kernel_corner_tables.tsv`](scripts/kernel_corner_tables.tsv) lists the corner
tables with their roots and generators, and
[`scripts/gen_kernel_extra.py`](scripts/gen_kernel_extra.py) writes corner table 49 and the
final module `TriakisKernel/Main.lean`.

## The fixed-direction proof

An alternative to the chart and local tables, following the Cayley-coordinate proof of the
[Noperthedron](https://github.com/jcreedcmu/Noperthedron), lives in
[`Noperts/Triakis/FD`](Noperts/Triakis/FD). The corner region (`cornerEps = 3/16` around the
view `(1,1,0)`) still uses the corner tables.

* The outer view is `n = (1, p, q)` with `0 ≤ q ≤ p ≤ 1`, projected with the basis
  `(-p, 1, 0), (-q, 0, 1)` of `n^⊥`, so that everything is polynomial in `p, q`; the relative
  rotation is `Cay(ρ c)` with `c` on a face of the cube (a blow-up of the identity).
* A leaf is a balanced certificate with *fixed* rational directions: `Σ wₖ = 0` and
  `Σₖ Wₖ·(Cay Sₖ - Tₖ) ≥ 0`. The inequality is written in the homogenized box coordinates
  `zᵢ = tᵢ / (1 - tᵢ)`, where its coefficients are the tensor Bernstein coefficients, and is
  evaluated once at powers of a large base (Kronecker packing): one big-integer computation
  whose digits must all be nonnegative. The outer maximizers are checked at the box corners.
* Around the edge-on view `(1, 9/31, 9/31)` (the edge `p₀q₁`) the view offset and `ρ` are
  blown up jointly.
* `FD.not_rupert_of_fd : RootsOK → CornerCovered → ¬ IsRupert exactVerts`.

The certificate tree (54 roots, 23,979 leaves, 1.2 MB) is produced by the floating-point search in
[`search/`](search) (about 25 seconds on 16 cores; the output is deterministic):

```
cd search && cargo build --release
CORNER=0.1875 CW=0.25 DEPTH=60 OUT=../.fd-data/tree.txt ./target/release/triakis-search
cd ..
lake build fdCheck constructTriakisFD fdKernelGen
.lake/build/bin/fdCheck .fd-data/tree.txt                                     # exact check, ~13 seconds
.lake/build/bin/constructTriakisFD .fd-data/tree.txt packs/corner-v2.pack     # native proof, ~10 minutes
```

The kernel-only version cuts the tree into 3,036 chunks in 200 generated modules under
`FDKernel/` and reuses the corner tables (`TriakisKernel/Corner.lean`, which needs the corner
modules of `scripts/gen_kernel.sh`):

```
.lake/build/bin/fdKernelGen .fd-data/tree.txt FDKernel 16 20
lake build FDKernel.Main
```

The fixed-direction modules alone (`lake build +FDKernel.R0 … +FDKernel.R53`) take about
52 CPU-minutes (under 4 minutes on 16 cores, 12 GB peak); the corner modules account for the
rest of the build.

It ends with `Noperts.Triakis.FDK.triakis_not_rupert_fd`, which depends only on
`[propext, Classical.choice, Quot.sound]`.

## Other contents

`checkTriakisRows`, `checkCornerPack`, `checkLocalPack`, `triakisDryRun`, `compact*`,
`shareCorner` and `bench*Row` are tools for validating, compacting and profiling the
certificate tables.
