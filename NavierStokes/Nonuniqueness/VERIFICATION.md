# Verification summary: the Lean proof of Theorems 1 and 2 of Hou, Wang and Yang

This is the record of how the Lean proof was checked, for the paper *Formalizing Leray–Hopf Nonuniqueness for the
Unforced Navier–Stokes Equations* (R. J. George, C. Yang, P. Song, T. Y. Hou and A. Anandkumar,
[arXiv:2612.04720](https://arxiv.org/abs/2612.04720)) and its readers. The paper formalized is T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness
of Leray–Hopf solutions to the unforced incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, cited below as
HWY. 1 December 2026; the clean rebuild from a fresh clone was added on 2 December 2026, the build and the axioms
of the release of 6 December 2026 on 6 December 2026, and the checks of 8 December 2026 (Comparator, a second
replay, the dependency closure of Theorems 1 and 2, and the theorems with every exponent) on 8 December 2026.

Our paper prints no commands, so they are collected here: the final revision and its dependencies, the November
numerical inputs, the build and its result, the printed axiom dependencies of the final theorems, and the Comparator
checks, given separately for the November construction, for the determinant construction and for Theorems 1 and 2
as HWY print them. Everything reported
here comes from the default build profile, in which Lean's kernel checks every proof and every certificate.

## 1. The theorems and the declarations that prove them

None of these declarations has a hypothesis. The first five are in the namespace
`NavierStokes.Nonuniqueness.Exact.November`, all but `exists_profileEigenpair_sharp` in
`NavierStokes/Nonuniqueness/Exact/Candidates/Nonuniqueness.lean`.

| Declaration | What it states | Our paper | Compared with HWY by |
|---|---|---|---|
| `November.numericalBounds` | The record `NumericalBounds` (`Exact/Candidates/Printed.lean`): the displays (4.65) to (4.72) and (4.74) to (4.87) of HWY Section 4.5.1 and the bound Θ_s^v ≤ 33.6 of Section 4.5.3, as statements about the November fields. (4.73) is a separate theorem, proved for every field of its class and not only for the data. | Section 6 | hand, display by display (README of `NavierStokes/Nonuniqueness/Exact/`) |
| `November.exists_profileEigenpair` | HWY Theorem 2 with Propositions 1 and 2, near the November data: a weak solution (Ũ, ṽ, λ̃) of (1.12) with λ̃ < 0, Ũ smooth with the far field (1.13), ṽ ≠ 0, ‖U‖_{L²} ≤ 2(1 + 4.29)ε_U/a^U and ‖v‖_{L²} + \|λ\| ≤ 1700(ε_v + ε_U). | Section 4 | hand |
| `November.exists_profileEigenpair_sharp` | There exist U, v and λ with every conclusion of `exists_profileEigenpair` and moreover the sharper bounds of HWY Section 4.5: ‖U‖_{L²} < 0.000487 (4.95), ‖∇U‖_{L²} < 0.000445 (4.96), \|λ\| < 0.00243 (4.103) and λ̃ = λ̄ + λ < −0.1106 (Step 6, p. 47). In `Exact/Candidates/SharpBounds.lean`. | Theorem 4.3 | hand |
| `November.exists_lerayHopfFamily_bogovskii` | HWY Theorem 1 with its last sentence, along the original arguments, for the datum built from the far field of the November profile: infinitely many distinct suitable Leray–Hopf solutions, none of which satisfies (1.3) on any [0, T), T > 0. | Theorem 2.1, with clause (iv) | hand |
| `November.nonuniqueness` | The proposition `NavierStokes.Nonuniqueness.Statement` of the independent statement file `ComparatorChallenges/NavierStokesNonuniqueness.lean`: HWY Theorem 1 without its last sentence, asking more than the printed words in three clauses (u_n(0) = u_in almost everywhere, the mixed norms also for infinite exponents, the datum in L^q also for q < 1); of the three, only the infinite exponents add mathematical content, since the exponents below one follow from the compact support of the datum and the initial value only fixes the representative at t = 0. The profile and the eigenpair of Theorem 2 come from the November data as in HWY. The step from them to the solutions is `Statement.of_unstableProfile`, the theorem of the determinant construction for every unstable profile, and not Section 2.2 of HWY. Section 2.2 is the route of `November.exists_lerayHopfFamily_bogovskii`, and the challenge NavierStokesNonuniquenessExact is the Comparator check of a theorem derived from it (Section 6). | Listing 1 | Comparator, November configuration (Section 6) |
| `NavierStokes.nonuniqueness` | The same proposition, proved by the determinant construction with its own data (Section 7). | Listing 1, Section 5 | Comparator, determinant configuration (Section 6) |
| `NavierStokes.Nonuniqueness.Exact.prodiSerrinUniqueness` | The uniqueness theorem of Prodi and Serrin for Definition 1: a Leray–Hopf solution on ℝ³ × [0, T) with (1.3) agrees almost everywhere with every Leray–Hopf solution with the same datum. With it, `NavierStokes.Nonuniqueness.LerayHopfFamily.not_isProdiSerrin` gives the failure of (1.3) at T = 1 for every datum and sequence of solutions with the other clauses of Theorem 1. | Section 2 | hand |

In Lean the two theorems of HWY read as follows. Here H = H¹(ℝ³)³; `Ubar`, `lambdaBar`, `vbarH1` and `datum` are Ū,
λ̄, v̄ ∈ H and the angular datum A of Ū for the November data; `vbar` and `qbar` are v̄ and q̄ as functions;
`profile.stationaryResidual` is E^U; `epsU`, `epsV`, `aU` are ε_U, ε_v, a^U. `bogovskiiDatum B u_A R` is
u_loc = χu_A − B(∇χ·u_A) of HWY Section 2.2 with u_A(x) = \|x\|⁻¹A(x/\|x\|), the cutoff χ at radius 13R/12 and B a
Bogovskii operator on the shell R < \|x\| < 7R/3.

```lean
-- Theorem 1 (November.exists_lerayHopfFamily_bogovskii)
∃ (B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3) (R : ℝ) (u : ℕ → ℝ → ℝ^3 → ℝ^3),
  IsBogovskiiShell B ∧ 1 ≤ R ∧
  LerayHopfFamily (bogovskiiDatum B (fun x ↦ ‖x‖⁻¹ • datum x) R) u ∧
  ∀ (n : ℕ) (T : ℝ), 0 < T → ¬IsProdiSerrin T (u n)

-- Theorem 2 (November.exists_profileEigenpair)
∃ (U v : H) (lam : ℝ),
  ProfileEigenpair (smoothProfile Ubar U) (vbarH1 + v) (lambdaBar + lam) datum ∧
  vbarH1 + v ≠ 0 ∧
  ProfilePerturbation Ubar profile.stationaryResidual epsU (2 * (1 + 429 / 100) / aU) U ∧
  EigenpairPerturbation Ubar U lambdaBar vbarH1
    (eigenResidual vbar qbar lambdaBar) epsU epsV 1700 lam v
```

The record `LerayHopfFamily` has one field for each phrase of Theorem 1, and `ProfileEigenpair` one for each clause of
Theorem 2. Where the printed words leave a choice the statements fix one reading, and Section 2 of our paper gives the
ones that matter: "distinct" is "differ on a set of positive measure of [0, 1] × ℝ³"; "on ℝ³ × [0, 1]" is Definition 1
with T = 1 together with smoothness on (0, 1] × ℝ³; the datum is in L^q for real 1 ≤ q < 3; the mixed norms are finite
for real q ≥ 2 and s ≥ 1 with 3/q + 2/s > 1; the last sentence is read as two halves, the mixed norms and the failure of
(1.3); and the weak equations of Theorem 2 are tested with smooth, compactly supported, divergence-free fields. HWY
print no lower bound on q for the datum or on s. Below the bounds 1 ≤ q and s ≥ 1 the clauses follow from the compact
support of the datum and from the finite length of [0, 1], and `Exact/Candidates/AllExponents.lean`, added to `main`
on 8 December 2026, proves them: `LerayHopfFamily.memLp_datum_of_lt` (the datum in L^q for every q < 3),
`LerayHopfFamily.mixedNorm_of_pos` (the mixed norms for every real q ≥ 2 and s > 0 with 3/q + 2/s > 1), and
`November.exists_lerayHopfFamily_bogovskii_of_pos`, Theorem 1 for the November data with both and with its last
sentence. All three depend on `propext`, `Classical.choice` and `Quot.sound` only. Lean
proves clause (iv) from a lower bound on ‖u_n(t)‖_{L^q} as t → 0, without a uniqueness theorem. The sharper numbers
(4.95), (4.96), (4.103) and λ̃ < −0.1106 are a separate existential statement: by
`November.exists_profileEigenpair_sharp` there exist U, v and λ with every conclusion of
`November.exists_profileEigenpair` and moreover ‖U‖_{L²} < 0.000487, ‖∇U‖_{L²} < 0.000445, \|λ\| < 0.00243 and
λ̃ < −0.1106.

## 2. The final revision and its dependencies

| | Repository | Commit |
|---|---|---|
| BlowupZoo | github.com/lean-dojo/BlowupZoo | `5fc473b5a8dddb4a254566e3237068ff90915bd2`, the root commit "Fresh release" of `main`, 1 December 2026 |
| PDEAtlas (Lake package `LeanPDE`) | github.com/lean-dojo/PDEAtlas | `c11d50e04cce483dad4da0d43d70e4bbec6150da` ("Fresh release", 1 December 2026) |
| SymLean | github.com/lean-dojo/SymLean | `e3c3c6e4a711911446f1449986ab59d34fb3d60a` ("Fresh release", 1 December 2026) |
| FloatLib | github.com/lean-dojo/FloatLib | `977034049972c6d559debd6ba7603b9619ec98df` (tag v4.2.0) |
| Mathlib | github.com/leanprover-community/mathlib4 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (v4.36.0) |
| Lean | github.com/leanprover/lean4 | v4.36.0 (`lean-toolchain`: `leanprover/lean4:v4.36.0`) |

Below, "this commit" is that BlowupZoo commit, and every result below is for this commit with the packages of the
table, unless it says otherwise. `lake-manifest.json` at that commit pins these packages and the ones Mathlib depends on (batteries, aesop, Qq,
ProofWidgets4, plausible, import-graph, LeanSearchClient, lean4-cli).

The commits on top of it change documentation (this file, READMEs, NOTICE, `CITATION.cff`, module texts and file
headers), add the Comparator configuration `DeGregorioBlowupExtended.json`, change the text of one message of
`Constants` with its test, and change the `fast` profile of `lakefile.lean`, which now checks every certificate in the
kernel like the default profile. One of them, on 3 December 2026, replaces sixteen `grind` steps in ten modules of
levels 5 and 6 by `add_le_add`, `ring` and `linarith`, with the same statements:
`BoussinesqBlowup/TowerData/Escalation.lean`, `EulerBlowup/Tower/BaseRun/RunFacts/SlotBox.lean` and eight modules of
`BoussinesqBlowup/Original/` and `Euler/Original/`. None of these ten modules is in the closure of Theorems 1 and 2 or
of the determinant construction. Another removes `ExactCert/EigenResidual/EigenRows.lean`, a module that only
imported six modules of data rows, whose three importers now import the six directly. No statement or proof of a
BlowupZoo module of the closure of Theorems 1 and 2 changed. The later commits of December 2026 also move the pins to
FloatLib 4.3.0 and to the SymLean and PDEAtlas of December 2026. The new pins change the code of six package modules
that the proofs of Theorems 1 and 2 use, five of FloatLib and one of SymLean (`CAS.Continuum.Quadrature.Gaussian.Remainder`),
so the release of 6 December 2026 is a new build of the proof. It was checked by the build of machine 1 and the axioms
(Sections 4 and 5), by Comparator on 8 December 2026 (Section 6), and in part by the replay of 8 December 2026
(Section 4). The default profile, which every result below uses, is unchanged.

We checked the proof on two Linux machines. Machine 1 built and checked a working tree of BlowupZoo, and machine 2
built a fresh clone of this commit (Section 4). The Lean files of the working tree's libraries,
`lakefile.lean`, `lake-manifest.json` and `lean-toolchain` are those of this commit, and its packages were checked
out at the commits of the table (in the PDEAtlas checkout one script of its website,
`Blueprint/Tools/optimize-site.mjs`, was an older copy; no Lean file differs). The working tree also has our Python
generators and tool scripts, among them the axiom scripts quoted in Section 5; the public repository leaves them
out, since it holds the library only. They are in the Zenodo archive of our paper ([10.5281/zenodo.24760820](https://doi.org/10.5281/zenodo.24760820)), with the build
and Comparator logs of both machines: the programs that the module texts of level 8 name are in its folder
`generation/NavierStokes/Nonuniqueness/Computation/`, and the scripts in `verification/scripts/`.

## 3. The November numerical inputs

The inputs are the 48 MAT files in `data/external/` of github.com/HouGroup2026/3d-navier-stokes-nonuniqueness at
commit `1e20aa460d161a20ac11737ef6b5bc03ccf3801f` (1e20aa4, committed 15 November 2026 at 21:28 Pacific time; it is
still the head of `main` on 1 December 2026). The folder at that commit has 48 files, and the README of
`NavierStokes/Nonuniqueness/Exact/Data/` and its seven `provenance.json` records list the same 48.

| Folder of `Exact/Data/` | Source | What it is | Tables | Numbers | Scalars |
|---|---|---|---:|---:|---:|
| `Profile/` | `UP.mat` | the approximate profile Ū, P̄, 700 radial by 350 angular modes | 4 | 980,350 | 1 |
| `Eigenpair/` | `up_eig.mat` | the approximate eigenpair v̄, q̄, λ̄ as stored, 300 by 150 | 4 | 180,150 | 2 |
| `Auxiliary/` | `up_w.mat` | the trial field of the bound (4.87) on M₅^v | 4 | 180,150 | 5 |
| `Compensation/` | `approx_Q.mat` | the six entries of the compensation matrix Q | 6 | 270,000 | 3 |
| `BallEigenpairs/` | `eig.mat` | the 18 even and 25 odd retained eigenpairs on the ball | 4 | 54,169 | 0 |
| `InverseEven/` | `phi_even/UP_phi_0.mat` to `UP_phi_17.mat` | the 18 even inverse fields | 72 | 3,242,700 | 18 |
| `InverseOdd/` | `phi_odd/up_phi_0.mat` to `up_phi_24.mat` | the 25 odd inverse fields | 100 | 4,503,750 | 50 |
| All | 48 files | | 194 | 9,411,269 | 79 |

Lean holds every binary64 number of these files as its 64-bit word, one word of 16 hexadecimal digits per line, and
reads each word as an exact dyadic rational. Nothing is rounded and no decimal is read. Every module that embeds a
table states the length and the SHA-256 of its text (SymLean's `pinned_hex%`), and it does not compile if either
differs. The `provenance.json` of each folder records the SHA-256 of its source files. The 48 digests are listed in
Appendix A; on 1 December 2026 we checked them again against the files of commit 1e20aa4, and all 48 agree.

What Lean takes from the authors' code without proof is how the arrays are read: the bases, normalizations and signs
of the loaders (`src/My_Vector.jl`, `src/Matrix_Func.jl`) and of the notes in `docs/` at the same commit, recorded
array by array in the `provenance.json` files. For example, as the loader does, the polar component of each velocity
is recomputed from the radial one by the divergence relation, and v̄, q̄ are the stored eigenfunction and pressure
divided by the L² norm of the stored velocity, with λ̄ the stored eigenvalue shifted, as Assumption 1 allows, so that
the residual at λ̄ is orthogonal to v̄. Theorems 1 and 2 are existence statements, so their truth does not depend on
these readings. What depends on them is that the displays (4.65) to (4.87) are statements about the authors' fields.

## 4. The build

### Commands

```sh
lake build NavierStokesNonuniquenessExact   # Theorems 1 and 2, with the data and certificate libraries they import
lake build NavierStokesNonuniqueness        # the determinant construction
```

Neither library is a default target, so a plain `lake build` leaves them out. No `-K` option is given, so the
certificate profile is the default `kernel`: every certificate, those written `cega [fast]` included, is checked by
the kernel, and the build writes into `.lake/build`. The certificate libraries are compiled with warnings as errors, so a `sorry` stops the build.

### Machine 1: the build of the working tree

The build of this tree was a sequence of `lake build` calls on the same working tree, each of all 68 libraries of
the package, all in the default profile. The first started on 30 November 2026 at 04:30 UTC. We stopped and started
it again while fixes went in and when the PDEAtlas and SymLean packages moved to their new commits (Lake compiles
again only what changed), and the last call, from 14:21 UTC with 40 parallel jobs, ended on 1 December 2026 at
07:24:56 UTC with exit code 0 (73,767 jobs). Every module of the closure of Theorems 1 and 2 was compiled in these
calls. The commits made while the last call ran and after it changed comments and documentation, removed linter
warnings in `NavierStokes/Unforced/` without changing a statement, and moved the manifest to the PDEAtlas and
SymLean commits of Section 2, which differ from the commits built only in files that no BlowupZoo library compiles.
Two more `lake build` calls of the 68 libraries compiled the modules that these commits touched or that import
them: the first, from 07:28 UTC, we stopped after two and a half minutes for the last comment fixes, and the second
ended at 08:08 UTC with exit code 0. Then `lake build --no-build` over all 68 libraries reported every target up to
date (73,767 jobs), so every module was compiled from the sources of this commit. The single command `lake build NavierStokesNonuniquenessExact` compiles part of this build: the closure of Theorems
1 and 2 and the other modules of that library.

### Machine 2: a clean rebuild from a fresh clone

On 1 and 2 December 2026 machine 2 built both libraries again, from a fresh clone of this repository at the commit
`5fc473b5a8dddb4a254566e3237068ff90915bd2` ("Fresh release"), in one build with 64 compilers in parallel, one
thread each, which the build driver LakeFleet distributed over 8 nodes of a cluster, 8 compilers on each node.
Afterwards plain `lake build --no-build` reported every target up to date (below). Only Mathlib's compiled files came from its official cache. Every other module, of BlowupZoo and of its
packages, was compiled from source in that clone; no `.lake` folder was copied in, and `lake update` was not run.
The clone had the toolchain `leanprover/lean4:v4.36.0` (Lake 5.0.0-src+611c117) and the packages at the commits that
its `lake-manifest.json` pins: Mathlib `fc4f59e577fe`, PDEAtlas `c11d50e04cce`, SymLean `e3c3c6e4a711` and FloatLib
`977034049972`, with Mathlib's own dependencies at their pinned commits.

```sh
git clone https://github.com/lean-dojo/BlowupZoo.git
cd BlowupZoo
git checkout 5fc473b5a8dddb4a254566e3237068ff90915bd2
lake exe cache get                                                    # Mathlib's compiled files; exit code 0
lake build NavierStokesNonuniquenessExact NavierStokesNonuniqueness    # one build, run by LakeFleet: 8 nodes, 8 compilers each
lake build --no-build NavierStokesNonuniquenessExact NavierStokesNonuniqueness
```

- The build ran from 1 December 2026, 20:34:47 UTC, to 2 December 2026, 09:52:01 UTC (13 h 17 min), and ended with
  `Build completed successfully (52289 jobs)` and exit code 0. An earlier start of the first library in the same
  clone, from 19:26 UTC, was stopped for this build, which kept its compiled files; the whole rebuild took about
  14 h 25 min.
- `lake build --no-build` of both libraries reported `All targets up-to-date (52289 jobs)`, exit code 0.
- The nine `#print axioms` lines of Section 8, saved as `Axioms.lean` and run with `lake env lean --setup <file>
  Axioms.lean` (the setup file names the compiled files of the four imports), printed exactly the output quoted in
  Section 5, exit code 0: `propext`, `Classical.choice` and `Quot.sound` for all nine theorems.
- After `Axioms.lean` was removed, `git status --short` printed nothing: the build left the clone unchanged.

### A second kernel check (machine 1)

The kernel checks each declaration when its module is compiled. We checked the proofs of the determinant
construction a second time: for each module, in a process of its own, the function `replayFromImports` of the
checker `leanchecker` of Lean v4.36.0 loads the module's imports from their compiled files and adds every
declaration of the module to the kernel again.

- All 4,438 BlowupZoo modules of the closure of `NavierStokes.Nonuniqueness`, the module of `NavierStokes.nonuniqueness`,
  pass (1 December 2026, 11:01 UTC to 14:03 UTC). 4,437 passed with a memory cap of 32 GB. One,
  `NavierStokes.Nonuniqueness.Determinant.OddBallVelTablesSpec`, needs more than 32 GB, and passed alone with a cap
  of 96 GB (389 s).
- The module of Theorems 1 and 2 passes too (1 December 2026, 13 s, with its imports loaded from their compiled
  files).
- Not replayed a second time: the packages (Mathlib, PDEAtlas, SymLean, FloatLib) and the other 8,631 BlowupZoo
  modules that the module of Theorems 1 and 2 imports, mostly the certificate modules of
  `NavierStokes/Nonuniqueness/ExactCert/`. The kernel checked them when they were compiled: in the build of machine 1,
  and again in the clean rebuild of machine 2, which compiled every module from source except those of Mathlib, whose
  compiled files came from its cache. For the release of 6 December 2026 the kernel checked them in the build of
  machine 1 (below), which compiled again what had changed and what imports it.
- The proofs use only part of what they import. The constants on which the proofs of Theorems 1 and 2
  (`November.exists_lerayHopfFamily_bogovskii`, `November.exists_profileEigenpair`) depend, computed in Lean on
  8 December 2026 at the Lean files of the release, lie in 13,235 modules, 9,495 of them BlowupZoo modules.
  `#print axioms` and Comparator do not list these constants. The replay of 1 December 2026 re-checked 923 of the
  9,495, at the version of that day, and none of the 7,868 of them in `ExactCert/`.
- On 8 December 2026, at the Lean files of the release, the same replay re-checked 229 of the 9,495, among them the
  module of Theorems 1 and 2, and all passed. The run was stopped before the end. The other modules of that closure were
  kernel-checked only when they were compiled.

### Cost

Lake prints a time for each module it compiles. Over the closure of Theorems 1 and 2 (13,070 BlowupZoo modules) these
times add up to about 671 hours, 613.2 of them in the 7,885 certificate modules. Each module's time is that of its
last compilation in the build above, which compiled every module of that closure. These are per-process times on
machine 1, with up to 40 modules compiled at once, not wall-clock times. On machine 2 the clean rebuild of both
libraries took 13 h 17 min of wall-clock time with 64 compilers in parallel. The longest module took 25 minutes.

| Certificates of | Modules | Hours |
|---|---:|---:|
| (4.65) | 411 | 13.1 |
| (4.66) to (4.69) | 823 | 33.6 |
| (4.70) to (4.72) | 912 | 45.2 |
| (4.74) to (4.76), with the matrices on the ball | 472 | 8.1 |
| (4.77), (4.79), (4.80), (4.83) to (4.86) | 1,376 | 58.2 |
| (4.78), (4.81), (4.82), (4.87) and Θ_s^v | 3,887 | 455.1 |
| (4.88) to (4.110), the arithmetic | 4 | 0.01 |
| All | 7,885 | 613.2 |

### Floating point

The default build checks every bound in exact arithmetic. With the Lake option `weak.cega.arithmetic=binary64`,
SymLean's `cega` encloses the real expressions of its bounds in binary64 intervals of FloatLib, rounded outward,
and the kernel checks those enclosures (for example $\pi^2\le9.8697$). The option changes only this enclosure
arithmetic. The input coefficients, the statements and the large integer and rational certificate checks are the
same in both modes, and those checks are exact in both. We ran the entire verification in both modes, both
constructions included, and every certificate passed. At this commit we compiled the modules that contain the
real-expression enclosures again in both modes, and they pass in both: 103.1 seconds of user time in the default
mode and 101.8 seconds with binary64, on machine 1; a second run gave 93.3 and 94.1 seconds.

### The release of 6 December 2026

The release of 6 December 2026 is the commit `adaef563d` of `main`. Its Lean sources are
those of the commit of Section 2 with the changes listed there, and its `lake-manifest.json` pins PDEAtlas
`69b65dd04186182aa355898ce14a82f2ba3a8834` and SymLean `27d1ee4cf3ecfca6255ab19679a7850be10caa10` (both of
5 December 2026) and FloatLib `cae852a3ad458573386ec4574c0a46960fb5ac30` (tag v4.3.0), with Mathlib and Lean as in
Section 2. We built it on machine 1 in the same working tree, with every package checked out at its pinned commit and
none of them changed, again as a sequence of `lake build` calls of all 68 libraries in the default profile (Lake
compiles again only what changed). The last call ran from 5 December 2026, 17:29 UTC, to 6 December 2026, 09:13:21
UTC (15 h 43 min) and ended with `Build completed successfully (73765 jobs)` and exit code 0. Then
`lake build --no-build` over all 68 libraries reported `All targets up-to-date (73765 jobs)`, so every module was
compiled from the sources of this release. On 8 December 2026, at a tree with the Lean files, `lakefile.lean`,
`lake-manifest.json` and `lean-toolchain` of the release, it reported the same. Since the release `main` has gained
commits of documentation and one module, `Exact/Candidates/AllExponents.lean` (Section 1).

## 5. Axioms

At this commit (1 December 2026, 10:58 UTC, machine 1) the `#print axioms` lines of Section 8 print the following.
On machine 2 they print the same (Section 4).

```text
'NavierStokes.Nonuniqueness.Exact.November.numericalBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'NavierStokes.Nonuniqueness.Exact.November.exists_profileEigenpair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NavierStokes.Nonuniqueness.Exact.November.exists_profileEigenpair_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NavierStokes.Nonuniqueness.Exact.November.exists_lerayHopfFamily_bogovskii' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NavierStokes.Nonuniqueness.Exact.November.nonuniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
'NavierStokes.Nonuniqueness.Exact.prodiSerrinUniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
'NavierStokes.Nonuniqueness.Exact.not_isProdiSerrin_of_lerayHopfFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NavierStokes.nonuniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
'NavierStokes.nonuniqueness_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The step from the theorem of Prodi and Serrin to the last sentence of Theorem 1, printed by our axiom scripts at this
commit (1 December 2026):

```text
'NavierStokes.Nonuniqueness.LerayHopfFamily.not_isProdiSerrin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

`#print axioms` follows every constant that a proof uses, the certificates and the data included, down to Lean's
primitives, so each line covers the whole proof of its theorem. `propext`, `Classical.choice` and `Quot.sound` are
the three standard axioms of Lean and Mathlib. An incomplete proof anywhere below would add `sorryAx`, and a
certificate accepted by compiled code (SymLean's option `cega.nativeCertificates`, or `native_decide`) would add an
axiom for that code.

Our axiom scripts (46 scripts, 14,034 theorems: the intermediate results of both constructions, among them Sections
2 to 4 of HWY, the assembly, the certificates of every display and the data, and those of the other levels of the
repository) printed nothing but these three axioms, and for some theorems none, at this commit on 1 December 2026.
The scripts are tools and are not in the public repository; the Zenodo archive has them, in
`verification/scripts/`. Section 8
gives the lines for the final theorems.

At the release of 6 December 2026 (Section 4), after its build, the nine lines of Section 8 printed exactly the output
quoted at the head of this section, and the same 46 axiom scripts, over the same 14,034 theorems, again printed
nothing but these three axioms, and for some theorems none (6 December 2026, machine 1). On 8 December 2026, at the
tree with the Lean files of the release of Section 4, the 46 scripts again printed the 14,034 theorems, none with an
axiom beyond these three.

## 6. Comparator

We ran Comparator on 1 December 2026, from 08:09 to 17:34 UTC, in the working tree of machine 1. These runs came
before the commit `5fc473b5a` of Section 2 (17:30 UTC), and their logs name the commit `d154e0324` of that morning.
The log of the last run of `lake comparator` (DeGregorioBlowupExtended, from 16:36 UTC) names `bc32f6774`, a commit
of that afternoon. The Lean files of the libraries, `lakefile.lean`, `lake-manifest.json` and `lean-toolchain` of both are
those of `5fc473b5a`. The logs also warn that the PDEAtlas checkout had local changes: that is the older copy of
one website script of Section 2. After these runs the release of 6 December 2026 changed 61 Lean files of the
libraries and moved the pins of PDEAtlas, SymLean and FloatLib (Sections 2 and 4). On 8 December 2026 we ran the
configurations NavierStokesNonuniquenessNovember and NavierStokesNonuniquenessExact again, in the same way, at a tree
with the Lean files, `lakefile.lean`, `lake-manifest.json` and `lean-toolchain` of the release, and both passed.

We ran the independent kernels nanoda and con-ron on 3 December 2026 at the revision of that day that replaced the
`grind` steps, only on the fourteen challenges outside level 8 named at the end of this section. Of level 8, nanoda
checked one certificate, one row of a node test (`ComparatorChallenges/README.md`). We did not run them again for
the release of 6 December 2026.

Comparator (github.com/leanprover/comparator) builds a statement file that imports only Mathlib, and the solution
module, in a sandbox, and exports both with lean4export. It then checks that the solution proves the theorems named
in the configuration with the same statements and the same definitions as the statement file, and that their proofs
use no axiom outside a permitted list, here `propext`, `Quot.sound` and `Classical.choice`. Finally it replays the
proofs in Lean's kernel. Lake's own `lake comparator` (part of Lean since v4.35.0) does the same, but it converts the
large number literals of our certificates to and from decimal in quadratic time, which is too slow for these three
configurations.

So we used the stand-alone Comparator at commit `865edc14486c3388e9225daa971da8e157488c3e` (the head of its `master`),
with its `lean-toolchain` set to `leanprover/lean4:v4.36.0` and its dependency lean4export at
`df81913eee5519d5a88ae5b0fd701b5298cc29ab` (lean4export's tag v4.36.0-rc1), and with the three patches in
`ComparatorChallenges/patches/` of BlowupZoo:

- `lean4export-nat-printer.diff`: lean4export prints a natural-number literal of more than 1,000 digits by divide
  and conquer instead of the quadratic `Nat.repr`.
- `lean4export-nat-parser.diff`: the parser of the export, which Comparator uses, reads such a literal by divide and
  conquer instead of the digit-by-digit `String.toNat?`.
- `comparator-kernel-replay.diff`: a configuration key `kernel_replay`. When it is `false`, Comparator stops after
  the statement, definition and axiom checks and does not replay the proofs.

The configurations `<Challenge>.statement.json` set `kernel_replay` to `false`. Comparator then checks the
statements, the definitions and the axioms. The proofs are those that the kernel checked in the build. The second
kernel check of Section 4 replayed, on 1 December 2026, the 4,438 modules of the closure of the module
`NavierStokes.Nonuniqueness` and the module of Theorems 1 and 2, and on 8 December 2026 229 of the 9,495 BlowupZoo
modules that the proofs of Theorems 1 and 2 use. Neither run replayed a module of `ExactCert/`, which holds most of
the certificates of the November construction. Comparator's sandbox is landrun, which is not installed on machine 1. We used in
its place a short script that runs each command of Comparator under bubblewrap (bwrap) with the same file grants. It
differs from landrun in three ways: a mount namespace takes the place of Landlock rules, there is no limit on which
files may be executed, and there is no network. We ran Comparator on machine 1, in the tree of the build, after
`lake build --no-build` had reported the challenge and the solution module up to date, so its own `lake build` calls
compiled nothing and it read the compiled files of our build. Comparator's protection against a tampered build
assumes a fresh clone in which it compiles the proof itself, which here means the whole build again.

The command, from the root of BlowupZoo:

```sh
COMPARATOR_LANDRUN=<landrun> COMPARATOR_LEAN4EXPORT=<patched lean4export> \
  lake env <patched comparator> ComparatorChallenges/<Challenge>.statement.json
```

A pass prints `Kernel replay skipped (kernel_replay = false): statements, definitions and axioms checked; kernel
acceptance of the solution is not checked here.` and then `Your solution's statements, definitions and axioms are okay
(no kernel replay).`

### The November construction

| | |
|---|---|
| Configuration | `ComparatorChallenges/NavierStokesNonuniquenessNovember.statement.json` |
| Statement file | `ComparatorChallenges.NavierStokesNonuniquenessNovember`: it imports `ComparatorChallenges.NavierStokesNonuniqueness` and states one theorem of type `NavierStokes.Nonuniqueness.Statement` |
| Solution module | `NavierStokes.Nonuniqueness.Exact.Candidates.Nonuniqueness` |
| Theorem | `NavierStokes.Nonuniqueness.Exact.November.nonuniqueness` |
| Permitted axioms | `propext`, `Quot.sound`, `Classical.choice` (nanoda off) |
| Result | Passed, 1 December 2026, 08:10 to 13:43 UTC (5 h 33 min): `Your solution's statements, definitions and axioms are okay (no kernel replay).` Passed again at the Lean files of the release, 8 December 2026, 00:42 to 05:48 UTC (5 h 6 min), with the same output. |

The November theorem needs a name of its own because Comparator finds a theorem by its name, and the solution module
of the November route imports the module of `NavierStokes.nonuniqueness`.

### The determinant construction

| | |
|---|---|
| Configuration | `ComparatorChallenges/NavierStokesNonuniqueness.statement.json` |
| Statement file | `ComparatorChallenges.NavierStokesNonuniqueness`, written from Theorem 1, Definition 1 and Remark 1 of HWY before there was a proof |
| Solution module | `NavierStokes.Nonuniqueness` |
| Theorem | `NavierStokes.nonuniqueness` |
| Permitted axioms | `propext`, `Quot.sound`, `Classical.choice` (nanoda off) |
| Result | Passed, 1 December 2026, 08:10 to 09:30 UTC (1 h 20 min): `Your solution's statements, definitions and axioms are okay (no kernel replay).` |

### The third challenge

NavierStokesNonuniquenessExact states Theorems 1 and 2 as v3 prints them, with Mathlib alone and
with the last sentence of Theorem 1, in the readings (E1) to (E11) at the head of its statement file. Where the
printed words leave a choice, these readings are those of the Lean proof (the README of
`NavierStokes/Nonuniqueness/Exact/`). In three phrases of Theorem 1, the initial value, the infinite exponents and the
exponents of the datum below one, the statement file reads the printed words, and so it asks less than
`NavierStokes.Nonuniqueness.Statement` of Section 1. Both statement files take s ≥ 1 for the mixed norms (Section 1).
The theorem of the challenge, `NavierStokes.nonuniqueness_exact`, is derived in `NavierStokes/Nonuniqueness/Exact/Comparator/Solution.lean` from
`November.exists_lerayHopfFamily_bogovskii` and `November.exists_profileEigenpair`. Comparator, with no replay of the
proofs and nanoda off, accepts the statement of `NavierStokes.nonuniqueness_exact`, the definitions it uses and its
axioms. The dependency closure of its proof term, not Comparator, shows that it is proved from
`November.exists_lerayHopfFamily_bogovskii` and `November.exists_profileEigenpair`. Of these,
`November.exists_profileEigenpair` also states the bounds of Propositions 1 and 2, and
`November.exists_lerayHopfFamily_bogovskii` the form of the datum, built with a Bogovskii operator from the far field
of the November profile. The statement file states neither, and these, with the sharper bounds of
`November.exists_profileEigenpair_sharp`, are compared with HWY by hand. Its axioms, printed at this commit (Section 5):

```text
'NavierStokes.nonuniqueness_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

| | |
|---|---|
| Configuration | `ComparatorChallenges/NavierStokesNonuniquenessExact.statement.json` |
| Statement file | `ComparatorChallenges.NavierStokesNonuniquenessExact`: Mathlib only, Theorems 1 and 2 of v3 with the readings (E1) to (E11) |
| Solution module | `NavierStokes.Nonuniqueness.Exact.Comparator.Solution` |
| Theorem | `NavierStokes.nonuniqueness_exact` |
| Permitted axioms | `propext`, `Quot.sound`, `Classical.choice` (nanoda off) |
| Result | Passed, 1 December 2026, 08:10 to 14:09 UTC (6 h 0 min): `Your solution's statements, definitions and axioms are okay (no kernel replay).` Passed again at the Lean files of the release, 8 December 2026, 00:42 to 05:47 UTC (5 h 5 min), with the same output. |

It ran in the same working tree and the same way as the other two.

The other challenges of the repository, none of which concerns this paper, were checked on the same tree, at the
commits named at the head of this section, on 1 December 2026. `lake comparator`, with its full kernel replay, passes
on all fifteen of their configurations (08:09 to 17:34 UTC, one after another): the fourteen `<Challenge>.json` of that day and DeGregorioBlowupExtended, which it ran from
`DeGregorioBlowupExtended.statement.json`, since it does not read `kernel_replay`. The patched comparator also passes
DeGregorioBlowupExtended without the replay (08:09 to 08:13 UTC). `DeGregorioBlowupExtended.json`, the same
configuration without the key, was added later. The commit of 3 December 2026 that replaced `grind` steps changed
proofs in the closures of BoussinesqBlowup and EulerBlowup after these runs. On 3 December 2026, at that later
revision, the same fourteen also passed Lean's independent kernels nanoda and con-ron
(`ComparatorChallenges/README.md`); DeGregorioBlowupExtended has not been run through them yet.

## 7. The determinant construction

The alternative proof of our paper (Section 5) obtains the unstable eigenvalue from the sign of a 25 × 25 determinant
by the finite-rank determinant criterion (Proposition 5.1 of our paper, `PDE.Analysis.Operator.exists_eigenvalue_of_det_neg`
in PDEAtlas). Its data were computed by us from the authors' data at commit `615ee6f3eca3abad7b5814fe9334bcd80bea0328`
of the same repository (March 2026), with one Gauss–Newton step on the profile; the record is
`NavierStokes/Nonuniqueness/Computation/RefinedProfile/Data/provenance.json`. Its main theorem is
`NavierStokes.nonuniqueness`, built by `lake build NavierStokesNonuniqueness`, replayed module by module (Section 4),
with the axioms of Section 5. The two constructions share general parts: the transcription of Definition 1 and
Theorem 1, the step from an unstable profile to the solutions, the Stokes modes of the ball with their certified
roots, and several certificate programs.

## 8. Reproducing the checks

Install [elan](https://github.com/leanprover/elan) and Git. Then:

```sh
git clone https://github.com/lean-dojo/BlowupZoo.git
cd BlowupZoo
git checkout 5fc473b5a8dddb4a254566e3237068ff90915bd2   # the root commit "Fresh release"
lake exe cache get                          # Mathlib's compiled files; everything else is compiled from source
lake build NavierStokesNonuniquenessExact   # Theorems 1 and 2
lake build NavierStokesNonuniqueness        # the determinant construction
```

The axioms: save these lines as `Axioms.lean` in the root of the clone and run `lake env lean Axioms.lean`. Section 5
quotes what they print at this commit.

```lean
import NavierStokes.Nonuniqueness.Exact.Candidates.Nonuniqueness
import NavierStokes.Nonuniqueness.Exact.Candidates.SharpBounds
import NavierStokes.Nonuniqueness.Exact.Comparator.Solution
import NavierStokes.Nonuniqueness.Exact.Uniqueness.ProdiSerrin

#print axioms NavierStokes.Nonuniqueness.Exact.November.numericalBounds
#print axioms NavierStokes.Nonuniqueness.Exact.November.exists_profileEigenpair
#print axioms NavierStokes.Nonuniqueness.Exact.November.exists_profileEigenpair_sharp
#print axioms NavierStokes.Nonuniqueness.Exact.November.exists_lerayHopfFamily_bogovskii
#print axioms NavierStokes.Nonuniqueness.Exact.November.nonuniqueness
#print axioms NavierStokes.Nonuniqueness.Exact.prodiSerrinUniqueness
#print axioms NavierStokes.Nonuniqueness.Exact.not_isProdiSerrin_of_lerayHopfFamily
#print axioms NavierStokes.nonuniqueness
#print axioms NavierStokes.nonuniqueness_exact
```

Comparator: clone github.com/leanprover/comparator at `865edc14486c`, write `leanprover/lean4:v4.36.0` into its
`lean-toolchain`, and in its `lake-manifest.json` replace the revision `5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe` of
lean4export by `df81913eee5519d5a88ae5b0fd701b5298cc29ab`. Apply `comparator-kernel-replay.diff` in the Comparator
checkout and the two lean4export diffs in its copy of lean4export (`.lake/packages/lean4export`), and build with
`lake build`. The binaries are `.lake/build/bin/comparator` and `.lake/packages/lean4export/.lake/build/bin/lean4export`.
For the sandbox, Comparator's README asks for landrun built from the `main` branch of github.com/Zouuup/landrun. Then,
in BlowupZoo:

```sh
lake build ComparatorChallenges.NavierStokesNonuniquenessNovember ComparatorChallenges.NavierStokesNonuniqueness \
  ComparatorChallenges.NavierStokesNonuniquenessExact
lake build --no-build ComparatorChallenges.NavierStokesNonuniquenessNovember \
  NavierStokes.Nonuniqueness.Exact.Candidates.Nonuniqueness   # must report all targets up to date
COMPARATOR_LANDRUN=<landrun> COMPARATOR_LEAN4EXPORT=<lean4export> \
  lake env <comparator> ComparatorChallenges/NavierStokesNonuniquenessNovember.statement.json
COMPARATOR_LANDRUN=<landrun> COMPARATOR_LEAN4EXPORT=<lean4export> \
  lake env <comparator> ComparatorChallenges/NavierStokesNonuniqueness.statement.json
COMPARATOR_LANDRUN=<landrun> COMPARATOR_LEAN4EXPORT=<lean4export> \
  lake env <comparator> ComparatorChallenges/NavierStokesNonuniquenessExact.statement.json
```

The cost is that of Section 4: about 671 hours of module time for Theorems 1 and 2, which machine 2 built in
13 h 17 min with 64 compilers in parallel. The largest memory peak we
measured for one module of the build was about 30 GB; not every module was measured. Lake compiles several modules at once, one for
each hardware thread by default, so on a machine with less memory lower the number of threads with
`LEAN_NUM_THREADS`.

## Appendix A. SHA-256 of the 48 input files

In the folder `data/external` of commit 1e20aa4, save these lines as `SHA256SUMS` and run `sha256sum -c SHA256SUMS`.

```text
7dcbc200e3efece8bb76e24deace64e0b624551dc88e51c857253ec13d4e1679  UP.mat
8dceac00bc2c9b8661436bc97d0a719282c1b3f92afe278a50f6e5c18cdaec38  approx_Q.mat
9ac06dbaf86e112bb2d71c4d59f2a4ff3fe773cfe2d20814198a4925aad80133  eig.mat
0418522c863238ae3ccf03b9a3f892b49ba13d81bebb6ee5cfef47d6b57c230a  up_eig.mat
b837844b14f501103dd78d1b3f32e0933d9352334d93f7f33371b00142e7e92b  up_w.mat
33d76cca95c143ccfba0193d009dd5a85eb7c46a1deaa71383461f2b8b7f30ed  phi_even/UP_phi_0.mat
030da427bd798b66fe92471fc938878b5d0feb8ac3716f17d8ef248f890679cc  phi_even/UP_phi_1.mat
b36eeb6096e611f9fdf000effa54fe5c1fd4580d87d40f8b4a13188b2fdc7064  phi_even/UP_phi_2.mat
c0def915ee2d210c5672a017ae204c61cabdad7d93112a62b52e5008b9194584  phi_even/UP_phi_3.mat
9a9dd7ffd3a3b753b8ce11cb17390d327011795870c6c2854cff24fe81c81724  phi_even/UP_phi_4.mat
b05a600ba8766fee154d62330c4ed582089ff5bd53631d716fbd23df217c0acd  phi_even/UP_phi_5.mat
b890905fe2525f0b123b72e5997b7d7a761336e374f2046ca8856bb150d8abd8  phi_even/UP_phi_6.mat
21bc7e4515f64a31861f65f3605ce67450a5e68e46efb32b320839b661eee212  phi_even/UP_phi_7.mat
20651486f52987aab62dd8fdf0a2688d7a03a27c666e21deaf6e86985f71629b  phi_even/UP_phi_8.mat
899225801787b3d7fb35db0dce53334dfcee272e3bbf9607aaffea4e5d39e147  phi_even/UP_phi_9.mat
1939488e47e2631ecc5848a01932990cef3dfaf36dbb3969a2b88e03ebdf60cf  phi_even/UP_phi_10.mat
d20170c9655593cfd1eb4618e59b0969ef209dd7a65e8edd02dabde29b57b034  phi_even/UP_phi_11.mat
b13f08094fe2f4e24876c398d8b84d545d8302c0b9ed12c01acb333f61b11885  phi_even/UP_phi_12.mat
dd7016b8b88db7cca2e0a85a6c844c3e73298265b57c7129b27e4b88530d3d0d  phi_even/UP_phi_13.mat
d6c967901404593e2763c7ede4284ddd2aee986a1ea016be8cd7c468f17ba7ea  phi_even/UP_phi_14.mat
b26703bcb0333f68144657312223749c4d6d0316b74ed5fea2767a7b48561b2b  phi_even/UP_phi_15.mat
5cd760576b18580e1a1b0c3fae63dfeb2e69a0e19d7a10448ed35a9910dfb5d8  phi_even/UP_phi_16.mat
11a1fc1f5307f97369c34aa0a04f04b02eb0fa39d3c92b288f1696c8a73928fa  phi_even/UP_phi_17.mat
2133055f4b12e2f60d86228ed01b37b41e9a89303af7ded9c24225ecd0f791a4  phi_odd/up_phi_0.mat
8c0768955fa83e6866ebd36c3f9b89d3763673d9f08595c5b3c0d16ef360b810  phi_odd/up_phi_1.mat
e71c9618a5e6891396828dd7772e70e0c110f1c5ce1a0cee5864f5fe58ad1361  phi_odd/up_phi_2.mat
056b0d2d3c862c54d166dcfb5ea1f2e8842bb44365e1a39d8885fc147b82604c  phi_odd/up_phi_3.mat
41c5d14e936aafbd4a53076a01252129f9182b855539b61d72b5f87d548c3233  phi_odd/up_phi_4.mat
f63fcf10aee60de2bc659440f4c4158e9937bfffc1309bb80868fafcab99fd43  phi_odd/up_phi_5.mat
95750728a3766b46789bd88c890bfca3457c2eb2f2f21d5802a7895e3c015110  phi_odd/up_phi_6.mat
91c8e31cb23963b6e8a0039c8f00856dc5857fe89c6c2ff2446d61ccdc29bebd  phi_odd/up_phi_7.mat
b8c210c5bf68db8adacb3c18816f6a279e37158cc73cfa3d9c0e407021fdec80  phi_odd/up_phi_8.mat
468552270a05f23b084dca953189486bbb2eccb53f07e9e71aaaddf3b576dc02  phi_odd/up_phi_9.mat
889d9bbac05c359ad5392712543fbd905858c3e1ce0dcf830b2a4a615208c085  phi_odd/up_phi_10.mat
874a222c77e78bf660d4f251ac80a30c6cb30ab7d487cbe55b0f6c95367c97ef  phi_odd/up_phi_11.mat
7470e91ff9f1e7b400dee903e140d870a243fbf0da17b312a926271a25e315dc  phi_odd/up_phi_12.mat
94ede4917a775ce63d04f886029062d369d3f6594ade12d4aeb02c4c6ebced65  phi_odd/up_phi_13.mat
f0fe17be8c56e216248148b6b78b056eaf4d2a5d69ab5fdc0b4d00cbc20068dd  phi_odd/up_phi_14.mat
ff47a6ddb06873c86a6b4e3871d4ef54cf88707f77abe6484cb98ecdf242eeb5  phi_odd/up_phi_15.mat
c81e563eaebc35345911acf056890b0b8ad5358cf2144839d3bc60966867c42f  phi_odd/up_phi_16.mat
cdfb14f2d4c51b5b5df9ad3646764a548362499e5f686fb30cfc8463a8a197cc  phi_odd/up_phi_17.mat
3c73f07080cf972dfb3af99d3b31dd93e9d4809c912e860656c330f6f2acf181  phi_odd/up_phi_18.mat
fefffab85056ee56de8d74830b7dd146c972d2f2fee07401371016c3ea558f08  phi_odd/up_phi_19.mat
1fe8a3c7b86ce69cdb454617adc24c34761dfa3f260378cbc1961bd67ce9cea2  phi_odd/up_phi_20.mat
c34a97e456ff7cd8fffa827f06dc2f86002fcd66918f25b8ed219f431c35e96e  phi_odd/up_phi_21.mat
e8137bab9ea0faeeb245020e84e4180182b2ca5f1c5acf0d54a2c6c38ae0612f  phi_odd/up_phi_22.mat
171f13ba474669af699d9948afbf3bd2babe3b31a420b0f511eaa2e2c0e7c800  phi_odd/up_phi_23.mat
9060477ccd999e9f6ac83347c6fff3c78aded61bc1410cf9d269660383a7f2b1  phi_odd/up_phi_24.mat
```
