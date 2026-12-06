/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.CertifiedBounds
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.OddFamilyBounds

/-!
# Theorems 1 and 2 of Hou, Wang and Yang for the data of November 2026

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Theorem 1 (p. 1) and Theorem 2
(p. 4).

## Motivation

The paper proves its two theorems from the numerical bounds of Section 4.5 for one stored
approximate profile and eigenpair. Do the two theorems hold in Lean for the data that the authors
published in November 2026, along the route of the paper, with nothing assumed?

## The idea

Yes. `NumericalBounds.exists_profileEigenpair` and
`NumericalBounds.exists_lerayHopfFamily_bogovskii` (`Printed.lean`) give the two theorems from the
record `NumericalBounds` of the displays (4.65) to (4.87) of Section 4.5.1 and the bound of
`Θ_s^v`, by the analysis of Sections 2 to 4 ((4.73) is no field of the record: it is a theorem
of `Exact/Cert/Tail.lean`). Every display of the record is a theorem about the November data,
proved by certificates that Lean's kernel checks: `NumericalBounds.of_remaining`
(`Exact/Candidates/CertifiedBounds.lean`) collects all but (4.78) and (4.87), and those two are
`OddMatrix.residual_le` and `OddMatrix.eigenvalue_functional_le`
(`ExactCert/OddMatrix/OddFamilyBounds.lean`). So the record holds, and the theorems follow.

## Main results

All four have no hypothesis. The first three are about **one example**, the data of November
2026. The fourth is an existence statement that names no data (scope `construction`): the
November data are in its proof.

* `numericalBounds`: the record `NumericalBounds` of the numerical bounds of Section 4.5.
* `exists_profileEigenpair`: Theorem 2, the smooth self-similar profile with its unstable
  eigenpair near the November data.
* `exists_lerayHopfFamily_bogovskii`: Theorem 1 with its last sentence, for the datum made from
  the far field of the November profile.
* `nonuniqueness`: the proposition `NavierStokes.Nonuniqueness.Statement` of the statement file
  of this level, proved from the November data. The statement file
  `ComparatorChallenges/NavierStokesNonuniquenessNovember.lean` states this theorem by its name.

An `example` proves the statement of
`NavierStokes.Nonuniqueness.exists_lerayHopfFamily`, the theorem of the existing proof of this
level, by the route of the paper.

## Relations

Uses `NumericalBounds.of_remaining` (`Exact/Candidates/CertifiedBounds.lean`),
`NumericalBounds.exists_profileEigenpair`, `NumericalBounds.exists_lerayHopfFamily_bogovskii`,
`NumericalBounds.exists_lerayHopfFamily` (`Printed.lean`), `OddMatrix.residual_le`,
`OddMatrix.eigenvalue_functional_le` (`ExactCert/OddMatrix/OddFamilyBounds.lean`). Nothing uses
it: these are the last theorems of the route. The theorems for all data with the conclusions of
Propositions 1 and 2 are `profileEigenpair_and_ne_zero` (`Exact/Regularity/ProfileEigenpair.lean`)
and `exists_lerayHopfFamily_of_perturbations` (`Exact/LerayHopfFamily.lean`).

## What stays open

No hypothesis is left. What the two statements do not say:

* Theorem 1 is stated with level 8's `LerayHopfFamily`, the printed theorem phrase by phrase:
  the datum lies in `L^q` for real `1 ⩽ q < 3`, the solutions in `L^s([0, 1]; L^q)` for real
  `q ⩾ 2` and `s ⩾ 1` with `3/q + 2/s > 1`, and the datum enters through the weak form, as in
  Definition 1.
  The proposition `NavierStokes.Nonuniqueness.Statement` of the statement file of this level
  asks for more (the end points `q = ∞` and `s = ∞`, every `q < 3` for the datum, and
  `u(0) = u_in` almost everywhere). Section 2.2 as `Exact/Leray/` has it does not prove these.
  `nonuniqueness` proves `Statement` from the November data all the same: the
  profile and the eigenpair of Theorem 2 are an unstable profile, and level 8 proves `Statement`
  for every unstable profile (`NumericalBounds.statement`).
* The sharper numbers of Sections 4.5.2 and 4.5.3, `‖U‖₂ < 0.000487` (4.95), `‖∇U‖₂ < 0.000445`
  (4.96), `|λ| < 0.00243` (4.103) and `λ̃ < -0.1106` (p. 47), hold for the same `U`, `v` and `λ`:
  `November.exists_profileEigenpair_sharp` in `SharpBounds.lean`. The theorems here keep the
  printed `‖U‖_{L²} ⩽ 2 (1 + 4.29) / a^U · ε_U`, `λ̃ < 0` and `‖v‖_{L²} + |λ| ⩽ 1700 (ε_v + ε_U)`.
* The statement file of `nonuniqueness` stands on Mathlib alone, and so does the Comparator
  challenge `NavierStokesNonuniquenessExact`, which states Theorems 1 and 2 as printed. Comparator
  accepts `NavierStokes.nonuniqueness_exact` (`Exact/Comparator/Solution.lean`), proved from both.
* The first three theorems are about the stored fields of one computation.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open NavierStokes.SpectralProfile PDE PDE.Fluid.Stokes.Ball
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Topology Matrix

namespace NavierStokes.Nonuniqueness.Exact.November

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

/-- **The numerical bounds of Section 4.5 hold for the November data** (arXiv:2509.25116v3,
pp. 42-43 and 46): every field of the record `NumericalBounds`, the displays (4.65) to (4.87)
other than (4.73), and the bound of `Θ_s^v`, with no hypothesis. This is the one hypothesis of
the theorems of `Printed.lean`, so with it Theorems 1 and 2 for the November data assume
nothing. All but two displays come from `NumericalBounds.of_remaining`; (4.78) and (4.87), two
bounds of the odd family that stand above three families of node checks, are
`OddMatrix.residual_le` and `OddMatrix.eigenvalue_functional_le`. -/
theorem numericalBounds : NumericalBounds :=
  NumericalBounds.of_remaining OddMatrix.residual_le OddMatrix.eigenvalue_functional_le

/-- **Theorem 2 of Hou, Wang and Yang for the November data** (arXiv:2509.25116v3, p. 4), with
no hypothesis. There are `U`, `v ∈ H¹(ℝ³)³` and `λ` such that
`(Ũ, ṽ, λ̃) = (smoothProfile Ū U, v̄ + v, λ̄ + λ)` is a weak solution of (1.12) with `λ̃ < 0`,
`Ũ` is smooth and has the far field (1.13), `ṽ ≠ 0`, and `U` and `(λ, v)` have the
conclusions of Propositions 1 and 2 (p. 6). An unstable self-similar profile is what the
solutions of Theorem 1 are built from. This is `NumericalBounds.exists_profileEigenpair` at
`numericalBounds`. -/
theorem exists_profileEigenpair :
    ∃ (U v : H) (lam : ℝ),
      ProfileEigenpair (smoothProfile Ubar U) (vbarH1 + v) (lambdaBar + lam) datum ∧
          vbarH1 + v ≠ 0 ∧
      ProfilePerturbation Ubar profile.stationaryResidual epsU (2 * (1 + 429 / 100) / aU) U ∧
      EigenpairPerturbation Ubar U lambdaBar vbarH1
          (eigenResidual vbar qbar lambdaBar) epsU epsV 1700
        lam v :=
  numericalBounds.exists_profileEigenpair

/-- **Theorem 1 of Hou, Wang and Yang for the November data** (arXiv:2509.25116v3, p. 1), with
no hypothesis. There are a Bogovskii operator `B` of the shells, a radius `R ⩾ 1` and a sequence
of pairwise distinct suitable Leray–Hopf solutions on `ℝ³ × [0, 1]` with the datum
`u_loc = χ u_in - B(∇χ·u_in)`, where `u_in(x) = |x|⁻¹ A(x/|x|)` is the far field of the November
profile, and none of them satisfies the condition of Prodi and Serrin on any interval `[0, T)`.
The datum has compact support, is smooth away from the origin and lies in `L^q` for
`1 ⩽ q < 3`; the solutions lie in `L^s([0, 1]; L^q)` for real `q ⩾ 2` and `s ⩾ 1` with
`3/q + 2/s > 1` and are smooth for positive times: the clauses of level 8's
`LerayHopfFamily`.
This is the nonuniqueness of Leray–Hopf solutions of the unforced equations, the main theorem of
the paper, along the paper's own route. It is `NumericalBounds.exists_lerayHopfFamily_bogovskii`
at `numericalBounds`. -/
theorem exists_lerayHopfFamily_bogovskii :
    ∃ (B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3) (R : ℝ) (u : ℕ → ℝ → ℝ^3 → ℝ^3),
      IsBogovskiiShell B ∧ 1 ≤ R ∧
      LerayHopfFamily (bogovskiiDatum B (fun x ↦ ‖x‖⁻¹ • datum x) R) u ∧
      ∀ (n : ℕ) (T : ℝ), 0 < T → ¬IsProdiSerrin T (u n) :=
  numericalBounds.exists_lerayHopfFamily_bogovskii

/- The statement of the existing proof of this level,
`NavierStokes.Nonuniqueness.exists_lerayHopfFamily`, which holds there for the stored data of that
proof by another route: the route of the paper proves it for the November data. An `example` and
not a theorem, because the statement is the same. -/
example : type_of% @Nonuniqueness.exists_lerayHopfFamily :=
  numericalBounds.exists_lerayHopfFamily

/-- **The proposition of the statement file of this level, proved from the November data**
(`NavierStokes.Nonuniqueness.Statement`, with no hypothesis): Theorem 1 with the end points
`q = ∞` and `s = ∞` of the mixed norms, every `q < 3` for the datum, and `u(0) = u_in` almost
everywhere. The profile and the eigenpair of Theorem 2 come by the route of the paper, and the
step from them to the solutions is level 8's theorem for every unstable profile
(`NumericalBounds.statement` at `numericalBounds`).

`NavierStokes.nonuniqueness` has the same statement, for the stored data of the existing proof.
Comparator finds a theorem by its name, and this module imports the module of that theorem, so
the route of the paper has a theorem with a name of its own:
`ComparatorChallenges/NavierStokesNonuniquenessNovember.lean` states it. -/
theorem nonuniqueness : Nonuniqueness.Statement := numericalBounds.statement

end NavierStokes.Nonuniqueness.Exact.November
