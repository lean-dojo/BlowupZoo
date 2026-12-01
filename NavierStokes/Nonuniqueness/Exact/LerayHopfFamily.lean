/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.Family
public import NavierStokes.Nonuniqueness.Exact.Regularity.ProfileEigenpair

/-!
# Theorem 1 of Hou, Wang and Yang, from Propositions 1 and 2

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, p. 1:

> **Theorem 1 (Nonuniqueness of Leray–Hopf solutions).** There exist infinitely many distinct
> suitable Leray–Hopf solutions to the Navier–Stokes equation (1.1) on `ℝ³ × [0, 1]` with the
> same divergence-free initial condition `u_in = u_loc` of compact support, with
> `u_loc ∈ C^∞(ℝ³ ∖ {0}) ∩ L^q` for any `q < 3`. The solutions are `L^s([0, 1]; L^q(ℝ³))`, for
> any `q ⩾ 2`, `3/q + 2/s > 1`, and smooth for positive times. They just miss the Prodi–Serrin
> condition that guarantees a unique solution, see (1.3).

and p. 16: "**Proof of Theorem 1** Let `ũ` be the self-similar solution corresponding to the
profile `Ũ` in Theorem 2."

## Motivation

The paper proves Theorem 1 in two steps. Propositions 1 to 4 give the exact profile with its
unstable eigenpair, which is Theorem 2. Section 2.2 builds the solutions from such a profile.
Both steps are in Lean, each for all data. Do they fit together, so that Theorem 1 follows from
Assumption 1 and the conclusions of Propositions 1 and 2?

## The idea

They do, and the proof is one line. `unstableProfileOfWeak` turns a weak profile `Ū + U` with an
unstable weak eigenpair into the profile that Section 2.2 starts from: the smooth member of the
class of `Ū + U`, its Riesz pressure, the bounds of Proposition 3, and the datum `A` of the far
field of `Ū`. The rate (1.13) of Proposition 4 is not used.
`exists_lerayHopfFamily_bogovskii` proves Theorem 1 for every such profile. Its datum is
`u_loc = χ u_in - B(∇χ·u_in)` with a Bogovskii operator `B` of the shells, and its solutions are
`u = ũ + u_cut + u_cor` with `u_cor` the fixed points of (2.30) for the data of all unstable
modes. The theorems here compose the two.

One hypothesis is not in the paper: `A` commutes with the rotations about the third axis. The
modules of `Exact/Leray/` are stated for PDEAtlas's `UnstableProfile`, which has this clause as a
field, and no proof of Section 2.2 uses it. The profile of the paper is axisymmetric, so the
hypothesis holds for it.

## Main results

* `exists_lerayHopfFamily_of_weak` (**construction**, for all `Ū` with the profile clauses of
  Assumption 1 and an axisymmetric `A`, and all divergence-free `U ∈ H¹` such that `Ū + U` is a
  weak profile with an unstable weak eigenpair): a datum and a sequence of solutions with
  Theorem 1 and its last sentence. This is the step from Theorem 2 to Theorem 1.
* `exists_lerayHopfFamily_of_perturbations` (**construction**, for all such `Ū` and all data with
  the two weak residual equations, `div v̄ = 0`, `‖v̄‖_{L²} = 1` and the conclusions of Propositions
  1 and 2 with `C (ε_v + ε_U) < -λ̄`): the same.

## Relations

Uses `unstableProfileOfWeak`, `UnstableProfile.toAxisymmetric`, `exists_lerayHopfFamily_bogovskii`,
`ProfilePerturbation.weakProfileEquation` and `EigenpairPerturbation.exists_unstable`. The
conclusion is level 8's `LerayHopfFamily`, the predicate of
`NavierStokes.Nonuniqueness.exists_lerayHopfFamily`, with the datum in the statement, and level 8's
`IsProdiSerrin`. Under the same hypotheses
`profileEigenpair_and_ne_zero` is Theorem 2.
`November.NumericalBounds.exists_lerayHopfFamily_bogovskii` (`Exact/Candidates/Printed.lean`)
applies `exists_lerayHopfFamily_of_perturbations` to the data of November 2026.

## What stays open

Both theorems are implications. For the data of November 2026 the conclusions of Propositions 1
and 2 hold: the numerical bounds of Section 4.5 are theorems (`November.numericalBounds`,
`Exact/Candidates/Nonuniqueness.lean`), and `November.exists_lerayHopfFamily_bogovskii` there
is Theorem 1 for these data, with no hypothesis. The radius and the
Bogovskii operator are not computed. A profile whose `A` is not axisymmetric needs the modules of
`Exact/Leray/` restated for `Exact.UnstableProfile`.
-/

@[expose] public noncomputable section

open PDE.CoordinateSystems (axialRotation)
open scoped Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

variable {Ubar A EU Ev : ℝ^3 → ℝ^3} {U vbar v : H} {epsU epsv C C₂ lambdabar lam : ℝ}

/-- **Theorem 1 of Hou, Wang and Yang, from a weak profile and an unstable eigenpair**
(arXiv:2509.25116v3, p. 1, and the proof on pp. 16-20). Let `Ū` have the profile clauses of
Assumption 1 with a datum `A` that commutes with the rotations about the third axis, let
`U ∈ H¹` be divergence free with `Ū + U` a weak solution of the profile equation, and let the
linearization at `Ū + U` have a weak eigenvalue `μ > 0` with a nonzero divergence-free
eigenfunction in `H¹`. Then there are a Bogovskii operator `B` of the shells, a radius `R ⩾ 1`
and a sequence `u 0, u 1, …` of pairwise distinct suitable Leray–Hopf solutions on
`ℝ³ × [0, 1]` with the datum `u_loc = χ u_in - B(∇χ·u_in)`, `u_in(x) = |x|⁻¹ A(x/|x|)`, with
every other clause of the printed theorem, and no `u n` satisfies the condition (1.3) of Prodi
and Serrin on any interval `[0, T)`.

This is the step from Theorem 2 to Theorem 1. The exact profile `Ũ` is the smooth member of the
class of `Ū + U` (Proposition 3), its datum is the `A` of the far field of `Ū`, and the solutions
are those of Section 2.2 for this profile. -/
theorem exists_lerayHopfFamily_of_weak (hP : ApproximateSolution.Profile Ubar A)
    (hA : ∀ φ x, A (axialRotation φ x) = axialRotation φ (A x))
    (hUdiv : Stationary.divergenceCLM U = 0)
    (hweak : WeakProfileEquation (Ubar + Stationary.representative U))
    (hun : ∃ μ : ℝ, 0 < μ ∧ ∃ w : H, w ≠ 0 ∧ Stationary.divergenceCLM w = 0 ∧
      WeakEigenEquation (Ubar + Stationary.representative U) μ w) :
    ∃ (B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3) (R : ℝ) (u : ℕ → ℝ → ℝ^3 → ℝ^3),
      IsBogovskiiShell B ∧ 1 ≤ R ∧
      LerayHopfFamily (bogovskiiDatum B (fun x ↦ ‖x‖⁻¹ • A x) R) u ∧
      ∀ (n : ℕ) (T : ℝ), 0 < T → ¬IsProdiSerrin T (u n) :=
  exists_lerayHopfFamily_bogovskii ((unstableProfileOfWeak hP hUdiv hweak hun).toAxisymmetric hA)

/-- **Theorem 1 of Hou, Wang and Yang, from Propositions 1 and 2** (arXiv:2509.25116v3, p. 1).
Let `Ū` have the profile clauses of Assumption 1 with a datum `A` that commutes with the
rotations about the third axis, let `Ū` and `v̄` satisfy their equations weakly with the
residuals `E_U` and `E_v`, let `U` have the conclusion of Proposition 1 and `(λ, v)` the
conclusion of Proposition 2, with `div v̄ = 0`, `‖v̄‖_{L²} = 1` and the bound `C (ε_v + ε_U)` of
Proposition 2 below `-λ̄`. Then Theorem 1 holds with its last sentence, in the form of
`exists_lerayHopfFamily_of_weak`: the datum is `u_loc = χ u_in - B(∇χ·u_in)` for the far field
`u_in(x) = |x|⁻¹ A(x/|x|)` of `Ū`.

Proposition 1 gives the weak profile `Ū + U`, and Proposition 2 gives the eigenpair
`(λ̄ + λ, v̄ + v)` with `λ̄ + λ < 0` and `v̄ + v ≠ 0`. The rest is
`exists_lerayHopfFamily_of_weak`. -/
theorem exists_lerayHopfFamily_of_perturbations (hP : ApproximateSolution.Profile Ubar A)
    (hA : ∀ φ x, A (axialRotation φ x) = axialRotation φ (A x))
    (hres : WeakProfileResidual Ubar EU) (h1 : ProfilePerturbation Ubar EU epsU C U)
    (h2 : EigenpairPerturbation Ubar U lambdabar vbar Ev epsU epsv C₂ lam v)
    (hresv : WeakEigenResidual Ubar lambdabar vbar Ev)
    (hdivv : Stationary.divergenceCLM vbar = 0) (hnorm : ‖Stationary.massCLM vbar‖ = 1)
    (hsmall : C₂ * (epsv + epsU) < -lambdabar) :
    ∃ (B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3) (R : ℝ) (u : ℕ → ℝ → ℝ^3 → ℝ^3),
      IsBogovskiiShell B ∧ 1 ≤ R ∧
      LerayHopfFamily (bogovskiiDatum B (fun x ↦ ‖x‖⁻¹ • A x) R) u ∧
      ∀ (n : ℕ) (T : ℝ), 0 < T → ¬IsProdiSerrin T (u n) :=
  exists_lerayHopfFamily_of_weak hP hA h1.divergenceFree (h1.weakProfileEquation hres)
    (h2.exists_unstable hresv hdivv hnorm hsmall)

end NavierStokes.Nonuniqueness.Exact
