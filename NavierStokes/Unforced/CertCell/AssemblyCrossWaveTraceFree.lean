/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements

/-!
# The bound of the stretch term between two groups of modes: the statement

The stretch form couples each mode of a perturbation with the modes shifted by the waves of the
model, and the assembly pays for this with charges on both modes.
`Breakdown.CertCell.Bridge.CrossWaveTraceFreeBoundHolds` states the inequality: twice the norm of
the sum of the `stretchTriple` terms is at most `βc` times the charges `classCharge` of one group
plus `βc⁻¹` times those of the other. The model enters through bounds `σc`, `γc` on its symmetrized
gradient and its vorticity gradient, whose trace is zero. The proof is in
`NavierStokes.Unforced.CertCell.AssemblyCrossWaveTraceFreeProof`.

## Motivation

The stretch form of the coercive estimate couples each mode of a perturbation with the modes
shifted by the waves of the model profile. The potential stage of the cell assembly pays for
these couplings with charges on the two modes. This module states the inequality that is
needed, for a model whose vorticity gradient has zero trace. It serves the coercive clause in
the cell layer (question `unforced`), chain cell.

## The idea

For amplitudes `a` of the velocity and `g` of the gradient of a mode, the charge is
`σc |curl g|² + (κ/2) γc (ℓ |g|² + |a|²/ℓ)`, with a length `ℓ > 0`. Here `σc` bounds the
symmetric part of the gradient of the model and `γc` the gradient of its vorticity, at every
angle. The statement bounds twice the sum of the terms `stretchTriple` over all triples of
angular indices with `n + n₁ = n₂` by `βc` times the charges of the first group plus `1/βc`
times the charges of the second group, with `κ = √(7/2)`.

## Main results

The module has two definitions and no theorem.

* **definition** `Breakdown.CertCell.Bridge.classCharge`: the number
  `σc |curl g|² + (κ/2) γc (ℓ |g|² + |a|²/ℓ)` for amplitudes `a`, `g`.
* **definition** `Breakdown.CertCell.Bridge.CrossWaveTraceFreeBoundHolds`: the proposition.
  Let `m ≥ 1`, finite sets `A`, `A'`, `B` of integers, amplitudes `x`, `x'` and model
  amplitudes `wg`, `wh` be given, and `σc, γc ≥ 0`, `ℓ, βc > 0`. Assume that at every angle
  `θ` the symmetric part of `∑_{n ∈ B} e^{imnθ} wg n` has operator norm at most `σc`, that
  the vorticity gradient of `∑_{n ∈ B} e^{imnθ} wh n` has operator norm at most `γc`, and
  that its trace is zero. Then twice the norm of the sum of `stretchTriple` over
  `n ∈ B`, `n₁ ∈ A`, `n₂ ∈ A'` with `n + n₁ = n₂` is at most `βc` times the sum of the
  charges of the `x n₁` plus `βc⁻¹` times the sum of the charges of the `x' n₂`.

## Relations

`Breakdown.CertCell.Bridge.stretchTriple` is defined in
`NavierStokes.Unforced.CertCell.BridgeStatements`. The proposition is proved by
`Breakdown.CertCell.Bridge.crossWaveTraceFreeBound` in
`NavierStokes.Unforced.CertCell.AssemblyCrossWaveTraceFreeProof`, and `classCharge` is used
by `NavierStokes.Unforced.CertCell.AssemblyPotentialGroups`.

## What stays open

The module proves nothing; the proposition is proved in the module named above. The three
bounds on the model are hypotheses of the proposition.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

/-- The number `σc |curl g|² + (κ/2) γc (ℓ |g|² + |a|²/ℓ)` for amplitudes `a`, `g`. -/
def classCharge (κ σc γc ℓ : ℝ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) : ℝ :=
  σc * cnormSq (curlOfGrad g) + κ / 2 * γc * (ℓ * cnormSq g + cnormSq a / ℓ)

/-- The proposition that the stretch terms between two groups of modes are bounded by the charges of
the groups. Twice the norm of the sum of `stretchTriple` over `n ∈ B`, `n₁ ∈ A`, `n₂ ∈ A'` with
`n + n₁ = n₂` is at most `βc` times the sum of `classCharge` of the `x n₁` plus `βc⁻¹` times that of
the `x' n₂`, with `κ = √(7/2)`. Here `m ≥ 1`, `σc, γc ≥ 0`, `ℓ, βc > 0`, and at every angle `σc`
bounds the operator norm of the symmetric part of `∑_{n ∈ B} e^{imnθ} wg n` and `γc` that of the
vorticity gradient of `∑_{n ∈ B} e^{imnθ} wh n`, whose trace is zero. -/
def CrossWaveTraceFreeBoundHolds : Prop :=
  ∀ (m : ℕ) (A A' B : Finset ℤ) (x x' : ℤ → (Fin 3 → ℂ) × (Fin 3 × Fin 3 → ℂ))
    (wg : ℤ → Fin 3 × Fin 3 → ℂ) (wh : ℤ → Fin 3 × Fin 3 × Fin 3 → ℂ) (σc γc ℓ βc : ℝ),
    1 ≤ m → 0 ≤ σc → 0 ≤ γc → 0 < ℓ → 0 < βc →
    (∀ θ (u : Fin 3 → ℂ), cnormSq (fun i => ∑ j : Fin 3,
        (∑ n ∈ B, azimuthPhase m n θ * ((wg n (i, j) + wg n (j, i)) / 2)) * u j) ≤ σc ^ 2 * cnormSq u) →
    (∀ θ (u : Fin 3 → ℂ), cnormSq (fun j => ∑ l : Fin 3,
        (∑ n ∈ B, azimuthPhase m n θ * curlGradOfSecondDeriv (wh n) (j, l)) * u l) ≤ γc ^ 2 * cnormSq u) →
    (∀ θ, ∑ j : Fin 3, ∑ n ∈ B, azimuthPhase m n θ * curlGradOfSecondDeriv (wh n) (j, j) = 0) →
    2 * ‖∑ n ∈ B, ∑ n₁ ∈ A, ∑ n₂ ∈ A', if n + n₁ = n₂ then
        stretchTriple (wg n) (wh n) (x n₁).1 (x n₁).2 (star (x' n₂).1) (star (x' n₂).2) else 0‖
      ≤ βc * ∑ n₁ ∈ A, classCharge (Real.sqrt (7 / 2)) σc γc ℓ (x n₁).1 (x n₁).2
        + βc⁻¹ * ∑ n₂ ∈ A', classCharge (Real.sqrt (7 / 2)) σc γc ℓ (x' n₂).1 (x' n₂).2

end Bridge

end CertCell

end Breakdown
