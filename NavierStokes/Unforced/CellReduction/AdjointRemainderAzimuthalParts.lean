/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Statement
public import NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquare
public import NavierStokes.Unforced.FracCell.ReductionAdjointWeightedInverseSquare

/-!
# The propositions behind the azimuthal dual bound

The steps of the azimuthal dual bound, a Hardy inequality for each angular mode with the constant
`(|k| + 1/2)²`, are stated here as six propositions without proof. The central one is
`Breakdown.AdjointDefect.AzimuthalParts.ModeInverseSquareWeakHolds`:
`Σ_k (|k| + 1/2)² modeInverseSquare (V₀ + i V₁) k ≤ ∫ |D|²` for every `V` in `L⁶` with weak gradient
`D` in `L²`. Here `Breakdown.AdjointDefect.AzimuthalParts.modeInverseSquare` is the Hardy integral
`∫ 2πρ |u_k|²/(ρ² + z²) dρ dz` of the angular mode `u_k`.
`Breakdown.AdjointDefect.AzimuthalParts.remainderAzimuthalHolds_of` takes three of the propositions
as hypotheses.

## Motivation

The dual bound of an azimuthal remainder rests on a Hardy inequality for each angular mode,
with the constant `(|k| + 1/2)²`. This module states the steps of that argument as
propositions, so that the proof modules import the statements and not each other. It serves
the cell chain, in the step from a cell system to an extended certificate
(question `unforced`).

## The idea

For a complex function `u` on `ℝ³`, `modeInverseSquare u k` is the Hardy integral
`∫ 2πρ |u_k(ρ, z)|²/(ρ² + z²) dρ dz` of its angular mode of order `k`. The first three
propositions are: the mode inequality
`(|k| + 1/2)² modeInverseSquare (u₀ + i u₁) k ≤ modeGradientSide (∇u) k` for smooth compactly
supported fields; the approximation of fields with gradient in `L²` by such fields; and the
bound `Σ_k modeGradientSide D k ≤ ∫ |D|²`. Together they give
`Σ_k (|k| + 1/2)² modeInverseSquare (V₀ + i V₁) k ≤ ∫ |D|²` for every `V` in `L⁶` with weak
gradient `D` in `L²`. Two further propositions are the bound of a pairing with a function of
one angular order, and the orthogonality in time of phases with different integer frequencies.

## Main results

The module has definitions only.

* **definition** `Breakdown.AdjointDefect.AzimuthalParts.modeWeight`: the number `|k| + 1/2`.
* **definition** `Breakdown.AdjointDefect.AzimuthalParts.modeInverseSquare`: the Hardy integral
  of the angular mode of order `k`.
* **definition** `Breakdown.AdjointDefect.AzimuthalParts.SmoothModeInverseSquareHolds`,
  `Breakdown.AdjointDefect.AzimuthalParts.WeakClassApproxHolds`,
  `Breakdown.AdjointDefect.AzimuthalParts.GradientModeTotalHolds`: the first three propositions
  above.
* **definition** `Breakdown.AdjointDefect.AzimuthalParts.ModeInverseSquareWeakHolds`: the
  summed mode inequality for measurable `V` in `L⁶` with weak gradient `D` in `L²`.
* **definition** `Breakdown.AdjointDefect.AzimuthalParts.ModePairingHolds`: for measurable
  complex `u`, `B` with `B(ρ, θ, z) = e^{i k θ} B(ρ, 0, z)`,
  `|∫ conj(u) B|² ≤ modeInverseSquare u k · ∫ |y|² |B|²`.
* **definition** `Breakdown.AdjointDefect.AzimuthalParts.TimeModeSumHolds`: for measurable
  amplitudes `a_p` and integer frequencies `f_p` that are pairwise different on a finite set
  `S`, `∫₀¹ ∫ |y|² |Σ_{p ∈ S} e^{2πi f_p σ} a_p(y)|² ≤ Σ_{p ∈ S} ∫ |y|² |a_p|²`.

## Relations

The module imports `NavierStokes.Unforced.Cert.Statement` and, for the angular modes and the
gradient side, `NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquare` and
`NavierStokes.Unforced.FracCell.ReductionAdjointWeightedInverseSquare`. The six propositions
are proved in the six modules whose names begin with
`NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthal` and end with `Smooth`,
`Approx`, `GradientTotal`, `Weak`, `Pairing` and `Time`.
`Breakdown.AdjointDefect.AzimuthalParts.remainderAzimuthalHolds_of` uses the last three.

## What stays open

Nothing is proved here. All six propositions are proved in the modules named under Relations.
-/

@[expose] public section

open scoped ENNReal ContDiff
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown

namespace AdjointDefect

namespace AzimuthalParts

open CellCert.Reduction FracInternal.FrameInverseSquareParts

/-- The number `|k| + 1/2`. -/
def modeWeight (k : ℤ) : ℝ := |(k : ℝ)| + 1 / 2

/-- The Hardy integral `∫ 2πρ |u_k(ρ, z)|²/(ρ² + z²) dρ dz` of the angular mode `u_k` of order `k`
of a complex function `u` on `ℝ³`. The integral is over `ρ > 0` and all `z`, with values in
`[0, ∞]`, and `u_k(ρ, z)` is `angularMode u k ρ z`. -/
def modeInverseSquare (u : Space → ℂ) (k : ℤ) : ℝ≥0∞ :=
  ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
    ENNReal.ofReal (2 * Real.pi * q.1 * ‖angularMode u k q.1 q.2‖ ^ 2 / (q.1 ^ 2 + q.2 ^ 2))

def SmoothModeInverseSquareHolds : Prop :=
  ∀ u : Space → Space, ContDiff ℝ ∞ u → HasCompactSupport u → ∀ k : ℤ,
    ENNReal.ofReal (modeWeight k ^ 2) * modeInverseSquare (horizontalPart u) k ≤
      modeGradientSide (fun y => fderiv ℝ u y) k

def WeakClassApproxHolds : Prop :=
  ∀ (V : Space → Space) (D : Space → (Space →L[ℝ] Space)),
    AEStronglyMeasurable V volume → AEStronglyMeasurable D volume → IsWeakGradient V D →
    ∫⁻ y, ENNReal.ofReal (‖V y‖ ^ 6) < ⊤ → ∫⁻ y, ENNReal.ofReal (matSq (D y)) < ⊤ →
    ∃ u : ℕ → Space → Space, (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n)) ∧
      Tendsto (fun n => ∫⁻ y, ENNReal.ofReal (matSq (fderiv ℝ (u n) y - D y))) atTop (𝓝 0) ∧
      ∀ R : ℝ, Tendsto (fun n => ∫⁻ y in Metric.ball (0 : Space) R,
        ENNReal.ofReal (‖u n y - V y‖ ^ 2)) atTop (𝓝 0)

def GradientModeTotalHolds : Prop :=
  ∀ D : Space → (Space →L[ℝ] Space), AEStronglyMeasurable D volume →
    ∑' k : ℤ, modeGradientSide D k ≤ ∫⁻ y, ENNReal.ofReal (matSq (D y))

/-- The proposition that a pairing with a function of one angular order `k` is bounded by the Hardy
integral of the mode `k`. For measurable complex `u`, `B` on `ℝ³` with
`B(ρ, θ, z) = e^{i k θ} B(ρ, 0, z)` in cylindrical coordinates,
`|∫ conj(u) B|² ≤ modeInverseSquare u k · ∫ |y|² |B|²`. -/
def ModePairingHolds : Prop :=
  ∀ (u B : Space → ℂ) (k : ℤ), AEStronglyMeasurable u volume → AEStronglyMeasurable B volume →
    (∀ ρ θ z : ℝ, B (ringPoint ρ θ z) = Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * B (ringPoint ρ 0 z)) →
    ENNReal.ofReal ‖∫ y, starRingEnd ℂ (u y) * B y‖ ^ 2 ≤
      modeInverseSquare u k * ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 * ‖B y‖ ^ 2)

/-- The proposition that the weighted square integral over a period of a sum of time phases with
different frequencies is at most the sum over the terms. For measurable amplitudes `a_p` and integer
frequencies `f_p` that are pairwise different on a finite set `S`, `∫₀¹ ∫ |y|² |Σ_{p ∈ S} e^{2πi f_p
σ} a_p(y)|² ≤ Σ_{p ∈ S} ∫ |y|² |a_p|²`. -/
def TimeModeSumHolds : Prop :=
  ∀ {N : ℕ} (a : Fin N → Space → ℂ) (f : Fin N → ℤ) (S : Finset (Fin N)), Set.InjOn f S →
    (∀ p, AEStronglyMeasurable (a p) volume) →
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 *
        ‖∑ p ∈ S, Complex.exp (2 * (Real.pi : ℂ) * (f p : ℂ) * (σ : ℂ) * Complex.I) * a p y‖ ^ 2)) ≤
      ∑ p ∈ S, ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 * ‖a p y‖ ^ 2)

/-- The proposition that `Σ_k (|k| + 1/2)² modeInverseSquare (V₀ + i V₁) k ≤ ∫ |D|²` for every `V`
in `L⁶` with weak gradient `D` in `L²`. Here `V` and `D` are measurable on `ℝ³`, the sum is over all
integers `k`, `(|k| + 1/2)²` is `modeWeight k ^ 2` and `|D|²` is `matSq (D y)`. -/
def ModeInverseSquareWeakHolds : Prop :=
  ∀ (V : Space → Space) (D : Space → (Space →L[ℝ] Space)),
    AEStronglyMeasurable V volume → AEStronglyMeasurable D volume → IsWeakGradient V D →
    ∫⁻ y, ENNReal.ofReal (‖V y‖ ^ 6) < ⊤ → ∫⁻ y, ENNReal.ofReal (matSq (D y)) < ⊤ →
    ∑' k : ℤ, ENNReal.ofReal (modeWeight k ^ 2) * modeInverseSquare (horizontalPart V) k ≤
      ∫⁻ y, ENNReal.ofReal (matSq (D y))

end AzimuthalParts

end AdjointDefect

end Breakdown
