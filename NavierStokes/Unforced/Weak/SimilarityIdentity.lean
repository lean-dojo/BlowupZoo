/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Weak.StatementsTime
import PDE.Analysis.Complex.Definitions

/-!
# The weak profile equations as an identity for the curve in the energy space

The weak profile equations are an integral over time and space, and for the curve `x(σ)` of embedded
slices they have to become an integral over time alone.
`Breakdown.WeakProfile.similarityIdentity_holds` shows, given `SliceIntegrand`, `ScaledTestField`,
`PairingVelocity` and `AdvectionByParts`, that `σ ↦ similarityRate x α s₀ φ σ` is integrable with
integral zero. Here `x` is a curve of slices of `W`, `G`, which satisfy the weak equations against
every space-time test field, and the proof applies the theorem of Fubini to the scaled test field of
`α` and `φ`. `NavierStokes.Unforced.Weak.Main` uses it.

## Motivation

The weak profile equations are an integral over time and space that vanishes for every test
field. For the curve `x(σ)` of embedded slices this must become an integral over time alone.
This module performs the integration in space. It serves the step from a weak profile to an
orbit, for the breakdown on `ℝ³` from a weak profile (question `unforced`).

## The idea

Take the scaled test field of `α` and `φ`, which is admissible. The integrand of the weak
equations is integrable on `ℝ × ℝ³`, so the theorem of Fubini writes the integral as an integral
in `σ` of the integral in `y`. At each `σ` the integral in `y` is the similarity rate of the
slice, by the proposition `SliceIntegrand`. Hence the similarity rate is integrable in `σ` and
its integral vanishes.

## Main results

* **all** `Breakdown.WeakProfile.similarityIdentity_holds`: given the propositions
  `SliceIntegrand`, `ScaledTestField`, `PairingVelocity` and `AdvectionByParts`, for every curve
  of slices `x`, `W`, `G` that satisfies the weak profile equations against all space-time test
  fields, and for all smooth `α` with compact support and all test fields `φ`, the similarity
  rate `σ ↦ similarityRate(x, α, s₀, φ, σ)` is integrable and its integral is zero. This is the
  proposition `SimilarityIdentity`.

## Relations

Uses the propositions of `NavierStokes.Unforced.Weak.StatementsTime`. Used by
`NavierStokes.Unforced.Weak.Main` and `NavierStokes.Unforced.CertTorus.TopStatements`.

## What stays open

The four propositions are hypotheses of the statement; the modules of the same names in this
folder prove them.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.WeakProfile

open Freq

/-- If four propositions hold, a curve of slices that satisfies the weak profile equations has
similarity rates of integral zero. The four are `SliceIntegrand`, `ScaledTestField`,
`PairingVelocity` and `AdvectionByParts`, and the statement is the proposition `SimilarityIdentity`.
For `IsSliceCurve x W G M` with every `(W s, G s)` a slice and `weakSimilarityIntegrand W G φ`
integrable with integral zero for all space-time test fields `φ`, `σ ↦ similarityRate x α s₀ φ σ` is
integrable with integral zero, for all smooth `α` with compact support and all test fields `φ`. -/
theorem similarityIdentity_holds : SimilarityIdentity := by
  intro hSI hST hPV hAB x W G M C hx hslice hweak α s₀ φ hα hαc hφ
  obtain ⟨hint, hzero⟩ := hweak _ (hST α s₀ φ hα hαc hφ)
  rw [Measure.volume_eq_prod] at hint hzero
  have hfun : (fun σ => ∫ y, weakSimilarityIntegrand W G (scaledTest α s₀ φ) (σ, y)) =
      similarityRate x α s₀ φ := by
    funext σ
    exact hSI hPV hAB (x σ) (W σ) (G σ) C (hslice σ) (hx.vel σ) (hx.part σ) α s₀ σ φ hα hαc hφ
  refine ⟨hfun ▸ hint.integral_prod_left, ?_⟩
  rw [← hfun, ← integral_prod _ hint]
  exact hzero

end Breakdown.WeakProfile
