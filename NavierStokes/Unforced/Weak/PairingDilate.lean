/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Weak.StatementsSlice
public import NavierStokes.Unforced.FreqTr.WeakInX
import PDE.Analysis.Complex.Definitions

/-!
# The pairing with a test field under dilation

The change from self-similar to physical variables dilates the curve in the Hilbert space `X`, while
the weak form pairs the curve with embedded test fields. `Breakdown.WeakProfile.pairingDilate_holds`
moves the dilation to the test field: given `PairingVelocity`, for `μ > 0`, `x` in `X` and a test
field `φ`, `⟨dilX μ x, embedX φ⟩ = ⟨x, embedX φ_μ⟩` with `φ_μ(y) = φ(y / √μ)`. The proof changes
variables in `∫ v · (-Δφ)`, where `v` is the velocity of `x`. `Breakdown.breakdownOnSpace_of_weak`
of `NavierStokes.Unforced.Weak.Main` passes it to `Breakdown.WeakProfile.weakOrbitOfParts_holds`.

## Motivation

The change from self-similar variables to physical variables dilates the curve in the Hilbert
space. The weak form pairs the curve with embedded test fields. This module moves the dilation
from the curve to the test field. It serves the step from a weak profile to an orbit, for the
breakdown on `ℝ³` from a weak profile (question `unforced`).

## The idea

The inner product of `x` with an embedded test field `φ` is `∫ v · (-Δφ)`, with `v` the velocity
of `x`. The velocity of the dilated element `D(μ) x` is `√μ v(√μ y)`. The change of variables
`z = √μ y` in the integral moves the scaling to the test field: the powers of `μ` from the
velocity, from the Laplacian and from the volume element cancel, and `φ` becomes
`φ(z / √μ)`.

## Main results

* **all** `Breakdown.WeakProfile.pairingDilate_holds`: given the proposition `PairingVelocity`,
  for every `μ > 0`, every `x` in `X` and every test field `φ`,
  `⟨D(μ) x, embed φ⟩ = ⟨x, embed φ_μ⟩` with `φ_μ(y) = φ(y / √μ)`. This is the proposition
  `PairingDilate`.

The other 6 declarations of the module are private.

## Relations

Uses the proposition `Breakdown.WeakProfile.PairingDilate` of
`NavierStokes.Unforced.Weak.StatementsSlice` and the covariance of the velocity under dilation
(`Breakdown.Freq.velocityCov_holds`). Used by `NavierStokes.Unforced.Weak.Main` and
`NavierStokes.Unforced.CertTorus.TopStatements`.

## What stays open

`PairingVelocity` is a hypothesis of the statement; `NavierStokes.Unforced.Weak.PairingVelocity`
proves it.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.WeakProfile

open Freq

private theorem partialField_spaceScale {f : Space → Space} (hf : Differentiable ℝ f) (b : ℝ)
    (j : Fin 3) : partialField (spaceScale b f) j = b • spaceScale b (partialField f j) := by
  funext y
  simp only [partialField, fderiv_spaceScale hf, Pi.smul_apply, spaceScale]

private theorem partialField_smul {g : Space → Space} (hg : Differentiable ℝ g) (b : ℝ)
    (j : Fin 3) : partialField (b • g) j = b • partialField g j := by
  funext y
  have e : (b • g) = fun z => b • g z := rfl
  have hd : fderiv ℝ (fun z => b • g z) y = b • fderiv ℝ g y :=
    ((hg y).hasFDerivAt.const_smul b).fderiv
  simp only [partialField, e, hd, Pi.smul_apply, FunLike.coe_smul]

private theorem negSsp_spaceScale {φ : Space → Space} (hφ : ContDiff ℝ ∞ φ) (b : ℝ) :
    negSsp (spaceScale b φ) = b ^ 2 • spaceScale b (negSsp φ) := by
  have hd : ∀ {g : Space → Space}, ContDiff ℝ ∞ g → Differentiable ℝ g :=
    fun hg => hg.differentiable (by simp)
  have hP : ∀ j, ContDiff ℝ ∞ (partialField φ j) := Freq.smooth_partial hφ
  have inner_step : ∀ j, partialField (partialField (spaceScale b φ) j) j =
      (b * b) • spaceScale b (partialField (partialField φ j) j) := by
    intro j
    rw [partialField_spaceScale (hd hφ), partialField_smul (hd (contDiff_spaceScale (hP j) b)),
      partialField_spaceScale (hd (hP j)), smul_smul]
  rw [Freq.negSsp_eq (contDiff_spaceScale hφ b), Freq.negSsp_eq hφ]
  funext y
  simp only [inner_step, Pi.smul_apply, spaceScale, Finset.smul_sum, smul_neg, pow_two]

/-- If `PairingVelocity` holds, then `⟨dilX μ x, embedX φ⟩ = ⟨x, embedX φ_μ⟩` with
`φ_μ(y) = φ(y / √μ)`, for every `μ > 0`, `x` in `X` and test field `φ`. This implication is the
proposition `PairingDilate`. -/
theorem pairingDilate_holds : PairingDilate := by
  intro hP μ hμ x φ hφ
  have hs0 : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hb : (Real.sqrt μ)⁻¹ ≠ 0 := inv_ne_zero hs0.ne'
  rw [hP _ _ hφ, hP _ _ (isTestField_scale hφ hb), negSsp_spaceScale hφ.1]
  have e1 : ∫ y, inner ℝ ((velocity (dilX μ x) : Space → Space) y) (negSsp φ y) =
      Real.sqrt μ * ∫ y, inner ℝ ((velocity x : Space → Space) (Real.sqrt μ • y)) (negSsp φ y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((velocityCov_holds.2 μ hμ x).mono fun y hy => ?_)
    simp only [hy, dilateField, real_inner_smul_left]
  have h := Measure.integral_comp_smul (μ := (volume : Measure Space))
    (fun z => inner ℝ ((velocity x : Space → Space) z)
      (((Real.sqrt μ)⁻¹ ^ 2 • spaceScale (Real.sqrt μ)⁻¹ (negSsp φ)) z)) (Real.sqrt μ)
  have h2 : ∫ y, inner ℝ ((velocity x : Space → Space) (Real.sqrt μ • y))
      (((Real.sqrt μ)⁻¹ ^ 2 • spaceScale (Real.sqrt μ)⁻¹ (negSsp φ)) (Real.sqrt μ • y)) =
      (Real.sqrt μ)⁻¹ ^ 2 *
        ∫ y, inner ℝ ((velocity x : Space → Space) (Real.sqrt μ • y)) (negSsp φ y) := by
    rw [← integral_const_mul]
    congr 1
    funext y
    simp only [Pi.smul_apply, spaceScale, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul,
      real_inner_smul_right]
  rw [h2, finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul] at h
  have h3 : ∫ z, inner ℝ ((velocity x : Space → Space) z)
      (((Real.sqrt μ)⁻¹ ^ 2 • spaceScale (Real.sqrt μ)⁻¹ (negSsp φ)) z) =
      Real.sqrt μ ^ 3 * ((Real.sqrt μ)⁻¹ ^ 2 *
        ∫ y, inner ℝ ((velocity x : Space → Space) (Real.sqrt μ • y)) (negSsp φ y)) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [e1, h3]
  field_simp

end Breakdown.WeakProfile
