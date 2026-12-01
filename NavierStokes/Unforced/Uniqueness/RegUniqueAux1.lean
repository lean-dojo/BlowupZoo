/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import PDE.Analysis.Complex.Coef
public import PDE.Analysis.Complex.Definitions

/-!
# A bound of the advection term at one frequency by a convolution integral

## Motivation

Estimates of the nonlinear term at a fixed frequency start from a bound of the advection term by
an integral of the absolute values. This module defines that integral and proves the bound. It
serves the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

The advection term `A(f, g)` at `ξ` is a sum over nine pairs of indices of integrals of
`fⱼ(η) 2πi (ξ - η)ⱼ gᵢ(ξ - η)`. Each is at most `2π` times
`M(f, g)(ξ) = ∫ |f(η)| |ξ - η| |g(ξ - η)| dη`. By the Cauchy–Schwarz inequality and the
invariance of the integral under `η ↦ ξ - η`, `M(f, g)(ξ) ≤ ‖f‖_{L²} ‖g‖_{Ḣ¹}`.

## Main results

* **definition** `Breakdown.SmoothFlow.convMass`: `M(f, g)(ξ) = ∫ |f(η)| |ξ - η| |g(ξ - η)| dη`,
  with values in `[0, ∞]`.
* **general lemma** `Breakdown.SmoothFlow.enorm_advectionBilin_le`: `|A(f, g)(ξ)| ≤ 18π M(f, g)(ξ)`
  for all symbols `f`, `g` and every `ξ`.
* **general lemma** `Breakdown.SmoothFlow.convMass_le_hs`: for symbols that are measurable up to
  null sets, `M(f, g)(ξ) ≤ ‖f‖_{L²} ‖g‖_{Ḣ¹}`.

## Relations

Uses the definitions of `NavierStokes.Unforced.Uniqueness.RegToolkit`. Used by
`NavierStokes.Unforced.Uniqueness.RegUniqueAux3`, `NavierStokes.Unforced.Uniqueness.RegUniqueAux4`,
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxVecIntegral` and
`NavierStokes.Unforced.Frac.RegPowerBilinPhys`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- `M(f, g)(ξ) = ∫ |f(η)| |ξ - η| |g(ξ - η)| dη`, with values in `[0, ∞]`. -/
def convMass (f g : Space → Coef) (ξ : Space) : ℝ≥0∞ :=
  ∫⁻ η, ‖f η‖ₑ * (‖ξ - η‖ₑ * ‖g (ξ - η)‖ₑ)

/-- `‖advectionBilin f g ξ‖ ≤ 18π * convMass f g ξ` for all symbols `f`, `g` and every `ξ`. Here
`convMass f g ξ` is `∫ |f(η)| |ξ - η| |g(ξ - η)| dη`, with values in `[0, ∞]`. -/
theorem enorm_advectionBilin_le (f g : Space → Coef) (ξ : Space) :
    ‖advectionBilin f g ξ‖ₑ ≤ ENNReal.ofReal (18 * π) * convMass f g ξ := by
  have hc : ∀ i j : Fin 3, ‖convC (fun η => f η j)
      (fun η => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * g η i) ξ‖ₑ ≤
      ENNReal.ofReal (2 * π) * convMass f g ξ := by
    intro i j
    unfold convC convMass
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun η => ?_
    have e1 : ‖f η j‖ₑ ≤ ‖f η‖ₑ := PiLp.eNorm_apply_le _ _
    have e2 : ‖(ξ - η) j‖ₑ ≤ ‖ξ - η‖ₑ := PiLp.eNorm_apply_le _ _
    have e3 : ‖g (ξ - η) i‖ₑ ≤ ‖g (ξ - η)‖ₑ := PiLp.eNorm_apply_le _ _
    have e4 : ‖(2 * (π : ℂ) * Complex.I)‖ₑ = ENNReal.ofReal (2 * π) := by
      rw [← ofReal_norm]
      congr 1
      simp [abs_of_pos Real.pi_pos]
    have e5 : ‖(((ξ - η) j : ℝ) : ℂ)‖ₑ = ‖(ξ - η) j‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    calc ‖f η j * (2 * (π : ℂ) * Complex.I * (((ξ - η) j : ℝ) : ℂ) * g (ξ - η) i)‖ₑ
        = ‖f η j‖ₑ * (‖(2 * (π : ℂ) * Complex.I)‖ₑ * ‖(((ξ - η) j : ℝ) : ℂ)‖ₑ *
            ‖g (ξ - η) i‖ₑ) := by simp only [eNorm_mul]
      _ ≤ ‖f η‖ₑ * (ENNReal.ofReal (2 * π) * ‖ξ - η‖ₑ * ‖g (ξ - η)‖ₑ) := by
          rw [e4, e5]
          gcongr
      _ = ENNReal.ofReal (2 * π) * (‖f η‖ₑ * (‖ξ - η‖ₑ * ‖g (ξ - η)‖ₑ)) := by ring
  unfold advectionBilin
  refine (enorm_le_sum_enorm_apply_coef _).trans ?_
  calc ∑ i, ‖(WithLp.toLp 2 (fun i => ∑ j, convC (fun η => f η j)
        (fun η => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * g η i) ξ) : Coef) i‖ₑ
      ≤ ∑ i : Fin 3, ∑ j : Fin 3, ENNReal.ofReal (2 * π) * convMass f g ξ := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (eNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ => hc i j)
    _ = ENNReal.ofReal (18 * π) * convMass f g ξ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show (18 * π) = 9 * (2 * π) by ring, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9),
          ENNReal.ofReal_ofNat]
        push_cast
        ring

/-- For symbols `f`, `g` that are measurable up to null sets, `convMass f g ξ` is at most the `L²`
norm of `f` times the `Ḣ¹` norm of `g`, at every `ξ`. Here `convMass f g ξ` is
`∫ |f(η)| |ξ - η| |g(ξ - η)| dη`, and the bound is `(hsNormSq 0 f)^(1/2) (homNormSq 1 g)^(1/2)`. -/
theorem convMass_le_hs {f g : Space → Coef} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (ξ : Space) :
    convMass f g ξ ≤ hsNormSq 0 f ^ (1 / 2 : ℝ) * homNormSq 1 g ^ (1 / 2 : ℝ) := by
  have hg' : AEStronglyMeasurable (fun η => g (ξ - η)) volume :=
    hg.comp_measurePreserving (Measure.measurePreserving_sub_left volume ξ)
  have hm1 : AEMeasurable (fun η => ‖f η‖ₑ) volume := hf.eNorm
  have hm2 : AEMeasurable (fun η => ‖ξ - η‖ₑ * ‖g (ξ - η)‖ₑ) volume :=
    ((continuous_const.sub continuous_id).eNorm.measurable.aemeasurable).mul hg'.eNorm
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hm1 hm2
  have s0 : hsNormSq 0 f = ∫⁻ η, ‖f η‖ₑ ^ (2 : ℝ) := by
    unfold hsNormSq hsWeight
    simp
  have s1 : homNormSq 1 g = ∫⁻ η, (‖ξ - η‖ₑ * ‖g (ξ - η)‖ₑ) ^ (2 : ℝ) := by
    unfold homNormSq
    rw [MeasureTheory.lintegral_sub_left_eq_self (fun ζ => (‖ζ‖ₑ * ‖g ζ‖ₑ) ^ (2 : ℝ)) ξ]
    refine lintegral_congr fun ζ => ?_
    rw [ENNReal.rpow_two, mul_pow, mul_one, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  rw [s0, s1]
  exact key

end Breakdown.SmoothFlow
