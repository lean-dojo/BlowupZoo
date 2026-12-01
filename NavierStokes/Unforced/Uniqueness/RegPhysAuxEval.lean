/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegCurve
public import PDE.Analysis.Complex.Definitions

/-!
# The time derivative of the inverse Fourier transform of a curve of symbols

Evaluation of the inverse Fourier transform at a point `x` is a continuous linear map on
`L¹((1 + |ξ|)ᵏ dξ)`. So it commutes with derivatives of curves, and
`Breakdown.SmoothFlow.hasDerivAt_freqTrInv_curve` says: if the classes of `c(τ)` have the class of
`d` as derivative at `t` within `[0, T]`, with `0 < t < T`, then `τ ↦ 𝓕⁻¹c(τ)(x)` has the derivative
`𝓕⁻¹d(x)` at `t`. Here `c(τ)` for `τ` in `[0, T]` and `d` are integrable for the weight.
`NavierStokes.Unforced.Uniqueness.RegPhysAux`, `NavierStokes.Unforced.CertTorus.WienerSolution` and
`NavierStokes.Unforced.Frac.RegPowerPhysCurve` use it.

## Motivation

The symbol of a solution is differentiable in time as a curve in a weighted `L¹` space. Is its
inverse Fourier transform differentiable in time at each point `x`? This module proves it. It
serves the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

Evaluation of the inverse Fourier transform at a point `x`, `g ↦ ∫ e^{2πi x·ξ} g(ξ) dξ`, is a
continuous linear map on `L¹((1 + |ξ|)ᵏ dξ)`, because the weight is at least one and the phase
has modulus one. A continuous linear map commutes with derivatives of curves. The derivative
within `[0, T]` is a derivative at interior points.

## Main results

* **general lemma** `Breakdown.SmoothFlow.hasDerivAt_freqTrInv_curve`: let `c(τ)`, `τ` in `[0, T]`,
  and `d` be integrable for `(1 + |ξ|)ᵏ dξ`, and let the curve of the classes of `c(τ)` have the
  derivative `d` at `t` within `[0, T]`, with `0 < t < T`. Then for every `x` the function
  `τ ↦ 𝓕⁻¹c(τ)(x)` has the derivative `𝓕⁻¹d(x)` at `t`.

## Relations

Uses the definitions `Breakdown.SmoothFlow.weightL1Measure` and `Breakdown.SmoothFlow.toWeightL1`
of `NavierStokes.Unforced.Uniqueness.RegCurve`. Used by
`NavierStokes.Unforced.Uniqueness.RegPhysAux`, `NavierStokes.Unforced.CertTorus.WienerSolution`
and `NavierStokes.Unforced.Frac.RegPowerPhysCurve`;
`NavierStokes.Unforced.Uniqueness.RegPhysAuxSmooth` imports the module.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private def evalWeight (k : ℕ) (ξ : Space) : ℝ := ((1 + ‖ξ‖) ^ k)⁻¹

private theorem evalWeight_pos (k : ℕ) (ξ : Space) : 0 < evalWeight k ξ := by
  unfold evalWeight; positivity

private theorem evalWeight_le_one (k : ℕ) (ξ : Space) : evalWeight k ξ ≤ 1 := by
  unfold evalWeight
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg ξ]))

private theorem continuous_evalWeight (k : ℕ) : Continuous (evalWeight k) := by
  unfold evalWeight
  exact ((continuous_const.add continuous_norm).pow k).inv₀ fun ξ =>
    (pow_pos (by positivity : (0 : ℝ) < 1 + ‖ξ‖) k).ne'

private theorem evalIntegrand_norm_le (k : ℕ) (x : Space) (g : Space → Coef) (ξ : Space) :
    ‖evalWeight k ξ • ((𝐞 (inner ℝ ξ x)) • g ξ)‖ ≤ ‖g ξ‖ := by
  rw [norm_smul, Circle.norm_smul, Real.norm_of_nonneg (evalWeight_pos k ξ).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (evalWeight_le_one k ξ)

private theorem evalIntegrand_integrable (k : ℕ) (x : Space)
    (g : Lp Coef 1 (weightL1Measure k)) :
    Integrable (fun ξ => evalWeight k ξ • ((𝐞 (inner ℝ ξ x)) • (g : Space → Coef) ξ))
      (weightL1Measure k) := by
  refine (L1.integrable_coeFn g).mono ?_
    (Eventually.of_forall fun ξ => evalIntegrand_norm_le k x _ ξ)
  exact (continuous_evalWeight k).aestronglyMeasurable.smul
    (((Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const)).aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable g))

private def evalLin (k : ℕ) (x : Space) : Lp Coef 1 (weightL1Measure k) →ₗ[ℝ] Coef where
  toFun g := ∫ ξ, evalWeight k ξ • ((𝐞 (inner ℝ ξ x)) • (g : Space → Coef) ξ)
    ∂weightL1Measure k
  map_add' f g := by
    rw [← integral_add (evalIntegrand_integrable k x f) (evalIntegrand_integrable k x g)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f g] with ξ hξ
    rw [hξ, Pi.add_apply, smul_add, smul_add]
  map_smul' r g := by
    rw [RingHom.id_apply, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r g] with ξ hξ
    rw [hξ, Pi.smul_apply, smul_comm (𝐞 (inner ℝ ξ x)) r, smul_comm (evalWeight k ξ) r]

private def evalCLM (k : ℕ) (x : Space) : Lp Coef 1 (weightL1Measure k) →L[ℝ] Coef :=
  (evalLin k x).mkContinuous 1 fun g => by
    rw [one_mul, L1.norm_eq_integral_norm]
    exact norm_integral_le_of_norm_le (L1.integrable_coeFn g).norm
      (Eventually.of_forall fun ξ => evalIntegrand_norm_le k x _ ξ)

private theorem evalCLM_apply (k : ℕ) (x : Space) (g : Lp Coef 1 (weightL1Measure k)) :
    evalCLM k x g = ∫ ξ, evalWeight k ξ • ((𝐞 (inner ℝ ξ x)) • (g : Space → Coef) ξ)
      ∂weightL1Measure k := rfl

private theorem evalCLM_toWeightL1 (k : ℕ) (x : Space) {f : Space → Coef}
    (hf : MemLp f 1 (weightL1Measure k)) : evalCLM k x (toWeightL1 k f) = 𝓕⁻ f x := by
  have h1 : toWeightL1 k f = hf.toLp f := by
    unfold toWeightL1
    rw [dite_eq_left hf]
  rw [evalCLM_apply, h1]
  have h2 : ∫ ξ, evalWeight k ξ • ((𝐞 (inner ℝ ξ x)) • (hf.toLp f : Space → Coef) ξ)
      ∂weightL1Measure k = ∫ ξ, evalWeight k ξ • ((𝐞 (inner ℝ ξ x)) • f ξ) ∂weightL1Measure k := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hf] with ξ hξ
    rw [hξ]
  rw [h2, weightL1Measure, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop : Measurable fun ξ : Space => ENNReal.ofReal ((1 + ‖ξ‖) ^ k))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hp : (0 : ℝ) < (1 + ‖ξ‖) ^ k := by positivity
  simp only
  rw [ENNReal.toReal_ofReal hp.le, smul_smul, evalWeight, mul_inv_cancel₀ hp.ne', one_smul]

/-- A derivative in time in weighted `L¹` passes to the inverse Fourier transform at each point `x`.
Let `c τ` for `τ` in `[0, T]` and `d` be integrable for `weightL1Measure k`, and let
`τ ↦ toWeightL1 k (c τ)` have the derivative `toWeightL1 k d` at `t` within `[0, T]`, where
`0 < t < T`; then `τ ↦ 𝓕⁻ (c τ) x` has the derivative `𝓕⁻ d x` at `t`. The proof composes the curve
with `evalCLM k x`, the continuous linear map that evaluates the inverse Fourier transform at `x`,
and uses that `[0, T]` is a neighbourhood of `t`. -/
theorem hasDerivAt_freqTrInv_curve {T : ℝ} {c : ℝ → Space → Coef} {d : Space → Coef} {k : ℕ}
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hm : ∀ τ ∈ Icc 0 T, MemLp (c τ) 1 (weightL1Measure k))
    (hd : MemLp d 1 (weightL1Measure k))
    (hc : HasDerivWithinAt (fun τ => toWeightL1 k (c τ)) (toWeightL1 k d) (Icc 0 T) t) (x : Space) :
    HasDerivAt (fun τ => 𝓕⁻ (c τ) x) (𝓕⁻ d x) t := by
  have hmem : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have h1 := ((evalCLM k x).hasFDerivAt.comp_hasDerivWithinAt t hc).hasDerivAt hmem
  rw [evalCLM_toWeightL1 k x hd] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with τ hτ
  exact (evalCLM_toWeightL1 k x (hm τ hτ)).symm

end Breakdown.SmoothFlow
