/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.HeatKernel.Fourier
import NavierStokes.R3.Fourier.Convolution
import NavierStokes.R3.HeatKernel.Fubini
import NavierStokes.R3.HeatKernel.PairedBound

/-!
# The pressure commutator

The Fourier-defined double Riesz operator has a heat representation. The two
time-integrable heat evolutions are subtracted first and the cutoff difference inserted;
only then does absolute integrability allow time and space to be interchanged. The
resulting kernel has the radial `L^{4/3}` majorant, which controls the pressure flux in
Lemma 10.5.

## Main results

* `riesz_commutator_eq_heatKernel`: the Riesz commutator is the cancelled heat kernel.
* `riesz_commutator_pair_bound`: the paired commutator bound for the Riesz operator.

## Implementation notes

The paper bounds the kernel of `RᵢRⱼ` by `C|x - y|⁻³`. Our `RᵢRⱼ` is a Fourier multiplier on
tests, so we derive that bound: `RᵢRⱼ` is a time integral of heat-kernel Hessians
(`rieszTest_eq_integral_heatSecondTest`), and the Hessian integrated in time is at most `C|z|⁻³`
(`heatKernelSecond_integral_abs_le`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the commutator in (10.18) and its kernel bound.
-/


noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace NavierStokesR3.Comparison

open ProblemStatement

/-- Each positive-time Fourier multiplier is convolution with the heat Hessian. -/
private theorem heatSecondTest_eq_convolution {s : ℝ} (hs : 0 < s) (i j : Fin 3)
    (ψ : ComplexTest) (x : ℝ^3) :
    heatSecondTest s i j ψ x =
      ∫ y : ℝ^3, heatKernelSecond s i j (x - y) • ψ y := by
  change FourierTransform.fourierInv (fun ξ : ℝ^3 ↦
    (heatSecondSymbol s i j ξ : ℂ) * FourierTransform.fourier (fun y ↦ ψ y) ξ) x = _
  rw [fourierIntegralInv_mul_fourier (integrable_heatSecondSymbol_space hs i j)
    ψ.integrable x]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [fourierIntegralInv_heatSecondSymbol hs i j (x - y), Complex.real_smul]

/-- The spatial heat-Hessian convolution is integrable at each positive time. -/
private theorem heatSecondTest_convolution_integrable {s : ℝ} (hs : 0 < s) (i j : Fin 3)
    (ψ : ComplexTest) (x : ℝ^3) :
    Integrable (fun y : ℝ^3 ↦ heatKernelSecond s i j (x - y) • ψ y) := by
  apply (integrable_fourierIntegralInv_convolution
    (integrable_heatSecondSymbol_space hs i j) ψ.integrable x).congr
  filter_upwards [] with y
  rw [fourierIntegralInv_heatSecondSymbol hs i j (x - y), Complex.real_smul]

/-- The pointwise Riesz commutator equals the absolutely convergent cancelled
heat kernel. The cutoff difference is inserted before spatial/time Fubini. -/
private theorem riesz_commutator_eq_heatKernel (i j : Fin 3)
    {φ : ℝ^3 → ℝ} {L R : ℝ}
    (hR : 0 < R) (hφm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hLip : ∀ x y, |φ x - φ y| ≤ (L / R) * ‖x - y‖)
    (ψ ψh : ComplexTest) (hψh : ∀ x, ψh x = φ x ^ 2 • ψ x)
    (hψ4 : MemLp (fun x ↦ ψ x) 4 volume) (x : ℝ^3) :
    rieszTest i j ψh x - φ x ^ 2 • rieszTest i j ψ x =
      ∫ y : ℝ^3, heatCommutatorKernel i j φ x y • ψ y := by
  have htime1 := integrableOn_heatSecondTest i j ψh x
  have htime2 := Integrable.fun_smul (φ x ^ 2) (integrableOn_heatSecondTest i j ψ x)
  rw [rieszTest_eq_integral_heatSecondTest i j ψh x,
    rieszTest_eq_integral_heatSecondTest i j ψ x, ← integral_smul,
    ← integral_sub htime1 htime2]
  calc
    (∫ s : ℝ in Ioi 0,
        (heatSecondTest s i j ψh x - φ x ^ 2 • heatSecondTest s i j ψ x)) =
        ∫ s : ℝ in Ioi 0, ∫ y : ℝ^3,
          (heatKernelSecond s i j (x - y) * cutoffSquareDifference φ x y) • ψ y := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [heatSecondTest_eq_convolution hs i j ψh x,
        heatSecondTest_eq_convolution hs i j ψ x, ← integral_smul,
        ← integral_sub (heatSecondTest_convolution_integrable hs i j ψh x)
          ((heatSecondTest_convolution_integrable hs i j ψ x).fun_smul (φ x ^ 2))]
      apply integral_congr_ae
      filter_upwards [] with y
      rw [hψh y]
      exact cutoffSquareDifference_smul (heatKernelSecond s i j (x - y)) φ (ψ y) x y
    _ = ∫ y : ℝ^3, heatCommutatorKernel i j φ x y • ψ y := by
      exact cancelledTimeKernel_integral_swap
        (heatKernelSecond_joint_measurable i j) hφm ψ.continuous.measurable
        (fun z hz ↦ heatKernelSecond_integrable_time i j hz)
        heatKernelTimeConstant_pos.le hR
        (fun z hz ↦ heatKernelSecond_integral_abs_le i j hz)
        hφ hLip hψ4 x

/-- The paired pressure commutator bound for the Fourier-defined Riesz operator. -/
theorem riesz_commutator_pair_bound (i j : Fin 3)
    {φ g : ℝ^3 → ℝ} {L R : ℝ}
    (hR : 0 < R) (hφm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hLip : ∀ x y, |φ x - φ y| ≤ (L / R) * ‖x - y‖)
    (hg : Integrable g volume)
    (ψ ψh : ComplexTest) (hψh : ∀ x, ψh x = φ x ^ 2 • ψ x)
    (hψ4 : MemLp (fun x ↦ ψ x) 4 volume) :
    ‖∫ x : ℝ^3, g x • (rieszTest i j ψh x - φ x ^ 2 • rieszTest i j ψ x)‖ ≤
      (rieszCommutatorConstant * max (2 * L) 1) * R ^ (-(3 / 4) : ℝ) *
        comparisonLpNorm 1 g * comparisonLpNorm 4 (fun x ↦ ψ x) := by
  have heq : (fun x : ℝ^3 ↦ g x •
      (rieszTest i j ψh x - φ x ^ 2 • rieszTest i j ψ x)) =
      (fun x : ℝ^3 ↦ g x • ∫ y : ℝ^3, heatCommutatorKernel i j φ x y • ψ y) := by
    funext x
    rw [riesz_commutator_eq_heatKernel i j hR hφm hφ hLip ψ ψh hψh hψ4 x]
  rw [heq]
  exact heatKernel_paired_commutator_bound i j hR hφm hφ hLip hg hψ4

end NavierStokesR3.Comparison
