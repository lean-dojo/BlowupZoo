/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.H3.Energy.Comparison
import NavierStokes.R3.Fourier.ComparisonSetup
import NavierStokes.R3.Fourier.Schwartz.CompactApproximation
import Mathlib.Analysis.Distribution.TemperedDistribution
import CAS.CEGA

/-!
# Weak derivatives of L² fields and curl-free pressure gradients

The pressure gradient `∇p` of a `C¹` pressure with `∇p ∈ L²` has zero distributional curl.
The proof tests against Schwartz functions, moves the
derivatives onto the test, and uses the symmetry of second derivatives of smooth
functions.

## Main definitions

* `distribution`: an `L²` function as a tempered distribution.

## Main results

* `H1Approximation.derivative_distribution`: the weak derivatives are the distributional
  derivatives.
* `gradient_curl_free`: a pressure gradient in `L²` has zero distributional curl.
-/

noncomputable section

open Set Filter MeasureTheory LineDeriv
open scoped ContDiff Topology BigOperators SchwartzMap LineDeriv

namespace NavierStokesR3.H3PressureDistribution

open NavierStokes.ProblemStatement
open H3Comparison PDE
open NavierStokesR3.Comparison (ComplexTest ComplexL2)
open PDE.Analysis (integral_mul_partialDeriv_eq_neg)

/-- Complex tempered distributions on `ℝ³`. -/
abbrev ComplexDistribution := TemperedDistribution ℝ^3 ℂ

/-- An `L²` function viewed as a tempered distribution. -/
def distribution (f : ComplexL2) : ComplexDistribution := Lp.toTemperedDistribution f

/-- Formula for a distributional derivative, using any L² representative. -/
private theorem derivative_toLp_apply {f : ℝ^3 → ℂ} (hf : MemLp f 2 volume)
    (i : Fin 3) (ψ : ComplexTest) :
    (∂_{coordinateVector i} (distribution (hf.toLp f))) ψ =
      -(∫ x, ∂[i] (ψ : ℝ^3 → ℂ) x * f x) := by
  rw [TemperedDistribution.lineDerivOp_apply_apply, distribution, Lp.toTemperedDistribution_apply]
  calc
    (∫ x : ℝ^3, (-∂_{coordinateVector i} ψ) x • (hf.toLp f) x) =
        ∫ x : ℝ^3, -(∂[i] (ψ : ℝ^3 → ℂ) x * f x) := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
      simp only [neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        smul_eq_mul, neg_mul, partialDeriv_eq_fderiv_coordinateVector]
    _ = _ := integral_neg _

/-- Passing the smooth approximation through continuous distributional
differentiation identifies the ordinary weak derivative. -/
theorem H1Approximation.derivative_distribution {f : ℝ^3 → ℂ}
    {df : Fin 3 → ℝ^3 → ℂ} (h : H1Approximation f df) (i : Fin 3) :
    ∂_{coordinateVector i} (distribution (h.memLp.toLp f)) =
      distribution ((h.derivative_memLp i).toLp (df i)) := by
  let T : ComplexL2 →L[ℂ] ComplexDistribution := Lp.toTemperedDistributionCLM ℂ volume 2
  have hl := ((lineDerivOpCLM ℂ ComplexDistribution (coordinateVector i)).continuous.comp
    T.continuous).tendsto _ |>.comp h.tendsto
  have hr := T.continuous.tendsto _ |>.comp (h.derivative_tendsto i)
  have he (n : ℕ) :
      ∂_{coordinateVector i} (T ((h.approx_memLp n).toLp (h.approx n))) =
        T ((h.approx_memLp n [i]).toLp (∂[i] (h.approx n))) := by
    have hf := h.smooth n
    have hcf := h.compact n
    have hfL : MemLp (h.approx n) 2 volume := smooth_compact_memLp hf hcf
    have hdL : MemLp (∂[i] (h.approx n)) 2 volume := smooth_compact_memLp hf hcf [i]
    change ∂_{coordinateVector i} (distribution (hfL.toLp _)) = distribution (hdL.toLp _)
    ext ψ
    rw [derivative_toLp_apply, distribution, Lp.toTemperedDistribution_apply]
    have hswap : (∫ x, ∂[i] (ψ : ℝ^3 → ℂ) x * h.approx n x) =
        -(∫ x, (ψ : ℝ^3 → ℂ) x * ∂[i] (h.approx n) x) := by
      simpa only [mul_comm] using integral_mul_partialDeriv_eq_neg i (hf.of_le (by simp))
        ((ψ.smooth ⊤).of_le (by simp)) hcf
    rw [hswap, neg_neg]
    apply integral_congr_ae
    filter_upwards [hdL.coeFn_toLp] with x hx
    exact congrArg (fun z : ℂ ↦ ψ x * z) hx.symm
  exact tendsto_nhds_unique (hl.congr (fun n ↦ he n)) hr

/-- A C¹ pressure with square-integrable gradient has zero distributional
curl. -/
theorem gradient_curl_free {p : ℝ^3 → ℂ} (hp : ContDiff ℝ 1 p)
    (hg : ∀ i, MemLp (∂[i] p) 2 volume) (i j : Fin 3) :
    ∂_{coordinateVector i} (distribution ((hg j).toLp (∂[j] p))) =
      ∂_{coordinateVector j} (distribution ((hg i).toLp (∂[i] p))) := by
  apply sub_eq_zero.mp
  ext ψ
  apply SchwartzCompactApproximation.continuous_zero_of_compactSupport
    (F := fun φ ↦
      ((∂_{coordinateVector i} (distribution ((hg j).toLp (∂[j] p)))) -
        (∂_{coordinateVector j} (distribution ((hg i).toLp (∂[i] p))))) φ)
  · exact ContinuousLinearMap.continuous _
  · intro φ hcφ
    change (∂_{coordinateVector i} (distribution ((hg j).toLp (∂[j] p)))) φ -
      (∂_{coordinateVector j} (distribution ((hg i).toLp (∂[i] p)))) φ = 0
    have hφ : ContDiff ℝ ∞ (φ : ℝ^3 → ℂ) := φ.smooth ⊤
    have hcomm : (∂[j] ∂[i] (φ : ℝ^3 → ℂ)) = (∂[i] ∂[j] (φ : ℝ^3 → ℂ)) :=
      partialDeriv_partialDeriv_comm_of_contDiff j i (hφ.of_le (by simp))
    -- Integrate by parts twice, putting both derivatives on the test.
    rw [derivative_toLp_apply, derivative_toLp_apply, sub_eq_zero, neg_inj]
    calc
      _ = -(∫ x, ∂[j] ∂[i] (φ : ℝ^3 → ℂ) x * p x) :=
        integral_mul_partialDeriv_eq_neg j (hφ.partialDeriv i) hp (hcφ.partialDeriv i)
      _ = -(∫ x, ∂[i] ∂[j] (φ : ℝ^3 → ℂ) x * p x) := by cas
      _ = _ := (integral_mul_partialDeriv_eq_neg i (hφ.partialDeriv j) hp
        (hcφ.partialDeriv j)).symm

end NavierStokesR3.H3PressureDistribution
