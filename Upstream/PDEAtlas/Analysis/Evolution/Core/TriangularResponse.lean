module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The absolute integral of a triangular response

## Motivation
How large can the first component of a stable triangular system be over all positive time?

## The idea
The off-diagonal kernel is a positive-time convolution of two exponentials. Its integral is
the product of their integrals, even if the exponents coincide.

## Main results
* `lintegral_abs_le_of_triangular_response` (all): a bound independent of the rate separation.

## Relations
Uses `MeasureTheory.integral_posConvolution`; used by the stopped vorticity row of (D.18).

## What stays open
The response formula is an input, and the price can overestimate cancellation between the inputs.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace PDE.Analysis.Evolution

/-- Negative diagonal rates give a finite absolute price for the first row of a triangular
evolution. Integrate its nonnegative convolution kernel before charging the initial data. -/
theorem lintegral_abs_le_of_triangular_response {y : ℝ → ℝ} {α β v w : ℝ}
    (hα : α < 0) (hβ : β < 0) (hy : ∀ u ∈ Ioi 0, y u = Real.exp (α * u) * v +
      (∫ s in (0 : ℝ)..u, Real.exp (β * s) * Real.exp (α * (u - s))) * w) :
    ∫⁻ u in Ioi 0, ENNReal.ofReal |y u| ≤ ENNReal.ofReal (|v| / (-α) + |w| / (α * β)) := by
  let K := fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, Real.exp (β * s) * Real.exp (α * (u - s))
  have hK (u : ℝ) (hu : u ∈ Ioi 0) : 0 ≤ K u :=
    intervalIntegral.integral_nonneg_of_forall hu.le fun s ↦ by positivity
  let product := ContinuousLinearMap.mul ℝ ℝ
  have hb := integrableOn_exp_mul_Ioi hβ 0
  have ha := integrableOn_exp_mul_Ioi hα 0
  have hKi : IntegrableOn K (Ioi 0) := by
    refine ((integrable_posConvolution hb ha product).integrableOn).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [posConvolution, indicator_of_mem hu, product, ContinuousLinearMap.mul_apply', K]
  have hmass : (∫ u in Ioi 0, K u) = 1 / (α * β) := by
    have h := integral_posConvolution hb ha product
    change (∫ u in Ioi 0, K u) = _ at h
    rw [h, integral_exp_mul_Ioi hα, integral_exp_mul_Ioi hβ]
    simp [product, div_eq_mul_inv, mul_comm]
  let g := fun u : ℝ ↦ Real.exp (α * u) * |v| + K u * |w|
  have hg : IntegrableOn g (Ioi 0) := (ha.mul_const _).add (hKi.mul_const _)
  have hn (u : ℝ) (hu : u ∈ Ioi 0) : |y u| ≤ g u := by
    rw [hy u hu]
    exact (abs_add_le ..).trans_eq (by simp [g, K, abs_mul, abs_of_nonneg (hK u hu),
      abs_of_pos (Real.exp_pos _)])
  calc
    _ ≤ ∫⁻ u in Ioi 0, ENNReal.ofReal (g u) := lintegral_mono_ae <|
      (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ENNReal.ofReal_le_ofReal (hn u hu)
    _ = ENNReal.ofReal (∫ u in Ioi 0, g u) := (ofReal_integral_eq_lintegral_ofReal hg
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ (abs_nonneg _).trans (hn u hu))).symm
    _ = _ := by
      dsimp only [g]; rw [integral_add (ha.mul_const _) (hKi.mul_const _), integral_mul_const,
        integral_mul_const, hmass, integral_exp_mul_Ioi hα]
      simp [div_eq_mul_inv, mul_comm]

end PDE.Analysis.Evolution
