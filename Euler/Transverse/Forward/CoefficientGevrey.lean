/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Lp.Gram.Gevrey
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The radius condition for the transverse forward coefficients

Write (3.30) as `a_t + C a = D f` with `C = 2 K_R⁻¹ R⊥ᵀ Fᵀ F_t R⊥` and `D = K_R⁻¹ R⊥ᵀ Fᵀ`.
Differentiating the Gram inverse `K_R⁻¹` costs a single factorial shift, which is absorbed into an
enlarged coefficient radius `R` with `2 gramCost c C 1 (Rc + 1) ≤ R`. Two consequences of that
condition are used in the coefficient bounds.

## Main results

* `inverseRadius_bounds`: the radius condition gives `0 ≤ R` and `Rc ≤ 4 R`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section


namespace Euler.TransverseForwardCoefficientGevrey

open Set ContinuousLinearMap Euler.Gevrey Euler.TimeLpGramGevrey
open scoped ContDiff

/-- Under the radius condition `2 gramCost c C 1 (Rc + 1) ≤ R`, the radius `R` is nonnegative and
`Rc ≤ 4 R`. -/
theorem inverseRadius_bounds (c C Rc R : ℝ) (hc : 0 < c) (hRc : 0 ≤ Rc)
    (hR : 2 * gramCost c C 1 * (Rc + 1) ≤ R) : 0 ≤ R ∧ Rc ≤ 4 * R := by
  have hi : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hcost : 1 ≤ gramCost c C 1 := by
    unfold gramCost
    nlinarith [sq_nonneg C]
  have hp : 0 ≤ (gramCost c C 1-1)*(Rc+1) :=
    mul_nonneg (sub_nonneg.mpr hcost) (by linarith)
  constructor <;> nlinarith

variable {P V E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (T : ℝ) (Q Q₁ : P → C(Icc (0 : ℝ) T, V →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ x t v, c * ‖v‖ ^ 2 ≤ ‖Q x t v‖ ^ 2)
  (hQr : ContDiff ℝ ∞ Q) (hQ₁r : ContDiff ℝ ∞ Q₁)
  (Rc C₀ C₁ Ri : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
  (hRi : 2 * gramCost c C₀ 1 * (Rc + 1) ≤ Ri)
  (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant Rc 0 n)
  (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant Rc 0 n)

private local instance : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T, V →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T, V →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T, V →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T, V →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T, E →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T, E →L[ℝ] V) := inferInstance

end Euler.TransverseForwardCoefficientGevrey
