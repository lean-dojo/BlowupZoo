/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Equation.Data.ConstantData
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The amplitude of a small correction

For the identity-metric equation the growth constant is a fixed number, `growth P`. Given a word
constant `C`, a radius `R` and a residual envelope `E`, the minimum of `1` and four explicit bounds
is an amplitude `ε ∈ (0, 1]` that satisfies all the smallness inequalities of the all-order
correction. The Gevrey radius then decreases linearly from `1 / (2 (R + 1))` and stays above half of
that value on the unit time interval.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.6 and 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5, 10 and 16.1.
-/

public section

noncomputable section

namespace Euler.SmallCorrection

open Set Euler.ConstantCorrection Euler.NonlinearEnergyConstants

variable (P : ℝ) [Fact (0 < P)]

/-- The growth constant of the identity-metric correction equation. -/
@[expose] def growth : ℝ := energyConstant P 0 0 1 1 pressureBound 1 1 0 0 1

/-- The growth constant is positive. -/
theorem growth_pos : 0 < growth P :=
  energyConstant_pos P 0 0 1 1 pressureBound 1 1 0 0 1 le_rfl le_rfl
    zero_le_one zero_le_one (zero_le_one.trans pressureBound_one_le)
    zero_le_one zero_le_one le_rfl le_rfl zero_lt_one

/-- The initial Gevrey radius `1 / (2 (R + 1))`. -/
def initialRadius (R : ℝ) : ℝ := 1/(2*(R+1))

/-- The initial radius is positive. -/
theorem initialRadius_pos (R : ℝ) (hR : 0 ≤ R) : 0 < initialRadius R := by cas

/-- The initial radius times `R` is at most `1/2`. -/
theorem initialRadius_mul (R : ℝ) (hR : 0 ≤ R) : initialRadius R*R ≤ 1/2 := by
  unfold initialRadius
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ = R/(R+1) := by field_simp
    _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)

/-- An amplitude satisfying the scalar smallness inequalities of the all-order correction. -/
structure Scale (C R E : ℝ) where
  /-- The amplitude `ε`. -/
  value : ℝ
  /-- The amplitude is positive. -/
  positive : 0 < value
  /-- The amplitude is at most one. -/
  one : value ≤ 1
  /-- The scaled background is at most `1/2` in the word constant. -/
  background : 2*value*C ≤ 1
  /-- The scaled weighted derivative bound `12 ε C R` is at most one. -/
  derivative : 12*value*C*R ≤ 1
  /-- Over unit time the radius loses at most half of its initial value. -/
  shrink : 2*growth P*(4*value*C+value) ≤ initialRadius R/2
  /-- The residual envelope stays below half the target error `ε`. -/
  residual : 2*(value^2*E)*Real.exp (3*growth P) ≤ value/2

/-- The explicit amplitude: the minimum of `1` and four explicit bounds, one for each inequality. -/
@[expose] def scale (C R E : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) (hE : 0 < E) : Scale P C R E := by
  let a := 1/(2*C+1)
  let b := 1/(12*C*R+1)
  let c := initialRadius R/(4*growth P*(4*C+1)+1)
  let d := 1/(4*E*Real.exp (3*growth P)+1)
  let v := min 1 (min a (min b (min c d)))
  have hG := growth_pos P
  have hr := initialRadius_pos R hR
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hv : 0 < v := lt_min zero_lt_one (lt_min ha (lt_min hb (lt_min hc hd)))
  have h1 : v ≤ 1 := min_le_left _ _
  have h2 : v ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : v ≤ b := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : v ≤ c := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have h5 : v ≤ d := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have ha' : v*(2*C+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h2
  have hb' : v*(12*C*R+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h3
  have hc' : v*(4*growth P*(4*C+1)+1) ≤ initialRadius R :=
    (le_div_iff₀ (by positivity)).mp h4
  have hd' : v*(4*E*Real.exp (3*growth P)+1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp h5
  refine ⟨v,hv,h1,?_,?_,?_,?_⟩
  · nlinarith only [ha',hv]
  · nlinarith only [hb',hv]
  · nlinarith only [hc',hv]
  · have hh := mul_le_mul_of_nonneg_left hd' hv.le
    nlinarith only [hh,sq_nonneg v]

/-- The linearly decreasing Gevrey radius on `[0, 1]`. -/
@[expose] def Scale.radius {C R E : ℝ} (S : Scale P C R E) : C(Icc (0 : ℝ) 1,ℝ) :=
  ⟨fun t ↦ initialRadius R-2*growth P*(4*S.value*C+S.value)*t.val,
    continuous_const.sub (continuous_const.mul continuous_subtype_val)⟩

/-- The radius stays between half the initial radius and the initial radius. -/
private theorem Scale.radius_bounds {C R E : ℝ} (S : Scale P C R E) (hC : 0 ≤ C)
    (t : Icc (0 : ℝ) 1) :
    initialRadius R/2 ≤ S.radius P t ∧ S.radius P t ≤ initialRadius R := by
  have hG := growth_pos P
  have hv := S.positive
  have ha : 0 ≤ 2*growth P*(4*S.value*C+S.value) := by positivity
  have hb := mul_le_mul_of_nonneg_left t.property.2 ha
  have hc := mul_nonneg ha t.property.1
  have hd := S.shrink
  change initialRadius R/2 ≤ initialRadius R-2*growth P*(4*S.value*C+S.value)*t.val ∧
    initialRadius R-2*growth P*(4*S.value*C+S.value)*t.val ≤ initialRadius R
  constructor <;> linarith only [hb,hc,hd]

/-- The radius is positive. -/
theorem Scale.radius_pos {C R E : ℝ} (S : Scale P C R E) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (t : Icc (0 : ℝ) 1) : 0 < S.radius P t :=
  (half_pos (initialRadius_pos R hR)).trans_le (S.radius_bounds P hC t).1

/-- The radius times `R` is at most `1/2`. -/
theorem Scale.radius_small {C R E : ℝ} (S : Scale P C R E) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (t : Icc (0 : ℝ) 1) : S.radius P t*R ≤ 1/2 :=
  (mul_le_mul_of_nonneg_right (S.radius_bounds P hC t).2 hR).trans (initialRadius_mul R hR)

end Euler.SmallCorrection
