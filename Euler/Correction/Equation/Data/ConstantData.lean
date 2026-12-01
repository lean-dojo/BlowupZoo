/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.AllOrder.Drift.Bounds.Budget

/-!
# Constant correction data

The ordinary Euler correction equation is the special case with identity pressure metric, zero
lower-order coefficients, spatial scale one and angular direction zero. That case has constant
coefficient towers, a corresponding `Data` for a given approximation and residual, and a metric
budget. All derivative blocks of a constant coefficient vanish, so the only nonzero bound is `‖A‖`
at level zero.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.ConstantCorrection

open Set MeasureTheory InnerProductSpace ContinuousLinearMap Euler.LiftedGradientSpace
  Euler.SpatialSobolevInverse Euler.CylinderSobolev Euler.AllOrderCorrectionData
  Euler.CorrectionEnergyData Euler.JetProductBounds Euler.H6Pressure Euler.SobolevGevreyOperators
  Euler.GevreyUniformConstants
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (LiftTangent →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (LiftTangent →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup
    (LiftTangent →L[ℝ] LiftTangent →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (LiftTangent →L[ℝ] LiftTangent →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) :=
    inferInstance

/-- The constant smooth coefficient with value `A`, with zero first and second derivative bounds. -/
@[expose] def coefficient (A : ℝ^3 →L[ℝ] ℝ^3) : SmoothCoefficient P where
  coefficient _ := A
  smooth _ := contDiff_const
  bound := ‖A‖₊
  norm_bound _ := le_rfl
  firstBound := 0
  norm_first _ := by
    change ‖fderiv ℝ (fun _ : LiftTangent ↦ A) 0‖ ≤ 0
    simp only [fderiv_const_apply,norm_zero,le_refl]
  secondBound := 0
  norm_second _ y := by
    change ‖fderiv ℝ (fderiv ℝ (fun _ : LiftTangent ↦ A)) y‖ ≤ 0
    simp only [fderiv_fun_const,fderiv_zero,Pi.zero_apply,norm_zero,le_refl]

/-- The coefficient jet of a constant coefficient: every derivative is the zero coefficient. -/
def jet (A : ℝ^3 →L[ℝ] ℝ^3) :
    (q : ℕ) → Euler.SpatialSobolevInverse.CoefficientJet P standardDirection q (coefficient P A)
  | 0 => .zero _
  | q+1 => .succ (fun _ ↦ coefficient P 0) (fun _ ↦ jet 0 q)
      (fun i _ ↦ by
        change (0 : ℝ^3 →L[ℝ] ℝ^3)=(fderiv ℝ (fun _ : LiftTangent ↦ A) 0) (standardDirection i)
        simp)

omit [Fact (0 < P)] in
/-- The bound of a constant jet is `‖A‖` at level zero and zero above. -/
private theorem jet_boundLevel (A : ℝ^3 →L[ℝ] ℝ^3) (q r : ℕ) :
    boundLevel P (jet P A q) r = if r=0 then ‖A‖ else 0 := by
  induction q generalizing A r with
  | zero => cases r <;> simp [jet,boundLevel,coefficient]
  | succ q ih =>
    cases r with
    | zero => simp [jet, boundLevel, coefficient]
    | succ r =>
      simp only [jet]
      rw [boundLevel]
      simp [ih]

omit [Fact (0 < P)] in
/-- Every coefficient block of the zero jet vanishes. -/
private theorem jet_zero_coefficientBlock (q b n : ℕ) :
    coefficientBlock P (jet P (0 : ℝ^3 →L[ℝ] ℝ^3) q) b n=0 := by
  simp only [coefficientBlock,jet_boundLevel,norm_zero,ite_self,Finset.sum_const_zero,mul_zero]

omit [Fact (0 < P)] in
/-- Coefficient blocks of positive order vanish for a constant jet. -/
theorem jet_positive_coefficientBlock (A : ℝ^3 →L[ℝ] ℝ^3) (q b n : ℕ) (hn : 0 < n) :
    coefficientBlock P (jet P A q) b n=0 := by
  unfold coefficientBlock
  have hz (r : ℕ) : boundLevel P (jet P A q) (n+r)=0 := by
    rw [jet_boundLevel,ite_eq_right (by omega)]
  simp only [hz,Finset.sum_const_zero,mul_zero]

omit [Fact (0 < P)] in
/-- The weighted coefficient norm of the zero jet vanishes. -/
theorem jet_zero_weightedCoefficient (q b N : ℕ) (ρ : ℝ) :
    weightedCoefficient P (jet P (0 : ℝ^3 →L[ℝ] ℝ^3) q) b N ρ=0 := by
  simp only [weightedCoefficient,jet_zero_coefficientBlock,mul_zero,Finset.sum_const_zero]

/-- The constant coefficient tower with value `A` on `[0, T]`. -/
@[expose] def tower (T : ℝ) (A : ℝ^3 →L[ℝ] ℝ^3) : CoefficientTower P T where
  coefficient _ := coefficient P A
  jet q _ := jet P A q
  continuous _ := continuous_const

/-- Correction data with identity metric, zero linear and quadratic coefficients, scale one and
direction zero, for the given approximation `F` and residual `R`. -/
@[expose] def data {T : ℝ} (F R : FieldTower P T) : Euler.AllOrderCorrectionData.Data P T where
  κ := 1
  direction := 0
  scale_bound := by norm_num
  direction_bound := by simp only [norm_zero,zero_le_one]
  metric := tower P T (ContinuousLinearMap.id ℝ ℝ^3)
  metric_continuous := by fun_prop [tower]
  coercivity := 1
  coercivity_pos := zero_lt_one
  metric_pos _ _ v := by
    change 1*‖v‖^2 ≤ ⟪v,v⟫_ℝ
    simp only [one_mul,real_inner_self_eq_norm_sq,le_refl]
  linear := tower P T 0
  quadratic _ := tower P T 0
  approximation := F
  residual := R

/-- The metric budget of the identity metric: bound one, coercivity one, zero derivatives. -/
@[expose] def metricBudget {T : ℝ} (hT : 0 ≤ T) (F R : FieldTower P T) :
    MetricBudget P T hT ((data P F R).atOrder P 1) where
  metric _ := coefficient P (ContinuousLinearMap.id ℝ ℝ^3)
  continuous := continuous_const
  derivative := 0
  hasDeriv t _ := by
    change HasDerivAt (fun _ ↦ (coefficient P (ContinuousLinearMap.id ℝ ℝ^3)).operator) 0 t
    exact hasDerivAt_const t _
  c := 1
  c_pos := zero_lt_one
  symmetric _ _ _ _ := rfl
  coercive _ _ v := by
    simp only [coefficient, id_apply, one_pow, one_mul, real_inner_self_eq_norm_sq, le_refl]
  inverse _ _ v := by change v=v; rfl
  bound := 1
  first := 0
  time := 0
  bound_nonneg := zero_le_one
  first_nonneg := le_rfl
  time_nonneg := le_rfl
  bound_le _ := by simp only [coefficient,coe_nnNorm]; exact norm_id_le
  first_le _ := le_rfl
  time_le _ := by simp only [ContinuousMap.zero_apply,norm_zero,le_refl]

/-- The pressure-inverse constant used for the identity metric. It is the general bound `(9 L)^729`
of `fixed_pressure_constants` at `L = 1`, and it is not sharp for this metric. -/
def pressureBound : ℝ := 9^729

/-- The pressure constant is at least one. -/
theorem pressureBound_one_le : 1 ≤ pressureBound :=
  one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 9)

omit [Fact (0 < P)] in
/-- Every bound level of the identity jet is at most one. -/
theorem identity_base (q r : ℕ) :
    boundLevel P (jet P (ContinuousLinearMap.id ℝ ℝ^3) q) r ≤ 1 := by
  rw [jet_boundLevel]
  split_ifs
  · exact norm_id_le
  · exact zero_le_one

omit [Fact (0 < P)] in
/-- The pressure constants of the identity jet at orders five and six are at most `pressureBound`.
-/
theorem identity_pressure (q : ℕ) (hq : 6 ≤ q) :
    (Euler.H6Pressure.CoefficientJet.restrict (jet P (ContinuousLinearMap.id ℝ ℝ^3) q)
      5 (by omega)).pressureConstant 1 ≤ pressureBound ∧
    (Euler.H6Pressure.CoefficientJet.restrict (jet P (ContinuousLinearMap.id ℝ ℝ^3) q)
      6 hq).pressureConstant 1 ≤ pressureBound := by
  simpa only [mul_one,pressureBound] using fixed_pressure_constants P hq
    (jet P (ContinuousLinearMap.id ℝ ℝ^3) q) 1 1 zero_lt_one le_rfl (by norm_num)
    (fun r _ ↦ identity_base P q r)

end Euler.ConstantCorrection
