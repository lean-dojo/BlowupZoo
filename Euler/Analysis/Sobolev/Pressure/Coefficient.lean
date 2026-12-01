/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Sobolev.Operators
public import Euler.Analysis.Pressure.H6.Basic

/-!
# Coefficient multiplication and the pressure inverse as Sobolev operators

The pressure in (3.51) (§3.6) is found by solving `P_G(G p - f) = 0` with `p` in the closed gradient
space, which is uniquely solvable because `G` is symmetric and coercive. Multiplication by a smooth
coefficient and that coercive pressure inverse are bounded linear maps on each finite cylinder
Sobolev space, built with the jet construction of
`Euler.Analysis.Sobolev.Pressure.SpatialInverse`. The projected forcing `f - G p(f)` has vanishing
gradient projection. The constants at successive orders are compared by truncating the
coefficient jet.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.H6Pressure.CoefficientJet

open Euler.LiftedGradientSpace Euler.SpatialSobolevInverse

variable {period : ℝ} {directions : Fin 4 → LiftTangent}

/-- Restriction retains the same derivative tree when its last level
is removed. This identifies the constants at successive Sobolev orders. -/
private theorem truncate_restrict {s : ℕ} {A : SmoothCoefficient period}
    (K : Euler.SpatialSobolevInverse.CoefficientJet period directions s A)
    (q : ℕ) (hq : q + 1 ≤ s) :
    (restrict K (q + 1) hq).truncate = restrict K q (by omega) := by
  induction q generalizing s A with
  | zero =>
    cases K with
    | zero => omega
    | succ dA lower hd =>
      simp only [restrict, Euler.SpatialSobolevInverse.CoefficientJet.truncate]
  | succ q ih =>
    cases K with
    | zero => omega
    | succ dA lower hd =>
      simp only [restrict, Euler.SpatialSobolevInverse.CoefficientJet.truncate]
      congr 1
      funext i
      exact ih (lower i) (by omega)

/-- A bound at one Sobolev order controls every lower-order restriction of
the same coefficient tree, with the same coercivity constant. -/
theorem pressureConstant_restrict_mono {s : ℕ} {A : SmoothCoefficient period}
    (K : Euler.SpatialSobolevInverse.CoefficientJet period directions s A)
    {q r : ℕ} (hqr : q ≤ r) (hr : r ≤ s) (c : ℝ) (hc : 0 < c) :
    (restrict K q (hqr.trans hr)).pressureConstant c ≤ (restrict K r hr).pressureConstant c := by
  induction r generalizing q with
  | zero =>
    have hq : q = 0 := by omega
    subst q
    exact le_rfl
  | succ r ih =>
    by_cases hq : q = r + 1
    · subst q
      exact le_rfl
    · have hstep := (restrict K (r + 1) hr).pressureConstant_truncate_le c hc
      rw [truncate_restrict] at hstep
      exact (ih (by omega) (by omega)).trans hstep

end Euler.H6Pressure.CoefficientJet

namespace Euler.SobolevCoefficientPressure

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.LiftedPressure
  Euler.CoerciveProjection Euler.PressureSpatialRegularity Euler.SpatialSobolevInverse
  Euler.CylinderSobolev Euler.CylinderSobolevSpace

variable (period : ℝ) [Fact (0 < period)]

/-- Multiplication by a smooth bounded coefficient, as a Sobolev continuous linear map. -/
@[expose] def coefficientSobolevOperator {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) :
    SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  (jetLift period A.operator (SpatialJet.multiply K)).mkContinuous
    (K.productConstant * (Fintype.card (SobolevWord q) : ℝ))
    (jetLift_bound period A.operator (SpatialJet.multiply K) K.productConstant
      K.productConstant_nonneg (SpatialJet.multiply_norm_le K))

/-- The coefficient Sobolev operator is represented by pointwise coefficient multiplication. -/
@[simp]
theorem coefficientSobolevOperator_value {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (u : SobolevSpace period q) :
    value period (coefficientSobolevOperator period K u) = A.operator (value period u) :=
  jetLift_value period A.operator (SpatialJet.multiply K) u

/-- The Lax-Milgram pressure inverse as a continuous linear map on `L²`. -/
@[expose]
def pressureL2Operator (A : SmoothCoefficient period) (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) :
    LiftL2 period →L[ℝ] LiftL2 period :=
  (gradientSpace period κ m).subtypeL.comp
    (pressureSolver (gradientSpace period κ m) A.operator c hc
      (coefficientOperator_coercive A.coefficient A.measurable A.bound A.norm_bound c hpos))

/-- The bounded `L²` pressure operator agrees with the coercive pressure. -/
@[simp]
theorem pressureL2Operator_apply (A : SmoothCoefficient period) (κ : ℝ) (m : ℝ^3)
    (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (f : LiftL2 period) :
    pressureL2Operator period A κ m c hc hpos f = A.pressure κ m c hc hpos f := by rfl

/-- The coercive projected pressure inverse is a bounded map on every finite Sobolev space. -/
@[expose] def pressureSobolevOperator {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) :
    SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  (jetLift period (pressureL2Operator period A κ m c hc hpos)
    (fun J ↦ J.solvePressure K κ m c hc hpos)).mkContinuous
    (K.pressureConstant c * (Fintype.card (SobolevWord q) : ℝ))
    (jetLift_bound period _ _ (K.pressureConstant c) (K.pressureConstant_nonneg c hc)
      (fun J ↦ J.solvePressure_norm_le K κ m c hc hpos))

/-- The Sobolev pressure is the coercive `L²` pressure on underlying fields. -/
@[simp]
theorem pressureSobolevOperator_value {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (u : SobolevSpace period q) :
    value period (pressureSobolevOperator period K κ m c hc hpos u) =
      A.pressure κ m c hc hpos (value period u) :=
  jetLift_value period (pressureL2Operator period A κ m c hc hpos)
    (fun J ↦ J.solvePressure K κ m c hc hpos) u

/-- Subtracting the coefficient-weighted pressure defines the projected Euler forcing. -/
@[expose] def projectedSourceOperator {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) :
    SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  ContinuousLinearMap.id ℝ _ -
    (coefficientSobolevOperator period K).comp (pressureSobolevOperator period K κ m c hc hpos)

/-- The projected forcing has the pressure-corrected L² value. -/
@[simp]
theorem projectedSourceOperator_value {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (u : SobolevSpace period q) :
    value period (projectedSourceOperator period K κ m c hc hpos u) =
      value period u - A.operator (A.pressure κ m c hc hpos (value period u)) := by
  change value period u - value period
    (coefficientSobolevOperator period K (pressureSobolevOperator period K κ m c hc hpos u)) = _
  rw [coefficientSobolevOperator_value, pressureSobolevOperator_value]

/-- The pressure correction cancels the lifted gradient projection of the source. -/
theorem projectedSource_gradient_zero {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (u : SobolevSpace period q) :
    gradientProjection period κ m
      (value period (projectedSourceOperator period K κ m c hc hpos u)) = 0 := by
  rw [projectedSourceOperator_value, map_sub]
  have h :=
      liftedPressure_equation period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hpos
    (value period u)
  change gradientProjection period κ m (A.operator (A.pressure κ m c hc hpos (value period u))) =
    gradientProjection period κ m (value period u) at h
  rw [h, sub_self]

end Euler.SobolevCoefficientPressure
