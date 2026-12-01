/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.OperatorTrig
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.LinearizedResidual
public import NavierStokes.Nonuniqueness.Profile.ResidualNodes
public import PDE.CoordinateSystems.Spherical.CompactifiedEnergy
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2CosineRule
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Parity
import PDE.FDeriv.Laplacian.Continuity

/-!
# The energy of the linearized operator of a finite-rank field at the quadrature nodes

For a profile candidate `A` and a decaying field `B` of the same scale `s`, the field
`a = L_A φ + ∇π` has weighted frame components `V_k + G_k` with velocity tables `V_k` even in
`β` about `0` and `π/2` and pressure tables `G_k = cos β · G̃_k` odd about `π/2`
(`OperatorTrig`). The energy is therefore

`∫ ‖a‖² = s³ · 4π · (∑ⱼ ∑ₙ wⱼ w'ₙ ∑ₖ (V_k² + G_k²)(βⱼ, θₙ) +
  2 ∑ₙ' ∑ₙ w''ₙ' w'ₙ ∑ₖ (V_k G̃_k)(π/2 - n'π/(2N), θₙ))`

with the trapezoid weights `w` and the sine-rule weights `w'`, `w''`
(`integral_sq_fieldOperator_sub_eq_nodes` with `p = 0`): the squares by the quadrant rule, the cross
term `2 cos β ∑ V_k G̃_k` by the rule with weight `cos β`
(`TrigPoly2.integral_integral_mul_cos_mul_sin_eq_rule`). The degrees are those of the tables:
`D_β = 2N₁ + 2M + 6 < 2N`, `N₁ + 2M + 4 ≤ N`, `D_θ = 2K₁ + 2L + 1 ≤ P` for a candidate with `N₁`
radial and `K₁` angular modes.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open SpectralProfile.CompactifiedTrig MeasureTheory Set
open scoped Topology RealInnerProductSpace BigOperators ENNReal

/-- Iterated interval integrals over the quadrant are additive for continuous integrands. -/
theorem integral_integral_add_of_continuous {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    ∫ β in (0 : ℝ)..(Real.pi / 2), ∫ θ in (0 : ℝ)..(Real.pi / 2), (f β θ + g β θ) =
      (∫ β in (0 : ℝ)..(Real.pi / 2), ∫ θ in (0 : ℝ)..(Real.pi / 2), f β θ) +
        ∫ β in (0 : ℝ)..(Real.pi / 2), ∫ θ in (0 : ℝ)..(Real.pi / 2), g β θ := by
  have hF : Continuous fun β ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), f β θ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _
  have hG : Continuous fun β ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), g β θ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _
  rw [← intervalIntegral.integral_add (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun β _ ↦ ?_
  exact intervalIntegral.integral_add
    ((hf.comp (Continuous.prodMk_right β)).intervalIntegrable _ _)
    ((hg.comp (Continuous.prodMk_right β)).intervalIntegrable _ _)

variable {M L N₁ K₁ : ℕ}

/-! ### Parities of the quotient pressure table -/

namespace DecayingCoefficients

variable (B : DecayingCoefficients M L)

/-- The pressure quotient table is even about β zero. -/
theorem pressureQuotientTrig_isEvenAtβ_zero : B.pressureQuotientTrig.IsEvenAtβ 0 :=
  IsEvenAtβ.sum _ fun _ _ ↦ IsEvenAtβ.sum _ fun _ _ ↦ IsEvenAtβ.sum _ fun _ _ ↦
    isEvenAtβ_zero_monomial _ rfl

/-- The pressure quotient table is even about `β = π/2`. -/
theorem pressureQuotientTrig_isEvenAtβ_pi_div_two :
    B.pressureQuotientTrig.IsEvenAtβ (Real.pi / 2) :=
  IsEvenAtβ.sum _ fun _ _ ↦ IsEvenAtβ.sum _ fun _ _ ↦ IsEvenAtβ.sum _ fun _ _ ↦
    isEvenAtβ_pi_div_two_monomial _ (Nat.even_iff.mpr (by simp))

/-- The pressure quotient table is even about θ zero. -/
theorem pressureQuotientTrig_isEvenAtθ_zero : B.pressureQuotientTrig.IsEvenAtθ 0 :=
  IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦
    isEvenAtθ_zero_monomial _ rfl

/-- The pressure quotient table is even about `θ = π/2`. -/
theorem pressureQuotientTrig_isEvenAtθ_pi_div_two :
    B.pressureQuotientTrig.IsEvenAtθ (Real.pi / 2) :=
  IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦
    isEvenAtθ_pi_div_two_monomial _ (Nat.even_iff.mpr (by simp))

variable (A : SpectralProfile.CandidateCoefficients N₁ K₁)

/-! ### Regularity of the operator field -/

/-- `L_A φ + ∇π` is continuous off the origin. -/
theorem continuousAt_fieldOperator {x : ℝ^3} (hx : x ≠ 0) :
    ContinuousAt (fieldOperator A B) x := by
  have hu := B.contDiffAt_cartesianVelocity hx
  have hU := A.contDiffAt_cartesianVelocity hx
  have hDu : ContinuousAt (fderiv ℝ B.cartesianVelocity) x := hu.continuousAt_fderiv (by simp)
  have hDU : ContinuousAt (fderiv ℝ A.cartesianVelocity) x := hU.continuousAt_fderiv (by simp)
  have hP : ContDiffAt ℝ (⊤ : ℕ∞) B.cartesianPressure x := B.contDiffAt_cartesianPressure hx
  have hG : ContinuousAt (gradient B.cartesianPressure) x :=
    (InnerProductSpace.toDual ℝ (ℝ^3)).symm.continuous.continuousAt.comp
      (hP.continuousAt_fderiv (by simp))
  have hL : ContinuousAt (PDE.laplacian B.cartesianVelocity) x :=
    (hu.of_le (by simp) : ContDiffAt ℝ 2 B.cartesianVelocity x).continuousAt_coordinate_laplacian
  have hdrift : ContinuousAt (fun y ↦ B.cartesianVelocity y + fderiv ℝ B.cartesianVelocity y y) x :=
    hu.continuousAt.add (hDu.clm_apply continuousAt_id)
  have h1 : ContinuousAt (fun y ↦ PDE.advectiveDerivative A.cartesianVelocity
      B.cartesianVelocity y) x := hDu.clm_apply hU.continuousAt
  have h2 : ContinuousAt (fun y ↦ PDE.advectiveDerivative B.cartesianVelocity
      A.cartesianVelocity y) x := hDU.clm_apply hu.continuousAt
  exact ((((hdrift.const_smul (-(1 / 2) : ℝ)).add h1).add h2).sub hL).add hG

/-- `L_A φ + ∇π` has finite energy. -/
theorem memLp_two_fieldOperator (hs : 0 < B.scale) (hA : 0 < A.scale) :
    MemLp (fieldOperator A B) 2 volume := by
  have hlin := B.memLp_two_linearizedVelocityResidual A hs hA 0
  have heq : B.linearizedVelocityResidual A 0 = fun x ↦
      stationaryVelocityLinearization A.cartesianVelocity B.cartesianVelocity x := by
    funext x
    simp only [linearizedVelocityResidual, SpectralProfile.linearizedVelocityResidual, zero_smul,
      sub_zero]
  have hlin' : MemLp (fun x ↦ stationaryVelocityLinearization A.cartesianVelocity
      B.cartesianVelocity x) 2 volume := heq ▸ hlin
  have hp : MemLp (gradient B.cartesianPressure) 2 volume := by
    simpa only [SobolevSpace.domainMeasure, Measure.restrict_univ] using
      B.memLp_two_gradient_cartesianPressure hs
  exact hlin'.add hp

/-! ### Parities of the operator tables -/

private theorem operator_supports :
    (∀ j k l, B.radialTrig.coeff 0 j k l = 0) ∧ (∀ j k l, B.polarTrig.coeff 0 j k l = 0) ∧
    (∀ j k l, B.swirlTrig.coeff 0 j k l = 0) ∧ (∀ i k l, B.swirlTrig.coeff i 0 k l = 0) ∧
    (∀ i k l, (divSinβ B.radialTrig).dθ.coeff i 0 k l = 0) ∧
    (∀ i k l, (divSinβ B.polarTrig).coeff i 0 k l = 0) ∧
    (∀ i k l, (divSinβ B.swirlTrig).coeff i 0 k l = 0) ∧
    (∀ i k l, A.swirlTrig.coeff i 0 k l = 0) :=
  ⟨B.radialTrig_coeff_cos_β, B.polarTrig_coeff_cos_β, B.swirlTrig_coeff_cos_β,
    B.swirlTrig_coeff_cos_θ,
    coeff_dθ_zero_of_coeff_one
      (coeff_divSinβ_of_coeff_one fun k l ↦ B.radialTrig_coeff_sin_θ 1 k l),
    coeff_divSinβ_of_coeff_one fun k l ↦ B.polarTrig_coeff_cos_θ 1 k l,
    coeff_divSinβ_of_coeff_one fun k l ↦ B.swirlTrig_coeff_cos_θ 1 k l,
    A.swirlTrig_coeff_cos_θ⟩

/-- The velocity tables of the operator are even in `β` about `0`. -/
theorem fieldOperatorTrig_parityAtβ_zero (k : Fin 3) :
    (fieldOperatorTrig A B k).ParityAtβ 0 true := by
  obtain ⟨s0, s1, s2, t2, u0, u1, u2, v2⟩ := operator_supports B A
  have h0 := parityAtβ_false_iff.mpr B.radialTrig_isOddAtβ_zero
  have h1 := parityAtβ_false_iff.mpr B.polarTrig_isOddAtβ_zero
  have h2 := parityAtβ_false_iff.mpr B.swirlTrig_isOddAtβ_zero
  have g0 := parityAtβ_false_iff.mpr A.radialTrig_isOddAtβ_zero
  have g1 := parityAtβ_false_iff.mpr A.polarTrig_isOddAtβ_zero
  have g2 := parityAtβ_false_iff.mpr A.swirlTrig_isOddAtβ_zero
  fin_cases k <;>
    simp only [fieldOperatorTrig, drift, convection, radialLaplacian, angularLaplacian,
      swirlDivSinθ, radialDθDivSinβθ, polarDivSinβθ, swirlDivSinβθ, velocityTrig,
      SpectralProfile.CandidateCoefficients.velocityTrig, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-- The velocity tables of the operator are even in `β` about `π/2`. -/
theorem fieldOperatorTrig_parityAtβ_pi_div_two (k : Fin 3) :
    (fieldOperatorTrig A B k).ParityAtβ (Real.pi / 2) true := by
  obtain ⟨s0, s1, s2, t2, u0, u1, u2, v2⟩ := operator_supports B A
  have h0 := parityAtβ_false_iff.mpr B.radialTrig_isOddAtβ_pi_div_two
  have h1 := parityAtβ_false_iff.mpr B.polarTrig_isOddAtβ_pi_div_two
  have h2 := parityAtβ_false_iff.mpr B.swirlTrig_isOddAtβ_pi_div_two
  have g0 := parityAtβ_true_iff.mpr A.radialTrig_isEvenAtβ_pi_div_two
  have g1 := parityAtβ_true_iff.mpr A.polarTrig_isEvenAtβ_pi_div_two
  have g2 := parityAtβ_true_iff.mpr A.swirlTrig_isEvenAtβ_pi_div_two
  fin_cases k <;>
    simp only [fieldOperatorTrig, drift, convection, radialLaplacian, angularLaplacian,
      swirlDivSinθ, radialDθDivSinβθ, polarDivSinβθ, swirlDivSinβθ, velocityTrig,
      SpectralProfile.CandidateCoefficients.velocityTrig, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-- In `θ` about `0` the radial velocity table is even, the polar and swirl tables odd. -/
theorem fieldOperatorTrig_parityAtθ_zero :
    (fieldOperatorTrig A B 0).ParityAtθ 0 true ∧ (fieldOperatorTrig A B 1).ParityAtθ 0 false ∧
      (fieldOperatorTrig A B 2).ParityAtθ 0 false := by
  obtain ⟨s0, s1, s2, t2, u0, u1, u2, v2⟩ := operator_supports B A
  have h0 := parityAtθ_true_iff.mpr B.radialTrig_isEvenAtθ_zero
  have h1 := parityAtθ_false_iff.mpr B.polarTrig_isOddAtθ_zero
  have h2 := parityAtθ_false_iff.mpr B.swirlTrig_isOddAtθ_zero
  have g0 := parityAtθ_true_iff.mpr A.radialTrig_isEvenAtθ_zero
  have g1 := parityAtθ_false_iff.mpr A.polarTrig_isOddAtθ_zero
  have g2 := parityAtθ_false_iff.mpr A.swirlTrig_isOddAtθ_zero
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [fieldOperatorTrig, drift, convection, radialLaplacian, angularLaplacian,
      swirlDivSinθ, radialDθDivSinβθ, polarDivSinβθ, swirlDivSinβθ, velocityTrig,
      SpectralProfile.CandidateCoefficients.velocityTrig, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-- In `θ` about `π/2` the radial and swirl velocity tables are even, the polar table odd. -/
theorem fieldOperatorTrig_parityAtθ_pi_div_two :
    (fieldOperatorTrig A B 0).ParityAtθ (Real.pi / 2) true ∧
      (fieldOperatorTrig A B 1).ParityAtθ (Real.pi / 2) false ∧
      (fieldOperatorTrig A B 2).ParityAtθ (Real.pi / 2) true := by
  obtain ⟨s0, s1, s2, t2, u0, u1, u2, v2⟩ := operator_supports B A
  have h0 := parityAtθ_true_iff.mpr B.radialTrig_isEvenAtθ_pi_div_two
  have h1 := parityAtθ_false_iff.mpr B.polarTrig_isOddAtθ_pi_div_two
  have h2 := parityAtθ_true_iff.mpr B.swirlTrig_isEvenAtθ_pi_div_two
  have g0 := parityAtθ_true_iff.mpr A.radialTrig_isEvenAtθ_pi_div_two
  have g1 := parityAtθ_false_iff.mpr A.polarTrig_isOddAtθ_pi_div_two
  have g2 := parityAtθ_true_iff.mpr A.swirlTrig_isEvenAtθ_pi_div_two
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [fieldOperatorTrig, drift, convection, radialLaplacian, angularLaplacian,
      swirlDivSinθ, radialDθDivSinβθ, polarDivSinβθ, swirlDivSinβθ, velocityTrig,
      SpectralProfile.CandidateCoefficients.velocityTrig, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
