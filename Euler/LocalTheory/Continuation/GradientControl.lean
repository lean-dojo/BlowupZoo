/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Energy.Gradient
public import Euler.LocalTheory.Energy.Higher
import PDE.Analysis.Evolution.Core.Gronwall.Variable

/-!
# Gradient control of the `H³` energy

The order-three case of (5.2) holds in integrated form, with the continuous path `t ↦ ‖∇u(t)‖_∞` and
its time integral. The `H³` word energy has derivative at most `C ‖∇u‖_∞` times itself, so LeanPDE's
variable-coefficient Grönwall inequality `le_mul_exp_integral_of_hasDerivWithinAt_le` gives
`E₃(t) ≤ E₃(0) exp (C ∫₀ᵗ ‖∇u‖_∞)`. Hence a bound on the gradient integral bounds the `H³` norm, the
first step of the continuation argument in §6.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

section

/-! Gradient-supremum control of Euler Sobolev norms.  The
gradient norm is a constructed continuous path, its time integral
controls H³, and the checked H³-tame estimate then propagates every
higher order on the same time interval. -/

noncomputable section

namespace EulerOrdinarySobolev.Evolution

open Set MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanClassical
  EulerMeanSobolevBoundedField Euler.VolterraConvolution Euler.ContinuousTimeIntegral
open PDE.Analysis.Evolution (le_mul_exp_integral_of_hasDerivWithinAt_le)

variable {T : ℝ} {hT : 0 ≤ T}

/-- The continuous path `t ↦ ‖∇u(t)‖_∞` of an Euler evolution. -/
@[expose] def gradientNormPath (U : Evolution T hT) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ ‖finiteField (U.velocity t).derivative‖,
    (continuous_finiteField (fun t ↦ (U.velocity t).derivative)
      (continuous_jetLp_derivative U.velocity U.velocity_continuous)).norm⟩

/-- The gradient norm is nonnegative. -/
private theorem gradientNormPath_nonneg (U : Evolution T hT) (t : Icc (0 : ℝ) T) :
    0 ≤ U.gradientNormPath t := by
  change 0 ≤ ‖finiteField (U.velocity t).derivative‖
  exact norm_nonneg _

/-- The gradient norm is at most `K` exactly when the pointwise gradient is. -/
theorem gradientNormPath_le_iff (U : Evolution T hT) (t : Icc (0 : ℝ) T) (K : ℝ) :
    U.gradientNormPath t ≤ K ↔ ∀ x, ‖fderiv ℝ (U.velocity t).field x‖ ≤ K := by
  change ‖finiteField (U.velocity t).derivative‖ ≤ K ↔ _
  rw [BoundedContinuousFunction.norm_le_of_nonempty]
  simp only [finiteField_apply]
  rfl

/-- The pointwise gradient is bounded by the gradient norm. -/
theorem pointwise_gradient_le (U : Evolution T hT) (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    ‖fderiv ℝ (U.velocity t).field x‖ ≤ U.gradientNormPath t :=
  (U.gradientNormPath_le_iff t _).mp le_rfl x

/-- The gradient integral `∫₀ᵗ ‖∇u(s)‖_∞ ds`. -/
@[expose] def gradientIntegral (U : Evolution T hT) (t : Icc (0 : ℝ) T) : ℝ :=
  realIntegral T hT U.gradientNormPath t

/-- The gradient integral is nonnegative. -/
theorem gradientIntegral_nonneg (U : Evolution T hT) (t : Icc (0 : ℝ) T) :
    0 ≤ U.gradientIntegral t :=
  intervalIntegral.integral_nonneg_of_forall t.property.1
    (fun r ↦ U.gradientNormPath_nonneg (projIcc 0 T hT r))

/-- A uniform gradient bound `K` gives `∫₀ᵗ ‖∇u‖_∞ ≤ K t`. -/
theorem gradientIntegral_le_const (U : Evolution T hT) (K : ℝ)
    (hK : ∀ t x, ‖fderiv ℝ (U.velocity t).field x‖ ≤ K) (t : Icc (0 : ℝ) T) :
    U.gradientIntegral t ≤ K * (t : ℝ) := by
  have hc := extendPath_continuous T hT U.gradientNormPath
  calc
    _ ≤ ∫ _r in (0 : ℝ)..(t : ℝ), K :=
      intervalIntegral.integral_mono_on t.property.1 (hc.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) (fun r _ ↦
          (U.gradientNormPath_le_iff (projIcc 0 T hT r) K).mpr (hK _))
    _ = _ := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- The order-three energy inequality `E₃' ≤ C K E₃` when `‖∇u(t)‖_∞ ≤ K`. -/
private theorem integerEnergyDerivative_gradient (U : Evolution T hT) (K : ℝ)
    (t : Icc (0 : ℝ) T) (hK : ∀ x, ‖fderiv ℝ (U.velocity t).field x‖ ≤ K) :
    U.integerEnergyDerivative 3 t ≤ gradientEnergyConstant * K * U.integerEnergyPath 3 t := by
  rw [integerEnergyDerivative, derivative_eq_eulerRhs]
  apply h3_energy_gradient _ _ K hK _ (U.solenoidal t) (U.gradient t)
  exact solenoidal_representative_divergence _ (U.solenoidal t) _ (U.velocity t).smooth
    (U.velocity t).toLp_ae

/-- The integrated energy inequality `E₃(t) ≤ E₃(0) exp (C ∫₀ᵗ ‖∇u‖_∞)`. -/
theorem h3_energy_gradientIntegral (U : Evolution T hT) (t : Icc (0 : ℝ) T) :
    wordEnergy 3 (U.velocity t) ≤ wordEnergy 3 (U.velocity ⟨0, le_rfl, hT⟩) *
      Real.exp (gradientEnergyConstant * U.gradientIntegral t) := by
  have hd (r : ℝ) (hr : r ∈ Ico 0 T) :
      HasDerivWithinAt (extendPath T hT (U.integerEnergyPath 3))
        (U.integerEnergyDerivative 3 (projIcc 0 T hT r)) (Icc 0 T) r := by
    have h := U.integerEnergy_hasDerivWithinAt 3 ⟨r, hr.1, hr.2.le⟩
    simpa only [projIcc_of_mem hT (show r ∈ Icc 0 T from ⟨hr.1, hr.2.le⟩)] using h
  have hb (r : ℝ) (_hr : r ∈ Ico 0 T) :
      U.integerEnergyDerivative 3 (projIcc 0 T hT r) ≤
        gradientEnergyConstant * extendPath T hT U.gradientNormPath r *
          extendPath T hT (U.integerEnergyPath 3) r :=
    U.integerEnergyDerivative_gradient _ _ (U.pointwise_gradient_le _)
  have h := le_mul_exp_integral_of_hasDerivWithinAt_le
    (k := fun r ↦ gradientEnergyConstant * extendPath T hT U.gradientNormPath r) hT
    (extendPath_continuous T hT _).continuousOn
    (continuous_const.mul (extendPath_continuous T hT _)).continuousOn hd hb t t.property
  simpa only [extendPath, projIcc_of_mem hT t.property,
    projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩), integerEnergyPath,
    ContinuousMap.coe_mk, gradientIntegral, realIntegral, intervalIntegral.integral_const_mul]
    using h

/-- The `H³` word bound `√(E₃(0) e^{C G})` for gradient integral at most `G`. -/
@[expose] def gradientH3Bound (U : Evolution T hT) (G : ℝ) : ℝ :=
  Real.sqrt (wordEnergy 3 (U.velocity ⟨0, le_rfl, hT⟩) * Real.exp (gradientEnergyConstant * G))

/-- A gradient integral bound `G` gives the word bound `gradientH3Bound G` at every time. -/
private theorem wordBound_of_gradientIntegral (U : Evolution T hT) (G : ℝ)
    (hG : ∀ t, U.gradientIntegral t ≤ G) (t : Icc (0 : ℝ) T) :
    WordBound 3 (U.gradientH3Bound G) (U.velocity t) := by
  intro n hn w
  apply (wordBound_sqrt_energy 3 (U.velocity t) n hn w).trans
  apply Real.sqrt_le_sqrt
  exact (U.h3_energy_gradientIntegral t).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hG t) gradientEnergyConstant_nonneg))
      (wordEnergy_nonneg _ _))

/-- A gradient integral bound `G` bounds the `H³` tensor norm at every time. -/
theorem h3_tensorNorm_of_gradientIntegral (U : Evolution T hT) (G : ℝ)
    (hG : ∀ t, U.gradientIntegral t ≤ G) (t : Icc (0 : ℝ) T) :
    tensorNorm 3 (U.velocity t) ≤ wordCount 3 * U.gradientH3Bound G :=
  tensorNorm_le_wordCount _ 3 _ (U.wordBound_of_gradientIntegral G hG t)

end EulerOrdinarySobolev.Evolution

end

end
