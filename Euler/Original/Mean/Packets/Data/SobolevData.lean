/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Mean.Packets.Forcing.OrbitForcing
public import Euler.Original.Mean.Source.TimeSobolev

/-!
# Coefficient budgets for the mean packet inverse

These data contain only bounds on the given coefficients and the fixed inverse costs. The
external radius is chosen before the forcing grade or its scalar envelope, which is restored
afterwards by homogeneity. The three amplitudes in the data are the costs of Lemma 3.2 for the
velocity, the time derivative and the pressure force.

## Main definitions

* `SobolevData`: Gevrey bounds on the coefficients and the inverse budgets.

## Main results

* `normalized_bounds`: Lemma 3.2 for the velocity, the time derivative and the pressure force.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.MeanPacketProvider

open Set EulerMeanBoundary Euler.MeanSourceFixedInverse Euler.MeanFixedSobolevGevrey
  Euler.ParameterWordGevrey Euler.TimeLpGramSobolev Euler.MeanStrongContinuousGevrey
  Euler.MeanTimeTranslation Euler.MeanTimeContinuousTranslation Euler.Gevrey
open scoped ContDiff

/-- Gevrey bounds on the source coefficients and the budgets of the Sobolev mean inverse at the
external radius `R`. Nothing here refers to a solution. -/
structure SobolevData (D : Data) (ι : Type*) [Fintype ι] (q : ℕ) (R : ℝ) where
  /-- The Gevrey radius of the coefficient bounds. -/
  Rc : ℝ
  /-- A common bound for the operator and forcing costs of the Sobolev inverse. -/
  M : ℝ
  /-- The Gevrey amplitude of the deformation gradient `F`. -/
  CF : ℝ
  /-- The Gevrey amplitude of `F_t`. -/
  CF₁ : ℝ
  /-- The Gevrey amplitude of the pressure Hessian `H`. -/
  CH : ℝ
  /-- The Gevrey amplitude of the initial velocity gradient `M(0)`. -/
  CM : ℝ
  /-- The Gevrey amplitude of the normalized forcing. -/
  Cf : ℝ
  /-- The coefficient radius is at least 1024. -/
  radius_lower : 1024 ≤ Rc
  /-- The inverse cost bound is at least one. -/
  inverse_cost_lower : 1 ≤ M
  /-- The amplitude of `F` is nonnegative. -/
  CF_nonneg : 0 ≤ CF
  /-- The amplitude of `F_t` is nonnegative. -/
  CF₁_nonneg : 0 ≤ CF₁
  /-- The amplitude of `H` is nonnegative. -/
  CH_nonneg : 0 ≤ CH
  /-- The amplitude of `M(0)` is nonnegative. -/
  CM_nonneg : 0 ≤ CM
  /-- The forcing amplitude is nonnegative. -/
  Cf_nonneg : 0 ≤ Cf
  /-- The inverse cost times the operator block amplitude is at most `M`. -/
  operator_budget :
    sobolevInverseCost (sourceFixedCoercivity D.T D.F D.F₁ D.opInv)⁻¹
      (operatorBlockAmplitude ι q D.T Rc CF CF₁ CH CM scaledBoundaryOperatorAmplitude D.L) q *
      operatorBlockAmplitude ι q D.T Rc CF CF₁ CH CM scaledBoundaryOperatorAmplitude D.L ≤ M
  /-- The inverse cost times the forcing block amplitude is at most `M`. -/
  forcing_budget :
    sobolevInverseCost (sourceFixedCoercivity D.T D.F D.F₁ D.opInv)⁻¹
      (operatorBlockAmplitude ι q D.T Rc CF CF₁ CH CM scaledBoundaryOperatorAmplitude D.L) q *
      forcingBlockAmplitude ι q D.T Rc CF CF₁ Cf ≤ M
  /-- The external radius `R` absorbs the inverse cost and the coefficient radius. -/
  radius_budget : 2*M*(sobolevCoefficientRadius ι Rc+1) ≤ R
  /-- The external radius `R` absorbs the Gram cost of the acceleration. -/
  acceleration_budget :
    2*gramBlockCost ι q D.frameLower Rc CF
      (accelerationBlockAmplitude ι q Rc CF CF₁ Cf 1)*(sobolevCoefficientRadius ι Rc+1) ≤ R
  /-- The same radius condition with the coordinate trace cost, for the continuous acceleration. -/
  continuous_acceleration_budget :
    2*gramBlockCost ι q D.frameLower Rc CF
      (accelerationBlockAmplitude ι q Rc CF CF₁ Cf (coordinateTraceCost D.T))*
      (sobolevCoefficientRadius ι Rc+1) ≤ R
  /-- Gevrey bounds on the spatial derivatives of `F`. -/
  frame_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ CF*majorant Rc 0 n
  /-- Gevrey bounds on the spatial derivatives of `F_t`. -/
  frame_derivative_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.F₁.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ CF₁*majorant Rc 0 n
  /-- Gevrey bounds on the spatial derivatives of `H`. -/
  curvature_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.H.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ CH*majorant Rc 0 n
  /-- Gevrey bounds on the spatial derivatives of `M(0)`. -/
  initial_strain_bound : ∀ n x,
    ‖iteratedFDeriv ℝ n (D.M0.field : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ CM*majorant Rc 0 n

namespace SobolevData

variable {D : Data} {ι : Type*} [Fintype ι] {q : ℕ} {R : ℝ}
  (E : SobolevData D ι q R)

/-- Velocity amplitude `3 A(C_F) c_T`, with `A` the Sobolev coefficient amplitude and `c_T` the
coordinate trace cost. -/
@[expose] def velocityAmplitude : ℝ :=
  3*sobolevCoefficientAmplitude ι q E.Rc E.CF*coordinateTraceCost D.T

/-- Time-derivative amplitude `3 (A(C_{F₁}) c_T + A(C_F))`. -/
@[expose] def derivativeAmplitude : ℝ :=
  3*(sobolevCoefficientAmplitude ι q E.Rc E.CF₁*coordinateTraceCost D.T+
    sobolevCoefficientAmplitude ι q E.Rc E.CF)

/-- Pressure-force amplitude `C_f + 3 A(C_F) + 6 A(C_{F₁}) c_T`. -/
@[expose] def pressureAmplitude : ℝ :=
  E.Cf+3*sobolevCoefficientAmplitude ι q E.Rc E.CF+
    6*sobolevCoefficientAmplitude ι q E.Rc E.CF₁*coordinateTraceCost D.T

/-- Lemma 3.2 for the mean inverse: under a forcing bound with amplitude `C_f`, the velocity, the
time derivative and the pressure force obey Gevrey bounds with two and three extra shifts. -/
theorem normalized_bounds (directions : ι → ℝ^3) (hd : ∀ i, ‖directions i‖ ≤ 1)
    {raw : Euler.PacketProfileRecursion.VectorField} (G : Forcing D raw) (d : ℕ)
    (hfb : ∀ n a, block directions q (fun b : ℝ^3 ↦ timeTranslation D.T b G.lp) n a ≤
      E.Cf*majorant R d n)
    (hfCb : ∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation D.T b G.path) n a ≤
      E.Cf*majorant R d n) :
    (∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation D.T b G.velocityPath) n a ≤
      E.velocityAmplitude*majorant R (d+2) n) ∧
    (∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation D.T b G.derivativePath) n a ≤
      E.derivativeAmplitude*majorant R (d+3) n) ∧
    (∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation D.T b G.pressureForcePath) n a ≤
      E.pressureAmplitude*majorant R (d+3) n) := by
  have ht := Euler.MeanSourceTimeSobolev.time_block_bounds directions hd q
    D.T D.T_pos.le D.ℓ D.ℓ_pos D.ℓ_le_one D.F D.F₁ D.H D.M0 D.opInv
    D.Be D.Bc D.L D.r D.Be_nonneg D.Bc_nonneg D.L_lower D.r_nonneg D.r_le_quarter
    D.exterior_lower D.core_lower D.opInv_left D.opF_time D.opInv_right
    D.K D.K_nonneg D.opInv_initial D.curvature_upper D.small G.lp G.solution G.lp_orbit
    E.Rc R E.M E.CF E.CF₁ E.CH E.CM E.Cf E.radius_lower E.CF_nonneg E.CF₁_nonneg
    E.CH_nonneg E.CM_nonneg E.Cf_nonneg E.inverse_cost_lower E.operator_budget E.forcing_budget
    E.radius_budget E.frame_bound E.frame_derivative_bound E.curvature_bound E.initial_strain_bound
    d hfb E.acceleration_budget E.continuous_acceleration_budget D.T_pos
    G.path G.lp_rep G.path_orbit hfCb
  exact ⟨ht.1, ht.2.1, ht.2.2.2⟩

end SobolevData
end Euler.MeanPacketProvider
