/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Transverse.Forward.CoefficientGevrey

public import Euler.Transverse.Packets.Forward.Bounds
public import Euler.Transverse.Packets.Corrector.Basic

/-!
# Budgets for the forward problem from time zero

When `t0 = 0` the transverse inverse is the forward equation (3.30) alone, with `a(0) = 0` or
prescribed initial coordinates. One fixed radius controls unit forcing and unit initial
coordinates. There is no history interval and no terminal variational problem.

## Main definitions

* `Budget`: the forward radius budget.
* `Budget.velocityCost`, `Budget.derivativeCost`, `Budget.commonCost`: the amplitude costs of
  the velocity, its time derivative and their sum.
* `Budget.enlargeRadius`: the same budget with a larger radius.

## Main results

* `Budget.velocity_unit_bound`, `Budget.derivative_unit_bound`: block bounds for unit forcing and
  initial amplitude.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransversePacketForward

open Set ContinuousLinearMap Euler.TransversePacketProvider Euler.LiftedGradientSpace Euler.Gevrey
  Euler.ParameterWordGevrey Euler.SourceCylinderForwardSobolev Euler.SourceForwardCoefficient
  Euler.LinearFundamentalExistence Euler.SourceCylinderTimeBounds Euler.LinearDuhamel
  Euler.TimeLpGramGevrey Euler.LpCylinderTranslation Euler.LpCylinderPaths
  Euler.ContinuousTimeWeight Euler.PacketProfileRecursion
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (ℝ^3 →ᵇ U →L[ℝ] U) := inferInstance

/-- A radius budget for the forward problem: a positive profile with `g(0) = 1`, the radius
guards, and the coefficient and propagator bounds of §3.2 (i) and (iii). -/
structure Budget (D : Data U) (ι : Type*) [Fintype ι] (q : ℕ) extends SourceBudget D where
  /-- The propagator profile `g` of §3.2 (iii). -/
  g : C(Icc (0 : ℝ) D.T,ℝ)
  /-- The forward propagator profile g is positive at every time in [0,T]. -/
  positive : ∀ t, 0 < g t
  /-- The forward propagator profile equals one at time zero. -/
  initial_one : g ⟨0,le_rfl,D.T_pos.le⟩ = 1
  /-- The constant in the propagator bound `C g(t) / g(s)`. -/
  C : ℝ
  /-- The radius of the forward inverse. -/
  Ri : ℝ
  /-- The budget radius. -/
  R : ℝ
  /-- The forward propagator amplitude C is nonnegative. -/
  C_nonneg : 0 ≤ C
  /-- The Gram-inverse cost 2*gramCost(frameLower,C₀,1)*(Rc+1) fits Ri. -/
  forward_inverse : 2*gramCost D.frameLower C₀ 1*(Rc+1) ≤ Ri
  /-- The forward budget radius R is at least one. -/
  radius_one : 1 ≤ R
  /-- The frame Sobolev coefficient radius fits R. -/
  frame_radius : sobolevCoefficientRadius ι Rc ≤ R
  /-- The forcing Sobolev coefficient radius derived from 4Ri fits R. -/
  forcing_radius : sobolevCoefficientRadius ι (4*Ri) ≤ R
  /-- Twice the forward Sobolev cost with unit trace input, forcing and coefficient-radius
  losses fits R. -/
  forward_radius :
    2*forwardSobolevCost ι q D.T C 1 (forcingCost ι q Ri C₀*1)
      (18*Ri*C₀*C₁) (4*Ri)*(sobolevCoefficientRadius ι (4*Ri)+1) ≤ R
  /-- For 0 ≤ s ≤ t ≤ T and ‖x‖ ≤ 1/2, the forward/backward propagator composition has norm at
  most C*g(t)/g(s). -/
  propagator : ∀ t s : Icc (0 : ℝ) D.T, s ≤ t → ∀ x : ℝ^3, ‖x‖ ≤ (1/2 : ℝ) →
    ‖((fundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) D.T D.T_pos.le
        (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos
                D.frame_lower)).forward t x).comp
      ((fundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) D.T D.T_pos.le
        (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos
                D.frame_lower)).backward s x)‖ ≤
      C*g t/g s

namespace Budget

variable {D : Data U} {ι : Type*} [Fintype ι] {q : ℕ} (L : Budget D ι q)

/-- The amplitude cost of the forward velocity. -/
@[expose] def velocityCost : ℝ := 3*sobolevCoefficientAmplitude ι q L.Rc L.C₀
/-- The amplitude cost of the time derivative of the forward velocity. -/
@[expose] def derivativeCost : ℝ := physicalCost ι q L.Ri L.C₀ L.C₁ 1 1
/-- The sum of the velocity and derivative costs. -/
@[expose] def commonCost : ℝ := L.velocityCost+L.derivativeCost

/-- Replace the budget radius by a larger one. -/
@[expose] def enlargeRadius (R' : ℝ) (hR : L.R ≤ R') : Budget D ι q :=
  { L with
    R := R'
    radius_one := L.radius_one.trans hR
    frame_radius := L.frame_radius.trans hR
    forcing_radius := L.forcing_radius.trans hR
    forward_radius := L.forward_radius.trans hR }

/-- The velocity cost is nonnegative. -/
private theorem velocityCost_nonneg : 0 ≤ L.velocityCost :=
  mul_nonneg (by norm_num)
    (sobolevCoefficientAmplitude_nonneg q L.Rc L.C₀ L.Rc_nonneg L.C₀_nonneg)

/-- The derivative cost is nonnegative. -/
private theorem derivativeCost_nonneg : 0 ≤ L.derivativeCost := by
  have hi := (Euler.TransverseForwardCoefficientGevrey.inverseRadius_bounds
    D.frameLower L.C₀ L.Rc L.Ri D.frameLower_pos L.Rc_nonneg L.forward_inverse).1
  have h0 := L.C₀_nonneg
  have h1 := L.C₁_nonneg
  have hb0 := sobolevCoefficientAmplitude_nonneg (ι := ι) q (4*L.Ri) L.C₀ (by positivity) h0
  have hb1 := sobolevCoefficientAmplitude_nonneg (ι := ι) q (4*L.Ri) L.C₁ (by positivity) h1
  have hbb := sobolevCoefficientAmplitude_nonneg (ι := ι) q (4*L.Ri) (18*L.Ri*L.C₀*L.C₁)
    (by positivity) (by positivity)
  have hbf := sobolevCoefficientAmplitude_nonneg (ι := ι) q (4*L.Ri) (3*L.Ri*L.C₀)
    (by positivity) (by positivity)
  unfold derivativeCost physicalCost coordinateCost
  positivity

/-- The common cost is nonnegative. -/
theorem commonCost_nonneg : 0 ≤ L.commonCost :=
    add_nonneg L.velocityCost_nonneg L.derivativeCost_nonneg
/-- The velocity cost is at most the common cost. -/
theorem velocityCost_le_common : L.velocityCost ≤ L.commonCost :=
    le_add_of_nonneg_right L.derivativeCost_nonneg
/-- The derivative cost is at most the common cost. -/
theorem derivativeCost_le_common : L.derivativeCost ≤ L.commonCost :=
    le_add_of_nonneg_left L.velocityCost_nonneg

variable {P : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)
  (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1) (d : ℕ)
  (hforce : ∀ n, block directions q (fun a ↦ pathTranslate P a
    (normalize L.g L.positive (includePath P D.support D.support_measurable G.path))) n 0 ≤
        majorant L.R d n)
  (hinitial : ∀ n, block directions q (fun a ↦ translate P a (I.value : CylinderL2 P U)) n 0 ≤
        majorant L.R d n)

include hdir hforce hinitial

/-- Block bound for the velocity with unit forcing amplitude. -/
theorem velocity_unit_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (G.fullVelocityPath I))) n 0 ≤ L.velocityCost *
        majorant L.R (d + 1) n :=
  G.source_velocity_normalized_bound I L.g L.positive directions hdir q
    L.neighborhood L.neighborhood_measurable L.neighborhood_open L.support_subset
        L.neighborhood_halfball
    L.initial_one L.C 1 1 L.Rc L.C₀ L.C₁ L.Ri L.R L.C_nonneg zero_le_one zero_le_one
    L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg L.forward_inverse L.frame_bound L.frameDerivative_bound
    L.forcing_radius L.forward_radius L.propagator d
    (fun j ↦ by simpa only [one_mul] using hforce j)
    (fun j ↦ by simpa only [one_mul] using hinitial j) L.frame_radius n

/-- Block bound for the time derivative with unit forcing amplitude. -/
theorem derivative_unit_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (G.fullDerivativePath I))) n 0 ≤ L.derivativeCost *
        majorant L.R (d + 1) n :=
  G.source_derivative_normalized_bound I L.g L.positive directions hdir q
    L.neighborhood L.neighborhood_measurable L.neighborhood_open L.support_subset
        L.neighborhood_halfball
    L.initial_one L.C 1 1 L.Rc L.C₀ L.C₁ L.Ri L.R L.C_nonneg zero_le_one zero_le_one
    L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg L.forward_inverse L.frame_bound L.frameDerivative_bound
    L.forcing_radius L.forward_radius L.propagator d
    (fun j ↦ by simpa only [one_mul] using hforce j)
    (fun j ↦ by simpa only [one_mul] using hinitial j) L.radius_one n

end Budget
end Euler.TransversePacketForward
