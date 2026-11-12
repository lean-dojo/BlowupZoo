/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Grades.MajorantShift

public import Euler.Transverse.Packets.Pressure.Gradient.Basic
import Euler.Packets.Cylinder.Gradient.Weight
import Euler.Transverse.Source.Cylinder.Pressure.Weight
public import Euler.Transverse.Packets.Forward.Budget
import Euler.Transverse.Packets.Budgets.Amplitude
public import Euler.Transverse.Packets.Budgets.Normal
import Euler.Transverse.Packets.Corrector.Bounds
import CAS.CEGA

/-!
# Forward bounds for all packet outputs

When `t0 = 0`, the forward solution of (3.30) divided by the profile `g` is bounded at the budget
radius, linearly in the amplitudes of the forcing and the initial data. The bounds cover the
velocity `A`, its time derivative, the pressure `π`, its gradient, and the curl correction `C_A`
with its time derivative. At most two shifts are spent.

## Main definitions

* `Euler.TransversePacketForward.Budget.pressureAmplitude`,
  `Euler.TransversePacketForward.Budget.correctorAmplitude`,
  `Euler.TransversePacketForward.Budget.correctorTimeAmplitude`: the output amplitudes.

## Main results

* `Euler.TransversePacketForward.Budget.velocity_bound`,
  `Euler.TransversePacketForward.Budget.derivative_bound`: bounds for `A` and `A_t`.
* `Euler.TransversePacketForward.Budget.pressure_bound`,
  `Euler.TransversePacketForward.Budget.pressure_gradient_bound`: bounds for `π` and its gradient.
* `Euler.TransversePacketForward.Budget.corrector_bound`,
  `Euler.TransversePacketForward.Budget.corrector_time_bound`: bounds for `C_A` and its time
  derivative.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

/-! ## The pressure gradient from the normalized forcing and velocity -/

namespace Euler.TransversePacketProvider.Forcing

open Set Euler.LiftedGradientSpace Euler.PacketProfileRecursion Euler.PacketCylinderField
  Euler.LpCylinderPaths Euler.LpCylinderTranslation Euler.CylinderSobolev Euler.ParameterWordGevrey
  Euler.Gevrey Euler.ContinuousTimeWeight Euler.SourceNormalResidualBounds Euler.CylinderPotential

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

/-- The normalized pressure path is the pressure operator applied to the normalized forcing and
velocity. -/
private theorem pressurePath_normalized_eq_source (g : C(Icc (0 : ℝ) D.T, ℝ)) (hg : ∀ t, 0 < g t) :
    normalize g hg (G.pressurePath I) =
      sourcePressure P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
        (normalize g hg (includePath P D.support D.support_measurable G.path))
        (normalize g hg (includePath P D.support D.support_measurable (G.velocityPath I))) :=
  (sourcePressure_weight P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    (reciprocal g hg) (includePath P D.support D.support_measurable G.path)
    (includePath P D.support D.support_measurable (G.velocityPath I))).symm

/-- Block bound for the pressure gradient divided by the profile `g`, from a bound on the
pressure. -/
private theorem scalarGradientField_normalized_bound (g : C(Icc (0 : ℝ) D.T, ℝ)) (hg : ∀ t, 0 < g t)
    (q : ℕ) (R A : ℝ) (d : ℕ)
    (hb : ∀ n, block standardDirection q
      (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg (G.pressurePath I))) n 0 ≤
        A*majorant R d n) (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg (G.scalarGradientField I).path)) n
      0 ≤
        (3*A)*majorant R (d+1) n :=
  scalarGradientPath_normalized_majorant (G.pressurePath I)
      (G.pressurePath_orbit I) g hg q R A d hb n

end Euler.TransversePacketProvider.Forcing

/-!
## Amplitude-linear forward estimates

The forward solution has estimates linear in the amplitudes at one radius, for arbitrary
admissible initial data and forcing.
-/

namespace Euler.TransversePacketForward.Budget

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.TransversePacketProvider Euler.PacketProfileRecursion
  Euler.ParameterWordGevrey Euler.Gevrey Euler.ContinuousTimeWeight
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {ι : Type*} [Fintype ι] {q : ℕ} (L : Budget D ι q)
  {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)
  (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1)
  (A : ℝ) (hA : 0 ≤ A) (d : ℕ)
  (hforce : ∀ n, block directions q (fun a ↦ pathTranslate P a
    (normalize L.g L.positive (HistoryData.forcingPath G))) n 0 ≤ A * majorant L.R d n)
  (hinitial : ∀ n, block directions q (fun a ↦ translate P a (I.value : CylinderL2 P U)) n 0 ≤
    A * majorant L.R d n)

include hdir hA hforce hinitial

/-- Block bound for the velocity, normalized by the time profile, at the budget radius. -/
theorem velocity_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (G.fullVelocityPath I))) n 0 ≤
        (L.velocityCost*A)*majorant L.R (d+1) n :=
  pair_amplitude_bound (fun {r} H Y ↦ (H : Forcing P D r).fullVelocityPath Y)
    (fun H Y ↦ H.velocityPath_orbit Y)
    (fun H J Y Z a he hi ↦ by
      change includePath P D.support D.support_measurable (J.velocityPath Z) =
        a • includePath P D.support D.support_measurable (H.velocityPath Y)
      rw [H.velocityPath_eq_smul J Y Z a he hi,map_smul])
    L.g L.positive directions q L.R L.velocityCost d (d+1)
    (fun H Y hf hi ↦ L.velocity_unit_bound H Y directions hdir d hf hi)
    G I A hA hforce hinitial n

/-- Block bound for the time derivative, normalized by the time profile, at the budget radius. -/
theorem derivative_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (G.fullDerivativePath I))) n 0 ≤
        (L.derivativeCost*A)*majorant L.R (d+1) n :=
  pair_amplitude_bound (fun {r} H Y ↦ (H : Forcing P D r).fullDerivativePath Y)
    (fun H Y ↦ H.derivativePath_orbit Y)
    (fun H J Y Z a he hi ↦ by
      change includePath P D.support D.support_measurable (J.derivativePath Z) =
        a • includePath P D.support D.support_measurable (H.derivativePath Y)
      rw [H.derivativePath_eq_smul J Y Z a he hi,map_smul])
    L.g L.positive directions q L.R L.derivativeCost d (d+1)
    (fun H Y hf hi ↦ L.derivative_unit_bound H Y directions hdir d hf hi)
    G I A hA hforce hinitial n

/-- Block bound for the velocity, normalized by the time profile, with the common cost. -/
theorem velocity_common_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (G.fullVelocityPath I))) n 0 ≤
        (L.commonCost*A)*majorant L.R (d+1) n :=
  (L.velocity_bound G I directions hdir A hA d hforce hinitial n).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right L.velocityCost_le_common hA)
      (majorant_nonneg L.R (zero_le_one.trans L.radius_one) (d+1) n))

/-- Block bound for the time derivative, normalized by the time profile, with the common cost. -/
theorem derivative_common_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (G.fullDerivativePath I))) n 0 ≤
        (L.commonCost*A)*majorant L.R (d+1) n :=
  (L.derivative_bound G I directions hdir A hA d hforce hinitial n).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right L.derivativeCost_le_common hA)
      (majorant_nonneg L.R (zero_le_one.trans L.radius_one) (d+1) n))

end Euler.TransversePacketForward.Budget

/-!
## Pressure and corrector bounds

The input radius is kept, both data amplitudes stay outside the solve, and at most two
shifts are spent. Normalization uses the positive time profile without differentiating it.
-/

namespace Euler.TransversePacketForward.Budget

open Set Euler.TransversePacketProvider Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.PacketProfileRecursion Euler.ParameterWordGevrey Euler.Gevrey
  Euler.ContinuousTimeWeight Euler.CylinderSobolev Euler.SourceNormalResidualBounds
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {q : ℕ} (L : Budget D (Fin 4) q)
  (N : Euler.TransversePacketJoin.NormalBudget D q L.R)

/-- The amplitude of the forward pressure `π`. -/
@[expose] def pressureAmplitude : ℝ := P*pressureCost (Fin 4) q N.Ri N.C N.C 1 L.commonCost
/-- The amplitude of the curl correction `C_A`. -/
@[expose] def correctorAmplitude : ℝ := 27*N.blockAmplitude^2*(P*L.commonCost)
/-- The amplitude of the time derivative of `C_A`. -/
@[expose] def correctorTimeAmplitude : ℝ := 108*N.blockAmplitude^2*(P*L.commonCost)

variable {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)
  (A : ℝ) (hA : 0 ≤ A) (d : ℕ)
  (hforce : ∀ n, block standardDirection q (fun a ↦ pathTranslate P a
    (normalize L.g L.positive (HistoryData.forcingPath G))) n 0 ≤ A * majorant L.R d n)
  (hinitial : ∀ n, block standardDirection q
    (fun a ↦ translate P a (I.value : CylinderL2 P U)) n 0 ≤ A * majorant L.R d n)

include hA hforce hinitial

/-- Block bound for the pressure, normalized by the time profile, at the budget radius. -/
theorem pressure_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (G.pressurePath I))) n 0 ≤
        (L.pressureAmplitude (P := P) N*A)*majorant L.R (d+1) n := by
  have hf (j : ℕ) : block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (HistoryData.forcingPath G))) j 0 ≤ A*majorant L.R (d+1) j :=
    (hforce j).trans (mul_le_mul_of_nonneg_left
      (majorant_mono_shift L.R L.radius_one d (d+1) j (by omega)) hA)
  rw [G.pressurePath_normalized_eq_source I L.g L.positive]
  have h := sourcePressure_block_bound P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    _ _ standardDirection standardDirection_norm_le q
    (Euler.CylinderPotential.weighted_orbit P (reciprocal L.g L.positive) _ G.path_orbit)
    (Euler.CylinderPotential.weighted_orbit P (reciprocal L.g L.positive) _
        (G.velocityPath_orbit I))
    N.Rc N.C N.C N.Ri L.R A (L.commonCost*A) N.Rc_nonneg N.C_nonneg N.C_nonneg hA
    (mul_nonneg L.commonCost_nonneg hA) N.inverse_radius N.pressure_radius
    N.normal_bound N.strain_bound (d+1) hf
    (L.velocity_common_bound G I standardDirection standardDirection_norm_le A hA d hforce hinitial)
        n
  exact h.trans_eq (by unfold pressureAmplitude pressureCost; ring)

/-- Block bound for the pressure gradient, normalized by the time profile, at the budget radius. -/
theorem pressure_gradient_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (G.scalarGradientField I).path)) n 0 ≤
        (3*L.pressureAmplitude (P := P) N*A)*majorant L.R (d+2) n := by
  have h := G.scalarGradientField_normalized_bound I L.g L.positive q L.R
    (L.pressureAmplitude (P := P) N*A) (d+1) (L.pressure_bound N G I A hA d hforce hinitial) n
  simpa only [show d+1+1=d+2 by omega,mul_assoc] using h

/-- Block bound for the curl corrector `C_A`, normalized by the time profile, at the budget
radius. -/
theorem corrector_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (G.correctorPath I))) n 0 ≤
        (L.correctorAmplitude (P := P) N*A)*majorant L.R (d+2) n := by
  have hc := N.coefficient_bounds
  have h := D.correctorPath_normalized_bound (G.fullVelocityPath I)
    (G.velocityPath_orbit I) L.g L.positive
    q N.coefficientRadius N.coefficientAmplitude L.R (L.commonCost*A)
    hc.1 hc.2.1 (mul_nonneg L.commonCost_nonneg hA) N.radius (d+1)
    (L.velocity_common_bound G I standardDirection standardDirection_norm_le A hA d hforce hinitial)
    (fun j a ↦ (hc.2.2 j a).2.2.1) (fun j a ↦ (hc.2.2 j a).1) n
  rw [show d+1+1=d+2 by omega] at h
  exact h.trans_eq
      (by unfold correctorAmplitude Euler.TransversePacketJoin.NormalBudget.blockAmplitude; ring)

/-- Block bound for the time derivative of `C_A`, normalized by the time profile, at the budget
radius. -/
theorem corrector_time_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (G.correctorTimePath I))) n 0 ≤
        (L.correctorTimeAmplitude (P := P) N*A)*majorant L.R (d+2) n := by
  have hc := N.coefficient_bounds
  have h := D.correctorTimePath_normalized_bound (G.fullVelocityPath I) (G.fullDerivativePath I)
    (G.velocityPath_orbit I) (G.derivativePath_orbit I) L.g L.positive
    q N.coefficientRadius N.coefficientAmplitude L.R (L.commonCost*A)
    hc.1 hc.2.1 (mul_nonneg L.commonCost_nonneg hA) N.radius (d+1)
    (L.velocity_common_bound G I standardDirection standardDirection_norm_le A hA d hforce hinitial)
    (L.derivative_common_bound G I standardDirection standardDirection_norm_le A
          hA d hforce hinitial)
    (fun j a ↦ (hc.2.2 j a).2.2.1) (fun j a ↦ (hc.2.2 j a).2.2.2)
    (fun j a ↦ (hc.2.2 j a).1) (fun j a ↦ (hc.2.2 j a).2.1) n
  rw [show d+1+1=d+2 by omega] at h
  exact h.trans_eq (by cas)

end Euler.TransversePacketForward.Budget
