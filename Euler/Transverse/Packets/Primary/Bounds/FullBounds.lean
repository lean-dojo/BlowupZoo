/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.Sobolev.Algebra.Scaling
import Euler.Transverse.Forward.CoefficientGevrey

public import Euler.Transverse.Packets.Primary.Bounds.UnitBounds
import Euler.Packets.Initial.Amplitude
public import Euler.Transverse.Packets.Primary.Fields.Corrector
public import Euler.Transverse.Packets.Budgets.Normal
import Euler.Transverse.Source.Cylinder.Pressure.Weight
public import Euler.Packets.Cylinder.Gradient.Weight
import Euler.Transverse.Packets.Corrector.Bounds
import CAS.CEGA

/-!
# Bounds for the primary solution

The primary `A/g` and `A_t/g` stay at one fixed Sobolev radius. The constants and guards depend
only on the source coefficients, the history length and the propagator bound of §3.2 (iii).
Arbitrary terminal amplitude follows from homogeneity of the constructed solution. The same
radius controls the pressure, its gradient and the curl corrector with its time derivative.

## Main definitions

* `Euler.TransversePacketPrimary.Budget.commonCost`: the sum of the velocity and derivative costs.
* `Euler.TransversePacketPrimary.Budget.pressureAmplitude`,
  `Euler.TransversePacketPrimary.Budget.correctorAmplitude`,
  `Euler.TransversePacketPrimary.Budget.correctorTimeAmplitude`: the output amplitudes.

## Main results

* `Euler.TransversePacketPrimary.Budget.velocity_bound`,
  `Euler.TransversePacketPrimary.Budget.derivative_bound`: bounds for `A/g` and `A_t/g`.
* `Euler.TransversePacketPrimary.Budget.pressure_bound`,
  `Euler.TransversePacketPrimary.Budget.pressure_gradient_bound`: bounds for `π` and `dπ`.
* `Euler.TransversePacketPrimary.Budget.corrector_bound`,
  `Euler.TransversePacketPrimary.Budget.corrector_time_bound`: bounds for `C_A` and `C_{A,t}`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.TransversePacketPrimary.Budget

open Set Euler.LiftedGradientSpace Euler.LpCylinderTranslation Euler.TransversePacketProvider
  Euler.ParameterWordGevrey Euler.Gevrey Euler.ContinuousTimeWeight
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {ι : Type*} [Fintype ι] {q : ℕ}
  {L : Euler.TransversePacketJoin.Budget D τ hτ hτT ι q}
  (H : Budget L) (Y : InitialData P D)
  (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1)
  (A : ℝ) (hA : 0 ≤ A) (d : ℕ)
  (hYb : ∀ n, block directions q (fun a ↦ translate P a (Y.value : CylinderL2 P U)) n 0 ≤
    A * majorant L.R d n)

include hdir hA hYb

/-- Block bound for the velocity, normalized by the time profile, at the budget radius. -/
theorem velocity_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (velocityPath τ hτ hτT B Y))) n 0 ≤
        (H.velocityCost*A)*majorant L.R (d+3) n :=
  initial_amplitude_bound (fun Z ↦ velocityPath τ hτ hτT B Z)
    (velocityPath_orbit τ hτ hτT B) (velocityPath_eq_smul τ hτ hτT B)
    L.fullProfile L.fullProfile_pos directions q L.R H.velocityCost d (d+3)
    (fun Z hb ↦ H.velocity_unit_bound Z directions hdir d hb) Y A hA hYb n

omit hA in
/-- Block bound for the time derivative, normalized by the time profile, at the budget radius. -/
theorem derivative_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (derivativePath τ hτ hτT B Y))) n 0 ≤
        (H.derivativeCost*A)*majorant L.R (d+3) n := by
  -- `A ≥ 0`: it bounds a nonnegative block against a positive majorant.
  have hR : 0 < L.R := zero_lt_one.trans_le L.radius_bounds.1
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((block_nonneg _ _ _ _ _).trans (hYb 0))
    (by unfold majorant; positivity)
  exact initial_amplitude_bound (fun Z ↦ derivativePath τ hτ hτT B Z)
    (derivativePath_orbit τ hτ hτT B) (derivativePath_eq_smul τ hτ hτT B)
    L.fullProfile L.fullProfile_pos directions q L.R H.derivativeCost d (d+3)
    (fun Z hb ↦ H.derivative_unit_bound Z directions hdir d hb) Y A hA hYb n

end Euler.TransversePacketPrimary.Budget

/-! ## Pressure and corrector bounds -/

namespace Euler.TransversePacketPrimary.Budget

open Set ContinuousLinearMap Euler.TransversePacketProvider Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.ParameterWordGevrey Euler.Gevrey Euler.ContinuousTimeWeight
  Euler.CylinderSobolev Euler.SourceNormalResidualBounds Euler.SourceCylinderTimeBounds
  Euler.CylinderDirichlet.Coefficients Euler.TransverseForwardCoefficientGevrey
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {q : ℕ}
  {L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) q}
  (H : Budget L) (N : Euler.TransversePacketJoin.NormalBudget D q L.R)

/-- The derivative cost is nonnegative. -/
private theorem derivativeCost_nonneg : 0 ≤ H.derivativeCost := by
  have hi := (inverseRadius_bounds (D.tail τ hτ.le hτT).frameLower L.C₀ L.Rc L.Ri
    (D.tail τ hτ.le hτT).frameLower_pos L.Rc_nonneg L.forward_inverse).1
  have h0 := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q L.Rc L.C₀ L.Rc_nonneg L.C₀_nonneg
  have h1 := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q L.Rc L.C₁ L.Rc_nonneg L.C₁_nonneg
  have hb0 :=
      sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q (4 * L.Ri) L.C₀ (by positivity) L.C₀_nonneg
  have hb1 :=
      sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q (4 * L.Ri) L.C₁ (by positivity) L.C₁_nonneg
  have hc0 := L.C₀_nonneg
  have hc1 := L.C₁_nonneg
  have hbb := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q (4*L.Ri) (18*L.Ri*L.C₀*L.C₁)
    (by positivity) (by positivity)
  have hbf := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q (4*L.Ri) (3*L.Ri*L.C₀)
    (by positivity) (by positivity)
  have ht := Euler.FixedEvolutionSobolev.traceCost_nonneg τ hτ.le
  unfold derivativeCost physicalCost coordinateCost
  change 0 ≤ 3*sobolevCoefficientAmplitude (Fin 4) q L.Rc L.C₁*
      (τ⁻¹+Euler.FixedEvolutionSobolev.traceCost τ)+
    3*sobolevCoefficientAmplitude (Fin 4) q L.Rc L.C₀+
      (3*sobolevCoefficientAmplitude (Fin 4) q (4*L.Ri) L.C₁*1+
        3*sobolevCoefficientAmplitude (Fin 4) q (4*L.Ri) L.C₀*
          (3*sobolevCoefficientAmplitude (Fin 4) q (4*L.Ri) (18*L.Ri*L.C₀*L.C₁)*1+
            3*sobolevCoefficientAmplitude (Fin 4) q (4*L.Ri) (3*L.Ri*L.C₀)*0))
  positivity

/-- The common cost, the sum of the velocity and derivative costs. -/
@[expose] def commonCost : ℝ := H.velocityCost+H.derivativeCost
/-- The amplitude of the pressure bound. -/
@[expose] def pressureAmplitude : ℝ := P*pressureCost (Fin 4) q N.Ri N.C N.C 0 H.commonCost
/-- The amplitude of the corrector bound. -/
@[expose] def correctorAmplitude : ℝ := 27*N.blockAmplitude^2*(P*H.commonCost)
/-- The amplitude of the bound on the time derivative of the corrector. -/
@[expose] def correctorTimeAmplitude : ℝ := 108*N.blockAmplitude^2*(P*H.commonCost)

/-- The common cost is nonnegative. -/
theorem commonCost_nonneg : 0 ≤ H.commonCost :=
    add_nonneg H.velocityCost_nonneg H.derivativeCost_nonneg
/-- The velocity cost is at most the common cost. -/
private theorem velocityCost_le_common : H.velocityCost ≤ H.commonCost :=
    le_add_of_nonneg_right H.derivativeCost_nonneg
/-- The derivative cost is at most the common cost. -/
private theorem derivativeCost_le_common : H.derivativeCost ≤ H.commonCost :=
    le_add_of_nonneg_left H.velocityCost_nonneg

/-- The pressure amplitude is nonnegative. -/
theorem pressureAmplitude_nonneg : 0 ≤ H.pressureAmplitude (P := P) N := by
  have hRi := N.Ri_nonneg
  have hC := N.C_nonneg
  have hH := H.commonCost_nonneg
  have hP := (Fact.out : 0 < P).le
  have hm := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q (4*N.Ri) (3*N.Ri*N.C)
    (by positivity) (by positivity)
  have hM := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q (4*N.Ri) N.C (by positivity) hC
  unfold pressureAmplitude pressureCost
  positivity

/-- The corrector amplitude is nonnegative. -/
theorem correctorAmplitude_nonneg : 0 ≤ H.correctorAmplitude (P := P) N := by
  have hH := H.commonCost_nonneg
  have hP := (Fact.out : 0 < P).le
  unfold correctorAmplitude
  positivity

/-- The corrector time amplitude is nonnegative. -/
theorem correctorTimeAmplitude_nonneg : 0 ≤ H.correctorTimeAmplitude (P := P) N := by
  have hH := H.commonCost_nonneg
  have hP := (Fact.out : 0 < P).le
  unfold correctorTimeAmplitude
  positivity

variable (Y : InitialData P D) (A : ℝ) (hA : 0 ≤ A) (d : ℕ)
  (hYb : ∀ n, block standardDirection q (fun a ↦ translate P a (Y.value : CylinderL2 P U)) n 0 ≤
    A * majorant L.R d n)

include hA hYb

/-- Block bound for the velocity, normalized by the time profile, with the common cost. -/
theorem velocity_common_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (velocityPath τ hτ hτT B Y))) n 0 ≤
        (H.commonCost*A)*majorant L.R (d+3) n :=
  (H.velocity_bound Y standardDirection standardDirection_norm_le A hA d hYb n).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H.velocityCost_le_common hA)
      (majorant_nonneg L.R (zero_le_one.trans L.radius_bounds.1) (d+3) n))

/-- Block bound for the time derivative, normalized by the time profile, with the common cost. -/
theorem derivative_common_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (derivativePath τ hτ hτT B Y))) n 0 ≤
        (H.commonCost*A)*majorant L.R (d+3) n :=
  (H.derivative_bound Y standardDirection standardDirection_norm_le A d hYb n).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H.derivativeCost_le_common hA)
      (majorant_nonneg L.R (zero_le_one.trans L.radius_bounds.1) (d+3) n))

/-- Block bound for the pressure, normalized by the time profile, at the budget radius. -/
theorem pressure_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (pressurePath τ hτ hτT B Y))) n 0 ≤
        (H.pressureAmplitude (P := P) N*A)*majorant L.R (d+3) n := by
  have he : normalize L.fullProfile L.fullProfile_pos (pressurePath τ hτ hτT B Y) =
      sourcePressure P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower 0
        (normalize L.fullProfile L.fullProfile_pos (velocityPath τ hτ hτT B Y)) := by
    simpa only [Euler.TransversePacketPrimary.pressurePath,
          Euler.ContinuousTimeWeight.normalize, map_zero] using
      (sourcePressure_weight P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
        (reciprocal L.fullProfile L.fullProfile_pos) 0 (velocityPath τ hτ hτT B Y)).symm
  rw [he]
  have hzero : ContDiff ℝ ∞ (fun a : LiftTangent ↦
      pathTranslate P a (0 : C(Icc (0 : ℝ) D.T,LiftL2 P))) := by
    simpa only [map_zero] using (contDiff_const : ContDiff ℝ ∞
      (fun _ : LiftTangent ↦ (0 : C(Icc (0 : ℝ) D.T,LiftL2 P))))
  have h := sourcePressure_block_bound P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    0 (normalize L.fullProfile L.fullProfile_pos (velocityPath τ hτ hτT B Y))
    standardDirection standardDirection_norm_le q hzero
    (normalize_orbit_contDiff P L.fullProfile L.fullProfile_pos _ (velocityPath_orbit τ hτ hτT B Y))
    N.Rc N.C N.C N.Ri L.R 0 (H.commonCost*A) N.Rc_nonneg N.C_nonneg N.C_nonneg le_rfl
    (mul_nonneg H.commonCost_nonneg hA) N.inverse_radius N.pressure_radius
        N.normal_bound N.strain_bound
    (d+3) (fun j ↦ by simp only [map_zero,block_zero_function,zero_mul,le_refl])
    (H.velocity_common_bound Y A hA d hYb) n
  exact h.trans_eq (by unfold pressureAmplitude pressureCost; ring)

/-- Block bound for the pressure gradient, normalized by the time profile, at the budget radius. -/
theorem pressure_gradient_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (scalarGradientField τ hτ hτT B Y).path)) n 0 ≤
        (3*H.pressureAmplitude (P := P) N*A)*majorant L.R (d+4) n := by
  change block standardDirection q (fun a ↦ pathTranslate P a
    (normalize L.fullProfile L.fullProfile_pos
      (Euler.PacketCylinderField.scalarGradientPath (pressurePath τ hτ hτT B Y)))) n 0 ≤ _
  have h := Euler.PacketCylinderField.scalarGradientPath_normalized_majorant
    (pressurePath τ hτ hτT B Y) (pressurePath_orbit τ hτ hτT B Y)
    L.fullProfile L.fullProfile_pos q L.R (H.pressureAmplitude (P := P) N*A) (d+3)
    (H.pressure_bound N Y A hA d hYb) n
  simpa only [show d+3+1=d+4 by omega,mul_assoc] using h

/-- Block bound for the curl corrector `C_A`, normalized by the time profile, at the budget
radius. -/
theorem corrector_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (correctorPath τ hτ hτT B Y))) n 0 ≤
        (H.correctorAmplitude (P := P) N*A)*majorant L.R (d+4) n := by
  have hc := N.coefficient_bounds
  have h := D.correctorPath_normalized_bound (velocityPath τ hτ hτT B Y)
    (velocityPath_orbit τ hτ hτT B Y) L.fullProfile L.fullProfile_pos
    q N.coefficientRadius N.coefficientAmplitude L.R (H.commonCost*A)
    hc.1 hc.2.1 (mul_nonneg H.commonCost_nonneg hA) N.radius (d+3)
    (H.velocity_common_bound Y A hA d hYb)
    (fun j a ↦ (hc.2.2 j a).2.2.1) (fun j a ↦ (hc.2.2 j a).1) n
  rw [show d+3+1=d+4 by omega] at h
  exact h.trans_eq
      (by unfold correctorAmplitude Euler.TransversePacketJoin.NormalBudget.blockAmplitude; ring)

/-- Block bound for the time derivative of `C_A`, normalized by the time profile, at the budget
radius. -/
theorem corrector_time_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (correctorTimePath τ hτ hτT B Y))) n 0 ≤
        (H.correctorTimeAmplitude (P := P) N*A)*majorant L.R (d+4) n := by
  have hc := N.coefficient_bounds
  have h := D.correctorTimePath_normalized_bound
    (velocityPath τ hτ hτT B Y) (derivativePath τ hτ hτT B Y)
    (velocityPath_orbit τ hτ hτT B Y) (derivativePath_orbit τ hτ hτT B Y)
    L.fullProfile L.fullProfile_pos
    q N.coefficientRadius N.coefficientAmplitude L.R (H.commonCost*A)
    hc.1 hc.2.1 (mul_nonneg H.commonCost_nonneg hA) N.radius (d+3)
    (H.velocity_common_bound Y A hA d hYb)
    (H.derivative_common_bound Y A hA d hYb)
    (fun j a ↦ (hc.2.2 j a).2.2.1) (fun j a ↦ (hc.2.2 j a).2.2.2)
    (fun j a ↦ (hc.2.2 j a).1) (fun j a ↦ (hc.2.2 j a).2.1) n
  rw [show d+3+1=d+4 by omega] at h
  exact h.trans_eq (by cas)

end Euler.TransversePacketPrimary.Budget
