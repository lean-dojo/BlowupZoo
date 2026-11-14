/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.Sobolev.Algebra.Scaling
import Euler.Packets.Grades.MajorantShift

public import Euler.Transverse.Packets.Primary.Bounds.Budget
public import Euler.Transverse.Packets.Primary.Fields.Paths

/-!
# Unit-terminal-data bounds for the primary

For terminal data of unit size, one external radius controls the primary history, its trace at
`t0` and the weighted forward solution.

## Main results

* `Euler.TransversePacketPrimary.Budget.terminal_bound`: bound for the terminal coordinate.
* `Euler.TransversePacketPrimary.Budget.velocity_unit_bound`,
  `Euler.TransversePacketPrimary.Budget.derivative_unit_bound`: bounds for `A/g` and `A_t/g`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketPrimary.Budget

open Set ContinuousLinearMap Euler.TransversePacketProvider Euler.LiftedGradientSpace Euler.Gevrey
  Euler.ParameterWordGevrey Euler.LpCylinderTranslation Euler.ContinuousTimeWeight
  Euler.TimeIntervalRestriction
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {ι : Type*} [Fintype ι] {q : ℕ}
  {L : Euler.TransversePacketJoin.Budget D τ hτ hτT ι q}
  (H : Budget L) (Y : InitialData P D)
  (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1)
  (d : ℕ)
  (hYb : ∀ n, block directions q (fun a ↦ translate P a (Y.value : CylinderL2 P U)) n 0 ≤
    majorant L.R d n)

include H hdir hYb

/-- Block bound for the terminal coordinate of the history, the initial datum of the forward
solve, at the budget radius. -/
private theorem terminal_bound (n : ℕ) :
    block directions q (fun a ↦ translate P a
      ((forwardInitial τ hτ hτT B Y).value : CylinderL2 P U)) n 0 ≤
        (H.endpointBudget B).coordinateCost*majorant L.R (d+2) n :=
  (trace_block_le P directions q
    (B.coefficients.endpointCoordinate P (Y.value : CylinderL2 P U))
    (Euler.TransversePacketEndpoint.coordinatePath_orbit B (endpointData τ hτ hτT Y))
    ⟨τ,hτ.le,le_rfl⟩ n 0).trans
      ((H.endpointBudget B).coordinate_unit_bound P directions hdir Y.value Y.orbit d hYb n)

/-- Block bound for the history-interval velocity at the budget radius; the time profile is `1`
on this interval. -/
private theorem past_velocity_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a (pastVelocity τ hτ hτT B Y)) n 0 ≤
      (H.endpointBudget B).velocityCost*majorant L.R (d+2) n := by
  have h := (H.endpointBudget B).velocity_unit_bound P directions hdir Y.value Y.orbit d hYb n
  have hp : pastVelocity τ hτ hτT B Y =
      B.coefficients.endpointVelocity P (Y.value : CylinderL2 P U) := by
    dsimp only [pastVelocity, Euler.TransversePacketEndpoint.velocityPath, endpointData]
  rw [hp]
  exact h

/-- Block bound for the history-interval time derivative at the budget radius; the time profile
is `1` on this interval. -/
private theorem past_derivative_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a (pastDerivative τ hτ hτT B Y)) n 0 ≤
      (H.endpointBudget B).derivativeCost*majorant L.R (d+3) n := by
  have h := (H.endpointBudget B).derivative_unit_bound P directions hdir Y.value Y.orbit d hYb n
  have hp : pastDerivative τ hτ hτT B Y =
      B.coefficients.endpointDerivative P (Y.value : CylinderL2 P U) := by
    dsimp only [pastDerivative, Euler.TransversePacketEndpoint.derivativePath, endpointData]
  rw [hp]
  exact h

omit H hdir hYb in
/-- The zero forcing of the forward interval, normalized by the time profile, has zero blocks: the
forcing bound of the forward solve with amplitude `0`. -/
private theorem zeroForcing_block_le (j : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize L.g L.positive
        (HistoryData.forcingPath (zeroForcing (P := P) (D.tail τ hτ.le hτT))))) j 0 ≤
          0 * majorant L.R (d+2) j := by
  simp only [HistoryData.forcingPath,zeroForcing,map_zero,zero_mul]
  erw [map_zero]
  simp only [map_zero,block_zero_function,le_refl]

/-- Block bound for the forward-interval velocity, normalized by the time profile, at the budget
radius. -/
private theorem future_velocity_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (futureVelocity τ hτ hτT B Y))) n 0 ≤
        (3*sobolevCoefficientAmplitude ι q L.Rc L.C₀)*majorant L.R (d+3) n := by
  dsimp only [futureVelocity]
  rw [show d+3=d+2+1 by omega]
  exact
    (zeroForcing (D.tail τ hτ.le hτT)).source_velocity_normalized_bound
        (forwardInitial τ hτ hτT B Y)
      L.g L.positive directions hdir q L.neighborhood L.neighborhood_measurable L.neighborhood_open
      L.support_subset L.neighborhood_halfball L.initial_one
      L.C (H.endpointBudget B).coordinateCost 0 L.Rc L.C₀ L.C₁ L.Ri L.R
      L.C_nonneg (H.endpointBudget B).coordinateCost_nonneg le_rfl L.Rc_nonneg L.C₀_nonneg
      L.C₁_nonneg
      L.forward_inverse
      (fun j t x ↦ L.frame_bound j (tailInclusion D.T τ hτ.le t) x)
      (fun j t x ↦ L.frameDerivative_bound j (tailInclusion D.T τ hτ.le t) x)
      L.forcing_radius H.forward_radius L.propagator (d+2) (zeroForcing_block_le directions d)
      (H.terminal_bound Y directions hdir d hYb) L.radius_bounds.2 n

/-- Block bound for the forward-interval time derivative, normalized by the time profile, at the
budget radius. -/
private theorem future_derivative_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (futureDerivative τ hτ hτT B Y))) n 0 ≤
        Euler.SourceCylinderTimeBounds.physicalCost ι q L.Ri L.C₀ L.C₁ 0 1*
          majorant L.R (d+3) n := by
  dsimp only [futureDerivative]
  rw [show d+3=d+2+1 by omega]
  exact
    (zeroForcing (D.tail τ hτ.le hτT)).source_derivative_normalized_bound
        (forwardInitial τ hτ hτT B Y)
      L.g L.positive directions hdir q L.neighborhood L.neighborhood_measurable L.neighborhood_open
      L.support_subset L.neighborhood_halfball L.initial_one
      L.C (H.endpointBudget B).coordinateCost 0 L.Rc L.C₀ L.C₁ L.Ri L.R
      L.C_nonneg (H.endpointBudget B).coordinateCost_nonneg le_rfl L.Rc_nonneg L.C₀_nonneg
      L.C₁_nonneg
      L.forward_inverse
      (fun j t x ↦ L.frame_bound j (tailInclusion D.T τ hτ.le t) x)
      (fun j t x ↦ L.frameDerivative_bound j (tailInclusion D.T τ hτ.le t) x)
      L.forcing_radius H.forward_radius L.propagator (d+2) (zeroForcing_block_le directions d)
      (H.terminal_bound Y directions hdir d hYb) L.radius_bounds.1 n

/-- Block bound for the velocity normalized by the time profile, for terminal data of unit
size. -/
theorem velocity_unit_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (velocityPath τ hτ hτT B Y))) n 0 ≤
        H.velocityCost*majorant L.R (d+3) n := by
  have hb := normalized_join_block P D.T τ hτ.le hτT.le L.g L.positive L.initial_one
    (pastVelocity τ hτ hτT B Y) (futureVelocity τ hτ hτT B Y) (velocity_match τ hτ hτT B Y)
    (pastVelocity_orbit τ hτ hτT B Y) (futureVelocity_orbit τ hτ hτT B Y) directions q n 0
  have hC : 0 ≤ (H.endpointBudget B).velocityCost :=
    mul_nonneg (mul_nonneg (by norm_num)
      (sobolevCoefficientAmplitude_nonneg q L.Rc L.C₀ L.Rc_nonneg L.C₀_nonneg))
      (H.endpointBudget B).coordinateCost_nonneg
  have hp := (H.past_velocity_bound Y directions hdir d hYb n).trans
    (mul_le_mul_of_nonneg_left
          (majorant_mono_shift L.R L.radius_bounds.1 (d + 2) (d + 3) n (by omega)) hC)
  exact hb.trans (by
    simpa only [velocityCost_eq H B, add_mul] using
      add_le_add hp (H.future_velocity_bound Y directions hdir d hYb n))

/-- Block bound for the time derivative normalized by the time profile, for terminal data of
unit size. -/
theorem derivative_unit_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (derivativePath τ hτ hτT B Y))) n 0 ≤
        H.derivativeCost*majorant L.R (d+3) n := by
  have hb := normalized_join_block P D.T τ hτ.le hτT.le L.g L.positive L.initial_one
    (pastDerivative τ hτ hτT B Y) (futureDerivative τ hτ hτT B Y) (derivative_match τ hτ hτT B Y)
    (pastDerivative_orbit τ hτ hτT B Y) (futureDerivative_orbit τ hτ hτT B Y) directions q n 0
  exact hb.trans (by
    simpa only [derivativeCost_eq H B, add_mul] using
      add_le_add (H.past_derivative_bound Y directions hdir d hYb n)
        (H.future_derivative_bound Y directions hdir d hYb n))

end Euler.TransversePacketPrimary.Budget
