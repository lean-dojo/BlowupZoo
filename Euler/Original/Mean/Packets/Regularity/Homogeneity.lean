/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Mean.Packets.Symmetry.Reflection

/-!
# Homogeneity of the mean packet solution

The mean inverse is linear, and so are the selected strong representatives. Scaling the forcing
by `a` scales the velocity, time derivative and pressure force by `a`. This keeps scalar forcing
envelopes outside the estimates of Lemma 3.2.

## Main results

* `velocityPath_smul`: scaling the forcing scales the velocity path.
* `derivativePath_smul`: scaling the forcing scales the time-derivative path.
* `pressureForcePath_smul`: scaling the forcing scales the pressure force path.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.MeanPacketProvider.Forcing

open Set MeasureTheory ContinuousLinearMap EulerMeanSolenoidal Euler.MeanVariationalInverse
  Euler.TimeLp Euler.VolterraConvolution Euler.PacketProfileRecursion
open scoped ContDiff

variable {D : Data} {raw raw' : VectorField}

/-- The forcing path at time `t` is almost everywhere the raw field at any fixed angle. -/
theorem path_ae_raw (G : Forcing D raw) (t : Icc (0 : ℝ) D.T) (θ : ℝ) :
    (G.path t : ℝ^3 → ℝ^3) =ᵐ[volume] fun x ↦ raw (t,(x,θ)) := by
  rw [G.path_eq]
  exact (G.slices t).toLp_ae.trans (Filter.Eventually.of_forall fun x ↦ (G.raw_eq t x θ).symm)

section Scaling

variable (G : Forcing D raw) (H : Forcing D raw') (a : ℝ)
  (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw' (t, (x, θ)) = a • raw (t, (x, θ)))

include hraw

/-- Scaling the raw forcing scales its path. -/
theorem path_smul : H.path = a • G.path := by
  apply ContinuousMap.ext
  intro t
  apply Lp.ext
  filter_upwards [G.path_ae_raw t 0, H.path_ae_raw t 0, Lp.coeFn_smul a (G.path t)] with x hG hH ha
  change H.path t x = (a • G.path t) x
  rw [hH, ha, Pi.smul_apply, hG, hraw t x 0]

/-- Scaling the raw forcing scales its L² time class. -/
theorem lp_smul : H.lp = a • G.lp := by
  exact (congrArg (pathLp (E := L2) D.T D.T_pos.le) (path_smul G H a hraw)).trans
    ((pathLpOperator D.T D.T_pos.le).map_smul a G.path)

/-- Scaling the forcing scales the L² velocity. -/
private theorem velocityLp_smul : H.solution.velocityLp = a • G.solution.velocityLp := by
  exact H.velocityLp_eq_coordinateSolver.trans
    ((congrArg D.coordinateSolver (lp_smul G H a hraw)).trans
      ((D.coordinateSolver.map_smul a G.lp).trans
        (congrArg (fun v : TimeLp D.T solenoidalSpace ↦ a • v)
          G.velocityLp_eq_coordinateSolver).symm))

/-- Scaling the forcing scales the coordinate velocity at every time. -/
private theorem coordinate_velocity_smul (t : Icc (0 : ℝ) D.T) :
    H.solution.velocity t = a • G.solution.velocity t := by
  have hae : (fun r ↦ H.solution.velocity r) =ᵐ[timeMeasure D.T]
      fun r ↦ a • G.solution.velocity r := by
    filter_upwards [H.solution.velocity_ae, G.solution.velocity_ae,
      Lp.coeFn_smul a G.solution.velocityLp] with r hH hG ha
    have he := congrArg (fun z : TimeLp D.T solenoidalSpace ↦ z r) (velocityLp_smul G H a hraw)
    exact hH.symm.trans (he.trans (ha.trans (congrArg (fun v : solenoidalSpace ↦ a • v) hG)))
  have hcG : ContinuousOn G.solution.velocity (Icc (0 : ℝ) D.T) := by
    simpa only [uIcc_of_le D.T_pos.le] using G.solution.velocity_ac.continuousOn
  have hcH : ContinuousOn H.solution.velocity (Icc (0 : ℝ) D.T) := by
    simpa only [uIcc_of_le D.T_pos.le] using H.solution.velocity_ac.continuousOn
  exact Measure.eqOn_Icc_of_ae_eq volume D.T_pos.ne hae hcH (hcG.const_smul a) t.property

/-- Scaling the forcing scales the coordinate velocity path. -/
private theorem coordinateVelocityPath_smul :
    H.solution.coordinateVelocityPath = a • G.solution.coordinateVelocityPath := by
  apply ContinuousMap.ext
  intro t
  exact coordinate_velocity_smul G H a hraw t

/-- Scaling the forcing scales the velocity path. -/
theorem velocityPath_smul : H.velocityPath = a • G.velocityPath := by
  let J := Euler.ContinuousTimeIntegral.multiplier (solenoidalFrame D.T D.opF)
  exact (H.solution.continuousVelocity_eq_frame D.T_pos D.opF_time).trans
    ((congrArg J (coordinateVelocityPath_smul G H a hraw)).trans
      ((J.map_smul a G.solution.coordinateVelocityPath).trans
        (congrArg (fun p : C(Icc (0 : ℝ) D.T,L2) ↦ a • p)
          (G.solution.continuousVelocity_eq_frame D.T_pos D.opF_time)).symm))

/-- Scaling the forcing scales the time-derivative path. -/
theorem derivativePath_smul : H.derivativePath = a • G.derivativePath := by
  apply ContinuousMap.ext
  intro t
  have h₁ := H.velocityPath_time t
  have h₂ := (G.velocityPath_time t).const_smul a
  have he : extendPath D.T D.T_pos.le H.velocityPath =
      fun r ↦ a • extendPath D.T D.T_pos.le G.velocityPath r := by
    funext r
    exact congrArg (fun p : C(Icc (0 : ℝ) D.T,L2) ↦ p (projIcc 0 D.T D.T_pos.le r))
      (velocityPath_smul G H a hraw)
  rw [he] at h₁
  exact (h₁.derivWithin ((uniqueDiffOn_Icc D.T_pos) t t.property)).symm.trans
    (h₂.derivWithin ((uniqueDiffOn_Icc D.T_pos) t t.property))

/-- Scaling the forcing scales the pressure force path. -/
theorem pressureForcePath_smul : H.pressureForcePath = a • G.pressureForcePath := by
  apply ContinuousMap.ext
  intro t
  have hG := G.solution.pressurePath_equation D.frameLower D.frameLower_pos D.frame_lower
    G.path D.T_pos D.opF_time D.opM D.opF₁_eq t
  have hH := H.solution.pressurePath_equation D.frameLower D.frameLower_pos D.frame_lower
    H.path D.T_pos D.opF_time D.opM D.opF₁_eq t
  have hv : H.velocityPath t = a • G.velocityPath t :=
    congrArg (fun p : C(Icc (0 : ℝ) D.T,L2) ↦ p t) (velocityPath_smul G H a hraw)
  have hd : H.derivativePath t = a • G.derivativePath t :=
    congrArg (fun p : C(Icc (0 : ℝ) D.T,L2) ↦ p t) (derivativePath_smul G H a hraw)
  have hf : H.path t = a • G.path t :=
    congrArg (fun p : C(Icc (0 : ℝ) D.T,L2) ↦ p t) (path_smul G H a hraw)
  change H.derivativePath t+D.opM t (H.velocityPath t)+H.pressureForcePath t=H.path t at hH
  change G.derivativePath t+D.opM t (G.velocityPath t)+G.pressureForcePath t=G.path t at hG
  rw [hd, hv, hf, map_smul] at hH
  have he := congrArg (fun z : L2 ↦ a • z) hG
  simp only [smul_add] at he
  exact add_left_cancel (hH.trans he.symm)

end Scaling

end Euler.MeanPacketProvider.Forcing
