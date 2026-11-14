/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Mean.Source.Strong.Inverse

public import Euler.Original.Mean.Packets.Data.Provider

/-!
# Constraints of the mean packet provider

The inverse-frame velocity returned by the provider is the smooth representative of the
solenoidal coordinate velocity, so its divergence vanishes at every point, as (3.19) requires.
The initial boundary condition supplies the compact support of `B(0)`.

## Main results

* `inverse_vector_divergence`: the inverse-frame velocity is divergence free.
* `initial_vector_support`: the initial velocity is supported in the scaled radius-two ball.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanPacketProvider.Forcing

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  Euler.MeanCoefficients EulerMeanBoundary Euler.MeanVariationalInverse Euler.MeanScalarPressure
  Euler.MeanTimeContinuousTranslation EulerMeanClassical Euler.PacketProfileRecursion
open scoped ContDiff

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

/-- The solenoidal coordinate velocity, regarded in ordinary L². -/
def coordinateOrdinaryPath : C(Icc (0 : ℝ) D.T,L2) :=
  (solenoidalSpace.subtypeL.compLeftContinuous ℝ (Icc (0 : ℝ) D.T))
    G.solution.coordinateVelocityPath

/-- Evaluation of the coordinate velocity path as an L² path. -/
@[simp] theorem coordinateOrdinaryPath_apply (t : Icc (0 : ℝ) D.T) :
    G.coordinateOrdinaryPath t = (G.solution.velocity t : L2) := by rfl

/-- The coordinate velocity path has a smooth spatial translation orbit. -/
theorem coordinateOrdinaryPath_orbit :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation D.T a G.coordinateOrdinaryPath) := by
  let J : C(Icc (0 : ℝ) D.T,solenoidalSpace) →L[ℝ] C(Icc (0 : ℝ) D.T,L2) :=
    solenoidalSpace.subtypeL.compLeftContinuous ℝ (Icc (0 : ℝ) D.T)
  have hJ := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(Icc (0 : ℝ) D.T,solenoidalSpace)) (F := C(Icc (0 : ℝ) D.T,L2)) J
  exact hJ.comp G.coordinatePath_orbit

/-- The inverse-frame field is the solenoidal coordinate class. -/
private theorem inverse_velocityPath (t : Icc (0 : ℝ) D.T) :
    D.opInv t (G.velocityPath t) = G.coordinateOrdinaryPath t := by
  exact (congrArg (D.opInv t)
    (G.solution.continuousVelocity_eq_physicalPath D.T_pos D.opF_time t)).trans
      ((congrArg (fun r : Icc (0 : ℝ) D.T ↦
        D.opInv t (D.opF r (G.solution.velocity t : L2)))
        (projIcc_of_mem D.T_pos.le t.property)).trans
          (D.opInv_left t (G.solution.velocity t : L2)))

/-- The inverse-frame velocity `F⁻¹ B` is the smooth representative of the coordinate velocity. -/
private theorem inverse_vector_eq_coordinate (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    D.inverseFrame (t,(x,θ)) (G.vector (t,(x,θ))) =
      pathRepresentative D.T G.coordinateOrdinaryPath G.coordinateOrdinaryPath_orbit t x := by
  have hae : (fun y ↦ D.FInv t y (pathRepresentative D.T G.velocityPath G.velocityPath_orbit t y))
      =ᵐ[volume] pathRepresentative D.T G.coordinateOrdinaryPath G.coordinateOrdinaryPath_orbit
          t := by
    filter_upwards [pathRepresentative_ae D.T G.velocityPath G.velocityPath_orbit t,
      pathRepresentative_ae D.T G.coordinateOrdinaryPath G.coordinateOrdinaryPath_orbit t,
      multiplier_ae (D.FInv t) (G.velocityPath t)] with y hB hv hM
    have he := congrArg (fun z : L2 ↦ z y) (G.inverse_velocityPath t)
    change multiplier (D.FInv t) (G.velocityPath t) y = G.coordinateOrdinaryPath t y at he
    rw [hM, hB, hv] at he
    exact he
  have he := congrFun (Measure.eq_of_ae_eq hae
    ((D.FInv t).continuous.clm_apply
      (pathRepresentative_smooth D.T G.velocityPath G.velocityPath_orbit t).continuous)
    (pathRepresentative_smooth D.T G.coordinateOrdinaryPath G.coordinateOrdinaryPath_orbit
        t).continuous) x
  simpa only [Data.inverseFrame, vector, Data.clamp_coe] using he

/-- The inverse-frame velocity `F⁻¹ B` is divergence free at every point. -/
theorem inverse_vector_divergence (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    divergence (fun y ↦ D.inverseFrame (t,(y,θ)) (G.vector (t,(y,θ)))) x = 0 := by
  have he : (fun y ↦ D.inverseFrame (t,(y,θ)) (G.vector (t,(y,θ)))) =
      pathRepresentative D.T G.coordinateOrdinaryPath G.coordinateOrdinaryPath_orbit t :=
    funext (fun y ↦ G.inverse_vector_eq_coordinate t y θ)
  rw [he]
  exact representative_divergence (G.coordinateOrdinaryPath t) (G.solution.velocity t).property
    (pathTranslation_evaluation_contDiff D.T G.coordinateOrdinaryPath G.coordinateOrdinaryPath_orbit
        t) x

/-- The initial velocity is almost everywhere the localized boundary value `L A z(0)`. -/
theorem initial_vector_ae (θ : ℝ) :
    (fun x ↦ G.vector (0,(x,θ))) =ᵐ[volume]
      (D.L • boundaryOperator (scaledCutoff D.ℓ D.ℓ_pos) (G.solution.label 0 : L2) : L2) := by
  let t₀ : Icc (0 : ℝ) D.T := ⟨0, le_rfl, D.T_pos.le⟩
  have hr := (pathRepresentative_ae D.T G.velocityPath G.velocityPath_orbit t₀).symm
  have hi : G.velocityPath t₀ =
      D.L • boundaryOperator (scaledCutoff D.ℓ D.ℓ_pos) (G.solution.label 0 : L2) :=
    (G.solution.continuousVelocity_eq_physicalPath D.T_pos D.opF_time t₀).trans
      (G.solution.physicalPath_initial D.opF_initial)
  rw [hi] at hr
  simpa only [vector, Data.clamp, projIcc_of_mem D.T_pos.le (show (0 : ℝ) ∈ Icc 0 D.T from
    ⟨le_rfl, D.T_pos.le⟩), t₀] using hr

/-- The initial velocity is supported in `{|ℓ x| ≤ 2}`. -/
theorem initial_vector_support (θ : ℝ) :
    tsupport (fun x ↦ G.vector (0,(x,θ))) ⊆ {x : ℝ^3 | ‖D.ℓ • x‖ ≤ 2} :=
  scaledBoundary_continuous_support D.ℓ D.ℓ_pos D.L (G.solution.label 0 : L2)
    (fun x ↦ G.vector (0,(x,θ)))
    ((G.vector_spatial_smooth 0).continuous.comp (continuous_id.prodMk continuous_const))
    (G.initial_vector_ae θ)

end Euler.MeanPacketProvider.Forcing
