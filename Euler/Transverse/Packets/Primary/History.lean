/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Endpoint.Bounds.Pointwise
public import Euler.Packets.Terminal.InitialData
public import Euler.Transverse.Packets.Primary.Fields.Field
import Euler.Analysis.Cylinder.Cover.Descent.SliceRepresentatives

/-!
# The compact terminal history

The primary history with compact terminal data is the pointwise stationary history multiplied by
the cutoff and the periodic wave.

## Main results

* `Euler.TransversePacketEndpoint.velocityPath_eq_history`,
  `Euler.TransversePacketPrimary.vector_eq_history`: the velocity is the pointwise stationary
  history for continuous terminal data.
* `Euler.TransversePacketPrimary.vector_compact_wave_history`: for cutoff-wave terminal data, the
  velocity is the cutoff times the wave times the stationary history.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketEndpoint

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.MetricTransport Euler.CylinderSmoothOrbit Euler.TransversePacketProvider

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (B : HistoryData D) (Y : InitialData P D)

/-- The velocity path agrees with the pointwise stationary history for continuous terminal data. -/
private theorem velocityPath_eq_history (f : LiftDomain P → U) (hf : Continuous f)
    (hrep : (Y.value : CylinderL2 P U) =ᵐ[liftMeasure P] f)
    (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    pointField P (velocityPath B Y) (velocityPath_orbit B Y) t x =
      B.coefficients.labelVelocity x.1 (f x) t :=
  B.coefficients.endpointVelocity_pointwise P
    D.frame.translation_contDiff D.frameDerivative.translation_contDiff
    Y.value Y.orbit f hf hrep x t

end Euler.TransversePacketEndpoint

/-!
## The primary on the history interval

Restricted to the history interval, the joined primary is the compact periodic wave
times the finite-dimensional endpoint history.
-/

namespace Euler.TransversePacketPrimary

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.CylinderSmoothOrbit Euler.MetricTransport Euler.TransversePacketProvider
  Euler.PacketTerminalDatum Euler.SpatialCutoffs Euler.PeriodicProfile

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)

/-- The raw velocity agrees with the pointwise stationary history for continuous terminal data. -/
private theorem vector_eq_history (f : LiftDomain P → U) (hf : Continuous f)
    (hrep : (Y.value : CylinderL2 P U) =ᵐ[liftMeasure P] f)
    (t : Icc (0 : ℝ) τ) (x : ℝ^3) (θ : ℝ) :
    vector τ hτ hτT B Y (t,(x,θ)) =
      B.coefficients.labelVelocity x (f (x,(θ : AddCircle P))) t := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,t.property.1,t.property.2.trans hτT.le⟩
  have he := congrFun (pointField_eq_of_slice_eq P (velocityPath τ hτ hτT B Y)
    (pastVelocity τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y)
    (pastVelocity_orbit τ hτ hτT B Y) tg t (velocityPath_left τ hτ hτT B Y t))
    (x,(θ : AddCircle P))
  change pointField P (velocityPath τ hτ hτT B Y) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he.trans (Euler.TransversePacketEndpoint.velocityPath_eq_history B
    (endpointData τ hτ hτT Y) f hf hrep t (x,(θ : AddCircle P)))

omit P [Fact (0 < P)] Y in
/-- For cutoff-wave terminal data, the velocity is the cutoff times the wave times the
stationary history. -/
theorem vector_compact_wave_history (δ : ℝ) (hδ : 0 < δ) (ξ : U)
    (hs : tsupport innerCutoff ⊆ D.support)
    (t : Icc (0 : ℝ) τ) (x : ℝ^3) (θ : ℝ) :
    vector τ hτ hτT B (initialData D δ hδ ξ hs) (t,(x,θ)) =
      (innerCutoff x*profile δ θ) • B.coefficients.labelVelocity x ξ t := by
  rw [vector_eq_history τ hτ hτT B (initialData D δ hδ ξ hs) (field δ ξ)
    (smoothField_continuous period _ (field_smooth δ hδ ξ)) (terminal_ae δ hδ ξ)]
  rw [field_coe,map_smul]
  rfl

end Euler.TransversePacketPrimary
