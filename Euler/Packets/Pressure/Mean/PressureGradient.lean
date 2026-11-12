/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Sobolev.Embedding.GradientEmbedding

public import Euler.Packets.Pressure.Witness
public import Euler.Mean.Packets.Forcing.PressureForcing
public import Euler.Mean.Packets.CylinderFields
import Euler.Mean.Packets.Regularity.Jets

/-!
# The mean pressure in the lifted gradient space

The mean pressure of the mean inverse (3.21) is angle independent. Only its `L²` gradient is
embedded in the lifted gradient space; the scalar potential need not be in `L²`. The gradient
witness `pressureGradientWitness` of the mean pressure is built from the projected mean
equation.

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

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerMeanSolenoidal
  Euler.MeanCoefficients Euler.PacketPointJets Euler.PacketProfileRecursion
  Euler.PacketCylinderField Euler.PacketPressure Euler.CylinderSpatialEmbedding
open scoped ContDiff

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

/-- The mean pressure path agrees a.e. with the raw field at angle zero. -/
private theorem path_ae_raw_zeroAngle (t : Icc (0 : ℝ) D.T) :
    (G.path t : ℝ^3 → ℝ^3) =ᵐ[volume] fun x ↦ raw (t, (x, 0)) := by
  rw [G.path_eq]
  filter_upwards [(G.slices t).toLp_ae] with x hx
  exact hx.trans (G.raw_eq t x 0).symm

/-- The classical gradient constructed from the radial potential is the same
ordinary L² element as the projected pressure residual. -/
private theorem scalarGradient_path_eq (t : Icc (0 : ℝ) D.T) :
    G.scalarGradientForcing.path t = (D.opF t).adjoint (G.pressureForcePath t) := by
  change G.scalarGradientForcing.path t =
    (Euler.MeanCoefficients.multiplier (D.F.field t)).adjoint (G.pressureForcePath t)
  rw [← multiplier_adjointField]
  apply Lp.ext
  filter_upwards [G.scalarGradientForcing.path_ae_raw_zeroAngle t,
    G.pressureForceForcing.path_ae_raw_zeroAngle t,
    multiplier_ae (adjointField (D.F.field t)) (G.pressureForcePath t)] with x hg hp hm
  change G.scalarGradientForcing.path t x =
    (Euler.MeanCoefficients.multiplier (adjointField (D.F.field t)) (G.pressureForcePath t)) x
  rw [hg, hm, adjointField_apply]
  change G.scalarGradient (t, (x, 0)) = (D.F.field t x).adjoint (G.pressureForceForcing.path t x)
  rw [hp, G.scalarGradient_eq]

/-- The scalar gradient forcing lies in the gradient space. -/
private theorem scalarGradient_path_mem (t : Icc (0 : ℝ) D.T) :
    G.scalarGradientForcing.path t ∈ EulerMeanSolenoidal.gradientSpace := by
  rw [G.scalarGradient_path_eq]
  exact G.solution.pressurePath_gradient D.frameLower D.frameLower_pos D.frame_lower G.path t

/-- The pressure gradient of the mean scalar is its scalar gradient. -/
private theorem pressureGradient_eq_scalarGradient (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    pressureGradient G.scalar (t, (x, θ)) = G.scalarGradient (t, (x, θ)) := by
  change (toDual ℝ ℝ^3).symm ((pressureJet G.scalar (t, (x, θ))).2.comp spatialInjection) = _
  rw [pressureJet_spatial_derivative G.scalar t x θ
    ((G.scalar_spatial_smooth t).differentiable (by simp) (x, θ))]
  rfl

/-- The gradient witness of the mean pressure for the lifted gradient with coefficients `κ, m`.
Membership in the lifted gradient space comes from the projected mean equation, without any
compact-support or integrability premise on the scalar potential. -/
def pressureGradientWitness (P κ : ℝ) [Fact (0 < P)] (m : ℝ^3) :
    GradientWitness P D.T κ m G.scalar where
  smooth t := G.scalar_spatial_smooth t
  field := ((G.scalarGradientForcing.toCylinderField P).smul κ).congr (fun t x θ ↦ by
    rw [rawGradient, G.scalar_angle_jet, zero_smul, add_zero,
      G.pressureGradient_eq_scalarGradient]
    rfl)
  gradient_mem t :=
    smul_embedding_gradient_mem P κ m (G.scalarGradientForcing.path t) (G.scalarGradient_path_mem t)

end Euler.MeanPacketProvider.Forcing
