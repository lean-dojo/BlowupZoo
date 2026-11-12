/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Terminal.Datum
public import Euler.Analysis.Cylinder.Angle.Average.Representative
import Euler.Analysis.Cylinder.Scalar.Primitive
import Euler.Analysis.Cylinder.Translation.SmoothOrbit
public import Euler.Analysis.Cylinder.Reflection.Field

/-!
# The terminal datum is admissible

The terminal datum is the scalar profile of `Terminal/Datum` times a fixed vector. It has the three
properties the cylinder space asks of it: angle average zero, spatial support inside any set
containing the support of the inner cutoff, and oddness under the angle reflection. The average is
computed once for the unit vector and transferred to every value by naturality in the value.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.SpatialCutoffs
  Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.LpSupportedSubspace
  Euler.CylinderAngleAverage Euler.CylinderConstantMap Euler.CylinderSmoothOrbit
  Euler.CylinderSobolevSpace Euler.CylinderScalarPrimitive Euler.CylinderFieldReflection
open scoped ContDiff

/-- The terminal datum is natural in its value: applying a linear map `L` to
`ξ` applies `L` to the datum. -/
private theorem terminal_map {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) (L : U →L[ℝ] V) :
    terminal δ hδ (L ξ) = Euler.CylinderConstantMap.map period L (terminal δ hδ ξ) := by
  apply Lp.ext
  filter_upwards [terminal_ae δ hδ (L ξ), map_ae period L (terminal δ hδ ξ),
    terminal_ae δ hδ ξ] with x hl hr hu
  rw [hl, hr, hu]
  exact (L.map_smul (scalarField δ x) ξ).symm

/-- The scalar terminal profile times the unit vector has angle average
zero. -/
private theorem terminal_vector_average (δ : ℝ) (hδ : 0 < δ) :
    average period (terminal δ hδ unitVector) = 0 := by
  let J := Euler.CylinderSmoothOrbit.sobolev period 3 (terminal δ hδ unitVector)
    (terminal_orbit_contDiff δ hδ unitVector)
  have hval : value period J = terminal δ hδ unitVector :=
    Euler.CylinderSmoothOrbit.sobolev_value period 3 (terminal δ hδ unitVector)
      (terminal_orbit_contDiff δ hδ unitVector)
  have hrep : (value period J : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
      field δ unitVector := by
    rw [hval]
    exact terminal_ae δ hδ unitVector
  have havg := (average_eq_zero_iff period J (field δ unitVector)
    (compactField δ hδ unitVector).continuous hrep).2 (field_integral_zero δ unitVector)
  rwa [hval] at havg

/-- Every terminal datum has angle average zero. -/
theorem terminal_average_zero {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] (δ : ℝ) (hδ : 0 < δ) (ξ : U) :
    average period (terminal δ hδ ξ) = 0 := by
  let L : ℝ^3 →L[ℝ] U := (toSpanSingleton ℝ ξ).comp scalarProject
  have hunit : scalarProject unitVector = 1 := by
    simpa only [scalarEmbed, toSpanSingleton_apply, one_smul] using project_embed 1
  have hL : L unitVector = ξ := by
    change scalarProject unitVector • ξ = ξ
    rw [hunit, one_smul]
  rw [← hL, terminal_map δ hδ unitVector L,
    average_intertwines period (Euler.CylinderConstantMap.map period L)
      (fun s u ↦ map_translation period L (0, s) u), terminal_vector_average δ hδ, map_zero]

/-- The terminal datum is supported in any measurable set containing the
support of the inner cutoff. -/
theorem terminal_supported {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) (S : Set ℝ^3) (hS : MeasurableSet S)
    (hs : tsupport innerCutoff ⊆ S) : terminal δ hδ ξ ∈ Supported period U S hS := by
  apply (mem_supportedSpace_ae (liftMeasure period) (spatialSet period S)
    (spatialSet_measurable period S hS) _).2
  filter_upwards [terminal_ae δ hδ ξ] with x hx hn
  rw [hx]
  apply field_zero_outside δ ξ x
  exact fun hh ↦ hn (hs hh)

/-- The terminal datum is odd under the angle reflection. -/
theorem terminal_reflection {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) :
    reflection period (terminal δ hδ ξ) = -terminal δ hδ ξ := by
  simpa only [neg_one_smul] using reflection_of_representative period
    (terminal δ hδ ξ) (field δ ξ) (terminal_ae δ hδ ξ) (-1)
    (fun x ↦ by simpa only [neg_one_smul] using field_odd δ ξ x)

end Euler.PacketTerminalDatum
