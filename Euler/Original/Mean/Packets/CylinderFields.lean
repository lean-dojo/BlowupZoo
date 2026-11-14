/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Mean.Packets.Forcing.OrbitForcing
public import Euler.Packets.Cylinder.Field.Algebra.Basic
public import Euler.Analysis.Cylinder.Mean.Spatial

/-!
# Mean outputs as cylinder fields

In §3.5 the mean fields `B_p` are angle independent. An L² field on ℝ³ is embedded into L² of
the cylinder `ℝ³ × 𝕋` as a field constant in the angle. The embedding is bounded and linear, so
it carries the translation orbit, the representative and the time derivative of a mean output to
the corresponding cylinder field.

## Main definitions

* `spatialEmbeddingPath`: the angle-constant embedding of a spatial L² path.
* `vectorCylinderField`: the mean velocity `B` as a cylinder field.

## Main results

* `vectorCylinderField_time`: the cylinder field of `B_t` is the time derivative of that of `B`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.MeanPacketProvider

open Set MeasureTheory ContinuousLinearMap EulerMeanSolenoidal Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.CylinderSpatialEmbedding Euler.MeanTimeContinuousTranslation
  Euler.PacketProfileRecursion Euler.PacketCylinderField Euler.VolterraConvolution
open scoped ContDiff

variable (P T : ℝ) [Fact (0 < P)]

private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,L2) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,L2) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,LiftL2 P) := inferInstance

/-- The angle-constant embedding of spatial L² into cylinder L², applied along a time path. -/
@[expose] def spatialEmbeddingPath : C(Icc (0 : ℝ) T,L2) →L[ℝ] C(Icc (0 : ℝ) T,LiftL2 P) :=
  (embedding (V := ℝ^3) P).compLeftContinuous ℝ (Icc (0 : ℝ) T)

/-- Evaluation of the embedded path. -/
@[simp] theorem spatialEmbeddingPath_apply (p : C(Icc (0 : ℝ) T, L2))
    (t : Icc (0 : ℝ) T) : spatialEmbeddingPath P T p t = embedding P (p t) := by rfl

/-- Translating the embedded path by a cylinder tangent vector is the embedding of the spatially
translated path. -/
theorem spatialEmbeddingPath_translation (p : C(Icc (0 : ℝ) T, L2)) (a : LiftTangent) :
    pathTranslate P a (spatialEmbeddingPath P T p) =
      spatialEmbeddingPath P T (pathTranslation T a.1 p) := by
  apply ContinuousMap.ext
  intro t
  exact Euler.CylinderSpatialMean.embedding_translate P a (p t)

/-- The embedded path has a smooth cylinder translation orbit when the spatial path has a smooth
spatial orbit. -/
theorem spatialEmbeddingPath_orbit (p : C(Icc (0 : ℝ) T, L2))
    (hp : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a p)) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (spatialEmbeddingPath P T p)) := by
  have h := (spatialEmbeddingPath P T).contDiff.comp
    (hp.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : LiftTangent → ℝ^3)))
  simpa only [Function.comp_def,spatialEmbeddingPath_translation] using h

/-- The embedding preserves time derivatives within `[0, T]`. -/
private theorem spatialEmbeddingPath_time (hT : 0 ≤ T) (p q : C(Icc (0 : ℝ) T, L2))
    (h : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT p) (q t) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (spatialEmbeddingPath P T p))
      (spatialEmbeddingPath P T q t) (Icc (0 : ℝ) T) t :=
  (embedding (V := ℝ^3) P).hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) (h t)

namespace Forcing

variable {T} {D : Data} {raw : VectorField} (G : Forcing D raw)

/-- An admissible mean forcing as a cylinder field constant in the angle. -/
@[expose] def toCylinderField : Field P D.T raw :=
  Field.ofLifted (spatialEmbeddingPath P D.T G.path)
    (spatialEmbeddingPath_orbit P D.T G.path G.path_orbit)
    (fun t z ↦ (G.slices t).field z.1)
    (fun t ↦ (G.slices t).smooth.continuous.comp continuous_fst)
    (fun t ↦ by
      have hg : (G.path t : ℝ^3 → ℝ^3) =ᵐ[volume] (G.slices t).field := by
        rw [G.path_eq]
        exact (G.slices t).toLp_ae
      filter_upwards [lift_ae P (G.path t),
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ^3))
          (ν := (volume : Measure (AddCircle P)))).ae hg] with z hl hz
      exact hl.trans hz)
    G.raw_eq

/-- The path of the cylinder field of an admissible forcing is the embedded spatial path. -/
@[simp] theorem toCylinderField_path :
    (G.toCylinderField P).path = spatialEmbeddingPath P D.T G.path := by rfl

/-- The mean velocity `B` as a cylinder field. -/
@[expose] def vectorCylinderField : Field P D.T G.vector := G.vectorForcing.toCylinderField P

/-- The mean time derivative `B_t` as a cylinder field. -/
@[expose] def vectorDerivativeCylinderField : Field P D.T G.vectorDerivative :=
  G.vectorDerivativeForcing.toCylinderField P

/-- The cylinder field of `B_t` is the time derivative of the cylinder field of `B`. -/
theorem vectorCylinderField_time :
    TimeDerivative D.T_pos.le (G.vectorCylinderField P) (G.vectorDerivativeCylinderField P) :=
  spatialEmbeddingPath_time P D.T D.T_pos.le G.velocityPath G.derivativePath G.velocityPath_time

end Forcing

/-- The velocity returned by the mean solver on an admissible forcing, as a cylinder field. -/
def meanSolveCylinderField (D : Data) (raw : VectorField) (h : Nonempty (Forcing D raw)) :
    Field P D.T (meanSolve D raw).1 :=
  ((Classical.choice h).vectorCylinderField P).congr (fun _ _ _ ↦ by
    rw [meanSolve_of_admissible D raw h])

end Euler.MeanPacketProvider
