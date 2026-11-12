/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Jets.Operations
public import Euler.Analysis.Cylinder.Scalar.Time

/-!
# The spatial gradient of a scalar cylinder path

The spatial gradient of a scalar cylinder path is the sum over the three coordinates of the
spatial derivatives, each embedded by a norm-one map. This gives the pressure gradient as a field
witness.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Finset EulerSmoothLimit
  Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit Euler.LpCylinderTranslation
  Euler.CylinderConstantMap Euler.CylinderScalarPrimitive Euler.CylinderPathProduct
  Euler.PacketPointJets Euler.PacketProfileRecursion Euler.CylinderSobolev
open scoped ContDiff

/-- The norm-one embedding of the `i`th spatial derivative as a vector. -/
def gradientComponent (i : Fin 3) : ℝ^3 →L[ℝ] ℝ^3 :=
  (toSpanSingleton ℝ (basisVector i)).comp scalarProject

/-- Each gradient component has norm at most one. -/
theorem gradientComponent_norm (i : Fin 3) : ‖gradientComponent i‖ ≤ 1 := by
  have h := opNorm_comp_le (toSpanSingleton ℝ (basisVector i)) scalarProject
  simpa only [gradientComponent, norm_toSpanSingleton, scalarProject_norm,
    basisVector, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] using h

/-- The Riesz vector of a spatial derivative is the sum of its coordinate parts. -/
private theorem gradient_eq_sum (D : LiftTangent →L[ℝ] ℝ) :
    (toDual ℝ ℝ^3).symm (D.comp (inl ℝ ℝ^3 ℝ)) =
      ∑ i : Fin 3, D (standardDirection i.succ) • basisVector i := by
  have hc (i : Fin 3) : component i ((toDual ℝ ℝ^3).symm (D.comp (inl ℝ ℝ^3 ℝ))) =
      D (standardDirection i.succ) := by
    change ((toDual ℝ ℝ^3).symm (D.comp (inl ℝ ℝ^3 ℝ))) i = _
    have h := toDual_symm_apply (𝕜 := ℝ)
      (x := basisVector i) (y := D.comp (inl ℝ ℝ^3 ℝ))
    simpa only [component, basisVector,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, comp_apply,
      inl_apply, standardDirection_succ] using h
  rw [← sum_components ((toDual ℝ ℝ^3).symm (D.comp (inl ℝ ℝ^3 ℝ)))]
  exact sum_congr rfl (fun i _ ↦ congrArg (fun r : ℝ ↦ r • basisVector i) (hc i))

variable {P T : ℝ} [Fact (0 < P)] (raw : ScalarField)
  (p : C(Icc (0 : ℝ) T, CylinderL2 P ℝ))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
  (he : ∀ (t : Icc (0 : ℝ) T) x θ,
    raw (t, (x, θ)) = scalarPointField P p hp t (x, (θ : AddCircle P)))

/-- The scalar raw field embedded as a vector field by the norm-one map `scalarEmbed`. -/
@[expose] def scalarEmbeddingField : Field P T (fun z ↦ scalarEmbed (raw z)) :=
  Field.ofLifted (pathMap P scalarEmbed p) (pathMap_orbit_contDiff P scalarEmbed p hp)
    (fun t x ↦ scalarEmbed (scalarPointField P p hp t x))
    (fun t ↦ scalarEmbed.continuous.comp (scalarPointField_continuous P p hp t))
    (fun t ↦ by
      filter_upwards [map_ae P scalarEmbed (p t), scalarPointField_ae P p hp t] with x hm hs
      exact hm.trans (congrArg scalarEmbed hs))
    (fun t x θ ↦ congrArg scalarEmbed (he t x θ))

include he in
/-- Each time slice of the scalar raw field is smooth. -/
theorem scalarRaw_smooth (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (fun y : LiftTangent ↦ raw (t, y)) := by
  have h : (fun y : LiftTangent ↦ raw (t, y)) =
      fun y : LiftTangent ↦ scalarPointField P p hp t (y.1, (y.2 : AddCircle P)) :=
    funext (fun y ↦ he t y.1 y.2)
  rw [h]
  exact coverField_contDiff P _ (scalarPointField_smooth P p hp t)

/-- The spatial pressure gradient `pressureGradient raw` of a scalar path, as a field witness. It
needs no time derivative. -/
@[expose] def scalarGradientField : Field P T (pressureGradient raw) :=
  (Field.finsetSum (univ : Finset (Fin 3))
    (fun i z ↦ gradientComponent i
      (fderiv ℝ (fun y ↦ scalarEmbed (raw (z.1, y))) z.2 (standardDirection i.succ)))
    (fun i ↦ ((scalarEmbeddingField raw p hp he).derivative i.succ).map
      (gradientComponent i))).congr
    (fun t x θ ↦ by
      have hd : fderiv ℝ (fun y ↦ scalarEmbed (raw (t, y))) (x, θ) =
          scalarEmbed.comp (fderiv ℝ (fun y ↦ raw (t, y)) (x, θ)) :=
        (scalarEmbed.hasFDerivAt.comp (x, θ)
          (((scalarRaw_smooth raw p hp he t).differentiable (by simp)) (x, θ)).hasFDerivAt).fderiv
      have hpressure : (pressureJet raw (t, (x, θ))).2.comp spatialInjection =
          (fderiv ℝ (fun y ↦ raw (t, y)) (x, θ)).comp (inl ℝ ℝ^3 ℝ) := by
        apply ContinuousLinearMap.ext
        intro v
        simp only [comp_apply, pressureJet_space, inl_apply]
      change (toDual ℝ ℝ^3).symm ((pressureJet raw (t, (x, θ))).2.comp spatialInjection) = _
      rw [hpressure, gradient_eq_sum]
      simp only [Finset.sum_apply, hd, gradientComponent, comp_apply,
        project_embed, toSpanSingleton_apply])

end Euler.PacketCylinderField
