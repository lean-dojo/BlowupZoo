/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Translation.Time.Basic
public import Euler.Analysis.Pressure.Representatives.SmoothRepresentative
import Euler.Analysis.IsometricAction.Calculus

/-!
# Smooth representatives from translation orbits

Spatial L² on ℝ³ embeds isometrically into the angle-independent part of L² on the unit
cylinder. An L² field whose translation orbit `a ↦ u(· + a)` is smooth has a smooth
representative, obtained from the orbit derivatives by Sobolev embedding. It is the unique
continuous representative, and its derivatives are the strong orbit derivatives.

## Main definitions

* `ordinaryLift`: the angle-constant lift of spatial L² to the cylinder.
* `SmoothOrbit`: smoothness of the translation orbit.
* `orbitDerivative`: the strong directional derivative.
* `representative`: the smooth representative.

## Main results

* `exists_smooth_representative`: a field with smooth orbit has a smooth representative.
* `representative_unique`: it is the unique continuous representative.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

section

noncomputable section

namespace Euler.MeanOrdinaryLift

open MeasureTheory EulerMeanSolenoidal Euler.LiftedGradientSpace Euler.MetricTransport
open scoped ContDiff

private local instance : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
  constructor
  simp only [AddCircle.measure_univ, ENNReal.ofReal_one]

/-- Projection from the unit cylinder to ℝ³ preserves measure. -/
theorem ordinaryProjection_measurePreserving :
    MeasurePreserving (Prod.fst : LiftDomain 1 → ℝ^3) (liftMeasure 1) volume :=
  measurePreserving_fst

/-- The angle-constant lift of spatial L² into L² of the cylinder of period one, an isometry
because the angle has total mass one. -/
@[expose] def ordinaryLift : EulerMeanSolenoidal.L2 →ₗᵢ[ℝ] LiftL2 1 :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst ordinaryProjection_measurePreserving

/-- The lift of a spatial field is almost everywhere the field of the spatial coordinate. -/
theorem ordinaryLift_ae (u : EulerMeanSolenoidal.L2) :
    ordinaryLift u =ᵐ[liftMeasure 1] fun x : LiftDomain 1 ↦ u x.1 :=
  Lp.coeFn_compMeasurePreserving u ordinaryProjection_measurePreserving

/-- Every cylinder translation acts through its spatial component on this embedding. -/
private theorem ordinaryLift_translation (a : LiftDomain 1) (u : EulerMeanSolenoidal.L2) :
    Euler.LiftedGradientSpace.translation 1 a (ordinaryLift u) =
      ordinaryLift (EulerMeanSolenoidal.translation a.1 u) := by
  apply Lp.ext
  filter_upwards [Euler.LiftedGradientSpace.translation_ae 1 a (ordinaryLift u),
    (measurePreserving_translation 1 a).quasiMeasurePreserving.ae (ordinaryLift_ae u),
    ordinaryLift_ae (EulerMeanSolenoidal.translation a.1 u),
    ordinaryProjection_measurePreserving.quasiMeasurePreserving.ae
      (EulerMeanSolenoidal.translation_ae a.1 u)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  rfl

/-- A smooth cylinder field restricts to a smooth ordinary field at every fixed angle. -/
private theorem smooth_angle_slice (g : LiftDomain 1 → ℝ^3)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift 1 g x)) (θ : AddCircle (1 : ℝ)) :
    ContDiff ℝ ∞ (fun x : ℝ^3 ↦ g (x, θ)) := by
  have hi : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ (x, (0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  simpa [Function.comp_def, localFieldLift] using (hg (0, θ)).comp hi

/-- A smooth representative of the lift gives, by Fubini, a smooth spatial representative. -/
theorem exists_smooth_of_lift (u : EulerMeanSolenoidal.L2) (g : LiftDomain 1 → ℝ^3)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift 1 g x))
    (hrep : (ordinaryLift u : LiftDomain 1 → ℝ^3) =ᵐ[liftMeasure 1] g) :
    ∃ f : ℝ^3 → ℝ^3, ContDiff ℝ ∞ f ∧ (u : ℝ^3 → ℝ^3) =ᵐ[volume] f := by
  have heq : (fun x : LiftDomain 1 ↦ u x.1) =ᵐ[liftMeasure 1] g :=
    (ordinaryLift_ae u).symm.trans hrep
  have hswap : ∀ᵐ z : AddCircle (1 : ℝ) × ℝ^3
      ∂(volume : Measure (AddCircle (1 : ℝ))).prod (volume : Measure ℝ^3),
      u z.2 = g (z.2, z.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae heq
  have hsections : ∀ᵐ θ : AddCircle (1 : ℝ) ∂volume,
      (u : ℝ^3 → ℝ^3) =ᵐ[volume] fun x ↦ g (x, θ) :=
    Measure.ae_ae_of_ae_prod hswap
  obtain ⟨θ, hθ⟩ := hsections.exists
  exact ⟨fun x ↦ g (x, θ), smooth_angle_slice g hg θ, hθ⟩

end Euler.MeanOrdinaryLift

end

end

section

/-! ## Smooth representatives from smooth `L²` translation orbits -/

noncomputable section


namespace Euler.MeanSmoothRepresentative

open MeasureTheory EulerMeanSolenoidal Euler.MeanOrdinaryLift Euler.LiftedGradientSpace
  Euler.SpatialSobolevInverse Euler.CylinderSobolev Euler.PressureSpatialRegularity
open scoped ContDiff

/-- The spatial translation orbit `a ↦ u(· + a)` of an L² field is smooth. -/
abbrev SmoothOrbit (u : EulerMeanSolenoidal.L2) : Prop :=
  ContDiff ℝ ∞ (fun a : ℝ^3 ↦ EulerMeanSolenoidal.translation a u)

/-- The strong directional derivative of an L² field along `v`, from its translation orbit. -/
def orbitDerivative (u : EulerMeanSolenoidal.L2) (v : ℝ^3) : EulerMeanSolenoidal.L2 :=
  fderiv ℝ (fun a : ℝ^3 ↦ EulerMeanSolenoidal.translation a u) 0 v

/-- An orbit derivative is itself a translated field, at every base point. -/
theorem orbitDerivative_translation (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u)
    (v a : ℝ^3) :
    EulerMeanSolenoidal.translation a (orbitDerivative u v) =
      fderiv ℝ (fun b : ℝ^3 ↦ EulerMeanSolenoidal.translation b u) a v := by
  have H := Euler.IsometricAction.hasFDerivAt_all EulerMeanSolenoidal.translation
    EulerMeanSolenoidal.translation_add u
    (fderiv ℝ (fun b : ℝ^3 ↦ EulerMeanSolenoidal.translation b u) 0)
    ((hu.differentiable (by simp) (0 : ℝ^3)).hasFDerivAt) a
  exact (congrArg (fun D : ℝ^3 →L[ℝ] EulerMeanSolenoidal.L2 ↦ D v) H.fderiv).symm

/-- Strong directional derivatives of fields with smooth orbit again have smooth orbit. -/
theorem orbitDerivative_smooth (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) (v : ℝ^3) :
    SmoothOrbit (orbitDerivative u v) := by
  have heq : (fun a : ℝ^3 ↦ EulerMeanSolenoidal.translation a (orbitDerivative u v)) =
      fun a : ℝ^3 ↦ fderiv ℝ (fun b : ℝ^3 ↦ EulerMeanSolenoidal.translation b u) a v :=
    funext fun a ↦ orbitDerivative_translation u hu v a
  change ContDiff ℝ ∞ _
  rw [heq]
  exact (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The translation orbit along `v` has derivative `orbitDerivative u v` at zero. -/
theorem orbitDerivative_hasDerivAt (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) (v : ℝ^3) :
    HasDerivAt (fun t : ℝ ↦ EulerMeanSolenoidal.translation (t • v) u)
    (orbitDerivative u v) 0 := by
  have H := (hu.differentiable (by simp) (0 : ℝ^3)).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  simpa only [Function.comp_def, orbitDerivative] using H.comp_hasDerivAt_of_eq (0 : ℝ) ht (by simp)

/-- The lift has as derivative along a cylinder tangent vector the lift of the orbit derivative
along its spatial part. -/
private theorem ordinaryLift_hasDerivAt (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u)
    (a : LiftTangent) :
    HasDerivAt
      (fun t : ℝ ↦ Euler.LiftedGradientSpace.translation 1 (translationPath 1 a t)
          (ordinaryLift u))
      (ordinaryLift (orbitDerivative u a.1)) 0 := by
  have H := ordinaryLift.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (orbitDerivative_hasDerivAt u hu a.1)
  have heq :
      (fun t : ℝ ↦ Euler.LiftedGradientSpace.translation 1 (translationPath 1 a t)
          (ordinaryLift u))
          =
      fun t : ℝ ↦ ordinaryLift (EulerMeanSolenoidal.translation (t • a.1) u) := by
    funext t
    exact ordinaryLift_translation (translationPath 1 a t) u
  rw [heq]
  exact H

/-- The cylinder spatial jet of order `s` of the lift, built from the orbit derivatives. -/
@[expose] def ordinarySpatialJet (s : ℕ) (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    SpatialJet 1 standardDirection s (ordinaryLift u) :=
  match s with
  | 0 => .zero (ordinaryLift u)
  | n+1 => .succ
      (fun i ↦ ordinaryLift (orbitDerivative u (standardDirection i).1))
      (fun i ↦ ordinarySpatialJet n (orbitDerivative u (standardDirection i).1)
        (orbitDerivative_smooth u hu (standardDirection i).1))
      (fun i ↦ by exact ordinaryLift_hasDerivAt u hu (standardDirection i))

/-- An L² field with smooth translation orbit has a smooth representative on ℝ³. -/
theorem exists_smooth_representative (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    ∃ f : ℝ^3 → ℝ^3, ContDiff ℝ ∞ f ∧ (u : ℝ^3 → ℝ^3) =ᵐ[volume] f := by
  obtain ⟨g, hg, hrep⟩ := Euler.SmoothPressureRepresentative.exists_smooth_representative
    1 (ordinaryLift u) (fun s ↦ ordinarySpatialJet s u hu)
  exact exists_smooth_of_lift u g hg hrep

/-- The smooth representative of an L² field with smooth translation orbit. It is unique among
continuous representatives, so the choice does not matter. -/
@[expose] def representative (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) : ℝ^3 → ℝ^3 :=
  Classical.choose (exists_smooth_representative u hu)

/-- The representative is smooth. -/
theorem representative_smooth (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    ContDiff ℝ ∞ (representative u hu) :=
  (Classical.choose_spec (exists_smooth_representative u hu)).1

/-- The representative agrees almost everywhere with the field. -/
theorem representative_ae (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    (u : ℝ^3 → ℝ^3) =ᵐ[volume] representative u hu :=
  (Classical.choose_spec (exists_smooth_representative u hu)).2

/-- Any continuous representative is the smooth representative. -/
theorem representative_unique (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u)
    (f : ℝ^3 → ℝ^3) (hf : Continuous f) (hrep : (u : ℝ^3 → ℝ^3) =ᵐ[volume] f) :
    representative u hu = f :=
  Measure.eq_of_ae_eq ((representative_ae u hu).symm.trans hrep)
    (representative_smooth u hu).continuous hf

end Euler.MeanSmoothRepresentative

end

end
