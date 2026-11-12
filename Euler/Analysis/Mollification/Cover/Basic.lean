/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Cover.Geometry.Coordinates
import Euler.Analysis.Cylinder.Lifted.GradientSpace
public import Euler.Analysis.Mollification.Cylinder.SetIntegralL2
import Euler.Analysis.Sobolev.Basic
import Euler.Analysis.Transport.L2.Metric

/-!
# Euclidean mollification on the cylinder cover

The map `euclideanCover` sends `EuclideanSpace ℝ (Fin 4)` onto the lifted cylinder
`ℝ^3 × AddCircle period` as an additive homomorphism. A Euclidean bump then convolves a
locally integrable function on the cylinder, either upstairs on the cover or directly on the
cylinder. The two convolutions agree along the cover, and both are smooth. These classical
representatives are what the L² mollifiers are compared against.

## Main definitions

* `Euler.CoverMollification.coverConvolution`: convolution of the periodic lift on the cover.
* `Euler.CoverMollification.cylinderConvolution`: the same convolution on the cylinder.

## Main results

* `Euler.CoverMollification.cylinderConvolution_cover`
* `Euler.CoverMollification.cylinderConvolution_smooth`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CoverMollification

open MeasureTheory Euler.CylinderCoordinates Euler.LiftedGradientSpace Euler.MetricTransport
open scoped ContDiff ENNReal Convolution Topology

variable (period : ℝ) [Fact (0 < period)]

omit [Fact (0 < period)] in
/-- Every point of the lifted cylinder has a Euclidean preimage. -/
private theorem euclideanCover_surjective : Function.Surjective (euclideanCover period) := by
  intro x
  obtain ⟨v, hv⟩ := (coveringMap_isOpenQuotient period).surjective x
  refine ⟨coordinateEquiv.symm v, ?_⟩
  simpa only [euclideanCover, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hv

section Integrability
variable {F : Type*} [NormedAddCommGroup F]

/-- L² cylinder fields have locally integrable periodic lifts to the Euclidean covering space. -/
private theorem locallyIntegrable_cover (f : LiftDomain period → F)
    (hf : MemLp f 2 (liftMeasure period)) :
    LocallyIntegrable (f ∘ euclideanCover period) (volume : Measure (ℝ^4)) := by
  intro x
  have hT : 0 < period := Fact.out
  let a : ℝ := x 0 - period/2
  have hsubset : Metric.ball x (period/4) ⊆ {z : ℝ^4 | z 0 ∈ Set.Ioc a (a+period)} := by
    intro z hz
    have hd : ‖z-x‖ < period/4 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hc : |z 0-x 0| ≤ ‖z-x‖ := PiLp.norm_apply_le (z-x) 0
    have hh := abs_le.mp (hc.trans hd.le)
    change a < z 0 ∧ z 0 ≤ a+period
    dsimp [a]
    constructor <;> linarith
  have hmeasure : (volume : Measure (ℝ^4)).restrict (Metric.ball x (period / 4)) ≤
      stripMeasure period a :=
    Measure.restrict_mono hsubset le_rfl
  have hb : MemLp (f ∘ euclideanCover period) 2
      ((volume : Measure (ℝ^4)).restrict (Metric.ball x (period/4))) :=
    MemLp.mono_measure hmeasure (memLp_cover period f hf a)
  have : Fact ((volume : Measure (ℝ^4)) (Metric.ball x (period / 4)) < ⊤) :=
      ⟨measure_ball_lt_top⟩
  exact ⟨Metric.ball x (period / 4), Metric.ball_mem_nhds x (by positivity),
        hb.integrable (by norm_num)⟩

end Integrability

section Convolution
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Euclidean convolution of the periodic lift with a normalized compact bump. -/
noncomputable def coverConvolution (φ : ContDiffBump (0 : ℝ^4))
    (f : LiftDomain period → F) : ℝ^4 → F :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f ∘ euclideanCover period)

/-- The same convolution defined directly on the cylinder, with the usual negative translation. -/
@[expose] noncomputable def cylinderConvolution (φ : ContDiffBump (0 : ℝ^4))
    (f : LiftDomain period → F) (x : LiftDomain period) : F :=
  ∫ y : ℝ^4, φ.normed volume y • f (x - euclideanCover period y)

omit [Fact (0 < period)] [CompleteSpace F] in
/-- The cylinder convolution pulled back along the cover is the convolution on the cover. -/
private theorem cylinderConvolution_cover (φ : ContDiffBump (0 : ℝ^4)) (f : LiftDomain period → F)
    (z : ℝ^4) :
    cylinderConvolution period φ f (euclideanCover period z) = coverConvolution period φ f z := by
  rfl

omit [CompleteSpace F] in
/-- The classical covering-space convolution is C∞. -/
private theorem coverConvolution_smooth (φ : ContDiffBump (0 : ℝ^4)) (f : LiftDomain period → F)
    (hf : MemLp f 2 (liftMeasure period)) : ContDiff ℝ ∞ (coverConvolution period φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (φ.contDiff_normed (n := (⊤ : ℕ∞))) (locallyIntegrable_cover period f hf)

omit [CompleteSpace F] in
/-- The convolution descends to a C∞ cylinder field in the local covering coordinates. -/
theorem cylinderConvolution_smooth (φ : ContDiffBump (0 : ℝ^4)) (f : LiftDomain period → F)
    (hf : MemLp f 2 (liftMeasure period)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (cylinderConvolution period φ f) x) := by
  intro x
  obtain ⟨z, hz⟩ := euclideanCover_surjective period x
  have he : localFieldLift period (cylinderConvolution period φ f) x =
      fun v ↦ coverConvolution period φ f (z + coordinateEquiv.symm v) := by
    funext v
    rw [← cylinderConvolution_cover, euclideanCover_add, hz]
    congr 1
  rw [he]
  exact (coverConvolution_smooth period φ f hf).comp
      (contDiff_const.add coordinateEquiv.symm.contDiff)

end Convolution
end Euler.CoverMollification

end
