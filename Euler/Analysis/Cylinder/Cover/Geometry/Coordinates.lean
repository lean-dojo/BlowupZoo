/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Lifted.GradientSpace
public import Euler.Analysis.Sobolev.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import PDE.Common.Euclidean.SpaceTime
import PDE.Spaces.Sobolev.Calculus.Slicing.Coordinate

/-!
# Euclidean coordinates for the cylinder

`coordinateEquiv` identifies `ℝ⁴`, with the angle as coordinate `0`, and the cover `ℝ³ × ℝ` by a
measure-preserving linear equivalence. It is LeanPDE's space-first split
`PDE.Common.spaceTimeContinuousLinearEquiv 3`, and its measure preservation comes from LeanPDE's
coordinate slicing. Composed with the covering map it gives `euclideanCover`,
which is measure-preserving on each fundamental strip. The chart measure covers six consecutive
strips, enough to contain the band `|z₀| ≤ 2P`, and the L² norm of a periodic lift over it is
`6^{1/2}` times the cylinder norm.

## Main definitions

* `coordinateEquiv`: the coordinate isomorphism, continuous in both directions; euclidean
  coordinate zero is the angle and coordinates one through three are spatial
* `coordinateLinearEquiv`: the same isomorphism as a linear equivalence
* `fundamentalMeasure`: a fundamental strip in the real covering space
* `euclideanCover`: euclidean coordinates for the quotient covering map
* `stripMeasure`: euclidean measure restricted to one fundamental angular strip
* `chartMeasure`: the sum of the measures of six consecutive fundamental strips

## Main results

* `euclideanCover_continuous`: the Euclidean cover is continuous
* `euclideanCover_add`: the Euclidean cover is additive
* `coordinateEquiv_fundamental_measurePreserving`: the coordinate equivalence is measure-preserving
  between fundamental strips
* `euclideanCover_fundamental_measurePreserving`: the Euclidean cover is measure-preserving on each
  fundamental strip
* `memLp_cover`: square integrability of cylinder fields transfers to their Euclidean periodic lifts
  on each strip
* `chartSupport_cover`: the band `|z₀| ≤ 2P` is covered by six consecutive strips
* `euclideanCover_chart_measurePreserving`: the finite chart cover has exactly six times the
  cylinder measure
* `eLpNorm_cover_chart`: the L² norm of the periodic lift over the chart measure is `6^{1/2}` times
  the cylinder norm

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

namespace Euler.CylinderCoordinates

open MeasureTheory Euler.LiftedGradientSpace
open scoped ContDiff ENNReal NNReal Topology SchwartzMap

/-- The coordinate isomorphism, continuous in both directions: euclidean coordinate zero is the
angle and coordinates one through three are spatial. -/
@[expose] noncomputable def coordinateEquiv : ℝ^4 ≃L[ℝ] LiftTangent :=
  PDE.Common.spaceTimeContinuousLinearEquiv 3

/-- The coordinate isomorphism as a linear equivalence. -/
@[expose] noncomputable def coordinateLinearEquiv : ℝ^4 ≃ₗ[ℝ] LiftTangent :=
  coordinateEquiv.toLinearEquiv

/-- Formula for the Euclidean coordinates of a point in `ℝ⁴`. -/
@[simp] theorem coordinateEquiv_apply (z : ℝ^4) :
    coordinateEquiv z = (WithLp.toLp 2 (fun i : Fin 3 ↦ z i.succ), z 0) := by rfl

/-- Formula for the inverse Euclidean coordinates. -/
@[simp] theorem coordinateEquiv_symm_apply (p : LiftTangent) :
    coordinateEquiv.symm p = WithLp.toLp 2 (Fin.cons p.2 (fun i ↦ p.1 i)) := by rfl

/-- The coordinate change preserves the product Lebesgue measure exactly. -/
private theorem coordinateEquiv_measurePreserving :
    MeasurePreserving coordinateEquiv (volume : Measure (ℝ^4))
      ((volume : Measure (ℝ^3)).prod (volume : Measure ℝ)) := by
  have h := SobolevSpace.Slices.measurePreserving_coordinateMeasurableEquiv (n := 3) 0
  rw [Measure.volume_eq_prod] at h
  convert h using 1
  exact funext fun z ↦ (SobolevSpace.Slices.coordinateMeasurableEquiv_apply 0 z).symm

variable (period : ℝ) [Fact (0 < period)]

/-- A fundamental strip in the real covering space. -/
noncomputable def fundamentalMeasure (a : ℝ) : Measure LiftTangent :=
  (volume : Measure (ℝ^3)).prod (volume.restrict (Set.Ioc a (a + period)))

/-- Covering coordinates restricted to one period preserve the cylinder's measure. -/
private theorem covering_fundamental_measurePreserving (a : ℝ) :
    MeasurePreserving (coveringMap period) (fundamentalMeasure period a) (liftMeasure period) :=
  (MeasurePreserving.id (μ := (volume : Measure (ℝ^3)))).prod
      (AddCircle.measurePreserving_mk period a)

/-- Euclidean coordinates for the quotient covering map. -/
@[expose] noncomputable def euclideanCover : ℝ^4 → LiftDomain period :=
  coveringMap period ∘ coordinateEquiv

omit [Fact (0 < period)] in
/-- The Euclidean cover is continuous. -/
theorem euclideanCover_continuous : Continuous (euclideanCover period) :=
  (continuous_fst.prodMk ((AddCircle.continuous_mk' period).comp continuous_snd)).comp
    coordinateEquiv.continuous

omit [Fact (0 < period)] in
/-- The Euclidean cover is additive. -/
theorem euclideanCover_add (x y : ℝ^4) :
    euclideanCover period (x + y) = euclideanCover period x + euclideanCover period y := by rfl

/-- Euclidean measure restricted to one fundamental angular strip. -/
@[expose] noncomputable def stripMeasure (a : ℝ) : Measure (ℝ^4) :=
  volume.restrict {z : ℝ^4 | z 0 ∈ Set.Ioc a (a + period)}

omit [Fact (0 < period)] in
/-- The coordinate equivalence is measure-preserving between fundamental strips. -/
private theorem coordinateEquiv_fundamental_measurePreserving (a : ℝ) :
    MeasurePreserving coordinateEquiv (stripMeasure period a) (fundamentalMeasure period a) := by
  have hm : MeasurableSet ((Set.univ : Set (ℝ^3)) ×ˢ Set.Ioc a (a + period)) :=
    MeasurableSet.univ.prod measurableSet_Ioc
  have h := coordinateEquiv_measurePreserving.restrict_preimage hm
  have he : coordinateEquiv ⁻¹' ((Set.univ : Set (ℝ^3)) ×ˢ Set.Ioc a (a + period)) =
      {z : ℝ^4 | z 0 ∈ Set.Ioc a (a + period)} := by
    ext z
    simp
  rw [he] at h
  simpa only [stripMeasure, fundamentalMeasure, ← Measure.prod_restrict,
    Measure.restrict_univ] using h

/-- The Euclidean cover is measure-preserving on each fundamental strip. -/
private theorem euclideanCover_fundamental_measurePreserving (a : ℝ) :
    MeasurePreserving (euclideanCover period) (stripMeasure period a) (liftMeasure period) :=
  (covering_fundamental_measurePreserving period a).comp
    (coordinateEquiv_fundamental_measurePreserving period a)

/-- Square integrability of cylinder fields transfers to their Euclidean periodic lifts on each
strip. -/
theorem memLp_cover {F : Type*} [NormedAddCommGroup F]
    (f : LiftDomain period → F) (hf : MemLp f 2 (liftMeasure period)) (a : ℝ) :
    MemLp (f ∘ euclideanCover period) 2 (stripMeasure period a) :=
  hf.comp_measurePreserving (euclideanCover_fundamental_measurePreserving period a)

/-- The sum of the measures of six consecutive fundamental strips. -/
noncomputable def chartMeasure : Measure (ℝ^4) :=
  Measure.sum (fun i : Fin 6 ↦ stripMeasure period (((i : ℝ) - 3) * period))

/-- The band `|z₀| ≤ 2P` is covered by six consecutive strips. -/
private theorem chartSupport_cover : ({z : ℝ^4 | |z 0| ≤ 2 * period}) ⊆
    ⋃ i : Fin 6, {z : ℝ^4 | z 0 ∈
      Set.Ioc (((i : ℝ)-3)*period) ((((i : ℝ)-3)*period)+period)} := by
  intro z hz
  have hT : 0 < period := Fact.out
  have hz' := abs_le.1 (show |z 0| ≤ 2 * period from hz)
  by_cases h₀ : z 0 ≤ -2 * period
  · apply Set.mem_iUnion.2 ⟨0, ?_⟩
    norm_num
    constructor <;> linarith
  by_cases h₁ : z 0 ≤ -period
  · apply Set.mem_iUnion.2 ⟨1, ?_⟩
    norm_num
    constructor <;> linarith
  by_cases h₂ : z 0 ≤ 0
  · apply Set.mem_iUnion.2 ⟨2, ?_⟩
    norm_num
    constructor <;> linarith
  by_cases h₃ : z 0 ≤ period
  · apply Set.mem_iUnion.2 ⟨3, ?_⟩
    norm_num
    constructor <;> linarith
  · apply Set.mem_iUnion.2 ⟨4, ?_⟩
    norm_num
    constructor <;> linarith

/-- Volume on the band is dominated by the chart measure. -/
private theorem chartSupport_measure_le :
    volume.restrict (({z : ℝ^4 | |z 0| ≤ 2 * period})) ≤ chartMeasure period :=
  (Measure.restrict_mono_set volume (chartSupport_cover period)).trans Measure.restrict_iUnion_le

/-- The finite chart cover has exactly six times the cylinder measure. -/
private theorem euclideanCover_chart_measurePreserving :
    MeasurePreserving (euclideanCover period) (chartMeasure period)
      ((6 : ℝ≥0∞) • liftMeasure period) := by
  have hm := (euclideanCover_fundamental_measurePreserving period 0).measurable
  refine ⟨hm, ?_⟩
  rw [chartMeasure, Measure.sum_fintype, Measure.map_finset_sum' hm.aemeasurable]
  simp only [(euclideanCover_fundamental_measurePreserving period _).map_eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul ℝ≥0∞ 6 (liftMeasure period)).symm

/-- The L² norm of the periodic lift over the chart measure is `6^{1/2}` times the cylinder norm. -/
private theorem eLpNorm_cover_chart {F : Type*} [NormedAddCommGroup F]
    (f : LiftDomain period → F) (hf : AEStronglyMeasurable f (liftMeasure period)) :
    eLpNorm (f ∘ euclideanCover period) 2 (chartMeasure period) =
      (6 : ℝ≥0∞) ^ (1/2 : ℝ) * eLpNorm f 2 (liftMeasure period) := by
  rw [eLpNorm_comp_measurePreserving (hf.smul_measure _)
    (euclideanCover_chart_measurePreserving period)]
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num) f 6 hf]
  norm_num

/-- A measurable localized lift is controlled by the cylinder norm, with explicit
chart multiplicity. Measurability is needed because `eLpNorm` is infinite for
functions that are not almost everywhere strongly measurable. -/
private theorem eLpNorm_localized_le {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (f : LiftDomain period → F) (hf : AEStronglyMeasurable f (liftMeasure period))
    (g : ℝ^4 → G) (hg : StronglyMeasurable g)
    (hsupp : Function.support g ⊆ ({z : ℝ^4 | |z 0| ≤ 2 * period}))
    (B : ℝ≥0) (hb : ∀ z, ‖g z‖ ≤ B * ‖f (euclideanCover period z)‖) :
    eLpNorm g 2 volume ≤ (B : ℝ≥0∞) * (6 : ℝ≥0∞) ^ (1/2 : ℝ) *
      eLpNorm f 2 (liftMeasure period) := by
  rw [← eLpNorm_restrict_eq_of_support_subset hg.aestronglyMeasurable hsupp]
  calc
    _ ≤ eLpNorm g 2 (chartMeasure period) := eLpNorm_mono_measure g (chartSupport_measure_le period)
    _ ≤ (B : ℝ≥0∞) * eLpNorm (f ∘ euclideanCover period) 2 (chartMeasure period) :=
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hg.aestronglyMeasurable
        (Filter.Eventually.of_forall hb) 2
    _ = _ := by rw [eLpNorm_cover_chart period f hf, mul_assoc]

/-- The localized-lift estimate as an inequality between ordinary real L² norms. -/
theorem localized_L2_le {F : Type*} [NormedAddCommGroup F]
    (f : LiftDomain period → F) (hf : MemLp f 2 (liftMeasure period))
    (g : 𝓢(ℝ^4, ℂ))
    (hsupp : Function.support g ⊆ ({z : ℝ^4 | |z 0| ≤ 2 * period}))
    (B : ℝ≥0) (hb : ∀ z, ‖g z‖ ≤ B * ‖f (euclideanCover period z)‖) :
    ‖g.toLp 2‖ ≤ (B : ℝ) * (6 : ℝ) ^ (1/2 : ℝ) * ‖hf.toLp f‖ := by
  have h := eLpNorm_localized_le period f hf.aestronglyMeasurable g
    g.continuous.stronglyMeasurable hsupp B hb
  have hfin : (B : ℝ≥0∞) * (6 : ℝ≥0∞) ^ (1/2 : ℝ) *
      eLpNorm f 2 (liftMeasure period) ≠ ⊤ := by
    finiteness
  have hreal := ENNReal.toReal_mono hfin h
  simpa only [SchwartzMap.norm_toLp, Lp.norm_toLp, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat] using hreal

end Euler.CylinderCoordinates

end

end
