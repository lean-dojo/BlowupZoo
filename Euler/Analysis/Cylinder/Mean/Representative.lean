/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Mean.Spatial
public import Euler.Analysis.Cylinder.Angle.Average.Representative

/-!
# The spatial mean of continuous representatives

For an H³ cylinder field with continuous representative `f`, the spatial mean is represented by the
normalized angular integral `rawMean P f y = P⁻¹ ∫₀ᴾ f (y, s) ds`.

## Main definitions

* `rawMean`: the normalized angular integral `P⁻¹ ∫₀ᴾ f (y, s) ds`

## Main results

* `continuous_memLp_of_lift`: a continuous constant-angle field is spatially L² whenever its
  cylinder lift is L²
* `rawMean_continuous`: the angular integral of a continuous field is continuous
* `average_ae_rawMean`: the angular average is represented by the angular integral
* `rawMean_memLp`: the angular integral is square integrable on ℝ³
* `mean_ae_rawMean`: the spatial L² mean has the normalized angular integral as its representative

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSpatialMean

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderSpatialEmbedding
  Euler.CylinderAngleAverage Euler.CylinderSobolevSpace Euler.SobolevPointEvaluation

variable (P : ℝ) [Fact (0 < P)]

/-- A continuous constant-angle field is spatially L² whenever its cylinder lift is L². -/
private theorem continuous_memLp_of_lift {V : Type*} [NormedAddCommGroup V]
    (g : ℝ^3 → V) (hg : Continuous g)
    (hgl : MemLp (fun z : LiftDomain P ↦ g z.1) 2 (liftMeasure P)) :
    MemLp g 2 (volume : Measure ℝ^3) := by
  have hm : MemLp g 2 (Measure.map (Prod.fst : LiftDomain P → ℝ^3) (liftMeasure P)) :=
    (memLp_map_measure_iff hg.aestronglyMeasurable measurable_fst.aemeasurable).mpr hgl
  change MemLp g 2 (Measure.map Prod.fst
    ((volume : Measure ℝ^3).prod (volume : Measure (AddCircle P)))) at hm
  rw [Measure.map_fst_prod, AddCircle.measure_univ] at hm
  have hP : ENNReal.ofReal P ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Fact.out : 0 < P))
  have hu := hm.smul_measure (c := (ENNReal.ofReal P)⁻¹) (ENNReal.inv_ne_top.mpr hP)
  simpa only [smul_smul, ENNReal.inv_mul_cancel hP ENNReal.ofReal_ne_top, one_smul] using hu

/-- The normalized angular integral `P⁻¹ ∫₀ᴾ f (y, s) ds`. -/
@[expose] def rawMean (f : LiftDomain P → ℝ^3) (y : ℝ^3) : ℝ^3 :=
  P⁻¹ • (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P)))

variable (u : SobolevSpace P 3) (f : LiftDomain P → ℝ^3) (hf : Continuous f)
  (hrep : (value P u : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] f)

include hf hrep

/-- The angular integral of a continuous field is continuous. -/
theorem rawMean_continuous : Continuous (rawMean P f) := by
  have he : rawMean P f = fun y ↦ representative P (sobolevAverage P 3 u) (y,0) := by
    funext y
    exact (pointEvaluation_average_mean P u f hf hrep y 0).symm
  rw [he]
  exact (representative_continuous P (sobolevAverage P 3 u)).comp
    (continuous_id.prodMk continuous_const)

/-- The angular average is represented by the angular integral. -/
theorem average_ae_rawMean :
    (average P (value P u) : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] fun z ↦ rawMean P f z.1 := by
  have he (z : LiftDomain P) : representative P (sobolevAverage P 3 u) z = rawMean P f z.1 := by
    obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective z.2
    have hz : z=(z.1,(θ : AddCircle P)) := by
      apply Prod.ext
      · rfl
      · exact hθ.symm
    rw [hz]
    exact pointEvaluation_average_mean P u f hf hrep z.1 θ
  filter_upwards [representative_ae P (sobolevAverage P 3 u)] with z hz
  exact hz.trans (he z)

/-- The angular integral is square integrable on ℝ³. -/
private theorem rawMean_memLp : MemLp (rawMean P f) 2 (volume : Measure ℝ^3) := by
  apply continuous_memLp_of_lift P (rawMean P f) (rawMean_continuous P u f hf hrep)
  exact (memLp_congr_ae (average_ae_rawMean P u f hf hrep)).mp (Lp.memLp (average P (value P u)))

/-- The spatial L² mean has the normalized angular integral as its representative. -/
theorem mean_ae_rawMean :
    (mean P (value P u) : ℝ^3 → ℝ^3) =ᵐ[volume] rawMean P f := by
  let v : EulerLpTranslation.L2Space ℝ^3 := (rawMean_memLp P u f hf hrep).toLp (rawMean P f)
  have hv : (v : ℝ^3 → ℝ^3) =ᵐ[volume] rawMean P f :=
    (rawMean_memLp P u f hf hrep).coeFn_toLp
  have he : embedding P v = average P (value P u) := by
    apply Lp.ext
    filter_upwards [lift_ae P v,
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ^3))
        (ν := (volume : Measure (AddCircle P)))).ae hv,
      average_ae_rawMean P u f hf hrep] with z hl hm ha
    exact hl.trans (hm.trans ha.symm)
  have hm : mean P (value P u) = v := by
    rw [← mean_average P (value P u), ← he, mean_embedding]
  rw [hm]
  exact hv

end Euler.CylinderSpatialMean
