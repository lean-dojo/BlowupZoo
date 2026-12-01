/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Mollification.Cover.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Fubini for cylinder mollification

The Euclidean cover of the lifted cylinder lets a Euclidean bump act on functions on the
cylinder. Integrating the classical convolution over a set of finite measure gives the same
answer as integrating the L² mollifier; the key step is Fubini on the product of the set and
the kernel support. Since sets of finite measure separate L² classes, the L² mollification
equals the classical convolution almost everywhere.

## Main results

* `Euler.CoverMollificationFubini.setIntegral_cylinderConvolution`
* `Euler.CoverMollificationFubini.ae_eq_cylinderConvolution_of_setIntegrals`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CoverMollificationFubini

open MeasureTheory Euler.CylinderCoordinates Euler.CoverMollification Euler.LiftedGradientSpace
open scoped ENNReal ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The elementary L²-to-L¹ bound on an arbitrary finite-measure set. -/
private theorem finite_set_integral_norm_le (f : LiftDomain period → ℝ^3)
    (hf : MemLp f 2 (liftMeasure period)) (K : Set (LiftDomain period))
    (hK : liftMeasure period K < ⊤) :
    (∫ x in K, ‖f x‖ ∂liftMeasure period) ≤
      (eLpNorm f 2 (liftMeasure period)).toReal * (liftMeasure period K).toReal ^ (1/2 : ℝ) := by
  have hA := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (1 : ℝ≥0∞)) (q := 2)
    (by norm_num) (hf.restrict K).aestronglyMeasurable
  norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, one_div, inv_one,
        Measure.restrict_apply_univ] at hA
  have hB : eLpNorm f 2 ((liftMeasure period).restrict K) * (liftMeasure period K)^(1/2 : ℝ) ≤
      eLpNorm f 2 (liftMeasure period) * (liftMeasure period K)^(1/2 : ℝ) :=
    mul_le_mul' (eLpNorm_mono_measure f (Measure.restrict_le_self (s := K))) le_rfl
  have hfin : eLpNorm f 2 (liftMeasure period) * (liftMeasure period K) ^
      (1 / 2 : ℝ) ≠ ⊤ := by finiteness
  have hC := ENNReal.toReal_mono hfin (hA.trans hB)
  rw [integral_norm_eq_lintegral_eNorm (hf.restrict K).aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm (hf.restrict K).aestronglyMeasurable]
  convert hC using 1
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]

/-- The convolution kernel is jointly integrable over the kernel variable and any finite
cylinder set. -/
private theorem kernel_integrable_prod (φ : ContDiffBump (0 : ℝ^4)) (U : LiftL2 period)
    (K : Set (LiftDomain period)) (hK : liftMeasure period K < ⊤) :
    Integrable (fun p : ℝ^4 × LiftDomain period ↦
      φ.normed volume p.1 • U (p.2 - euclideanCover period p.1))
      ((volume : Measure (ℝ^4)).prod ((liftMeasure period).restrict K)) := by
  have : Fact (liftMeasure period K < ⊤) := ⟨hK⟩
  have hmap : Measurable
      (fun p : ℝ^4 × LiftDomain period ↦ p.2 - euclideanCover period p.1) :=
    (continuous_snd.sub ((euclideanCover_continuous period).comp continuous_fst)).measurable
  have hsm : StronglyMeasurable (fun p : ℝ^4 × LiftDomain period ↦
      φ.normed volume p.1 • U (p.2 - euclideanCover period p.1)) :=
    ((φ.contDiff_normed (n := (⊤ : ℕ∞))).continuous.comp continuous_fst).stronglyMeasurable.smul
      ((Lp.stronglyMeasurable U).comp_measurable hmap)
  have hshift (y : ℝ^4) : MemLp (fun x ↦ U (x - euclideanCover period y)) 2
      (liftMeasure period) := by
    convert! (Lp.memLp U).comp_measurePreserving
      (measurePreserving_translation period (-euclideanCover period y)) using 1
  apply (integrable_prod_iff hsm.aestronglyMeasurable).2
  constructor
  · filter_upwards [] with y
    have hint : Integrable (fun x ↦ U (x-euclideanCover period y))
        ((liftMeasure period).restrict K) :=
      ((hshift y).restrict K).integrable (by norm_num)
    exact hint.smul (φ.normed volume y)
  · have hbound (y : ℝ^4) :
      (∫ x in K, ‖φ.normed volume y • U (x - euclideanCover period y)‖ ∂liftMeasure period) ≤
        ‖φ.normed volume y‖ * (‖U‖ * (liftMeasure period K).toReal ^ (1/2 : ℝ)) := by
      simp only [norm_smul, integral_const_mul]
      have he : eLpNorm (fun x ↦ U (x - euclideanCover period y)) 2 (liftMeasure period) =
          eLpNorm U 2 (liftMeasure period) := by
        simpa only [Function.comp_def, sub_eq_add_neg] using
          eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) (Lp.aestronglyMeasurable U)
            (measurePreserving_translation period (-euclideanCover period y))
      have h := finite_set_integral_norm_le period _ (hshift y) K hK
      rw [he, ← Lp.norm_def] at h
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    exact (φ.integrable_normed.norm.mul_const
          (‖U‖ * (liftMeasure period K).toReal ^ (1 / 2 : ℝ))).mono'
      hsm.norm.integral_prod_right'.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
        exact hbound y))

/-- The classical cylinder convolution is integrable on each finite-measure set. -/
private theorem cylinderConvolution_integrableOn (φ : ContDiffBump (0 : ℝ^4)) (U : LiftL2 period)
    (K : Set (LiftDomain period)) (hK : liftMeasure period K < ⊤) :
    IntegrableOn (cylinderConvolution period φ U) K (liftMeasure period) := by
  exact (kernel_integrable_prod period φ U K hK).integral_prod_right

/-- The Fubini identity on every finite cylinder set. -/
private theorem setIntegral_cylinderConvolution (φ : ContDiffBump (0 : ℝ^4)) (U : LiftL2 period)
    (K : Set (LiftDomain period)) (hK : liftMeasure period K < ⊤) :
    (∫ x in K, cylinderConvolution period φ U x ∂liftMeasure period) =
      ∫ y : ℝ^4, φ.normed volume y •
        (∫ x in K, U (x-euclideanCover period y) ∂liftMeasure period) := by
  have h := integral_integral_swap (f := fun (y : ℝ^4) (x : LiftDomain period) ↦
      φ.normed volume y • U (x-euclideanCover period y))
    (μ := (volume : Measure (ℝ^4))) (ν := (liftMeasure period).restrict K)
    (kernel_integrable_prod period φ U K hK)
  change (∫ x in K, ∫ y : ℝ^4, φ.normed volume y •
        U (x-euclideanCover period y) ∂volume ∂liftMeasure period) = _
  rw [← h]
  simp only [integral_smul]

/-- Equality of finite-set integrals identifies a Bochner L² mollifier with the classical
smooth field. -/
theorem ae_eq_cylinderConvolution_of_setIntegrals (φ : ContDiffBump (0 : ℝ^4))
    (U V : LiftL2 period)
    (hV : ∀ K : Set (LiftDomain period), MeasurableSet K → liftMeasure period K < ⊤ →
      (∫ x in K, V x ∂liftMeasure period) =
        ∫ y : ℝ^4, φ.normed volume y •
            (∫ x in K, U (x-euclideanCover period y) ∂liftMeasure period)) :
    (V : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] cylinderConvolution period φ U := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro K _ hK
    have : Fact (liftMeasure period K < ⊤) := ⟨hK⟩
    exact ((Lp.memLp V).restrict K).integrable (by norm_num)
  · intro K _ hK
    exact cylinderConvolution_integrableOn period φ U K hK
  · intro K hK hfin
    exact (hV K hK hfin).trans (setIntegral_cylinderConvolution period φ U K hfin).symm

end Euler.CoverMollificationFubini

end
