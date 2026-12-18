/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.Setup
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# An integrable majorant for the paired commutator kernel

Hölder's inequality with exponents `4/3` and `4` controls each kernel
section. Pairing the resulting uniform bound with an `L¹` function also
proves integrability on the product space, so Fubini is applicable.
These results do not assume or construct a singular integral operator.

## Main results

* `section_integrable_and_integral_norm_le`: a uniform bound for each paired section.
* `norm_paired_kernel_le`: the paired kernel estimate.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NavierStokesR3.PairedKernelBound

open ProblemStatement Comparison

/-- The map `y ↦ x - y` preserves Lebesgue measure. -/
private theorem measurePreserving_reflect_translate (x : ℝ^3) :
    MeasurePreserving (fun y : ℝ^3 ↦ x - y) volume volume := by
  have hneg : MeasurePreserving (fun y : ℝ^3 ↦ -y) volume volume :=
    (LinearIsometryEquiv.neg ℝ : ℝ^3 ≃ₗᵢ[ℝ] ℝ^3).measurePreserving
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left volume x).comp hneg

/-- The Hölder triple `3/4 + 1/4 = 1`. -/
private instance fourThirds_four_holder :
    ENNReal.HolderTriple (4 / 3 : ℝ≥0∞) 4 1 where
  inv_add_inv_eq_inv := by
    rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    rw [← one_div (4 : ℝ≥0∞)]
    rw [ENNReal.div_add_div_same]
    norm_num [ENNReal.div_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonnegative constant factors pass through the real comparison norm. -/
private theorem lpNorm_const_smul_of_nonneg {f : ℝ^3 → E} {p : ℝ≥0∞}
    {D : ℝ} (hD : 0 ≤ D) :
    comparisonLpNorm p (fun x ↦ D • f x) = D * comparisonLpNorm p f := by
  change (eLpNorm (D • f) p volume).toReal = D * (eLpNorm f p volume).toReal
  rw [eLpNorm_const_smul, ENNReal.toReal_mul]
  simp [Real.norm_eq_abs, abs_of_nonneg hD]

/-- Hölder for one section dominated by a translated `L^(4/3)` majorant. A single
measurable section is dominated almost everywhere; no jointly measurable extension of that
section is required. -/
private theorem dominated_section_integrable_and_integral_norm_le
    {m k : ℝ^3 → ℝ} {r : ℝ^3 → E} (x : ℝ^3)
    (hm : AEStronglyMeasurable m volume)
    (hk : MemLp k (4 / 3) volume) (hr : MemLp r 4 volume)
    (hbound : ∀ᵐ y ∂volume, ‖m y‖ ≤ k (x - y)) :
    Integrable (fun y ↦ m y • r y) volume ∧
      (∫ y, ‖m y • r y‖) ≤ comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r := by
  have hmk : eLpNorm m (4 / 3) volume ≤ eLpNorm k (4 / 3) volume := by
    calc
      eLpNorm m (4 / 3) volume ≤ eLpNorm (fun y ↦ k (x - y)) (4 / 3) volume :=
        eLpNorm_mono_ae_real hm hbound
      _ = eLpNorm k (4 / 3) volume :=
        eLpNorm_comp_measurePreserving hk.aestronglyMeasurable
          (measurePreserving_reflect_translate x)
  have hbound' : eLpNorm (fun y ↦ m y • r y) 1 volume ≤
      eLpNorm k (4 / 3) volume * eLpNorm r 4 volume :=
    (eLpNorm_smul_le_mul_eLpNorm (𝕜 := ℝ) (p := 4 / 3) (q := 4) (r := 1)
      hm hr.aestronglyMeasurable).trans (mul_le_mul_left hmk _)
  have hmul : MemLp (fun y ↦ m y • r y) 1 volume :=
    (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 <|
      hbound'.trans_lt (ENNReal.mul_lt_top hk.eLpNorm_lt_top hr.eLpNorm_lt_top)
  refine ⟨memLp_one_iff_integrable.mp hmul, ?_⟩
  rw [← MeasureTheory.lpNorm_one_eq_integral_norm hmul.aestronglyMeasurable]
  simpa only [comparisonLpNorm, lpNorm, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hk.eLpNorm_ne_top hr.eLpNorm_ne_top) hbound'

/-- The single-section estimate with an explicit nonnegative constant. -/
theorem dominated_section_integrable_and_integral_norm_le_scaled
    {m k : ℝ^3 → ℝ} {r : ℝ^3 → E} {D : ℝ} (x : ℝ^3)
    (hm : AEStronglyMeasurable m volume)
    (hk : MemLp k (4 / 3) volume) (hr : MemLp r 4 volume)
    (hD : 0 ≤ D) (hbound : ∀ᵐ y ∂volume, ‖m y‖ ≤ D * k (x - y)) :
    Integrable (fun y ↦ m y • r y) volume ∧
      (∫ y, ‖m y • r y‖) ≤ D * comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r := by
  obtain ⟨hint, hnorm⟩ := dominated_section_integrable_and_integral_norm_le
    x hm (hk.const_mul D) hr hbound
  refine ⟨hint, ?_⟩
  have hscale : comparisonLpNorm (4 / 3) (fun y ↦ D * k y) = D * comparisonLpNorm (4 / 3) k :=
    lpNorm_const_smul_of_nonneg hD
  rwa [hscale] at hnorm

/-- Each paired section is Bochner integrable, with a bound
independent of the outer variable. -/
private theorem section_integrable_and_integral_norm_le
    {K : ℝ^3 → ℝ^3 → ℝ} {k : ℝ^3 → ℝ} {r : ℝ^3 → E}
    (hK : Measurable (Function.uncurry K))
    (hk : MemLp k (4 / 3) volume) (hr : MemLp r 4 volume)
    (hbound : ∀ x y, ‖K x y‖ ≤ k (x - y)) (x : ℝ^3) :
    Integrable (fun y ↦ K x y • r y) volume ∧
      (∫ y, ‖K x y • r y‖) ≤ comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r := by
  exact dominated_section_integrable_and_integral_norm_le x
    (hK.comp measurable_prodMk_left).aestronglyMeasurable hk hr
    (Filter.Eventually.of_forall (hbound x))

/-- The paired kernel estimate for vector-valued data. In particular this
applies to complex test functions through their real scalar action. -/
private theorem norm_paired_kernel_le
    {K : ℝ^3 → ℝ^3 → ℝ} {k g : ℝ^3 → ℝ} {r : ℝ^3 → E}
    (hK : Measurable (Function.uncurry K))
    (hk : MemLp k (4 / 3) volume) (hr : MemLp r 4 volume)
    (hg : Integrable g volume) (hbound : ∀ x y, ‖K x y‖ ≤ k (x - y)) :
    ‖∫ x, g x • ∫ y, K x y • r y‖ ≤
      comparisonLpNorm 1 g * comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r := by
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ^3 × ℝ^3 ↦ g z.1 • (K z.1 z.2 • r z.2))
      ((volume : Measure ℝ^3).prod volume) :=
    hg.aestronglyMeasurable.comp_fst.smul
      (hK.aestronglyMeasurable.smul hr.aestronglyMeasurable.comp_snd)
  have hprod : Integrable (fun z : ℝ^3 × ℝ^3 ↦ g z.1 • (K z.1 z.2 • r z.2))
      ((volume : Measure ℝ^3).prod volume) := by
    refine (integrable_prod_iff hmeas).mpr ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
    · exact (section_integrable_and_integral_norm_le hK hk hr hbound x).1.smul (g x)
    · refine (hg.norm.mul_const (comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r)).mono'
        hmeas.norm.integral_prod_right' (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ norm_nonneg _)]
      simpa only [norm_smul, integral_const_mul] using
        mul_le_mul_of_nonneg_left
          (section_integrable_and_integral_norm_le hK hk hr hbound x).2 (norm_nonneg (g x))
  have houter : Integrable (fun x ↦ g x • ∫ y, K x y • r y) volume := by
    simpa only [integral_smul] using hprod.integral_prod_left
  calc
    ‖∫ x, g x • ∫ y, K x y • r y‖ ≤ ∫ x, ‖g x • ∫ y, K x y • r y‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖g x‖ * (comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r) := by
      apply integral_mono_ae houter.norm (hg.norm.mul_const _)
      refine Filter.Eventually.of_forall fun x ↦ ?_
      dsimp only
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        ((norm_integral_le_integral_norm _).trans
          (section_integrable_and_integral_norm_le hK hk hr hbound x).2)
        (norm_nonneg (g x))
    _ = comparisonLpNorm 1 g * comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r := by
      rw [integral_mul_const, ← MeasureTheory.lpNorm_one_eq_integral_norm hg.aestronglyMeasurable]
      exact (mul_assoc _ _ _).symm

/-- Explicit constants in the kernel bound pass through the pairing bound. -/
theorem norm_paired_kernel_le_scaled
    {K : ℝ^3 → ℝ^3 → ℝ} {k g : ℝ^3 → ℝ} {r : ℝ^3 → E} {D : ℝ}
    (hK : Measurable (Function.uncurry K))
    (hk : MemLp k (4 / 3) volume) (hr : MemLp r 4 volume)
    (hg : Integrable g volume) (hD : 0 ≤ D)
    (hbound : ∀ x y, ‖K x y‖ ≤ D * k (x - y)) :
    ‖∫ x, g x • ∫ y, K x y • r y‖ ≤
      D * comparisonLpNorm 1 g * comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r := by
  have hscale : comparisonLpNorm (4 / 3) (fun y ↦ D * k y) = D * comparisonLpNorm (4 / 3) k :=
    lpNorm_const_smul_of_nonneg hD
  calc
    ‖∫ x, g x • ∫ y, K x y • r y‖ ≤
        comparisonLpNorm 1 g * comparisonLpNorm (4 / 3) (fun y ↦ D * k y) * comparisonLpNorm 4 r :=
      norm_paired_kernel_le hK (hk.const_mul D) hr hg hbound
    _ = D * comparisonLpNorm 1 g * comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r := by grind

end NavierStokesR3.PairedKernelBound
