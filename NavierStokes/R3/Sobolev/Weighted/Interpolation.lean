/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.Setup
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import CAS.CEGA

/-!
# Interpolation for the comparison cutoff weights

These estimates interpolate the unweighted `L²` norm of a vector field with the
`L⁶` norm after multiplication by the fourth power of a cutoff, as in the proof of
Lemma 10.5. They use only measurability, finite endpoint norms and a nonnegative weight;
no upper bound on the weight is needed.

## Main results

* `memLp_and_lpNorm_le_rpow_mul`: `‖h‖_r ≤ ‖f‖_p^a ‖g‖_q^b` under pointwise domination.
* `cutoff_interpolation_twelve_fifths`, `cutoff_interpolation_four`: the two endpoint
  interpolations.
* `cutoff_transport_bound`: the bound on the weighted cubic transport integrand.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the interpolation before (10.19) and the transport flux.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NavierStokesR3.WeightedInterpolation

open ProblemStatement Comparison

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- Hölder interpolation for a measurable function dominated by a product of powers,
`‖h‖_r ≤ ‖f‖_p^a ‖g‖_q^b`, together with membership at the interpolated exponent.
The arithmetic assumptions are on real exponents, so rational specializations
can be discharged by `norm_num`. -/
private theorem memLp_and_lpNorm_le_rpow_mul
    {f : ℝ^3 → E} {g : ℝ^3 → F} {h : ℝ^3 → G}
    {p q r : ℝ≥0∞} {a b : ℝ}
    (hf : MemLp f p volume) (hg : MemLp g q volume)
    (hhm : AEStronglyMeasurable h volume)
    (hp : 0 < p.toReal) (hq : 0 < q.toReal) (hr : 0 < r.toReal)
    (ha : 0 < a) (hb : 0 < b)
    (hra : r.toReal < p.toReal / a)
    (hab : 1 / r.toReal = 1 / (p.toReal / a) + 1 / (q.toReal / b))
    (hh : ∀ᵐ x ∂volume, ‖h x‖ ≤ ‖f x‖ ^ a * ‖g x‖ ^ b) :
    MemLp h r volume ∧
      comparisonLpNorm r h ≤ comparisonLpNorm p f ^ a * comparisonLpNorm q g ^ b := by
  have hbound : eLpNorm h r volume ≤ eLpNorm f p volume ^ a * eLpNorm g q volume ^ b := by
    obtain ⟨hp0, hpt⟩ := ENNReal.toReal_pos_iff.mp hp
    obtain ⟨hq0, hqt⟩ := ENNReal.toReal_pos_iff.mp hq
    obtain ⟨hr0, hrt⟩ := ENNReal.toReal_pos_iff.mp hr
    rw [eLpNorm_eq_eLpNorm' hr0.ne' hrt.ne hhm,
      eLpNorm_eq_eLpNorm' hp0.ne' hpt.ne hf.aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' hq0.ne' hqt.ne hg.aestronglyMeasurable]
    calc
      eLpNorm' h r.toReal volume ≤
          eLpNorm' (fun x ↦ ‖f x‖ ^ a * ‖g x‖ ^ b) r.toReal volume := by
        apply eLpNorm'_mono_ae hr.le
        filter_upwards [hh] with x hx
        simpa only [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (norm_nonneg _) _))] using hx
      _ ≤ eLpNorm' (fun x ↦ ‖f x‖ ^ a) (p.toReal / a) volume *
          eLpNorm' (fun x ↦ ‖g x‖ ^ b) (q.toReal / b) volume := by
        simpa using eLpNorm'_le_eLpNorm'_mul_eLpNorm' (fun x y : ℝ ↦ x * y) 1
          (hf.aestronglyMeasurable.norm.aemeasurable.pow_const a).aestronglyMeasurable
          (hg.aestronglyMeasurable.norm.aemeasurable.pow_const b).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by simp [nnNorm_mul])
          ⟨by simpa only [one_div] using hab.symm, hr.trans hra, div_pos hq hb⟩
      _ = eLpNorm' f p.toReal volume ^ a * eLpNorm' g q.toReal volume ^ b := by
        rw [eLpNorm'_norm_rpow _ _ _ ha, eLpNorm'_norm_rpow _ _ _ hb,
          div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne']
  have hfinite : eLpNorm f p volume ^ a * eLpNorm g q volume ^ b < ∞ :=
    ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ha.le hf.eLpNorm_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg hb.le hg.eLpNorm_ne_top)
  refine ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.toReal_pos_iff.mp hr).1).2
    (hbound.trans_lt hfinite), ?_⟩
  simpa only [comparisonLpNorm, lpNorm, ENNReal.toReal_mul, ENNReal.toReal_rpow] using
    ENNReal.toReal_mono hfinite.ne hbound

variable [NormedSpace ℝ E]

/-- A generic cutoff interpolation theorem with explicit exponent arithmetic. -/
private theorem cutoff_interpolation
    {φ : ℝ^3 → ℝ} {w : ℝ^3 → E} {k : ℕ} {r : ℝ≥0∞}
    (hφm : AEStronglyMeasurable φ volume) (hφ : ∀ x, 0 ≤ φ x)
    (hw : MemLp w 2 volume)
    (hweighted : MemLp (fun x ↦ (φ x ^ 4) • w x) 6 volume)
    (hr : 0 < r.toReal)
    (ha : 0 < 1 - (k : ℝ) / 4) (hb : 0 < (k : ℝ) / 4)
    (hra : r.toReal < 2 / (1 - (k : ℝ) / 4))
    (hab : 1 / r.toReal =
      1 / (2 / (1 - (k : ℝ) / 4)) + 1 / (6 / ((k : ℝ) / 4))) :
    MemLp (fun x ↦ (φ x ^ k) • w x) r volume ∧
      comparisonLpNorm r (fun x ↦ (φ x ^ k) • w x) ≤
        comparisonLpNorm 2 w ^ (1 - (k : ℝ) / 4) *
          comparisonLpNorm 6 (fun x ↦ (φ x ^ 4) • w x) ^ ((k : ℝ) / 4) := by
  apply memLp_and_lpNorm_le_rpow_mul hw hweighted ((hφm.pow k).smul hw.aestronglyMeasurable)
      (by norm_num) (by norm_num) hr ha hb
  · simpa using hra
  · simpa using hab
  refine Filter.Eventually.of_forall fun x ↦ le_of_eq ?_
  -- `‖φᵏ w‖ = ‖w‖^(1 - k/4) ‖φ⁴ w‖^(k/4)`.
  have h4 : (φ x ^ 4) ^ ((k : ℝ) / 4) = φ x ^ k := by
    rw [← Real.rpow_natCast (φ x) 4, ← Real.rpow_natCast (φ x) k, ← Real.rpow_mul (hφ x)]
    congr 1
    push_cast
    ring
  have hsplit : ‖w x‖ ^ (1 - (k : ℝ) / 4) * ‖w x‖ ^ ((k : ℝ) / 4) = ‖w x‖ := by
    rw [← Real.rpow_add' (norm_nonneg _) (by ring_nf; exact one_ne_zero)]
    simp
  change ‖(φ x ^ k) • w x‖ = _
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (hφ x) k), abs_of_nonneg (pow_nonneg (hφ x) 4),
    Real.mul_rpow (pow_nonneg (hφ x) 4) (norm_nonneg _), h4]
  calc
    φ x ^ k * ‖w x‖ = φ x ^ k *
        (‖w x‖ ^ (1 - (k : ℝ) / 4) * ‖w x‖ ^ ((k : ℝ) / 4)) := by rw [hsplit]
    _ = _ := by ring

/-- `φ w` belongs to `L^(12/5)` with the exact endpoint interpolation bound. -/
theorem cutoff_interpolation_twelve_fifths
    {φ : ℝ^3 → ℝ} {w : ℝ^3 → E}
    (hφm : AEStronglyMeasurable φ volume) (hφ : ∀ x, 0 ≤ φ x)
    (hw : MemLp w 2 volume)
    (hweighted : MemLp (fun x ↦ (φ x ^ 4) • w x) 6 volume) :
    MemLp (fun x ↦ φ x • w x) (12 / 5) volume ∧
      comparisonLpNorm (12 / 5) (fun x ↦ φ x • w x) ≤
        comparisonLpNorm 2 w ^ (3 / 4 : ℝ) *
          comparisonLpNorm 6 (fun x ↦ (φ x ^ 4) • w x) ^ (1 / 4 : ℝ) := by
  convert! cutoff_interpolation (k := 1) (r := 12 / 5)
    hφm hφ hw hweighted (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 1 <;> norm_num

/-- `φ³ w` belongs to `L⁴` with the exact endpoint interpolation bound. -/
theorem cutoff_interpolation_four
    {φ : ℝ^3 → ℝ} {w : ℝ^3 → E}
    (hφm : AEStronglyMeasurable φ volume) (hφ : ∀ x, 0 ≤ φ x)
    (hw : MemLp w 2 volume)
    (hweighted : MemLp (fun x ↦ (φ x ^ 4) • w x) 6 volume) :
    MemLp (fun x ↦ (φ x ^ 3) • w x) 4 volume ∧
      comparisonLpNorm 4 (fun x ↦ (φ x ^ 3) • w x) ≤
        comparisonLpNorm 2 w ^ (1 / 4 : ℝ) *
          comparisonLpNorm 6 (fun x ↦ (φ x ^ 4) • w x) ^ (3 / 4 : ℝ) := by
  convert! cutoff_interpolation (k := 3) (r := 4)
    hφm hφ hw hweighted (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 1
  norm_num

/-- The weighted cubic transport integrand is integrable and controlled by the
two endpoint norms. -/
theorem cutoff_transport_bound
    {φ : ℝ^3 → ℝ} {w : ℝ^3 → E}
    (hφm : AEStronglyMeasurable φ volume) (hφ : ∀ x, 0 ≤ φ x)
    (hw : MemLp w 2 volume)
    (hweighted : MemLp (fun x ↦ (φ x ^ 4) • w x) 6 volume) :
    Integrable (fun x ↦ φ x ^ 6 * ‖w x‖ ^ 3) volume ∧
      (∫ x : ℝ^3, φ x ^ 6 * ‖w x‖ ^ 3) ≤
        comparisonLpNorm 2 w ^ (3 / 2 : ℝ) *
          comparisonLpNorm 6 (fun x ↦ (φ x ^ 4) • w x) ^ (3 / 2 : ℝ) := by
  -- Interpolation gives `‖φ² w‖₃ ≤ ‖w‖₂^(1/2) ‖φ⁴ w‖₆^(1/2)`.
  have h3 : MemLp (fun x ↦ (φ x ^ 2) • w x) 3 volume ∧
      comparisonLpNorm 3 (fun x ↦ (φ x ^ 2) • w x) ≤
        comparisonLpNorm 2 w ^ (1 / 2 : ℝ) *
          comparisonLpNorm 6 (fun x ↦ (φ x ^ 4) • w x) ^ (1 / 2 : ℝ) := by
    convert! cutoff_interpolation (k := 2) (r := 3)
      hφm hφ hw hweighted (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) using 1
    norm_num
  obtain ⟨hmem, hbound⟩ := h3
  have hid (x : ℝ^3) :
      ‖(φ x ^ 2) • w x‖ ^ (3 : ℝ) = φ x ^ 6 * ‖w x‖ ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    ring
  have hint : Integrable (fun x ↦ φ x ^ 6 * ‖w x‖ ^ 3) volume := by
    have hi := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    exact hi.congr (Filter.Eventually.of_forall fun x ↦ by simpa using hid x)
  refine ⟨hint, ?_⟩
  calc
    (∫ x : ℝ^3, φ x ^ 6 * ‖w x‖ ^ 3) =
        (∫ x : ℝ^3, ‖(φ x ^ 2) • w x‖ ^ (3 : ℝ)) := by cas
    _ = comparisonLpNorm 3 (fun x ↦ (φ x ^ 2) • w x) ^ (3 : ℝ) := by
      have hnonneg : 0 ≤ ∫ x : ℝ^3, ‖(φ x ^ 2) • w x‖ ^ (3 : ℝ) :=
        integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
      rw [comparisonLpNorm, lpNorm, hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
      simp only [ENNReal.toReal_ofNat]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _), ← Real.rpow_mul hnonneg]
      norm_num
    _ ≤ (comparisonLpNorm 2 w ^ (1 / 2 : ℝ) *
        comparisonLpNorm 6 (fun x ↦ (φ x ^ 4) • w x) ^ (1 / 2 : ℝ)) ^ (3 : ℝ) :=
      Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg hbound (by norm_num)
    _ = comparisonLpNorm 2 w ^ (3 / 2 : ℝ) *
        comparisonLpNorm 6 (fun x ↦ (φ x ^ 4) • w x) ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
          (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _),
        ← Real.rpow_mul MeasureTheory.lpNorm_nonneg, ← Real.rpow_mul MeasureTheory.lpNorm_nonneg]
      norm_num

end NavierStokesR3.WeightedInterpolation
