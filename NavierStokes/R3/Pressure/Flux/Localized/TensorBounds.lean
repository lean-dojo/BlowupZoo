/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Sobolev.Weighted.Basic

/-!
# Weighted tensor bounds for the localized pressure

The tensor difference is expanded around the reference velocity. Its two
cross terms use `L³` of that velocity and `L²` of the difference; the quadratic
term uses the cutoff interpolation estimate. All norms remain finite explicitly.

## Main results

* `weighted_tensorDiff_bound`: the weighted tensor estimate of the localized pressure.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the bound of the localized tensors in (10.18).
-/


noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace NavierStokesR3.LocalizedTensorBounds

open ProblemStatement Comparison

/-- Scalar Hölder with finite real-valued norms. -/
private theorem scalar_product_bound {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {f g : ℝ^3 → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLp (fun x ↦ f x * g x) r volume ∧
      comparisonLpNorm r (fun x ↦ f x * g x) ≤ comparisonLpNorm p f * comparisonLpNorm q g := by
  have hprod : MemLp (fun x ↦ f x * g x) r volume := hf.fun_mul hg
  have hb : eLpNorm (fun x ↦ f x * g x) r volume ≤
      eLpNorm f p volume * eLpNorm g q volume := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
      (fun a b : ℝ ↦ a * b) 1 (by fun_prop)
      hf.aestronglyMeasurable hg.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp [norm_mul])
  refine ⟨hprod, ?_⟩
  simpa only [comparisonLpNorm, lpNorm, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hb

/-- The quadratic weighted difference has the endpoint interpolation bound. -/
private theorem quadratic_cutoff_bound {φ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3}
    (hφm : AEStronglyMeasurable φ volume) (hφ0 : ∀ x, 0 ≤ φ x)
    (hw : MemLp w 2 volume)
    (hweighted : MemLp (fun x ↦ φ x ^ 4 • w x) 6 volume) :
    MemLp (fun x ↦ ‖φ x • w x‖ ^ 2) (6 / 5) volume ∧
      comparisonLpNorm (6 / 5) (fun x ↦ ‖φ x • w x‖ ^ 2) ≤
        comparisonLpNorm 2 w ^ (3 / 2 : ℝ) *
          comparisonLpNorm 6 (fun x ↦ φ x ^ 4 • w x) ^ (1 / 2 : ℝ) := by
  obtain ⟨hmem, hb⟩ := WeightedInterpolation.cutoff_interpolation_twelve_fifths
    hφm hφ0 hw hweighted
  let : ENNReal.HolderTriple (12 / 5 : ℝ≥0∞) (12 / 5) (6 / 5) := ⟨by
    have h12 := ENNReal.inv_ne_top.mpr
      (ENNReal.toReal_pos_iff.mp (by norm_num : 0 < (12 / 5 : ℝ≥0∞).toReal)).1.ne'
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h12, h12⟩)
      (ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp
        (by norm_num : 0 < (6 / 5 : ℝ≥0∞).toReal)).1.ne')).mp
    rw [ENNReal.toReal_add h12 h12]
    norm_num⟩
  obtain ⟨hprod, hprodb⟩ := scalar_product_bound (r := 6 / 5) hmem.norm hmem.norm
  have hQ : MemLp (fun x ↦ ‖φ x • w x‖ ^ 2) (6 / 5) volume := by
    simpa only [pow_two] using hprod
  have hQb : comparisonLpNorm (6 / 5) (fun x ↦ ‖φ x • w x‖ ^ 2) ≤
      comparisonLpNorm (12 / 5) (fun x ↦ φ x • w x) ^ 2 := by
    simpa only [pow_two, comparisonLpNorm, lpNorm, eLpNorm_norm _ hmem.aestronglyMeasurable] using
      hprodb
  have hA : 0 ≤ comparisonLpNorm (12 / 5) (fun x ↦ φ x • w x) := MeasureTheory.lpNorm_nonneg
  have hM : 0 ≤ comparisonLpNorm 2 w := MeasureTheory.lpNorm_nonneg
  have hB : 0 ≤ comparisonLpNorm 6 (fun x ↦ φ x ^ 4 • w x) := MeasureTheory.lpNorm_nonneg
  refine ⟨hQ, hQb.trans ?_⟩
  calc
    comparisonLpNorm (12 / 5) (fun x ↦ φ x • w x) ^ 2 ≤
        (comparisonLpNorm 2 w ^ (3 / 4 : ℝ) *
          comparisonLpNorm 6 (fun x ↦ φ x ^ 4 • w x) ^ (1 / 4 : ℝ)) ^ 2 := by
      exact pow_le_pow_left₀ hA hb 2
    _ = comparisonLpNorm 2 w ^ (3 / 2 : ℝ) *
        comparisonLpNorm 6 (fun x ↦ φ x ^ 4 • w x) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 2,
        Real.mul_rpow (Real.rpow_nonneg hM _) (Real.rpow_nonneg hB _),
        ← Real.rpow_mul hM, ← Real.rpow_mul hB]
      norm_num

/-- Pointwise domination is uniform in both tensor indices. -/
private theorem norm_weighted_tensorDiff_le (u v : VelocityField) (t : ℝ) (i j : Fin 3)
    (x : ℝ^3) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖s ^ 2 * tensorDiff u v t i j x‖ ≤
      2 * (‖u (t, x)‖ * ‖(u - v) (t, x)‖) + ‖s • (u - v) (t, x)‖ ^ 2 := by
  let a := u (t, x)
  let w := (u - v) (t, x)
  have hcross1 : ‖a i * w j‖ ≤ ‖a‖ * ‖w‖ := by
    rw [norm_mul]
    exact mul_le_mul (PiLp.norm_apply_le a i) (PiLp.norm_apply_le w j)
      (norm_nonneg _) (norm_nonneg _)
  have hcross2 : ‖w i * a j‖ ≤ ‖w‖ * ‖a‖ := by
    rw [norm_mul]
    exact mul_le_mul (PiLp.norm_apply_le w i) (PiLp.norm_apply_le a j)
      (norm_nonneg _) (norm_nonneg _)
  have hquad : ‖w i * w j‖ ≤ ‖w‖ * ‖w‖ := by
    rw [norm_mul]
    exact mul_le_mul (PiLp.norm_apply_le w i) (PiLp.norm_apply_le w j)
      (norm_nonneg _) (norm_nonneg _)
  have ht : ‖tensorDiff u v t i j x‖ ≤ 2 * (‖a‖ * ‖w‖) + ‖w‖ ^ 2 := by
    rw [show tensorDiff u v t i j x = a i * w j + w i * a j - w i * w j by
      simp only [tensorDiff, a, w, Pi.sub_apply, PiLp.sub_apply]; ring]
    calc
      ‖a i * w j + w i * a j - w i * w j‖ ≤
          ‖a i * w j + w i * a j‖ + ‖w i * w j‖ := norm_sub_le _ _
      _ ≤ (‖a i * w j‖ + ‖w i * a j‖) + ‖w i * w j‖ :=
        add_le_add_left (norm_add_le _ _) _
      _ ≤ (‖a‖ * ‖w‖ + ‖w‖ * ‖a‖) + ‖w‖ * ‖w‖ :=
        add_le_add (add_le_add hcross1 hcross2) hquad
      _ = _ := by ring
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0 hs1
  calc
    ‖s ^ 2 * tensorDiff u v t i j x‖ = s ^ 2 * ‖tensorDiff u v t i j x‖ := by norm_num
    _ ≤ s ^ 2 * (2 * (‖a‖ * ‖w‖) + ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left ht (sq_nonneg s)
    _ ≤ 2 * (‖a‖ * ‖w‖) + ‖s • w‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs2) (mul_nonneg (norm_nonneg a) (norm_nonneg w))]

/-- The weighted tensor estimate used by the localized pressure argument.
It has the same constant for every pair of indices. -/
theorem weighted_tensorDiff_bound {φ : ℝ^3 → ℝ} {u v : VelocityField} {t : ℝ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (hu : Continuous (fun x ↦ u (t, x))) (hv : Continuous (fun x ↦ v (t, x)))
    (hw2 : MemLp (fun x ↦ (u - v) (t, x)) 2 volume)
    (hu3 : MemLp (fun x ↦ u (t, x)) 3 volume)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (i j : Fin 3) :
    MemLp (fun x ↦ φ x ^ 2 * tensorDiff u v t i j x) (6 / 5) volume ∧
      comparisonLpNorm (6 / 5) (fun x ↦ φ x ^ 2 * tensorDiff u v t i j x) ≤
        comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ (3 / 2 : ℝ) *
          cutoffL6 φ (u - v) t ^ (1 / 2 : ℝ) +
        2 * comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) *
          comparisonLpNorm 3 (fun x ↦ u (t, x)) := by
  have h65 := ENNReal.toReal_pos_iff.mp (by norm_num : 0 < (6 / 5 : ℝ≥0∞).toReal)
  let P : ℝ^3 → ℝ := fun x ↦ ‖u (t, x)‖ * ‖(u - v) (t, x)‖
  let Q : ℝ^3 → ℝ := fun x ↦ ‖φ x • (u - v) (t, x)‖ ^ 2
  obtain ⟨hP, hPb⟩ : MemLp P (6 / 5) volume ∧
      comparisonLpNorm (6 / 5) P ≤ comparisonLpNorm 3 (fun x ↦ u (t, x)) *
        comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) := by
    let : ENNReal.HolderTriple (3 : ℝ≥0∞) 2 (6 / 5) := ⟨by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness)
        (ENNReal.inv_ne_top.mpr h65.1.ne')).mp
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num⟩
    simpa only [comparisonLpNorm, lpNorm, eLpNorm_norm _ hu3.aestronglyMeasurable,
      eLpNorm_norm _ hw2.aestronglyMeasurable] using
      scalar_product_bound (r := 6 / 5) hu3.norm hw2.norm
  have hweighted := WeightedSobolev.memLp_cutoff_pow_smul hφ hs (hu.sub hv)
    (by norm_num : (4 : ℕ) ≠ 0) 6
  obtain ⟨hQ, hQb⟩ := quadratic_cutoff_bound hφ.aestronglyMeasurable hφ0 hw2 hweighted
  change MemLp Q (6 / 5) volume at hQ
  change comparisonLpNorm (6 / 5) Q ≤ _ at hQb
  have h2P : MemLp (fun x ↦ (2 : ℝ) • P x) (6 / 5) volume := hP.const_smul (2 : ℝ)
  have hc (f : ℝ^3 → ℝ^3) (hf : Continuous f) (i : Fin 3) : Continuous (fun x ↦ f x i) :=
    (continuous_apply i).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp hf)
  have hp : HasCompactSupport (fun x ↦ φ x ^ 2) :=
    hs.comp_left (g := fun r : ℝ ↦ r ^ 2) (by norm_num)
  refine ⟨((hφ.pow 2).mul (((hc _ hu i).mul (hc _ hu j)).sub ((hc _ hv i).mul
    (hc _ hv j)))).memLp_of_hasCompactSupport hp.mul_right, ?_⟩
  calc
    comparisonLpNorm (6 / 5) (fun x ↦ φ x ^ 2 * tensorDiff u v t i j x) ≤
        comparisonLpNorm (6 / 5) (fun x ↦ (2 : ℝ) • P x + Q x) := by
      apply LpNormTools.lpNorm_mono_of_norm_le (h2P.add hQ)
      intro x
      change ‖φ x ^ 2 * tensorDiff u v t i j x‖ ≤ ‖2 * P x + Q x‖
      have hn : ‖2 * P x + Q x‖ = 2 * P x + Q x := by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        dsimp [P, Q]
        positivity
      rw [hn]
      exact norm_weighted_tensorDiff_le u v t i j x (hφ0 x) (hφ1 x)
    _ ≤ comparisonLpNorm (6 / 5) (fun x ↦ (2 : ℝ) • P x) + comparisonLpNorm (6 / 5) Q :=
      MeasureTheory.lpNorm_add_le h2P (by
        apply (ENNReal.toReal_le_toReal ENNReal.one_ne_top h65.2.ne).mp
        norm_num)
    _ = 2 * comparisonLpNorm (6 / 5) P + comparisonLpNorm (6 / 5) Q := by
      change lpNorm ((2 : ℝ) • P) (6 / 5) volume + lpNorm Q (6 / 5) volume = _
      rw [MeasureTheory.lpNorm_const_smul (2 : ℝ) P volume]
      norm_num
    _ ≤ _ := by
      change 2 * comparisonLpNorm (6 / 5) P + comparisonLpNorm (6 / 5) Q ≤
        comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ (3 / 2 : ℝ) *
          comparisonLpNorm 6 (fun x ↦ φ x ^ 4 • (u - v) (t, x)) ^ (1 / 2 : ℝ) +
        2 * comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) * comparisonLpNorm 3 (fun x ↦ u (t, x))
      nlinarith

end NavierStokesR3.LocalizedTensorBounds
