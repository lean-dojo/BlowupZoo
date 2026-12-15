module

public import PDE.Analysis.Calculus.CoordinatePaths
public import PDE.FDeriv.PartialDeriv.Transforms
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bounds for Taylor coefficients on a swept segment

## Motivation
Which derivative and size bounds price a Taylor coefficient as its center moves?

## The idea
Apply the product rule and the coordinate mean-value inequality for each fixed offset.
Average the resulting bounds against the nonnegative triangular weight of mass one half.

## Main results
* `coordinateProduct_abs_and_increment_le` (all): the unaveraged product row.
* `triangularCoeff_abs_and_increment_le` (all): the same row on a swept segment.

## Relations
Uses `abs_sub_le_of_partialDeriv_le_coordinateLine` and `PDE.partialDeriv_comp_add_right`.

## What stays open
The numerical extrema of the factors and their directional derivatives are inputs.
-/

public noncomputable section
open MeasureTheory Set PDE.Common
namespace PDE.Analysis

/-- A uniform bound under the quadratic Taylor weight costs exactly half the bound. -/
theorem abs_integral_one_sub_mul_le_half {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ B) : |∫ t in (0 : ℝ)..1, (1 - t) * f t| ≤ B / 2 := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * B) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable ..
  have h := intervalIntegral.norm_integral_le_of_norm_le (f := fun t : ℝ ↦ (1 - t) * f t)
    zero_le_one (Filter.Eventually.of_forall fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact mul_le_mul_of_nonneg_left (hf t ⟨ht.1.le, ht.2⟩) (sub_nonneg.mpr ht.2)) hi
  have hmass : (∫ t in (0 : ℝ)..1, 1 - t) = 1 / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t)
      (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..),
      intervalIntegral.integral_const, integral_id]; norm_num
  rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, hmass] at h
  exact h.trans_eq (by ring)

/-- A product on an axis-parallel center segment uses both derivative charges in the same row. -/
theorem coordinateProduct_abs_and_increment_le {n : ℕ} (i : Fin n) (a : ℝ^n) {lo hi : ℝ}
    (w H : ℝ^n → ℝ) {W A C B : ℝ}
    (hw : ∀ u ∈ uIcc lo hi, let y := PDE.coordinateLine i a u
      DifferentiableAt ℝ w y ∧ |w y| ≤ W ∧ |PDE.partialDeriv i w y| ≤ A)
    (hg : ∀ u ∈ uIcc lo hi, let y := PDE.coordinateLine i a u
      DifferentiableAt ℝ H y ∧ |H y| ≤ C ∧ |PDE.partialDeriv i H y| ≤ B) :
    let F := fun u ↦ w (PDE.coordinateLine i a u) * H (PDE.coordinateLine i a u)
    (∀ u ∈ uIcc lo hi, |F u| ≤ W * C) ∧ |F hi - F lo| ≤ (A * C + W * B) * |hi - lo| := by
  intro F
  constructor
  · intro u hu; dsimp only [F]; rw [abs_mul]
    exact mul_le_mul (hw u hu).2.1 (hg u hu).2.1 (abs_nonneg _) ((abs_nonneg _).trans (hw u hu).2.1)
  · apply abs_sub_le_of_partialDeriv_le_coordinateLine (f := fun y ↦ w y * H y) i a
      (fun u hu ↦ (hw u hu).1.mul (hg u hu).1)
    intro u hu
    rw [PDE.partialDeriv_mul (hw u hu).1 (hg u hu).1]
    apply (abs_add_le ..).trans; rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul (hw u hu).2.2 (hg u hu).2.1 (abs_nonneg _)
      ((abs_nonneg _).trans (hw u hu).2.2))
      (mul_le_mul (hw u hu).2.1 (hg u hu).2.2 (abs_nonneg _) ((abs_nonneg _).trans (hw u hu).2.1))

/-- The size and directional change of a triangular Taylor coefficient on one center segment.
The row uses the same sector bounds in the two products before dividing by two. -/
theorem triangularCoeff_abs_and_increment_le {n : ℕ} (i : Fin n) (a v : ℝ^n) {lo hi : ℝ}
    (w H : ℝ^n → ℝ) {W A C B : ℝ}
    (hw : ∀ u ∈ uIcc lo hi, DifferentiableAt ℝ w (PDE.coordinateLine i a u) ∧
      |w (PDE.coordinateLine i a u)| ≤ W ∧ |PDE.partialDeriv i w (PDE.coordinateLine i a u)| ≤ A)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ uIcc lo hi, let y := PDE.coordinateLine i a u + t • v
      DifferentiableAt ℝ H y ∧ |H y| ≤ C ∧ |PDE.partialDeriv i H y| ≤ B) :
    let Q := fun u ↦ w (PDE.coordinateLine i a u) * ∫ t in (0 : ℝ)..1,
      (1 - t) * H (PDE.coordinateLine i a u + t • v)
    (∀ u ∈ uIcc lo hi, |Q u| ≤ W * C / 2) ∧ |Q hi - Q lo| ≤ (A * C + W * B) * |hi - lo| / 2 := by
  intro Q
  let line := PDE.coordinateLine i a
  let g := fun (t : ℝ) (y : ℝ^n) ↦ H (y + t • v)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ uIcc lo hi) :
      DifferentiableAt ℝ (g t) (line u) ∧ |g t (line u)| ≤ C ∧
        |PDE.partialDeriv i (g t) (line u)| ≤ B := by
    obtain ⟨hd, hc, hb⟩ := hH t ht u hu
    refine ⟨hd.comp (f := fun y : ℝ^n ↦ y + t • v) (line u)
      (differentiableAt_id.add_const _), hc, ?_⟩
    simpa only [g, PDE.partialDeriv_comp_add_right] using hb
  have hcont (u : ℝ) (hu : u ∈ uIcc lo hi) : ContinuousOn (fun t ↦ g t (line u)) (Icc 0 1) :=
    fun t ht ↦ ((hH t ht u hu).1.continuousAt.comp (f := fun t : ℝ ↦ line u + t • v)
      (by fun_prop)).continuousWithinAt
  let F := fun u t ↦ w (line u) * g t (line u)
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    coordinateProduct_abs_and_increment_le i a w (g t) hw (hg t ht)
  have rep (u : ℝ) : Q u = ∫ t in (0 : ℝ)..1, (1 - t) * F u t := by
    dsimp only [Q, F, line]; rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro t _; ring
  constructor
  · intro u hu; rw [rep]; apply abs_integral_one_sub_mul_le_half
    exact fun t ht ↦ (hp t ht).1 u hu
  · have hiF (u : ℝ) (hu : u ∈ uIcc lo hi) : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * F u t)
        volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact (continuous_const.sub continuous_id).continuousOn.mul
        (continuousOn_const.mul (hcont u hu))
    rw [rep, rep, ← intervalIntegral.integral_sub (hiF hi right_mem_uIcc) (hiF lo left_mem_uIcc)]
    simp_rw [← mul_sub]
    apply abs_integral_one_sub_mul_le_half
    exact fun t ht ↦ (hp t ht).2

end PDE.Analysis
