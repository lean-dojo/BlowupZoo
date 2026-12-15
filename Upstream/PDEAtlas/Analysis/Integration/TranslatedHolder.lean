module

public import Upstream.PDEAtlas.Analysis.Integration.KernelFunctional
public import PDE.Spaces.Holder.Directional
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Directional source differences on a translated integration window

## Motivation
How does a directional seminorm enter an integral with two moving coefficients?

## The idea
Translate to a common window. Subtract the densities before taking absolute values, then
use the directional seminorm between the two translates of the same source.

## Main results
* `integral_translated_coeff_pair_le` (all): separate the source and coefficient changes.

## Relations
Uses `PDE.Analysis.integral_product_difference_le` and `dist_le_directionalSeminorm_mul`.

## What stays open
The two numerical coefficient budgets are not estimated.
-/

public noncomputable section

open Metric MeasureTheory Set Filter Topology PDE.Common
open scoped ENNReal NNReal

namespace HolderSpace

/-- A common translation preserves both the direction and the distance in the seminorm. -/
theorem abs_sub_translate_le_directionalSeminorm {n : ℕ} {D : Set (ℝ^n)} {F : ℝ^n → ℝ}
    {x z s : ℝ^n} {j : Fin n} {α : ℝ≥0} (hline : ∀ i ≠ j, x i = z i)
    (hsx : s + x ∈ D) (hsz : s + z ∈ D) (hf : directionalSeminorm j α D F ≠ ⊤) :
    |F (s + x) - F (s + z)| ≤ (directionalSeminorm j α D F).toReal * ‖x - z‖ ^ (α : ℝ) := by
  have h := dist_le_directionalSeminorm_mul hf hsx hsz (fun i hi ↦ by
    simp only [PiLp.add_apply, hline i hi])
  rw [← dist_eq_norm, dist_eq_dist_apply hline, Real.dist_eq]
  simpa only [Real.dist_eq, PiLp.add_apply, add_sub_add_left_eq_sub] using h

/-- On a common offset window the coefficient at the second center multiplies a directional
increment of the same source. This works for any dimension, measurable window and exponent. -/
theorem integral_translated_coeff_pair_le {n : ℕ} {S D : Set (ℝ^n)} (hS : MeasurableSet S)
    {K A B F E : ℝ^n → ℝ} {x z : ℝ^n} {j : Fin n} {α : ℝ≥0}
    (hline : ∀ i ≠ j, x i = z i) (hD : ∀ s ∈ S, s + x ∈ D ∧ s + z ∈ D)
    (hf : directionalSeminorm j α D F ≠ ⊤)
    (hx : IntegrableOn (fun s ↦ K s * A s * F (s + x)) S)
    (hz : IntegrableOn (fun s ↦ K s * B s * F (s + z)) S)
    (hi : IntegrableOn (fun s ↦ |K s * B s|) S)
    (hj : IntegrableOn (fun s ↦ |K s * (A s - B s)| * E s) S)
    (he : ∀ᵐ s ∂volume.restrict S, |F (s + x)| ≤ E s) :
    |(∫ s in S, K s * A s * F (s + x)) - ∫ s in S, K s * B s * F (s + z)| ≤
      (directionalSeminorm j α D F).toReal * ‖x - z‖ ^ (α : ℝ) * (∫ s in S, |K s * B s|) +
        ∫ s in S, |K s * (A s - B s)| * E s := by
  apply PDE.Analysis.integral_product_difference_le hx hz hi hj _ he
  filter_upwards [ae_restrict_mem (μ := volume) hS] with s hs
  obtain ⟨hsx, hsz⟩ := hD s hs
  exact abs_sub_translate_le_directionalSeminorm hline hsx hsz hf

end HolderSpace
