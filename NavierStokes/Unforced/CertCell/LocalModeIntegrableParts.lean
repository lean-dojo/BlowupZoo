/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs
public import NavierStokes.Unforced.FracCell.ModeRectIntegrable

/-!
# The gradient of a local field, cut off, is in `L⁶`

Near the axis the modes of the gradient are integrable without the weight `r` only if the gradient
is better than square integrable, which the Sobolev inequality gives. The main result is
`Breakdown.CertCell.LocalField.Internal.cutoff_memLp_six`: for a local field of second order
`(v, G, H)` and a test function `χ` with `|χ| ≤ 1`, the function `y ↦ χ(y) • G(y)` is in `L⁶`.
`NavierStokes.Unforced.CertCell.LocalModeIntegrable` and
`NavierStokes.Unforced.CertCell.LocalFaceHeight` use it.

## Motivation

Near the axis the modes of the gradient are integrable without the weight `r` only if the
gradient is better than square integrable. A field of second order has a square integrable
second derivative, so its gradient should be in `L⁶` by the Sobolev inequality. This module
proves the local form that the integrability statements use. It serves the cell calculus of
the cell layer (question `unforced`).

## The idea

Let `χ` be a smooth function with compact support and `|χ| ≤ 1`. Each column `χ G e_b` is in
`L²`, has compact support, and has the weak derivatives `∂_j χ · G e_b + χ · H e_j e_b`, which
are square integrable. Mollify the column: the mollified functions are smooth with compact
support, their derivatives are the mollified weak derivatives, and Jensen's inequality bounds
the square of a mollified function by the mollified square. The Sobolev inequality of
Mathlib, `‖f‖_{L⁶} ≤ C ‖∇f‖_{L²}`, applies to the mollified functions with a bound that does
not depend on the mollifier. The limit gives `χ G e_b ∈ L⁶`, and the three columns give
`χ G ∈ L⁶`.

## Main results

* **all** `Breakdown.CertCell.LocalField.Internal.cutoff_memLp_six`: for a local field of
  second order `(v, G, H)` and a test function `χ` with `|χ| ≤ 1` everywhere, the function
  `y ↦ χ(y) • G(y)` is in `L⁶`.

The other eleven declarations are private: the Jensen step for a mollification, the weak
derivative of a mollification, the Sobolev bound for a smooth function in `L⁶`, the bound for
a compactly supported function with square integrable weak derivatives, and the weak
derivative of a column times the cutoff.

## Relations

The module imports `NavierStokes.Unforced.CertCell.LocalFieldDefs` and
`NavierStokes.Unforced.FracCell.ModeRectIntegrable`. The result is used in
`NavierStokes.Unforced.CertCell.LocalModeIntegrable` and
`NavierStokes.Unforced.CertCell.LocalFaceHeight`, with `χ` a radial cutoff equal to one on a
ball that contains the cell.

## What stays open

Nothing: the lemma is proved for every local field of second order and every such cutoff. It
does not state that `G` itself is in `L⁶`, and no constant is given.
-/

@[expose] public section

open scoped ContDiff ENNReal NNReal
open MeasureTheory Filter Topology
open scoped Convolution

noncomputable section

namespace Breakdown.CertCell.LocalField.Internal

open Breakdown.SteadyCert Breakdown.CellCert Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellAnalysis.LowEntry.Internal
open Breakdown.FracInternal.ModeHeightAxis
open Breakdown.Freq.Internal.GradSixDecay




private theorem cutoff_column_weak {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsLocalSecondOrderField v G H)
    {χ : Space → ℝ} (hχ : IsTestScalar χ) (b : Fin 3) (ψ : Space → ℝ) (hψ : IsTestScalar ψ) (j : Fin 3) :
    ∫ y, (fderiv ℝ ψ y (unitVector j)) • (χ y • G y (unitVector b)) =
      -∫ y, ψ y • ((fderiv ℝ χ y (unitVector j)) • G y (unitVector b) + χ y • H y (unitVector j) (unitVector b)) := by
  have hw : LocallyIntegrable (fun y => G y (unitVector b)) volume :=
    (col_memLp hs.measurable_gradient hs.gradient_two b).locallyIntegrable (by norm_num)
  have hh : LocallyIntegrable (fun y => H y (unitVector j) (unitVector b)) volume :=
    (memLp_col2 hs.measurable_second hs.second_two j b).locallyIntegrable (by norm_num)
  have hpc : IsTestScalar (fun y => ψ y * χ y) := ⟨hψ.1.mul hχ.1, hψ.2.mul_right⟩
  have hd : ∀ y, fderiv ℝ (fun y => ψ y * χ y) y (unitVector j) =
      ψ y * fderiv ℝ χ y (unitVector j) + χ y * fderiv ℝ ψ y (unitVector j) := by
    intro y
    show fderiv ℝ (ψ * χ) y (unitVector j) = _
    rw [fderiv_mul ((hψ.1.differentiable (by simp)) y) ((hχ.1.differentiable (by simp)) y)]
    simp
  have hws := hs.weak_second _ hpc b j
  have hcχ : Continuous (fun y => fderiv ℝ χ y (unitVector j)) :=
    (hχ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun y => fderiv ℝ (fun y => ψ y * χ y) y (unitVector j) • G y (unitVector b)) :=
    hw.integrable_smul_left_of_hasCompactSupport
      ((hpc.1.continuous_fderiv (by simp)).clm_apply continuous_const) (hpc.2.fderiv_apply (𝕜 := ℝ) _)
  have i2 : Integrable (fun y => (ψ y * fderiv ℝ χ y (unitVector j)) • G y (unitVector b)) :=
    hw.integrable_smul_left_of_hasCompactSupport (hψ.1.continuous.mul hcχ) (hψ.2.mul_right)
  have i3 : Integrable (fun y => (ψ y * χ y) • H y (unitVector j) (unitVector b)) :=
    hh.integrable_smul_left_of_hasCompactSupport hpc.1.continuous hpc.2
  have e1 : ∀ y, (fderiv ℝ ψ y (unitVector j)) • (χ y • G y (unitVector b)) =
      fderiv ℝ (fun y => ψ y * χ y) y (unitVector j) • G y (unitVector b) -
        (ψ y * fderiv ℝ χ y (unitVector j)) • G y (unitVector b) := by
    intro y
    rw [hd, smul_smul, ← sub_smul]
    congr 1
    ring
  have e2 : ∀ y, ψ y • ((fderiv ℝ χ y (unitVector j)) • G y (unitVector b) + χ y • H y (unitVector j) (unitVector b)) =
      (ψ y * fderiv ℝ χ y (unitVector j)) • G y (unitVector b) + (ψ y * χ y) • H y (unitVector j) (unitVector b) := by
    intro y
    rw [smul_add, smul_smul, smul_smul]
  simp_rw [e1, e2]
  rw [integral_sub i1 i2, integral_add i2 i3, hws]
  abel

private theorem cutoff_column_memLp_six {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsLocalSecondOrderField v G H)
    {χ : Space → ℝ} (hχ : IsTestScalar χ) (hχ1 : ∀ y, |χ y| ≤ 1) (b : Fin 3) :
    MemLp (fun y => χ y • G y (unitVector b)) 6 volume := by
  have hw2 : MemLp (fun y => G y (unitVector b)) 2 volume :=
    col_memLp hs.measurable_gradient hs.gradient_two b
  have hg2 : MemLp (fun y => χ y • G y (unitVector b)) 2 volume :=
    hw2.of_le (hχ.1.continuous.aestronglyMeasurable.smul hw2.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 y))
  have hgc : HasCompactSupport (fun y => χ y • G y (unitVector b)) := hχ.2.smul_right
  obtain ⟨K, hK0, hK⟩ := test_bounded hχ
  set c : Fin 3 → Space → Space := fun j y =>
    (fderiv ℝ χ y (unitVector j)) • G y (unitVector b) + χ y • H y (unitVector j) (unitVector b) with hc
  have hcm : ∀ j, MemLp (c j) 2 volume := by
    intro j
    have hh : MemLp (fun y => H y (unitVector j) (unitVector b)) 2 volume :=
      memLp_col2 hs.measurable_second hs.second_two j b
    have hcχ : Continuous (fun y => fderiv ℝ χ y (unitVector j)) :=
      (hχ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    refine MemLp.add ?_ ?_
    · refine hw2.of_le_mul (c := K) (hcχ.aestronglyMeasurable.smul hw2.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖fderiv ℝ χ y (unitVector j)‖ ≤ ‖fderiv ℝ χ y‖ * ‖unitVector j‖ := (fderiv ℝ χ y).le_opNorm _
        _ = ‖fderiv ℝ χ y‖ := by simp [unitVector]
        _ ≤ K := hK y
    · refine hh.of_le (hχ.1.continuous.aestronglyMeasurable.smul hh.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 y)
  have hE : Integrable (fun y => ∑ j : Fin 3, ‖c j y‖ ^ 2) :=
    integrable_finsetSum _ fun j _ => (memLp_two_iff_integrable_sq_norm (hcm j).aestronglyMeasurable).1 (hcm j)
  have hb := Breakdown.SteadyCert.ModeHeightAxisInternal.six_bound_of_compact
    (fun y => χ y • G y (unitVector b)) c (fun y => ∑ j : Fin 3, ‖c j y‖ ^ 2)
    hg2 hgc hE (fun z => le_rfl) (fun ψ hψ j => cutoff_column_weak hs hχ b ψ hψ j)
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))

/-- For a local field of second order `(v, G, H)` and a test function `χ` with `|χ| ≤ 1` everywhere,
the function `y ↦ χ(y) • G(y)` is in `L⁶`. -/
theorem cutoff_memLp_six {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsLocalSecondOrderField v G H)
    {χ : Space → ℝ} (hχ : IsTestScalar χ) (hχ1 : ∀ y, |χ y| ≤ 1) :
    MemLp (fun y => χ y • G y) 6 volume := by
  have hcol := fun b => cutoff_column_memLp_six hs hχ hχ1 b
  have hsum : MemLp (fun y => ∑ b : Fin 3, ‖χ y • G y (unitVector b)‖) 6 volume :=
    memLp_finsetSum _ fun b _ => (hcol b).norm
  refine (hsum.of_le_mul (c := 3) (hχ.1.continuous.aestronglyMeasurable.smul hs.measurable_gradient)
    (Filter.Eventually.of_forall fun y => ?_))
  have h := Breakdown.Freq.Internal.GradSixDecay.opNorm_le_three_mul (χ y • G y)
  have hs2 : Real.sqrt (∑ i : Fin 3, ‖(χ y • G y) (unitVector i)‖ ^ 2) ≤
      ∑ b : Fin 3, ‖χ y • G y (unitVector b)‖ := by
    rw [Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    simp only [FunLike.coe_smul, Pi.smul_apply]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  nlinarith

end Breakdown.CertCell.LocalField.Internal
