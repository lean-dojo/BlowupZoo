/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ReductionAdjointDefs
public import NavierStokes.Unforced.FracCell.ReductionAdjointMollifySecondApprox
public import NavierStokes.Unforced.FracCell.ReductionAdjointCutoffSecondApprox

/-!
# Approximation of a field of second order by test fields, in gradient and second derivative

## Motivation

Identities for the adjoint fields are first proved against smooth fields with compact support.
To use them for fields of second order one needs test fields whose gradients and second
derivatives converge in `L²` to those of a given field. This module states that approximation
and proves it from two steps, a mollification and a cutoff. It serves the analogue with
fractional dissipation, in the bounds for the adjoint fields of the cell certificate
(question `unforced`).

## The idea

A field of second order `(v, G, H)` has a weak gradient `G` and a weak second derivative `H`,
both square integrable. The first step mollifies `v`: for every `ε > 0` there is a smooth `w`
in `L⁶`, with square integrable first and second derivatives, such that `∫ |Dw - G|² ≤ ε` and
`∫ |D²w - H|² ≤ ε`. The second step cuts `w` off: there is a smooth `u` with compact support
such that `∫ |Du - Dw|² ≤ ε` and `∫ |D²u - D²w|² ≤ ε`. With `|a + b|² ≤ 2|a|² + 2|b|²` the two
errors add up to at most `4ε` for each of the two derivatives. The choice `ε = 1/(k + 1)` gives
the sequence.

## Main results

* **definition** `Breakdown.CellCert.Reduction.GradientSecondApproxStatement`: every field of
  second order `(v, G, H)` has test fields `u n` (smooth with compact support) such that
  `entrySq (D(u n) - G)` and `fullSecondSq (D²(u n) - H)` are integrable for every `n` and their
  integrals tend to zero.
* **all** `Breakdown.CellCert.Reduction.gradientSecondApprox`: `GradientSecondApproxStatement`
  holds.
* **all** `Breakdown.CellCert.Reduction.gradientSecondApprox_of`: `MollifySecondApproxStatement`
  and `CutoffSecondApproxStatement` imply `GradientSecondApproxStatement`.
* **general lemma** `Breakdown.CellCert.Reduction.GradientSecondApproxInternal.split_bound`: if `f`
  is almost everywhere strongly measurable with `0 ≤ f ≤ 2g + 2h` at every point, and `g`, `h` are
  integrable with integrals at most `ε`, then `f` is integrable and `∫ f ≤ 4ε`.
* **general lemma** `Breakdown.SteadyCert.entrySq_add_le` (in
  `NavierStokes.Unforced.FracCert.DefsLemmas`),
  `Breakdown.CellCert.Reduction.GradientSecondApproxInternal.fullSecondSq_add_le`: `entrySq (A + B)
  ≤ 2 entrySq A + 2 entrySq B`, and the same for `fullSecondSq`.

The module has 5 further lemmas: `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²` for vectors, and the sign and the
continuity of `entrySq` and of `fullSecondSq`.

## Relations

Uses `Breakdown.CellCert.Reduction.mollifySecondApprox` of
`NavierStokes.Unforced.FracCell.ReductionAdjointMollifySecondApprox` and
`Breakdown.CellCert.Reduction.cutoffSecondApprox` of
`NavierStokes.Unforced.FracCell.ReductionAdjointCutoffSecondApprox`.
`NavierStokes.Unforced.FracCell.ReductionAdjointAdjointExtension` derives
`Breakdown.CellCert.Reduction.SecondOrderTestApproxStatement` from it
(`Breakdown.CellCert.Reduction.secondOrderTestApprox_of`).

## What stays open

Nothing: the approximation is proved as stated. It controls the gradient and the second
derivative in `L²`; the statement says nothing about the convergence of the fields themselves.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert

def GradientSecondApproxStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
    ∃ u : ℕ → Space → Space, (∀ n, IsTestVectorField (u n)) ∧
      (∀ n, Integrable (fun y => entrySq (fderiv ℝ (u n) y - G y))) ∧
      Tendsto (fun n => ∫ y, entrySq (fderiv ℝ (u n) y - G y)) atTop (𝓝 0) ∧
      (∀ n, Integrable (fun y => CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ (u n)) y - H y))) ∧
      Tendsto (fun n => ∫ y, CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ (u n)) y - H y)) atTop (𝓝 0)

namespace GradientSecondApproxInternal

theorem fullSecondSq_add_le (A B : Space →L[ℝ] Space →L[ℝ] Space) :
    CellCert.fullSecondSq (A + B) ≤ 2 * CellCert.fullSecondSq A + 2 * CellCert.fullSecondSq B := by
  unfold CellCert.fullSecondSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [add_apply, add_apply]
  exact norm_add_sq_le _ _

theorem fullSecondSq_nonneg (A : Space →L[ℝ] Space →L[ℝ] Space) : 0 ≤ CellCert.fullSecondSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem split_bound {f g h : Space → ℝ} (hm : AEStronglyMeasurable f volume) (hg : Integrable g)
    (hh : Integrable h) (hle : ∀ y, f y ≤ 2 * g y + 2 * h y) (h0 : ∀ y, 0 ≤ f y) {ε : ℝ}
    (hgε : ∫ y, g y ≤ ε) (hhε : ∫ y, h y ≤ ε) : Integrable f ∧ ∫ y, f y ≤ 4 * ε := by
  have hs : Integrable (fun y => 2 * g y + 2 * h y) := (hg.const_mul 2).add (hh.const_mul 2)
  have hf : Integrable f := hs.mono' hm (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]
    exact hle y)
  refine ⟨hf, ?_⟩
  calc ∫ y, f y ≤ ∫ y, (2 * g y + 2 * h y) := integral_mono hf hs hle
    _ = 2 * (∫ y, g y) + 2 * ∫ y, h y := by
        rw [integral_add (hg.const_mul 2) (hh.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 4 * ε := by linarith

end GradientSecondApproxInternal

open GradientSecondApproxInternal in
theorem gradientSecondApprox_of (h1 : MollifySecondApproxStatement) (h2 : CutoffSecondApproxStatement) :
    GradientSecondApproxStatement := by
  intro m v G H hv
  have hε : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose w hwc hw6 hwE hwS hwGi hwGle hwHi hwHle using fun k => h1 m v G H hv _ (hε k)
  choose u hut huGi huGle huHi huHle using fun k => h2 (w k) (hwc k) (hw6 k) (hwE k) (hwS k) _ (hε k)
  have hD1 : ∀ k, Continuous (fun y => fderiv ℝ (u k) y) := fun k =>
    (hut k).1.continuous_fderiv (by simp)
  have hD2 : ∀ k, Continuous (fun y => fderiv ℝ (fderiv ℝ (u k)) y) := fun k =>
    (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 (hut k).1).2).2.continuous
  have bG : ∀ k, Integrable (fun y => entrySq (fderiv ℝ (u k) y - G y)) ∧
      ∫ y, entrySq (fderiv ℝ (u k) y - G y) ≤ 4 * (1 / ((k : ℝ) + 1)) := by
    intro k
    refine split_bound (SteadyCert.entrySq_cont'.comp_aestronglyMeasurable
      ((hD1 k).aestronglyMeasurable.sub hv.measurable_gradient)) (huGi k) (hwGi k) (fun y => ?_)
      (fun y => SteadyCert.entrySq_nonneg _) (huGle k) (hwGle k)
    have e : fderiv ℝ (u k) y - G y = (fderiv ℝ (u k) y - fderiv ℝ (w k) y) + (fderiv ℝ (w k) y - G y) := by
      abel
    show entrySq (fderiv ℝ (u k) y - G y) ≤ _
    rw [e]
    exact SteadyCert.entrySq_add_le _ _
  have bH : ∀ k, Integrable (fun y => CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ (u k)) y - H y)) ∧
      ∫ y, CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ (u k)) y - H y) ≤ 4 * (1 / ((k : ℝ) + 1)) := by
    intro k
    refine split_bound (Breakdown.CellCert.Reduction.CutoffSecondApproxInternal.fullSecondSq_cont.comp_aestronglyMeasurable
      ((hD2 k).aestronglyMeasurable.sub hv.measurable_second)) (huHi k) (hwHi k) (fun y => ?_)
      (fun y => fullSecondSq_nonneg _) (huHle k) (hwHle k)
    have e : fderiv ℝ (fderiv ℝ (u k)) y - H y =
        (fderiv ℝ (fderiv ℝ (u k)) y - fderiv ℝ (fderiv ℝ (w k)) y) + (fderiv ℝ (fderiv ℝ (w k)) y - H y) := by
      abel
    show CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ (u k)) y - H y) ≤ _
    rw [e]
    exact fullSecondSq_add_le _ _
  have ht : Tendsto (fun k : ℕ => 4 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 : ℝ)
    rwa [mul_zero] at h
  refine ⟨u, hut, fun k => (bG k).1, ?_, fun k => (bH k).1, ?_⟩
  · exact squeeze_zero (fun k => integral_nonneg fun y => SteadyCert.entrySq_nonneg _) (fun k => (bG k).2) ht
  · exact squeeze_zero (fun k => integral_nonneg fun y => fullSecondSq_nonneg _) (fun k => (bH k).2) ht

theorem gradientSecondApprox : GradientSecondApproxStatement :=
  gradientSecondApprox_of mollifySecondApprox cutoffSecondApprox

end Reduction

end CellCert

end Breakdown
