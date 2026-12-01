/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstanceChartGlue
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.GivenFields
import PDE.Analysis.Scalar.Discrete

/-!
# A chart scalar with second order joins and a constant core is twice differentiable

A chart scalar is glued from polynomials in the chart coordinates `t = |y|/(|y| + L₀)` and
`x = y₃/|y|`, which are not smooth at the origin, so it needs conditions to be `C²` on `ℝ³`. The
main result is `Breakdown.CertCell.Instance.scalarSmoothOfJoins`: for valid chart parameters, if
`IsJoinedScalar 2 S`, `IsConstantCore tStar S` and `S.decay = 0`, then `S.eval P` is of class `C²`.
`NavierStokes.Unforced.CertCell.CellLayerConclusion` uses it for the fields `smooth` and
`derivative_decay` of `Breakdown.CertCell.instanceParts_holds`.

## Motivation

The weights of the coercive estimate that multiply the strain and the vorticity must be
twice continuously differentiable functions on `ℝ³`. In a cell system they are chart
scalars. The chart coordinates `t = |y|/(|y| + L₀)` and `x = y₃/|y|` are not smooth at the
origin. Under which conditions is the function `C²`? The module proves the proposition
`ScalarSmoothOfJoins`. It serves the instance part of the cell layer (question `unforced`).

## The idea

Away from the origin the map `y ↦ (t, x)` is `C²` with `t` in `(0, 1)`, and the glued
function of `(t, x)` is `C²` on `(0, 1) × ℝ` when the pieces join to second order. So the
composition is `C²` there. Near the origin `t` is small, and a chart scalar with a constant
core has all pieces with `t` below `tStar` equal to one constant. So the function is
constant in a neighbourhood of the origin. The decay exponent is zero, so there is no
factor `(1 - t)^d`.

## Main results

* **all** `Breakdown.CertCell.Instance.scalarSmoothOfJoins`: the proposition
  `ScalarSmoothOfJoins`. For valid chart parameters `P` and a chart scalar `S` with
  `IsJoinedScalar 2 S`, `IsConstantCore tStar S` and `S.decay = 0`, the function `S.eval P`
  is twice continuously differentiable on `ℝ³`.
* **all** `Breakdown.CertCell.Instance.SmoothInternal.core_values`: under the first two
  conditions there is a constant `v` such that the upper and the lower spline have the value
  `v` at every `(t, x)` with `0 ≤ t < tStar`.
* **general lemma** `Breakdown.CertCell.Instance.SmoothInternal.pair_contDiffAt`: for valid chart
  parameters, the map `y ↦ (t(y), x(y))` is `C²` at every `y ≠ 0`.
* **general lemma** `Breakdown.CertCell.Instance.SmoothInternal.chartT_continuous`,
  `Breakdown.CertCell.Instance.SmoothInternal.chartT_zero`: `t` is continuous and `t(0) = 0`.

There are 7 further lemmas, on the breaks of a grid and on the range of `t`.

## Relations

The module uses `Breakdown.CertCell.Instance.chartScalar_halves_contDiffOn` of
`NavierStokes.Unforced.CertCell.InstanceChartGlue`. The proposition is defined in
`NavierStokes.Unforced.CertCell.InstanceStatements`. The theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerConclusion`, in the fields `smooth` and
`derivative_decay` of `Breakdown.CertCell.instanceParts_holds`.

## What stays open

Nothing: the proposition is proved for every chart scalar with the three conditions. For
the weights of a cell system the conditions are part of `IsWeightValues`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CertCell

namespace Instance

open CellCert.GivenFields

namespace SmoothInternal

theorem next_break_le_core {l : List ℝ} (hs : l.Pairwise (· < ·)) (h0 : l.head? = some 0) {t s : ℝ}
    (hs_mem : s ∈ l) (ht0 : 0 ≤ t) (hts : t < s) : l.getD (cellIndex l t + 1) 1 ≤ s := by
  match l, hs, h0, hs_mem with
  | [], _, h0, _ => simp at h0
  | a :: r, hs, h0, hs_mem =>
    simp only [List.head?_cons, Option.some.injEq] at h0
    have hr : s ∈ r := by
      rcases List.mem_cons.1 hs_mem with h | h
      · rw [h, h0] at hts
        exact absurd hts (not_lt.2 ht0)
      · exact h
    unfold cellIndex
    rw [List.drop_one, List.tail_cons, List.getD_cons_succ]
    exact getD_length_filter_dropLast_le r (List.pairwise_cons.1 hs).2 hr hts

theorem chartT_pos (P : ChartParams) (hP : IsChartParams P) {y : Space} (hy : y ≠ 0) : 0 < chartT P y :=
  div_pos (norm_pos_iff.2 hy) (add_pos_of_nonneg_of_pos (norm_nonneg y) hP.L0_pos)

theorem chartT_continuous (P : ChartParams) (hP : IsChartParams P) : Continuous (chartT P) :=
  continuous_norm.div (continuous_norm.add continuous_const) fun y =>
    (add_pos_of_nonneg_of_pos (norm_nonneg y) hP.L0_pos).ne'

theorem chartT_zero (P : ChartParams) : chartT P 0 = 0 := by simp [chartT]

/-- For valid chart parameters `P`, the map `y ↦ (chartT P y, heightRatio y)` is `C²` at every
`y ≠ 0`. -/
theorem pair_contDiffAt (P : ChartParams) (hP : IsChartParams P) {y : Space} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (fun z : Space => (chartT P z, heightRatio z)) y := by
  have hn : ContDiffAt ℝ 2 (fun z : Space => ‖z‖) y := contDiffAt_norm ℝ hy
  have hc : ContDiffAt ℝ 2 (fun z : Space => z 2) y :=
    (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ 2 (chartT P) y :=
    hn.div (hn.add contDiffAt_const) (add_pos_of_nonneg_of_pos (norm_nonneg y) hP.L0_pos).ne'
  have h2 : ContDiffAt ℝ 2 heightRatio y := hc.div hn (norm_ne_zero_iff.mpr hy)
  exact h1.prodMk h2

/-- For a chart scalar `S` with `IsJoinedScalar 2 S` and `IsConstantCore tStar S`, the upper and the
lower spline have one constant value for `0 ≤ t < tStar`. That is, there is `v` with
`S.upper.evalHalf t x = v` and `S.lower.evalHalf t x = v` for all `x` and all `0 ≤ t < tStar`. -/
theorem core_values (S : ChartScalar) (hS : IsJoinedScalar 2 S) {tStar : ℝ} (hc : IsConstantCore tStar S) :
    ∃ v : ℂ, ∀ t x : ℝ, 0 ≤ t → t < tStar → S.upper.evalHalf t x = v ∧ S.lower.evalHalf t x = v := by
  obtain ⟨-, hmem, v, hv⟩ := hc
  refine ⟨v, fun t x ht0 hts => ?_⟩
  have hm := hS.upper.mesh
  have hml := hS.lower.mesh
  have hi := CellCert.GivenFields.index_lt_count _ hm.t_first hm.t_last t
  have hnext := next_break_le_core hm.t_sorted hm.t_first hmem ht0 hts
  obtain ⟨hu, hl⟩ := hv _ hi hnext
  constructor
  · unfold Spline.evalHalf
    rw [hu _ (CellCert.GivenFields.index_lt_count _ hm.x_first hm.x_last x), MvPolynomial.eval_C]
  · unfold Spline.evalHalf
    rw [← hS.same_t, hl _ (CellCert.GivenFields.index_lt_count _ hml.x_first hml.x_last x), MvPolynomial.eval_C]

end SmoothInternal

open SmoothInternal

/-- The proposition `ScalarSmoothOfJoins`. For valid chart parameters `P` and a chart scalar `S`
with `IsJoinedScalar 2 S`, `IsConstantCore tStar S` and `S.decay = 0`, the function `S.eval P` is
twice continuously differentiable on `ℝ³`. -/
theorem scalarSmoothOfJoins : ScalarSmoothOfJoins := by
  intro P S tStar hP hS hc hdec
  have hpos : 0 < tStar := hc.1
  obtain ⟨v, hv⟩ := core_values S hS hc
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    have hev : ∀ᶠ z in nhds (0 : Space), chartT P z < tStar := by
      have h := (chartT_continuous P hP).tendsto (0 : Space)
      rw [chartT_zero] at h
      exact h.eventually (gt_mem_nhds hpos)
    have heq : (fun _ : Space => v.re) =ᶠ[nhds 0] S.eval P := by
      filter_upwards [hev] with z hz
      have hz0 := CellCert.GivenFields.chartT_nonneg P hP z
      simp only [ChartScalar.eval, hdec, pow_zero, one_mul]
      split_ifs
      · rw [(hv _ _ hz0 hz).1]
      · rw [(hv _ _ hz0 hz).2]
    exact contDiffAt_const.congr_of_eventuallyEq heq.symm
  · have hg := chartScalar_halves_contDiffOn S hS
    have hmem : (chartT P y, heightRatio y) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ) :=
      ⟨⟨chartT_pos P hP hy, CellCert.GivenFields.chartT_lt_one P hP y⟩, Set.mem_univ _⟩
    have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    have hcomp := (hg.contDiffAt (hopen.mem_nhds hmem)).comp y (pair_contDiffAt P hP hy)
    have heq : (fun p : ℝ × ℝ => if 0 ≤ p.2 then (S.upper.evalHalf p.1 p.2).re
        else (S.lower.evalHalf p.1 (-p.2)).re) ∘ (fun z : Space => (chartT P z, heightRatio z))
          =ᶠ[nhds y] S.eval P := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz
      have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz
      have hiff : 0 ≤ heightRatio z ↔ 0 ≤ z 2 := by
        unfold heightRatio
        exact div_nonneg_iff.trans ⟨fun h => h.elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hnz)),
          fun h => Or.inl ⟨h, hnz.le⟩⟩
      simp only [Function.comp_apply, ChartScalar.eval, hdec, pow_zero, one_mul]
      by_cases h2 : 0 ≤ z 2
      · rw [ite_eq_left (hiff.2 h2), ite_eq_left h2]
      · rw [ite_eq_right (fun h => h2 (hiff.1 h)), ite_eq_right h2]
    exact hcomp.congr_of_eventuallyEq heq.symm

end Instance

end CertCell

end Breakdown
