/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.CellFormBoundSt
public import PDE.Analysis.Scalar.Inequalities

/-!
# The cell form is below the part of the quadratic form on the cell

## Motivation

The bound for one cell has an analytic half: `4π · cellForm ≤ cellPart`
(`CellFormBoundStatement`). The cell form contains squares of row residuals, and the part of the
cell contains the squares of the pairings of the model field with the rows. This module
derives the analytic half from the mode formula for the density and from a bound in modes
that carries a free vector of row multipliers. It serves the analogue with fractional
dissipation (question `unforced`).

## The idea

By `CellDensityModesStatement` the integral of the density over the cell is `4π` times an
integral over the rectangle of a sum over the modes. `CellModeBoundStatement` bounds that
integral from below, for every vector `μ` of row multipliers, by the local cell form minus
the weighted squares of the high coefficients, minus terms that are linear and quadratic in
`μ`. For one row with weight `w > 0` and pairing `ρ`, completing the square gives
`w ρ² ≥ 2 μ ρ - μ² / w`. The proof takes `μ_a = ∑_b reducer b a · w_b`, where
`w_b = ∑_a reducer b a · rowResidual a`. Then `∑_a μ_a · rowResidual a = ∑_b w_b²`, and the
conditions `multiplier_bound`, `reducer_bound` and `far_bound` of `IsCellData` absorb the
quadratic terms in `μ` and replace the far sum of coefficients by the far form.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.cellFormBound_of_modes`: `CellDensityModesStatement`
  and `CellModeBoundStatement` imply `CellFormBoundStatement`: for `1 < α < 5/4`, form data,
  cell data with an axisymmetric weight, a cell `K₂` of a split that agrees almost everywhere
  with `K.solid` and whose rows are `R.rowSet`, every admissible `x` and every `ζ`,
  `4π · cellForm c K S R α B Cl x ζ ≤ Sp.cellPart c α K₂ x ζ`.

A second theorem has the same conclusion and three further hypotheses; it is not listed. The
private lemma `row_square_step` is the completion of the square for one row.

## Relations

The statements are in `NavierStokes.Unforced.FracCell.StCellBound`
(`Breakdown.CellCert.CellAnalysis.CellFormBoundStatement`,
`Breakdown.CellCert.CellAnalysis.CellDensityModesStatement`) and
`NavierStokes.Unforced.FracCell.CellFormBoundSt`
(`Breakdown.CellCert.CellAnalysis.CellModeBoundStatement`). The theorem is used by
`NavierStokes.Unforced.FracCell.CellFormBoundSharp`.

## What stays open

The two statements are hypotheses here. The first is proved in the `CellDensityModes` modules,
up to the identity on circles. The second is derived from the sharp bound in
`NavierStokes.Unforced.FracCell.CellFormBoundSharp`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

theorem cellFormBound_of_modes (h1 : CellDensityModesStatement) (h5 : CellModeBoundStatement) :
    CellFormBoundStatement := by
  intro α hα1 hα2 k N c hc K S B Cl Sp R hd hax K₂ hcell hrow x hx ζ
  obtain ⟨hdens, hpin⟩ := h1 α hα1 hα2 c hc K hd.box hax hd.model_mirror hd.solid_in_region x hx
  have hπ : 0 < Real.pi := Real.pi_pos
  have hset : Finset.univ.filter (fun a => Sp.rowCell a = K₂) = R.rowSet := by
    ext a; simp [hrow]
  obtain ⟨wv, hwv⟩ : ∃ wv : Fin R.reducerCount → ℝ, ∀ b,
      wv b = ∑ a ∈ R.rowSet, R.reducer b a * CellScalars.rowResidual c K S R α B x ζ a :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨μ, hμ0, hμT⟩ : ∃ μ : Fin N → ℝ, (∀ a ∉ R.rowSet, μ a = 0) ∧
      ∀ a ∈ R.rowSet, μ a = ∑ b, R.reducer b a * wv b :=
    ⟨fun a => if a ∈ R.rowSet then ∑ b, R.reducer b a * wv b else 0,
      fun a ha => by simp [ha], fun a ha => by simp [ha]⟩
  have hbase := h5 α hα1 hα2 c hc K S B Cl R hd hax x hx ζ μ hμ0
  have hmult := hd.multiplier_bound μ hμ0
  have hred := hd.reducer_bound wv
  have hfar := hd.far_bound x hx ζ
  obtain ⟨hϑ0, _⟩ := hd.farShare_mem
  have hfar' := (div_le_div_iff_of_pos_right hϑ0).2 hfar
  have hMeq : (∑ a ∈ R.rowSet, ∑ b ∈ R.rowSet, μ a * R.multiplierMatrix a b * μ b) =
      ∑ a ∈ R.rowSet, ∑ b ∈ R.rowSet, (∑ i, R.reducer i a * wv i) * R.multiplierMatrix a b *
        (∑ i, R.reducer i b * wv i) := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [hμT a ha, hμT b hb]
  have hres : (∑ a ∈ R.rowSet, μ a * CellScalars.rowResidual c K S R α B x ζ a) = ∑ b, wv b ^ 2 := by
    rw [Finset.sum_congr rfl fun a ha => by rw [hμT a ha]]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc ∑ a ∈ R.rowSet, R.reducer b a * wv b * CellScalars.rowResidual c K S R α B x ζ a
        = wv b * ∑ a ∈ R.rowSet, R.reducer b a * CellScalars.rowResidual c K S R α B x ζ a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = wv b ^ 2 := by rw [← hwv b, sq]
  have hper : ∀ a ∈ R.rowSet,
      4 * Real.pi * (2 * (μ a * CellScalars.rowResidual c K S R α B x ζ a))
        + 4 * Real.pi * (2 * (μ a * CellScalars.rowYPair c K S R B x.2.2.2.1 ζ x.1 x.2.1 a))
        + 2 * (μ a * l2Pair (CellScalars.highCouplingField c K S x.1 x.2.1) (c.row a))
        - 4 * Real.pi * (μ a ^ 2 / (4 * Real.pi * c.rowWeight a))
      ≤ c.rowWeight a *
          l2Pair (fun y => c.modelFieldOf α x.1 x.2.1 x.2.2.1 x.2.2.2.1 y + x.2.2.2.2 y) (c.row a) ^ 2 :=
    fun a ha => four_pi_mul_sub_sq_div_le (L := CellScalars.lowRowValue c K S α x a)
      (y := CellScalars.rowYPair c K S R B x.2.2.2.1 ζ x.1 x.2.1 a) (hd.rowWeight_pos a ha) rfl
  have hsum := Finset.sum_le_sum hper
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hpinE : (∑ i, 2 * ζ i * ∫ y in Sp.cell K₂, entryInner (x.2.1 y) (c.modelPinField i y)) =
      4 * Real.pi * ∑ i, 2 * ζ i * ∫ p in K.rect, p.1 * modeFieldPair c x.2.1 (c.modelPinField i) p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_congr_set hcell, hpin i]; ring
  have hX3 : ∀ t : ℝ, 4 * Real.pi * (2 / (4 * Real.pi) * t) = 2 * t := fun t => by field_simp
  have h4 : (0 : ℝ) ≤ 4 * Real.pi := by positivity
  have hcore4 := mul_le_mul_of_nonneg_left hbase h4
  have hmult4 := mul_le_mul_of_nonneg_left hmult h4
  have hred4 := mul_le_mul_of_nonneg_left hred h4
  have hfar4 := mul_le_mul_of_nonneg_left hfar' h4
  have hsq : (∑ b : Fin R.reducerCount,
      (∑ a ∈ R.rowSet, R.reducer b a * CellScalars.rowResidual c K S R α B x ζ a) ^ 2) = ∑ b, wv b ^ 2 :=
    Finset.sum_congr rfl fun b _ => by rw [hwv b]
  unfold CellSplit.cellPart CellScalars.cellForm
  rw [hset, hpinE, setIntegral_congr_set hcell, hdens, hsq]
  rw [hMeq] at hmult4
  rw [← hres] at hred4
  have hX := hX3 (∑ a ∈ R.rowSet, μ a * l2Pair (CellScalars.highCouplingField c K S x.1 x.2.1) (c.row a))
  nlinarith [hcore4, hmult4, hred4, hfar4, hsum, hX, hres]

end CellAnalysis

end CellCert

end Breakdown
