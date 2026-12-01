/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CellReduction.ReductionStatements
public import NavierStokes.Unforced.Cert.StatementLemmas
public import PDE.Analysis.ENNReal.Basic
public import PDE.Analysis.Scalar.Powers

/-!
# The gradient term of the gap transfer: a matrix field applied to a perturbation

A matrix field `D` that is at most `n` in `L²` or in `L³` on each time slice, applied to a
perturbation `v`, is bounded in `L²` over a period by the weighted energy `E` of `v` with a constant
weight `w₀ > 0`. `Breakdown.CertReduction.gapGradTerm_of` derives this bound,
`∫₀¹ ∫ |D v|² ≤ (gapGradCoeff w₀ cubic · n)² E`, from four propositions of analysis that the folder
proves. The coefficient is `supBoundFactor w₀` in the `L²` case and `2/(√3 √w₀)` in the `L³` case.
`NavierStokes.Unforced.CellReduction.ReductionClosed` applies the theorem.

## Motivation

The clause `gap_transfer` bounds `∫₀¹ ∫ |(∇δ) v|²`, where `δ` is the difference between the
profile and the model and `v` is a perturbation. This module proves the bound for one piece
`D` of `∇δ` that is bounded in `L²` or in `L³` on each time slice, by the weighted energy. It
serves the cell chain, in the step from a cell system to an extended certificate
(question `unforced`).

## The idea

If `‖D(σ)‖_{L²} ≤ n`, then `∫ |D v|² ≤ ‖v(σ)‖_∞² n²` on the slice, and
`‖v(σ)‖_∞² ≤ s² (‖Δv‖² + w₀ ‖∇v‖²)` with `s = supBoundFactor w₀`. If `‖D(σ)‖_{L³} ≤ n`, the
cubic weight product gives `∫ |D|² |v|² ≤ (4/3) n² ∫ |∇v|²`, and `∫ |∇v|²` is at most the slice
energy divided by `w₀`. Integration over the period gives
`∫₀¹ ∫ |D v|² ≤ (gapGradCoeff w₀ cubic · n)² E`. The coefficient is `s` in the first case and
`2/(√3 √w₀)` in the second.

## Main results

* **all** `Breakdown.CertReduction.gapGradTerm_of`: the propositions `PerturbationSliceHolds`,
  `EnergyBoundsHolds`, `CubicWeightProductHolds` and `PeriodGlueHolds` imply
  `GapGradTermHolds`. That is: for `w₀ > 0`, `n ≥ 0`, a perturbation `v` with gradient `G`, and
  a strongly measurable matrix field `D` with `PieceGradBound cubic (D σ) n` for every `σ`,
  `∫₀¹ ∫ |D v|² ≤ (gapGradCoeff w₀ cubic · n)² weightedEnergy w₀ G H`.

The module has eight further private lemmas.

## Relations

The propositions and `Breakdown.CertReduction.PieceGradBound` are defined in
`NavierStokes.Unforced.CellReduction.ReductionStatements`.
`NavierStokes.Unforced.CellReduction.ReductionClosed` applies the theorem, and
`Breakdown.CertReduction.gapTransferBridge_of` takes its conclusion as a hypothesis.

## What stays open

The theorem is an implication from four propositions of analysis, which the folder proves.
The bound `n` of the piece is a hypothesis.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertReduction

private theorem norm_apply_sq_le (A : Space →L[ℝ] Space) (u : Space) :
    ‖A u‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 := by
  rw [← mul_pow]
  gcongr
  exact A.le_opNorm u

/-- The propositions `PerturbationSliceHolds`, `EnergyBoundsHolds`, `CubicWeightProductHolds` and
`PeriodGlueHolds` imply `GapGradTermHolds`. That is: for `w₀ > 0`, `n ≥ 0`, a perturbation `v` with
gradient `G`, and a strongly measurable matrix field `D` with `PieceGradBound cubic (D σ) n` for
every `σ`, `∫₀¹ ∫ |D v|² ≤ (gapGradCoeff w₀ cubic · n)² weightedEnergy w₀ G H`. -/
theorem gapGradTerm_of (h2 : PerturbationSliceHolds) (h3 : EnergyBoundsHolds)
    (h4 : CubicWeightProductHolds) (h5 : PeriodGlueHolds) : GapGradTermHolds := by
  intro Γ P w₀ n cubic v G H g D hw hn hp hD hbound
  have hfin := energy_lt_top hw.le hp
  have key : ∀ᵐ σ, (∫⁻ y, ENNReal.ofReal (‖D σ y (v σ y)‖ ^ 2)) ≤
      ENNReal.ofReal ((gapGradCoeff w₀ cubic * n) ^ 2) *
        ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2 + w₀ * matSq (G σ y)) := by
    cases cubic with
    | false =>
      have hk : gapGradCoeff w₀ false = supBoundFactor w₀ := by simp [gapGradCoeff]
      rw [hk]
      filter_upwards [h3.1 Γ P w₀ v G H g hw hp] with σ hσ
      have hb : (∫⁻ y, ENNReal.ofReal (‖D σ y‖ ^ 2)) ≤ ENNReal.ofReal (n ^ 2) := by
        have h := hbound σ
        simpa [PieceGradBound] using h
      calc (∫⁻ y, ENNReal.ofReal (‖D σ y (v σ y)‖ ^ 2))
            ≤ ∫⁻ y, ENNReal.ofReal (‖D σ y‖ ^ 2) * ENNReal.ofReal (supBoundFactor w₀ ^ 2 *
                ((∫ z, ‖secondDerivTrace (H σ z)‖ ^ 2) + w₀ * (∫ z, matSq (G σ z)))) := by
              refine lintegral_mono_ae ?_
              filter_upwards [hσ] with y hy
              rw [← ENNReal.ofReal_mul (sq_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ((norm_apply_sq_le _ _).trans ?_)
              exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)
        _ = (∫⁻ y, ENNReal.ofReal (‖D σ y‖ ^ 2)) * ENNReal.ofReal (supBoundFactor w₀ ^ 2 *
                ((∫ z, ‖secondDerivTrace (H σ z)‖ ^ 2) + w₀ * (∫ z, matSq (G σ z)))) :=
              lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (n ^ 2) * ENNReal.ofReal (supBoundFactor w₀ ^ 2 *
                ((∫ z, ‖secondDerivTrace (H σ z)‖ ^ 2) + w₀ * (∫ z, matSq (G σ z)))) := by
              gcongr
        _ = ENNReal.ofReal ((supBoundFactor w₀ * n) ^ 2) *
              ENNReal.ofReal ((∫ z, ‖secondDerivTrace (H σ z)‖ ^ 2) + w₀ * (∫ z, matSq (G σ z))) := by
              rw [← ENNReal.ofReal_mul (sq_nonneg n), ← ENNReal.ofReal_mul (sq_nonneg _)]
              congr 1
              ring
        _ ≤ ENNReal.ofReal ((supBoundFactor w₀ * n) ^ 2) *
              ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2 + w₀ * matSq (G σ y)) := by
              gcongr
              exact sliceEnergy_le (fun z => ‖secondDerivTrace (H σ z)‖ ^ 2)
                (fun z => matSq (G σ z)) hw.le (fun _ => sq_nonneg _) (fun _ => matSq_nonneg _)
    | true =>
      have hk : gapGradCoeff w₀ true = 2 / Real.sqrt 3 / Real.sqrt w₀ := by simp [gapGradCoeff]
      rw [hk]
      filter_upwards [h2 Γ P v G H g hp] with σ hσ
      obtain ⟨hg, _, h6, hG, _⟩ := hσ
      have hb : (∫⁻ y, ENNReal.ofReal (‖D σ y‖ ^ 3)) ≤ ENNReal.ofReal (n ^ 3) := by
        have h := hbound σ
        simpa [PieceGradBound] using h
      have hA : AEStronglyMeasurable (fun y => ‖D σ y‖) volume :=
        (hD.comp_measurable measurable_prodMk_left).norm.aestronglyMeasurable
      have hc4 := h4 (v σ) (G σ) (fun y => ‖D σ y‖) hg h6 hG hA
      have hpow : (∫⁻ y, ENNReal.ofReal (|‖D σ y‖| ^ 3)) ^ ((2 : ℝ) / 3) ≤
          ENNReal.ofReal (n ^ 2) := by
        simp_rw [abs_norm]
        rw [← ofReal_cube_rpow_two_thirds hn]
        exact ENNReal.rpow_le_rpow hb (by norm_num)
      have hc : 0 ≤ (2 / Real.sqrt 3 / Real.sqrt w₀ * n) ^ 2 := sq_nonneg _
      calc (∫⁻ y, ENNReal.ofReal (‖D σ y (v σ y)‖ ^ 2))
            ≤ ∫⁻ y, ENNReal.ofReal (‖D σ y‖ ^ 2 * ‖v σ y‖ ^ 2) :=
              lintegral_mono fun y => ENNReal.ofReal_le_ofReal (norm_apply_sq_le _ _)
        _ ≤ ENNReal.ofReal (4 / 3) * (∫⁻ y, ENNReal.ofReal (|‖D σ y‖| ^ 3)) ^ ((2 : ℝ) / 3) *
              (∫⁻ y, ENNReal.ofReal (matSq (G σ y))) := hc4
        _ ≤ ENNReal.ofReal (4 / 3) * ENNReal.ofReal (n ^ 2) *
              (∫⁻ y, ENNReal.ofReal (matSq (G σ y))) := by
              gcongr
        _ = ENNReal.ofReal ((2 / Real.sqrt 3 / Real.sqrt w₀ * n) ^ 2) *
              (ENNReal.ofReal w₀ * ∫⁻ y, ENNReal.ofReal (matSq (G σ y))) := by
              rw [← ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ← ENNReal.ofReal_mul hc,
                two_div_sqrt_three_div_sqrt_sq hw n]
        _ = ENNReal.ofReal ((2 / Real.sqrt 3 / Real.sqrt w₀ * n) ^ 2) *
              ∫⁻ y, ENNReal.ofReal (w₀ * matSq (G σ y)) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              congr 1
              refine lintegral_congr fun y => ?_
              rw [ENNReal.ofReal_mul hw.le]
        _ ≤ ENNReal.ofReal ((2 / Real.sqrt 3 / Real.sqrt w₀ * n) ^ 2) *
              ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2 + w₀ * matSq (G σ y)) := by
              gcongr with y
              exact le_add_of_nonneg_left (sq_nonneg _)
  have hE : ENNReal.ofReal ((gapGradCoeff w₀ cubic * n) ^ 2 * weightedEnergy (fun _ => w₀) G H) =
      ENNReal.ofReal ((gapGradCoeff w₀ cubic * n) ^ 2) *
        periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w₀ * matSq (G σ y)) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    exact ENNReal.ofReal_toReal hfin.ne
  rw [hE]
  exact h5.2.2.2 _ _ _ (sq_nonneg _) key

end CertReduction

end Breakdown
