/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveNodes
public import PDE.Analysis.Topology.Series

/-!
# From a bound for each mode to a bound for the sum over the modes

## Motivation

The eps estimate is proved mode by mode. The node of the coercive theorems is a statement
about the sum of all modes. This module does the summation in an abstract form. It serves
the coercive estimate of a certificate (question `unforced`). The chains coercive and cell
reach it.

## The idea

For each mode `ι` let `T_ι` be a real number, `Pos_ι` a measurable density and `Rest_ι ≤ 0` a
measurable density with `∫∫ Pos_ι⁺ + (−T_ι)⁺ ≤ (T_ι)⁺ + ∫∫ (−Rest_ι)`, where `x⁺` is the positive
part. Summing over `ι` and exchanging sums and integrals of nonnegative measurable functions
gives the same inequality for the sums. If the `T_ι` are summable, the sums of their positive
and negative parts can be replaced by the positive and negative part of `Σ_ι T_ι`. With the
finiteness of `∫∫ Σ_ι (−Rest_ι)` this is `IsSplitLowerBound` for `Σ_ι T_ι`.

## Main results

* **general lemma** `Breakdown.Coercive.SmoothEpsInternal.isSplitLowerBound_of_modes`: if
  `Rest ≤ 0`, `Pos` and `Rest` are measurable for each mode, `T` is summable,
  `∫∫ Σ_ι (−Rest_ι) < ∞`, and the bound holds for each mode, then
  `IsSplitLowerBound (Σ_ι T_ι) Pos Rest 0 0`.
* **general lemma** `Breakdown.Coercive.SmoothEpsInternal.lintegral_tsum_slab`: for measurable
  nonnegative `F_ι`, the integral over one period of `Σ_ι F_ι` is the sum of the integrals.
* **definition** `Breakdown.Coercive.SmoothEpsInternal.slabMeasure`: the product of the
  Lebesgue measure on `[0, 1]` and the volume of `ℝ³`.

## Relations

`Breakdown.Coercive.IsSplitLowerBound` is defined in
`NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`. The module is imported by
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsSetting`. The main lemma is used by
`Breakdown.Coercive.modeEpsEstimateSmoothHolds_of`, and the measure by five modules of the
family.

The module uses the shared lemma `PDE.Analysis.ofReal_eq_ofReal_max_zero` of
`PDE.Analysis.ENNReal.Basic`.

The module uses the shared lemmas `PDE.Analysis.add_ofReal_neg_tsum_le_of_termwise` of
`PDE.Analysis.Topology.Series`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace SmoothEpsInternal

abbrev slabMeasure : Measure (ℝ × Space) := (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)

theorem lintegral_tsum_slab {F : ℤ × ℤ → ℝ × Space → ℝ≥0∞} (hF : ∀ ι, AEMeasurable (F ι) slabMeasure) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι, F ι (σ, y)) = ∑' ι, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, F ι (σ, y) := by
  have hsum : AEMeasurable (fun z => ∑' ι, F ι z) slabMeasure := AEMeasurable.tsum hF
  rw [← lintegral_prod (fun z => ∑' ι, F ι z) hsum, lintegral_tsum hF]
  exact tsum_congr fun ι => lintegral_prod (F ι) (hF ι)

theorem isSplitLowerBound_of_modes {T : ℤ × ℤ → ℝ} {Pos Rest : ℝ → Space → ℤ × ℤ → ℝ}
    (hRest : ∀ σ y ι, Rest σ y ι ≤ 0)
    (hPm : ∀ ι, AEMeasurable (fun z : ℝ × Space => Pos z.1 z.2 ι) slabMeasure)
    (hRm : ∀ ι, AEMeasurable (fun z : ℝ × Space => Rest z.1 z.2 ι) slabMeasure)
    (hT : Summable T)
    (hfin : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι, ENNReal.ofReal (-Rest σ y ι)) < ⊤)
    (hmode : ∀ ι, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (Pos σ y ι)) + ENNReal.ofReal (-T ι)
      ≤ ENNReal.ofReal (T ι) + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-Rest σ y ι)) :
    IsSplitLowerBound (∑' ι, T ι) Pos Rest (fun _ _ => 0) (fun _ _ => 0) := by
  have hR0 : ∀ σ y, (∑' ι, ENNReal.ofReal (Rest σ y ι)) = 0 := fun σ y =>
    tsum_eq_zero_iff.mpr fun ι => ENNReal.ofReal_of_nonpos (hRest σ y ι)
  refine ⟨?_, ?_⟩
  · simpa only [neg_zero, ENNReal.ofReal_zero, add_zero] using hfin
  · simp only [neg_zero, ENNReal.ofReal_zero, add_zero, hR0]
    have sP := lintegral_tsum_slab (F := fun ι z => ENNReal.ofReal (Pos z.1 z.2 ι))
      (fun ι => (hPm ι).ennreal_ofReal)
    have sR := lintegral_tsum_slab (F := fun ι z => ENNReal.ofReal (-Rest z.1 z.2 ι))
      (fun ι => (hRm ι).neg.ennreal_ofReal)
    simp only at sP sR
    rw [sP, sR]
    apply add_ofReal_neg_tsum_le_of_termwise hT
    calc (∑' ι, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (Pos σ y ι)) + ∑' ι, ENNReal.ofReal (-T ι)
        = ∑' ι, ((∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (Pos σ y ι)) + ENNReal.ofReal (-T ι)) :=
          tsum_add.symm
      _ ≤ ∑' ι, (ENNReal.ofReal (T ι) + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-Rest σ y ι)) :=
          tsum_le_tsum hmode
      _ = _ := tsum_add

end SmoothEpsInternal

end Coercive

end Breakdown
