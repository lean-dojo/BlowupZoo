/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.CompareStatements
public import NavierStokes.Unforced.Torus.CompareHeatDivFree
public import NavierStokes.Unforced.Torus.CompareChain
public import NavierStokes.Unforced.Torus.CompareLambda
public import NavierStokes.Unforced.Torus.CompareEntryR3
public import NavierStokes.Unforced.Torus.CompareEntryTorus
public import NavierStokes.Unforced.Torus.CompareFrame
public import NavierStokes.Unforced.Torus.CompareWindow
public import NavierStokes.Unforced.Torus.CompareTail
public import NavierStokes.Unforced.Torus.CompareInvSeries
public import NavierStokes.Unforced.Torus.CompareSplit
public import NavierStokes.Unforced.Torus.CompareDilate
public import NavierStokes.Unforced.Torus.CompareSeedEntry
public import NavierStokes.Unforced.Torus.CompareLambdaAssembly
public import NavierStokes.Unforced.Torus.CompareSeedAssembly
import PDE.Analysis.Complex.Definitions

/-!
# The linearized problems on the torus and on the whole space are close for small T

The transfer of a right inverse to the torus needs only the compositions `R (1 - S)⁻¹ Λ` and
`R (1 - S)⁻¹ G` of restriction, inverted shift, source and seed. The main result is
`Breakdown.Periodic.comparisonSmall`: under 18 hypotheses that other modules prove, their versions
on the torus and on `ℝ³` differ by at most `δ` in operator norm for `0 < T < T₀` with `T ≤ 1`.
`NavierStokes.Unforced.Torus.Main` supplies the hypotheses and passes it to
`Breakdown.Periodic.torusBlowup_of_parts`.

## Motivation

Is the linearized problem on the torus, seen through shell data, close to the one on `ℝ³`
when the time `T` of the construction is small? This module proves it, the proposition
`Breakdown.Periodic.ComparisonSmall`, by composing the results of the fourteen `Compare`
modules of the folder. It serves the transfer of the right inverse in the torus chain
(question `unforced`).

## The idea

Both linearized operators have the form `(e, z) ↦ z - S z - G e - Λ R z`, with a shift `S` of
norm below one, a seed `G`, a source operator `Λ` on shell data and a restriction `R` to shell
data. The transfer of a right inverse needs only the two compositions `R (1 - S)⁻¹ Λ` and
`R (1 - S)⁻¹ G`, which act between spaces that are the same on both sides. `ComparisonSmall`
says: for every `δ > 0` there is `T₀ > 0` such that for `0 < T < T₀` the torus versions and
the whole-space versions of both compositions differ by at most `δ` in operator norm. The
first part is `LambdaComparison`: the Neumann series of `(1 - S)⁻¹` is split into finitely
many terms, compared one by one (`WindowBound`), and a geometric tail (`TailBound`). The
second part is `SeedComparison`, a comparison of the free heat flows of transplanted test
fields.

## Main results

* **all** `Breakdown.Periodic.comparisonSmall`: the proposition `ComparisonSmall`, for every
  framework on `Freq.X` with the bilinear term, heat semigroup and dilation of the whole-space
  realization, `P > 0`, `k > 0` with step length at most `1/2`, `e^(-P/(4k)) < θ < 1`,
  `b > 0`, every lift of a finite-dimensional seed to test fields and every approximant.
  Hypotheses: `HeatDivFreeComparison`, `FreeHeatComparison`, `R3LambdaBound`,
  `TorusLambdaBound`, `RestrictR3Bound`, `TransplantNorm`, `OperatorNormBounds`, the
  specifications `SeqOpSpec`, `PieceConvSpec`, `PieceCompSpec`, `PieceOperatorStatement`, and
  seven properties of the whole-space realization (`Freq.FieldOpRealized`,
  `Freq.HeatSemigroup`, `Freq.DilationAlgebra`, `Freq.VelocityDilate`, `Freq.GradSixDecay`,
  `Freq.EmbedNorm`, `Freq.EmbedDilate`).
* **all** `Breakdown.Periodic.comparisonSmall_of_parts`: `LambdaComparison` and
  `SeedComparison` together give `ComparisonSmall`.

## Relations

The proof composes `Breakdown.Periodic.lambdaComparison`, `Breakdown.Periodic.windowBound`,
`Breakdown.Periodic.tailBound`, `Breakdown.Periodic.seedComparison` and the formulas of the
other `Compare` modules. `ComparisonSmall` is defined in
`NavierStokes.Unforced.Torus.StatementsInverse`. The result is the hypothesis `hComp` of
`Breakdown.Periodic.torusBlowup_of_parts`; `NavierStokes.Unforced.Torus.Main` supplies the
two heat comparisons from `Breakdown.Periodic.heatDivFreeComparison` and
`Breakdown.Periodic.freeHeatComparison`.

## What stays open

Nothing inside the module: the theorem is a composition. Its hypotheses are proved in this
folder and in the folder `FreqTr` of the library, and supplied in
`NavierStokes.Unforced.Torus.Main`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

/-- `LambdaComparison` and `SeedComparison` together give `ComparisonSmall`. `ComparisonSmall` says
that for every `δ > 0` there is `T₀ > 0` such that, for `0 < T < T₀` with `T ≤ 1`, the torus
versions and the whole-space versions of two compositions differ by at most `δ` in operator norm.
The compositions are restriction to shell data after the inverted shift after the source operator
(`LambdaComparison`) or after the seed (`SeedComparison`). -/
theorem comparisonSmall_of_parts (hL : LambdaComparison) (hS : SeedComparison) : ComparisonSmall := by
  intro hK F hK' hG hD P k θ b E _ _ _ J ψ A hl hl1 hP hk hL2 hθ hθ1 hb δ hδ
  exact (hL hK F hK' hG hD P k θ b A hl hl1 hP hk hL2 hθ hθ1 hb δ hδ).elim fun T₁ h₁ =>
    (hS hK F hK' hG hD P k θ b E J ψ hl hl1 hP hk hL2 hθ hθ1 hb δ hδ).elim fun T₂ h₂ =>
      ⟨min T₁ T₂, lt_min h₁.1 h₂.1, fun T hT hT1 hTT Jt hJt =>
        ⟨h₁.2 T hT hT1 (lt_of_lt_of_le hTT (min_le_left _ _)),
          h₂.2 T hT hT1 (lt_of_lt_of_le hTT (min_le_right _ _)) Jt hJt⟩⟩

/-- For small `T` the linearized problems on the torus and on `ℝ³` are close through shell data.
This is `ComparisonSmall`: for every `δ > 0` there is `T₀ > 0` such that for `0 < T < T₀` with
`T ≤ 1` the operators `R (1 - S)⁻¹ Λ` and `R (1 - S)⁻¹ G` on the torus differ from those on `ℝ³` by
at most `δ` in norm; the 18 hypotheses are statements that other modules prove. The proof is
`Breakdown.Periodic.comparisonSmall_of_parts` applied to `Breakdown.Periodic.lambdaComparison`,
built from `Breakdown.Periodic.windowBound` and `Breakdown.Periodic.tailBound`, and to
`Breakdown.Periodic.seedComparison`. -/
theorem comparisonSmall (hHLC : HeatDivFreeComparison) (hFHC : FreeHeatComparison)
    (hRB : R3LambdaBound) (hTB : TorusLambdaBound) (hRR : RestrictR3Bound) (hTN : TransplantNorm)
    (hS : SeqOpSpec) (hV : PieceConvSpec) (hC : PieceCompSpec) (hO : OperatorNormBounds)
    (hP : PieceOperatorStatement) (hFR : Freq.FieldOpRealized) (hH : Freq.HeatSemigroup)
    (hD : Freq.DilationAlgebra) (hVD : Freq.VelocityDilate) (hG : Freq.GradSixDecay) (hE : Freq.EmbedNorm)
    (hED : Freq.EmbedDilate) : ComparisonSmall :=
  have hSh : HeatDivFreeShift := heatDivFreeShift hFR hH
  have hCo : HeatDivFreeContinuous := heatDivFreeContinuous hSh hH
  comparisonSmall_of_parts
    (lambdaComparison invSeriesEntry hS hC hO
      (windowBound
        (r3EntryFormula (r3ChainFormula hP) (r3LambdaFormula hS hV hRB hCo) hSh hCo hRB)
        (torusEntryFormula (torusChainFormula hP) (torusLambdaFormula hS hV hTB) hTB)
        (frameChange hVD hD hFR) splitIntegralBound hHLC hRB hTB hRR (advectShellBounds hG hE) hD hCo)
      (tailBound shiftChainNorm hO hRR))
    (seedComparison
      (r3SeedEntry invSeriesEntry hS (r3ChainFormula hP) hO hP)
      (torusSeedEntry invSeriesEntry hS (torusChainFormula hP) hO hP)
      transplantDilate dilateTest hFHC hED hTN hRR hS hC hH hD)

end Breakdown.Periodic
