/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
import AffineCore.Skeleton.Statement.StageAnalysis.OldStrain
import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import AffineCore.Skeleton.Framework.StageAux.GrowthReadings
import AffineCore.Skeleton.Framework.StageAux.SteerM3Core
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Lemma 4.14 (M3), the Riccati law for the slope

We prove `SteerReductionSlopeStatement`. Under the hypotheses of Lemma 4.14, the read-off normalized
slope `v` and the error `d4` are continuous, `v` obeys the Riccati law `v' = f - ksteer v²` with the
first steer profile before clock one and the kick profile after it, and `|c4 - 1|` and `|d4|` are at
most `kRed εs`. `SteerM3Core.steerReductionSlope_core` does the work, given `Θ_m < 0` and the old
gradient bound of Lemma 4.13 (b).
-/

public section

noncomputable section

open Set Real

namespace AffineCore
namespace StageAnalysis

/-- Part `M3` of Lemma 4.14 along the kick family, from the signs part and the old gradient clause
of Lemma 4.13 (b). -/
theorem SteerReductionSlopeStatement.proof (hsigns : SteerReductionSignsStatement)
    (h413b : OldStrainErrorsStatement) :
    SteerReductionSlopeStatement := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hsmall hk hsched m lam t' hND hhyp
  obtain ⟨-, h2m, hH, hB, hBJ, -, -, -, hlam0, hlamle, -⟩ := id hhyp
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hF := Skeleton.StageAux.SteerClosedFacts.facts_of_hypRuns (n := n) hW hP hsmall
      hsched hND hhyp
  have hs := hsigns W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hsmall hk hsched (n + 1)
      lam t' hND hhyp
  refine Skeleton.StageAux.SteerM3Core.steerReductionSlope_core hP hL hLD hεs hsmall hF hhyp
    (fun t ht ↦ by rw [← hF.tOne_eq] at ht; exact (hs t ht).1) fun t ht ↦ ?_
  obtain ⟨-, -, -, -, -, -, hold, -⟩ := h413b W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hsmall hk
    hsched (n + 1) hND lam ⟨hlam0, hlamle⟩ t' h2m hBJ hH hB t ht
  exact hold

end StageAnalysis
end AffineCore
