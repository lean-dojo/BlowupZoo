/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import AffineCore.Skeleton.Framework.StageAux.ReductionItemCores
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Lemma 4.14 (M4), the law for the log amplitude

We prove `SteerReductionAmplitudeStatement`: under the hypotheses of Lemma 4.14, the read-off
`log P` is continuous on the steer clock with `(log P)' = ksteer v`. The proof gives
`ReductionItemCores.steerReductionAmplitude_of_theta` the derivative and continuity of `Θ_m` from
`SteerClosedFacts` and its sign from the signs part.
-/

public section

noncomputable section

open Set

namespace AffineCore.StageAnalysis

/-- Part `M4` of Lemma 4.14 along the kick family, from the signs part
`SteerReductionSignsStatement`. -/
theorem SteerReductionAmplitudeStatement.proof (hsigns : SteerReductionSignsStatement) :
    SteerReductionAmplitudeStatement := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hsmall hk hsched m lam t' hND hhyp
  have h2m : 2 ≤ m := hhyp.2.1
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hF :=
    Skeleton.StageAux.SteerClosedFacts.facts_of_hypRuns (n := n) hW hP hsmall hsched hND hhyp
  have hs := hsigns W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hsmall hk hsched (n + 1) lam t' hND
    hhyp
  refine Skeleton.StageAux.ReductionItemCores.steerReductionAmplitude_of_theta hF.Gam_pos ?_
      (hF.N_ne (n + 1) (by omega)) hF.chiOne_pos.ne' ?_ ?_
    (fun t ht ↦ (hs t ht).1) hhyp
  · exact hF.sigma_pos.ne'
  · intro t ht
    rw [hF.tOne_eq] at ht
    exact hF.hasDerivAt_Theta_top ht
  · rw [hF.tOne_eq]
    exact hF.continuousOn_Theta_top

end AffineCore.StageAnalysis
