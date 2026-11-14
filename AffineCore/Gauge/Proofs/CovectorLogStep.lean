/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Proofs.CovectorLogHighStage
import AffineCore.Gauge.Proofs.CovectorLogLowStage
import AffineCore.Gauge.Proofs.CovectorLogRhsMember
import AffineCore.Gauge.Proofs.CovectorLogRow
import AffineCore.Gauge.Proofs.CovectorLogSmallness

/-!
# Proposition 4.11, row E2: the induction step for the log lengths

The step of Proposition 4.11 for row E2 on `ρ_q = log |ζ_q|`: if every row holds to order `n`, then
`ρ_q` is laddered to order `n + 1` with bound `ρ_+` and the E2 weights
(`CovectorLogStepStatement.proof`). It combines the leaves `V2_small` (small couplings), `V2_3` (the
ladder of the right side `Vrho` of the equation of `ρ_q`), `V2_7`, `V2_8` (comparison of weights)
and `V2_9` (integration).
-/

public section

namespace AffineCore

/-- The induction step for `ρ_q` in row E2 of Proposition 4.11: if every row holds to order `n`,
`ρ_q` is laddered to order `n + 1` with bound `ρ_+` and the E2 weights. -/
theorem CovectorLogStepStatement.proof : CovectorLogStepStatement := by
  intro run H C n hI l hl q hq hql
  have hsm := CovectorLogSmallnessStatement.proof run H l q hl hq hql
  exact CovectorLogRowStatement.proof run H C n l q hI hl hq hql
    (CovectorLogRhsMemberStatement.proof run H C n l q hI hl hq hql hsm.1 hsm.2)
    (CovectorLogHighStageStatement.proof run H l q hl hq hql)
    (CovectorLogLowStageStatement.proof run H l q hl hq hql) (MasterPhi.rho_nonneg _) le_rfl

end AffineCore
