/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Proofs.AmplitudeHighStage
import AffineCore.Gauge.Proofs.AmplitudeLowStage
import AffineCore.Gauge.Proofs.AmplitudeRhsMember
import AffineCore.Gauge.Proofs.AmplitudeRow

/-!
# Proposition 4.11, row E3: the induction step for the amplitudes

The step of Proposition 4.11 for row E3: if every row holds to order `n`, the amplitude `-Θ_q` of
each landed layer `q < l` is laddered to order `n + 1` with the E3 weights
(`AmplitudeStepStatement.proof`). Its equation is `(-Θ_q)' = -a_q Ω_q` with
`a_q = calG_q / (N_q |ζ_q|)` (Lemma 4.17 (iv)). The leaves ladder the right side `VP` for every
admissible profile of the effective gradient (`V4_1`), compare the weights (`V4_7`, `V4_8`) and
integrate (`V4_9`).
-/

public section

noncomputable section

namespace AffineCore

/-- The induction step for row E3 of Proposition 4.11: if every row holds to order `n`, the
amplitude of each landed layer `q < l` is laddered to order `n + 1` with the E3 weights. -/
theorem AmplitudeStepStatement.proof : AmplitudeStepStatement := by
  intro run H C n hI l _ q hq hql
  have hl2 : 2 ≤ l := le_trans (Nat.succ_le_succ hq) hql
  exact AmplitudeRowStatement.proof run H C n l q hI hl2 hq hql
    (fun e he hG ↦ AmplitudeRhsMemberStatement.proof run H C n l q e hI hl2 hq hql he hG)
    (AmplitudeHighStageStatement.proof run H l q hl2 hq hql)
    (AmplitudeLowStageStatement.proof run H l q hl2 hq hql) (MasterPhi.rho_nonneg _) le_rfl

end AffineCore

end
