/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Proofs.AngleGapHighStage
import AffineCore.Gauge.Proofs.AngleGapLowStage
import AffineCore.Gauge.Proofs.AngleGapSmallness
import AffineCore.Gauge.Framework.Ladder.RowV1

/-!
# Proposition 4.11, row E1: the induction step for the angle gaps

Proposition 4.11 bounds the time derivatives of the skeleton by an induction on the order `n`: if
every row of the table holds to order `n` with constants `C`, row `r` holds to order `n + 1` with
the constants `stepSeq C n Φ_r`. The step for row E1, the angle gaps `ϑ_q`, is
`AngleGapStepStatement.proof`. It combines three leaves: the smallness of the coupling sizes `T1`,
`T3` (`AngleGapSmallnessStatement`), and the comparison of the integrated weights with the E1
weights away from the diagonal and on it (`AngleGapHighStageStatement`,
`AngleGapLowStageStatement`), through `V1_assembly`.
-/

public section

namespace AffineCore

/-- The induction step for row E1 of Proposition 4.11: if every row holds to order `n`, the angle
gaps are laddered to order `n + 1` with the E1 weights, with ratio `ρ = gauge^8`. -/
theorem AngleGapStepStatement.proof : AngleGapStepStatement :=
  fun run H C n hI ↦
    MasterRun.V1_assembly run H C n hI (MasterPhi.rho_nonneg run.phiEnv) le_rfl
      fun l q hl hq hql ↦
        ⟨AngleGapSmallnessStatement.proof run H l q hl hq hql,
          AngleGapHighStageStatement.proof run H l q hl hq hql,
          AngleGapLowStageStatement.proof run H l q hl hq hql⟩

end AffineCore
