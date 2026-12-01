/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.CrossStage
import AffineCore.Gauge.Proofs.TimeRegularity.SteeringSums

/-!
# Lemma 4.18 (a), sum part

For `1 ≤ b ≤ Q_m` the steering sum of order `b` converges and is at most `c_Q^b Π_m^b`, at every
stage for every readout in standing and large `N₁` (`SteeringSumBoundStatement.proof`). The schedule
facts give the bound.
-/

public section

noncomputable section

namespace AffineCore.TimeRegularity

open StageAnalysis in
/-- The sum part of Lemma 4.18 (a): beyond a threshold on `N₁`, the steering sums of order
`b ≤ Q_m` converge and are at most `c_Q^b Π_m^b`. -/
theorem SteeringSumBoundStatement.proof : SteeringSumBoundStatement := by
  intro W A P B ε hW _ hO _hE hP _hC _hB
  obtain ⟨C, hC1, hCle, N', hmain⟩ :=
    TimeRegularity.SteeringSumsStatement.exists_steeringSum_bound W P ε hW hP
  refine ⟨N', fun N1 hN1 k S hStd m hm ↦ ?_⟩
  obtain ⟨hsum, _htail⟩ := hmain N1 hN1 k S hStd.kAdmissible hStd.facts m hm
  have hCQ : C ≤ A.cQ := hCle.trans hO.cQ_ge_sum
  refine fun b hb hbQ ↦ ⟨(hsum b hb hbQ).1, (hsum b hb hbQ).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hCQ b)
    (pow_nonneg (TimeRegularity.SteeringSumsStatement.gaugePi_nonneg P N1 m) b)

end AffineCore.TimeRegularity

end
