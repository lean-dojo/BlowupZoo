/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Proofs.TimeRegularity.SteeringSumBound
import AffineCore.Gauge.Proofs.TimeRegularity.ClockSums

public import AffineCore.Gauge.Proofs.TimeRegularity.CrossStageSummable

/-!
# Lemma 4.18, assembled

Lemma 4.18, the bounds on the sums across stages, from its parts (a), (b) and (d), each beyond its
threshold (`CrossStageSumsStatement.proof`).
-/

public section



namespace AffineCore.TimeRegularity

/-- Lemma 4.18: beyond the largest threshold of parts (a), (b) and (d), the steering and clock sums
are bounded at every stage and summable across stages. -/
theorem CrossStageSumsStatement.proof : CrossStageSumsStatement := by
  intro W A P B ε hW hA hO hE hP hC hB
  obtain ⟨Na, Ha⟩ := SteeringSumsStatement.proof W A P B ε hW hA hO hE hP hC hB
  obtain ⟨Nb, Hb⟩ :=
    ClockSumsStatement.proof SteeringSumBoundStatement.proof W A P B ε hW hA hO hE hP hC hB
  obtain ⟨Nd, Hd⟩ := CrossStageSummableStatement.proof W A P B ε hW hA hO hE hP hC hB
  refine ⟨max Na (max Nb Nd), fun N1 hN1 k S h ↦ ?_⟩
  have hNa : Na ≤ N1 := le_trans (le_max_left _ _) hN1
  have hNb : Nb ≤ N1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN1
  have hNd : Nd ≤ N1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN1
  have Ha' := Ha N1 hNa k S h
  exact ⟨fun m hm ↦ ⟨(Ha' m hm).1, Hb N1 hNb k S h m hm⟩, (Ha' 1 le_rfl).2,
    Hd N1 hNd k S h⟩

end AffineCore.TimeRegularity
