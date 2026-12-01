/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Proofs.TimeRegularity.ClockSums

public import AffineCore.Gauge.Proofs.TimeRegularity.SteeringSums
import AffineCore.Gauge.Proofs.TimeRegularity.SteeringSumBound

/-!
# Lemma 4.18 (d): convergence of all the sums

The steering sums, clock sums, tails and truncated sums converge at every order
(`CrossStageSummableStatement.proof`). Each order `b` is at most `Q_m` for `m = b`, so parts (a) and
(b) at a large enough stage give convergence.
-/

public section

namespace AffineCore

namespace TimeRegularity

namespace CrossStageSummableStatement

/-- Every stage index is at most its exponent: `m ≤ Q_m`. -/
private theorem le_Q (P : DesignParams) (m : ℕ) : m ≤ Q P m := by
  unfold Q
  omega

/-- Part (d) from parts (a) (sum) and (b) at every stage. -/
private theorem core (A : Letters) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout)
    (ha : ∀ m : ℕ, 1 ≤ m → SteeringSumBound A P N1 k S m)
    (hb : ∀ m : ℕ, 1 ≤ m → ClockSums A P N1 k S m) : CrossStageSummable A P N1 k S := by
  intro n hn i
  have hm : 1 ≤ max n i := le_trans hn (le_max_left n i)
  have him : i ≤ max n i := le_max_right n i
  have hnQ : n ≤ Q P (max n i) := (le_max_left n i).trans (le_Q P _)
  obtain ⟨hclock, hmin, htail⟩ := hb (max n i) hm
  exact ⟨(ha (max n i) hm n hn hnQ).1, (hclock n hnQ i him).1, (htail n hn hnQ i him).1,
    fun hi ↦ (hmin n hn hnQ i hi (him.trans (Nat.le_succ _))).1⟩

end CrossStageSummableStatement

/-- Lemma 4.18 (d), from parts (a) and (b) beyond their thresholds. -/
theorem CrossStageSummableStatement.proof : CrossStageSummableStatement := by
  intro W A P B ε hW hA hAO hAE hP hPC hB
  obtain ⟨Na, hNa⟩ := SteeringSumsStatement.proof W A P B ε hW hA hAO hAE hP hPC hB
  obtain ⟨Nb, hNb⟩ :=
    ClockSumsStatement.proof SteeringSumBoundStatement.proof W A P B ε hW hA hAO hAE hP hPC hB
  refine ⟨max Na Nb, fun N1 hN1 k S hStd ↦ ?_⟩
  exact TimeRegularity.CrossStageSummableStatement.core A P N1 k S
    (fun m hm ↦ (hNa N1 ((le_max_left _ _).trans hN1) k S hStd m hm).1)
    (hNb N1 ((le_max_right _ _).trans hN1) k S hStd)

end TimeRegularity

end AffineCore
