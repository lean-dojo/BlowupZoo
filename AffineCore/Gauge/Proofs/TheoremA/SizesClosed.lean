/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Proofs.TheoremA.SizesZ1Closed
public import AffineCore.Gauge.Proofs.TheoremA.SizesZ10Closed
import AffineCore.Gauge.Proofs.TheoremA.SizesZ2Closed
import AffineCore.Gauge.Proofs.TheoremA.SizesZ3Closed
import AffineCore.Gauge.Proofs.TheoremA.SizesZ4Closed
import AffineCore.Gauge.Proofs.TheoremA.SizesZ5Closed
import AffineCore.Gauge.Proofs.TheoremA.SizesZ6Closed
import AffineCore.Gauge.Proofs.TheoremA.SizesZ7Closed
import AffineCore.Gauge.Proofs.TheoremA.SizesZ8Closed
import AffineCore.Gauge.Proofs.TheoremA.SizesZ9Closed

/-!
# The order zero sizes, assembled

`SizesClosed`: all ten order zero sizes `Z1` to `Z10` of the skeleton hold at every stage for every
readout in standing once `N₁` is large (`SizesClosed.proof`). They are the base case of the
induction of Proposition 4.11.
-/

public section

namespace AffineCore.TheoremA

/-- All ten order zero sizes at every stage for every readout in standing, past the largest of the
ten thresholds. -/
theorem SizesClosed.proof : SizesClosed := by
  intro W P B ε hW hP hC hB
  obtain ⟨M1, g1⟩ := SizesZ1Closed.proof W P B ε hW hP hC hB
  obtain ⟨M2, g2⟩ := SizesZ2Closed.proof W P B ε hW hP hC hB
  obtain ⟨M3, g3⟩ := SizesZ3Closed.proof W P B ε hW hP hC hB
  obtain ⟨M4, g4⟩ := SizesZ4Closed.proof W P B ε hW hP hC hB
  obtain ⟨M5, g5⟩ := SizesZ5Closed.proof W P B ε hW hP hC hB
  obtain ⟨M6, g6⟩ := SizesZ6Closed.proof W P B ε hW hP hC hB
  obtain ⟨M7, g7⟩ := SizesZ7Closed.proof W P B ε hW hP hC hB
  obtain ⟨M8, g8⟩ := SizesZ8Closed.proof W P B ε hW hP hC hB
  obtain ⟨M9, g9⟩ := SizesZ9Closed.proof W P B ε hW hP hC hB
  obtain ⟨M10, g10⟩ := SizesZ10Closed.proof W P B ε hW hP hC hB
  refine ⟨max (max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8))) (max M9 M10), ?_⟩
  intro N1 hN k S hS l hl
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩, ⟨⟨e5, e6⟩, ⟨e7, e8⟩⟩⟩, ⟨e9, e10⟩⟩ := hN
  exact ⟨g1 N1 e1 k S hS l hl, g2 N1 e2 k S hS l hl, g3 N1 e3 k S hS l hl, g4 N1 e4 k S hS l hl,
    g5 N1 e5 k S hS l hl, g6 N1 e6 k S hS l hl, g7 N1 e7 k S hS l hl, g8 N1 e8 k S hS l hl,
    g9 N1 e9 k S hS l hl, g10 N1 e10 k S hS l hl⟩

end AffineCore.TheoremA
