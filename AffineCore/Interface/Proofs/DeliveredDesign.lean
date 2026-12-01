/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Interface.Statement.Hypotheses

/-!
# Proposition 6.1, part H1: admissibility and profile bounds

Part H1 of Proposition 6.1: the design is admissible and the profile bounds hold, at every stage for
every readout in standing with Theorem A (`DeliveredDesignStatement.proof`). Both facts are read off
the standing hypotheses.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore

open Planar Cascade StageAnalysis TwoScale

namespace Interface

/-- Proposition 6.1 (H1). Under the standing hypotheses and `Largeness`, the cascade hypothesis H1
holds at every stage. -/
theorem DeliveredDesignStatement.proof : DeliveredDesignStatement := by
  intro W Lc A C P B ε _ K N1 k S hA _ m _
  exact ⟨hA.skel.admissible, hA.skel.holds⟩

end Interface

end AffineCore
