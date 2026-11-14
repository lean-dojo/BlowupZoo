/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Readout

/-!
# Theorem 7.6, assembled

Theorem 7.6, the readout of the blowup, from its parts: (a) the temperature stays bounded, (b) the
temperature gradient at the origin is unbounded near `T*`, and (c) so is the vorticity
(`BlowupReadoutStatement.proof`).
-/

public section

namespace AffineCore

namespace Assembly

/-- Theorem 7.6 for every assembled solution on a readout in full standing, from parts (a), (b),
(c). -/
theorem BlowupReadoutStatement.proof (ha : TemperatureBoundedStatement)
    (hb : GradientBlowupStatement)
    (hc : VorticityBlowupStatement) : BlowupReadoutStatement := by
  intro W A C P B ε N1 k S hH θ p fθ u fu hasm
  exact ⟨ha W A C P B ε N1 k S hH θ p fθ u fu hasm, hb W A C P B ε N1 k S hH θ p fθ u fu hasm,
    hc W A C P B ε N1 k S hH θ p fθ u fu hasm⟩

end Assembly

end AffineCore
