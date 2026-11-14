/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Assembled

/-!
# Theorem 7.2, assembled

Theorem 7.2 from its parts (o), (a), (b) and (c) (`AssemblyFactsStatement.proof`).
-/

public section

noncomputable section

namespace AffineCore.Assembly

/-- Theorem 7.2 for every readout in full standing and layer fields in `LayersOf`, from its four
parts. -/
theorem AssemblyFactsStatement.proof (ho : AssembledSolutionStatement)
    (ha : ForceSplittingStatement)
    (hb : ForceNormBoundsStatement) (hc : ForcesAdmissibleStatement) : AssemblyFactsStatement := by
  intro W A C P B ε N1 k S hStd θL ψL hL
  exact ⟨ho W A C P B ε N1 k S hStd θL ψL hL, ha W A C P B ε N1 k S hStd θL ψL hL,
    hb W A C P B ε N1 k S hStd θL ψL hL, hc W A C P B ε N1 k S hStd θL ψL hL⟩

end AffineCore.Assembly
