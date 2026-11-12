/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Main

/-!
# From the `InXClass` form to Theorem 1

`XClassBlowupStatement` implies `StaircaseBlowupStatement`, which is the same statement without the
uniqueness clause in `InXClass` (`StaircaseBlowupOfXClassStatement.proof`). The proof drops the last
clause.
-/

public section

noncomputable section
open Set MeasureTheory Filter Topology

namespace AffineCore



namespace Assembly

/-- `XClassBlowupStatement` gives `StaircaseBlowupStatement` by forgetting its `InXClass` uniqueness
clause.
-/
theorem StaircaseBlowupOfXClassStatement.proof : StaircaseBlowupOfXClassStatement := by
  intro h A₀ hA χ₀ hχ
  obtain ⟨T, hT, S, θ, p, fθ, u, fu, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16,
    h17, h18, h19, -⟩ := h A₀ hA χ₀ hχ
  exact ⟨T, hT, S, θ, p, fθ, u, fu, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16,
    h17, h18, h19⟩

end Assembly

end AffineCore
