/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RunGlue
public import AffineCore.Skeleton.Statement.StageAnalysis.Hypothesis

/-!
# The family trajectory solves the stage field

`solvesOn_family_protocolData`: for an admissible design and nonzero frequencies, every family
trajectory of stage `m` with kick `l` solves the stage field at that kick on `[tin, tb]`, when no
step of the stage falls back to a default.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace FamilyWindow

open Protocol Protocol.StageSetup

/-- For an admissible design and nonzero frequencies, the family trajectory of stage `m` at a kick
in `[0, lamMax]` solves the field at that kick on `[tin, tb]`, given `NoDefault` and nonnegative
rates and blend length. -/
theorem solvesOn_family_protocolData (W : StageWindows) {P : DesignParams} (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (hN : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0)
    (hΓ : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).inp.Gam)
    (hΛ : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).inp.Lam)
    (hbl : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).inp.blendLen /
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).inp.Gam)
    (hnd : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    {l : ℝ}
    (hl : l ∈ Icc 0
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).inp.lamMax) :
    ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) :=
  RunGlue.solvesOn_family (ReadoutAlong.regularInputs_protocolData W hP N1 k m hN hΓ hΛ hbl) hnd hl

end FamilyWindow
end StageAux
end Skeleton
end AffineCore
