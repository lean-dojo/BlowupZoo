/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.RootDirect
import AffineCore.Skeleton.Framework.StageAux.LandingParam

/-!
# The landing root

We prove `RootClosed`: at every stage in standing, given the stage index and family facts, the
closure gives the landing root. The landing function is continuous in `λ`, negative at `0` and
positive at `λ_max`, its least zero `λ_m` lies in its window, and the family member at `λ_m` is the
protocol readout.
-/

public section

noncomputable section

namespace AffineCore.StageAnalysis

open Leaves

/-- Under the standing hypotheses the landing root exists at every stage without default. Derived
from `GenHeadsRec`, `BoxFactsAtRec`, `GenSchedSlotRec` and `ConstsFactsOfLetters`. -/
theorem RootClosed.proof (hGH : GenHeadsRec) (hBF : BoxFactsAtRec) (hGS : GenSchedSlotRec)
    (hCF : ConstsFactsOfLetters) : RootClosed := by
  exact Skeleton.StageAux.RootDirect.root_closed_of_direct
    (fun _ _ _ _ H hnd htb ↦ Protocol.StageSetup.landing_continuousOn_of_noDefault H hnd htb)
    hGH hBF hGS hCF

end AffineCore.StageAnalysis
