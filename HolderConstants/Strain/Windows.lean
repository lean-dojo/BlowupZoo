/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Strain.Chain

/-!
# The windows of the table of `C₁` against the chain, checked in the kernel

Each window `(a, t)` of the authors' table of `C₁` passes `strainCap S t` at the first row
`(z, S)` of `strainChain` with `a ≤ z`, and the two bounds of `strainTopWindows` pass
`strainTopCap` at the row `2^30`. The table is checked in its four data parts, one theorem a part.
-/

open PDE.Analysis

namespace HolderConstants

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of about 970 windows against the chain
/-- The windows `1` to `974` of the table of `C₁` pass at the chain. -/
theorem windowsOk_strainWindows₁ : windowsOk strainCap strainChain strainWindows₁ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of about 970 windows against the chain
/-- The windows `975` to `1948` of the table of `C₁` pass at the chain. -/
theorem windowsOk_strainWindows₂ : windowsOk strainCap strainChain strainWindows₂ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of about 970 windows against the chain
/-- The windows `1949` to `2922` of the table of `C₁` pass at the chain. -/
theorem windowsOk_strainWindows₃ : windowsOk strainCap strainChain strainWindows₃ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of about 970 windows against the chain
/-- The windows `2923` to `3895` of the table of `C₁` pass at the chain. -/
theorem windowsOk_strainWindows₄ : windowsOk strainCap strainChain strainWindows₄ = true := by
  decide +kernel

/-- The windows of the table of `C₁` pass at the chain. -/
theorem exists_strainCap_of_mem_strainWindows : ∀ w ∈ strainWindows,
    ∃ r ∈ strainChain, w.1 ≤ r.1 ∧ strainCap r.2 w.2 = true := by
  simp only [strainWindows, List.mem_append]
  rintro w ((((hw | hw) | hw) | hw))
  exacts [exists_mem_of_windowsOk windowsOk_strainWindows₁ w hw,
    exists_mem_of_windowsOk windowsOk_strainWindows₂ w hw,
    exists_mem_of_windowsOk windowsOk_strainWindows₃ w hw,
    exists_mem_of_windowsOk windowsOk_strainWindows₄ w hw]

/-- The bound `2.55` of Lemma 3.1 and the entry of the table for `b = ∞` pass at the row `2^30` of
the chain. -/
theorem windowsOk_strainTopWindows :
    windowsOk strainTopCap strainChain strainTopWindows = true := by
  decide +kernel

end HolderConstants
