/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Cross.Chain

/-!
# The windows of the table of `C_y` against the chains, checked in the kernel

Each window `(a, (y, S'))` of the authors' table of `C_y` passes `strainSumCap` at the first row
`(z, S)` of `strainChain` with `a ≤ z` (`S = S'`, so that `S'` bounds `∫_0^a M`) and `crossCap` at
the first row `(p, S)` of `crossChain` with `a ≤ p`. The bound of Lemma 3.3 and the entry of the
table for `b = ∞` pass at the last rows of the chains. The table is checked in its six data parts,
one theorem a part and a chain.
-/

open PDE.Analysis

namespace HolderConstants

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of 650 windows against the chain of `C₁`
/-- The windows `1` to `650` of the table of `C_y` read their sums at the chain of `C₁`. -/
theorem windowsOk_strainSumCap₁ : windowsOk strainSumCap strainChain crossWindows₁ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of 650 windows against the chain of `C₁`
/-- The windows `651` to `1300` of the table of `C_y` read their sums at the chain of `C₁`. -/
theorem windowsOk_strainSumCap₂ : windowsOk strainSumCap strainChain crossWindows₂ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of 650 windows against the chain of `C₁`
/-- The windows `1301` to `1950` of the table of `C_y` read their sums at the chain of `C₁`. -/
theorem windowsOk_strainSumCap₃ : windowsOk strainSumCap strainChain crossWindows₃ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of 650 windows against the chain of `C₁`
/-- The windows `1951` to `2600` of the table of `C_y` read their sums at the chain of `C₁`. -/
theorem windowsOk_strainSumCap₄ : windowsOk strainSumCap strainChain crossWindows₄ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of 650 windows against the chain of `C₁`
/-- The windows `2601` to `3250` of the table of `C_y` read their sums at the chain of `C₁`. -/
theorem windowsOk_strainSumCap₅ : windowsOk strainSumCap strainChain crossWindows₅ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of 645 windows against the chain of `C₁`
/-- The windows `3251` to `3895` of the table of `C_y` read their sums at the chain of `C₁`. -/
theorem windowsOk_strainSumCap₆ : windowsOk strainSumCap strainChain crossWindows₆ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of 650 windows against the chain of `C₂`
/-- The windows `1` to `650` of the table of `C_y` pass at the chain of `C₂`. -/
theorem windowsOk_crossWindows₁ : windowsOk crossCap crossChain crossWindows₁ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of 650 windows against the chain of `C₂`
/-- The windows `651` to `1300` of the table of `C_y` pass at the chain of `C₂`. -/
theorem windowsOk_crossWindows₂ : windowsOk crossCap crossChain crossWindows₂ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of 650 windows against the chain of `C₂`
/-- The windows `1301` to `1950` of the table of `C_y` pass at the chain of `C₂`. -/
theorem windowsOk_crossWindows₃ : windowsOk crossCap crossChain crossWindows₃ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of 650 windows against the chain of `C₂`
/-- The windows `1951` to `2600` of the table of `C_y` pass at the chain of `C₂`. -/
theorem windowsOk_crossWindows₄ : windowsOk crossCap crossChain crossWindows₄ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of 650 windows against the chain of `C₂`
/-- The windows `2601` to `3250` of the table of `C_y` pass at the chain of `C₂`. -/
theorem windowsOk_crossWindows₅ : windowsOk crossCap crossChain crossWindows₅ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the check of 645 windows against the chain of `C₂`
/-- The windows `3251` to `3895` of the table of `C_y` pass at the chain of `C₂`. -/
theorem windowsOk_crossWindows₆ : windowsOk crossCap crossChain crossWindows₆ = true := by
  decide +kernel

/-- The windows of the table of `C_y` read their sums at the chain of `C₁`. -/
theorem exists_strainSumCap_of_mem_crossWindows : ∀ w ∈ crossWindows,
    ∃ r ∈ strainChain, w.1 ≤ r.1 ∧ strainSumCap r.2 w.2 = true := by
  simp only [crossWindows, List.mem_append]
  rintro w ((((((hw | hw) | hw) | hw) | hw) | hw))
  exacts [exists_mem_of_windowsOk windowsOk_strainSumCap₁ w hw,
    exists_mem_of_windowsOk windowsOk_strainSumCap₂ w hw,
    exists_mem_of_windowsOk windowsOk_strainSumCap₃ w hw,
    exists_mem_of_windowsOk windowsOk_strainSumCap₄ w hw,
    exists_mem_of_windowsOk windowsOk_strainSumCap₅ w hw,
    exists_mem_of_windowsOk windowsOk_strainSumCap₆ w hw]

/-- The windows of the table of `C_y` pass at the chain of `C₂`. -/
theorem exists_crossCap_of_mem_crossWindows : ∀ w ∈ crossWindows,
    ∃ r ∈ crossChain, w.1 ≤ r.1 ∧ crossCap r.2 w.2 = true := by
  simp only [crossWindows, List.mem_append]
  rintro w ((((((hw | hw) | hw) | hw) | hw) | hw))
  exacts [exists_mem_of_windowsOk windowsOk_crossWindows₁ w hw,
    exists_mem_of_windowsOk windowsOk_crossWindows₂ w hw,
    exists_mem_of_windowsOk windowsOk_crossWindows₃ w hw,
    exists_mem_of_windowsOk windowsOk_crossWindows₄ w hw,
    exists_mem_of_windowsOk windowsOk_crossWindows₅ w hw,
    exists_mem_of_windowsOk windowsOk_crossWindows₆ w hw]

set_option maxHeartbeats 0 in
-- the kernel walks the 4053 rows of the chain of `C₂` to its last row
/-- The bound `4.26` of Lemma 3.3 passes at the row `(2^16)²` of the chain of `C₂`. -/
theorem windowsOk_crossTopWindows :
    windowsOk crossTopCap crossChain crossTopWindows = true := by
  decide +kernel

/-- The entry of the table of `C_y` for `b = ∞` reads its sum at the row `2^30` of the chain of
`C₁`. -/
theorem windowsOk_strainInfWindows :
    windowsOk strainSumCap strainChain strainInfWindows = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- the kernel walks the 4053 rows of the chain of `C₂` to its last row
/-- The entry of the table of `C_y` for `b = ∞` passes at the row `(2^16)²` of the chain of
`C₂`. -/
theorem windowsOk_crossInfWindows :
    windowsOk crossInfCap crossChain crossInfWindows = true := by
  decide +kernel

end HolderConstants
