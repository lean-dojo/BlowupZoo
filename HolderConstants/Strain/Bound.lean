/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Strain.Steps.Part02
import HolderConstants.Strain.Steps.Part04
import HolderConstants.Strain.Steps.Part06
import HolderConstants.Strain.Steps.Part08
import HolderConstants.Strain.Steps.Part10
import HolderConstants.Strain.Steps.Part12
import HolderConstants.Strain.Windows

/-!
# Part I, Lemma 3.1: the constant `C₁(b)`

The constant `C₁(b) = (4/π) ∫_0^b M(s₂) ds₂` of Part I, Lemma 3.1 (`strainConstant`) is at most
`2.55` for every `b`, and at most each entry of the authors' table of `C₁` on its window. The bounds
come from the chain of slabs `strainChain`, whose steps and bottom slab the kernel checks one by one
in `HolderConstants.Strain.Steps`, and from the check of the windows against the chain in
`HolderConstants.Strain.Windows`, with the rational `piLow < π`.

## Main results

* `strainConstant_le`: Part I, Lemma 3.1, `C₁(b) ≤ 2.55` for every `b`.
* `strainConstant_le_strainWindowInf`: `C₁(b)` is at most the entry of the table for `b = ∞`.
* `strainConstant_le_of_mem_strainWindows`: `C₁(b) ≤ t` for every window `(a, t)` of the table
  and every `b ≤ a`, so on the window that ends at `a`.
-/

open MeasureTheory Set IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

/-- The steps of the chain of slabs of `C₁` pass. -/
theorem strainChain_steps :
    ∀ k < strainNodes.length, chainStepOk strainSlab (strainChain.drop k) = true := fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) strainChain_steps_0) strainChain_steps_31)
    strainChain_steps_62) strainChain_steps_92) strainChain_steps_122) strainChain_steps_152)
    strainChain_steps_182) strainChain_steps_212) strainChain_steps_242) strainChain_steps_272)
    strainChain_steps_302) strainChain_steps_332 k (lt_of_lt_of_eq hk (by decide +kernel))

/-- **The windows of the table of `C₁`.** For every window `(a, t)` of the authors' table of `C₁`
and every `b ≤ a`, `C₁(b) ≤ t`. -/
theorem strainConstant_le_of_mem_strainWindows {w : ℚ × ℚ} (hw : w ∈ strainWindows) {b : ℝ}
    (hb : b ≤ w.1) : strainConstant b ≤ ENNReal.ofReal w.2 := by
  obtain ⟨r, hr, hwr, hcap⟩ := exists_strainCap_of_mem_strainWindows w hw
  have hbr : b ≤ r.1 := hb.trans (by exact_mod_cast hwr)
  exact strainConstant_le_of_boundOk (S := Ioc 0 (r.1 : ℝ))
    (fun s hs ↦ ⟨hs.1, hs.2.le.trans hbr⟩)
    (lintegral_strainCost_le_of_chain strainBottomSlab_eq strainChain_steps hr).2 piLow_lt_pi hcap

/-- **The bounds of `C₁` for every `b`.** For both windows `(2^30, t)` of `strainTopWindows`,
`C₁(b) ≤ t` for every `b`. -/
theorem strainConstant_le_of_mem_strainTopWindows {w : ℚ × ℚ} (hw : w ∈ strainTopWindows)
    (b : ℝ) : strainConstant b ≤ ENNReal.ofReal w.2 := by
  obtain ⟨r, hr, hwr, hcap⟩ := exists_mem_of_windowsOk windowsOk_strainTopWindows w hw
  have hz : strainWalkEnd ≤ r.1 := by
    simp only [strainTopWindows, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact hwr
  exact strainConstant_le_of_boundOk (fun _ hs ↦ hs.1)
    (lintegral_strainCost_le_of_chain_top strainBottomSlab_eq strainChain_steps hr hz) piLow_lt_pi
    hcap

/-- **Part I, Lemma 3.1**: `C₁(b) ≤ 2.55` for every `b`. -/
theorem strainConstant_le (b : ℝ) : strainConstant b ≤ ENNReal.ofReal uxX :=
  strainConstant_le_of_mem_strainTopWindows (List.mem_cons_self ..) b

/-- `C₁(b)` is at most the entry of the authors' table for `b = ∞`, for every `b`. -/
theorem strainConstant_le_strainWindowInf (b : ℝ) :
    strainConstant b ≤ ENNReal.ofReal strainWindowInf :=
  strainConstant_le_of_mem_strainTopWindows (List.mem_cons_of_mem _ (List.mem_singleton_self _)) b

end HolderConstants
