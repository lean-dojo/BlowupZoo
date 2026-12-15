/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Cross.Steps.Part02
import HolderConstants.Cross.Steps.Part04
import HolderConstants.Cross.Steps.Part06
import HolderConstants.Cross.Steps.Part08
import HolderConstants.Cross.Steps.Part10
import HolderConstants.Cross.Steps.Part12
import HolderConstants.Cross.Windows
import HolderConstants.Strain.Bound

/-!
# Part I, Lemma 3.3 and the table of `C_y`: the constant `C₂(a)`

The constant `C₂(a) = (√2/π) ∫_0^a F` of Part I, Lemma 3.3 (`strainCrossConstant`) is at most
`4.26/π` for every `a`. The vertical Hölder estimate of `u_x` has the constant
`(C₁(b)/2) τ + C₂(a)` (`abs_sub_div_le_vertical` with the weight `g₁`, `C_y = τ C_x`), and the
authors' table of `C_y` bounds it on each window of their mesh and for `b = ∞`. The bounds come
from the chain of blocks `crossChain`, whose steps the kernel checks one by one in
`HolderConstants.Cross.Steps`, from the chain of slabs of `C₁`, from the check of the windows
against both chains in `HolderConstants.Cross.Windows`, with the rational `piLow < π` and the
rational `τHigh ≥ τ`.

## Main results

* `strainCrossConstant_le`: Part I, Lemma 3.3, `C₂(a) ≤ 4.26/π` for every `a`.
* `strainConstant_add_le_of_mem_crossWindows`: `(C₁(b)/2) τ + C₂(a) ≤ y` for every window
  `(a', (y, S))` of the table of `C_y` and all `a, b ≤ a'`, so on the window that ends at `a'`.
* `strainConstant_add_le_crossWindowInf`: `(C₁(b)/2) τ + C₂(a)` is at most the entry of the table
  for `b = ∞`, for all `a` and `b`.
-/

open MeasureTheory Set IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

/-- The steps of the chain of blocks of `C₂` pass. -/
theorem crossChain_steps :
    ∀ k < crossNodes.length, chainStepOk crossStep (crossChain.drop k) = true := fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) crossChain_steps_0) crossChain_steps_36)
    crossChain_steps_71) crossChain_steps_106) crossChain_steps_157) crossChain_steps_546)
    crossChain_steps_771) crossChain_steps_1416) crossChain_steps_1798) crossChain_steps_2489)
    crossChain_steps_3119) crossChain_steps_3748 k (lt_of_lt_of_eq hk (by decide +kernel))

/-- The first row `(2^-16)²` of the chain of `C₂` is the square of a positive rational. -/
theorem crossHeadRoot_pos : 0 < crossHeadRoot := by
  norm_num [crossHeadRoot]

/-- The end `(2^16)²` of the chain of `C₂` is the square of a positive rational. -/
theorem crossTailRoot_pos : 0 < crossTailRoot := by
  norm_num [crossTailRoot]

/-- **Part I, Lemma 3.3**: `C₂(a) ≤ 4.26/π` for every `a`. -/
theorem strainCrossConstant_le (a : ℝ) :
    strainCrossConstant a ≤ ENNReal.ofReal (uxY / Real.pi) := by
  obtain ⟨r, hr, hwr, hcap⟩ :=
    exists_mem_of_windowsOk windowsOk_crossTopWindows _ (List.mem_singleton_self _)
  exact strainCrossConstant_le_of_boundOk (fun _ hs ↦ hs.1)
    (lintegral_crossIntegrand_le_of_chain_top crossHeadRoot_pos crossTailRoot_pos
      crossChain_steps hr hwr) hcap

/-- **The windows of the table of `C_y`.** For every window `(a', (y, S))` of the authors' table
of `C_y` and all `a, b ≤ a'`, `(C₁(b)/2) τ + C₂(a) ≤ y`. -/
theorem strainConstant_add_le_of_mem_crossWindows {w : ℚ × (ℚ × ℤ)} (hw : w ∈ crossWindows)
    {a b : ℝ} (ha : a ≤ w.1) (hb : b ≤ w.1) :
    strainConstant b / 2 * ENNReal.ofReal τ + strainCrossConstant a ≤ ENNReal.ofReal w.2.1 := by
  obtain ⟨r₁, hr₁, hwr₁, hS⟩ := exists_strainSumCap_of_mem_crossWindows w hw
  obtain ⟨r₂, hr₂, hwr₂, hcap⟩ := exists_crossCap_of_mem_crossWindows w hw
  have hS : r₁.2 = w.2.2 := by simpa [strainSumCap] using hS
  have h₁ := (lintegral_strainCost_le_of_chain strainBottomSlab_eq strainChain_steps hr₁).2
  rw [hS] at h₁
  have hb' : b ≤ r₁.1 := hb.trans (by exact_mod_cast hwr₁)
  have ha' : a ≤ r₂.1 := ha.trans (by exact_mod_cast hwr₂)
  exact strainConstant_add_le_of_boundOk (S₁ := Ioc 0 (r₁.1 : ℝ)) (S₂ := Ioc 0 (r₂.1 : ℝ))
    (fun s hs ↦ ⟨hs.1, hs.2.le.trans hb'⟩) h₁ (fun p hp ↦ ⟨hp.1, hp.2.le.trans ha'⟩)
    (lintegral_crossIntegrand_le_of_chain crossHeadRoot_pos crossChain_steps hr₂).2 piLow_lt_pi
    τ_nonneg τ_le_τHigh hcap

/-- **The entry of the table of `C_y` for `b = ∞`.** For all `a` and `b`,
`(C₁(b)/2) τ + C₂(a)` is at most the entry `y_∞` of the authors' table. -/
theorem strainConstant_add_le_crossWindowInf (a b : ℝ) :
    strainConstant b / 2 * ENNReal.ofReal τ + strainCrossConstant a ≤
      ENNReal.ofReal crossWindowInf.1 := by
  obtain ⟨r₁, hr₁, hwr₁, hS⟩ :=
    exists_mem_of_windowsOk windowsOk_strainInfWindows _ (List.mem_singleton_self _)
  obtain ⟨r₂, hr₂, hwr₂, hcap⟩ :=
    exists_mem_of_windowsOk windowsOk_crossInfWindows _ (List.mem_singleton_self _)
  have hS : r₁.2 = crossWindowInf.2 := by simpa [strainSumCap] using hS
  have h₁ := lintegral_strainCost_le_of_chain_top strainBottomSlab_eq strainChain_steps hr₁ hwr₁
  rw [hS] at h₁
  exact strainConstant_add_le_of_boundOk (S₁ := Ioi 0) (S₂ := Ioi 0) (fun _ hs ↦ hs.1) h₁
    (fun _ hp ↦ hp.1)
    (lintegral_crossIntegrand_le_of_chain_top crossHeadRoot_pos crossTailRoot_pos
      crossChain_steps hr₂ hwr₂) piLow_lt_pi τ_nonneg τ_le_τHigh hcap

end HolderConstants
