/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Residual.Steps.Part24
import HolderConstants.Residual.Steps.Part25
import HolderConstants.Residual.Steps.Part26
import HolderConstants.Residual.Steps.Part27
import HolderConstants.Residual.Steps.Part28
import HolderConstants.Residual.Steps.Part29
import HolderConstants.Residual.Lower

/-!
# Part I, Lemma 3.4 for `v_x`: the constant `C₁(τ)`

The constant `C₁(τ)` of the Hölder estimate of `v_x` in `x` of Part I, Lemma 3.4
(`shearResidualConstant`) satisfies `C₁(τ)/π ≤ 2.53` at the parameter `τ` of the weight `g₁`. The
bound comes from four chains of slabs, one for each range of `B`, whose steps the kernel checks one
by one in `HolderConstants.Residual.Steps`, from the lower table `residualTable`, which the kernel
checks in `HolderConstants.Residual.LowerSteps`, with the rational `τHigh ≥ τ` and the checks of
the tails of the envelope below `(2^-10)²` and above `(2^15)²`.

## Main results

* `residualConstant_le`: Part I, Lemma 3.4, `C₁(τ)/π ≤ 2.53`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

/-- The steps of the chain 1 of `v_x` pass. -/
theorem residualChain1_steps :
    ∀ k < residualRows1.length, residualStep1 (residualChain1.drop k) = true := fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) residualChain1_steps_0) residualChain1_steps_119)
    residualChain1_steps_188) residualChain1_steps_241)
    residualChain1_steps_294 k (lt_of_lt_of_eq hk (by decide +kernel))

/-- The steps of the chain 2 of `v_x` pass. -/
theorem residualChain2_steps :
    ∀ k < residualRows2.length, residualStep2 (residualChain2.drop k) = true := fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) residualChain2_steps_0) residualChain2_steps_108)
    residualChain2_steps_179) residualChain2_steps_227) residualChain2_steps_276)
    residualChain2_steps_324 k (lt_of_lt_of_eq hk (by decide +kernel))

/-- The steps of the chain 3 of `v_x` pass. -/
theorem residualChain3_steps :
    ∀ k < residualRows3.length, residualStep3 (residualChain3.drop k) = true := fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) residualChain3_steps_0) residualChain3_steps_115)
    residualChain3_steps_187) residualChain3_steps_238) residualChain3_steps_290)
    residualChain3_steps_341 k (lt_of_lt_of_eq hk (by decide +kernel))

/-- The steps of the chain 4 of `v_x` pass. -/
theorem residualChain4_steps :
    ∀ k < residualRows4.length, residualStep4 (residualChain4.drop k) = true := fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) residualChain4_steps_0) residualChain4_steps_110)
    residualChain4_steps_185) residualChain4_steps_234) residualChain4_steps_283)
    residualChain4_steps_332) residualChain4_steps_381) residualChain4_steps_430)
    residualChain4_steps_517) residualChain4_steps_626) residualChain4_steps_736)
    residualChain4_steps_845 k (lt_of_lt_of_eq hk (by decide +kernel))

/-- **Part I, Lemma 3.4 for `v_x`**: `C₁(τ)/π ≤ 2.53`. -/
theorem residualConstant_le :
    shearResidualConstant τ / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal vxX :=
  shearResidualConstant_le_of_chains (ρ := shearCellRatio)
    (s₁ := residualHead1) (r₁ := residualRows1) (e₁ := residualEnd1) (s₂ := residualHead2)
    (r₂ := residualRows2) (e₂ := residualEnd2) (s₃ := residualHead3) (r₃ := residualRows3)
    (e₃ := residualEnd3) (s₄ := residualHead4) (r₄ := residualRows4) (e₄ := residualEnd4)
    (sa := shearHeadRoot) (sR := shearTailRoot) τ_le_τHigh isShearLowerTable_residualTable
    residualChain1_steps residualChain2_steps residualChain3_steps residualChain4_steps
    (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _))
    (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _))
    (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _))
    (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)) residualLower86_slab
    (by decide +kernel)

end HolderConstants
