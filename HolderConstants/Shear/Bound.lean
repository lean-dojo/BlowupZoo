/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Shear.Steps.Part05
import HolderConstants.Shear.Steps.Part10
import HolderConstants.Shear.Steps.Part15
import HolderConstants.Shear.Steps.Part20

/-!
# Part I, Lemma 3.4 for `u_y`: the constant `C₂(τ)`

The constant `C₂(τ)` of the Hölder estimate of `u_y` in `x` of Part I, Lemma 3.4
(`shearConstant`) satisfies `C₂(τ)/π ≤ 1.55` at the parameter `τ` of the weight `g₁`. The bound
comes from the chain of segments `shearChain`, whose steps the kernel checks one by one in
`HolderConstants.Shear.Steps`, with the rational `τHigh ≥ τ` and the checks of the tails of the
envelope below `(2^-10)²` and above `(2^15)²`.

## Main results

* `shearConstant_le`: Part I, Lemma 3.4, `C₂(τ)/π ≤ 1.55`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

/-- The steps of the chain of segments of `u_y` pass. -/
theorem shearChain_steps :
    ∀ k < shearNodes.length, shearStep (shearChain.drop k) = true := fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) shearChain_steps_0) shearChain_steps_68)
    shearChain_steps_137) shearChain_steps_205) shearChain_steps_274) shearChain_steps_342)
    shearChain_steps_411) shearChain_steps_479) shearChain_steps_548) shearChain_steps_616)
    shearChain_steps_684) shearChain_steps_753) shearChain_steps_821) shearChain_steps_890)
    shearChain_steps_958) shearChain_steps_1027) shearChain_steps_1095) shearChain_steps_1164)
    shearChain_steps_1232) shearChain_steps_1301 k (lt_of_lt_of_eq hk (by decide +kernel))

/-- **Part I, Lemma 3.4 for `u_y`**: `C₂(τ)/π ≤ 1.55`. -/
theorem shearConstant_le : shearConstant τ / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal uyX :=
  shearConstant_le_of_chain (s := shearHead) (rows := shearNodes) (e := shearTop)
    (sa := shearHeadRoot) (sR := shearTailRoot) τ_le_τHigh shearChain_steps
    (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end HolderConstants
