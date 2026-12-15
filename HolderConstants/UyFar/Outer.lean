/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.UyFar.Steps.Part02
import HolderConstants.UyFar.Steps.Part04
import HolderConstants.UyFar.Steps.Part06
import HolderConstants.UyFar.Steps.Part08
import HolderConstants.UyFar.Steps.Part10
import HolderConstants.UyFar.Steps.Part12
import HolderConstants.UyFar.Steps.Part14
import HolderConstants.UyFar.Steps.Part16

/-!
# The outer walks of the windows of `C₄(τ)` for `m ≥ 1.338749`

The values of the outer walks `shearOuterWalkFrom` from the nodes `m_j` of the windows of `C₄(τ)`
for `m ≥ 1.338749` (Part I, Lemma 3.5 for `u_y`), whose steps the kernel checks one by one in
`HolderConstants.UyFar.Steps`; with `shearVerticalOuterCost_le_of_walk` they bound `C_out(m_j)`.

## Main results

* `uyFarOuter1_walk`, ..., `uyFarOuter4_walk`: the values of the walks.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

/-- The steps of the stored outer walk from `m1` of `C₄(τ)` pass. -/
theorem uyFarOuter1_steps :
    ∀ k < uyFarOuter1.length, uyFarOuterStep1 (uyFarOuter1.drop k) = true :=
  fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (fun _ h ↦ absurd h (Nat.not_lt_zero _)) uyFarOuter1_steps_0) uyFarOuter1_steps_100)
  uyFarOuter1_steps_113) uyFarOuter1_steps_213) uyFarOuter1_steps_225) uyFarOuter1_steps_325)
  uyFarOuter1_steps_338) uyFarOuter1_steps_438) uyFarOuter1_steps_451 k (lt_of_lt_of_eq hk (by
  decide +kernel))

/-- The value of the outer walk from `m1` of `C₄(τ)`, from `uyFarBottom1` to `(2^20)²`. -/
theorem uyFarOuter1_walk : shearOuterWalkFrom shearCellRatio shearCellRatio uyNode5 uyFarBottom1
    (verticalHighRoot * verticalHighRoot) = some uyFarOuter1Sum :=
  cellWalk_eq_of_walkStepOk uyFarOuter1_steps (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The steps of the stored outer walk from `m2` of `C₄(τ)` pass. -/
theorem uyFarOuter2_steps :
    ∀ k < uyFarOuter2.length, uyFarOuterStep2 (uyFarOuter2.drop k) = true :=
  fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (fun _ h ↦ absurd h
  (Nat.not_lt_zero _)) uyFarOuter2_steps_0) uyFarOuter2_steps_86) uyFarOuter2_steps_186)
  uyFarOuter2_steps_199) uyFarOuter2_steps_299) uyFarOuter2_steps_312) uyFarOuter2_steps_412)
  uyFarOuter2_steps_425 k (lt_of_lt_of_eq hk (by decide +kernel))

/-- The value of the outer walk from `m2` of `C₄(τ)`, from `uyFarBottom2` to `(2^20)²`. -/
theorem uyFarOuter2_walk : shearOuterWalkFrom shearCellRatio shearCellRatio uyFarNode2 uyFarBottom2
    (verticalHighRoot * verticalHighRoot) = some uyFarOuter2Sum :=
  cellWalk_eq_of_walkStepOk uyFarOuter2_steps (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The steps of the stored outer walk from `m3` of `C₄(τ)` pass. -/
theorem uyFarOuter3_steps :
    ∀ k < uyFarOuter3.length, uyFarOuterStep3 (uyFarOuter3.drop k) = true :=
  fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (fun _ h ↦ absurd h
  (Nat.not_lt_zero _)) uyFarOuter3_steps_0) uyFarOuter3_steps_76) uyFarOuter3_steps_176)
  uyFarOuter3_steps_189) uyFarOuter3_steps_289) uyFarOuter3_steps_302) uyFarOuter3_steps_402)
  uyFarOuter3_steps_414 k (lt_of_lt_of_eq hk (by decide +kernel))

/-- The value of the outer walk from `m3` of `C₄(τ)`, from `uyFarBottom3` to `(2^20)²`. -/
theorem uyFarOuter3_walk : shearOuterWalkFrom shearCellRatio shearCellRatio uyFarNode3 uyFarBottom3
    (verticalHighRoot * verticalHighRoot) = some uyFarOuter3Sum :=
  cellWalk_eq_of_walkStepOk uyFarOuter3_steps (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The steps of the stored outer walk from `m4` of `C₄(τ)` pass. -/
theorem uyFarOuter4_steps :
    ∀ k < uyFarOuter4.length, uyFarOuterStep4 (uyFarOuter4.drop k) = true :=
  fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _)) uyFarOuter4_steps_0)
  uyFarOuter4_steps_81) uyFarOuter4_steps_181) uyFarOuter4_steps_194) uyFarOuter4_steps_294)
  uyFarOuter4_steps_306) uyFarOuter4_steps_406 k (lt_of_lt_of_eq hk (by decide +kernel))

/-- The value of the outer walk from `m4` of `C₄(τ)`, from `uyFarBottom4` to `(2^20)²`. -/
theorem uyFarOuter4_walk : shearOuterWalkFrom shearCellRatio shearCellRatio uyFarNode4 uyFarBottom4
    (verticalHighRoot * verticalHighRoot) = some uyFarOuter4Sum :=
  cellWalk_eq_of_walkStepOk uyFarOuter4_steps (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end HolderConstants
