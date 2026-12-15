/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Uy.Steps.Part02
import HolderConstants.Uy.Steps.Part04
import HolderConstants.Uy.Steps.Part06
import HolderConstants.Uy.Steps.Part08
import HolderConstants.Uy.Steps.Part10
import HolderConstants.Uy.Steps.Part12
import HolderConstants.Uy.Steps.Part14
import HolderConstants.Uy.Steps.Part16

/-!
# The outer walks of the windows of `C₄(τ)` near `m = 1`

The values of the outer walks `shearOuterWalkFrom` from the nodes `m_j` of the windows of `C₄(τ)`
near `m = 1` (Part I, Lemma 3.5 for `u_y`), whose steps the kernel checks one by one in
`HolderConstants.Uy.Steps`; with `shearVerticalOuterCost_le_of_walk` they bound `C_out(m_j)`.

## Main results

* `uyOuter1_walk`, ..., `uyOuter4_walk`: the values of the walks.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

/-- The steps of the stored outer walk from `m1` of `C₄(τ)` pass. -/
theorem uyOuter1_steps :
    ∀ k < uyOuter1.length, uyOuterStep1 (uyOuter1.drop k) = true :=
  fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (fun _ h ↦ absurd h (Nat.not_lt_zero _)) uyOuter1_steps_0) uyOuter1_steps_100) uyOuter1_steps_129)
  uyOuter1_steps_229) uyOuter1_steps_259) uyOuter1_steps_359) uyOuter1_steps_388)
  uyOuter1_steps_488) uyOuter1_steps_517 k (lt_of_lt_of_eq hk (by decide +kernel))

/-- The value of the outer walk from `m1` of `C₄(τ)`, from `uyBottom1` to `(2^20)²`. -/
theorem uyOuter1_walk : shearOuterWalkFrom shearCellRatio shearCellRatio uyNode1 uyBottom1
    (verticalHighRoot * verticalHighRoot) = some uyOuter1Sum :=
  cellWalk_eq_of_walkStepOk uyOuter1_steps (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The steps of the stored outer walk from `m2` of `C₄(τ)` pass. -/
theorem uyOuter2_steps :
    ∀ k < uyOuter2.length, uyOuterStep2 (uyOuter2.drop k) = true :=
  fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (fun _ h ↦ absurd h
  (Nat.not_lt_zero _)) uyOuter2_steps_0) uyOuter2_steps_74) uyOuter2_steps_174) uyOuter2_steps_203)
  uyOuter2_steps_303) uyOuter2_steps_332) uyOuter2_steps_432) uyOuter2_steps_461 k (lt_of_lt_of_eq
  hk (by decide +kernel))

/-- The value of the outer walk from `m2` of `C₄(τ)`, from `uyBottom2` to `(2^20)²`. -/
theorem uyOuter2_walk : shearOuterWalkFrom shearCellRatio shearCellRatio uyNode2 uyBottom2
    (verticalHighRoot * verticalHighRoot) = some uyOuter2Sum :=
  cellWalk_eq_of_walkStepOk uyOuter2_steps (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The steps of the stored outer walk from `m3` of `C₄(τ)` pass. -/
theorem uyOuter3_steps :
    ∀ k < uyOuter3.length, uyOuterStep3 (uyOuter3.drop k) = true :=
  fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (fun _ h ↦ absurd h
  (Nat.not_lt_zero _)) uyOuter3_steps_0) uyOuter3_steps_70) uyOuter3_steps_170) uyOuter3_steps_199)
  uyOuter3_steps_299) uyOuter3_steps_328) uyOuter3_steps_428) uyOuter3_steps_458 k (lt_of_lt_of_eq
  hk (by decide +kernel))

/-- The value of the outer walk from `m3` of `C₄(τ)`, from `uyBottom3` to `(2^20)²`. -/
theorem uyOuter3_walk : shearOuterWalkFrom shearCellRatio shearCellRatio uyNode3 uyBottom3
    (verticalHighRoot * verticalHighRoot) = some uyOuter3Sum :=
  cellWalk_eq_of_walkStepOk uyOuter3_steps (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The steps of the stored outer walk from `m4` of `C₄(τ)` pass. -/
theorem uyOuter4_steps :
    ∀ k < uyOuter4.length, uyOuterStep4 (uyOuter4.drop k) = true :=
  fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _)) uyOuter4_steps_0)
  uyOuter4_steps_93) uyOuter4_steps_193) uyOuter4_steps_222) uyOuter4_steps_322) uyOuter4_steps_352)
  uyOuter4_steps_452 k (lt_of_lt_of_eq hk (by decide +kernel))

/-- The value of the outer walk from `m4` of `C₄(τ)`, from `uyBottom4` to `(2^20)²`. -/
theorem uyOuter4_walk : shearOuterWalkFrom shearCellRatio shearCellRatio uyNode4 uyBottom4
    (verticalHighRoot * verticalHighRoot) = some uyOuter4Sum :=
  cellWalk_eq_of_walkStepOk uyOuter4_steps (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end HolderConstants
