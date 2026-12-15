/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Vertical.Steps.Part02
import HolderConstants.Vertical.Steps.Part04
import HolderConstants.Vertical.Steps.Part06
import HolderConstants.Vertical.Steps.Part08
import HolderConstants.Vertical.Steps.Part10
import HolderConstants.Vertical.Steps.Part12
import HolderConstants.Vertical.Steps.Part14
import HolderConstants.Vertical.Steps.Part16
import HolderConstants.Constants
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearVerticalWalks

/-!
# Part I, Lemma 3.5 for `v_x`: the constant `C₃(τ)`

The constant `C₃(τ) = (C_{mid,2} + τ (C_in + (π/2) √2))/√2` of the Hölder estimate of `v_x` in `y`
of Part I, Lemma 3.5 (`shearVerticalResidualConstant`) satisfies `C₃(τ)/π ≤ 2.60` at the parameter
`τ` of the weight `g₁`. The bound comes from three stored walks of PDEAtlas, whose steps the kernel
checks one by one in `HolderConstants.Vertical.Steps`: the outer walk of `C_{mid,2}` from
`(2^-15)²` to `(2^20)²`, the walk of rows of `C_in` from `(2^-15)²` to `0.5774` and the walk of its
remainder from `0` to `1 - (2^-15)²`, with the rational `τHigh ≥ τ` and the tails of
`shearVerticalResidualConstant_le_of_walks`.

## Main results

* `verticalOuter_walk`, `verticalRows_walk`, `verticalRemainder_walk`: the values of the three
  walks.
* `verticalResidualConstant_le`: Part I, Lemma 3.5, `C₃(τ)/π ≤ 2.60`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

/-- The steps of the stored outer walk of `C₃(τ)` pass. -/
theorem verticalOuter_steps :
    ∀ k < verticalOuter.length, verticalOuterStep (verticalOuter.drop k) = true :=
  fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (fun _ h ↦ absurd h
  (Nat.not_lt_zero _)) verticalOuter_steps_0) verticalOuter_steps_100) verticalOuter_steps_171)
  verticalOuter_steps_271) verticalOuter_steps_328) verticalOuter_steps_428)
  verticalOuter_steps_439) verticalOuter_steps_535) verticalOuter_steps_623)
  verticalOuter_steps_709) verticalOuter_steps_792 k (lt_of_lt_of_eq hk (by decide +kernel))

/-- The steps of the stored walk of rows of `C₃(τ)` pass. -/
theorem verticalRows_steps :
    ∀ k < verticalRows.length, verticalRowStep (verticalRows.drop k) = true :=
  fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _)) verticalRows_steps_0)
  verticalRows_steps_17) verticalRows_steps_37) verticalRows_steps_59) verticalRows_steps_83)
  verticalRows_steps_111) verticalRows_steps_142) verticalRows_steps_180) verticalRows_steps_230)
  verticalRows_steps_330 k (lt_of_lt_of_eq hk (by decide +kernel))

/-- The steps of the stored walk of the remainder of `C₃(τ)` pass. -/
theorem verticalRemainder_steps :
    ∀ k < verticalRemainder.length, verticalRemainderStep (verticalRemainder.drop k) = true :=
  fun k hk ↦
  forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range'
  (forall_lt_add_of_forall_range' (forall_lt_add_of_forall_range' (fun _ h ↦ absurd h
  (Nat.not_lt_zero _)) verticalRemainder_steps_0) verticalRemainder_steps_100)
  verticalRemainder_steps_200) verticalRemainder_steps_300) verticalRemainder_steps_400)
  verticalRemainder_steps_500) verticalRemainder_steps_600) verticalRemainder_steps_700)
  verticalRemainder_steps_800) verticalRemainder_steps_900) verticalRemainder_steps_1000)
  verticalRemainder_steps_1100) verticalRemainder_steps_1200) verticalRemainder_steps_1300 k
  (lt_of_lt_of_eq hk (by decide +kernel))

/-- The value of the outer walk of `C₃(τ)` from `(2^-15)²` to `(2^20)²`. -/
theorem verticalOuter_walk : shearOuterWalk shearCellRatio shearCellRatio
    (verticalLowRoot * verticalLowRoot) (verticalHighRoot * verticalHighRoot) =
      some verticalOuterSum :=
  cellWalk_eq_of_walkStepOk verticalOuter_steps (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The value of the walk of rows of `C₃(τ)` from `(2^-15)²` to `0.5774`. -/
theorem verticalRows_walk : shearRowWalk verticalRowRatio shearCellRatio
    (verticalLowRoot * verticalLowRoot) verticalRowEnd = some verticalRowsSum :=
  cellWalk_eq_of_walkStepOk verticalRows_steps (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The value of the walk of the remainder of `C₃(τ)` from `0` to `1 - (2^-15)²`. -/
theorem verticalRemainder_walk : shearRemainderWalk verticalRemainderRatio
    (1 - verticalLowRoot * verticalLowRoot) = some verticalRemainderSum :=
  cellWalk_eq_of_walkStepOk verticalRemainder_steps (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **Part I, Lemma 3.5 for `v_x`**: `C₃(τ)/π ≤ 2.60`. -/
theorem verticalResidualConstant_le :
    shearVerticalResidualConstant τ / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal vxY :=
  shearVerticalResidualConstant_le_of_walks τ_le_τHigh rfl rfl rfl rfl verticalOuter_walk
    verticalRows_walk verticalRemainder_walk (by decide +kernel)

end HolderConstants
