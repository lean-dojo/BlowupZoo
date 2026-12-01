/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.PackedLinearAlgebra

/-!
# The bias row

`biasRow w q` holds the bias `slotBias w` in each of its `q` slots of width `w`, so it is the zero
of the signed packed rows: it lies below `2 ^ (w * q)` (`biasRow_lt'`) and all its signed slots
vanish (`signedSlot_biasRow`). The suffix rows of the gradient moment checks start from it, and it
stands for the missing radial rows in the divergence stencil of the fluid compensation tables.
-/

public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics

/-- The bias row of `q` slots of width `w` is below `2 ^ (w * q)`. -/
theorem biasRow_lt' {w q : ℕ} (hw : 0 < w) : biasRow w q < 2 ^ (w * q) := by
  rw [biasRow, constSlots_eq hw]
  exact packSlots_lt fun _ _ ↦ slotBias_lt w

/-- Every slot `t < q` of the bias row `biasRow w q` has the signed value `0`. -/
theorem signedSlot_biasRow {w q t : ℕ} (hw : 0 < w) (ht : t < q) :
    signedSlot w t (biasRow w q) = 0 := by
  rw [signedSlot, biasRow, constSlots_eq hw, slot_packed_eq (fun _ _ ↦ slotBias_lt w),
    ite_eq_left ht, sub_self]

end NavierStokes.Nonuniqueness.FiniteRank
