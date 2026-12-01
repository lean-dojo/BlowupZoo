/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualInstance
public import NavierStokes.Nonuniqueness.Determinant.ResidualKernelSpec
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

/-!
# The residual kernel with given data rows

`residualKernelOf data dataSum` is the residual kernel of the route (`Determinant.residualKernel`:
the trigonometric table of the nodes `jπ/3612`, the field and profile families, the profile data
and the widths and offsets, none of which depends on the fields) with the data rows `data` of the
seven sources and their sums `dataSum`. The statements of `Determinant.ResidualRows` see the data
only through the first-stage vectors they are given, so `Determinant.residualRows` serves every
family; its compiled `nodePack` reads the data rows of its kernel, and the pairings of a family are
computed with `residualRowsOf data dataSum`. A source of the stored length reads its rows from its
reversed list (`residualKernelOf_dataRow`), and a source whose rows pass the bound check
`signedGuardCheck 128 45 3750` meets the data specification (`dataSpec_of_guard`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted

open CAS.Numerics Determinant

set_option linter.missingDocs true

/-- The residual kernel of the route with the data rows `data`, each source from its last row,
and their stored sums `dataSum`. -/
def residualKernelOf (data : ℕ → List ℕ) (dataSum : ℕ → ℕ) : ResidualKernel :=
  { residualKernel with data, dataSum }

/-- The products and pairings of the residual program over `residualKernelOf data dataSum`, for
the compiled `nodePack`, which reads the data rows of its kernel. -/
def residualRowsOf (data : ℕ → List ℕ) (dataSum : ℕ → ℕ) : ResidualRows :=
  { residualRows with K := residualKernelOf data dataSum }

/-! ### Data rows from list checks -/

section Construction

variable {data : ℕ → List ℕ} {dataSum : ℕ → ℕ}

/-- The data rows of the kernel are `25 · 150` slots of `128` bits. -/
theorem residualKernelOf_width (data : ℕ → List ℕ) (dataSum : ℕ → ℕ) :
    (residualKernelOf data dataSum).w₁ *
      ((residualKernelOf data dataSum).F * (residualKernelOf data dataSum).L) =
      128 * (25 * 150) := rfl

/-- A data row of a source of the stored length is the row of the reversed list. -/
theorem residualKernelOf_dataRow {src m : ℕ}
    (hlen : (data src).length = residualKernel.nrows src) (hm : m < residualKernel.nrows src) :
    (residualKernelOf data dataSum).dataRow src m = (data src).reverse.getD m 0 := by
  unfold ResidualKernel.dataRow
  rw [show (residualKernelOf data dataSum).nrows src = residualKernel.nrows src from rfl,
    show (residualKernelOf data dataSum).data src = data src from rfl, ← hlen] at *
  exact (congrFun (List.getD_reverse _ (hlen ▸ hm)) 0).symm

/-- A source whose rows pass the guard `signedGuardCheck 128 45 3750`: the data
specification. -/
theorem dataSpec_of_guard {src : ℕ} (hlen : (data src).length = residualKernel.nrows src)
    (hsum : dataSum src = listRowSum (data src))
    (hg : (data src).all (signedGuardCheck 128 45 3750) = true) :
    (residualKernelOf data dataSum).DataSpec src := by
  have hrow : ∀ m < residualKernel.nrows src,
      signedGuardCheck 128 45 3750 ((residualKernelOf data dataSum).dataRow src m) = true :=
    fun m hm ↦ by
      rw [residualKernelOf_dataRow hlen hm]
      have hi : m < (data src).reverse.length := by rw [List.length_reverse, hlen]; exact hm
      refine List.all_eq_true.mp hg _ ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.mem_reverse.mp (List.getElem_mem hi)
  refine ⟨hlen, hsum, fun m hm ↦ ?_, fun m hm k hk ↦ ?_⟩
  · rw [residualKernelOf_width]; exact lt_of_signedGuardCheck (hrow m hm)
  · have h := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) (hrow m hm) hk
    rwa [show slotBias 45 = 2 ^ 44 from slotBias_succ 44] at h

end Construction

end NavierStokes.Nonuniqueness.Shifted
