/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Num.Cert.SubBox0.DAll

/-!
# The dressed cell

The list `dSubBoxes` with the dressed cell certificate of cell 0, the kernel check that it covers
`ψ₀ c₀ ∈ [0, 1/800]`, the range of the box `InBox`, and `DSubBoxCert.Valid` for it.
-/

public section

open BoussinesqBlowup.Num

namespace BoussinesqBlowup.Num.Cert

/-- The dressed cell certificate, cell 0. -/
def dSubBoxes : List DSubBoxCert := [SubBox0.dsb0]

/-- `dCellsCover`: the dressed cell covers `ψ₀ c₀ ∈ [0, 1/800]`. -/
theorem dSubBoxes_cover : dCellsCover dSubBoxes = true := by
  decide +kernel

/-- The dressed cell passes `DSubBoxCert.Valid`. -/
theorem dSubBoxes_ok : ∀ S ∈ dSubBoxes, S.Valid hTab := by
  intro S hS
  simp only [dSubBoxes, List.mem_cons, List.mem_nil_iff, or_false] at hS
  subst hS
  exact SubBox0.dsb0_ok

end BoussinesqBlowup.Num.Cert
