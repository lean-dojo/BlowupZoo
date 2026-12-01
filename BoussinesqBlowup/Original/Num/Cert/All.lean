/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox0.All

/-!
# The undressed sub-boxes

The list `subBoxes` of the undressed sub-box certificates, the kernel check that one of them
contains `ψ₀ c₀ = 0`, and `SubBoxCert.Valid` for each.
-/

public section

open BoussinesqBlowup.Num

namespace BoussinesqBlowup.Num.Cert

/-- The undressed sub-box certificates: the sub-box SB0, which contains `ψ₀ c₀ = 0`. -/
def subBoxes : List SubBoxCert :=
  [SubBox0.sb0]

/-- `subBoxesCover`: some sub-box contains `ψ₀ c₀ = 0`. -/
theorem subBoxes_cover : subBoxesCover subBoxes = true := by
  decide +kernel

/-- Every undressed sub-box passes `SubBoxCert.Valid`. -/
theorem subBoxes_ok : ∀ S ∈ subBoxes, S.Valid hTab := by
  intro S hS
  simp only [subBoxes, List.mem_cons, List.mem_nil_iff, or_false] at hS
  subst hS
  exact SubBox0.sb0_ok

end BoussinesqBlowup.Num.Cert
