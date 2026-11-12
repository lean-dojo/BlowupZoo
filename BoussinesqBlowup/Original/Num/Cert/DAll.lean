/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DAll
public import BoussinesqBlowup.Original.Num.Cert.SubBox1.DAll
public import BoussinesqBlowup.Original.Num.Cert.SubBox2.DAll
public import BoussinesqBlowup.Original.Num.Cert.SubBox3.DAll
public import BoussinesqBlowup.Original.Num.Cert.SubBox4.DAll
public import BoussinesqBlowup.Original.Num.Cert.SubBox5.DAll
public import BoussinesqBlowup.Original.Num.Cert.SubBox6.DAll
public import BoussinesqBlowup.Original.Num.Cert.SubBox7.DAll

/-!
# The dressed cells

The list `dSubBoxes` of the eight dressed cell certificates, the kernel check that they meet exactly
and cover `ψ₀ c₀ ∈ [0, 1/100]`, and `DSubBoxCert.Valid` for each.
-/

public section

open BoussinesqBlowup.Num

namespace BoussinesqBlowup.Num.Cert

/-- The eight dressed cell certificates, cells 0 to 7. -/
def dSubBoxes : List DSubBoxCert :=
  [SubBox0.dsb0, SubBox1.dsb1, SubBox2.dsb2, SubBox3.dsb3, SubBox4.dsb4, SubBox5.dsb5, SubBox6.dsb6,
    SubBox7.dsb7]

/-- `dCellsCover`: the dressed cells meet exactly and cover `ψ₀ c₀ ∈ [0, 1/100]`. -/
theorem dSubBoxes_cover : dCellsCover dSubBoxes = true := by
  decide +kernel

/-- Every dressed cell passes `DSubBoxCert.Valid`. -/
theorem dSubBoxes_ok : ∀ S ∈ dSubBoxes, S.Valid hTab := by
  intro S hS
  simp only [dSubBoxes, List.mem_cons, List.mem_nil_iff, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [SubBox0.dsb0_ok, SubBox1.dsb1_ok, SubBox2.dsb2_ok, SubBox3.dsb3_ok, SubBox4.dsb4_ok,
    SubBox5.dsb5_ok, SubBox6.dsb6_ok, SubBox7.dsb7_ok]

end BoussinesqBlowup.Num.Cert
