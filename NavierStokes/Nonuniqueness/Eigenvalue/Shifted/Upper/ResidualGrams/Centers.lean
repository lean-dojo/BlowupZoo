/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block5
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block6
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block7
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block8
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block9
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block10
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block11
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block12
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block13
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block14
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block15
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block16
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block17
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block18
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block19
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block20
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block21
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block22
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block23
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block24
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block25
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block26
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block27
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block28
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block29
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block30
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block31
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block32
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block33
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block34
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block35
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block36
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramEnclosure
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block0 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block1 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block2 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block3 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block4 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block5 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block6 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block7 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block8 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block9 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block10 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block11 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block12 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block13 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block14 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block15 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block16 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block17 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block18 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block19 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block20 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block21 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block22 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block23 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block24 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block25 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block26 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block27 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block28 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block29 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block30 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block31 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block32 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block33 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block34 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block35 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Block36 -- shake: keep

/-!
# The stored node sums and centers of the upper family

The block literals of the 37 blocks of `50` nodes (`gramBlockLitN`, `gramBlocksSpec`) and the
centers of the Gram sums and of the defect sums with the absolute defect bounds, computed during
elaboration from the block totals (`gramCenterLit`, `defCenterLit`). Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (gramCenterPack defCenterPack)

/-- The block literal of the block `k`. -/
def gramBlockLitN (k : ℕ) : ℕ :=
  match k with
  | 0 => gramBlockLit0
  | 1 => gramBlockLit1
  | 2 => gramBlockLit2
  | 3 => gramBlockLit3
  | 4 => gramBlockLit4
  | 5 => gramBlockLit5
  | 6 => gramBlockLit6
  | 7 => gramBlockLit7
  | 8 => gramBlockLit8
  | 9 => gramBlockLit9
  | 10 => gramBlockLit10
  | 11 => gramBlockLit11
  | 12 => gramBlockLit12
  | 13 => gramBlockLit13
  | 14 => gramBlockLit14
  | 15 => gramBlockLit15
  | 16 => gramBlockLit16
  | 17 => gramBlockLit17
  | 18 => gramBlockLit18
  | 19 => gramBlockLit19
  | 20 => gramBlockLit20
  | 21 => gramBlockLit21
  | 22 => gramBlockLit22
  | 23 => gramBlockLit23
  | 24 => gramBlockLit24
  | 25 => gramBlockLit25
  | 26 => gramBlockLit26
  | 27 => gramBlockLit27
  | 28 => gramBlockLit28
  | 29 => gramBlockLit29
  | 30 => gramBlockLit30
  | 31 => gramBlockLit31
  | 32 => gramBlockLit32
  | 33 => gramBlockLit33
  | 34 => gramBlockLit34
  | 35 => gramBlockLit35
  | _ => gramBlockLit36

/-- The block literals store the node sums of their blocks. -/
theorem gramBlocksSpec : GramBlocksSpec residualNodes gramBlockLitN := by
  intro k hk
  interval_cases k
  · exact gramBlock0_spec
  · exact gramBlock1_spec
  · exact gramBlock2_spec
  · exact gramBlock3_spec
  · exact gramBlock4_spec
  · exact gramBlock5_spec
  · exact gramBlock6_spec
  · exact gramBlock7_spec
  · exact gramBlock8_spec
  · exact gramBlock9_spec
  · exact gramBlock10_spec
  · exact gramBlock11_spec
  · exact gramBlock12_spec
  · exact gramBlock13_spec
  · exact gramBlock14_spec
  · exact gramBlock15_spec
  · exact gramBlock16_spec
  · exact gramBlock17_spec
  · exact gramBlock18_spec
  · exact gramBlock19_spec
  · exact gramBlock20_spec
  · exact gramBlock21_spec
  · exact gramBlock22_spec
  · exact gramBlock23_spec
  · exact gramBlock24_spec
  · exact gramBlock25_spec
  · exact gramBlock26_spec
  · exact gramBlock27_spec
  · exact gramBlock28_spec
  · exact gramBlock29_spec
  · exact gramBlock30_spec
  · exact gramBlock31_spec
  · exact gramBlock32_spec
  · exact gramBlock33_spec
  · exact gramBlock34_spec
  · exact gramBlock35_spec
  · exact gramBlock36_spec

/-- The Gram centers of the pairs `a ≤ b < 25`, in signed slots of `128` bits. -/
def gramCenterLit : ℕ := nat_literal% (gramCenterPack gramBlockLitN)

/-- The defect centers and the absolute defect bounds of the fields, in signed slots of `128`
bits. -/
def defCenterLit : ℕ := nat_literal% (defCenterPack gramBlockLitN)

end NavierStokes.Nonuniqueness.Shifted.Upper
