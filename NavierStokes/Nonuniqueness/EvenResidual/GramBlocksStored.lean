/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock0
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock1
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock2
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock3
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock4
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock5
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock6
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock7
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock8
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock9
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock10
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock11
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock12
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock13
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock14
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock15
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock16
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock17
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock18
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock19
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock20
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock21
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock22
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock23
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock24
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock25
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock26
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock27
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock28
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock29
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock30
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock31
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock32
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock33
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock34
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock35
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvGramBlock36

/-!
# The stored node sums of the even kernel

The block literals `evGramBlockLitN k` of the 37 blocks of `50` nodes from `50 k` (`7` nodes in
the last block) store the node sums of their blocks (`evGramBlocksSpec`). Written by
`Computation/EvenResidual/even-gram-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

/-- The block literal of the block `k`. -/
def evGramBlockLitN (k : ℕ) : ℕ :=
  match k with
  | 0 => evGramBlockLit0
  | 1 => evGramBlockLit1
  | 2 => evGramBlockLit2
  | 3 => evGramBlockLit3
  | 4 => evGramBlockLit4
  | 5 => evGramBlockLit5
  | 6 => evGramBlockLit6
  | 7 => evGramBlockLit7
  | 8 => evGramBlockLit8
  | 9 => evGramBlockLit9
  | 10 => evGramBlockLit10
  | 11 => evGramBlockLit11
  | 12 => evGramBlockLit12
  | 13 => evGramBlockLit13
  | 14 => evGramBlockLit14
  | 15 => evGramBlockLit15
  | 16 => evGramBlockLit16
  | 17 => evGramBlockLit17
  | 18 => evGramBlockLit18
  | 19 => evGramBlockLit19
  | 20 => evGramBlockLit20
  | 21 => evGramBlockLit21
  | 22 => evGramBlockLit22
  | 23 => evGramBlockLit23
  | 24 => evGramBlockLit24
  | 25 => evGramBlockLit25
  | 26 => evGramBlockLit26
  | 27 => evGramBlockLit27
  | 28 => evGramBlockLit28
  | 29 => evGramBlockLit29
  | 30 => evGramBlockLit30
  | 31 => evGramBlockLit31
  | 32 => evGramBlockLit32
  | 33 => evGramBlockLit33
  | 34 => evGramBlockLit34
  | 35 => evGramBlockLit35
  | _ => evGramBlockLit36

/-- For each `k < 37`, the 152 signed 384-bit slots of `evGramBlockLitN k` store the sums of the
eight integer terms for the 19 even fields over the block starting at `50 * k`: 50 nodes for
`k < 36`, seven for `k = 36`. -/
theorem evGramBlocksSpec : EvGramBlocksSpec evGramBlockLitN := by
  intro k hk
  interval_cases k
  · exact evGramBlock0_spec
  · exact evGramBlock1_spec
  · exact evGramBlock2_spec
  · exact evGramBlock3_spec
  · exact evGramBlock4_spec
  · exact evGramBlock5_spec
  · exact evGramBlock6_spec
  · exact evGramBlock7_spec
  · exact evGramBlock8_spec
  · exact evGramBlock9_spec
  · exact evGramBlock10_spec
  · exact evGramBlock11_spec
  · exact evGramBlock12_spec
  · exact evGramBlock13_spec
  · exact evGramBlock14_spec
  · exact evGramBlock15_spec
  · exact evGramBlock16_spec
  · exact evGramBlock17_spec
  · exact evGramBlock18_spec
  · exact evGramBlock19_spec
  · exact evGramBlock20_spec
  · exact evGramBlock21_spec
  · exact evGramBlock22_spec
  · exact evGramBlock23_spec
  · exact evGramBlock24_spec
  · exact evGramBlock25_spec
  · exact evGramBlock26_spec
  · exact evGramBlock27_spec
  · exact evGramBlock28_spec
  · exact evGramBlock29_spec
  · exact evGramBlock30_spec
  · exact evGramBlock31_spec
  · exact evGramBlock32_spec
  · exact evGramBlock33_spec
  · exact evGramBlock34_spec
  · exact evGramBlock35_spec
  · exact evGramBlock36_spec

end NavierStokes.Nonuniqueness.EvenResidual
