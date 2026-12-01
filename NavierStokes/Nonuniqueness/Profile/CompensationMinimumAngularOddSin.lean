/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumTrig
public meta import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.CompensationMinimumTrig -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# Stored angular rows of the compensation lower bound: OddSin

The `150` rows `compensationMinimumAngularRow 2 l` of the odd sines `sin ((2 l + 1) θ)`,
stored in literals of `5` rows computed during elaboration;
`compensationMinimumAngularBlockOddSin b` selects literal `b` by a balanced `cond` tree.
`Certificates.CompensationMinimumAngularRows2` checks every stored row against its definition.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Angular rows `0` to `4` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_0 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (0 + r))

/-- Angular rows `5` to `9` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_1 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (5 + r))

/-- Angular rows `10` to `14` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_2 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (10 + r))

/-- Angular rows `15` to `19` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_3 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (15 + r))

/-- Angular rows `20` to `24` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_4 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (20 + r))

/-- Angular rows `25` to `29` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_5 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (25 + r))

/-- Angular rows `30` to `34` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_6 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (30 + r))

/-- Angular rows `35` to `39` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_7 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (35 + r))

/-- Angular rows `40` to `44` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_8 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (40 + r))

/-- Angular rows `45` to `49` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_9 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (45 + r))

/-- Angular rows `50` to `54` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_10 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (50 + r))

/-- Angular rows `55` to `59` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_11 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (55 + r))

/-- Angular rows `60` to `64` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_12 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (60 + r))

/-- Angular rows `65` to `69` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_13 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (65 + r))

/-- Angular rows `70` to `74` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_14 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (70 + r))

/-- Angular rows `75` to `79` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_15 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (75 + r))

/-- Angular rows `80` to `84` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_16 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (80 + r))

/-- Angular rows `85` to `89` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_17 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (85 + r))

/-- Angular rows `90` to `94` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_18 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (90 + r))

/-- Angular rows `95` to `99` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_19 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (95 + r))

/-- Angular rows `100` to `104` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_20 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (100 + r))

/-- Angular rows `105` to `109` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_21 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (105 + r))

/-- Angular rows `110` to `114` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_22 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (110 + r))

/-- Angular rows `115` to `119` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_23 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (115 + r))

/-- Angular rows `120` to `124` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_24 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (120 + r))

/-- Angular rows `125` to `129` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_25 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (125 + r))

/-- Angular rows `130` to `134` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_26 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (130 + r))

/-- Angular rows `135` to `139` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_27 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (135 + r))

/-- Angular rows `140` to `144` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_28 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (140 + r))

/-- Angular rows `145` to `149` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationMinimumAngularBlockOddSin_29 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 2 (145 + r))

/-- Stored literal `b` of the odd sines `sin ((2 l + 1) θ)`, selected by a balanced `cond` tree. -/
def compensationMinimumAngularBlockOddSin (b : ℕ) : ℕ :=
  cond (Nat.blt b 15)
    (cond (Nat.blt b 7)
      (cond (Nat.blt b 3)
        (cond (Nat.blt b 1)
          compensationMinimumAngularBlockOddSin_0
          (cond (Nat.blt b 2)
            compensationMinimumAngularBlockOddSin_1
            compensationMinimumAngularBlockOddSin_2))
        (cond (Nat.blt b 5)
          (cond (Nat.blt b 4)
            compensationMinimumAngularBlockOddSin_3
            compensationMinimumAngularBlockOddSin_4)
          (cond (Nat.blt b 6)
            compensationMinimumAngularBlockOddSin_5
            compensationMinimumAngularBlockOddSin_6)))
      (cond (Nat.blt b 11)
        (cond (Nat.blt b 9)
          (cond (Nat.blt b 8)
            compensationMinimumAngularBlockOddSin_7
            compensationMinimumAngularBlockOddSin_8)
          (cond (Nat.blt b 10)
            compensationMinimumAngularBlockOddSin_9
            compensationMinimumAngularBlockOddSin_10))
        (cond (Nat.blt b 13)
          (cond (Nat.blt b 12)
            compensationMinimumAngularBlockOddSin_11
            compensationMinimumAngularBlockOddSin_12)
          (cond (Nat.blt b 14)
            compensationMinimumAngularBlockOddSin_13
            compensationMinimumAngularBlockOddSin_14))))
    (cond (Nat.blt b 22)
      (cond (Nat.blt b 18)
        (cond (Nat.blt b 16)
          compensationMinimumAngularBlockOddSin_15
          (cond (Nat.blt b 17)
            compensationMinimumAngularBlockOddSin_16
            compensationMinimumAngularBlockOddSin_17))
        (cond (Nat.blt b 20)
          (cond (Nat.blt b 19)
            compensationMinimumAngularBlockOddSin_18
            compensationMinimumAngularBlockOddSin_19)
          (cond (Nat.blt b 21)
            compensationMinimumAngularBlockOddSin_20
            compensationMinimumAngularBlockOddSin_21)))
      (cond (Nat.blt b 26)
        (cond (Nat.blt b 24)
          (cond (Nat.blt b 23)
            compensationMinimumAngularBlockOddSin_22
            compensationMinimumAngularBlockOddSin_23)
          (cond (Nat.blt b 25)
            compensationMinimumAngularBlockOddSin_24
            compensationMinimumAngularBlockOddSin_25))
        (cond (Nat.blt b 28)
          (cond (Nat.blt b 27)
            compensationMinimumAngularBlockOddSin_26
            compensationMinimumAngularBlockOddSin_27)
          (cond (Nat.blt b 29)
            compensationMinimumAngularBlockOddSin_28
            compensationMinimumAngularBlockOddSin_29))))

end NavierStokes.SpectralProfile
