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
# Stored angular rows of the compensation lower bound: EvenSin

The `150` rows `compensationMinimumAngularRow 1 l` of the even sines `sin ((2 l + 2) θ)`,
stored in literals of `5` rows computed during elaboration;
`compensationMinimumAngularBlockEvenSin b` selects literal `b` by a balanced `cond` tree.
`Certificates.CompensationMinimumAngularRows1` checks every stored row against its definition.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Angular rows `0` to `4` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_0 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (0 + r))

/-- Angular rows `5` to `9` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_1 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (5 + r))

/-- Angular rows `10` to `14` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_2 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (10 + r))

/-- Angular rows `15` to `19` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_3 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (15 + r))

/-- Angular rows `20` to `24` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_4 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (20 + r))

/-- Angular rows `25` to `29` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_5 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (25 + r))

/-- Angular rows `30` to `34` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_6 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (30 + r))

/-- Angular rows `35` to `39` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_7 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (35 + r))

/-- Angular rows `40` to `44` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_8 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (40 + r))

/-- Angular rows `45` to `49` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_9 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (45 + r))

/-- Angular rows `50` to `54` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_10 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (50 + r))

/-- Angular rows `55` to `59` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_11 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (55 + r))

/-- Angular rows `60` to `64` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_12 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (60 + r))

/-- Angular rows `65` to `69` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_13 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (65 + r))

/-- Angular rows `70` to `74` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_14 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (70 + r))

/-- Angular rows `75` to `79` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_15 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (75 + r))

/-- Angular rows `80` to `84` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_16 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (80 + r))

/-- Angular rows `85` to `89` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_17 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (85 + r))

/-- Angular rows `90` to `94` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_18 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (90 + r))

/-- Angular rows `95` to `99` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_19 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (95 + r))

/-- Angular rows `100` to `104` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_20 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (100 + r))

/-- Angular rows `105` to `109` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_21 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (105 + r))

/-- Angular rows `110` to `114` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_22 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (110 + r))

/-- Angular rows `115` to `119` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_23 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (115 + r))

/-- Angular rows `120` to `124` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_24 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (120 + r))

/-- Angular rows `125` to `129` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_25 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (125 + r))

/-- Angular rows `130` to `134` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_26 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (130 + r))

/-- Angular rows `135` to `139` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_27 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (135 + r))

/-- Angular rows `140` to `144` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_28 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (140 + r))

/-- Angular rows `145` to `149` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationMinimumAngularBlockEvenSin_29 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 1 (145 + r))

/-- Stored literal `b` of the even sines `sin ((2 l + 2) θ)`, selected by a balanced `cond` tree. -/
def compensationMinimumAngularBlockEvenSin (b : ℕ) : ℕ :=
  cond (Nat.blt b 15)
    (cond (Nat.blt b 7)
      (cond (Nat.blt b 3)
        (cond (Nat.blt b 1)
          compensationMinimumAngularBlockEvenSin_0
          (cond (Nat.blt b 2)
            compensationMinimumAngularBlockEvenSin_1
            compensationMinimumAngularBlockEvenSin_2))
        (cond (Nat.blt b 5)
          (cond (Nat.blt b 4)
            compensationMinimumAngularBlockEvenSin_3
            compensationMinimumAngularBlockEvenSin_4)
          (cond (Nat.blt b 6)
            compensationMinimumAngularBlockEvenSin_5
            compensationMinimumAngularBlockEvenSin_6)))
      (cond (Nat.blt b 11)
        (cond (Nat.blt b 9)
          (cond (Nat.blt b 8)
            compensationMinimumAngularBlockEvenSin_7
            compensationMinimumAngularBlockEvenSin_8)
          (cond (Nat.blt b 10)
            compensationMinimumAngularBlockEvenSin_9
            compensationMinimumAngularBlockEvenSin_10))
        (cond (Nat.blt b 13)
          (cond (Nat.blt b 12)
            compensationMinimumAngularBlockEvenSin_11
            compensationMinimumAngularBlockEvenSin_12)
          (cond (Nat.blt b 14)
            compensationMinimumAngularBlockEvenSin_13
            compensationMinimumAngularBlockEvenSin_14))))
    (cond (Nat.blt b 22)
      (cond (Nat.blt b 18)
        (cond (Nat.blt b 16)
          compensationMinimumAngularBlockEvenSin_15
          (cond (Nat.blt b 17)
            compensationMinimumAngularBlockEvenSin_16
            compensationMinimumAngularBlockEvenSin_17))
        (cond (Nat.blt b 20)
          (cond (Nat.blt b 19)
            compensationMinimumAngularBlockEvenSin_18
            compensationMinimumAngularBlockEvenSin_19)
          (cond (Nat.blt b 21)
            compensationMinimumAngularBlockEvenSin_20
            compensationMinimumAngularBlockEvenSin_21)))
      (cond (Nat.blt b 26)
        (cond (Nat.blt b 24)
          (cond (Nat.blt b 23)
            compensationMinimumAngularBlockEvenSin_22
            compensationMinimumAngularBlockEvenSin_23)
          (cond (Nat.blt b 25)
            compensationMinimumAngularBlockEvenSin_24
            compensationMinimumAngularBlockEvenSin_25))
        (cond (Nat.blt b 28)
          (cond (Nat.blt b 27)
            compensationMinimumAngularBlockEvenSin_26
            compensationMinimumAngularBlockEvenSin_27)
          (cond (Nat.blt b 29)
            compensationMinimumAngularBlockEvenSin_28
            compensationMinimumAngularBlockEvenSin_29))))

end NavierStokes.SpectralProfile
