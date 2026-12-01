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
# Stored angular rows of the compensation lower bound: Cos

The `150` rows `compensationMinimumAngularRow 0 l` of the even cosines `cos (2 l θ)`,
stored in literals of `5` rows computed during elaboration;
`compensationMinimumAngularBlockCos b` selects literal `b` by a balanced `cond` tree.
`Certificates.CompensationMinimumAngularRows0` checks every stored row against its definition.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Angular rows `0` to `4` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_0 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (0 + r))

/-- Angular rows `5` to `9` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_1 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (5 + r))

/-- Angular rows `10` to `14` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_2 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (10 + r))

/-- Angular rows `15` to `19` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_3 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (15 + r))

/-- Angular rows `20` to `24` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_4 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (20 + r))

/-- Angular rows `25` to `29` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_5 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (25 + r))

/-- Angular rows `30` to `34` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_6 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (30 + r))

/-- Angular rows `35` to `39` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_7 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (35 + r))

/-- Angular rows `40` to `44` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_8 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (40 + r))

/-- Angular rows `45` to `49` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_9 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (45 + r))

/-- Angular rows `50` to `54` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_10 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (50 + r))

/-- Angular rows `55` to `59` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_11 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (55 + r))

/-- Angular rows `60` to `64` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_12 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (60 + r))

/-- Angular rows `65` to `69` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_13 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (65 + r))

/-- Angular rows `70` to `74` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_14 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (70 + r))

/-- Angular rows `75` to `79` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_15 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (75 + r))

/-- Angular rows `80` to `84` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_16 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (80 + r))

/-- Angular rows `85` to `89` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_17 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (85 + r))

/-- Angular rows `90` to `94` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_18 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (90 + r))

/-- Angular rows `95` to `99` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_19 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (95 + r))

/-- Angular rows `100` to `104` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_20 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (100 + r))

/-- Angular rows `105` to `109` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_21 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (105 + r))

/-- Angular rows `110` to `114` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_22 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (110 + r))

/-- Angular rows `115` to `119` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_23 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (115 + r))

/-- Angular rows `120` to `124` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_24 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (120 + r))

/-- Angular rows `125` to `129` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_25 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (125 + r))

/-- Angular rows `130` to `134` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_26 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (130 + r))

/-- Angular rows `135` to `139` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_27 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (135 + r))

/-- Angular rows `140` to `144` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_28 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (140 + r))

/-- Angular rows `145` to `149` of the even cosines `cos (2 l θ)`. -/
def compensationMinimumAngularBlockCos_29 : ℕ :=
  nat_literal% (packSlots (116 * 2051) 5 fun r ↦
    compensationMinimumAngularRow 0 (145 + r))

/-- Stored literal `b` of the even cosines `cos (2 l θ)`, selected by a balanced `cond` tree. -/
def compensationMinimumAngularBlockCos (b : ℕ) : ℕ :=
  cond (Nat.blt b 15)
    (cond (Nat.blt b 7)
      (cond (Nat.blt b 3)
        (cond (Nat.blt b 1)
          compensationMinimumAngularBlockCos_0
          (cond (Nat.blt b 2)
            compensationMinimumAngularBlockCos_1
            compensationMinimumAngularBlockCos_2))
        (cond (Nat.blt b 5)
          (cond (Nat.blt b 4)
            compensationMinimumAngularBlockCos_3
            compensationMinimumAngularBlockCos_4)
          (cond (Nat.blt b 6)
            compensationMinimumAngularBlockCos_5
            compensationMinimumAngularBlockCos_6)))
      (cond (Nat.blt b 11)
        (cond (Nat.blt b 9)
          (cond (Nat.blt b 8)
            compensationMinimumAngularBlockCos_7
            compensationMinimumAngularBlockCos_8)
          (cond (Nat.blt b 10)
            compensationMinimumAngularBlockCos_9
            compensationMinimumAngularBlockCos_10))
        (cond (Nat.blt b 13)
          (cond (Nat.blt b 12)
            compensationMinimumAngularBlockCos_11
            compensationMinimumAngularBlockCos_12)
          (cond (Nat.blt b 14)
            compensationMinimumAngularBlockCos_13
            compensationMinimumAngularBlockCos_14))))
    (cond (Nat.blt b 22)
      (cond (Nat.blt b 18)
        (cond (Nat.blt b 16)
          compensationMinimumAngularBlockCos_15
          (cond (Nat.blt b 17)
            compensationMinimumAngularBlockCos_16
            compensationMinimumAngularBlockCos_17))
        (cond (Nat.blt b 20)
          (cond (Nat.blt b 19)
            compensationMinimumAngularBlockCos_18
            compensationMinimumAngularBlockCos_19)
          (cond (Nat.blt b 21)
            compensationMinimumAngularBlockCos_20
            compensationMinimumAngularBlockCos_21)))
      (cond (Nat.blt b 26)
        (cond (Nat.blt b 24)
          (cond (Nat.blt b 23)
            compensationMinimumAngularBlockCos_22
            compensationMinimumAngularBlockCos_23)
          (cond (Nat.blt b 25)
            compensationMinimumAngularBlockCos_24
            compensationMinimumAngularBlockCos_25))
        (cond (Nat.blt b 28)
          (cond (Nat.blt b 27)
            compensationMinimumAngularBlockCos_26
            compensationMinimumAngularBlockCos_27)
          (cond (Nat.blt b 29)
            compensationMinimumAngularBlockCos_28
            compensationMinimumAngularBlockCos_29))))

end NavierStokes.SpectralProfile
