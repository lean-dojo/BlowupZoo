/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.RotationIteration
public import CAS.Numerics.TrigTable
public meta import CAS.Numerics.NatLiteral
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import CAS.Numerics.RotationIteration -- shake: keep
meta import CAS.Numerics.TrigTable -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The angular trigonometric rows of the gradient certificate

The angular nodes are those of the compensation lower bound, `θ = (κ - 1) π / 4096`,
`κ ≤ 2050`. The cosines and sines of `k π / 4096`, `k < 8192`, come from the rounded powers of the
rotation by `π / 4096` (`rotationRows`), with the base `trigPi 2048 48 1`; they are within
`4 k` of `2 ^ 48` times their values and carry the bias `2 ^ 50` (`fluidThetaCos`,
`fluidThetaSin`, slots of `52` bits). The row `fluidTrigCosRow k` holds `cos (k θ)` at the `2051`
angular nodes, rebiased to slots of `128` bits, and likewise `fluidTrigSinRow k`; the rows are
stored in literals of five rows, and the certificates `Certificates.FluidTrigRows*` compare every
stored row with its definition.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The biased base `(2 ^ 50 + c, 2 ^ 50 + s)` of the rotation by `π / 4096`, from
`trigPi 2048 48 1`. -/
def fluidThetaBase : ℕ × ℕ :=
  (2 ^ 50 + (trigPi 2048 48 1).1.toNat, 2 ^ 50 + (trigPi 2048 48 1).2.toNat)

/-- The biased cosines of `k π / 4096`, `k < 8192`, in slots of `52` bits. -/
def fluidThetaCos : ℕ :=
  nat_literal% (rotationRows 48 (2 ^ 50) fluidThetaBase.1 fluidThetaBase.2 52 8192).1

/-- The biased sines of `k π / 4096`, `k < 8192`, in slots of `52` bits. -/
def fluidThetaSin : ℕ :=
  nat_literal% (rotationRows 48 (2 ^ 50) fluidThetaBase.1 fluidThetaBase.2 52 8192).2

/-- The row of `cos (k θ)` at the angular nodes `θ = (κ - 1) π / 4096`, `κ < 2051`: the stored
cosine of index `k (κ - 1)` modulo `8192`, rebiased to slots of `128` bits. -/
def fluidTrigCosRow (k : ℕ) : ℕ :=
  packSlots 128 2051 fun κ ↦
    Nat.sub (Nat.add (slot 52 (Nat.mod (Nat.mul k (Nat.add κ 8191)) 8192) fluidThetaCos)
      (2 ^ 127)) (2 ^ 50)

/-- The row of `sin (k θ)` at the angular nodes, as `fluidTrigCosRow`. -/
def fluidTrigSinRow (k : ℕ) : ℕ :=
  packSlots 128 2051 fun κ ↦
    Nat.sub (Nat.add (slot 52 (Nat.mod (Nat.mul k (Nat.add κ 8191)) 8192) fluidThetaSin)
      (2 ^ 127)) (2 ^ 50)

/-- The stored rows `fluidTrigCosRow k`, `0 ≤ k < 5`. -/
def fluidTrigCosBlock_0 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (0 + r))

/-- The stored rows `fluidTrigCosRow k`, `5 ≤ k < 10`. -/
def fluidTrigCosBlock_1 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (5 + r))

/-- The stored rows `fluidTrigCosRow k`, `10 ≤ k < 15`. -/
def fluidTrigCosBlock_2 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (10 + r))

/-- The stored rows `fluidTrigCosRow k`, `15 ≤ k < 20`. -/
def fluidTrigCosBlock_3 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (15 + r))

/-- The stored rows `fluidTrigCosRow k`, `20 ≤ k < 25`. -/
def fluidTrigCosBlock_4 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (20 + r))

/-- The stored rows `fluidTrigCosRow k`, `25 ≤ k < 30`. -/
def fluidTrigCosBlock_5 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (25 + r))

/-- The stored rows `fluidTrigCosRow k`, `30 ≤ k < 35`. -/
def fluidTrigCosBlock_6 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (30 + r))

/-- The stored rows `fluidTrigCosRow k`, `35 ≤ k < 40`. -/
def fluidTrigCosBlock_7 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (35 + r))

/-- The stored rows `fluidTrigCosRow k`, `40 ≤ k < 45`. -/
def fluidTrigCosBlock_8 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (40 + r))

/-- The stored rows `fluidTrigCosRow k`, `45 ≤ k < 50`. -/
def fluidTrigCosBlock_9 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (45 + r))

/-- The stored rows `fluidTrigCosRow k`, `50 ≤ k < 55`. -/
def fluidTrigCosBlock_10 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (50 + r))

/-- The stored rows `fluidTrigCosRow k`, `55 ≤ k < 60`. -/
def fluidTrigCosBlock_11 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (55 + r))

/-- The stored rows `fluidTrigCosRow k`, `60 ≤ k < 65`. -/
def fluidTrigCosBlock_12 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (60 + r))

/-- The stored rows `fluidTrigCosRow k`, `65 ≤ k < 70`. -/
def fluidTrigCosBlock_13 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (65 + r))

/-- The stored rows `fluidTrigCosRow k`, `70 ≤ k < 75`. -/
def fluidTrigCosBlock_14 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (70 + r))

/-- The stored rows `fluidTrigCosRow k`, `75 ≤ k < 80`. -/
def fluidTrigCosBlock_15 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (75 + r))

/-- The stored rows `fluidTrigCosRow k`, `80 ≤ k < 85`. -/
def fluidTrigCosBlock_16 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (80 + r))

/-- The stored rows `fluidTrigCosRow k`, `85 ≤ k < 90`. -/
def fluidTrigCosBlock_17 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (85 + r))

/-- The stored rows `fluidTrigCosRow k`, `90 ≤ k < 95`. -/
def fluidTrigCosBlock_18 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (90 + r))

/-- The stored rows `fluidTrigCosRow k`, `95 ≤ k < 100`. -/
def fluidTrigCosBlock_19 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (95 + r))

/-- The stored rows `fluidTrigCosRow k`, `100 ≤ k < 105`. -/
def fluidTrigCosBlock_20 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (100 + r))

/-- The stored rows `fluidTrigCosRow k`, `105 ≤ k < 110`. -/
def fluidTrigCosBlock_21 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (105 + r))

/-- The stored rows `fluidTrigCosRow k`, `110 ≤ k < 115`. -/
def fluidTrigCosBlock_22 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (110 + r))

/-- The stored rows `fluidTrigCosRow k`, `115 ≤ k < 120`. -/
def fluidTrigCosBlock_23 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (115 + r))

/-- The stored rows `fluidTrigCosRow k`, `120 ≤ k < 125`. -/
def fluidTrigCosBlock_24 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (120 + r))

/-- The stored rows `fluidTrigCosRow k`, `125 ≤ k < 130`. -/
def fluidTrigCosBlock_25 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (125 + r))

/-- The stored rows `fluidTrigCosRow k`, `130 ≤ k < 135`. -/
def fluidTrigCosBlock_26 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (130 + r))

/-- The stored rows `fluidTrigCosRow k`, `135 ≤ k < 140`. -/
def fluidTrigCosBlock_27 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (135 + r))

/-- The stored rows `fluidTrigCosRow k`, `140 ≤ k < 145`. -/
def fluidTrigCosBlock_28 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (140 + r))

/-- The stored rows `fluidTrigCosRow k`, `145 ≤ k < 150`. -/
def fluidTrigCosBlock_29 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (145 + r))

/-- The stored rows `fluidTrigCosRow k`, `150 ≤ k < 155`. -/
def fluidTrigCosBlock_30 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (150 + r))

/-- The stored rows `fluidTrigCosRow k`, `155 ≤ k < 160`. -/
def fluidTrigCosBlock_31 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (155 + r))

/-- The stored rows `fluidTrigCosRow k`, `160 ≤ k < 165`. -/
def fluidTrigCosBlock_32 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (160 + r))

/-- The stored rows `fluidTrigCosRow k`, `165 ≤ k < 170`. -/
def fluidTrigCosBlock_33 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (165 + r))

/-- The stored rows `fluidTrigCosRow k`, `170 ≤ k < 175`. -/
def fluidTrigCosBlock_34 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (170 + r))

/-- The stored rows `fluidTrigCosRow k`, `175 ≤ k < 180`. -/
def fluidTrigCosBlock_35 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (175 + r))

/-- The stored rows `fluidTrigCosRow k`, `180 ≤ k < 185`. -/
def fluidTrigCosBlock_36 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (180 + r))

/-- The stored rows `fluidTrigCosRow k`, `185 ≤ k < 190`. -/
def fluidTrigCosBlock_37 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (185 + r))

/-- The stored rows `fluidTrigCosRow k`, `190 ≤ k < 195`. -/
def fluidTrigCosBlock_38 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (190 + r))

/-- The stored rows `fluidTrigCosRow k`, `195 ≤ k < 200`. -/
def fluidTrigCosBlock_39 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (195 + r))

/-- The stored rows `fluidTrigCosRow k`, `200 ≤ k < 205`. -/
def fluidTrigCosBlock_40 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (200 + r))

/-- The stored rows `fluidTrigCosRow k`, `205 ≤ k < 210`. -/
def fluidTrigCosBlock_41 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (205 + r))

/-- The stored rows `fluidTrigCosRow k`, `210 ≤ k < 215`. -/
def fluidTrigCosBlock_42 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (210 + r))

/-- The stored rows `fluidTrigCosRow k`, `215 ≤ k < 220`. -/
def fluidTrigCosBlock_43 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (215 + r))

/-- The stored rows `fluidTrigCosRow k`, `220 ≤ k < 225`. -/
def fluidTrigCosBlock_44 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (220 + r))

/-- The stored rows `fluidTrigCosRow k`, `225 ≤ k < 230`. -/
def fluidTrigCosBlock_45 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (225 + r))

/-- The stored rows `fluidTrigCosRow k`, `230 ≤ k < 235`. -/
def fluidTrigCosBlock_46 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (230 + r))

/-- The stored rows `fluidTrigCosRow k`, `235 ≤ k < 240`. -/
def fluidTrigCosBlock_47 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (235 + r))

/-- The stored rows `fluidTrigCosRow k`, `240 ≤ k < 245`. -/
def fluidTrigCosBlock_48 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (240 + r))

/-- The stored rows `fluidTrigCosRow k`, `245 ≤ k < 250`. -/
def fluidTrigCosBlock_49 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (245 + r))

/-- The stored rows `fluidTrigCosRow k`, `250 ≤ k < 255`. -/
def fluidTrigCosBlock_50 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (250 + r))

/-- The stored rows `fluidTrigCosRow k`, `255 ≤ k < 260`. -/
def fluidTrigCosBlock_51 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (255 + r))

/-- The stored rows `fluidTrigCosRow k`, `260 ≤ k < 265`. -/
def fluidTrigCosBlock_52 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (260 + r))

/-- The stored rows `fluidTrigCosRow k`, `265 ≤ k < 270`. -/
def fluidTrigCosBlock_53 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (265 + r))

/-- The stored rows `fluidTrigCosRow k`, `270 ≤ k < 275`. -/
def fluidTrigCosBlock_54 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (270 + r))

/-- The stored rows `fluidTrigCosRow k`, `275 ≤ k < 280`. -/
def fluidTrigCosBlock_55 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (275 + r))

/-- The stored rows `fluidTrigCosRow k`, `280 ≤ k < 285`. -/
def fluidTrigCosBlock_56 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (280 + r))

/-- The stored rows `fluidTrigCosRow k`, `285 ≤ k < 290`. -/
def fluidTrigCosBlock_57 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (285 + r))

/-- The stored rows `fluidTrigCosRow k`, `290 ≤ k < 295`. -/
def fluidTrigCosBlock_58 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (290 + r))

/-- The stored rows `fluidTrigCosRow k`, `295 ≤ k < 300`. -/
def fluidTrigCosBlock_59 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigCosRow (295 + r))

/-- The stored rows `fluidTrigCosRow k`, `300 ≤ k < 303`. -/
def fluidTrigCosBlock_60 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 3 fun r ↦ fluidTrigCosRow (300 + r))

/-- Stored block `b` of the rows `fluidTrigCosRow`. -/
def fluidTrigCosBlock (b : ℕ) : ℕ :=
  cond (Nat.blt b 30)
    (cond (Nat.blt b 15)
      (cond (Nat.blt b 7)
        (cond (Nat.blt b 3)
          (cond (Nat.blt b 1)
            fluidTrigCosBlock_0
            (cond (Nat.blt b 2)
              fluidTrigCosBlock_1
              fluidTrigCosBlock_2))
          (cond (Nat.blt b 5)
            (cond (Nat.blt b 4)
              fluidTrigCosBlock_3
              fluidTrigCosBlock_4)
            (cond (Nat.blt b 6)
              fluidTrigCosBlock_5
              fluidTrigCosBlock_6)))
        (cond (Nat.blt b 11)
          (cond (Nat.blt b 9)
            (cond (Nat.blt b 8)
              fluidTrigCosBlock_7
              fluidTrigCosBlock_8)
            (cond (Nat.blt b 10)
              fluidTrigCosBlock_9
              fluidTrigCosBlock_10))
          (cond (Nat.blt b 13)
            (cond (Nat.blt b 12)
              fluidTrigCosBlock_11
              fluidTrigCosBlock_12)
            (cond (Nat.blt b 14)
              fluidTrigCosBlock_13
              fluidTrigCosBlock_14))))
      (cond (Nat.blt b 22)
        (cond (Nat.blt b 18)
          (cond (Nat.blt b 16)
            fluidTrigCosBlock_15
            (cond (Nat.blt b 17)
              fluidTrigCosBlock_16
              fluidTrigCosBlock_17))
          (cond (Nat.blt b 20)
            (cond (Nat.blt b 19)
              fluidTrigCosBlock_18
              fluidTrigCosBlock_19)
            (cond (Nat.blt b 21)
              fluidTrigCosBlock_20
              fluidTrigCosBlock_21)))
        (cond (Nat.blt b 26)
          (cond (Nat.blt b 24)
            (cond (Nat.blt b 23)
              fluidTrigCosBlock_22
              fluidTrigCosBlock_23)
            (cond (Nat.blt b 25)
              fluidTrigCosBlock_24
              fluidTrigCosBlock_25))
          (cond (Nat.blt b 28)
            (cond (Nat.blt b 27)
              fluidTrigCosBlock_26
              fluidTrigCosBlock_27)
            (cond (Nat.blt b 29)
              fluidTrigCosBlock_28
              fluidTrigCosBlock_29)))))
    (cond (Nat.blt b 45)
      (cond (Nat.blt b 37)
        (cond (Nat.blt b 33)
          (cond (Nat.blt b 31)
            fluidTrigCosBlock_30
            (cond (Nat.blt b 32)
              fluidTrigCosBlock_31
              fluidTrigCosBlock_32))
          (cond (Nat.blt b 35)
            (cond (Nat.blt b 34)
              fluidTrigCosBlock_33
              fluidTrigCosBlock_34)
            (cond (Nat.blt b 36)
              fluidTrigCosBlock_35
              fluidTrigCosBlock_36)))
        (cond (Nat.blt b 41)
          (cond (Nat.blt b 39)
            (cond (Nat.blt b 38)
              fluidTrigCosBlock_37
              fluidTrigCosBlock_38)
            (cond (Nat.blt b 40)
              fluidTrigCosBlock_39
              fluidTrigCosBlock_40))
          (cond (Nat.blt b 43)
            (cond (Nat.blt b 42)
              fluidTrigCosBlock_41
              fluidTrigCosBlock_42)
            (cond (Nat.blt b 44)
              fluidTrigCosBlock_43
              fluidTrigCosBlock_44))))
      (cond (Nat.blt b 53)
        (cond (Nat.blt b 49)
          (cond (Nat.blt b 47)
            (cond (Nat.blt b 46)
              fluidTrigCosBlock_45
              fluidTrigCosBlock_46)
            (cond (Nat.blt b 48)
              fluidTrigCosBlock_47
              fluidTrigCosBlock_48))
          (cond (Nat.blt b 51)
            (cond (Nat.blt b 50)
              fluidTrigCosBlock_49
              fluidTrigCosBlock_50)
            (cond (Nat.blt b 52)
              fluidTrigCosBlock_51
              fluidTrigCosBlock_52)))
        (cond (Nat.blt b 57)
          (cond (Nat.blt b 55)
            (cond (Nat.blt b 54)
              fluidTrigCosBlock_53
              fluidTrigCosBlock_54)
            (cond (Nat.blt b 56)
              fluidTrigCosBlock_55
              fluidTrigCosBlock_56))
          (cond (Nat.blt b 59)
            (cond (Nat.blt b 58)
              fluidTrigCosBlock_57
              fluidTrigCosBlock_58)
            (cond (Nat.blt b 60)
              fluidTrigCosBlock_59
              fluidTrigCosBlock_60)))))

/-- The stored row `fluidTrigCosRow k`. -/
def fluidTrigCosRowAt (k : ℕ) : ℕ :=
  slot (128 * 2051) (k % 5) (fluidTrigCosBlock (k / 5))

/-- The stored rows `fluidTrigSinRow k`, `0 ≤ k < 5`. -/
def fluidTrigSinBlock_0 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (0 + r))

/-- The stored rows `fluidTrigSinRow k`, `5 ≤ k < 10`. -/
def fluidTrigSinBlock_1 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (5 + r))

/-- The stored rows `fluidTrigSinRow k`, `10 ≤ k < 15`. -/
def fluidTrigSinBlock_2 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (10 + r))

/-- The stored rows `fluidTrigSinRow k`, `15 ≤ k < 20`. -/
def fluidTrigSinBlock_3 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (15 + r))

/-- The stored rows `fluidTrigSinRow k`, `20 ≤ k < 25`. -/
def fluidTrigSinBlock_4 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (20 + r))

/-- The stored rows `fluidTrigSinRow k`, `25 ≤ k < 30`. -/
def fluidTrigSinBlock_5 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (25 + r))

/-- The stored rows `fluidTrigSinRow k`, `30 ≤ k < 35`. -/
def fluidTrigSinBlock_6 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (30 + r))

/-- The stored rows `fluidTrigSinRow k`, `35 ≤ k < 40`. -/
def fluidTrigSinBlock_7 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (35 + r))

/-- The stored rows `fluidTrigSinRow k`, `40 ≤ k < 45`. -/
def fluidTrigSinBlock_8 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (40 + r))

/-- The stored rows `fluidTrigSinRow k`, `45 ≤ k < 50`. -/
def fluidTrigSinBlock_9 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (45 + r))

/-- The stored rows `fluidTrigSinRow k`, `50 ≤ k < 55`. -/
def fluidTrigSinBlock_10 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (50 + r))

/-- The stored rows `fluidTrigSinRow k`, `55 ≤ k < 60`. -/
def fluidTrigSinBlock_11 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (55 + r))

/-- The stored rows `fluidTrigSinRow k`, `60 ≤ k < 65`. -/
def fluidTrigSinBlock_12 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (60 + r))

/-- The stored rows `fluidTrigSinRow k`, `65 ≤ k < 70`. -/
def fluidTrigSinBlock_13 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (65 + r))

/-- The stored rows `fluidTrigSinRow k`, `70 ≤ k < 75`. -/
def fluidTrigSinBlock_14 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (70 + r))

/-- The stored rows `fluidTrigSinRow k`, `75 ≤ k < 80`. -/
def fluidTrigSinBlock_15 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (75 + r))

/-- The stored rows `fluidTrigSinRow k`, `80 ≤ k < 85`. -/
def fluidTrigSinBlock_16 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (80 + r))

/-- The stored rows `fluidTrigSinRow k`, `85 ≤ k < 90`. -/
def fluidTrigSinBlock_17 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (85 + r))

/-- The stored rows `fluidTrigSinRow k`, `90 ≤ k < 95`. -/
def fluidTrigSinBlock_18 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (90 + r))

/-- The stored rows `fluidTrigSinRow k`, `95 ≤ k < 100`. -/
def fluidTrigSinBlock_19 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (95 + r))

/-- The stored rows `fluidTrigSinRow k`, `100 ≤ k < 105`. -/
def fluidTrigSinBlock_20 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (100 + r))

/-- The stored rows `fluidTrigSinRow k`, `105 ≤ k < 110`. -/
def fluidTrigSinBlock_21 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (105 + r))

/-- The stored rows `fluidTrigSinRow k`, `110 ≤ k < 115`. -/
def fluidTrigSinBlock_22 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (110 + r))

/-- The stored rows `fluidTrigSinRow k`, `115 ≤ k < 120`. -/
def fluidTrigSinBlock_23 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (115 + r))

/-- The stored rows `fluidTrigSinRow k`, `120 ≤ k < 125`. -/
def fluidTrigSinBlock_24 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (120 + r))

/-- The stored rows `fluidTrigSinRow k`, `125 ≤ k < 130`. -/
def fluidTrigSinBlock_25 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (125 + r))

/-- The stored rows `fluidTrigSinRow k`, `130 ≤ k < 135`. -/
def fluidTrigSinBlock_26 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (130 + r))

/-- The stored rows `fluidTrigSinRow k`, `135 ≤ k < 140`. -/
def fluidTrigSinBlock_27 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (135 + r))

/-- The stored rows `fluidTrigSinRow k`, `140 ≤ k < 145`. -/
def fluidTrigSinBlock_28 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (140 + r))

/-- The stored rows `fluidTrigSinRow k`, `145 ≤ k < 150`. -/
def fluidTrigSinBlock_29 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (145 + r))

/-- The stored rows `fluidTrigSinRow k`, `150 ≤ k < 155`. -/
def fluidTrigSinBlock_30 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (150 + r))

/-- The stored rows `fluidTrigSinRow k`, `155 ≤ k < 160`. -/
def fluidTrigSinBlock_31 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (155 + r))

/-- The stored rows `fluidTrigSinRow k`, `160 ≤ k < 165`. -/
def fluidTrigSinBlock_32 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (160 + r))

/-- The stored rows `fluidTrigSinRow k`, `165 ≤ k < 170`. -/
def fluidTrigSinBlock_33 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (165 + r))

/-- The stored rows `fluidTrigSinRow k`, `170 ≤ k < 175`. -/
def fluidTrigSinBlock_34 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (170 + r))

/-- The stored rows `fluidTrigSinRow k`, `175 ≤ k < 180`. -/
def fluidTrigSinBlock_35 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (175 + r))

/-- The stored rows `fluidTrigSinRow k`, `180 ≤ k < 185`. -/
def fluidTrigSinBlock_36 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (180 + r))

/-- The stored rows `fluidTrigSinRow k`, `185 ≤ k < 190`. -/
def fluidTrigSinBlock_37 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (185 + r))

/-- The stored rows `fluidTrigSinRow k`, `190 ≤ k < 195`. -/
def fluidTrigSinBlock_38 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (190 + r))

/-- The stored rows `fluidTrigSinRow k`, `195 ≤ k < 200`. -/
def fluidTrigSinBlock_39 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (195 + r))

/-- The stored rows `fluidTrigSinRow k`, `200 ≤ k < 205`. -/
def fluidTrigSinBlock_40 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (200 + r))

/-- The stored rows `fluidTrigSinRow k`, `205 ≤ k < 210`. -/
def fluidTrigSinBlock_41 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (205 + r))

/-- The stored rows `fluidTrigSinRow k`, `210 ≤ k < 215`. -/
def fluidTrigSinBlock_42 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (210 + r))

/-- The stored rows `fluidTrigSinRow k`, `215 ≤ k < 220`. -/
def fluidTrigSinBlock_43 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (215 + r))

/-- The stored rows `fluidTrigSinRow k`, `220 ≤ k < 225`. -/
def fluidTrigSinBlock_44 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (220 + r))

/-- The stored rows `fluidTrigSinRow k`, `225 ≤ k < 230`. -/
def fluidTrigSinBlock_45 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (225 + r))

/-- The stored rows `fluidTrigSinRow k`, `230 ≤ k < 235`. -/
def fluidTrigSinBlock_46 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (230 + r))

/-- The stored rows `fluidTrigSinRow k`, `235 ≤ k < 240`. -/
def fluidTrigSinBlock_47 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (235 + r))

/-- The stored rows `fluidTrigSinRow k`, `240 ≤ k < 245`. -/
def fluidTrigSinBlock_48 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (240 + r))

/-- The stored rows `fluidTrigSinRow k`, `245 ≤ k < 250`. -/
def fluidTrigSinBlock_49 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (245 + r))

/-- The stored rows `fluidTrigSinRow k`, `250 ≤ k < 255`. -/
def fluidTrigSinBlock_50 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (250 + r))

/-- The stored rows `fluidTrigSinRow k`, `255 ≤ k < 260`. -/
def fluidTrigSinBlock_51 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (255 + r))

/-- The stored rows `fluidTrigSinRow k`, `260 ≤ k < 265`. -/
def fluidTrigSinBlock_52 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (260 + r))

/-- The stored rows `fluidTrigSinRow k`, `265 ≤ k < 270`. -/
def fluidTrigSinBlock_53 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (265 + r))

/-- The stored rows `fluidTrigSinRow k`, `270 ≤ k < 275`. -/
def fluidTrigSinBlock_54 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (270 + r))

/-- The stored rows `fluidTrigSinRow k`, `275 ≤ k < 280`. -/
def fluidTrigSinBlock_55 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (275 + r))

/-- The stored rows `fluidTrigSinRow k`, `280 ≤ k < 285`. -/
def fluidTrigSinBlock_56 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (280 + r))

/-- The stored rows `fluidTrigSinRow k`, `285 ≤ k < 290`. -/
def fluidTrigSinBlock_57 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (285 + r))

/-- The stored rows `fluidTrigSinRow k`, `290 ≤ k < 295`. -/
def fluidTrigSinBlock_58 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (290 + r))

/-- The stored rows `fluidTrigSinRow k`, `295 ≤ k < 300`. -/
def fluidTrigSinBlock_59 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 5 fun r ↦ fluidTrigSinRow (295 + r))

/-- The stored rows `fluidTrigSinRow k`, `300 ≤ k < 302`. -/
def fluidTrigSinBlock_60 : ℕ :=
  nat_literal% (packSlots (128 * 2051) 2 fun r ↦ fluidTrigSinRow (300 + r))

/-- Stored block `b` of the rows `fluidTrigSinRow`. -/
def fluidTrigSinBlock (b : ℕ) : ℕ :=
  cond (Nat.blt b 30)
    (cond (Nat.blt b 15)
      (cond (Nat.blt b 7)
        (cond (Nat.blt b 3)
          (cond (Nat.blt b 1)
            fluidTrigSinBlock_0
            (cond (Nat.blt b 2)
              fluidTrigSinBlock_1
              fluidTrigSinBlock_2))
          (cond (Nat.blt b 5)
            (cond (Nat.blt b 4)
              fluidTrigSinBlock_3
              fluidTrigSinBlock_4)
            (cond (Nat.blt b 6)
              fluidTrigSinBlock_5
              fluidTrigSinBlock_6)))
        (cond (Nat.blt b 11)
          (cond (Nat.blt b 9)
            (cond (Nat.blt b 8)
              fluidTrigSinBlock_7
              fluidTrigSinBlock_8)
            (cond (Nat.blt b 10)
              fluidTrigSinBlock_9
              fluidTrigSinBlock_10))
          (cond (Nat.blt b 13)
            (cond (Nat.blt b 12)
              fluidTrigSinBlock_11
              fluidTrigSinBlock_12)
            (cond (Nat.blt b 14)
              fluidTrigSinBlock_13
              fluidTrigSinBlock_14))))
      (cond (Nat.blt b 22)
        (cond (Nat.blt b 18)
          (cond (Nat.blt b 16)
            fluidTrigSinBlock_15
            (cond (Nat.blt b 17)
              fluidTrigSinBlock_16
              fluidTrigSinBlock_17))
          (cond (Nat.blt b 20)
            (cond (Nat.blt b 19)
              fluidTrigSinBlock_18
              fluidTrigSinBlock_19)
            (cond (Nat.blt b 21)
              fluidTrigSinBlock_20
              fluidTrigSinBlock_21)))
        (cond (Nat.blt b 26)
          (cond (Nat.blt b 24)
            (cond (Nat.blt b 23)
              fluidTrigSinBlock_22
              fluidTrigSinBlock_23)
            (cond (Nat.blt b 25)
              fluidTrigSinBlock_24
              fluidTrigSinBlock_25))
          (cond (Nat.blt b 28)
            (cond (Nat.blt b 27)
              fluidTrigSinBlock_26
              fluidTrigSinBlock_27)
            (cond (Nat.blt b 29)
              fluidTrigSinBlock_28
              fluidTrigSinBlock_29)))))
    (cond (Nat.blt b 45)
      (cond (Nat.blt b 37)
        (cond (Nat.blt b 33)
          (cond (Nat.blt b 31)
            fluidTrigSinBlock_30
            (cond (Nat.blt b 32)
              fluidTrigSinBlock_31
              fluidTrigSinBlock_32))
          (cond (Nat.blt b 35)
            (cond (Nat.blt b 34)
              fluidTrigSinBlock_33
              fluidTrigSinBlock_34)
            (cond (Nat.blt b 36)
              fluidTrigSinBlock_35
              fluidTrigSinBlock_36)))
        (cond (Nat.blt b 41)
          (cond (Nat.blt b 39)
            (cond (Nat.blt b 38)
              fluidTrigSinBlock_37
              fluidTrigSinBlock_38)
            (cond (Nat.blt b 40)
              fluidTrigSinBlock_39
              fluidTrigSinBlock_40))
          (cond (Nat.blt b 43)
            (cond (Nat.blt b 42)
              fluidTrigSinBlock_41
              fluidTrigSinBlock_42)
            (cond (Nat.blt b 44)
              fluidTrigSinBlock_43
              fluidTrigSinBlock_44))))
      (cond (Nat.blt b 53)
        (cond (Nat.blt b 49)
          (cond (Nat.blt b 47)
            (cond (Nat.blt b 46)
              fluidTrigSinBlock_45
              fluidTrigSinBlock_46)
            (cond (Nat.blt b 48)
              fluidTrigSinBlock_47
              fluidTrigSinBlock_48))
          (cond (Nat.blt b 51)
            (cond (Nat.blt b 50)
              fluidTrigSinBlock_49
              fluidTrigSinBlock_50)
            (cond (Nat.blt b 52)
              fluidTrigSinBlock_51
              fluidTrigSinBlock_52)))
        (cond (Nat.blt b 57)
          (cond (Nat.blt b 55)
            (cond (Nat.blt b 54)
              fluidTrigSinBlock_53
              fluidTrigSinBlock_54)
            (cond (Nat.blt b 56)
              fluidTrigSinBlock_55
              fluidTrigSinBlock_56))
          (cond (Nat.blt b 59)
            (cond (Nat.blt b 58)
              fluidTrigSinBlock_57
              fluidTrigSinBlock_58)
            (cond (Nat.blt b 60)
              fluidTrigSinBlock_59
              fluidTrigSinBlock_60)))))

/-- The stored row `fluidTrigSinRow k`. -/
def fluidTrigSinRowAt (k : ℕ) : ℕ :=
  slot (128 * 2051) (k % 5) (fluidTrigSinBlock (k / 5))

end NavierStokes.SpectralProfile
