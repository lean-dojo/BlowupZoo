/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPLists
public import CAS.Numerics.RotationIteration
public import CAS.Numerics.PackedListComb
public import CAS.Numerics.PackedSpreadSteps
public import CAS.Numerics.SuffixSlots

/-!
# The subtracted table `P` of the odd fields at the nodes of the ball rule

At the radius `r = 32 u / v` the compactified radius `β = arctan (r / 22)` has
`tan β = 16 u / (11 v)`, so `cos² β = 121 v² / D`, `cot β = 11 v / (16 u)`,
`cos 2β = (121 v² - 256 u²) / D` and `sin 2β = 352 u v / D` with `D = 121 v² + 256 u²`, all
rational. The component `k` of `P_a` has the frame component
`(cos² β / sin β) p_{ak}(β, θ) = ∑_l c_{akl} Θ_{k,l}(θ)` with the coefficients
`c_{akl} = (cos² β / sin β) ∑_m C_{akml} sin ((2m+1)β)`
`= cos² β ∑_m C_{akml} (cos 2mβ + cot β sin 2mβ)`, so they need no square root. The modes
`2^70 cos 2mβ`, `2^70 sin 2mβ` (`m ≤ 300`) come from the rounded rotation of `(cos 2β, sin 2β)`
(`oddBallModes`), the sums over `m` for all fields and angular indices at once from one packed
combination of the stored rows of `P` (`oddBallStage`), and
`c_{akl} = cos² β A + (cos³ β / sin β) B` (both weights rational) from the two sums `A`, `B` for
all fields and indices at once, as one packed product rounded by one shift (`oddBallPacked`, on
the grid `2^-47`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- `D = 121 v² + 256 u²`. -/
def oddBallDen (u v : ℕ) : ℕ := Nat.add (Nat.mul 121 (Nat.mul v v)) (Nat.mul 256 (Nat.mul u u))

/-- `2^72 + 2^70 cos 2β`, rounded down. -/
def oddBallCos (u v : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.add (Nat.mul (2 ^ 72) (oddBallDen u v))
      (Nat.mul (2 ^ 70) (Nat.mul 121 (Nat.mul v v))))
    (Nat.mul (2 ^ 70) (Nat.mul 256 (Nat.mul u u)))) (oddBallDen u v)

/-- `2^72 + 2^70 sin 2β`, rounded down. -/
def oddBallSin (u v : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul (2 ^ 72) (oddBallDen u v))
    (Nat.mul (2 ^ 70) (Nat.mul 352 (Nat.mul u v)))) (oddBallDen u v)

/-- The rows of the biased `2^72 + 2^70 cos 2mβ` and `2^72 + 2^70 sin 2mβ`, `m ≤ 300`, in slots of
width `74`. -/
def oddBallModes (u v : ℕ) : ℕ × ℕ :=
  rotationRowsStrict 70 (2 ^ 72) (oddBallCos u v) (oddBallSin u v) 74 301

/-- The stored rows of the component `k` of `P`, from the last row. -/
def oddPData (k : ℕ) : List ℕ := cond (Nat.beq k 0) resData4 (cond (Nat.beq k 1) resData5 resData6)

/-- The sum of the stored rows `oddPData k` of the component `k` of `P`. -/
def oddPDataSum (k : ℕ) : ℕ :=
  cond (Nat.beq k 0) resDataSum4 (cond (Nat.beq k 1) resDataSum5 resDataSum6)

/-- `∑_m C_{akml} 2^37 (2^70 cos 2mβ)` (`isCos`) or with `sin 2mβ`, in the slot `150 a + l` of
`128` bits (the mode row is formed once, outside the combination). -/
def oddBallStage (k u v : ℕ) (isCos : Bool) : ℕ :=
  let M := cond isCos (oddBallModes u v).1 (oddBallModes u v).2
  packedRevComb 128 3750 301 (2 ^ 72) (fun m ↦ slot 74 m M) (oddPData k) (oddPDataSum k)

/-- `round (N / d)` for an integer `N` and `d > 0`, half up. -/
def roundDivInt (N : ℤ) (d : ℕ) : ℤ := (2 * N + d) / (2 * d)

/-- `⌊2^80 cos² β⌋ = ⌊2^80 · 121 v² / D⌋`. -/
def oddBallWA (u v : ℕ) : ℕ :=
  Nat.div (Nat.mul (2 ^ 80) (Nat.mul 121 (Nat.mul v v))) (oddBallDen u v)

/-- `⌊2^80 cos³ β / sin β⌋ = ⌊2^80 · 1331 v³ / (16 u D)⌋`. -/
def oddBallWB (u v : ℕ) : ℕ :=
  Nat.div (Nat.mul (2 ^ 80) (Nat.mul 1331 (Nat.mul v (Nat.mul v v))))
    (Nat.mul (Nat.mul 16 u) (oddBallDen u v))

/-- The offset of the slots before the shift: `2^230 + 2^139` less the bias `(W_A + W_B) 2^127`
of the two stages. -/
def oddBallOffset (u v : ℕ) : ℕ :=
  Nat.sub (Nat.add (2 ^ 230) (2 ^ 139))
    (Nat.mul (Nat.add (oddBallWA u v) (oddBallWB u v)) (2 ^ 127))

/-- **The coefficients of the component `k` of all odd fields at `r = 32 u / v`** on the grid
`2^-47`: slot `150 a + l` of width `256` holds `round ((W_A A + W_B B) / 2^140) + 2^90` for the
slots `A`, `B` of the two stages. -/
def oddBallPacked (k u v : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (Nat.add (Nat.add
      (Nat.mul (spread 128 256 12 (slotWindow 128 0 3750 (oddBallStage k u v true)))
        (oddBallWA u v))
      (Nat.mul (spread 128 256 12 (slotWindow 128 0 3750 (oddBallStage k u v false)))
        (oddBallWB u v)))
    (constSlots 256 3750 (oddBallOffset u v))) 140) (constSlots 256 3750 (Nat.sub (2 ^ 116) 1))

/-- The angular frequency of the mode `l` of the component `k`: `2l + 2` for the swirl,
`2l + 1` otherwise. -/
def oddBallFreq (k l : ℕ) : ℕ := cond (Nat.beq k 2) (2 * l + 2) (2 * l + 1)

end NavierStokes.Nonuniqueness.Determinant
