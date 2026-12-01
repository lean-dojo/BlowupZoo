/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.RemainderCheck
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.Tactic

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.RemainderCheck -- shake: keep

/-!
# The stored rows of the rounded angular conversion

The packed rows `convRoundRow c l`, `l < 150`, of the angular conversion rounded at `2^64` for the
radial (`c = 0`) and polar (`c = 1`) components, computed during elaboration, with their sums. The
kernel compares every stored row with its definition and checks that every entry is below `2^66`
(`convRows_check`), and compares the stored sums with the sums of the rows (`convSum_check`).
Written by `Computation/Shifted/remainder-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted

open CAS.Numerics

/-- The stored conversion rows of the radial component, from the first. -/
def convRows0 : List ℕ :=
  [nat_literal% (convRoundRow 0 0), nat_literal% (convRoundRow 0 1),
    nat_literal% (convRoundRow 0 2), nat_literal% (convRoundRow 0 3),
    nat_literal% (convRoundRow 0 4), nat_literal% (convRoundRow 0 5),
    nat_literal% (convRoundRow 0 6), nat_literal% (convRoundRow 0 7),
    nat_literal% (convRoundRow 0 8), nat_literal% (convRoundRow 0 9),
    nat_literal% (convRoundRow 0 10), nat_literal% (convRoundRow 0 11),
    nat_literal% (convRoundRow 0 12), nat_literal% (convRoundRow 0 13),
    nat_literal% (convRoundRow 0 14), nat_literal% (convRoundRow 0 15),
    nat_literal% (convRoundRow 0 16), nat_literal% (convRoundRow 0 17),
    nat_literal% (convRoundRow 0 18), nat_literal% (convRoundRow 0 19),
    nat_literal% (convRoundRow 0 20), nat_literal% (convRoundRow 0 21),
    nat_literal% (convRoundRow 0 22), nat_literal% (convRoundRow 0 23),
    nat_literal% (convRoundRow 0 24), nat_literal% (convRoundRow 0 25),
    nat_literal% (convRoundRow 0 26), nat_literal% (convRoundRow 0 27),
    nat_literal% (convRoundRow 0 28), nat_literal% (convRoundRow 0 29),
    nat_literal% (convRoundRow 0 30), nat_literal% (convRoundRow 0 31),
    nat_literal% (convRoundRow 0 32), nat_literal% (convRoundRow 0 33),
    nat_literal% (convRoundRow 0 34), nat_literal% (convRoundRow 0 35),
    nat_literal% (convRoundRow 0 36), nat_literal% (convRoundRow 0 37),
    nat_literal% (convRoundRow 0 38), nat_literal% (convRoundRow 0 39),
    nat_literal% (convRoundRow 0 40), nat_literal% (convRoundRow 0 41),
    nat_literal% (convRoundRow 0 42), nat_literal% (convRoundRow 0 43),
    nat_literal% (convRoundRow 0 44), nat_literal% (convRoundRow 0 45),
    nat_literal% (convRoundRow 0 46), nat_literal% (convRoundRow 0 47),
    nat_literal% (convRoundRow 0 48), nat_literal% (convRoundRow 0 49),
    nat_literal% (convRoundRow 0 50), nat_literal% (convRoundRow 0 51),
    nat_literal% (convRoundRow 0 52), nat_literal% (convRoundRow 0 53),
    nat_literal% (convRoundRow 0 54), nat_literal% (convRoundRow 0 55),
    nat_literal% (convRoundRow 0 56), nat_literal% (convRoundRow 0 57),
    nat_literal% (convRoundRow 0 58), nat_literal% (convRoundRow 0 59),
    nat_literal% (convRoundRow 0 60), nat_literal% (convRoundRow 0 61),
    nat_literal% (convRoundRow 0 62), nat_literal% (convRoundRow 0 63),
    nat_literal% (convRoundRow 0 64), nat_literal% (convRoundRow 0 65),
    nat_literal% (convRoundRow 0 66), nat_literal% (convRoundRow 0 67),
    nat_literal% (convRoundRow 0 68), nat_literal% (convRoundRow 0 69),
    nat_literal% (convRoundRow 0 70), nat_literal% (convRoundRow 0 71),
    nat_literal% (convRoundRow 0 72), nat_literal% (convRoundRow 0 73),
    nat_literal% (convRoundRow 0 74), nat_literal% (convRoundRow 0 75),
    nat_literal% (convRoundRow 0 76), nat_literal% (convRoundRow 0 77),
    nat_literal% (convRoundRow 0 78), nat_literal% (convRoundRow 0 79),
    nat_literal% (convRoundRow 0 80), nat_literal% (convRoundRow 0 81),
    nat_literal% (convRoundRow 0 82), nat_literal% (convRoundRow 0 83),
    nat_literal% (convRoundRow 0 84), nat_literal% (convRoundRow 0 85),
    nat_literal% (convRoundRow 0 86), nat_literal% (convRoundRow 0 87),
    nat_literal% (convRoundRow 0 88), nat_literal% (convRoundRow 0 89),
    nat_literal% (convRoundRow 0 90), nat_literal% (convRoundRow 0 91),
    nat_literal% (convRoundRow 0 92), nat_literal% (convRoundRow 0 93),
    nat_literal% (convRoundRow 0 94), nat_literal% (convRoundRow 0 95),
    nat_literal% (convRoundRow 0 96), nat_literal% (convRoundRow 0 97),
    nat_literal% (convRoundRow 0 98), nat_literal% (convRoundRow 0 99),
    nat_literal% (convRoundRow 0 100), nat_literal% (convRoundRow 0 101),
    nat_literal% (convRoundRow 0 102), nat_literal% (convRoundRow 0 103),
    nat_literal% (convRoundRow 0 104), nat_literal% (convRoundRow 0 105),
    nat_literal% (convRoundRow 0 106), nat_literal% (convRoundRow 0 107),
    nat_literal% (convRoundRow 0 108), nat_literal% (convRoundRow 0 109),
    nat_literal% (convRoundRow 0 110), nat_literal% (convRoundRow 0 111),
    nat_literal% (convRoundRow 0 112), nat_literal% (convRoundRow 0 113),
    nat_literal% (convRoundRow 0 114), nat_literal% (convRoundRow 0 115),
    nat_literal% (convRoundRow 0 116), nat_literal% (convRoundRow 0 117),
    nat_literal% (convRoundRow 0 118), nat_literal% (convRoundRow 0 119),
    nat_literal% (convRoundRow 0 120), nat_literal% (convRoundRow 0 121),
    nat_literal% (convRoundRow 0 122), nat_literal% (convRoundRow 0 123),
    nat_literal% (convRoundRow 0 124), nat_literal% (convRoundRow 0 125),
    nat_literal% (convRoundRow 0 126), nat_literal% (convRoundRow 0 127),
    nat_literal% (convRoundRow 0 128), nat_literal% (convRoundRow 0 129),
    nat_literal% (convRoundRow 0 130), nat_literal% (convRoundRow 0 131),
    nat_literal% (convRoundRow 0 132), nat_literal% (convRoundRow 0 133),
    nat_literal% (convRoundRow 0 134), nat_literal% (convRoundRow 0 135),
    nat_literal% (convRoundRow 0 136), nat_literal% (convRoundRow 0 137),
    nat_literal% (convRoundRow 0 138), nat_literal% (convRoundRow 0 139),
    nat_literal% (convRoundRow 0 140), nat_literal% (convRoundRow 0 141),
    nat_literal% (convRoundRow 0 142), nat_literal% (convRoundRow 0 143),
    nat_literal% (convRoundRow 0 144), nat_literal% (convRoundRow 0 145),
    nat_literal% (convRoundRow 0 146), nat_literal% (convRoundRow 0 147),
    nat_literal% (convRoundRow 0 148), nat_literal% (convRoundRow 0 149)]

/-- The stored conversion rows of the polar component, from the first. -/
def convRows1 : List ℕ :=
  [nat_literal% (convRoundRow 1 0), nat_literal% (convRoundRow 1 1),
    nat_literal% (convRoundRow 1 2), nat_literal% (convRoundRow 1 3),
    nat_literal% (convRoundRow 1 4), nat_literal% (convRoundRow 1 5),
    nat_literal% (convRoundRow 1 6), nat_literal% (convRoundRow 1 7),
    nat_literal% (convRoundRow 1 8), nat_literal% (convRoundRow 1 9),
    nat_literal% (convRoundRow 1 10), nat_literal% (convRoundRow 1 11),
    nat_literal% (convRoundRow 1 12), nat_literal% (convRoundRow 1 13),
    nat_literal% (convRoundRow 1 14), nat_literal% (convRoundRow 1 15),
    nat_literal% (convRoundRow 1 16), nat_literal% (convRoundRow 1 17),
    nat_literal% (convRoundRow 1 18), nat_literal% (convRoundRow 1 19),
    nat_literal% (convRoundRow 1 20), nat_literal% (convRoundRow 1 21),
    nat_literal% (convRoundRow 1 22), nat_literal% (convRoundRow 1 23),
    nat_literal% (convRoundRow 1 24), nat_literal% (convRoundRow 1 25),
    nat_literal% (convRoundRow 1 26), nat_literal% (convRoundRow 1 27),
    nat_literal% (convRoundRow 1 28), nat_literal% (convRoundRow 1 29),
    nat_literal% (convRoundRow 1 30), nat_literal% (convRoundRow 1 31),
    nat_literal% (convRoundRow 1 32), nat_literal% (convRoundRow 1 33),
    nat_literal% (convRoundRow 1 34), nat_literal% (convRoundRow 1 35),
    nat_literal% (convRoundRow 1 36), nat_literal% (convRoundRow 1 37),
    nat_literal% (convRoundRow 1 38), nat_literal% (convRoundRow 1 39),
    nat_literal% (convRoundRow 1 40), nat_literal% (convRoundRow 1 41),
    nat_literal% (convRoundRow 1 42), nat_literal% (convRoundRow 1 43),
    nat_literal% (convRoundRow 1 44), nat_literal% (convRoundRow 1 45),
    nat_literal% (convRoundRow 1 46), nat_literal% (convRoundRow 1 47),
    nat_literal% (convRoundRow 1 48), nat_literal% (convRoundRow 1 49),
    nat_literal% (convRoundRow 1 50), nat_literal% (convRoundRow 1 51),
    nat_literal% (convRoundRow 1 52), nat_literal% (convRoundRow 1 53),
    nat_literal% (convRoundRow 1 54), nat_literal% (convRoundRow 1 55),
    nat_literal% (convRoundRow 1 56), nat_literal% (convRoundRow 1 57),
    nat_literal% (convRoundRow 1 58), nat_literal% (convRoundRow 1 59),
    nat_literal% (convRoundRow 1 60), nat_literal% (convRoundRow 1 61),
    nat_literal% (convRoundRow 1 62), nat_literal% (convRoundRow 1 63),
    nat_literal% (convRoundRow 1 64), nat_literal% (convRoundRow 1 65),
    nat_literal% (convRoundRow 1 66), nat_literal% (convRoundRow 1 67),
    nat_literal% (convRoundRow 1 68), nat_literal% (convRoundRow 1 69),
    nat_literal% (convRoundRow 1 70), nat_literal% (convRoundRow 1 71),
    nat_literal% (convRoundRow 1 72), nat_literal% (convRoundRow 1 73),
    nat_literal% (convRoundRow 1 74), nat_literal% (convRoundRow 1 75),
    nat_literal% (convRoundRow 1 76), nat_literal% (convRoundRow 1 77),
    nat_literal% (convRoundRow 1 78), nat_literal% (convRoundRow 1 79),
    nat_literal% (convRoundRow 1 80), nat_literal% (convRoundRow 1 81),
    nat_literal% (convRoundRow 1 82), nat_literal% (convRoundRow 1 83),
    nat_literal% (convRoundRow 1 84), nat_literal% (convRoundRow 1 85),
    nat_literal% (convRoundRow 1 86), nat_literal% (convRoundRow 1 87),
    nat_literal% (convRoundRow 1 88), nat_literal% (convRoundRow 1 89),
    nat_literal% (convRoundRow 1 90), nat_literal% (convRoundRow 1 91),
    nat_literal% (convRoundRow 1 92), nat_literal% (convRoundRow 1 93),
    nat_literal% (convRoundRow 1 94), nat_literal% (convRoundRow 1 95),
    nat_literal% (convRoundRow 1 96), nat_literal% (convRoundRow 1 97),
    nat_literal% (convRoundRow 1 98), nat_literal% (convRoundRow 1 99),
    nat_literal% (convRoundRow 1 100), nat_literal% (convRoundRow 1 101),
    nat_literal% (convRoundRow 1 102), nat_literal% (convRoundRow 1 103),
    nat_literal% (convRoundRow 1 104), nat_literal% (convRoundRow 1 105),
    nat_literal% (convRoundRow 1 106), nat_literal% (convRoundRow 1 107),
    nat_literal% (convRoundRow 1 108), nat_literal% (convRoundRow 1 109),
    nat_literal% (convRoundRow 1 110), nat_literal% (convRoundRow 1 111),
    nat_literal% (convRoundRow 1 112), nat_literal% (convRoundRow 1 113),
    nat_literal% (convRoundRow 1 114), nat_literal% (convRoundRow 1 115),
    nat_literal% (convRoundRow 1 116), nat_literal% (convRoundRow 1 117),
    nat_literal% (convRoundRow 1 118), nat_literal% (convRoundRow 1 119),
    nat_literal% (convRoundRow 1 120), nat_literal% (convRoundRow 1 121),
    nat_literal% (convRoundRow 1 122), nat_literal% (convRoundRow 1 123),
    nat_literal% (convRoundRow 1 124), nat_literal% (convRoundRow 1 125),
    nat_literal% (convRoundRow 1 126), nat_literal% (convRoundRow 1 127),
    nat_literal% (convRoundRow 1 128), nat_literal% (convRoundRow 1 129),
    nat_literal% (convRoundRow 1 130), nat_literal% (convRoundRow 1 131),
    nat_literal% (convRoundRow 1 132), nat_literal% (convRoundRow 1 133),
    nat_literal% (convRoundRow 1 134), nat_literal% (convRoundRow 1 135),
    nat_literal% (convRoundRow 1 136), nat_literal% (convRoundRow 1 137),
    nat_literal% (convRoundRow 1 138), nat_literal% (convRoundRow 1 139),
    nat_literal% (convRoundRow 1 140), nat_literal% (convRoundRow 1 141),
    nat_literal% (convRoundRow 1 142), nat_literal% (convRoundRow 1 143),
    nat_literal% (convRoundRow 1 144), nat_literal% (convRoundRow 1 145),
    nat_literal% (convRoundRow 1 146), nat_literal% (convRoundRow 1 147),
    nat_literal% (convRoundRow 1 148), nat_literal% (convRoundRow 1 149)]

/-- The stored conversion rows of the component `k < 2`. -/
def convRowsAt (k : ℕ) : List ℕ := cond (Nat.beq k 0) convRows0 convRows1

/-- The stored sum of the conversion rows of the radial component. -/
def convSum0 : ℕ := nat_literal% (natSum 150 (convRoundRow 0))

/-- The stored sum of the conversion rows of the polar component. -/
def convSum1 : ℕ := nat_literal% (natSum 150 (convRoundRow 1))

/-- The stored sum of the conversion rows of the component `k < 2`. -/
def convSumAt (k : ℕ) : ℕ := cond (Nat.beq k 0) convSum0 convSum1

/-- Every stored row is its definition and has entries below `2^66`. -/
theorem convRows_check (c : Fin 2) (l : Fin 150) :
    (convRowsAt c).getD l 0 = convRoundRow c l ∧
      natAll 150 (fun j ↦ Nat.blt (convRound c l j) (Nat.pow 2 66)) = true := by
  revert c l
  cega [fast, batch := 10]

/-- The stored sums are the sums of the rows. -/
theorem convSum_check (c : Fin 2) :
    convSumAt c = listRowSum (convRowsAt c) ∧ (convRowsAt c).length = 150 := by
  revert c
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Shifted
