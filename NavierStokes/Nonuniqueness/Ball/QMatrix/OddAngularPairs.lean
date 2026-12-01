/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.WeightError
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups

/-!
# The pairs of odd groups with a block

Bit `95 gA + gB` of `oddAngularPairs` is set when a tile holds the block of the row group `gA`
and the column group `gB`; the shards `OddAngular.C*` check the angular rows of these blocks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- The pairs of odd groups with a block: bit `gB` of row `gA`. -/
def oddAngularPairs : List ℕ := [
  0x7fffffffffffffffffffffff,
  0x7ffffffffffffffffffffffe,
  0x7ffffffffffefffffffffffc,
  0x7ffffffffffcfffffffffff8,
  0x7ffffffffff8fffffffffff0,
  0x7ffffffffff0ffffffffffe0,
  0x7fffffffffe0ffffffffffc0,
  0x7fffffffffc0ffffffffff80,
  0x7fffffffff80ffffffffff00,
  0x7fffffffff00fffffffffe00,
  0x7fffffffff00fffffffffc00,
  0x7ffffffffc00fffffffff800,
  0x7ffffffff800fffffffff000,
  0x7ffffffff000ffffffffe000,
  0x7fffffffe000ffffffffc000,
  0x7fffffffc000ffffffff8000,
  0x7fffffffc000ffffffff0000,
  0x7fffffff0000fffffffe0000,
  0x7ffffffe0000fffffffc0000,
  0x7ffffffc0000fffffff80000,
  0x7ffffffc0000fffffff00000,
  0x7ffffff80000ffffffe00000,
  0x7fffffe00000ffffffc00000,
  0x7fffffc00000ffffff800000,
  0x7fffffc00000ffffff000000,
  0x7fffff000000fffffe000000,
  0x7ffffe000000fffffc000000,
  0x7ffffe000000fffff8000000,
  0x7ffff8000000fffff0000000,
  0x7ffff8000000ffffe0000000,
  0x7ffff0000000ffffc0000000,
  0x7fffc0000000ffff80000000,
  0x7fffc0000000ffff00000000,
  0x7fff00000000fffe00000000,
  0x7fff00000000fffc00000000,
  0x7ffc00000000fff800000000,
  0x7ffc00000000fff000000000,
  0x7ff000000000ffe000000000,
  0x7ff000000000ffc000000000,
  0x7fc000000000ff8000000000,
  0x7fc000000000ff0000000000,
  0x7f0000000000fe0000000000,
  0x7f0000000000fc0000000000,
  0x7f0000000000f80000000000,
  0x780000000000f00000000000,
  0x780000000000e00000000000,
  0x780000000000c00000000000,
  0x780000000000800000000000,
  0x7ffffffffffffffffffffffc,
  0x7ffffffffffefffffffffff8,
  0x7ffffffffffcfffffffffff0,
  0x7ffffffffff8ffffffffffe0,
  0x7ffffffffff0ffffffffffc0,
  0x7fffffffffe0ffffffffff80,
  0x7fffffffffc0ffffffffff00,
  0x7fffffffff80fffffffffe00,
  0x7fffffffff00fffffffff800,
  0x7ffffffffe00fffffffff800,
  0x7ffffffffc00fffffffff000,
  0x7ffffffff800ffffffffe000,
  0x7ffffffff000ffffffffc000,
  0x7fffffffe000ffffffff8000,
  0x7fffffffc000fffffffe0000,
  0x7fffffff8000fffffffe0000,
  0x7fffffff0000fffffffc0000,
  0x7ffffffe0000fffffff80000,
  0x7ffffffc0000ffffffe00000,
  0x7ffffff80000ffffffc00000,
  0x7ffffff00000ffffffc00000,
  0x7fffffe00000ffffff800000,
  0x7fffffc00000fffffe000000,
  0x7fffff800000fffffe000000,
  0x7fffff000000fffffc000000,
  0x7ffffe000000fffff0000000,
  0x7ffffc000000fffff0000000,
  0x7ffff8000000ffffc0000000,
  0x7ffff0000000ffff80000000,
  0x7fffe0000000ffff80000000,
  0x7fffc0000000fffe00000000,
  0x7fff80000000fffe00000000,
  0x7fff00000000fff800000000,
  0x7ffe00000000fff800000000,
  0x7ffc00000000ffe000000000,
  0x7ff800000000ffe000000000,
  0x7ff000000000ff8000000000,
  0x7fe000000000ff8000000000,
  0x7fc000000000fe0000000000,
  0x7f8000000000fe0000000000,
  0x7f0000000000f00000000000,
  0x7e0000000000f00000000000,
  0x7c0000000000f00000000000,
  0x780000000000000000000000,
  0x700000000000000000000000,
  0x600000000000000000000000,
  0x400000000000000000000000]

/-- Whether the pair `q = 95 gA + gB` of odd groups has a block. -/
def oddHasBlock (q : ℕ) : Bool := Nat.testBit (oddAngularPairs.getD (q / 95) 0) (q % 95)

/-- The angular check of the pair `q` of odd groups, when it has a block. -/
def oddAngularAt (q : ℕ) : Bool :=
  !oddHasBlock q || blockAngularCheck (oddGroup (q / 95)) (oddGroup (q % 95))

end NavierStokes.Nonuniqueness.Ball
