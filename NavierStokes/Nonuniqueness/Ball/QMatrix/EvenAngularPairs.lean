/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.WeightError
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups

/-!
# The pairs of even groups with a block

Bit `96 gA + gB` of `evenAngularPairs` is set when a tile holds the block of the row group `gA`
and the column group `gB`; the shards `EvenAngular.C*` check the angular rows of these blocks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- The pairs of even groups with a block: bit `gB` of row `gA`. -/
def evenAngularPairs : List ℕ := [
  0xffffffffffffffffffffffff,
  0xfffffffffffefffffffffffe,
  0xfffffffffffcfffffffffffc,
  0xfffffffffff8fffffffffff8,
  0xfffffffffff8fffffffffff0,
  0xfffffffffff0ffffffffffe0,
  0xffffffffffc0ffffffffffc0,
  0xffffffffff80ffffffffff80,
  0xffffffffff00ffffffffff00,
  0xfffffffffe00fffffffffe00,
  0xfffffffffc00fffffffffc00,
  0xfffffffff800fffffffff800,
  0xfffffffff000fffffffff000,
  0xfffffffff000ffffffffe000,
  0xffffffffc000ffffffffc000,
  0xffffffff8000ffffffff8000,
  0xffffffff0000ffffffff0000,
  0xfffffffe0000fffffffe0000,
  0xfffffffe0000fffffffc0000,
  0xfffffff80000fffffff80000,
  0xfffffff00000fffffff00000,
  0xfffffff00000ffffffe00000,
  0xffffffe00000ffffffc00000,
  0xffffff800000ffffff800000,
  0xffffff000000ffffff000000,
  0xffffff000000fffffe000000,
  0xfffffc000000fffffc000000,
  0xfffff8000000fffff8000000,
  0xfffff8000000fffff0000000,
  0xffffe0000000ffffe0000000,
  0xffffe0000000ffffc0000000,
  0xffff80000000ffff80000000,
  0xffff00000000ffff00000000,
  0xffff00000000fffe00000000,
  0xfffc00000000fffc00000000,
  0xfffc00000000fff800000000,
  0xfff000000000fff000000000,
  0xfff000000000ffe000000000,
  0xffc000000000ffc000000000,
  0xffc000000000ff8000000000,
  0xffc000000000ff0000000000,
  0xfe0000000000fe0000000000,
  0xfe0000000000fc0000000000,
  0xf00000000000f80000000000,
  0xf00000000000f00000000000,
  0xf00000000000e00000000000,
  0xf00000000000c00000000000,
  0xf00000000000800000000000,
  0xfffffffffffffffffffffffe,
  0xfffffffffffefffffffffffc,
  0xfffffffffffcfffffffffff8,
  0xfffffffffff8ffffffffffe0,
  0xfffffffffff0ffffffffffc0,
  0xffffffffffe0ffffffffffc0,
  0xffffffffffc0ffffffffff80,
  0xffffffffff80ffffffffff00,
  0xffffffffff00fffffffffe00,
  0xfffffffffe00fffffffffc00,
  0xfffffffffc00fffffffff800,
  0xfffffffff800fffffffff000,
  0xfffffffff000ffffffffc000,
  0xffffffffe000ffffffffc000,
  0xffffffffc000ffffffff8000,
  0xffffffff8000ffffffff0000,
  0xffffffff0000fffffffe0000,
  0xfffffffe0000fffffff80000,
  0xfffffffc0000fffffff80000,
  0xfffffff80000fffffff00000,
  0xfffffff00000ffffffc00000,
  0xffffffe00000ffffff800000,
  0xffffffc00000ffffff800000,
  0xffffff800000ffffff000000,
  0xffffff000000fffffc000000,
  0xfffffe000000fffffc000000,
  0xfffffc000000fffff8000000,
  0xfffff8000000ffffe0000000,
  0xfffff0000000ffffe0000000,
  0xffffe0000000ffff80000000,
  0xffffc0000000ffff80000000,
  0xffff80000000ffff00000000,
  0xffff00000000fffc00000000,
  0xfffe00000000fffc00000000,
  0xfffc00000000fff000000000,
  0xfff800000000fff000000000,
  0xfff000000000ffc000000000,
  0xffe000000000ffc000000000,
  0xffc000000000fe0000000000,
  0xff8000000000fe0000000000,
  0xff0000000000fe0000000000,
  0xfe0000000000f80000000000,
  0xfc0000000000f80000000000,
  0xf80000000000f80000000000,
  0xf00000000000000000000000,
  0xe00000000000000000000000,
  0xc00000000000000000000000,
  0x800000000000000000000000]

/-- Whether the pair `q = 96 gA + gB` of even groups has a block. -/
def evenHasBlock (q : ℕ) : Bool := Nat.testBit (evenAngularPairs.getD (q / 96) 0) (q % 96)

/-- The angular check of the pair `q` of even groups, when it has a block. -/
def evenAngularAt (q : ℕ) : Bool :=
  !evenHasBlock q || blockAngularCheck (evenGroup (q / 96)) (evenGroup (q % 96))

end NavierStokes.Nonuniqueness.Ball
