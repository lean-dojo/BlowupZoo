/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.PackedSlots

/-!
# Slots of a long row, read through a block

## Motivation

A kernel test reads many slots of one row of a million bits. Each read `slot w n x` shifts the
whole row. How can the kernel pay for the row once for every block of slots, and not once for
every slot?

## The idea

Read the slot `n` from the block `n / c` of `c` slots:
`slot w (n - c (n / c)) (slot (w c) (n / c) x)`. The inner term is the same for all slots of a
block only if the block index is a numeral, and the kernel keeps the value of a term that it
has reduced before only for the same term. So the index `n / c` is first reduced to a numeral:
`natLet v f` is `f v`, written with the recursor of the natural numbers, which reduces `v`
before it hands the numeral to `f`.

## Main results

* `natLet` (definition) and `natLet_eq` (all types, all values): `natLet v f = f v`.
* `chunkSlot` (definition) and `chunkSlot_eq` (all widths, all block sizes `c > 0`, all rows):
  `chunkSlot w c n x = slot w n x`.

## Relations

`chunkSlot_eq` is `slot_slot_mul` of `PackedSlots`. The certificates of BlowupZoo read their
rows this way: the gradient tables in `thetaAt` and `rowFourthBeta` of
`NavierStokes/Nonuniqueness/Exact/Compensation/GradientFourth.lean`, and the rows of the
compensation matrix in `lineTest` of `Compensation/InnerPrograms.lean`, whose `innerRow` takes
the index of a cell through `natLet`.

## What stays open

The saving is a property of the kernel's cache of reductions, not a theorem. In one pilot,
8,460 reads of slots of 512 bits took 0.77 s with `slot` and 0.48 s through `chunkSlot`; it
was not measured on the modules of the certificate.
-/

@[expose] public section

namespace CAS.Numerics

/-- `natLet v f` is `f v`, written so that the kernel reduces `v` to a numeral before it
substitutes it into `f`: the recursor needs the numeral to choose its branch. -/
def natLet {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ ↦ α) (f 0) (fun m _ ↦ f (Nat.succ m)) v

/-- `natLet v f = f v`. -/
theorem natLet_eq {α : Type} (v : ℕ) (f : ℕ → α) : natLet v f = f v := by
  cases v <;> rfl

/-- Slot `n` of width `w` of `x`, read from the block `n / c` of `c` slots. -/
def chunkSlot (w c n x : ℕ) : ℕ :=
  natLet (Nat.div n c) fun b ↦ slot w (Nat.sub n (Nat.mul c b)) (slot (Nat.mul w c) b x)

/-- **A slot read through its block is the slot of the row**, for every block size `c > 0`. -/
theorem chunkSlot_eq {c : ℕ} (hc : 0 < c) (w n x : ℕ) : chunkSlot w c n x = slot w n x := by
  unfold chunkSlot
  rw [natLet_eq]
  change slot w (n - c * (n / c)) (slot (w * c) (n / c) x) = slot w n x
  have hmod : n - c * (n / c) = n % c := by
    have := Nat.div_add_mod n c
    omega
  rw [hmod, slot_slot_mul (Nat.mod_lt n hc) x, Nat.div_add_mod]

end CAS.Numerics
