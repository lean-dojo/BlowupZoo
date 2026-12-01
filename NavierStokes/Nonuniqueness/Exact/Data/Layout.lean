/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.SlotBlocks
public import CAS.Numerics.Binary64

/-!
# How the tables of the November data are read

## Motivation

The computation behind arXiv:2509.25116v3 starts from files of binary64 numbers. In which form do
these numbers sit in Lean, and how does a proof read one of them without rounding it?

## The idea

An array of the authors is kept row by row. Row `m` is one natural number: its entry `l` is the
slot of bits `64 l` to `64 l + 63`. The modules of this folder embed the rows from text files with
`pinned_hex%` of SymLean, which stores every 64-bit entry with its top bit flipped. So `word`
reads the slot and flips the top bit back, and what comes out is the binary64 word of the number,
bit for bit as the file of the authors has it. `value` is the rational number that the word
encodes. No floating-point operation is evaluated anywhere, and a negative zero keeps its sign
bit.

The velocity and pressure files of the authors all have the same four arrays, so `Field` bundles
them once: the profile, the eigenpair, the auxiliary field and the 43 inverse trial fields are
46 values of this one type. `corners` picks the four corner entries of a table. The data modules
use it to show that the kernel reads the first and the last row and column of each table as the
source file has them, which would fail for a transposed or a truncated table.

## Main results

* `word`, `value` (all tables, all indices): the word and the exact value of an entry.
* `word_lt` (all tables, all indices): a word is below `2 ^ 64`.
* `word_eq_blockSlot` (all tables, all `l < q`): reading by row and column is reading entry
  `q m + l` of SymLean's block tables.
* `Field`, `corners`, `Field.corners`: the four tables of a field file and their corner words.

## Relations

`word` is `CAS.Numerics.slot` with the flip that undoes `CAS.Cert.hexEntry?`, and
`word_eq_blockSlot` relates it to `CAS.Numerics.blockSlot`, the reading that the tests of
`CAS.Cert` use. `value` is `CAS.Numerics.binary64DyadicValue`. Every data module of this folder
states its tables in this form, and `Samples.lean` reads entries through `word` and `value`.

`word`, `word_lt` and `word_eq_blockSlot` do not depend on the data of this folder. They are
general and a candidate for SymLean, next to `CAS/Cert/Table.lean`, which leaves tables with
entries in floating-point form open; they are here because the library builds against the pinned
SymLean.

## What stays open

A word past the end of a row reads as `2 ^ 63`, the word of a negative zero, and a row past the
end of a table reads as some row of the table. So a statement about a table has to keep its
indices inside the shape, which the `Field` records but does not enforce. An infinity or a NaN
has the value `0` here; the importer refuses such a number, so no table holds one, but no theorem
of this module says so.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Data

open CAS.Numerics

/-- The binary64 word of entry `(m, l)` of a table kept row by row: slot `l` of the packed row
`rows m`, with its top bit flipped back. `pinned_hex%` stores an entry of 64 bits with the top
bit flipped, so this is the word as the source file has it. -/
def word (rows : ℕ → ℕ) (m l : ℕ) : ℕ :=
  Nat.xor (slot 64 l (rows m)) 9223372036854775808

/-- The number at entry `(m, l)` of a table: the exact rational value of its binary64 word. -/
def value (rows : ℕ → ℕ) (m l : ℕ) : ℚ :=
  binary64DyadicValue (word rows m l)

/-- **A word has 64 bits.** For every table and all indices, `word rows m l < 2 ^ 64`: the slot
is below `2 ^ 64`, and flipping bit 63 keeps it there. -/
theorem word_lt (rows : ℕ → ℕ) (m l : ℕ) : word rows m l < 2 ^ 64 :=
  Nat.xor_lt_two_pow (slot_lt 64 l (rows m)) (by decide)

/-- **Row and column against the linear index.** For a table in rows of `q` entries and a
column `l < q`, the word at `(m, l)` is entry `q m + l` of the block table, as
`CAS.Numerics.blockSlot` reads it, with the top bit flipped back. This is how a test of
`CAS.Cert`, which counts entries along the rows, meets the row and column of the paper. -/
theorem word_eq_blockSlot (rows : ℕ → ℕ) (m : ℕ) {q l : ℕ} (h : l < q) :
    word rows m l = Nat.xor (blockSlot 64 q rows (q * m + l)) 9223372036854775808 := by
  have hq : 0 < q := Nat.zero_lt_of_lt h
  have hdiv : Nat.div (q * m + l) q = m := by
    change (q * m + l) / q = m
    rw [Nat.mul_add_div hq, Nat.div_eq_of_lt h, Nat.add_zero]
  have hmod : Nat.mod (q * m + l) q = l := by
    change (q * m + l) % q = l
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  rw [word, blockSlot, hdiv, hmod]

/-- The words at the four corners of a table of `rows` rows and `cols` columns: first row first
column, first row last column, last row first column, last row last column. Together they tell a
table from its transpose and from a table cut short. -/
def corners (table : ℕ → ℕ) (rows cols : ℕ) : List ℕ :=
  [word table 0 0, word table 0 (cols - 1), word table (rows - 1) 0,
    word table (rows - 1) (cols - 1)]

/-- The four coefficient tables of one velocity and pressure file of the authors (`UP.mat`,
`up_eig.mat`, `up_w.mat`, `phi_even/UP_phi_j.mat`, `phi_odd/up_phi_j.mat`), each kept row by row
as `word` reads it. Row `m` is a radial mode and column `l` an angular mode; which functions
they multiply depends on the file and is said in its module. -/
structure Field where
  /-- The number `M` of radial modes: `u1`, `u3` and `p` have `M` rows and `u2` has `M + 1`. -/
  radial : ℕ
  /-- The number `L` of angular modes: every table has `L` columns. -/
  angular : ℕ
  /-- The binary64 word of `scl_fac`, the scale `κ` of the radius `κ tan β`. -/
  scale : ℕ
  /-- The rows of `u1`, the radial component of the velocity. -/
  u1 : ℕ → ℕ
  /-- The rows of `u2`, the polar component of the velocity, as the file stores it. -/
  u2 : ℕ → ℕ
  /-- The rows of `u3`, the azimuthal component of the velocity. -/
  u3 : ℕ → ℕ
  /-- The rows of `p`, the pressure. -/
  p : ℕ → ℕ

/-- The sixteen corner words of a field: the four corners of `u1`, of `u2` with its extra row,
of `u3` and of `p`, in this order. -/
def Field.corners (F : Field) : List ℕ :=
  Data.corners F.u1 F.radial F.angular ++ Data.corners F.u2 (F.radial + 1) F.angular ++
    Data.corners F.u3 F.radial F.angular ++ Data.corners F.p F.radial F.angular

end NavierStokes.Nonuniqueness.Exact.Data
