/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.TrigTable

/-!
# The words of a stored trigonometric table, computed

## Motivation

A certificate that integrates on the nodes `k π / (2 N)` reads `2^p cos` and `2^p sin` of these
angles from a stored table. Where does the stored table come from when no file has it?

## The idea

From the definition. `trigTable N p` is a function that Lean can run, so the stored words can be
computed during elaboration and kept as one packed literal. A word holds a cosine or a sine plus
`2^63`, as the tables of `binary64_words%` do, so the readers of those tables read this one.

## Main results

* `CAS.Numerics.trigTableWord` (scope: all `N`, all `p ≤ 62`, all indices): word `2k` is the
  cosine entry of `trigPi N p k` plus `2^63`, word `2k + 1` the sine entry plus `2^63`.

## Relations

`trigPi` and `trigTable` are in `CAS/Numerics/TrigTable.lean`; the offset `2^63` is that of
`offsetWordValue` in `CAS/Numerics/TrigTableWords.lean`. A module packs the words with
`nat_literal% (packSlots 64 (2 * (4 * N + 1)) (trigTableWord N p))` and checks every entry
against `trigTable N p` in the kernel.

## What stays open

No theorem here says that the packed words decode to `trigTable`; each stored table proves it
by its own kernel check, as the tables read from files do.
-/

@[expose] public section

namespace CAS.Numerics

/-- Word `i` of a stored copy of the table `trigTable N p`: the cosine entry of index `i / 2`
for even `i`, the sine entry for odd `i`, each plus `2^63`. For `p ≤ 62` the sum is a 64-bit
word. -/
def trigTableWord (N p i : ℕ) : ℕ :=
  ((if i % 2 = 0 then (trigPi N p (i / 2)).1 else (trigPi N p (i / 2)).2) +
    9223372036854775808).toNat

end CAS.Numerics
