/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.SymLean.Numerics.TrigTableLiteral
public import CAS.Numerics.Binary64
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.PackedSlots
meta import CAS.Numerics.PackedSlots
meta import Upstream.SymLean.Numerics.TrigTableLiteral

/-!
# The trigonometric table of the compensation certificates, as words

## Motivation

The certificates of (4.70) and (4.72) of Hou, Wang and Yang (arXiv:2509.25116v3) evaluate the
entries of the compensation matrix at nodes `k π / 16384`. Which numbers do they read for the
cosines and the sines at these nodes?

## The idea

The table `trigPi 8192 40` of SymLean is a function that Lean can run. Its values at the
indices below `4 · 8192` are computed when this module is elaborated and kept in `64` literals,
one for each block of `512` pairs: a cosine and a sine for each index, each plus `2 ^ 63`, in
slots of `64` bits. A lookup chooses the block by comparisons on its number and reads two slots
of the block, which shifts `8` kB. Measured in the kernel on this table: a row of `4097` entries
of an angular mode takes `14.5` s with the lookup tree `Binary64WordTree` on one literal of
`4.2` Mbit, `2.4` s when a block is cut from that literal at every read, and `2.1` s with the
`64` literals.

## Main results

* `trigBlock`, `trigAt`, `trig` (one example, the mesh `8192` at `40` bits): a block of `512`
  pairs, the pair at an index below `4 · 8192`, and the pair at any index, reduced modulo
  `4 · 8192`.

## Relations

`CAS.Numerics.trigTableWord` (staged in `Upstream/`), `packSlots`, `slot`, `signedSlot`,
`nat_literal%` (SymLean). `TrigTable.lean` checks every stored pair against
`trigPi 8192 40`. The certificates of (4.65) and (4.66) have the tables of the meshes `1410`
and `2008`.

## What stays open

Nothing is proved here: this module only stores the words.

Written by `Computation/Exact/generate-compensation-bands.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November.Bands

open CAS.Numerics

/-- The block `c` of `512` pairs of the stored table, for `c < 64`, by comparisons on `c`: the
words of the pairs of the indices `512 c, …, 512 c + 511`, cosine then sine, each plus `2 ^ 63`.
Every leaf is one literal of `65536` bits. -/
def trigBlock (c : ℕ) : ℕ :=
  (cond (Nat.blt c 32)
    (cond (Nat.blt c 16)
      (cond (Nat.blt c 8)
        (cond (Nat.blt c 4)
          (cond (Nat.blt c 2)
            (cond (Nat.blt c 1)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (0 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (1024 + i))))
            (cond (Nat.blt c 3)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (2048 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (3072 + i)))))
          (cond (Nat.blt c 6)
            (cond (Nat.blt c 5)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (4096 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (5120 + i))))
            (cond (Nat.blt c 7)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (6144 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (7168 + i))))))
        (cond (Nat.blt c 12)
          (cond (Nat.blt c 10)
            (cond (Nat.blt c 9)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (8192 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (9216 + i))))
            (cond (Nat.blt c 11)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (10240 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (11264 + i)))))
          (cond (Nat.blt c 14)
            (cond (Nat.blt c 13)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (12288 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (13312 + i))))
            (cond (Nat.blt c 15)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (14336 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (15360 + i)))))))
      (cond (Nat.blt c 24)
        (cond (Nat.blt c 20)
          (cond (Nat.blt c 18)
            (cond (Nat.blt c 17)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (16384 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (17408 + i))))
            (cond (Nat.blt c 19)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (18432 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (19456 + i)))))
          (cond (Nat.blt c 22)
            (cond (Nat.blt c 21)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (20480 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (21504 + i))))
            (cond (Nat.blt c 23)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (22528 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (23552 + i))))))
        (cond (Nat.blt c 28)
          (cond (Nat.blt c 26)
            (cond (Nat.blt c 25)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (24576 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (25600 + i))))
            (cond (Nat.blt c 27)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (26624 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (27648 + i)))))
          (cond (Nat.blt c 30)
            (cond (Nat.blt c 29)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (28672 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (29696 + i))))
            (cond (Nat.blt c 31)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (30720 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (31744 + i))))))))
    (cond (Nat.blt c 48)
      (cond (Nat.blt c 40)
        (cond (Nat.blt c 36)
          (cond (Nat.blt c 34)
            (cond (Nat.blt c 33)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (32768 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (33792 + i))))
            (cond (Nat.blt c 35)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (34816 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (35840 + i)))))
          (cond (Nat.blt c 38)
            (cond (Nat.blt c 37)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (36864 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (37888 + i))))
            (cond (Nat.blt c 39)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (38912 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (39936 + i))))))
        (cond (Nat.blt c 44)
          (cond (Nat.blt c 42)
            (cond (Nat.blt c 41)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (40960 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (41984 + i))))
            (cond (Nat.blt c 43)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (43008 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (44032 + i)))))
          (cond (Nat.blt c 46)
            (cond (Nat.blt c 45)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (45056 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (46080 + i))))
            (cond (Nat.blt c 47)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (47104 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (48128 + i)))))))
      (cond (Nat.blt c 56)
        (cond (Nat.blt c 52)
          (cond (Nat.blt c 50)
            (cond (Nat.blt c 49)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (49152 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (50176 + i))))
            (cond (Nat.blt c 51)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (51200 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (52224 + i)))))
          (cond (Nat.blt c 54)
            (cond (Nat.blt c 53)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (53248 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (54272 + i))))
            (cond (Nat.blt c 55)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (55296 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (56320 + i))))))
        (cond (Nat.blt c 60)
          (cond (Nat.blt c 58)
            (cond (Nat.blt c 57)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (57344 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (58368 + i))))
            (cond (Nat.blt c 59)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (59392 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (60416 + i)))))
          (cond (Nat.blt c 62)
            (cond (Nat.blt c 61)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (61440 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (62464 + i))))
            (cond (Nat.blt c 63)
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (63488 + i)))
              (nat_literal% (packSlots 64 1024 fun i ↦ trigTableWord 8192 40 (64512 + i)))))))))

/-- The stored cosine and sine at an index `r < 4 · 8192`. -/
def trigAt (r : ℕ) : ℤ × ℤ :=
  (signedSlot 64 (2 * (r % 512)) (trigBlock (r / 512)),
    signedSlot 64 (2 * (r % 512) + 1) (trigBlock (r / 512)))

/-- The stored cosine and sine at the index `k`, reduced modulo `4 · 8192`. -/
def trig (k : ℕ) : ℤ × ℤ := trigAt (k % (4 * 8192))

end NavierStokes.Nonuniqueness.Exact.November.Bands
