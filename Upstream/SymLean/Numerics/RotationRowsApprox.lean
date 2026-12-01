/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.RotationIteration

/-!
# The packed rows of the rounded powers of a rotation, slot by slot

## Motivation

A certificate reads `cos (m φ)` and `sin (m φ)` from the slots of the two packed rows
`rotationRowsStrict p b U V w n`. `rotationIterate_approx` bounds the rounded powers, and
`slot_rotationRows_fst`, `slot_rotationRows_snd` say that a slot is a power when the powers
fit the slots. How far is a slot of the rows from `2^p cos (m φ)` or `2^p sin (m φ)`?

## The idea

The biased powers are below `2 b`, so they fit slots of every width `w` with `2 b ≤ 2^w`.
The slot `m` of a row is then the `m`-th power, and the bound of the powers is the bound of
the slots.

## Main results

* `rotationRowsStrict_approx` (scope: all precisions `p` with the bias `b = 2^(p+2)`, all
  bases within `1` of `b + 2^p cos φ` and `b + 2^p sin φ`, all widths `w` with `2 b ≤ 2^w`,
  all numbers `n` of entries with `20 n ≤ 2^p`, all `m < n`): the slot `m` of the cosine row
  is within `4 m` of `b + 2^p cos (m φ)`, and the slot `m` of the sine row within `4 m` of
  `b + 2^p sin (m φ)`.

## Relations

`rotationIterate_approx`, `rotationRowsStrict_eq`, `slot_rotationRows_fst`,
`slot_rotationRows_snd` (`CAS/Numerics/RotationIteration.lean`). BlowupZoo proves the statement
for three bases with these four lemmas each time: `Determinant.oddBallModes_approx`
(`NavierStokes/Nonuniqueness/Determinant/OddBallRowsSpec.lean`),
`FiniteRank.abs_slot_ballModeRows_sub_le`
(`NavierStokes/Nonuniqueness/Profile/FiniteRank/IntermediateBallSound.lean`) and
`OddFields.abs_slot_rotationRowsStrict_sub_le`
(`NavierStokes/Nonuniqueness/Exact/OddFields/BallStageCoefs.lean`); they are cases of the
statement here, and the links are not proved in this module. It is used for the words of a
node of a ball rule (`NavierStokes/Nonuniqueness/Exact/OddBall/NodeWords.lean`).

## What stays open

Nothing about the statement. The rows of `rotationRows` have the same slots by
`rotationRowsStrict_eq`.
-/

@[expose] public section

namespace CAS.Numerics

/-- **The slots of the packed rows of the rounded powers of a rotation.** Let `b = 2^(p+2)`,
let the base `(U, V)` be within `1` of `(b + 2^p cos φ, b + 2^p sin φ)` in each coordinate,
and let `2 b ≤ 2^w` and `20 n ≤ 2^p`. Then for every `m < n` the slot `m` of width `w` of the
cosine row of `rotationRowsStrict p b U V w n` is within `4 m` of `b + 2^p cos (m φ)`, and the
slot `m` of the sine row within `4 m` of `b + 2^p sin (m φ)`. By `rotationIterate_approx`,
which also gives the fit of the powers in the slots. -/
theorem rotationRowsStrict_approx {p b U V w n m : ℕ} {φ : ℝ} (hb : b = 2 ^ (p + 2))
    (hU : |(U : ℝ) - b - 2 ^ p * Real.cos φ| ≤ 1) (hV : |(V : ℝ) - b - 2 ^ p * Real.sin φ| ≤ 1)
    (hw : 2 * b ≤ 2 ^ w) (hn : 20 * n ≤ 2 ^ p) (hm : m < n) :
    |(slot w m (rotationRowsStrict p b U V w n).1 : ℝ) - b - 2 ^ p * Real.cos (m * φ)| ≤
        4 * m ∧
      |(slot w m (rotationRowsStrict p b U V w n).2 : ℝ) - b - 2 ^ p * Real.sin (m * φ)| ≤
        4 * m := by
  have happ := fun (k : ℕ) (hk : k < n) ↦
    rotationIterate_approx hb hU hV (k := k) ((Nat.mul_le_mul_left 20 hk.le).trans hn)
  have hfit : ∀ k < n, (rotationIterate p b U V k).1 < 2 ^ w ∧
      (rotationIterate p b U V k).2 < 2 ^ w := by
    intro k hk
    obtain ⟨-, -, h1, h2⟩ := happ k hk
    exact ⟨h1.trans_le hw, h2.trans_le hw⟩
  rw [rotationRowsStrict_eq, slot_rotationRows_fst hfit hm, slot_rotationRows_snd hfit hm]
  obtain ⟨h1, h2, -, -⟩ := happ m hm
  exact ⟨h1, h2⟩

end CAS.Numerics
