/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularRows
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.StoredRowSizes

/-!
# The sizes of the stored angular rows of the odd fields

## Motivation

The distance of a series of the row program of the residual of a stored odd field of Hou, Wang
and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43) from its exact value, in the sum of
absolute values, is the distance of its scalars times the sum of the absolute values of a
stored angular row. And a signed slot of a stored row is the entry of the program only if the
entry fits the slot. How large are the entries of the stored rows, and the sums of their
absolute values?

## The idea

The kernel tests every stored row of the thirteen families with `storedSizeCheck`: every entry
fits `100` bits, and the sum of the absolute values of the entries is at most the cap of its
family. The caps are powers of two. They were chosen from the sums of the absolute values of
the exact rows, which are not proved here: the proof is the kernel check, which a cap that is
too small fails. Eleven of the caps are at or just above `2^80` times the largest sum of the
absolute values of an exact row, over the 150 columns:

* `0`: the coefficients `c_j` of a zonal harmonic are not negative and add up to its value `1`
  at `θ = 0`; the rounded entries can add up to a little more than `2^80`: the cap is `2^81`;
* `2`: `μ_l ≤ 299 · 300 < 2^17`;
* `3`, `4`: the polar basis over `4 μ_l` has the sum `∑_j (2j+1) c_j / (4 μ_l)`, at most
  `1 / (8 (l+1))`, with the value `1/8` at `l = 0`; its derivative over `4 μ_l` has the sum
  `1/8` for every `l`, since `∑_j (2j+1)² c_j = μ_l / 2`; the caps are `2^78`;
* `6`, `10`: two entries `±1/2`; the sum is `2^80` with no rounding, and the cap is `2^80`;
* `7`, `8`, `12`: `2l+2`, `2l+2` and `2l+1`, at most `300`;
* `9`: `6 (l+1)²`, at most `135000 < 2^18`;
* `11`: zero rows.

For the families `1` and `5`, the polar basis and a quarter of it, the sum `∑_j (2j+1) c_j`
is at most `2l+1 ≤ 299`. The caps `2^88` and `2^86` are below `299 · 2^80` and a quarter of
it: that the stored rows stay below them is what the check shows.

## Main results

One example (the 150 columns of the November fields).

* `oddLamCapExponent`, `oddLamCap`: the caps, on the grid `2^-80`.
* `oddLam_sizes`: the kernel check.
* `oddLam_size`: every entry of a stored row is at most `2^99` in absolute value and the sum of
  the absolute values is at most the cap, for every family and column.

## Relations

`storedSizeCheck`, `storedSizeCheck_spec` (`Exact/InverseResidual/StoredRowSizes.lean`); the
literals `oddLam` (`AngularRows.lean`). The twin of the even family is `November.opLamF_sizes`,
`opLamF_size` (`ExactCert/OperatorRows/LamSizes.lean`). Used by `AngularNear.lean`, where the
entry bound shows that no entry was clamped and the caps give the factors of the sizes.

## What stays open

Nothing in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- The exponent of the cap of the sums of absolute values of the stored rows of the family `κ`
of the odd fields, on the grid `2^-80`. -/
def oddLamCapExponent (κ : ℕ) : ℕ :=
  -- The exponents come from the sizes of the exact rows (module docstring), not from a reading
  -- of the stored rows; the check `oddLam_sizes` is the proof that the stored rows stay below.
  List.getD [81, 88, 97, 78, 78, 86, 80, 89, 89, 98, 80, 0, 89] κ 0

/-- The cap of the sums of absolute values of the stored rows of the family `κ` of the odd
fields, on the grid `2^-80`: a power of two. -/
def oddLamCap (κ : ℕ) : ℕ := Nat.pow 2 (oddLamCapExponent κ)

/-- Every stored angular row of the odd fields passes the size test: a kernel check of the
thirteen families and the 150 columns. -/
theorem oddLam_sizes :
    natAll 13 (fun κ ↦ natAll 150 fun l ↦ storedSizeCheck 224 601 100 (oddLamCap κ)
      (slotLookup (224 * 601) 0 8 (oddLam κ) l)) = true := by
  cega

/-- **The size of a stored angular row of the odd fields**, for the 13 families and the 150
columns: every entry is at most `2^99` in absolute value, and the sum of the absolute values
is at most the cap of the family. -/
theorem oddLam_size {κ l : ℕ} (hκ : κ < 13) (hl : l < 150) :
    (∀ q < 601, |signedSlot 224 q (slotLookup (224 * 601) 0 8 (oddLam κ) l)| ≤ 2 ^ 99) ∧
      ∑ q ∈ Finset.range 601, |signedSlot 224 q (slotLookup (224 * 601) 0 8 (oddLam κ) l)| ≤
        (oddLamCap κ : ℤ) :=
  storedSizeCheck_spec (by rw [slotLookup_eq]; exact slot_lt _ _ _) (by norm_num)
    (by norm_num) (by norm_num) (natAll_spec (natAll_spec oddLam_sizes hκ) hl)

end NavierStokes.Nonuniqueness.Exact.OddPrograms
