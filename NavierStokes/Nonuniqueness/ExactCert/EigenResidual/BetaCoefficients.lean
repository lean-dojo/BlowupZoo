/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualBetaCoefficients
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.CosineTableQuotientModes

/-!
# The `β` coefficients of the stored odd layout

## Motivation

The first stage of a factor row combines the data rows with the values at the node `β_j` of
the `β` functions of the factor. The profile has the functions `sin ((2m+1)β)` and their
derivatives and quotients (`betaCoefSin` to `betaCoefQ`). The stored eigenfunction has
`sin ((2m+2)β)` in the columns `l ≥ 1`, the swirl and the pressure, and `cos ((2m+1)β)` in
column 0. Which natural numbers, read from the same table of words, are their values?

## The idea

Each coefficient is a biased natural number: the bias `betaBiasE M = 2^63 (2M+3)^2` plus
`2^62` times the value, formed from the words of the table with their offsets `2^63` removed.

* Later columns: `sin ((2m+2)β)`, its first two derivatives, its quotient by `sin β`, which is
  `2 ∑_{i ≤ m} cos ((2i+1)β)`, and its quotient by `cos β`, which is
  `2 ∑_{i ≤ m} (-1)^(m-i) sin ((2i+1)β)`.
* Column 0: `cos ((2m+1)β)` and its first derivative are `betaCoefCos` and `betaCoefDSinNeg`
  of the profile with the bias changed; new are the second derivative, the quotient by `sin β`
  of `cos ((2m+1)β) - cos ((2M+3)β)`, which is `2 ∑_{m < i ≤ M+1} sin (2iβ)`, and the quotient
  by `cos β`, which is `(-1)^m (1 + 2 ∑_{1 ≤ i ≤ m} (-1)^i cos (2iβ))`.

The sums are prefix sums of words in slots of 80 bits (`CAS.Numerics.prefixPack`), split by the
parity of `i` where the signs alternate.

## Main results

All for every mesh `N`, every number `M` of modes, every literal and every node (scope: all).

* `betaBiasE`, `betaCoefSinE`, `betaCoefDCosE`, `betaCoefDDSinE`, `betaCoefQE`, `betaCoefDE`:
  the coefficients of the later columns.
* `betaCoefCosO`, `betaCoefDSinNegO`, `betaCoefDDCosNegO`, `betaCoefQO`, `betaCoefDCO`: the
  coefficients of column 0.
* `betaCoefSinE_sub`, `betaCoefDCosE_sub`, `betaCoefDDSinE_sub`, `betaCoefCosO_sub`,
  `betaCoefDSinNegO_sub`, `betaCoefDDCosNegO_sub`: the six coefficients without sums decode to
  `2^62` times the stored modes.
* `betaCoefQE_sub`, `betaCoefDE_sub` (`M < 2^14`, `m ≤ M`): the quotients of the modes of the
  later columns by `sin β` and by `cos β` decode to `2^62` times `divSinModes` and
  `divCosModes` of the stored modes.
* `betaCoefDCO_sub`, `betaCoefQO_sub` (`M < 2^14`, `m ≤ M`): the quotient of the modes of
  column 0 by `cos β` decodes to `2^62` times `divCosModes` of the stored modes, and the
  quotient by `sin β` of their differences with the top mode to `2^62` times
  `divSinOfCosModes` of the stored modes.

## Relations

These are the twins of `NavierStokes.SpectralProfile.betaCoefSin`, `betaCoefDCos`,
`betaCoefDDSin`, `betaCoefQ`, `betaCoefCos`, `betaCoefDSinNeg` and their `_sub` lemmas
(`Profile/ResidualBetaCoefficients.lean`). `betaWord` and `betaModesOf` are used as they are.
`EigenResidual.Program` uses the coefficients. `divCosModes`, `divSinOfCosModes` and their
closed forms are staged (`CosineQuotientModes.lean`, `CosineTableQuotientModes.lean`). The
Python mirror is the method `beta` of
`EigenMirror` in `generate-eigen-residual.py`.

## What stays open

Nothing here. The bounds `natAbs (coefficient - bias) ≤ (2M+3)² 2^63` of the ten coefficients
are in `EigenResidual.BetaBounds`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile

variable (N M lit : ℕ)

/-- The common bias of the first-stage coefficients of the stored odd layout. -/
def betaBiasE : ℕ := 2 ^ 63 * (2 * M + 3) ^ 2

/-! ### The columns `l ≥ 1`, the swirl and the pressure -/

/-- Biased `2^62 sin ((2m+2) β_j)`. -/
def betaCoefSinE (j m : ℕ) : ℕ := betaBiasE M - 2 ^ 63 + betaWord N lit 1 (2 * m + 2) j

/-- Biased `2^62 (2m+2) cos ((2m+2) β_j)`. -/
def betaCoefDCosE (j m : ℕ) : ℕ :=
  betaBiasE M + (2 * m + 2) * betaWord N lit 0 (2 * m + 2) j - (2 * m + 2) * 2 ^ 63

/-- Biased `-2^62 (2m+2)^2 sin ((2m+2) β_j)`. -/
def betaCoefDDSinE (j m : ℕ) : ℕ :=
  betaBiasE M + (2 * m + 2) ^ 2 * 2 ^ 63 - (2 * m + 2) ^ 2 * betaWord N lit 1 (2 * m + 2) j

/-- The prefix sums `2 ∑_{i ≤ m} word_{2i+1}` of the cosine words at the node `j`, in slots of
80 bits. -/
def betaQuotientPrefixE (j : ℕ) : ℕ :=
  prefixPack 80 (M + 1) fun i ↦ Nat.mul 2 (betaWord N lit 0 (2 * i + 1) j)

/-- Biased `2^62 sin ((2m+2) β_j) / sin β_j = 2^62 · 2 ∑_{i ≤ m} cos ((2i+1) β_j)`. -/
def betaCoefQE (j m : ℕ) : ℕ :=
  betaBiasE M + slot 80 m (betaQuotientPrefixE N M lit j) - (2 * m + 2) * 2 ^ 63

/-- The prefix sums `2 ∑_{i ≤ t} word_{4i+1}` (`b = 0`) and `2 ∑_{i ≤ t} word_{4i+3}` (`b = 1`)
of the sine words at the node `j`, in slots of 80 bits: the two parity classes of the
frequencies `2i+1`. -/
def betaAlternatingPrefixE (b j : ℕ) : ℕ :=
  prefixPack 80 (M + 1) fun i ↦ Nat.mul 2 (betaWord N lit 1 (4 * i + 1 + 2 * b) j)

/-- Biased `2^62 sin ((2m+2) β_j) / cos β_j = 2^62 · 2 ∑_{i ≤ m} (-1)^(m-i) sin ((2i+1) β_j)`.
For `m = 2t` the positive terms are the frequencies `4i+1`, `i ≤ t`, and the negative ones
`4i+3`, `i < t`; for `m = 2t+1` it is the other way round, with `i ≤ t` in both. The offsets of
the words cancel for odd `m` and leave `2^64` for even `m`. -/
def betaCoefDE (j m : ℕ) : ℕ :=
  cond (Nat.beq (m % 2) 0)
    (betaBiasE M + slot 80 (m / 2) (betaAlternatingPrefixE N M lit 0 j) -
      (cond (Nat.beq m 0) 0 (slot 80 (m / 2 - 1) (betaAlternatingPrefixE N M lit 1 j)) + 2 ^ 64))
    (betaBiasE M + slot 80 (m / 2) (betaAlternatingPrefixE N M lit 1 j) -
      slot 80 (m / 2) (betaAlternatingPrefixE N M lit 0 j))

/-! ### Column 0 -/

/-- Biased `2^62 cos ((2m+1) β_j)`. -/
def betaCoefCosO (j m : ℕ) : ℕ := betaBiasE M - 2 ^ 63 + betaWord N lit 0 (2 * m + 1) j

/-- Biased `-2^62 (2m+1) sin ((2m+1) β_j)`. -/
def betaCoefDSinNegO (j m : ℕ) : ℕ :=
  betaBiasE M + (2 * m + 1) * 2 ^ 63 - (2 * m + 1) * betaWord N lit 1 (2 * m + 1) j

/-- Biased `-2^62 (2m+1)^2 cos ((2m+1) β_j)`. -/
def betaCoefDDCosNegO (j m : ℕ) : ℕ :=
  betaBiasE M + (2 * m + 1) ^ 2 * 2 ^ 63 - (2 * m + 1) ^ 2 * betaWord N lit 0 (2 * m + 1) j

/-- The prefix sums `2 ∑_{i ≤ t} word_{2i+2}` of the sine words at the node `j`, in slots of
80 bits. -/
def betaOriginPrefix (j : ℕ) : ℕ :=
  prefixPack 80 (M + 1) fun i ↦ Nat.mul 2 (betaWord N lit 1 (2 * i + 2) j)

/-- Biased `2^62 (cos ((2m+1) β_j) - cos ((2M+3) β_j)) / sin β_j
= 2^62 · 2 ∑_{m < i ≤ M+1} sin (2i β_j)`, for `m ≤ M`: the whole sum (slot `M`) minus the
prefix below `m` (slot `m - 1`), with `M + 1 - m` offsets of `2^64`. -/
def betaCoefQO (j m : ℕ) : ℕ :=
  betaBiasE M + slot 80 M (betaOriginPrefix N M lit j) -
    (cond (Nat.beq m 0) 0 (slot 80 (m - 1) (betaOriginPrefix N M lit j)) + (M + 1 - m) * 2 ^ 64)

/-- The prefix sums of the cosine words of the frequencies `4i` (`b = 0`) and `4i+2` (`b = 1`)
at the node `j`, doubled except for the frequency `0`, in slots of 80 bits. -/
def betaAlternatingPrefixO (b j : ℕ) : ℕ :=
  prefixPack 80 (M + 1) fun i ↦
    cond (Nat.beq (4 * i + 2 * b) 0) (betaWord N lit 0 0 j)
      (Nat.mul 2 (betaWord N lit 0 (4 * i + 2 * b) j))

/-- Biased `2^62 cos ((2m+1) β_j) / cos β_j`, which is
`2^62 (-1)^m (1 + 2 ∑_{1 ≤ i ≤ m} (-1)^i cos (2i β_j))`.
For `m = 2t` the positive terms are the frequencies `4i`, `i ≤ t`, and the negative ones
`4i+2`, `i < t`; for `m = 2t+1` the positive ones are `4i+2`, `i ≤ t`, and the negative ones
`4i`, `i ≤ t`. The word of the frequency `0` has one offset and the others two, so the offsets
leave `2^63` in both cases. -/
def betaCoefDCO (j m : ℕ) : ℕ :=
  cond (Nat.beq (m % 2) 0)
    (betaBiasE M + slot 80 (m / 2) (betaAlternatingPrefixO N M lit 0 j) -
      (cond (Nat.beq m 0) 0 (slot 80 (m / 2 - 1) (betaAlternatingPrefixO N M lit 1 j)) + 2 ^ 63))
    (betaBiasE M + slot 80 (m / 2) (betaAlternatingPrefixO N M lit 1 j) -
      (slot 80 (m / 2) (betaAlternatingPrefixO N M lit 0 j) + 2 ^ 63))

variable {N M lit}

/-! ### Decoding of the coefficients without sums -/

/-- The bias dominates `x² 2^63` for every `x ≤ 2M + 3`. -/
private theorem sq_mul_le_betaBiasE {x : ℕ} (hx : x ≤ 2 * M + 3) :
    x ^ 2 * 2 ^ 63 ≤ betaBiasE M := by
  rw [betaBiasE, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 2)

/-- The bias dominates `x 2^63` for every `x ≤ 2M + 3`. -/
private theorem mul_le_betaBiasE {x : ℕ} (hx : x ≤ 2 * M + 3) : x * 2 ^ 63 ≤ betaBiasE M :=
  le_trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)) (sq_mul_le_betaBiasE hx)

/-- The bias is at least `2^63`. -/
private theorem two_pow_le_betaBiasE : 2 ^ 63 ≤ betaBiasE M :=
  le_trans (by simp) (mul_le_betaBiasE (x := 1) (by omega))

/-- Subtracting the bias decodes the sine coefficient of the later columns at the scale
`2^62`, for every `m` and node. -/
theorem betaCoefSinE_sub (m j : ℕ) :
    (betaCoefSinE N M lit j m : ℝ) - betaBiasE M = 2 ^ 62 * betaModesOf N lit j 1 (2 * m + 2) := by
  rw [betaCoefSinE, Nat.cast_add, Nat.cast_sub two_pow_le_betaBiasE, betaModesOf]
  push_cast [Fin.val_zero, Fin.val_one]
  ring

/-- Subtracting the bias decodes the cosine coefficient of column 0 at the scale `2^62`, for
every `m` and node. -/
theorem betaCoefCosO_sub (m j : ℕ) :
    (betaCoefCosO N M lit j m : ℝ) - betaBiasE M = 2 ^ 62 * betaModesOf N lit j 0 (2 * m + 1) := by
  rw [betaCoefCosO, Nat.cast_add, Nat.cast_sub two_pow_le_betaBiasE, betaModesOf]
  push_cast [Fin.val_zero, Fin.val_one]
  ring

/-- For `m ≤ M`, subtracting the bias gives the derivative of the sine mode of the later
columns at the scale `2^62`. -/
theorem betaCoefDCosE_sub {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    (betaCoefDCosE N M lit j m : ℝ) - betaBiasE M =
      2 ^ 62 * derivModes (betaModesOf N lit j) 1 (2 * m + 2) := by
  have h1 := mul_le_betaBiasE (M := M) (x := 2 * m + 2) (by omega)
  rw [betaCoefDCosE, Nat.cast_sub (by nlinarith), derivModes_one, betaModesOf]
  push_cast [Fin.val_zero, Fin.val_one]
  ring

/-- For `m ≤ M`, subtracting the bias gives the derivative of the cosine mode of column 0 at
the scale `2^62`, with its negative sign. -/
theorem betaCoefDSinNegO_sub {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    (betaCoefDSinNegO N M lit j m : ℝ) - betaBiasE M =
      2 ^ 62 * derivModes (betaModesOf N lit j) 0 (2 * m + 1) := by
  have h1 := mul_le_betaBiasE (M := M) (x := 2 * m + 1) (by omega)
  have hw := betaWord_lt (N := N) (lit := lit) 1 (2 * m + 1) j
  rw [betaCoefDSinNegO, Nat.cast_sub (by nlinarith), derivModes_zero, betaModesOf]
  push_cast [Fin.val_zero, Fin.val_one]
  ring

/-- For `m ≤ M`, subtracting the bias gives the second derivative of the sine mode of the
later columns at the scale `2^62`. -/
theorem betaCoefDDSinE_sub {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    (betaCoefDDSinE N M lit j m : ℝ) - betaBiasE M =
      2 ^ 62 * derivModes (derivModes (betaModesOf N lit j)) 1 (2 * m + 2) := by
  have h1 := sq_mul_le_betaBiasE (M := M) (x := 2 * m + 2) (by omega)
  have hw := betaWord_lt (N := N) (lit := lit) 1 (2 * m + 2) j
  rw [betaCoefDDSinE, Nat.cast_sub (by nlinarith), derivModes_one, derivModes_zero, betaModesOf]
  push_cast [Fin.val_zero, Fin.val_one]
  ring

/-- For `m ≤ M`, subtracting the bias gives the second derivative of the cosine mode of
column 0 at the scale `2^62`. -/
theorem betaCoefDDCosNegO_sub {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    (betaCoefDDCosNegO N M lit j m : ℝ) - betaBiasE M =
      2 ^ 62 * derivModes (derivModes (betaModesOf N lit j)) 0 (2 * m + 1) := by
  have h1 := sq_mul_le_betaBiasE (M := M) (x := 2 * m + 1) (by omega)
  have hw := betaWord_lt (N := N) (lit := lit) 0 (2 * m + 1) j
  rw [betaCoefDDCosNegO, Nat.cast_sub (by nlinarith), derivModes_zero, derivModes_one,
    betaModesOf]
  push_cast [Fin.val_zero, Fin.val_one]
  ring

/-! ### Decoding of the coefficients with sums -/

/-- The prefix sums of at most `2^14` doubled words fit a slot of 80 bits. -/
private theorem sum_doubled_lt {f : ℕ → ℕ} (hf : ∀ i, f i ≤ 2 * 2 ^ 64) {i : ℕ}
    (hi : i + 1 ≤ 2 ^ 14) : ∑ k ∈ range (i + 1), f k < 2 ^ 80 :=
  calc ∑ k ∈ range (i + 1), f k ≤ ∑ _k ∈ range (i + 1), 2 * 2 ^ 64 := sum_le_sum fun k _ ↦ hf k
    _ = (i + 1) * (2 * 2 ^ 64) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ 2 ^ 14 * (2 * 2 ^ 64) := Nat.mul_le_mul_right _ hi
    _ < 2 ^ 80 := by norm_num

/-- A sum of `t` numbers that are at most two words is at most `t` times two words. -/
private theorem sum_doubled_le {f : ℕ → ℕ} (hf : ∀ i, f i ≤ 2 * 2 ^ 64) (t : ℕ) :
    ∑ i ∈ range t, f i ≤ t * (2 * 2 ^ 64) :=
  calc ∑ i ∈ range t, f i ≤ ∑ _i ∈ range t, 2 * 2 ^ 64 := sum_le_sum fun i _ ↦ hf i
    _ = t * (2 * 2 ^ 64) := by rw [sum_const, card_range, smul_eq_mul]

/-- **The quotient by the sine of the modes of the later columns.** For `M < 2^14` and
`m ≤ M`, subtracting the bias from `betaCoefQE` gives `2^62` times the stored form of
`sin ((2m+2) β_j) / sin β_j = 2 ∑_{i ≤ m} cos ((2i+1) β_j)`, at every node. -/
theorem betaCoefQE_sub (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    (betaCoefQE N M lit j m : ℝ) - betaBiasE M =
      2 ^ 62 * divSinModes (betaModesOf N lit j) 1 (2 * m + 2) := by
  set f : ℕ → ℕ := fun i ↦ Nat.mul 2 (betaWord N lit 0 (2 * i + 1) j)
  have hf : ∀ i, f i ≤ 2 * 2 ^ 64 := fun i ↦ Nat.mul_le_mul_left _ (betaWord_lt _ _ _).le
  have hslot : slot 80 m (betaQuotientPrefixE N M lit j) = ∑ k ∈ range (m + 1), f k :=
    slot_prefixPack (fun i hi ↦ sum_doubled_lt hf (by omega)) (by omega)
  have hfk : ∀ k, f k = 2 * betaWord N lit 0 (2 * k + 1) j := fun k ↦ rfl
  have h1 := mul_le_betaBiasE (M := M) (x := 2 * m + 2) (by omega)
  rw [betaCoefQE, hslot, Nat.cast_sub (by nlinarith)]
  simp only [divSinModes, Fin.isValue, one_ne_zero, ↓reduceIte]
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, sum_range_trigQuotientWeight_even, Nat.cast_add,
    Nat.cast_sum, mul_sum]
  simp only [hfk, betaModesOf, Fin.val_zero]
  have e : ∀ s ∈ range (m + 1), (2 : ℝ) ^ 62 *
      (2 * (((betaWord N lit 0 (2 * s + 1) j : ℝ) - 2 ^ 63) / 2 ^ 62)) =
        ((2 * betaWord N lit 0 (2 * s + 1) j : ℕ) : ℝ) - 2 * 2 ^ 63 := fun s _ ↦ by
    push_cast
    ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- An alternating sum with an odd number of terms, by pairs: the last term has the sign `+`. -/
private theorem alternating_even (x : ℕ → ℝ) (t : ℕ) :
    ∑ s ∈ range (2 * t + 1), (-1 : ℝ) ^ (2 * t - s) * x s =
      x (2 * t) + ∑ i ∈ range t, (x (2 * i) - x (2 * i + 1)) := by
  rw [sum_range_succ, sum_range_two_mul, Nat.sub_self, pow_zero, one_mul, add_comm]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  rw [Even.neg_one_pow ⟨t - i, by omega⟩, Odd.neg_one_pow ⟨t - i - 1, by omega⟩]
  ring

/-- An alternating sum with an even number of terms, by pairs: the last term has the sign
`+`. -/
private theorem alternating_odd (x : ℕ → ℝ) (t : ℕ) :
    ∑ s ∈ range (2 * (t + 1)), (-1 : ℝ) ^ (2 * t + 1 - s) * x s =
      ∑ i ∈ range (t + 1), (x (2 * i + 1) - x (2 * i)) := by
  rw [sum_range_two_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  rw [Odd.neg_one_pow ⟨t - i, by omega⟩, Even.neg_one_pow ⟨t - i, by omega⟩]
  ring

/-- A slot of the alternating prefix sums of the later columns is a sum of doubled words, for
`M < 2^14` and `t ≤ M`. -/
private theorem slot_betaAlternatingPrefixE (hM : M < 2 ^ 14) (b j : ℕ) {t : ℕ} (ht : t ≤ M) :
    slot 80 t (betaAlternatingPrefixE N M lit b j) =
      ∑ i ∈ range (t + 1), 2 * betaWord N lit 1 (4 * i + 1 + 2 * b) j :=
  slot_prefixPack (f := fun i ↦ Nat.mul 2 (betaWord N lit 1 (4 * i + 1 + 2 * b) j))
    (fun i hi ↦ sum_doubled_lt (fun k ↦ Nat.mul_le_mul_left _ (betaWord_lt _ _ _).le)
      (by omega)) (by omega)

/-- **The quotient by the cosine of the modes of the later columns.** For `M < 2^14` and
`m ≤ M`, subtracting the bias from `betaCoefDE` gives `2^62` times the stored form of
`sin ((2m+2) β_j) / cos β_j = 2 ∑_{i ≤ m} (-1)^(m-i) sin ((2i+1) β_j)`, at every node. -/
theorem betaCoefDE_sub (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    (betaCoefDE N M lit j m : ℝ) - betaBiasE M =
      2 ^ 62 * divCosModes (betaModesOf N lit j) 1 (2 * m + 2) := by
  have hbias := mul_le_betaBiasE (M := M) (x := 2 * M + 2) (by omega)
  have hle : ∀ b t, ∑ i ∈ range t, 2 * betaWord N lit 1 (4 * i + 1 + 2 * b) j ≤
      t * (2 * 2 ^ 64) := fun b t ↦
    sum_doubled_le (fun i ↦ Nat.mul_le_mul_left _ (betaWord_lt _ _ _).le) t
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, divCosModes_even, mul_sum]
  have hx : ∀ s ∈ range (m + 1), (2 : ℝ) ^ 62 *
      (2 * (-1) ^ (m + 1 - 1 - s) * betaModesOf N lit j 1 (2 * s + 1)) =
        (-1) ^ (m - s) * (2 * (betaWord N lit 1 (2 * s + 1) j : ℝ) - 2 ^ 64) := fun s _ ↦ by
    rw [betaModesOf, Nat.add_sub_cancel]
    simp only [Fin.val_one]
    ring
  rw [sum_congr rfl hx]
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
  · -- `m = 2t`: the positive frequencies are `4i+1`, `i ≤ t`, the negative ones `4i+3`, `i < t`
    have hQ : (cond (Nat.beq (2 * t) 0) 0
        (slot 80 (2 * t / 2 - 1) (betaAlternatingPrefixE N M lit 1 j)) : ℕ) =
        ∑ i ∈ range t, 2 * betaWord N lit 1 (4 * i + 1 + 2 * 1) j := by
      cases t with
      | zero => rfl
      | succ t =>
        have h0 : Nat.beq (2 * (t + 1)) 0 = false := rfl
        rw [h0, Bool.cond_false, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
          Nat.add_sub_cancel, slot_betaAlternatingPrefixE hM 1 j (by omega)]
    have hm2 : Nat.beq (2 * t % 2) 0 = true := by
      rw [Nat.mul_mod_right]
      rfl
    rw [betaCoefDE, hm2, Bool.cond_true, hQ, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
      slot_betaAlternatingPrefixE hM 0 j (by omega), alternating_even,
      Nat.cast_sub (by have := hle 1 t; omega)]
    push_cast
    rw [sum_range_succ]
    simp only [add_zero, sum_sub_distrib,
      show ∀ i, 2 * (2 * i) + 1 = 4 * i + 1 from fun i ↦ by ring,
      show ∀ i, 2 * (2 * i + 1) + 1 = 4 * i + 1 + 2 from fun i ↦ by ring]
    simp only [sum_const, card_range, nsmul_eq_mul]
    ring
  · -- `m = 2t+1`: the positive frequencies are `4i+3`, the negative ones `4i+1`, `i ≤ t`
    have hm2 : Nat.beq ((2 * t + 1) % 2) 0 = false := by
      rw [Nat.mul_add_mod, Nat.one_mod]
      rfl
    have hdiv : (2 * t + 1) / 2 = t := by omega
    rw [betaCoefDE, hm2, Bool.cond_false, hdiv, slot_betaAlternatingPrefixE hM 1 j (by omega),
      slot_betaAlternatingPrefixE hM 0 j (by omega),
      show 2 * t + 1 + 1 = 2 * (t + 1) by ring, alternating_odd,
      Nat.cast_sub (by have := hle 0 (t + 1); omega)]
    push_cast
    simp only [add_zero, sum_sub_distrib,
      show ∀ i, 2 * (2 * i) + 1 = 4 * i + 1 from fun i ↦ by ring,
      show ∀ i, 2 * (2 * i + 1) + 1 = 4 * i + 1 + 2 from fun i ↦ by ring]
    ring

/-- A term of the alternating prefix sums of column 0 is at most two words. -/
private theorem prefixO_le (b j i : ℕ) :
    cond (Nat.beq (4 * i + 2 * b) 0) (betaWord N lit 0 0 j)
      (2 * betaWord N lit 0 (4 * i + 2 * b) j) ≤ 2 * 2 ^ 64 := by
  cases Nat.beq (4 * i + 2 * b) 0
  · exact Nat.mul_le_mul_left _ (betaWord_lt _ _ _).le
  · exact le_trans (betaWord_lt _ _ _).le (by omega)

/-- A slot of the alternating prefix sums of column 0 is a sum of words, doubled except for the
frequency `0`, for `M < 2^14` and `t ≤ M`. -/
private theorem slot_betaAlternatingPrefixO (hM : M < 2 ^ 14) (b j : ℕ) {t : ℕ} (ht : t ≤ M) :
    slot 80 t (betaAlternatingPrefixO N M lit b j) =
      ∑ i ∈ range (t + 1), cond (Nat.beq (4 * i + 2 * b) 0) (betaWord N lit 0 0 j)
        (2 * betaWord N lit 0 (4 * i + 2 * b) j) :=
  slot_prefixPack (f := fun i ↦ cond (Nat.beq (4 * i + 2 * b) 0) (betaWord N lit 0 0 j)
      (Nat.mul 2 (betaWord N lit 0 (4 * i + 2 * b) j)))
    (fun i hi ↦ sum_doubled_lt (prefixO_le b j) (by omega)) (by omega)

/-- The prefix sum of the frequencies `4i` as a real number: the word of the frequency `0` and
twice the words of the frequencies `4i + 4`. -/
private theorem cast_sum_prefixO_zero (j t : ℕ) :
    ((∑ i ∈ range (t + 1), cond (Nat.beq (4 * i + 2 * 0) 0) (betaWord N lit 0 0 j)
        (2 * betaWord N lit 0 (4 * i + 2 * 0) j) : ℕ) : ℝ) =
      betaWord N lit 0 0 j + ∑ i ∈ range t, 2 * (betaWord N lit 0 (4 * i + 4) j : ℝ) := by
  rw [sum_range_succ', Nat.cast_add, Nat.cast_sum, add_comm]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have h : Nat.beq (4 * (i + 1) + 2 * 0) 0 = false := rfl
  rw [h, Bool.cond_false, show 4 * (i + 1) + 2 * 0 = 4 * i + 4 by ring]
  push_cast
  rfl

/-- The prefix sum of the frequencies `4i + 2` as a real number: twice the words. -/
private theorem cast_sum_prefixO_one (j t : ℕ) :
    ((∑ i ∈ range t, cond (Nat.beq (4 * i + 2 * 1) 0) (betaWord N lit 0 0 j)
        (2 * betaWord N lit 0 (4 * i + 2 * 1) j) : ℕ) : ℝ) =
      ∑ i ∈ range t, 2 * (betaWord N lit 0 (4 * i + 2) j : ℝ) := by
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have h : Nat.beq (4 * i + 2 * 1) 0 = false := rfl
  rw [h, Bool.cond_false]
  push_cast
  rfl

/-- **The quotient by the cosine of the modes of column 0.** For `M < 2^14` and `m ≤ M`,
subtracting the bias from `betaCoefDCO` gives `2^62` times the stored form of
`cos ((2m+1) β_j) / cos β_j = (-1)^m (1 + 2 ∑_{1 ≤ i ≤ m} (-1)^i cos (2i β_j))`, at every
node. -/
theorem betaCoefDCO_sub (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    (betaCoefDCO N M lit j m : ℝ) - betaBiasE M =
      2 ^ 62 * divCosModes (betaModesOf N lit j) 0 (2 * m + 1) := by
  have hbias := mul_le_betaBiasE (M := M) (x := 2 * M + 3) le_rfl
  rw [divCosModes_odd, mul_add, mul_sum]
  have h0 : (2 : ℝ) ^ 62 * ((-1) ^ m * betaModesOf N lit j 0 0) =
      (-1) ^ m * ((betaWord N lit 0 0 j : ℝ) - 2 ^ 63) := by
    rw [betaModesOf]
    simp only [Fin.val_zero]
    ring
  have hx : ∀ s ∈ range m, (2 : ℝ) ^ 62 *
      (2 * (-1) ^ (m - 1 - s) * betaModesOf N lit j 0 (2 * s + 2)) =
        (-1) ^ (m - 1 - s) * (2 * (betaWord N lit 0 (2 * s + 2) j : ℝ) - 2 ^ 64) := fun s _ ↦ by
    rw [betaModesOf]
    simp only [Fin.val_zero]
    ring
  rw [h0, sum_congr rfl hx]
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
  · -- `m = 2t`: the positive frequencies are `4i`, `i ≤ t`, the negative ones `4i+2`, `i < t`
    have hQ : (cond (Nat.beq (2 * t) 0) 0
        (slot 80 (2 * t / 2 - 1) (betaAlternatingPrefixO N M lit 1 j)) : ℕ) =
        ∑ i ∈ range t, cond (Nat.beq (4 * i + 2 * 1) 0) (betaWord N lit 0 0 j)
          (2 * betaWord N lit 0 (4 * i + 2 * 1) j) := by
      cases t with
      | zero => rfl
      | succ t =>
        have h0 : Nat.beq (2 * (t + 1)) 0 = false := rfl
        rw [h0, Bool.cond_false, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
          Nat.add_sub_cancel, slot_betaAlternatingPrefixO hM 1 j (by omega)]
    have hm2 : Nat.beq (2 * t % 2) 0 = true := by
      rw [Nat.mul_mod_right]
      rfl
    rw [betaCoefDCO, hm2, Bool.cond_true, hQ, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
      slot_betaAlternatingPrefixO hM 0 j (by omega),
      Nat.cast_sub (by
        have := sum_doubled_le (prefixO_le (N := N) (lit := lit) 1 j) t
        omega),
      Nat.cast_add, Nat.cast_add, cast_sum_prefixO_zero, cast_sum_prefixO_one,
      Even.neg_one_pow ⟨t, by ring⟩, one_mul]
    cases t with
    | zero =>
      simp only [Nat.mul_zero, sum_range_zero]
      push_cast
      ring
    | succ t =>
      rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega, alternating_odd]
      simp only [sum_sub_distrib,
        show ∀ i, 2 * (2 * i + 1) + 2 = 4 * i + 4 from fun i ↦ by ring,
        show ∀ i, 2 * (2 * i) + 2 = 4 * i + 2 from fun i ↦ by ring]
      push_cast
      ring
  · -- `m = 2t+1`: the positive frequencies are `4i+2`, the negative ones `4i`, `i ≤ t`
    have hm2 : Nat.beq ((2 * t + 1) % 2) 0 = false := by
      rw [Nat.mul_add_mod, Nat.one_mod]
      rfl
    have hdiv : (2 * t + 1) / 2 = t := by omega
    rw [betaCoefDCO, hm2, Bool.cond_false, hdiv, slot_betaAlternatingPrefixO hM 1 j (by omega),
      slot_betaAlternatingPrefixO hM 0 j (by omega),
      Nat.cast_sub (by
        have := sum_doubled_le (prefixO_le (N := N) (lit := lit) 0 j) (t + 1)
        omega),
      Nat.cast_add, Nat.cast_add, cast_sum_prefixO_zero, cast_sum_prefixO_one,
      Odd.neg_one_pow ⟨t, rfl⟩, show 2 * t + 1 - 1 = 2 * t by omega, alternating_even,
      sum_range_succ]
    simp only [sum_sub_distrib,
      show ∀ i, 2 * (2 * i + 1) + 2 = 4 * i + 4 from fun i ↦ by ring,
      show ∀ i, 2 * (2 * i) + 2 = 4 * i + 2 from fun i ↦ by ring]
    push_cast
    ring

/-- A sum of the terms `h i - c` over the indices `m ≤ i < n` is a difference of two prefix
sums minus `n - m` times `c`, for `m ≤ n`. -/
private theorem sum_range_ite_le (h : ℕ → ℝ) (c : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ range n, (if m ≤ i then h i - c else 0) =
      ∑ i ∈ range n, h i - ∑ i ∈ range m, h i - ((n - m : ℕ) : ℝ) * c := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [sum_eq_zero fun i hi ↦ ite_eq_right (by have := mem_range.mp hi; omega), Nat.sub_self]
    simp
  | succ n hmn ih =>
    rw [sum_range_succ, ih, sum_range_succ, ite_eq_left hmn, Nat.sub_add_comm hmn]
    push_cast
    ring

/-- **The quotient by the sine of the modes of column 0.** For `M < 2^14` and `m ≤ M`,
subtracting the bias from `betaCoefQO` gives `2^62` times the stored form of
`(cos ((2m+1) β_j) - cos ((2M+3) β_j)) / sin β_j = 2 ∑_{m < i ≤ M+1} sin (2i β_j)`, at every
node: the modes of `TrigPoly2.divSinβOfCos` for a table of degree `2M + 3`. -/
theorem betaCoefQO_sub (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    (betaCoefQO N M lit j m : ℝ) - betaBiasE M =
      2 ^ 62 * divSinOfCosModes (2 * (M + 1) + 1) (betaModesOf N lit j) 0 (2 * m + 1) := by
  have hslot : ∀ t ≤ M, slot 80 t (betaOriginPrefix N M lit j) =
      ∑ i ∈ range (t + 1), 2 * betaWord N lit 1 (2 * i + 2) j := fun t ht ↦
    slot_prefixPack (f := fun i ↦ Nat.mul 2 (betaWord N lit 1 (2 * i + 2) j))
      (fun i hi ↦ sum_doubled_lt (fun k ↦ Nat.mul_le_mul_left _ (betaWord_lt _ _ _).le)
        (by omega)) (by omega)
  have hV : (cond (Nat.beq m 0) 0 (slot 80 (m - 1) (betaOriginPrefix N M lit j)) : ℕ) =
      ∑ i ∈ range m, 2 * betaWord N lit 1 (2 * i + 2) j := by
    cases m with
    | zero => rfl
    | succ m =>
      have h0 : Nat.beq (m + 1) 0 = false := rfl
      rw [h0, Bool.cond_false, Nat.add_sub_cancel, hslot m (by omega)]
  have hVU : ∑ i ∈ range m, 2 * betaWord N lit 1 (2 * i + 2) j ≤
      ∑ i ∈ range (M + 1), 2 * betaWord N lit 1 (2 * i + 2) j :=
    sum_le_sum_of_subset (range_subset_range.mpr (by omega))
  have hbias := mul_le_betaBiasE (M := M) (x := 2 * M + 2) (by omega)
  have hoff : (M + 1 - m) * 2 ^ 64 ≤ (2 * M + 2) * 2 ^ 63 :=
    calc (M + 1 - m) * 2 ^ 64 ≤ (M + 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = (2 * M + 2) * 2 ^ 63 := by ring
  have hsub : ∑ i ∈ range m, 2 * betaWord N lit 1 (2 * i + 2) j + (M + 1 - m) * 2 ^ 64 ≤
      betaBiasE M + ∑ i ∈ range (M + 1), 2 * betaWord N lit 1 (2 * i + 2) j := by
    rw [Nat.add_comm (betaBiasE M)]
    exact Nat.add_le_add hVU (hoff.trans hbias)
  have hlast : (if m < 0 then 2 * betaModesOf N lit j 1 (2 * 0) else 0 : ℝ) = 0 :=
    ite_eq_right (Nat.not_lt_zero m)
  have hterm : ∀ i ∈ range (M + 1), (2 : ℝ) ^ 62 *
      (if m < i + 1 then 2 * betaModesOf N lit j 1 (2 * (i + 1)) else 0) =
        if m ≤ i then 2 * (betaWord N lit 1 (2 * i + 2) j : ℝ) - 2 ^ 64 else 0 := fun i _ ↦ by
    by_cases h : m ≤ i
    · rw [ite_eq_left (Nat.lt_succ_of_le h), ite_eq_left h, betaModesOf,
        show 2 * (i + 1) = 2 * i + 2 by ring]
      simp only [Fin.val_one]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right h, mul_zero]
  rw [betaCoefQO, hV, hslot M le_rfl, Nat.cast_sub hsub, Nat.cast_add, Nat.cast_add,
    Nat.cast_sum, Nat.cast_sum, divSinOfCosModes_odd,
    sum_range_succ' (fun s ↦ if m < s then 2 * betaModesOf N lit j 1 (2 * s) else 0), hlast,
    add_zero, mul_sum, sum_congr rfl hterm, sum_range_ite_le _ _ (by omega : m ≤ M + 1)]
  push_cast
  ring

end NavierStokes.Nonuniqueness.Exact.EigenResidual
