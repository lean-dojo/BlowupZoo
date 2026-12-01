/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowPairing

/-!
# Parity and symmetry of the forcing rows of the program

## Motivation

The moment form of two forcing rows is the node sum of the product of their cosine series only
for rows of one parity, the second symmetric (`LaurentKernel.abs_forcingEntryVal_sub_le`). The
forcing rows are rounded sums of rounded products of the parts of an even and an odd field. Do
they have one parity and are they symmetric, when the parts are?

## The idea

The convolution of two rows with entries on one parity each has its entries on the sum of the
parities, and the convolution of two symmetric rows is symmetric on the doubled window.
Rounding an entry to the nearest integer keeps zero and commutes with the reflection of the
index. Moving a row up by two slots and `4 sin² θ` keep parity and symmetry on the larger
window, and `2 cos θ` followed by one slot changes the parity. So each of the three rows of a
transport has one parity, fixed by the parities of the fourteen products, and is symmetric.
The parts of an even field have the parities `0, 1, -, 0, 1, 0, 1, 0, 1, 0` and those of an odd
field the opposite ones; for both orders of the two fields the rows `0` and `2` have odd and the
row `1` even indices.

## Main results

All for every window `T`, all shifts `≥ 1`, all words and all integer parts with the stated
parities and symmetry (scope: all).

* `zConv_parity`, `prodVal_parity`, `zConv_symm`, `prodVal_symm`: products of two rows.
* `shiftRow_one_cosVal_parity`, `cosVal_symm`, `shiftRow_one_cosVal_symm`: `2 cos θ` and one slot.
* `TransportParities`, `transportVal_parity`, `transportVal_symm`: the rows of a transport.
* `forcingVal_parity`, `forcingVal_symm`: the forcing rows have the parity `(k + 1) % 2` and are
  symmetric on the window `2T + 2`.

## Relations

`shiftRow_parity`, `sinSqVal_parity`, `shiftRow_symm`, `sinSqVal_symm`
(`Exact/Transport/RowPairing.lean`); `cast_zConv`, `prodVal_eq_zero_of_le`
(`Exact/Transport/RowSeries.lean`); `isLaurentSymm_laurentConv`
(`Profile/FiniteRank/Laurent/Product.lean`); `Ball.zShift_zero`; `cosVal_eq_zero`,
`transportVal`, `forcingVal` (`Exact/Transport/RowSpec.lean`). The two results are the fields
`parity` and `symm` of `ForcingRowParts` (`Exact/Transport/RowSound.lean`). The two instances of
`TransportParities` for level 8's `partParity` and the parity of the odd class are in
`ExactCert/ForcingGram/RowBound.lean`.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball (shiftRow)

/-! ### Products of two rows -/

/-- A nonzero entry of the convolution of two rows with entries on the parities `r`, `r'` has
an index of the parity `r + r'`. -/
theorem zConv_parity {n r r' : ℕ} {c d : ℕ → ℤ} (hc : ∀ i < n, c i ≠ 0 → i % 2 = r)
    (hd : ∀ j < n, d j ≠ 0 → j % 2 = r') {q : ℕ} (h : zConv n n c d q ≠ 0) :
    q % 2 = (r + r') % 2 := by
  unfold zConv at h
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j, hj, hne'⟩ := exists_ne_zero_of_sum_ne_zero hne
  rw [mem_range] at hi hj
  by_cases hq : i + j = q
  · rw [ite_eq_left hq] at hne'
    have h1 := hc i hi (left_ne_zero_of_mul hne')
    have h2 := hd j hj (right_ne_zero_of_mul hne')
    omega
  · exact absurd (ite_eq_right hq) hne'

/-- A nonzero entry of the rounded product of two rows with entries on the parities `r`, `r'`
has an index of the parity `r + r'`. -/
theorem prodVal_parity {n s r r' : ℕ} (hs : 1 ≤ s) {c d : ℕ → ℤ}
    (hc : ∀ i < n, c i ≠ 0 → i % 2 = r) (hd : ∀ j < n, d j ≠ 0 → j % 2 = r') {q : ℕ}
    (h : prodVal n s c d q ≠ 0) : q % 2 = (r + r') % 2 := by
  refine zConv_parity hc hd fun h0 ↦ h ?_
  change zShift s (zConv n n c d q) = 0
  rw [h0, Ball.zShift_zero hs]

/-- The convolution of two symmetric rows of `2T + 1` slots is symmetric on the window `2T`. -/
theorem zConv_symm (T : ℕ) {c d : ℕ → ℤ} (hc : ∀ i < 2 * T + 1, c (2 * T - i) = c i)
    (hd : ∀ i < 2 * T + 1, d (2 * T - i) = d i) {q : ℕ} (hq : q < 2 * (2 * T) + 1) :
    zConv (2 * T + 1) (2 * T + 1) c d (2 * (2 * T) - q) =
      zConv (2 * T + 1) (2 * T + 1) c d q := by
  have hc' : IsLaurentSymm T (fun i ↦ (c i : ℝ)) := fun i hi ↦ by
    change (c (2 * T - i) : ℝ) = (c i : ℝ)
    rw [hc i hi]
  have hd' : IsLaurentSymm T (fun i ↦ (d i : ℝ)) := fun i hi ↦ by
    change (d (2 * T - i) : ℝ) = (d i : ℝ)
    rw [hd i hi]
  have h := isLaurentSymm_laurentConv hc' hd' q hq
  rw [← cast_zConv, ← cast_zConv] at h
  exact_mod_cast h

/-- The rounded product of two symmetric rows of `2T + 1` slots is symmetric on the window
`2T`. -/
theorem prodVal_symm (s T : ℕ) {c d : ℕ → ℤ} (hc : ∀ i < 2 * T + 1, c (2 * T - i) = c i)
    (hd : ∀ i < 2 * T + 1, d (2 * T - i) = d i) {q : ℕ} (hq : q < 2 * (2 * T) + 1) :
    prodVal (2 * T + 1) s c d (2 * (2 * T) - q) = prodVal (2 * T + 1) s c d q := by
  change zShift s (zConv (2 * T + 1) (2 * T + 1) c d (2 * (2 * T) - q)) =
    zShift s (zConv (2 * T + 1) (2 * T + 1) c d q)
  rw [zConv_symm T hc hd hq]

/-! ### `2 cos θ` and one slot -/

/-- `2 cos θ` times a row, moved up by one slot, has its nonzero entries on the other
parity. -/
theorem shiftRow_one_cosVal_parity {r : ℕ} {c : ℕ → ℤ} (hc : ∀ i, c i ≠ 0 → i % 2 = r) {q : ℕ}
    (h : shiftRow 1 (cosVal c) q ≠ 0) : q % 2 = (r + 1) % 2 := by
  obtain ⟨h1, h2⟩ := shiftRow_ne_zero h
  have h3 : (q - 1) % 2 = r := by
    by_contra hq
    have a : c (q - 1) = 0 := Classical.byContradiction fun hne ↦ hq (hc _ hne)
    have b : shiftRow 2 c (q - 1) = 0 :=
      Classical.byContradiction fun hne ↦ hq (shiftRow_parity hc (by norm_num) hne)
    refine h2 ?_
    change c (q - 1) + shiftRow 2 c (q - 1) = 0
    rw [a, b, add_zero]
  omega

/-- **`2 cos θ` times a symmetric row is symmetric on the window `N + 1`**, for a row without
entries from the slot `2N + 1` on. -/
theorem cosVal_symm {N : ℕ} {c : ℕ → ℤ} (hsym : ∀ i < 2 * N + 1, c (2 * N - i) = c i)
    (hsupp : ∀ q, 2 * N + 1 ≤ q → c q = 0) {q : ℕ} (hq : q < 2 * (N + 1) + 1) :
    cosVal c (2 * (N + 1) - q) = cosVal c q := by
  have h02 : c (2 * (N + 1) - q) = shiftRow 2 c q := by
    change _ = if 2 ≤ q then c (q - 2) else 0
    by_cases h : 2 ≤ q
    · rw [ite_eq_left h, show 2 * (N + 1) - q = 2 * N - (q - 2) by omega,
        hsym (q - 2) (by omega)]
    · rw [ite_eq_right h, hsupp (2 * (N + 1) - q) (by omega)]
  have h20 : shiftRow 2 c (2 * (N + 1) - q) = c q := by
    change (if 2 ≤ 2 * (N + 1) - q then c (2 * (N + 1) - q - 2) else 0) = _
    by_cases h : q ≤ 2 * N
    · rw [ite_eq_left (show 2 ≤ 2 * (N + 1) - q by omega),
        show 2 * (N + 1) - q - 2 = 2 * N - q by omega, hsym q (by omega)]
    · rw [ite_eq_right (show ¬ 2 ≤ 2 * (N + 1) - q by omega), hsupp q (by omega)]
  change c (2 * (N + 1) - q) + shiftRow 2 c (2 * (N + 1) - q) = c q + shiftRow 2 c q
  rw [h02, h20]
  exact add_comm _ _

/-- `2 cos θ` times a symmetric row, moved up by one slot, is symmetric on the window
`N + 2`. -/
theorem shiftRow_one_cosVal_symm {N : ℕ} {c : ℕ → ℤ}
    (hsym : ∀ i < 2 * N + 1, c (2 * N - i) = c i) (hsupp : ∀ q, 2 * N + 1 ≤ q → c q = 0)
    {q : ℕ} (hq : q < 2 * (N + 2) + 1) :
    shiftRow 1 (cosVal c) (2 * (N + 2) - q) = shiftRow 1 (cosVal c) q :=
  shiftRow_symm 1 (N := N + 1) (fun _ hi ↦ cosVal_symm hsym hsupp hi)
    (fun _ hq' ↦ cosVal_eq_zero hsupp (by omega)) hq

/-! ### The rows of a transport -/

/-- The parities of the fourteen products of a transport, for the parities `πa` of the parts of
the transporting and `πb` of the transported field: the products of the rows `0` and `2` are
odd, those of the row `1` are even, except the two products that are multiplied by `cos θ`. -/
structure TransportParities (πa πb : ℕ → ℕ) : Prop where
  /-- The product of the parts `0` and `3`, row `0`. -/
  p03 : (πa 0 + πb 3) % 2 = 1
  /-- The product of the parts `0` and `0`, row `0`. -/
  p00 : (πa 0 + πb 0) % 2 = 1
  /-- The product of the parts `1` and `6`, row `0`. -/
  p16 : (πa 1 + πb 6) % 2 = 1
  /-- The product of the parts `1` and `1`, row `0`. -/
  p11 : (πa 1 + πb 1) % 2 = 1
  /-- The product of the parts `9` and `9`, rows `0` and `1`. -/
  p99 : (πa 9 + πb 9) % 2 = 1
  /-- The product of the parts `0` and `4`, row `1`. -/
  p04 : (πa 0 + πb 4) % 2 = 0
  /-- The product of the parts `0` and `1`, row `1`. -/
  p01 : (πa 0 + πb 1) % 2 = 0
  /-- The product of the parts `1` and `7`, row `1`. -/
  p17 : (πa 1 + πb 7) % 2 = 0
  /-- The product of the parts `1` and `0`, row `1`. -/
  p10 : (πa 1 + πb 0) % 2 = 0
  /-- The product of the parts `0` and `5`, row `2`. -/
  p05 : (πa 0 + πb 5) % 2 = 1
  /-- The product of the parts `0` and `9`, row `2`. -/
  p09 : (πa 0 + πb 9) % 2 = 1
  /-- The product of the parts `1` and `8`, row `2`. -/
  p18 : (πa 1 + πb 8) % 2 = 1
  /-- The product of the parts `9` and `0`, row `2`. -/
  p90 : (πa 9 + πb 0) % 2 = 1
  /-- The product of the parts `9` and `1`, row `2`. -/
  p91 : (πa 9 + πb 1) % 2 = 0

section Transport

variable {s T : ℕ} {ρa ρb cb : ℤ} {a b : ℕ → ℕ → ℤ} {πa πb : ℕ → ℕ}

/-- The first row of a transport has its nonzero entries on odd indices. -/
theorem transportVal_zero_parity (hs : 1 ≤ s)
    (ha : ∀ v < 10, ∀ i < 2 * T + 1, a v i ≠ 0 → i % 2 = πa v)
    (hb : ∀ v < 10, ∀ i < 2 * T + 1, b v i ≠ 0 → i % 2 = πb v) (hπ : TransportParities πa πb)
    {q : ℕ} (h : transportVal (2 * T + 1) s ρa ρb cb a b 0 q ≠ 0) : q % 2 = 1 := by
  have P03 : ∀ i, prodVal (2 * T + 1) s (a 0) (b 3) i ≠ 0 → i % 2 = 1 := fun i hi ↦
    (prodVal_parity hs (ha 0 (by norm_num)) (hb 3 (by norm_num)) hi).trans hπ.p03
  have P00 : ∀ i, prodVal (2 * T + 1) s (a 0) (b 0) i ≠ 0 → i % 2 = 1 := fun i hi ↦
    (prodVal_parity hs (ha 0 (by norm_num)) (hb 0 (by norm_num)) hi).trans hπ.p00
  have P16 : ∀ i, prodVal (2 * T + 1) s (a 1) (b 6) i ≠ 0 → i % 2 = 1 := fun i hi ↦
    (prodVal_parity hs (ha 1 (by norm_num)) (hb 6 (by norm_num)) hi).trans hπ.p16
  have P11 : ∀ i, prodVal (2 * T + 1) s (a 1) (b 1) i ≠ 0 → i % 2 = 1 := fun i hi ↦
    (prodVal_parity hs (ha 1 (by norm_num)) (hb 1 (by norm_num)) hi).trans hπ.p11
  have P99 : ∀ i, prodVal (2 * T + 1) s (a 9) (b 9) i ≠ 0 → i % 2 = 1 := fun i hi ↦
    (prodVal_parity hs (ha 9 (by norm_num)) (hb 9 (by norm_num)) hi).trans hπ.p99
  have PD : ∀ i, prodVal (2 * T + 1) s (a 1) (b 6) i - prodVal (2 * T + 1) s (a 1) (b 1) i -
      prodVal (2 * T + 1) s (a 9) (b 9) i ≠ 0 → i % 2 = 1 := by
    intro i hi
    by_contra hq
    have a1 : prodVal (2 * T + 1) s (a 1) (b 6) i = 0 :=
      Classical.byContradiction fun hne ↦ hq (P16 i hne)
    have a2 : prodVal (2 * T + 1) s (a 1) (b 1) i = 0 :=
      Classical.byContradiction fun hne ↦ hq (P11 i hne)
    have a3 : prodVal (2 * T + 1) s (a 9) (b 9) i = 0 :=
      Classical.byContradiction fun hne ↦ hq (P99 i hne)
    refine hi ?_
    rw [a1, a2, a3]
    norm_num
  by_contra hq
  have z1 : shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 3)) q = 0 :=
    Classical.byContradiction fun hne ↦ hq (shiftRow_parity P03 (by norm_num) hne)
  have z2 : shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 0)) q = 0 :=
    Classical.byContradiction fun hne ↦ hq (shiftRow_parity P00 (by norm_num) hne)
  have z3 : sinSqVal (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 6) i -
      prodVal (2 * T + 1) s (a 1) (b 1) i - prodVal (2 * T + 1) s (a 9) (b 9) i) q = 0 :=
    Classical.byContradiction fun hne ↦ hq (sinSqVal_parity PD hne)
  refine h ?_
  change 4 * ρa * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 3)) q -
    4 * ρb * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 0)) q +
    cb * sinSqVal (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 6) i -
      prodVal (2 * T + 1) s (a 1) (b 1) i - prodVal (2 * T + 1) s (a 9) (b 9) i) q = 0
  rw [z1, z2, z3]
  ring

/-- The second row of a transport has its nonzero entries on even indices. -/
theorem transportVal_one_parity (hs : 1 ≤ s)
    (ha : ∀ v < 10, ∀ i < 2 * T + 1, a v i ≠ 0 → i % 2 = πa v)
    (hb : ∀ v < 10, ∀ i < 2 * T + 1, b v i ≠ 0 → i % 2 = πb v) (hπ : TransportParities πa πb)
    {q : ℕ} (h : transportVal (2 * T + 1) s ρa ρb cb a b 1 q ≠ 0) : q % 2 = 0 := by
  have P04 : ∀ i, prodVal (2 * T + 1) s (a 0) (b 4) i ≠ 0 → i % 2 = 0 := fun i hi ↦
    (prodVal_parity hs (ha 0 (by norm_num)) (hb 4 (by norm_num)) hi).trans hπ.p04
  have P01 : ∀ i, prodVal (2 * T + 1) s (a 0) (b 1) i ≠ 0 → i % 2 = 0 := fun i hi ↦
    (prodVal_parity hs (ha 0 (by norm_num)) (hb 1 (by norm_num)) hi).trans hπ.p01
  have P17 : ∀ i, prodVal (2 * T + 1) s (a 1) (b 7) i ≠ 0 → i % 2 = 0 := fun i hi ↦
    (prodVal_parity hs (ha 1 (by norm_num)) (hb 7 (by norm_num)) hi).trans hπ.p17
  have P10 : ∀ i, prodVal (2 * T + 1) s (a 1) (b 0) i ≠ 0 → i % 2 = 0 := fun i hi ↦
    (prodVal_parity hs (ha 1 (by norm_num)) (hb 0 (by norm_num)) hi).trans hπ.p10
  have P99 : ∀ i, prodVal (2 * T + 1) s (a 9) (b 9) i ≠ 0 → i % 2 = 1 := fun i hi ↦
    (prodVal_parity hs (ha 9 (by norm_num)) (hb 9 (by norm_num)) hi).trans hπ.p99
  have PD : ∀ i, prodVal (2 * T + 1) s (a 1) (b 7) i + prodVal (2 * T + 1) s (a 1) (b 0) i ≠ 0 →
      i % 2 = 0 := by
    intro i hi
    by_contra hq
    have a1 : prodVal (2 * T + 1) s (a 1) (b 7) i = 0 :=
      Classical.byContradiction fun hne ↦ hq (P17 i hne)
    have a2 : prodVal (2 * T + 1) s (a 1) (b 0) i = 0 :=
      Classical.byContradiction fun hne ↦ hq (P10 i hne)
    refine hi ?_
    rw [a1, a2, add_zero]
  by_contra hq
  have z1 : shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 4)) q = 0 :=
    Classical.byContradiction fun hne ↦ hq (shiftRow_parity P04 (by norm_num) hne)
  have z2 : shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 1)) q = 0 :=
    Classical.byContradiction fun hne ↦ hq (shiftRow_parity P01 (by norm_num) hne)
  have z3 : shiftRow 2 (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 7) i +
      prodVal (2 * T + 1) s (a 1) (b 0) i) q = 0 :=
    Classical.byContradiction fun hne ↦ hq (shiftRow_parity PD (by norm_num) hne)
  have z4 : shiftRow 1 (cosVal (prodVal (2 * T + 1) s (a 9) (b 9))) q = 0 :=
    Classical.byContradiction fun hne ↦ hq (shiftRow_one_cosVal_parity P99 hne)
  refine h ?_
  change 4 * ρa * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 4)) q -
    4 * ρb * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 1)) q +
    4 * cb * shiftRow 2 (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 7) i +
      prodVal (2 * T + 1) s (a 1) (b 0) i) q -
    2 * cb * shiftRow 1 (cosVal (prodVal (2 * T + 1) s (a 9) (b 9))) q = 0
  rw [z1, z2, z3, z4]
  ring

/-- The third row of a transport has its nonzero entries on odd indices. -/
theorem transportVal_two_parity (hs : 1 ≤ s)
    (ha : ∀ v < 10, ∀ i < 2 * T + 1, a v i ≠ 0 → i % 2 = πa v)
    (hb : ∀ v < 10, ∀ i < 2 * T + 1, b v i ≠ 0 → i % 2 = πb v) (hπ : TransportParities πa πb)
    {q : ℕ} (h : transportVal (2 * T + 1) s ρa ρb cb a b 2 q ≠ 0) : q % 2 = 1 := by
  have P05 : ∀ i, prodVal (2 * T + 1) s (a 0) (b 5) i ≠ 0 → i % 2 = 1 := fun i hi ↦
    (prodVal_parity hs (ha 0 (by norm_num)) (hb 5 (by norm_num)) hi).trans hπ.p05
  have P09 : ∀ i, prodVal (2 * T + 1) s (a 0) (b 9) i ≠ 0 → i % 2 = 1 := fun i hi ↦
    (prodVal_parity hs (ha 0 (by norm_num)) (hb 9 (by norm_num)) hi).trans hπ.p09
  have P18 : ∀ i, prodVal (2 * T + 1) s (a 1) (b 8) i ≠ 0 → i % 2 = 1 := fun i hi ↦
    (prodVal_parity hs (ha 1 (by norm_num)) (hb 8 (by norm_num)) hi).trans hπ.p18
  have P90 : ∀ i, prodVal (2 * T + 1) s (a 9) (b 0) i ≠ 0 → i % 2 = 1 := fun i hi ↦
    (prodVal_parity hs (ha 9 (by norm_num)) (hb 0 (by norm_num)) hi).trans hπ.p90
  have P91 : ∀ i, prodVal (2 * T + 1) s (a 9) (b 1) i ≠ 0 → i % 2 = 0 := fun i hi ↦
    (prodVal_parity hs (ha 9 (by norm_num)) (hb 1 (by norm_num)) hi).trans hπ.p91
  have PD : ∀ i, prodVal (2 * T + 1) s (a 1) (b 8) i + prodVal (2 * T + 1) s (a 9) (b 0) i ≠ 0 →
      i % 2 = 1 := by
    intro i hi
    by_contra hq
    have a1 : prodVal (2 * T + 1) s (a 1) (b 8) i = 0 :=
      Classical.byContradiction fun hne ↦ hq (P18 i hne)
    have a2 : prodVal (2 * T + 1) s (a 9) (b 0) i = 0 :=
      Classical.byContradiction fun hne ↦ hq (P90 i hne)
    refine hi ?_
    rw [a1, a2, add_zero]
  by_contra hq
  have z1 : shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 5)) q = 0 :=
    Classical.byContradiction fun hne ↦ hq (shiftRow_parity P05 (by norm_num) hne)
  have z2 : shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 9)) q = 0 :=
    Classical.byContradiction fun hne ↦ hq (shiftRow_parity P09 (by norm_num) hne)
  have z3 : shiftRow 2 (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 8) i +
      prodVal (2 * T + 1) s (a 9) (b 0) i) q = 0 :=
    Classical.byContradiction fun hne ↦ hq (shiftRow_parity PD (by norm_num) hne)
  have z4 : shiftRow 1 (cosVal (prodVal (2 * T + 1) s (a 9) (b 1))) q = 0 :=
    Classical.byContradiction fun hne ↦ hq (shiftRow_one_cosVal_parity P91 hne)
  refine h ?_
  change 4 * ρa * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 5)) q -
    4 * ρb * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 9)) q +
    4 * cb * shiftRow 2 (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 8) i +
      prodVal (2 * T + 1) s (a 9) (b 0) i) q +
    2 * cb * shiftRow 1 (cosVal (prodVal (2 * T + 1) s (a 9) (b 1))) q = 0
  rw [z1, z2, z3, z4]
  ring

/-- **The parity of the rows of a transport**: the nonzero entries of the row `k` have indices
of the parity `(k + 1) % 2`, for parts with the parities `πa`, `πb` on their `2T + 1` slots. -/
theorem transportVal_parity (hs : 1 ≤ s)
    (ha : ∀ v < 10, ∀ i < 2 * T + 1, a v i ≠ 0 → i % 2 = πa v)
    (hb : ∀ v < 10, ∀ i < 2 * T + 1, b v i ≠ 0 → i % 2 = πb v) (hπ : TransportParities πa πb)
    {k : ℕ} (hk : k < 3) {q : ℕ} (h : transportVal (2 * T + 1) s ρa ρb cb a b k q ≠ 0) :
    q % 2 = (k + 1) % 2 := by
  interval_cases k
  · exact transportVal_zero_parity hs ha hb hπ h
  · exact transportVal_one_parity hs ha hb hπ h
  · exact transportVal_two_parity hs ha hb hπ h

/-- **The rows of a transport of symmetric parts are symmetric** on the window `2T + 2`. -/
theorem transportVal_symm (hs : 1 ≤ s)
    (ha : ∀ v < 10, ∀ i < 2 * T + 1, a v (2 * T - i) = a v i)
    (hb : ∀ v < 10, ∀ i < 2 * T + 1, b v (2 * T - i) = b v i) {k : ℕ} (hk : k < 3) {q : ℕ}
    (hq : q < 2 * (2 * T + 2) + 1) :
    transportVal (2 * T + 1) s ρa ρb cb a b k (2 * (2 * T + 2) - q) =
      transportVal (2 * T + 1) s ρa ρb cb a b k q := by
  have hS := prodVal_eq_zero_of_le hs T a b
  have Ps : ∀ v < 10, ∀ w < 10, ∀ i < 2 * (2 * T) + 1,
      prodVal (2 * T + 1) s (a v) (b w) (2 * (2 * T) - i) = prodVal (2 * T + 1) s (a v) (b w) i :=
    fun v hv w hw i hi ↦ prodVal_symm s T (ha v hv) (hb w hw) hi
  have U2 : ∀ v < 10, ∀ w < 10, shiftRow 2 (prodVal (2 * T + 1) s (a v) (b w))
      (2 * (2 * T + 2) - q) = shiftRow 2 (prodVal (2 * T + 1) s (a v) (b w)) q :=
    fun v hv w hw ↦ shiftRow_symm 2 (Ps v hv w hw) (hS v w) hq
  have n0 : (0 : ℕ) < 10 := by norm_num
  have n1 : (1 : ℕ) < 10 := by norm_num
  have n3 : (3 : ℕ) < 10 := by norm_num
  have n4 : (4 : ℕ) < 10 := by norm_num
  have n5 : (5 : ℕ) < 10 := by norm_num
  have n6 : (6 : ℕ) < 10 := by norm_num
  have n7 : (7 : ℕ) < 10 := by norm_num
  have n8 : (8 : ℕ) < 10 := by norm_num
  have n9 : (9 : ℕ) < 10 := by norm_num
  interval_cases k
  · have hD := sinSqVal_symm (N := 2 * T) (c := fun i ↦ prodVal (2 * T + 1) s (a 1) (b 6) i -
        prodVal (2 * T + 1) s (a 1) (b 1) i - prodVal (2 * T + 1) s (a 9) (b 9) i)
      (fun i hi ↦ by
        rw [Ps 1 n1 6 n6 i hi, Ps 1 n1 1 n1 i hi, Ps 9 n9 9 n9 i hi])
      (fun i hi ↦ by
        rw [hS 1 6 i hi, hS 1 1 i hi, hS 9 9 i hi]
        norm_num) hq
    change 4 * ρa * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 3)) (2 * (2 * T + 2) - q) -
      4 * ρb * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 0)) (2 * (2 * T + 2) - q) +
      cb * sinSqVal (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 6) i -
        prodVal (2 * T + 1) s (a 1) (b 1) i - prodVal (2 * T + 1) s (a 9) (b 9) i)
        (2 * (2 * T + 2) - q) =
      4 * ρa * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 3)) q -
        4 * ρb * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 0)) q +
        cb * sinSqVal (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 6) i -
          prodVal (2 * T + 1) s (a 1) (b 1) i - prodVal (2 * T + 1) s (a 9) (b 9) i) q
    rw [U2 0 n0 3 n3, U2 0 n0 0 n0, hD]
  · have hD := shiftRow_symm 2 (N := 2 * T) (c := fun i ↦ prodVal (2 * T + 1) s (a 1) (b 7) i +
        prodVal (2 * T + 1) s (a 1) (b 0) i)
      (fun i hi ↦ by
        rw [Ps 1 n1 7 n7 i hi, Ps 1 n1 0 n0 i hi])
      (fun i hi ↦ by
        rw [hS 1 7 i hi, hS 1 0 i hi, add_zero]) hq
    have hC := shiftRow_one_cosVal_symm (Ps 9 n9 9 n9) (hS 9 9) hq
    change 4 * ρa * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 4)) (2 * (2 * T + 2) - q) -
      4 * ρb * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 1)) (2 * (2 * T + 2) - q) +
      4 * cb * shiftRow 2 (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 7) i +
        prodVal (2 * T + 1) s (a 1) (b 0) i) (2 * (2 * T + 2) - q) -
      2 * cb * shiftRow 1 (cosVal (prodVal (2 * T + 1) s (a 9) (b 9))) (2 * (2 * T + 2) - q) =
      4 * ρa * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 4)) q -
        4 * ρb * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 1)) q +
        4 * cb * shiftRow 2 (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 7) i +
          prodVal (2 * T + 1) s (a 1) (b 0) i) q -
        2 * cb * shiftRow 1 (cosVal (prodVal (2 * T + 1) s (a 9) (b 9))) q
    rw [U2 0 n0 4 n4, U2 0 n0 1 n1, hD, hC]
  · have hD := shiftRow_symm 2 (N := 2 * T) (c := fun i ↦ prodVal (2 * T + 1) s (a 1) (b 8) i +
        prodVal (2 * T + 1) s (a 9) (b 0) i)
      (fun i hi ↦ by
        rw [Ps 1 n1 8 n8 i hi, Ps 9 n9 0 n0 i hi])
      (fun i hi ↦ by
        rw [hS 1 8 i hi, hS 9 0 i hi, add_zero]) hq
    have hC := shiftRow_one_cosVal_symm (Ps 9 n9 1 n1) (hS 9 1) hq
    change 4 * ρa * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 5)) (2 * (2 * T + 2) - q) -
      4 * ρb * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 9)) (2 * (2 * T + 2) - q) +
      4 * cb * shiftRow 2 (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 8) i +
        prodVal (2 * T + 1) s (a 9) (b 0) i) (2 * (2 * T + 2) - q) +
      2 * cb * shiftRow 1 (cosVal (prodVal (2 * T + 1) s (a 9) (b 1))) (2 * (2 * T + 2) - q) =
      4 * ρa * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 5)) q -
        4 * ρb * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 9)) q +
        4 * cb * shiftRow 2 (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 8) i +
          prodVal (2 * T + 1) s (a 9) (b 0) i) q +
        2 * cb * shiftRow 1 (cosVal (prodVal (2 * T + 1) s (a 9) (b 1))) q
    rw [U2 0 n0 5 n5, U2 0 n0 9 n9, hD, hC]

end Transport

/-! ### The forcing rows -/

section Forcing

variable {s₁ s₂ T : ℕ} {ρa ρb cb : ℤ} {φ e : ℕ → ℕ → ℤ} {πφ πe : ℕ → ℕ}

/-- **The parity of the forcing rows**: the nonzero entries of the forcing row `k` of two
fields have indices of the parity `(k + 1) % 2`, when the parts of the two fields have parities
that give this parity in both transports. -/
theorem forcingVal_parity (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hφ : ∀ v < 10, ∀ i < 2 * T + 1, φ v i ≠ 0 → i % 2 = πφ v)
    (he : ∀ v < 10, ∀ i < 2 * T + 1, e v i ≠ 0 → i % 2 = πe v)
    (hπ : TransportParities πφ πe) (hπ' : TransportParities πe πφ) {k : ℕ} (hk : k < 3)
    {q : ℕ} (h : forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb φ e k q ≠ 0) : q % 2 = (k + 1) % 2 := by
  by_contra hq
  have a1 : transportVal (2 * T + 1) s₁ ρa ρb cb φ e k q = 0 :=
    Classical.byContradiction fun hne ↦ hq (transportVal_parity hs₁ hφ he hπ hk hne)
  have a2 : transportVal (2 * T + 1) s₁ ρa ρb cb e φ k q = 0 :=
    Classical.byContradiction fun hne ↦ hq (transportVal_parity hs₁ he hφ hπ' hk hne)
  refine h ?_
  change zShift s₂ (transportVal (2 * T + 1) s₁ ρa ρb cb φ e k q +
    transportVal (2 * T + 1) s₁ ρa ρb cb e φ k q) = 0
  rw [a1, a2, add_zero, Ball.zShift_zero hs₂]

/-- **The forcing rows of symmetric parts are symmetric** on the window `2T + 2`. -/
theorem forcingVal_symm (hs₁ : 1 ≤ s₁)
    (hφ : ∀ v < 10, ∀ i < 2 * T + 1, φ v (2 * T - i) = φ v i)
    (he : ∀ v < 10, ∀ i < 2 * T + 1, e v (2 * T - i) = e v i) {k : ℕ} (hk : k < 3) {q : ℕ}
    (hq : q < 2 * (2 * T + 2) + 1) :
    forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb φ e k (2 * (2 * T + 2) - q) =
      forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb φ e k q := by
  change zShift s₂ (transportVal (2 * T + 1) s₁ ρa ρb cb φ e k (2 * (2 * T + 2) - q) +
      transportVal (2 * T + 1) s₁ ρa ρb cb e φ k (2 * (2 * T + 2) - q)) =
    zShift s₂ (transportVal (2 * T + 1) s₁ ρa ρb cb φ e k q +
      transportVal (2 * T + 1) s₁ ρa ρb cb e φ k q)
  rw [transportVal_symm hs₁ hφ he hk hq, transportVal_symm hs₁ he hφ hk hq]

end Forcing

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
