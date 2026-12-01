/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowSeries
public import NavierStokes.Nonuniqueness.Exact.Transport.RowSizes
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.PairingSpec

/-!
# The entry of two forcing fields against the node sum of their rows

## Motivation

The kernel program of the forcing rows stores, for two fields at a row `β`, one integer: the
moment form of their forcing rows (`forcingEntryVal`). The form of the row is a sum over the
nodes of the sine rule in `θ`. How far is the stored integer from the node sum of the products
of the cosine series of the rows?

## The idea

The entry is a sum over the three rows `k` of level 8's moment form of the row `ξₖ` of one field
(the forcing row moved to the pairing window) and the row `ηₖ` of the other (four times the
forcing row for `k = 0`, `4 sin² θ` times it for `k = 1, 2`). Level 8 proves that the moment form
of two rows of one parity, the second symmetric, is within `2^{-r₀} ‖ξ‖₁ ‖η‖₁` of `2^{r₀}` times
the node sum of the product of their series (`abs_sum_kernelWeight_sub_le`). The series of
`ξₖ` is the series of the forcing row and the series of `ηₖ` is `4 (1, sin θ, sin θ)ₖ²` times
it. Moving a row and multiplying by `4 sin² θ` keep the symmetry and the parity of a row, and
the guard of the forcing rows bounds the `ℓ¹` norms.

## Main results

All for every program of the pairing with the moment row of level 8, every window `N`, all
integer rows without entries from the slot `2N + 1` on, of one parity for each `k` and with the
second family symmetric (scope: all).

* `shiftRow_ne_zero`, `shiftRow_parity`, `sinSqVal_parity`, `shiftRow_symm`, `sinSqVal_symm`:
  moving a row and `4 sin² θ` keep parity and symmetry.
* `pairYRow`, `pairXVal_eq`, `pairYVal_eq`, `pairYRow_parity`, `pairYRow_symm`,
  `abs_pairYRow_le`, `laurentCos_pairYRow`: the second pairing row of a family of forcing rows.
* `rowProduct`, `rowProduct_eq`: the weighted product of two rows at a node.
* `LaurentKernel.abs_forcingEntryVal_sub_le`: the entry over `2^{r₀}` is within
  `3 (qp G) (4 qp G) / 2^{r₀}` of four times the node sum of the weighted products of the rows.

## Relations

`forcingEntryVal`, `pairXVal`, `pairYVal`, `shiftRow`, `sinSqVal` (`Exact/Transport/RowSpec.lean`);
`abs_shiftRow_le`, `abs_sinSqVal_le` (`Exact/Transport/RowSizes.lean`); `uVal`, `kernelWeight`,
`sum_mul_uVal_eq`, `abs_sum_kernelWeight_sub_le`, `laurentMoment`
(`Profile/FiniteRank/Laurent/PairingSpec.lean`); `laurentCos_shiftRow`, `laurentCos_sinSqVal`
(`Exact/Transport/RowSeries.lean`). Level 8's twin is `abs_pairing_sub_le` for its Gram rows.
`Exact/Transport/RowSound.lean` uses the last theorem for every pair of fields.

## What stays open

The parity and the symmetry of the forcing rows are hypotheses here; they follow from those of
the parts (`Exact/Transport/RowParity.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis CAS.Numerics CAS.Analysis Finset
open NavierStokes.Nonuniqueness.Ball (shiftRow)

/-! ### Parity and symmetry of moved rows -/

/-- A nonzero entry of a moved row is a nonzero entry of the row. -/
theorem shiftRow_ne_zero {k : ℕ} {c : ℕ → ℤ} {q : ℕ} (h : shiftRow k c q ≠ 0) :
    k ≤ q ∧ c (q - k) ≠ 0 := by
  by_cases hk : k ≤ q
  · have e : shiftRow k c q = c (q - k) := ite_eq_left hk
    exact ⟨hk, by rwa [e] at h⟩
  · exact absurd (ite_eq_right hk : shiftRow k c q = 0) h

/-- Moving a row up by an even number of slots keeps the parity of its nonzero entries. -/
theorem shiftRow_parity {k r : ℕ} {c : ℕ → ℤ} (hc : ∀ i, c i ≠ 0 → i % 2 = r) (hk : k % 2 = 0)
    {q : ℕ} (h : shiftRow k c q ≠ 0) : q % 2 = r := by
  obtain ⟨h1, h2⟩ := shiftRow_ne_zero h
  have := hc _ h2
  omega

/-- `4 sin² θ` times a row keeps the parity of its nonzero entries. -/
theorem sinSqVal_parity {r : ℕ} {c : ℕ → ℤ} (hc : ∀ i, c i ≠ 0 → i % 2 = r) {q : ℕ}
    (h : sinSqVal c q ≠ 0) : q % 2 = r := by
  by_contra hq
  have h2 : shiftRow 2 c q = 0 :=
    Classical.byContradiction fun hne ↦ hq (shiftRow_parity hc (by norm_num) hne)
  have h4 : shiftRow 4 c q = 0 :=
    Classical.byContradiction fun hne ↦ hq (shiftRow_parity hc (by norm_num) hne)
  have h0 : c q = 0 := Classical.byContradiction fun hne ↦ hq (hc q hne)
  refine h ?_
  change 2 * shiftRow 2 c q - c q - shiftRow 4 c q = 0
  rw [h2, h4, h0]
  norm_num

/-- **A symmetric row moved up by `k` slots is symmetric on the window `N + k`**, for a row
without entries from the slot `2N + 1` on. -/
theorem shiftRow_symm (k : ℕ) {N : ℕ} {c : ℕ → ℤ} (hsym : ∀ i < 2 * N + 1, c (2 * N - i) = c i)
    (hsupp : ∀ q, 2 * N + 1 ≤ q → c q = 0) {q : ℕ} (hq : q < 2 * (N + k) + 1) :
    shiftRow k c (2 * (N + k) - q) = shiftRow k c q := by
  change (if k ≤ 2 * (N + k) - q then c (2 * (N + k) - q - k) else 0) =
    if k ≤ q then c (q - k) else 0
  by_cases h1 : k ≤ q
  · by_cases h2 : q ≤ 2 * N + k
    · rw [ite_eq_left (show k ≤ 2 * (N + k) - q by omega), ite_eq_left h1,
        show 2 * (N + k) - q - k = 2 * N - (q - k) by omega, hsym (q - k) (by omega)]
    · rw [ite_eq_right (show ¬ k ≤ 2 * (N + k) - q by omega), ite_eq_left h1,
        hsupp (q - k) (by omega)]
  · rw [ite_eq_left (show k ≤ 2 * (N + k) - q by omega), ite_eq_right h1,
      hsupp (2 * (N + k) - q - k) (by omega)]

/-- **`4 sin² θ` times a symmetric row is symmetric on the window `N + 2`**, for a row without
entries from the slot `2N + 1` on. -/
theorem sinSqVal_symm {N : ℕ} {c : ℕ → ℤ} (hsym : ∀ i < 2 * N + 1, c (2 * N - i) = c i)
    (hsupp : ∀ q, 2 * N + 1 ≤ q → c q = 0) {q : ℕ} (hq : q < 2 * (N + 2) + 1) :
    sinSqVal c (2 * (N + 2) - q) = sinSqVal c q := by
  have h2 := shiftRow_symm 2 hsym hsupp hq
  have h04 : c (2 * (N + 2) - q) = shiftRow 4 c q := by
    change _ = if 4 ≤ q then c (q - 4) else 0
    by_cases h : 4 ≤ q
    · rw [ite_eq_left h, show 2 * (N + 2) - q = 2 * N - (q - 4) by omega,
        hsym (q - 4) (by omega)]
    · rw [ite_eq_right h, hsupp (2 * (N + 2) - q) (by omega)]
  have h40 : shiftRow 4 c (2 * (N + 2) - q) = c q := by
    change (if 4 ≤ 2 * (N + 2) - q then c (2 * (N + 2) - q - 4) else 0) = _
    by_cases h : q ≤ 2 * N
    · rw [ite_eq_left (show 4 ≤ 2 * (N + 2) - q by omega),
        show 2 * (N + 2) - q - 4 = 2 * N - q by omega, hsym q (by omega)]
    · rw [ite_eq_right (show ¬ 4 ≤ 2 * (N + 2) - q by omega), hsupp q (by omega)]
  change 2 * shiftRow 2 c (2 * (N + 2) - q) - c (2 * (N + 2) - q) -
    shiftRow 4 c (2 * (N + 2) - q) = 2 * shiftRow 2 c q - c q - shiftRow 4 c q
  rw [h2, h04, h40]
  ring

/-! ### The pairing rows of a family of forcing rows -/

/-- The row that is paired with the forcing row `k` through the moments, as a function of the
three forcing rows `f`: four times the row `0` moved up by two slots, and `4 sin² θ` times the
rows `1` and `2`. `pairYVal` is the case of the rows `forcingVal`. -/
def pairYRow (f : ℕ → ℕ → ℤ) (k : ℕ) : ℕ → ℤ :=
  if k = 0 then fun q ↦ 4 * shiftRow 2 (f 0) q else sinSqVal (f k)

/-- The first pairing rows of the program are the forcing rows moved up by two slots. -/
theorem pairXVal_eq (n s₁ s₂ : ℕ) (ρa ρb cb : ℤ) (φ e : ℕ → ℕ → ℤ) :
    pairXVal n s₁ s₂ ρa ρb cb φ e = fun k ↦ shiftRow 2 (forcingVal n s₁ s₂ ρa ρb cb φ e k) :=
  rfl

/-- The second pairing rows of the program are `pairYRow` of the forcing rows. -/
theorem pairYVal_eq (n s₁ s₂ : ℕ) (ρa ρb cb : ℤ) (φ e : ℕ → ℕ → ℤ) :
    pairYVal n s₁ s₂ ρa ρb cb φ e = pairYRow (forcingVal n s₁ s₂ ρa ρb cb φ e) :=
  rfl

section PairY

variable {N : ℕ} {f' : ℕ → ℕ → ℤ}

/-- The second pairing row `k` has the parity of the forcing row `k`. -/
theorem pairYRow_parity {r : ℕ → ℕ} (hpar' : ∀ k < 3, ∀ q, f' k q ≠ 0 → q % 2 = r k) {k : ℕ}
    (hk : k < 3) {s : ℕ} (h : pairYRow f' k s ≠ 0) : s % 2 = r k := by
  by_cases hk0 : k = 0
  · subst hk0
    have h' : 4 * shiftRow 2 (f' 0) s ≠ 0 := h
    exact shiftRow_parity (hpar' 0 hk) (by norm_num) (right_ne_zero_of_mul h')
  · unfold pairYRow at h
    rw [ite_eq_right hk0] at h
    exact sinSqVal_parity (hpar' k hk) h

/-- The second pairing row `k` of symmetric forcing rows is symmetric on the window `N + 2`. -/
theorem pairYRow_symm (hsupp' : ∀ k < 3, ∀ q, 2 * N + 1 ≤ q → f' k q = 0)
    (hsym' : ∀ k < 3, ∀ q < 2 * N + 1, f' k (2 * N - q) = f' k q) {k : ℕ} (hk : k < 3) {s : ℕ}
    (hs : s < 2 * (N + 2) + 1) : pairYRow f' k (2 * (N + 2) - s) = pairYRow f' k s := by
  by_cases hk0 : k = 0
  · subst hk0
    change 4 * shiftRow 2 (f' 0) (2 * (N + 2) - s) = 4 * shiftRow 2 (f' 0) s
    rw [shiftRow_symm 2 (hsym' 0 hk) (hsupp' 0 hk) hs]
  · unfold pairYRow
    rw [ite_eq_right hk0]
    exact sinSqVal_symm (hsym' k hk) (hsupp' k hk) hs

/-- Every entry of the second pairing row `k` is at most four times a bound of the entries of
the forcing rows. -/
theorem abs_pairYRow_le {G : ℤ} (hG0 : 0 ≤ G) (hG' : ∀ k < 3, ∀ q, |f' k q| ≤ G) {k : ℕ}
    (hk : k < 3) (s : ℕ) : |pairYRow f' k s| ≤ 4 * G := by
  by_cases hk0 : k = 0
  · subst hk0
    change |4 * shiftRow 2 (f' 0) s| ≤ 4 * G
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left (abs_shiftRow_le hG0 (hG' 0 hk) 2 s) (by norm_num)
  · unfold pairYRow
    rw [ite_eq_right hk0]
    exact abs_sinSqVal_le hG0 (hG' k hk) s

/-- **The cosine series of the second pairing row `k`** on the window `N + 2`: four times the
series of the forcing row for `k = 0`, and `4 sin² θ` times it for `k = 1, 2`. -/
theorem laurentCos_pairYRow (hsupp' : ∀ k < 3, ∀ q, 2 * N + 1 ≤ q → f' k q = 0) {k : ℕ}
    (hk : k < 3) (θ : ℝ) :
    laurentCos (N + 2) (fun s ↦ (pairYRow f' k s : ℝ)) θ =
      4 * (if k = 0 then 1 else Real.sin θ ^ 2) * laurentCos N (fun q ↦ (f' k q : ℝ)) θ := by
  by_cases hk0 : k = 0
  · subst hk0
    change laurentCos (N + 2) (fun s ↦ ((4 * shiftRow 2 (f' 0) s : ℤ) : ℝ)) θ =
      4 * 1 * laurentCos N (fun q ↦ (f' 0 q : ℝ)) θ
    have e : (fun s ↦ ((4 * shiftRow 2 (f' 0) s : ℤ) : ℝ)) =
        fun s ↦ 4 * (shiftRow 2 (f' 0) s : ℝ) := by
      funext s
      simp only [Int.cast_mul, Int.cast_ofNat]
    rw [e, laurentCos_smul, laurentCos_shiftRow 2 N (hsupp' 0 hk) θ, mul_one]
  · unfold pairYRow
    rw [ite_eq_right hk0, ite_eq_right hk0, laurentCos_sinSqVal N (hsupp' k hk) θ]

end PairY

/-! ### The weighted product of two rows at a node -/

/-- The product at `θ` of the cosine series of the rows `k` of two families of forcing rows on
the window `N`, with the square of the factor `(1, sin θ, sin θ)ₖ` of the frame component. -/
def rowProduct (N : ℕ) (f f' : ℕ → ℕ → ℤ) (θ : ℝ) (k : Fin 3) : ℝ :=
  ![1, Real.sin θ, Real.sin θ] k ^ 2 *
    (laurentCos N (fun q ↦ (f k q : ℝ)) θ * laurentCos N (fun q ↦ (f' k q : ℝ)) θ)

/-- The weighted product of two rows is the product of the two weighted series. -/
theorem rowProduct_eq (N : ℕ) (f f' : ℕ → ℕ → ℤ) (θ : ℝ) (k : Fin 3) :
    rowProduct N f f' θ k =
      ![1, Real.sin θ, Real.sin θ] k * laurentCos N (fun q ↦ (f k q : ℝ)) θ *
        (![1, Real.sin θ, Real.sin θ] k * laurentCos N (fun q ↦ (f' k q : ℝ)) θ) := by
  unfold rowProduct
  ring

/-- The square of the factor of the frame component `k`: `1` for `k = 0`, `sin² θ` for
`k = 1, 2`. -/
theorem frameFactor_sq (θ : ℝ) (k : Fin 3) :
    ![1, Real.sin θ, Real.sin θ] k ^ 2 = if (k : ℕ) = 0 then 1 else Real.sin θ ^ 2 := by
  fin_cases k
  · change (1 : ℝ) ^ 2 = if (0 : ℕ) = 0 then (1 : ℝ) else Real.sin θ ^ 2
    rw [ite_eq_left rfl, one_pow]
  · change Real.sin θ ^ 2 = if (1 : ℕ) = 0 then (1 : ℝ) else Real.sin θ ^ 2
    rw [ite_eq_right (by norm_num)]
  · change Real.sin θ ^ 2 = if (2 : ℕ) = 0 then (1 : ℝ) else Real.sin θ ^ 2
    rw [ite_eq_right (by norm_num)]

/-! ### The entry of two fields -/

namespace LaurentKernel

variable {K : LaurentKernel}

/-- **The entry of two forcing fields against the node sum of their rows.** For a program `K` of
the pairing whose moment row is level 8's on the scale `2^{r₀}`, with the pairing window
`K.Tp = N + 2 ≤ P`, and two families `f`, `f'` of three forcing rows on the window `N` (no
entries from the slot `2N + 1` on, the rows `k` of both of one parity, the rows of `f'`
symmetric, all entries at most `G`): the entry of the pairing rows over `2^{r₀}` is within
`3 (qp G) (4 qp G) / 2^{r₀}` of four times the sum over the nodes of the sine rule `P` of the
weighted products `rowProduct` of the rows. -/
theorem abs_forcingEntryVal_sub_le {r₀ : ℕ}
    (hmom : K.moment = packSlots K.Wp (2 * K.qp - 1) (laurentMoment r₀ K.qp)) (hW : r₀ < K.Wp)
    (hc0 : K.c0 = 2 ^ r₀) {P : ℕ} (hP : 0 < P) (hTP : K.Tp ≤ P) {N : ℕ} (hN : K.Tp = N + 2)
    {f f' : ℕ → ℕ → ℤ} {r : ℕ → ℕ} (hsupp : ∀ k < 3, ∀ q, 2 * N + 1 ≤ q → f k q = 0)
    (hsupp' : ∀ k < 3, ∀ q, 2 * N + 1 ≤ q → f' k q = 0)
    (hpar : ∀ k < 3, ∀ q, f k q ≠ 0 → q % 2 = r k)
    (hpar' : ∀ k < 3, ∀ q, f' k q ≠ 0 → q % 2 = r k)
    (hsym' : ∀ k < 3, ∀ q < 2 * N + 1, f' k (2 * N - q) = f' k q) {G : ℤ}
    (hG : ∀ k < 3, ∀ q, |f k q| ≤ G) (hG' : ∀ k < 3, ∀ q, |f' k q| ≤ G) :
    |((forcingEntryVal K (fun k ↦ shiftRow 2 (f k)) (pairYRow f') : ℤ) : ℝ) / 2 ^ r₀ -
        4 * ∑ m : Fin (P + 1), quarterSinWeight P m *
          ∑ k : Fin 3, rowProduct N f f' (m * Real.pi / (2 * P)) k| ≤
      3 * ((K.qp : ℝ) * G * ((K.qp : ℝ) * (4 * G)) / 2 ^ r₀) := by
  have hG0 : (0 : ℤ) ≤ G := (abs_nonneg _).trans (hG 0 (by norm_num) 0)
  -- one row
  have hrow : ∀ k : Fin 3,
      |((∑ t ∈ range K.qp, shiftRow 2 (f k) t * K.uVal (pairYRow f' k) (K.qp - 1 - t) : ℤ) : ℝ) /
          2 ^ r₀ - ∑ m : Fin (P + 1), quarterSinWeight P m *
            (4 * rowProduct N f f' (m * Real.pi / (2 * P)) k)| ≤
        (K.qp : ℝ) * G * ((K.qp : ℝ) * (4 * G)) / 2 ^ r₀ := by
    intro k
    have hk : (k : ℕ) < 3 := k.isLt
    have hser : ∀ m : Fin (P + 1), quarterSinWeight P m *
        (4 * rowProduct N f f' (m * Real.pi / (2 * P)) k) =
        quarterSinWeight P m *
          (laurentCos K.Tp (fun t ↦ (shiftRow 2 (f k) t : ℝ)) (m * Real.pi / (2 * P)) *
            laurentCos K.Tp (fun s ↦ (pairYRow f' k s : ℝ)) (m * Real.pi / (2 * P))) := by
      intro m
      rw [hN, laurentCos_shiftRow 2 N (hsupp k hk), laurentCos_pairYRow hsupp' hk, rowProduct,
        frameFactor_sq]
      ring
    have hA : ∑ t ∈ range K.qp, |(shiftRow 2 (f k) t : ℝ)| ≤ (K.qp : ℝ) * G := by
      calc ∑ t ∈ range K.qp, |(shiftRow 2 (f k) t : ℝ)| ≤ ∑ _t ∈ range K.qp, (G : ℝ) :=
            sum_le_sum fun t _ ↦ by exact_mod_cast abs_shiftRow_le hG0 (hG k hk) 2 t
        _ = (K.qp : ℝ) * G := by rw [sum_const, card_range, nsmul_eq_mul]
    have hB : ∑ s ∈ range K.qp, |(pairYRow f' k s : ℝ)| ≤ (K.qp : ℝ) * (4 * G) := by
      calc ∑ s ∈ range K.qp, |(pairYRow f' k s : ℝ)| ≤ ∑ _s ∈ range K.qp, (4 * (G : ℝ)) :=
            sum_le_sum fun s _ ↦ by exact_mod_cast abs_pairYRow_le hG0 hG' hk s
        _ = (K.qp : ℝ) * (4 * G) := by rw [sum_const, card_range, nsmul_eq_mul]
    rw [sum_congr rfl fun m _ ↦ hser m, sum_mul_uVal_eq (shiftRow 2 (f k)) (pairYRow f' k)]
    exact abs_sum_kernelWeight_sub_le hmom hW hc0 hP hTP (r := r k)
      (fun t ht ↦ shiftRow_parity (hpar k hk) (by norm_num) ht)
      (fun s hs ↦ pairYRow_parity hpar' hk hs)
      (fun s hs ↦ by
        rw [hN] at hs ⊢
        exact pairYRow_symm hsupp' hsym' hk hs) hA hB
  -- the three rows
  have e1 : ((forcingEntryVal K (fun k ↦ shiftRow 2 (f k)) (pairYRow f') : ℤ) : ℝ) / 2 ^ r₀ =
      ∑ k : Fin 3, ((∑ t ∈ range K.qp,
        shiftRow 2 (f k) t * K.uVal (pairYRow f' k) (K.qp - 1 - t) : ℤ) : ℝ) / 2 ^ r₀ := by
    change ((∑ k ∈ range 3, ∑ t ∈ range K.qp,
      shiftRow 2 (f k) t * K.uVal (pairYRow f' k) (K.qp - 1 - t) : ℤ) : ℝ) / 2 ^ r₀ = _
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ∑ t ∈ range K.qp,
      shiftRow 2 (f k) t * K.uVal (pairYRow f' k) (K.qp - 1 - t)) 3, Int.cast_sum, sum_div]
  have e2 : 4 * ∑ m : Fin (P + 1), quarterSinWeight P m *
        ∑ k : Fin 3, rowProduct N f f' (m * Real.pi / (2 * P)) k =
      ∑ k : Fin 3, ∑ m : Fin (P + 1), quarterSinWeight P m *
        (4 * rowProduct N f f' (m * Real.pi / (2 * P)) k) := by
    rw [mul_sum, sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [e1, e2, ← sum_sub_distrib]
  calc |∑ k : Fin 3, (((∑ t ∈ range K.qp,
          shiftRow 2 (f k) t * K.uVal (pairYRow f' k) (K.qp - 1 - t) : ℤ) : ℝ) / 2 ^ r₀ -
        ∑ m : Fin (P + 1), quarterSinWeight P m *
          (4 * rowProduct N f f' (m * Real.pi / (2 * P)) k))|
      ≤ ∑ k : Fin 3, |((∑ t ∈ range K.qp,
          shiftRow 2 (f k) t * K.uVal (pairYRow f' k) (K.qp - 1 - t) : ℤ) : ℝ) / 2 ^ r₀ -
        ∑ m : Fin (P + 1), quarterSinWeight P m *
          (4 * rowProduct N f f' (m * Real.pi / (2 * P)) k)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 3, (K.qp : ℝ) * G * ((K.qp : ℝ) * (4 * G)) / 2 ^ r₀ :=
        sum_le_sum fun k _ ↦ hrow k
    _ = 3 * ((K.qp : ℝ) * G * ((K.qp : ℝ) * (4 * G)) / 2 ^ r₀) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

end LaurentKernel

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
