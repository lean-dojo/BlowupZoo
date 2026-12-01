/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.ForcingEven
public import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQBound
public import NavierStokes.Nonuniqueness.Exact.Trial.GradUpper

/-!
# The integer upper matrix of the fields `F_j^U` of (4.83) from stored rows

## Motivation

`November.EvenForcingLe` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) follows
from an integer matrix above the Gram matrix of the 18 fields `F_j^U` and a dense check
(`November.even_forcing_le_of_ldltCheck`). The form of the fields is bounded by a weighted sum over
the 1,211 rows of the period rule (`integral_norm_sq_sum_smul_forcingEven_le_of_rows`). If a
certificate stores one integer matrix for each row, which integer matrix is above the form?

## The idea

Let the form of the row `j` be at most `κ cᵀ σ_j c + ε |c|²` and the trace of its part of the
first column at most `κ τ_j + ε_t`, with `σ_j`, `τ_j` the signed slots of a stored number `S j`
and rational `κ`, `ε`, `ε_t`. Let the weights of the rows be at most `A j / E` and `B j / E` for
natural numbers. The weighted sum is then linear in the stored numbers:

`∑ⱼ (A j / E) σ_j = (G - 2¹²⁷ ∑ⱼ A j) / E`, with `G = ∑ⱼ A j · slot`,

because a signed slot of 128 bits is the slot less `2¹²⁷`. So the form of the fields is at most
`4π 22³ / m` times `(κ / E) cᵀ Z c` plus a multiple of `|c|²`, for the integer matrix
`Z = G - 2¹²⁷ ∑ⱼ A j`. The number `π` is replaced by `3.141593`: the bound is nonnegative,
because the integral is. The rational matrix is rounded to the grid `2⁻⁴⁰` by `floorUpper`.

## Main results

* `weightedSlotSum`, `sum_div_mul_signedSlot` (all stored numbers): a weighted sum of signed
  slots of 128 bits from the sums of the weights and of the weighted slots.
* `integral_norm_sq_sum_smul_forcingEven_le_of_stored` (one example, the November fields; all
  weights, stored matrices and constants): the bound of the form from bounds of the rows that
  are linear in stored matrices.
* `forcingTotalZ`, `forcingKappaQ₁`, `forcingKappaQ₂`, `forcingUpperQ`, `forcingVz`: the integer
  total, the two rational coefficients, the rational and the integer upper matrix.
* `integral_norm_sq_sum_smul_forcingEven_le_forcingVz` (one example, the November fields;
  conditional; all stored numbers): the hypothesis `hV` of `even_forcing_le_of_ldltCheck` for
  `forcingVz`, from a lower bound of the mass, the bounds of the weights and the bounds `hq`,
  `ht` of the rows.
* `even_forcing_le_of_rows` (one example; conditional): (4.83) from the enclosure of the Gram matrix
  of the fields
  `q_j^U`, a lower bound of the mass of the raw eigenfunction, the bounds of the rows, the sums
  of the stored numbers and the two dense checks.

## Relations

`integral_norm_sq_sum_smul_forcingEven_le_of_rows` (`Exact/Transport/ForcingEven.lean`),
`even_forcing_le_of_ldltCheck` (`Exact/Forcing/EvenQBound.lean`), `sum_mul_mul_add`
(`Exact/Trial/GradFinal.lean`), `dotProduct_smul_add_diagonal_mulVec`
(`Exact/Trial/MassFinal.lean`), `smul_of_add_diagonal_eq_cast` (`Exact/Trial/GradUpper.lean`),
`CAS.Numerics.floorUpper`, `dotProduct_mulVec_le_floorUpper` (staged for SymLean in
`Upstream/SymLean/Numerics/SandwichLDL.lean`). The twins for
(4.79) and (4.80) are `Exact/Trial/MassUpper.lean` and `GradUpper.lean`, where the rows store
partial sums and no weighted sum is formed afterwards.

## What stays open

The bounds of the rows `hq`, `ht` and the lower bound of the mass are hypotheses here. For the
November data the bounds of the rows follow from the passed checks and the statement
`EigenRowsNear` (`ExactCert/ForcingGram/EigenParts.lean`, `RowFinal.lean`, `Final.lean`), which
is the theorem `eigenRowsNear` (`ExactCert/ForcingGram/EigenNear.lean`). The lower bound of the
mass is `forcingMass_le_integral` (`ExactCert/ForcingGram/EvenForcingBound.lean`), and (4.83) is
`even_forcing_le` there.
-/

@[expose] public section

open MeasureTheory CAS.Numerics Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile PDE.Analysis
open scoped RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Exact.November

/-- The sum over the rows `j < H` of the weight `A j` times the slot `k` of width `128` of the
stored number `S j`. A program for the kernel and for compiled code. -/
def weightedSlotSum (H : ℕ) (A S : ℕ → ℕ) (k : ℕ) : ℕ :=
  natSum H fun j ↦ Nat.mul (A j) (slot 128 k (S j))

/-- **A weighted sum of signed slots of 128 bits.** For weights `A j / E` with natural numbers
`A j` and any stored numbers `S j`, the sum of the weights times the signed slots `k` is the sum
of the products `A j · slot` less `2¹²⁷` times the sum of the `A j`, over `E`. -/
theorem sum_div_mul_signedSlot (H : ℕ) (A S : ℕ → ℕ) (E : ℝ) (k : ℕ) :
    ∑ j ∈ range H, (A j : ℝ) / E * (signedSlot 128 k (S j) : ℝ) =
      ((weightedSlotSum H A S k : ℝ) - 2 ^ 127 * ((natSum H A : ℕ) : ℝ)) / E := by
  have hb : ((slotBias 128 : ℕ) : ℝ) = 2 ^ 127 := by
    rw [slotBias_eq]
    norm_num
  rw [weightedSlotSum, natSum_eq_sum, natSum_eq_sum, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [signedSlot, Nat.mul_eq]
  push_cast
  rw [hb]
  ring

/-- A nonnegative number that is at most `4π 22³ / m · X` is at most
`4 · 3.141593 · 22³ / m · X`: the factor `X` is nonnegative. -/
theorem le_mul_of_le_pi_mul {I X m : ℝ} (hm : 0 < m) (h0 : 0 ≤ I)
    (h : I ≤ 4 * Real.pi * 22 ^ 3 / m * X) :
    I ≤ 4 * (3141593 / 1000000) * 22 ^ 3 / m * X := by
  have hP : 0 < 4 * Real.pi * 22 ^ 3 / m := by positivity
  have hX0 : 0 ≤ X := by
    by_contra hneg
    have h1 := mul_neg_of_pos_of_neg hP (not_le.mp hneg)
    linarith
  have hπ : Real.pi ≤ 3141593 / 1000000 :=
    calc Real.pi ≤ 3.141593 := Real.pi_lt_d6.le
      _ = 3141593 / 1000000 := by norm_num
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hX0)
  gcongr

/-- **The form of the fields `F_j^U` from rows that are linear in stored matrices.** Let
`0 < m ≤ ∫ |v_raw|²`, let `a j`, `b j` bound the weights of the row `j < 1211` of the period
rule with `4848` nodes, let the form of the row be at most `κ cᵀ σ_j c + ε |c|²` and the trace
of its part of the first column at most `κ τ_j + ε_t`. Then

`∫ |∑ₖ cₖ F_k^U|² ≤ (4π 22³ / m) (κ cᵀ G c + (ε ∑ⱼ a_j + κ ∑ⱼ b_j τ_j + ε_t ∑ⱼ b_j) |c|²)`,
with the matrix `G = ∑ⱼ a_j σ_j`. -/
theorem integral_norm_sq_sum_smul_forcingEven_le_of_stored {m : ℝ} (hm : 0 < m)
    (hmass : m ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫)
    {a b τ : ℕ → ℝ} {σ : ℕ → Fin 18 → Fin 18 → ℝ} {κ ε εt : ℝ}
    (ha0 : ∀ j < 1211, 0 ≤ a j)
    (ha : ∀ j < 1211, orbitPlusWeight 1211 j + 2 * max (orbitMinusWeight 1211 j) 0 ≤ a j)
    (hb : ∀ j < 1211, 8 * max (orbitMinusWeight 1211 j) 0 ≤ b j)
    (hq : ∀ j < 1211, ∀ c : Fin 18 → ℝ,
      rawEigenfunction.forcingRowForm rawInverseEven 1 612 (orbitNode 1211 j) c ≤
        κ * ∑ i, ∑ i', c i * c i' * σ j i i' + ε * ∑ i, c i ^ 2)
    (ht : ∀ j < 1211,
      rawEigenfunction.forcingRowTrace₀ rawInverseEven 612 (orbitNode 1211 j) ≤ κ * τ j + εt)
    (c : Fin 18 → ℝ) :
    ∫ y, ‖∑ k, c k • forcingEven k y‖ ^ 2 ≤
      4 * Real.pi * 22 ^ 3 / m *
        (κ * ∑ i, ∑ i', (∑ j ∈ range 1211, a j * σ j i i') * c i * c i' +
          (ε * ∑ j ∈ range 1211, a j + κ * ∑ j ∈ range 1211, b j * τ j +
            εt * ∑ j ∈ range 1211, b j) * ∑ k, c k ^ 2) := by
  have h := integral_norm_sq_sum_smul_forcingEven_le_of_rows hm hmass (H := 1211) (P := 612)
    (by norm_num) (by norm_num) a b (fun j ↦ κ * τ j + εt)
    (fun j c ↦ κ * ∑ i, ∑ i', c i * c i' * σ j i i' + ε * ∑ i, c i ^ 2) ha0 ha hb hq ht c
  have h1 : ∑ j ∈ range 1211, a j * (κ * ∑ i, ∑ i', c i * c i' * σ j i i' +
      ε * ∑ i, c i ^ 2) =
        κ * ∑ j ∈ range 1211, a j * ∑ i, ∑ i', c i * c i' * σ j i i' +
          ε * (∑ i, c i ^ 2) * ∑ j ∈ range 1211, a j :=
    sum_mul_mul_add (range 1211) a (fun j ↦ ∑ i, ∑ i', c i * c i' * σ j i i') κ
      (ε * ∑ i, c i ^ 2)
  have h4 : ∀ j, a j * ∑ i, ∑ i', c i * c i' * σ j i i' =
      ∑ i, ∑ i', a j * σ j i i' * c i * c i' := fun j ↦ by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i' _ ↦ by ring
  have h2 : ∑ j ∈ range 1211, a j * ∑ i, ∑ i', c i * c i' * σ j i i' =
      ∑ i, ∑ i', (∑ j ∈ range 1211, a j * σ j i i') * c i * c i' := by
    rw [sum_congr rfl fun j _ ↦ h4 j, Finset.sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  have h3 : ∑ j ∈ range 1211, b j * (κ * τ j + εt) =
      κ * ∑ j ∈ range 1211, b j * τ j + εt * ∑ j ∈ range 1211, b j :=
    sum_mul_mul_add (range 1211) b τ κ εt
  refine h.trans (le_of_eq ?_)
  rw [h1, h2, h3]
  ring

/-- The integer total of the stored matrices of the rows with the integer weights: the entry
`(i, i')` is `G (18 i + i') - 2¹²⁷ sA`, where `G k` is the sum over the rows of the weight times
the slot `k` and `sA` the sum of the weights. -/
def forcingTotalZ (G : ℕ → ℕ) (sA : ℕ) (i i' : Fin 18) : ℤ :=
  (G (18 * (i : ℕ) + (i' : ℕ)) : ℤ) - 2 ^ 127 * (sA : ℤ)

/-- The rational coefficient of the integer total in the upper matrix of the form of the fields
`F_j^U`: `4 · 3.141593 · 22³ / m` times `κ / E`. -/
def forcingKappaQ₁ (m κ : ℚ) (E : ℕ) : ℚ :=
  4 * (3141593 / 1000000) * 22 ^ 3 / m * (κ / E)

/-- The rational coefficient of the identity in the upper matrix of the form of the fields
`F_j^U`: `4 · 3.141593 · 22³ / m` times `ε sA / E + (κ / E) (tr - 2¹²⁷ sB) + ε_t sB / E`. -/
def forcingKappaQ₂ (m κ ε εt : ℚ) (E sA sB tr : ℕ) : ℚ :=
  4 * (3141593 / 1000000) * 22 ^ 3 / m *
    (ε * (sA / E) + κ / E * ((tr : ℚ) - 2 ^ 127 * sB) + εt * (sB / E))

/-- The rational upper matrix of the form of the fields `F_j^U` from the sums of the stored
numbers. -/
def forcingUpperQ (m κ ε εt : ℚ) (E : ℕ) (G : ℕ → ℕ) (sA sB tr : ℕ) (i j : Fin 18) : ℚ :=
  forcingKappaQ₁ m κ E * (forcingTotalZ G sA i j : ℚ) +
    if i = j then forcingKappaQ₂ m κ ε εt E sA sB tr else 0

/-- The integer upper matrix of the form of the fields `F_j^U` on the grid `2 ^ (-40)`: the
rational entries rounded down, with `18` units added on the diagonal. -/
def forcingVz (m κ ε εt : ℚ) (E : ℕ) (G : ℕ → ℕ) (sA sB tr : ℕ) : Fin 18 → Fin 18 → ℤ :=
  floorUpper (forcingUpperQ m κ ε εt E G sA sB tr) 40

/-- **The integer upper matrix is above the form of the fields `F_j^U`.** Let
`0 < m ≤ ∫ |v_raw|²` with `m` rational. For every row `j < 1211` let `A j / E` and `B j / E`
bound its two weights, and let its form and the trace of its part of the first column be at
most `κ cᵀ σ_j c + ε |c|²` and `κ τ_j + ε_t`, where `σ_j` and `τ_j` are the signed slots
`18 i + i'` and `324` of width `128` of a stored number `S j`. Let `G k`, `sA`, `sB`, `tr` be
the sums over the rows of `A j · slot k`, of `A j`, of `B j` and of `B j · slot 324`. Then
`∫ |∑ₖ cₖ F_k^U|² ≤ cᵀ (Vz / 2⁴⁰) c` for `Vz = forcingVz m κ ε ε_t E G sA sB tr`: the hypothesis
`hV` of `even_forcing_le_of_ldltCheck`. -/
theorem integral_norm_sq_sum_smul_forcingEven_le_forcingVz {m : ℚ} (hm : 0 < m)
    (hmass : (m : ℝ) ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫)
    {A B S G : ℕ → ℕ} {E sA sB tr : ℕ}
    (hA : ∀ j < 1211, orbitPlusWeight 1211 j + 2 * max (orbitMinusWeight 1211 j) 0 ≤
      (A j : ℝ) / (E : ℝ))
    (hB : ∀ j < 1211, 8 * max (orbitMinusWeight 1211 j) 0 ≤ (B j : ℝ) / (E : ℝ))
    (hG : ∀ k < 324, weightedSlotSum 1211 A S k = G k)
    (hsA : natSum 1211 A = sA) (hsB : natSum 1211 B = sB)
    (htr : weightedSlotSum 1211 B S 324 = tr) {κ ε εt : ℚ}
    (hq : ∀ j < 1211, ∀ c : Fin 18 → ℝ,
      rawEigenfunction.forcingRowForm rawInverseEven 1 612 (orbitNode 1211 j) c ≤
        (κ : ℝ) * ∑ i : Fin 18, ∑ i' : Fin 18, c i * c i' *
          (signedSlot 128 (18 * (i : ℕ) + (i' : ℕ)) (S j) : ℝ) + (ε : ℝ) * ∑ i, c i ^ 2)
    (ht : ∀ j < 1211,
      rawEigenfunction.forcingRowTrace₀ rawInverseEven 612 (orbitNode 1211 j) ≤
        (κ : ℝ) * (signedSlot 128 324 (S j) : ℝ) + (εt : ℝ))
    (c : Fin 18 → ℝ) :
    ∫ y, ‖∑ k, c k • forcingEven k y‖ ^ 2 ≤
      c ⬝ᵥ (Matrix.of fun i j ↦ (forcingVz m κ ε εt E G sA sB tr i j : ℝ) / 2 ^ 40) *ᵥ c := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h0 : 0 ≤ ∫ y, ‖∑ k, c k • forcingEven k y‖ ^ 2 :=
    integral_nonneg fun y ↦ sq_nonneg _
  have h1 := le_mul_of_le_pi_mul hm' h0
    (integral_norm_sq_sum_smul_forcingEven_le_of_stored hm' hmass
      (a := fun j ↦ (A j : ℝ) / (E : ℝ)) (b := fun j ↦ (B j : ℝ) / (E : ℝ))
      (τ := fun j ↦ (signedSlot 128 324 (S j) : ℝ))
      (σ := fun j i i' ↦ (signedSlot 128 (18 * (i : ℕ) + (i' : ℕ)) (S j) : ℝ))
      (fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hA hB hq ht c)
  have hR1 : ∀ i i' : Fin 18, ∑ j ∈ range 1211, (A j : ℝ) / (E : ℝ) *
      (signedSlot 128 (18 * (i : ℕ) + (i' : ℕ)) (S j) : ℝ) =
        (forcingTotalZ G sA i i' : ℝ) / (E : ℝ) := by
    intro i i'
    have hk : 18 * (i : ℕ) + (i' : ℕ) < 324 := by
      have h1 := i.isLt
      have h2 := i'.isLt
      omega
    rw [sum_div_mul_signedSlot, hG _ hk, hsA, forcingTotalZ]
    push_cast
    ring
  have hR2 : ∑ j ∈ range 1211, (A j : ℝ) / (E : ℝ) = (sA : ℝ) / (E : ℝ) := by
    rw [← Finset.sum_div, ← Nat.cast_sum, ← natSum_eq_sum, hsA]
  have hR3 : ∑ j ∈ range 1211, (B j : ℝ) / (E : ℝ) * (signedSlot 128 324 (S j) : ℝ) =
      ((tr : ℝ) - 2 ^ 127 * (sB : ℝ)) / (E : ℝ) := by
    rw [sum_div_mul_signedSlot, htr, hsB]
  have hR4 : ∑ j ∈ range 1211, (B j : ℝ) / (E : ℝ) = (sB : ℝ) / (E : ℝ) := by
    rw [← Finset.sum_div, ← Nat.cast_sum, ← natSum_eq_sum, hsB]
  simp only [hR1, hR2, hR3, hR4] at h1
  have hsum : ∑ i, ∑ i', (forcingTotalZ G sA i i' : ℝ) / (E : ℝ) * c i * c i' =
      (∑ i, ∑ i', (forcingTotalZ G sA i i' : ℝ) * c i * c i') / (E : ℝ) := by
    rw [Finset.sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    exact sum_congr rfl fun i' _ ↦ by ring
  rw [hsum] at h1
  have hstep : ∫ y, ‖∑ k, c k • forcingEven k y‖ ^ 2 ≤
      c ⬝ᵥ ((forcingKappaQ₁ m κ E : ℝ) • Matrix.of (fun i j ↦ (forcingTotalZ G sA i j : ℝ)) +
        Matrix.diagonal fun _ ↦ (forcingKappaQ₂ m κ ε εt E sA sB tr : ℝ)) *ᵥ c := by
    rw [dotProduct_smul_add_diagonal_mulVec]
    refine h1.trans (le_of_eq ?_)
    rw [forcingKappaQ₁, forcingKappaQ₂]
    push_cast
    ring
  rw [smul_of_add_diagonal_eq_cast (forcingKappaQ₁ m κ E)
    (forcingKappaQ₂ m κ ε εt E sA sB tr) (forcingTotalZ G sA)] at hstep
  exact hstep.trans
    (dotProduct_mulVec_le_floorUpper (forcingUpperQ m κ ε εt E G sA sB tr) 40 c)

/-- **(4.83) from the rows.** Let the Gram entries of the fields `q_j^U` be within `e` of the
rationals read from a total `T` of the node family, with `18 (e + 2⁻⁴⁰) ≤ 2⁻¹⁸`. Let
`0 < m ≤ ∫ |v_raw|²`, let the weights, the forms and the traces of the 1,211 rows be bounded as
in `integral_norm_sq_sum_smul_forcingEven_le_forcingVz`, and let the dense checks of
`0.0638² U - U V U` (shift `0`) and of `U` (shift `τ > 0`) pass, for `U = evenQUpper T / 2⁴⁰` and
`V = forcingVz … / 2⁴⁰`. Then `Θ_F^U ≤ 0.0638`. -/
theorem even_forcing_le_of_rows {T : ℕ} {e : ℝ}
    (henc : ∀ a b : Fin 18, a ≤ b →
      |(∫ x, ⟪qEven a x, qEven b x⟫) - (evenQGramQ T a b : ℝ)| ≤ e)
    (he : 18 * (e + 1 / 2 ^ 40) ≤ 2 ^ 22 / 2 ^ 40) {m : ℚ} (hm : 0 < m)
    (hmass : (m : ℝ) ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫)
    {A B S G : ℕ → ℕ} {E sA sB tr : ℕ}
    (hA : ∀ j < 1211, orbitPlusWeight 1211 j + 2 * max (orbitMinusWeight 1211 j) 0 ≤
      (A j : ℝ) / (E : ℝ))
    (hB : ∀ j < 1211, 8 * max (orbitMinusWeight 1211 j) 0 ≤ (B j : ℝ) / (E : ℝ))
    (hG : ∀ k < 324, weightedSlotSum 1211 A S k = G k)
    (hsA : natSum 1211 A = sA) (hsB : natSum 1211 B = sB)
    (htr : weightedSlotSum 1211 B S 324 = tr) {κ ε εt : ℚ}
    (hq : ∀ j < 1211, ∀ c : Fin 18 → ℝ,
      rawEigenfunction.forcingRowForm rawInverseEven 1 612 (orbitNode 1211 j) c ≤
        (κ : ℝ) * ∑ i : Fin 18, ∑ i' : Fin 18, c i * c i' *
          (signedSlot 128 (18 * (i : ℕ) + (i' : ℕ)) (S j) : ℝ) + (ε : ℝ) * ∑ i, c i ^ 2)
    (ht : ∀ j < 1211,
      rawEigenfunction.forcingRowTrace₀ rawInverseEven 612 (orbitNode 1211 j) ≤
        (κ : ℝ) * (signedSlot 128 324 (S j) : ℝ) + (εt : ℝ))
    {L L' : Fin 18 → Fin 18 → ℤ} {d d' : Fin 18 → ℕ} {τ : ℚ}
    (hK : ldltCheck (sandwichResidual (evenQUpper T) (forcingVz m κ ε εt E G sA sB tr) 40 40
      (638 ^ 2) ((10 ^ 4) ^ 2)) L d (2 * 40 + 40) 0 = true)
    (hU : ldltCheck (evenQUpper T) L' d' 40 τ = true) (hτ : 0 < τ) : EvenForcingLe :=
  even_forcing_le_of_ldltCheck henc he
    (integral_norm_sq_sum_smul_forcingEven_le_forcingVz hm hmass hA hB hG hsA hsB htr hq ht)
    hK hU hτ

end NavierStokes.Nonuniqueness.Exact.November
