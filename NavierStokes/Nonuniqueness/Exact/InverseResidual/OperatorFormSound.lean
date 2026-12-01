/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowPrograms
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowMoments
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.RowPerturbation
public import NavierStokes.Nonuniqueness.Exact.Transport.RowSpec
public import NavierStokes.Nonuniqueness.Ball.QGram.NodeRounding
public import Upstream.PDEAtlas.Analysis.Matrix.BilinearRect

/-!
# The forms of the row program of the operator: what the integers are

## Motivation

The row program of the operator family of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) computes a form of two packed rows as one slot of the product of the two rows and a
packed row of moments (`OperatorKernel.rowForm`). Which sum of the entries of the three rows is
this integer, and how far is it from the moment form of the exact rows?

## The idea

A packed row is the value of the polynomial of its entries at `2 ^ W`, so the product of three
packed rows is the packed row of the convolution of the three rows of entries, as long as every
entry of the convolution fits a slot. For rows of at most `2 Tx + 1` and `2 Ty + 1` entries and
a moment row of `2 Tm + 1` entries with `Tx + Ty ≤ Tm`, the slot `Tm + Tx + Ty` of the product
collects every pair of entries of the two rows: the pair `(i, j)` meets the moment at the slot
`Tm + Tx + Ty - i - j`, which lies in the moment row. The entries fit a slot when the product of
the sums of absolute values of the two rows and of a bound of the moments is below `2 ^ (W - 1)`.

The integer is then a double sum `∑_{i,j} c_i d_j u_k` of the same shape as the exact form
`∑_{i,j} x_i y_j ν (i + j - Tx - Ty)`. Divided by the grids it differs from the exact form by at
most the bound of a bilinear form whose two rows and whose kernel are perturbed. The moments of
the program are the moments of the sine rule only at the even frequencies; at an odd frequency
they are other numbers. This costs nothing: the exact rows have entries at the slots of one
parity only, so at every pair `(i, j)` with `x_i y_j ≠ 0` the frequency is even, and the bound of
the bilinear form asks for the distance of the two kernels at these pairs only. No parity and no
symmetry of the integer rows is used.

## Main results

* `abs_zConv_le_sum_mul` (scope: all rows): an entry of a convolution is at most the sum of the
  absolute values of the first row times a bound of the entries of the second.
* `zSlot_mul_mul` (scope: all widths `W > 0`, all rows of `n ≤ 2 Tx + 1` and `m ≤ 2 Ty + 1`
  entries, all rows of `2 Tm + 1` moments, `Tx + Ty ≤ Tm`, entries that fit): the slot
  `Tm + Tx + Ty` of the product of the three packed rows is
  `∑_{i < n} ∑_{j < m} c_i d_j u_{Tm + Tx + Ty - i - j}`.
* `OperatorKernel.rowForm_eq_zSlot`, `OperatorKernel.rowForm_zPack` (scope: all program
  records): the same for the form of the program, with its moment row.
* `formErr`, `formErr_le_formErr`, `abs_bilinear_rect_sub_le_of_near` (scope: all rows on two
  windows, all kernels): two double sums whose rows are within `δ₁`, `δ₂` slot by slot and whose
  kernels are within `ε` where the second pair of rows is not zero differ by at most
  `n δ₁ S₂ + (S₁ + n δ₁) m δ₂ + ε (S₁ + n δ₁) (S₂ + m δ₂)`, with the sizes `S₁`, `S₂` of the
  first pair of rows. The bound is monotone in its five real arguments.
* `stored_enclosure` (scope: all integers): a form in `(2^r (s - 1), 2^r s]` whose quotient by
  `2^e` is within `E` of `t` gives `(s - 1) / 2^(e - r) - E < t ≤ s / 2^(e - r) + E`.
* `OperatorKernel.MomentSpec`, `OperatorKernel.abs_rowForm_sub_le` (scope: all program records
  with a packed row of rounded moments, all exact rows with a parity, all integer rows): the
  form of the program over `2^(2g + r₀)` is within `formErr` of `a b` times the exact form.
* `OperatorKernel.abs_velForm_sub_le`, `abs_pressForm_sub_le`, `abs_mixForm_sub_le` (scope: all
  program records, all profiles, all even fields, all tables of the class, all `β`): the three
  numbers of `formsOf` over `2^(2g + r₀)` are within `3 formErr`, `2 formErr`, `2 formErr` of
  `a² velRowForm`, `b² pressRowForm`, `a b mixRowForm`, for integer rows within `δ` of `a` times
  the velocity rows and `b` times the pressure rows on the grid `2^-g`.

## Relations

Uses SymLean's `zPack_mul'`, `zPack_mul`, `zPack_extend`, `zConv_eq_zero_of_le`
(`CAS/Numerics/PackedSignedRows.lean`); `FiniteRank.Laurent.zSlot_zPack`
(`Exact/Transport/RowSpec.lean`); level 8's `Ball.zConv_eq_sum_fst`
(`Ball/QGram/NodeSound.lean`) and `Ball.sum_abs_zConv_le` (`Ball/QGram/NodeRounding.lean`);
`OperatorKernel.rowForm`, `formSlots`, `formsOf` (`Exact/InverseResidual/
OperatorRowPrograms.lean`); `PDE.Analysis.abs_bilinear_rect_sub_le`
(`Upstream/PDEAtlas/Analysis/Matrix/BilinearRect.lean`), the form on two windows of PDEAtlas's
`abs_bilinear_sub_le`, which level 8 uses in the same way in
`Determinant.EnergyKernel.abs_laurentGram_sub_gram_le` (`Determinant/EnergyGram.lean`);
`sum_abs_le_of_near` (`RowPerturbation.lean`); `velRowForm_eq_sum`, `pressRowForm_eq_sum`,
`mixRowForm_eq_sum`, `quarterSinLaurentMoment_neg` (`OperatorRowMoments.lean`);
`EvenResidual.evVelRow_shape`, `evPressRow0_shape`, `evPressRow1_shape` for the parities.
`abs_zConv_le_sum_mul` is the form of SymLean's `abs_zConv_le` with a sum in place of `n` times
a bound of the entries; it is a candidate for SymLean. `abs_bilinear_rect_sub_le_of_near` and
`sum_abs_intCast_div_le` are general and are candidates for PDEAtlas. The inequalities of a
stored integer that `stored_enclosure` starts from are `OperatorKernel.opRowCheck_stored`
(`OperatorCheckSpec.lean`).

## What stays open

The hypotheses are not proved here: that the rows of the program are packed rows of integers
within `δ` of the exact rows (the leaves and the expressions of the program), their sizes (the
guards of the check), and `MomentSpec` for the moment row of a record. The sum over the rows of
the mesh is in `OperatorTotal.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open Finset CAS.Numerics
open NavierStokes.Nonuniqueness.Ball (zConv_eq_sum_fst sum_abs_zConv_le)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (zSlot_zPack)
open PDE.Analysis (quarterSinLaurentMoment HasLaurentParity TrigPoly2 abs_bilinear_rect_sub_le)
open NavierStokes.SpectralProfile (CandidateCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients)
open NavierStokes.Nonuniqueness.EvenResidual (TableRows evVelRow evVelRow_shape evParity
  evPressRow0 evPressRow1 evPressRow0_shape evPressRow1_shape)

/-! ### Integers: a slot of the product of three packed rows -/

/-- **An entry of a convolution against the sum of the first row.** If every entry of the
second row is at most `B` in absolute value, every entry of the convolution is at most
`(∑_{i < n} |c i|) B` in absolute value. -/
theorem abs_zConv_le_sum_mul {n m : ℕ} {c d : ℕ → ℤ} {B : ℤ} (hB : 0 ≤ B)
    (hd : ∀ j < m, |d j| ≤ B) (q : ℕ) :
    |zConv n m c d q| ≤ (∑ i ∈ range n, |c i|) * B := by
  unfold zConv
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  by_cases hiq : i ≤ q
  · have hcond : ∀ j, (i + j = q) ↔ (q - i = j) := fun j ↦ by omega
    simp_rw [hcond]
    rw [sum_ite_eq]
    split_ifs with hm
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hd _ (mem_range.mp hm)) (abs_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (abs_nonneg (c i)) hB
  · rw [sum_eq_zero fun j _ ↦ by rw [ite_eq_right_iff]; intro h; omega, abs_zero]
    exact mul_nonneg (abs_nonneg (c i)) hB

/-- **The slot `Tm + Tx + Ty` of the product of two packed rows and a packed row of moments.**
For rows of `n ≤ 2 Tx + 1` entries `c` and `m ≤ 2 Ty + 1` entries `d`, a row of `2 Tm + 1`
moments `u` with `Tx + Ty ≤ Tm`, sums of absolute values `∑ |c i| ≤ Sx`, `∑ |d j| ≤ Sy`, moments
`|u k| ≤ U` and `Sx Sy U < 2 ^ (W - 1)`: read with `2 (Tm + Tx + Ty) + 4` slots, the slot
`Tm + Tx + Ty` of the product of the three packed rows is
`∑_{i < n} ∑_{j < m} c i * d j * u (Tm + Tx + Ty - i - j)`. -/
theorem zSlot_mul_mul {W n m Tm Tx Ty : ℕ} {c d u : ℕ → ℤ} {Sx Sy U : ℤ} (hW : 0 < W)
    (hn : n ≤ 2 * Tx + 1) (hm : m ≤ 2 * Ty + 1) (hT : Tx + Ty ≤ Tm)
    (hc : ∑ i ∈ range n, |c i| ≤ Sx) (hd : ∑ j ∈ range m, |d j| ≤ Sy)
    (hu : ∀ k < 2 * Tm + 1, |u k| ≤ U) (hfit : Sx * Sy * U < 2 ^ (W - 1)) :
    zSlot W (2 * (Tm + Tx + Ty) + 4) (Tm + Tx + Ty)
        (zPack W n c * zPack W m d * zPack W (2 * Tm + 1) u) =
      ∑ i ∈ range n, ∑ j ∈ range m, c i * d j * u (Tm + Tx + Ty - i - j) := by
  have hSx : 0 ≤ Sx := (sum_nonneg fun i _ ↦ abs_nonneg (c i)).trans hc
  have hU : 0 ≤ U := (abs_nonneg (u 0)).trans (hu 0 (by omega))
  -- the product of the three rows as one packed row
  have hprod : zPack W n c * zPack W m d * zPack W (2 * Tm + 1) u =
      zPack W (2 * (Tm + Tx + Ty) + 4)
        (zConv (n + m - 1) (2 * Tm + 1) (zConv n m c d) u) := by
    rw [zPack_mul', zPack_mul,
      zPack_extend (n := n + m - 1 + (2 * Tm + 1)) (N := 2 * (Tm + Tx + Ty) + 4) (by omega)
        fun q hq _ ↦ zConv_eq_zero_of_le (zConv n m c d) u (by omega)]
  -- its entries fit their slots
  have hb : ∀ q, |zConv (n + m - 1) (2 * Tm + 1) (zConv n m c d) u q| ≤ Sx * Sy * U := by
    intro q
    calc |zConv (n + m - 1) (2 * Tm + 1) (zConv n m c d) u q|
        ≤ (∑ p ∈ range (n + m - 1), |zConv n m c d p|) * U :=
          abs_zConv_le_sum_mul hU hu q
      _ ≤ ((∑ i ∈ range n, |c i|) * ∑ j ∈ range m, |d j|) * U :=
          mul_le_mul_of_nonneg_right (sum_abs_zConv_le n m (n + m - 1) c d) hU
      _ ≤ Sx * Sy * U :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hc hd (sum_nonneg fun j _ ↦ abs_nonneg (d j)) hSx) hU
  have hfits : ZFits W (2 * (Tm + Tx + Ty) + 4)
      (zConv (n + m - 1) (2 * Tm + 1) (zConv n m c d) u) := by
    intro q _
    have h := abs_le.mp (hb q)
    constructor <;> linarith [h.1, h.2]
  rw [hprod, zSlot_zPack hW hfits (by omega),
    zConv_eq_sum_fst (n := n + m - 1) (m := 2 * Tm + 1) (q := Tm + Tx + Ty) (zConv n m c d) u
      (by omega) (by omega)]
  -- the entries of the product of the two rows, pair by pair
  have hterm : ∀ p ∈ range (n + m - 1), zConv n m c d p * u (Tm + Tx + Ty - p) =
      ∑ i ∈ range n, ∑ j ∈ range m,
        if i + j = p then c i * d j * u (Tm + Tx + Ty - i - j) else 0 := by
    intro p _
    unfold zConv
    rw [sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases h : i + j = p
    · rw [ite_eq_left h, ite_eq_left h, ← h, Nat.sub_sub]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  rw [sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hi hj
  rw [sum_ite_eq, ite_eq_left (mem_range.2 (by omega))]

namespace OperatorKernel

/-- The form of the program is the slot `Tm + Tx + Ty` of the product of the two rows and the
moment row of the record, read with `2 (Tm + Tx + Ty) + 4` slots. -/
theorem rowForm_eq_zSlot (K : OperatorKernel) (Tx Ty : ℕ) (x y : ℤ) :
    K.rowForm Tx Ty x y =
      zSlot K.W (2 * (K.Tm + Tx + Ty) + 4) (K.Tm + Tx + Ty) (x * y * K.moment) := rfl

/-- **The form of the program of two packed rows.** For a record whose moment row is the packed
row of `2 Tm + 1` moments `u`, rows of `n ≤ 2 Tx + 1` entries `c` and `m ≤ 2 Ty + 1` entries `d`
with `Tx + Ty ≤ Tm`, `∑ |c i| ≤ Sx`, `∑ |d j| ≤ Sy`, `|u k| ≤ U` and `Sx Sy U < 2 ^ (W - 1)`:
`K.rowForm Tx Ty` of the two packed rows is
`∑_{i < n} ∑_{j < m} c i * d j * u (Tm + Tx + Ty - i - j)`. -/
theorem rowForm_zPack (K : OperatorKernel) {n m Tx Ty : ℕ} {c d u : ℕ → ℤ} {Sx Sy U : ℤ}
    (hW : 0 < K.W) (hn : n ≤ 2 * Tx + 1) (hm : m ≤ 2 * Ty + 1) (hT : Tx + Ty ≤ K.Tm)
    (hμ : K.moment = zPack K.W (2 * K.Tm + 1) u) (hc : ∑ i ∈ range n, |c i| ≤ Sx)
    (hd : ∑ j ∈ range m, |d j| ≤ Sy) (hu : ∀ k < 2 * K.Tm + 1, |u k| ≤ U)
    (hfit : Sx * Sy * U < 2 ^ (K.W - 1)) :
    K.rowForm Tx Ty (zPack K.W n c) (zPack K.W m d) =
      ∑ i ∈ range n, ∑ j ∈ range m, c i * d j * u (K.Tm + Tx + Ty - i - j) := by
  rw [rowForm_eq_zSlot, hμ]
  exact zSlot_mul_mul hW hn hm hT hc hd hu hfit

end OperatorKernel

/-! ### Reals: a double sum on two windows, rows and kernel perturbed -/

/-- The bound of the difference of two double sums `∑_{i<n} ∑_{j<m} φ_i ψ_j ν_{ij}`: rows
within `δ₁` and `δ₂` slot by slot, the first pair of rows of sizes at most `S₁` and `S₂`,
kernels within `ε`. -/
def formErr (n m : ℕ) (δ₁ δ₂ S₁ S₂ ε : ℝ) : ℝ :=
  n * δ₁ * S₂ + (S₁ + n * δ₁) * (m * δ₂) + ε * ((S₁ + n * δ₁) * (S₂ + m * δ₂))

/-- The bound `formErr` is monotone in the two distances, the two sizes and the distance of the
kernels, as long as these are not negative. -/
theorem formErr_le_formErr {n m : ℕ} {δ₁ δ₂ S₁ S₂ ε δ₁' δ₂' S₁' S₂' ε' : ℝ} (h1 : 0 ≤ δ₁)
    (h2 : 0 ≤ δ₂) (h3 : 0 ≤ S₁) (h4 : 0 ≤ S₂) (h5 : 0 ≤ ε) (g1 : δ₁ ≤ δ₁') (g2 : δ₂ ≤ δ₂')
    (g3 : S₁ ≤ S₁') (g4 : S₂ ≤ S₂') (g5 : ε ≤ ε') :
    formErr n m δ₁ δ₂ S₁ S₂ ε ≤ formErr n m δ₁' δ₂' S₁' S₂' ε' := by
  have a1 : (n : ℝ) * δ₁ ≤ n * δ₁' := mul_le_mul_of_nonneg_left g1 (Nat.cast_nonneg n)
  have a2 : (m : ℝ) * δ₂ ≤ m * δ₂' := mul_le_mul_of_nonneg_left g2 (Nat.cast_nonneg m)
  have p1 : 0 ≤ (n : ℝ) * δ₁ := mul_nonneg (Nat.cast_nonneg n) h1
  have p2 : 0 ≤ (m : ℝ) * δ₂ := mul_nonneg (Nat.cast_nonneg m) h2
  have b1 : S₁ + n * δ₁ ≤ S₁' + n * δ₁' := add_le_add g3 a1
  have b2 : S₂ + m * δ₂ ≤ S₂' + m * δ₂' := add_le_add g4 a2
  have q1 : 0 ≤ S₁ + n * δ₁ := add_nonneg h3 p1
  have q2 : 0 ≤ S₂ + m * δ₂ := add_nonneg h4 p2
  have t1 : (n : ℝ) * δ₁ * S₂ ≤ n * δ₁' * S₂' := mul_le_mul a1 g4 h4 (p1.trans a1)
  have t2 : (S₁ + n * δ₁) * (m * δ₂) ≤ (S₁' + n * δ₁') * (m * δ₂') :=
    mul_le_mul b1 a2 p2 (q1.trans b1)
  have t3 : ε * ((S₁ + n * δ₁) * (S₂ + m * δ₂)) ≤ ε' * ((S₁' + n * δ₁') * (S₂' + m * δ₂')) :=
    mul_le_mul g5 (mul_le_mul b1 b2 q2 (q1.trans b1)) (mul_nonneg q1 q2) (h5.trans g5)
  unfold formErr
  exact add_le_add (add_le_add t1 t2) t3

/-- **A double sum on two windows from distances and sizes.** Let the rows `φ`, `φ'` be within
`δ₁` on `n` slots and `ψ`, `ψ'` within `δ₂` on `m` slots, let `φ` and `ψ` have sizes at most
`S₁` and `S₂`, let `|ν i j| ≤ 1`, and let `ν'` be within `ε` of `ν` at the pairs with
`φ' i * ψ' j ≠ 0`. Then `∑_{i<n} ∑_{j<m} φ_i ψ_j ν_{ij}` and `∑_{i<n} ∑_{j<m} φ'_i ψ'_j ν'_{ij}`
differ by at most `formErr n m δ₁ δ₂ S₁ S₂ ε`. -/
theorem abs_bilinear_rect_sub_le_of_near {n m : ℕ} {φ ψ φ' ψ' : ℕ → ℝ} {ν ν' : ℕ → ℕ → ℝ}
    {δ₁ δ₂ S₁ S₂ ε : ℝ} (hφ : ∀ i < n, |φ i - φ' i| ≤ δ₁) (hψ : ∀ j < m, |ψ j - ψ' j| ≤ δ₂)
    (hS₁ : ∑ i ∈ range n, |φ i| ≤ S₁) (hS₂ : ∑ j ∈ range m, |ψ j| ≤ S₂)
    (hν : ∀ i < n, ∀ j < m, |ν i j| ≤ 1)
    (hνν : ∀ i < n, ∀ j < m, φ' i * ψ' j ≠ 0 → |ν i j - ν' i j| ≤ ε) (hε : 0 ≤ ε) :
    |∑ i ∈ range n, ∑ j ∈ range m, φ i * ψ j * ν i j -
        ∑ i ∈ range n, ∑ j ∈ range m, φ' i * ψ' j * ν' i j| ≤ formErr n m δ₁ δ₂ S₁ S₂ ε := by
  have hφ' : ∀ i < n, |φ' i - φ i| ≤ δ₁ := fun i hi ↦ by
    rw [abs_sub_comm]
    exact hφ i hi
  have hψ' : ∀ j < m, |ψ' j - ψ j| ≤ δ₂ := fun j hj ↦ by
    rw [abs_sub_comm]
    exact hψ j hj
  have h1 : ∑ i ∈ range n, |φ i - φ' i| ≤ n * δ₁ := by
    calc ∑ i ∈ range n, |φ i - φ' i| ≤ ∑ _i ∈ range n, δ₁ :=
          sum_le_sum fun i hi ↦ hφ i (mem_range.mp hi)
      _ = n * δ₁ := by rw [sum_const, card_range, nsmul_eq_mul]
  have h2 : ∑ j ∈ range m, |ψ j - ψ' j| ≤ m * δ₂ := by
    calc ∑ j ∈ range m, |ψ j - ψ' j| ≤ ∑ _j ∈ range m, δ₂ :=
          sum_le_sum fun j hj ↦ hψ j (mem_range.mp hj)
      _ = m * δ₂ := by rw [sum_const, card_range, nsmul_eq_mul]
  have h3 : ∑ i ∈ range n, |φ' i| ≤ S₁ + n * δ₁ := sum_abs_le_of_near hφ' hS₁
  have h4 : ∑ j ∈ range m, |ψ' j| ≤ S₂ + m * δ₂ := sum_abs_le_of_near hψ' hS₂
  have p1 : 0 ≤ ∑ i ∈ range n, |φ i - φ' i| := sum_nonneg fun _ _ ↦ abs_nonneg _
  have p2 : 0 ≤ ∑ j ∈ range m, |ψ j| := sum_nonneg fun _ _ ↦ abs_nonneg _
  have p3 : 0 ≤ ∑ i ∈ range n, |φ' i| := sum_nonneg fun _ _ ↦ abs_nonneg _
  have p4 : 0 ≤ ∑ j ∈ range m, |ψ j - ψ' j| := sum_nonneg fun _ _ ↦ abs_nonneg _
  have p5 : 0 ≤ ∑ j ∈ range m, |ψ' j| := sum_nonneg fun _ _ ↦ abs_nonneg _
  have t1 : (∑ i ∈ range n, |φ i - φ' i|) * (∑ j ∈ range m, |ψ j|) ≤ n * δ₁ * S₂ :=
    mul_le_mul h1 hS₂ p2 (p1.trans h1)
  have t2 : (∑ i ∈ range n, |φ' i|) * (∑ j ∈ range m, |ψ j - ψ' j|) ≤
      (S₁ + n * δ₁) * (m * δ₂) := mul_le_mul h3 h2 p4 (p3.trans h3)
  have t3 : ε * ((∑ i ∈ range n, |φ' i|) * (∑ j ∈ range m, |ψ' j|)) ≤
      ε * ((S₁ + n * δ₁) * (S₂ + m * δ₂)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 p5 (p3.trans h3)) hε
  refine (abs_bilinear_rect_sub_le φ ψ φ' ψ' ν ν' hν hνν hε).trans ?_
  unfold formErr
  exact add_le_add (add_le_add t1 t2) t3

/-- The size of a row of integers on the grid `2 ^ -g`: if `∑_{i < n} |c i| ≤ S`, the row
`c i / 2 ^ g` has size at most `S / 2 ^ g`. -/
theorem sum_abs_intCast_div_le {n g : ℕ} {c : ℕ → ℤ} {S : ℤ} (h : ∑ i ∈ range n, |c i| ≤ S) :
    ∑ i ∈ range n, |(c i : ℝ) / 2 ^ g| ≤ (S : ℝ) / 2 ^ g := by
  have hg : (0 : ℝ) < 2 ^ g := by positivity
  have h1 : ∑ i ∈ range n, |(c i : ℝ) / 2 ^ g| = ((∑ i ∈ range n, |c i| : ℤ) : ℝ) / 2 ^ g := by
    rw [Int.cast_sum, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [abs_div, abs_of_pos hg, Int.cast_abs]
  rw [h1]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr h) hg.le

/-- Three quotients less a multiple of three numbers, from the three differences. -/
private theorem abs_three_sub_le {x₀ x₁ x₂ y₀ y₁ y₂ D c E : ℝ} (h₀ : |x₀ / D - c * y₀| ≤ E)
    (h₁ : |x₁ / D - c * y₁| ≤ E) (h₂ : |x₂ / D - c * y₂| ≤ E) :
    |(x₀ - x₁ - x₂) / D - c * (y₀ - y₁ - y₂)| ≤ 3 * E := by
  have e : (x₀ - x₁ - x₂) / D - c * (y₀ - y₁ - y₂) =
      (x₀ / D - c * y₀) - (x₁ / D - c * y₁) - (x₂ / D - c * y₂) := by ring
  obtain ⟨l₀, u₀⟩ := abs_le.mp h₀
  obtain ⟨l₁, u₁⟩ := abs_le.mp h₁
  obtain ⟨l₂, u₂⟩ := abs_le.mp h₂
  rw [e, abs_le]
  constructor <;> linarith

/-- Two quotients less a multiple of two numbers, from the two differences. -/
private theorem abs_two_sub_le {x₀ x₁ y₀ y₁ D c E : ℝ} (h₀ : |x₀ / D - c * y₀| ≤ E)
    (h₁ : |x₁ / D - c * y₁| ≤ E) : |(x₀ - x₁) / D - c * (y₀ - y₁)| ≤ 2 * E := by
  have e : (x₀ - x₁) / D - c * (y₀ - y₁) = (x₀ / D - c * y₀) - (x₁ / D - c * y₁) := by ring
  obtain ⟨l₀, u₀⟩ := abs_le.mp h₀
  obtain ⟨l₁, u₁⟩ := abs_le.mp h₁
  rw [e, abs_le]
  constructor <;> linarith

/-- **A form between two numbers read from its stored integer.** Let the integer `V` lie in
`(2 ^ r (s - 1), 2 ^ r s]`, let `r ≤ e`, and let `V / 2 ^ e` be within `E` of the real number
`t`. Then `(s - 1) / 2 ^ (e - r) - E < t ≤ s / 2 ^ (e - r) + E`. -/
theorem stored_enclosure {r e : ℕ} {V s : ℤ} {t E : ℝ} (hle : V ≤ 2 ^ r * s)
    (hlt : 2 ^ r * (s - 1) < V) (hr : r ≤ e) (hE : |(V : ℝ) / 2 ^ e - t| ≤ E) :
    ((s : ℝ) - 1) / 2 ^ (e - r) - E < t ∧ t ≤ (s : ℝ) / 2 ^ (e - r) + E := by
  obtain ⟨l, u⟩ := abs_le.mp hE
  have hp : (2 : ℝ) ^ e = 2 ^ r * 2 ^ (e - r) := by rw [← pow_add, Nat.add_sub_of_le hr]
  have h3 : (0 : ℝ) < 2 ^ r := by positivity
  have he : (0 : ℝ) < 2 ^ e := by positivity
  have c1 : (V : ℝ) ≤ 2 ^ r * s := by exact_mod_cast hle
  have c2 : (2 : ℝ) ^ r * ((s : ℝ) - 1) < V := by exact_mod_cast hlt
  have q1 : (2 : ℝ) ^ r * s / 2 ^ e = (s : ℝ) / 2 ^ (e - r) := by
    rw [hp, mul_div_mul_left _ _ h3.ne']
  have q2 : (2 : ℝ) ^ r * ((s : ℝ) - 1) / 2 ^ e = ((s : ℝ) - 1) / 2 ^ (e - r) := by
    rw [hp, mul_div_mul_left _ _ h3.ne']
  have d1 : (V : ℝ) / 2 ^ e ≤ (s : ℝ) / 2 ^ (e - r) := by
    rw [← q1]
    exact div_le_div_of_nonneg_right c1 he.le
  have d2 : ((s : ℝ) - 1) / 2 ^ (e - r) < (V : ℝ) / 2 ^ e := by
    rw [← q2]
    exact div_lt_div_of_pos_right c2 he
  exact ⟨by linarith, by linarith⟩

namespace OperatorKernel

/-! ### The moment row of a record -/

/-- **The moment row of a program record is a packed row of rounded moments.** The integers `u`
are its `2 Tm + 1` entries, on the grid `2 ^ -r₀`. At the slots `k` with `k - Tm` even, `u k`
over `2 ^ r₀` is within `η` of the moment of the sine rule at the frequency `k - Tm`. At the
other slots only the size is known. -/
structure MomentSpec (K : OperatorKernel) (u : ℕ → ℤ) (r₀ : ℕ) (η : ℝ) : Prop where
  /-- The moment row is the packed row of the `2 Tm + 1` integers `u`. -/
  pack : K.moment = zPack K.W (2 * K.Tm + 1) u
  /-- Every moment is at most `2 ^ r₀` in absolute value. -/
  size : ∀ k < 2 * K.Tm + 1, |u k| ≤ 2 ^ r₀
  /-- At the slots `k` with `k - Tm` even, the moment over `2 ^ r₀` is within `η` of the moment
  of the sine rule at the frequency `k - Tm`. -/
  near : ∀ k < 2 * K.Tm + 1, (k + K.Tm) % 2 = 0 →
    |(u k : ℝ) / 2 ^ r₀ - quarterSinLaurentMoment ((k : ℤ) - K.Tm)| ≤ η

/-! ### One form of the program against the exact form -/

/-- **The form of the program of two integer rows against the exact form.** Let the moment row
of the record be a packed row of rounded moments (`MomentSpec`, grid `2 ^ -r₀`, distance `η`).
Let `x`, `y` be real rows on the windows `Tx`, `Ty`, `Tx + Ty ≤ Tm`, with entries at the slots
of the parities `rx`, `ry` only, `rx + ry + Tx + Ty` even. Let the integers `c i`, `d j` over
`2 ^ g` be within `δx`, `δy` of `a x i`, `b y j`, with `∑ |c i| ≤ Sx`, `∑ |d j| ≤ Sy` and
`Sx Sy 2 ^ r₀ < 2 ^ (W - 1)`. Then the form of the program of the two packed rows, over
`2 ^ (2g + r₀)`, is within `formErr (2 Tx + 1) (2 Ty + 1) δx δy (Sx / 2 ^ g) (Sy / 2 ^ g) η` of
`a b ∑_{i,j} x_i y_j ν (i + j - cen)`, where `cen = Tx + Ty` and `ν` is the moment of the sine
rule. -/
theorem abs_rowForm_sub_le (K : OperatorKernel) {Tx Ty r₀ g rx ry : ℕ} {c d u : ℕ → ℤ}
    {x y : ℕ → ℝ} {Sx Sy cen : ℤ} {a b δx δy η : ℝ} (hW : 0 < K.W) (hT : Tx + Ty ≤ K.Tm)
    (hcen : cen = (Tx : ℤ) + Ty) (hm : K.MomentSpec u r₀ η) (hx : HasLaurentParity rx x)
    (hy : HasLaurentParity ry y) (hpar : (rx + ry + Tx + Ty) % 2 = 0)
    (hc : ∀ i < 2 * Tx + 1, |(c i : ℝ) / 2 ^ g - a * x i| ≤ δx)
    (hd : ∀ j < 2 * Ty + 1, |(d j : ℝ) / 2 ^ g - b * y j| ≤ δy)
    (hSx : ∑ i ∈ range (2 * Tx + 1), |c i| ≤ Sx) (hSy : ∑ j ∈ range (2 * Ty + 1), |d j| ≤ Sy)
    (hfit : Sx * Sy * 2 ^ r₀ < 2 ^ (K.W - 1)) :
    |(K.rowForm Tx Ty (zPack K.W (2 * Tx + 1) c) (zPack K.W (2 * Ty + 1) d) : ℝ) /
          2 ^ (2 * g + r₀) -
        a * b * ∑ i ∈ range (2 * Tx + 1), ∑ j ∈ range (2 * Ty + 1),
          x i * y j * quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - cen)| ≤
      formErr (2 * Tx + 1) (2 * Ty + 1) δx δy ((Sx : ℝ) / 2 ^ g) ((Sy : ℝ) / 2 ^ g) η := by
  subst hcen
  have hr : (0 : ℝ) < 2 ^ r₀ := by positivity
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hm.near K.Tm (by omega) (by omega))
  -- the integer of the program as a double sum of real numbers
  have hR : (K.rowForm Tx Ty (zPack K.W (2 * Tx + 1) c) (zPack K.W (2 * Ty + 1) d) : ℝ) /
        2 ^ (2 * g + r₀) =
      ∑ i ∈ range (2 * Tx + 1), ∑ j ∈ range (2 * Ty + 1),
        (c i : ℝ) / 2 ^ g * ((d j : ℝ) / 2 ^ g) *
          ((u (K.Tm + Tx + Ty - i - j) : ℝ) / 2 ^ r₀) := by
    rw [K.rowForm_zPack hW le_rfl le_rfl hT hm.pack hSx hSy hm.size hfit]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [show (2 : ℝ) ^ (2 * g + r₀) = 2 ^ g * 2 ^ g * 2 ^ r₀ by rw [pow_add, two_mul, pow_add]]
    field_simp
  -- the factors of the exact rows
  have hsum : ∑ i ∈ range (2 * Tx + 1), ∑ j ∈ range (2 * Ty + 1),
        a * x i * (b * y j) * quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - ((Tx : ℤ) + Ty)) =
      a * b * ∑ i ∈ range (2 * Tx + 1), ∑ j ∈ range (2 * Ty + 1),
        x i * y j * quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - ((Tx : ℤ) + Ty)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  -- the moments of the program are at most 1 on their grid
  have hν : ∀ i < 2 * Tx + 1, ∀ j < 2 * Ty + 1,
      |(u (K.Tm + Tx + Ty - i - j) : ℝ) / 2 ^ r₀| ≤ 1 := by
    intro i _ j _
    have h1 : |(u (K.Tm + Tx + Ty - i - j) : ℝ)| ≤ 2 ^ r₀ := by
      exact_mod_cast hm.size (K.Tm + Tx + Ty - i - j) (by omega)
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact h1
  -- and within `η` of the exact moments where both exact entries are not zero
  have hνν : ∀ i < 2 * Tx + 1, ∀ j < 2 * Ty + 1, a * x i * (b * y j) ≠ 0 →
      |(u (K.Tm + Tx + Ty - i - j) : ℝ) / 2 ^ r₀ -
        quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - ((Tx : ℤ) + Ty))| ≤ η := by
    intro i hi j hj hne
    have hxi : i % 2 = rx := hx i (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have hyj : j % 2 = ry := hy j (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
    have h := hm.near (K.Tm + Tx + Ty - i - j) (by omega) (by omega)
    have e : ((K.Tm + Tx + Ty - i - j : ℕ) : ℤ) - (K.Tm : ℤ) =
        -(((i + j : ℕ) : ℤ) - ((Tx : ℤ) + Ty)) := by omega
    rw [e, quarterSinLaurentMoment_neg] at h
    exact h
  rw [hR, ← hsum]
  exact abs_bilinear_rect_sub_le_of_near
    (φ := fun i ↦ (c i : ℝ) / 2 ^ g) (ψ := fun j ↦ (d j : ℝ) / 2 ^ g)
    (φ' := fun i ↦ a * x i) (ψ' := fun j ↦ b * y j)
    (ν := fun i j ↦ (u (K.Tm + Tx + Ty - i - j) : ℝ) / 2 ^ r₀)
    (ν' := fun i j ↦ quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - ((Tx : ℤ) + Ty)))
    hc hd (sum_abs_intCast_div_le hSx) (sum_abs_intCast_div_le hSy) hν hνν hη0

/-! ### The windows of the program and the three numbers of `formsOf` -/

/-- The half window of a velocity row is `2L + 2K + 1`. -/
theorem tX_eq (K : OperatorKernel) : K.tX = 2 * K.L + 2 * K.K + 1 := by
  simp only [tX, Nat.add_eq, Nat.mul_eq]
  omega

/-- The half window of a pressure row is `2L`. -/
theorem tY_eq (K : OperatorKernel) : K.tY = 2 * K.L := rfl

/-- A velocity row has `2 (2L + 2K + 1) + 1` slots. -/
theorem nX_eq (K : OperatorKernel) : K.nX = 2 * (2 * K.L + 2 * K.K + 1) + 1 := by
  simp only [nX, Nat.add_eq, Nat.mul_eq]
  omega

/-- A pressure row has `2 (2L) + 1` slots. -/
theorem nA_eq (K : OperatorKernel) : K.nA = 2 * (2 * K.L) + 1 := by
  simp only [nA, Nat.add_eq, Nat.mul_eq]
  omega

/-- The first number of `formsOf`: the form of the radial velocity row with itself less those
of the polar and of the azimuthal row. -/
theorem formsOf_fst (K : OperatorKernel) (x0 x1 x2 y0 y1 : ℤ) :
    (K.formsOf x0 x1 x2 y0 y1).1 =
      K.rowForm K.tX K.tX x0 x0 - K.rowForm K.tX K.tX x1 x1 - K.rowForm K.tX K.tX x2 x2 := rfl

/-- The second number of `formsOf`: the form of the radial pressure row with itself less that
of the polar row. -/
theorem formsOf_snd_fst (K : OperatorKernel) (x0 x1 x2 y0 y1 : ℤ) :
    (K.formsOf x0 x1 x2 y0 y1).2.1 =
      K.rowForm K.tY K.tY y0 y0 - K.rowForm K.tY K.tY y1 y1 := rfl

/-- The third number of `formsOf`: the form of the radial velocity row with the radial pressure
row less that of the polar rows. -/
theorem formsOf_snd_snd (K : OperatorKernel) (x0 x1 x2 y0 y1 : ℤ) :
    (K.formsOf x0 x1 x2 y0 y1).2.2 =
      K.rowForm K.tX K.tY x0 y0 - K.rowForm K.tX K.tY x1 y1 := rfl

/-! ### The three forms of a field -/

/-- **The form `V` of the program against the exact form.** Let the record have the sizes
`L`, `Kp` of the field `B` and of the profile `A`, a moment row of rounded moments
(`MomentSpec`), and `2 (2L + 2Kp + 1) ≤ Tm`. Let `pr` be the rows of a table of the class. If
the integers `cx k i` over `2 ^ g` are within `δ` of `a` times the velocity rows
`evVelRow B A pr k β` on the `2 (2L + 2Kp + 1) + 1` slots, with `∑_i |cx k i| ≤ S` and
`S² 2 ^ r₀ < 2 ^ (W - 1)`, then the first number of `formsOf` of the three packed rows, over
`2 ^ (2g + r₀)`, is within `3 formErr` of `a² velRowForm B A pr β`. The pressure rows of
`formsOf` are any integers. -/
theorem abs_velForm_sub_le (K : OperatorKernel) {M L N Kp : ℕ} (B : DecayingCoefficients M L)
    (A : CandidateCoefficients N Kp)
    {p : Fin 3 → TrigPoly2 (2 * N + 2 * M + 6) (2 * Kp + 2 * L + 1) ℝ}
    {pr : Fin 3 → ℝ → ℕ → ℝ} (hp : TableRows p pr) (β : ℝ) (hL : K.L = L) (hK : K.K = Kp)
    (hW : 0 < K.W) (hTm : 2 * (2 * L + 2 * Kp + 1) ≤ K.Tm) {u : ℕ → ℤ} {r₀ g : ℕ}
    {η a δ : ℝ} {S : ℤ} (hm : K.MomentSpec u r₀ η) {cx : Fin 3 → ℕ → ℤ}
    (hx : ∀ k, ∀ i < 2 * (2 * L + 2 * Kp + 1) + 1,
      |(cx k i : ℝ) / 2 ^ g - a * evVelRow B A pr k β i| ≤ δ)
    (hS : ∀ k, ∑ i ∈ range (2 * (2 * L + 2 * Kp + 1) + 1), |cx k i| ≤ S)
    (hfit : S * S * 2 ^ r₀ < 2 ^ (K.W - 1)) (y0 y1 : ℤ) :
    |((K.formsOf (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) (cx 0))
            (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) (cx 1))
            (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) (cx 2)) y0 y1).1 : ℝ) /
          2 ^ (2 * g + r₀) - a ^ 2 * velRowForm B A pr β| ≤
      3 * formErr (2 * (2 * L + 2 * Kp + 1) + 1) (2 * (2 * L + 2 * Kp + 1) + 1) δ δ
        ((S : ℝ) / 2 ^ g) ((S : ℝ) / 2 ^ g) η := by
  subst hL hK
  have key : ∀ k : Fin 3,
      |(K.rowForm (2 * K.L + 2 * K.K + 1) (2 * K.L + 2 * K.K + 1)
              (zPack K.W (2 * (2 * K.L + 2 * K.K + 1) + 1) (cx k))
              (zPack K.W (2 * (2 * K.L + 2 * K.K + 1) + 1) (cx k)) : ℝ) /
            2 ^ (2 * g + r₀) -
          a * a * ∑ i ∈ range (2 * (2 * K.L + 2 * K.K + 1) + 1),
            ∑ j ∈ range (2 * (2 * K.L + 2 * K.K + 1) + 1),
              evVelRow B A pr k β i * evVelRow B A pr k β j *
                quarterSinLaurentMoment
                  (((i + j : ℕ) : ℤ) - 2 * (2 * K.L + 2 * K.K + 1 : ℕ))| ≤
        formErr (2 * (2 * K.L + 2 * K.K + 1) + 1) (2 * (2 * K.L + 2 * K.K + 1) + 1) δ δ
          ((S : ℝ) / 2 ^ g) ((S : ℝ) / 2 ^ g) η := fun k ↦
    K.abs_rowForm_sub_le hW (by omega) (two_mul _) hm (evVelRow_shape B A hp k β).2
      (evVelRow_shape B A hp k β).2 (by omega) (hx k) (hx k) (hS k) (hS k) hfit
  rw [formsOf_fst, tX_eq, velRowForm_eq_sum, Int.cast_sub, Int.cast_sub, pow_two a]
  exact abs_three_sub_le (key 0) (key 1) (key 2)

/-- **The form `G` of the program against the exact form.** Let the record have the size `L`
of the field `B`, a moment row of rounded moments (`MomentSpec`), and `2 (2L) ≤ Tm`. If the
integers `cy0 j`, `cy1 j` over `2 ^ g` are within `δ` of `b` times the pressure rows
`evPressRow0 B β`, `evPressRow1 B β` on the `2 (2L) + 1` slots, with sums of absolute values at
most `S` and `S² 2 ^ r₀ < 2 ^ (W - 1)`, then the second number of `formsOf` of the two packed
rows, over `2 ^ (2g + r₀)`, is within `2 formErr` of `b² pressRowForm B β`. The velocity rows of
`formsOf` are any integers. -/
theorem abs_pressForm_sub_le (K : OperatorKernel) {M L : ℕ} (B : DecayingCoefficients M L)
    (β : ℝ) (hL : K.L = L) (hW : 0 < K.W) (hTm : 2 * (2 * L) ≤ K.Tm) {u : ℕ → ℤ} {r₀ g : ℕ}
    {η b δ : ℝ} {S : ℤ} (hm : K.MomentSpec u r₀ η) {cy0 cy1 : ℕ → ℤ}
    (hy0 : ∀ j < 2 * (2 * L) + 1, |(cy0 j : ℝ) / 2 ^ g - b * evPressRow0 B β j| ≤ δ)
    (hy1 : ∀ j < 2 * (2 * L) + 1, |(cy1 j : ℝ) / 2 ^ g - b * evPressRow1 B β j| ≤ δ)
    (hS0 : ∑ j ∈ range (2 * (2 * L) + 1), |cy0 j| ≤ S)
    (hS1 : ∑ j ∈ range (2 * (2 * L) + 1), |cy1 j| ≤ S)
    (hfit : S * S * 2 ^ r₀ < 2 ^ (K.W - 1)) (x0 x1 x2 : ℤ) :
    |((K.formsOf x0 x1 x2 (zPack K.W (2 * (2 * L) + 1) cy0)
            (zPack K.W (2 * (2 * L) + 1) cy1)).2.1 : ℝ) / 2 ^ (2 * g + r₀) -
          b ^ 2 * pressRowForm B β| ≤
      2 * formErr (2 * (2 * L) + 1) (2 * (2 * L) + 1) δ δ ((S : ℝ) / 2 ^ g) ((S : ℝ) / 2 ^ g)
        η := by
  subst hL
  have h0 := K.abs_rowForm_sub_le (Tx := 2 * K.L) (Ty := 2 * K.L) (a := b) (b := b)
    (cen := 2 * ((2 * K.L : ℕ) : ℤ)) hW (by omega) (two_mul _) hm (evPressRow0_shape B β).2
    (evPressRow0_shape B β).2 (by omega) hy0 hy0 hS0 hS0 hfit
  have h1 := K.abs_rowForm_sub_le (Tx := 2 * K.L) (Ty := 2 * K.L) (a := b) (b := b)
    (cen := 2 * ((2 * K.L : ℕ) : ℤ)) hW (by omega) (two_mul _) hm (evPressRow1_shape B β).2
    (evPressRow1_shape B β).2 (by omega) hy1 hy1 hS1 hS1 hfit
  rw [formsOf_snd_fst, tY_eq, pressRowForm_eq_sum, Int.cast_sub, pow_two b]
  exact abs_two_sub_le h0 h1

/-- **The form `C` of the program against the exact form.** Let the record have the sizes
`L`, `Kp` of the field `B` and of the profile `A`, a moment row of rounded moments
(`MomentSpec`), and `4L + 2Kp + 1 ≤ Tm`. Let `pr` be the rows of a table of the class. If the
integers `cx0 i`, `cx1 i` over `2 ^ g` are within `δx` of `a` times the radial and the polar
velocity row, and `cy0 j`, `cy1 j` over `2 ^ g` within `δy` of `b` times the two pressure rows,
with sums of absolute values at most `Sx` and `Sy` and `Sx Sy 2 ^ r₀ < 2 ^ (W - 1)`, then the
third number of `formsOf` of the packed rows, over `2 ^ (2g + r₀)`, is within `2 formErr` of
`a b mixRowForm B A pr β`. The azimuthal velocity row of `formsOf` is any integer. -/
theorem abs_mixForm_sub_le (K : OperatorKernel) {M L N Kp : ℕ} (B : DecayingCoefficients M L)
    (A : CandidateCoefficients N Kp)
    {p : Fin 3 → TrigPoly2 (2 * N + 2 * M + 6) (2 * Kp + 2 * L + 1) ℝ}
    {pr : Fin 3 → ℝ → ℕ → ℝ} (hp : TableRows p pr) (β : ℝ) (hL : K.L = L) (hK : K.K = Kp)
    (hW : 0 < K.W) (hTm : 4 * L + 2 * Kp + 1 ≤ K.Tm) {u : ℕ → ℤ} {r₀ g : ℕ}
    {η a b δx δy : ℝ} {Sx Sy : ℤ} (hm : K.MomentSpec u r₀ η) {cx0 cx1 cy0 cy1 : ℕ → ℤ}
    (hx0 : ∀ i < 2 * (2 * L + 2 * Kp + 1) + 1,
      |(cx0 i : ℝ) / 2 ^ g - a * evVelRow B A pr 0 β i| ≤ δx)
    (hx1 : ∀ i < 2 * (2 * L + 2 * Kp + 1) + 1,
      |(cx1 i : ℝ) / 2 ^ g - a * evVelRow B A pr 1 β i| ≤ δx)
    (hy0 : ∀ j < 2 * (2 * L) + 1, |(cy0 j : ℝ) / 2 ^ g - b * evPressRow0 B β j| ≤ δy)
    (hy1 : ∀ j < 2 * (2 * L) + 1, |(cy1 j : ℝ) / 2 ^ g - b * evPressRow1 B β j| ≤ δy)
    (hSx0 : ∑ i ∈ range (2 * (2 * L + 2 * Kp + 1) + 1), |cx0 i| ≤ Sx)
    (hSx1 : ∑ i ∈ range (2 * (2 * L + 2 * Kp + 1) + 1), |cx1 i| ≤ Sx)
    (hSy0 : ∑ j ∈ range (2 * (2 * L) + 1), |cy0 j| ≤ Sy)
    (hSy1 : ∑ j ∈ range (2 * (2 * L) + 1), |cy1 j| ≤ Sy)
    (hfit : Sx * Sy * 2 ^ r₀ < 2 ^ (K.W - 1)) (x2 : ℤ) :
    |((K.formsOf (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) cx0)
            (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) cx1) x2
            (zPack K.W (2 * (2 * L) + 1) cy0) (zPack K.W (2 * (2 * L) + 1) cy1)).2.2 : ℝ) /
          2 ^ (2 * g + r₀) - a * b * mixRowForm B A pr β| ≤
      2 * formErr (2 * (2 * L + 2 * Kp + 1) + 1) (2 * (2 * L) + 1) δx δy ((Sx : ℝ) / 2 ^ g)
        ((Sy : ℝ) / 2 ^ g) η := by
  subst hL hK
  have hp0 : HasLaurentParity 1 (evVelRow B A pr 0 β) := by
    have h := (evVelRow_shape B A hp 0 β).2
    rwa [evParity_zero] at h
  have hp1 : HasLaurentParity 1 (evVelRow B A pr 1 β) := by
    have h := (evVelRow_shape B A hp 1 β).2
    rwa [evParity_one] at h
  have hcen : (4 * (K.L : ℤ) + 2 * (K.K : ℤ) + 1) =
      ((2 * K.L + 2 * K.K + 1 : ℕ) : ℤ) + ((2 * K.L : ℕ) : ℤ) := by
    push_cast
    ring
  have h0 := K.abs_rowForm_sub_le (Tx := 2 * K.L + 2 * K.K + 1) (Ty := 2 * K.L) hW (by omega)
    hcen hm hp0 (evPressRow0_shape B β).2 (by omega) hx0 hy0 hSx0 hSy0 hfit
  have h1 := K.abs_rowForm_sub_le (Tx := 2 * K.L + 2 * K.K + 1) (Ty := 2 * K.L) hW (by omega)
    hcen hm hp1 (evPressRow1_shape B β).2 (by omega) hx1 hy1 hSx1 hSy1 hfit
  rw [formsOf_snd_snd, tX_eq, tY_eq, mixRowForm_eq_sum, Int.cast_sub]
  exact abs_two_sub_le h0 h1

end OperatorKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual
