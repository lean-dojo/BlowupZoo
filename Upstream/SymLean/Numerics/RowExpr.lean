/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.PackedSignedRows
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity.Finset

/-!
# Row expressions: the packed value, the entries and their perturbation

## Motivation

A certificate evaluates a polynomial expression of rows of coefficients (sums, integer
multiples, products, shifts) with one integer per row, and its soundness needs three facts about
the same expression: what the integer holds, which real numbers the entries stand for, and how
far these are from the entries at exact inputs. Can the three be proved once, for every
expression, in place of once for every term of every certificate?

## The idea

An expression is a term of the type `RowExpr`. It has a packed value (`pack`: integer sums and
products of the packed leaves), entries over any commutative ring (`coeff`: sums, multiples,
convolutions and shifts of the entries of the leaves, cut at the length `len` of each
subexpression), a scale (`scale`), an error (`err`) and a size (`size`). By induction on the
expression:

* the packed value is the packing of the entries (`pack_eq_zPack`), with no condition on the
  entries, because `zPack_mul` has none;
* if the integer leaves and scalars are powers of two times real ones and the two sides of
  every sum have the same scale, an integer entry is `2 ^ scale` times the real entry
  (`cast_coeff`);
* if two families of real leaves and scalars are entrywise close and the second has bounded
  sums of absolute values, the entries of the expression at the two families differ by at most
  `err`, and the sum of the absolute values of the entries at the second family is at most `size`
  (`abs_coeff_sub_le`, `sum_abs_coeff_le`). Both are explicit and monotone in the data, so a
  kernel check can evaluate them with rational numbers.

## Main results

All for every expression, every length function and all leaves and scalars (scope: all).

* `RowExpr`, `RowExpr.len`, `RowExpr.pack`, `RowExpr.coeff`, `RowExpr.scale`, `RowExpr.Scaled`,
  `RowExpr.size`, `RowExpr.err`: the expression and its seven readings.
* `RowExpr.coeff_eq_zero`: an entry at or past the length is zero.
* `RowExpr.pack_eq_zPack`: the packed value is `zPack W (len e) (coeff e)`.
* `RowExpr.cast_coeff`: integer entries are `2 ^ scale` times real entries.
* `RowExpr.abs_coeff_sub_le`, `RowExpr.sum_abs_coeff_le`, `RowExpr.abs_coeff_le`,
  `RowExpr.err_nonneg`: the perturbation bound, the size bound and its entrywise form.
* `sum_abs_conv_le`, `sum_sum_ite_add_le_right`, `sum_sum_ite_add_le_left`: the three facts
  about convolutions that the product case uses.

## Relations

`zPack`, `zPack_add`, `zPack_smul`, `zPack_mul`, `zUp_zPack`, `zPack_extend`, `zConv`
([PackedSignedRows](PackedSignedRows.lean)): the product case is `zPack_mul`, and `coeff` of a
product is `zConv` of the entries. The first user is the certificate of (4.77) of the
nonuniqueness proof of Hou, Wang and Yang in BlowupZoo
(`NavierStokes/Nonuniqueness/Exact/InverseResidual/`), whose rows are products of a series of a
stored field and a series of the profile.

## What stays open

Reading the entries back from the packed value needs that they fit their slots
(`zRestrict_zPack`, `zRound_zPack`); a bound of the integer entries from bounds of the leaves is
not stated here (`abs_zConv_le` gives the product case).
-/

@[expose] public section

namespace CAS.Numerics

open Finset

/-! ### Three facts about convolutions -/

/-- A sum over the pairs `(i, j)` with `i + j = q` of a nonnegative function of `j` is at most
its sum over `j`: every `j` meets at most one `i`. -/
theorem sum_sum_ite_add_le_right {n m q : ℕ} {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∑ i ∈ range n, ∑ j ∈ range m, (if i + j = q then f j else 0) ≤ ∑ j ∈ range m, f j := by
  rw [sum_comm]
  refine sum_le_sum fun j _ ↦ ?_
  by_cases hjq : j ≤ q
  · have hiff : ∀ i, (i + j = q) ↔ (q - j = i) := fun i ↦ by omega
    simp_rw [hiff]
    rw [sum_ite_eq]
    split_ifs
    · exact le_rfl
    · exact hf j
  · rw [sum_eq_zero fun i _ ↦ ite_eq_right (by omega)]
    exact hf j

/-- A sum over the pairs `(i, j)` with `i + j = q` of a nonnegative function of `i` is at most
its sum over `i`: every `i` meets at most one `j`. -/
theorem sum_sum_ite_add_le_left {n m q : ℕ} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ range n, ∑ j ∈ range m, (if i + j = q then f i else 0) ≤ ∑ i ∈ range n, f i := by
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hiq : i ≤ q
  · have hiff : ∀ j, (i + j = q) ↔ (q - i = j) := fun j ↦ by omega
    simp_rw [hiff]
    rw [sum_ite_eq]
    split_ifs
    · exact le_rfl
    · exact hf i
  · rw [sum_eq_zero fun j _ ↦ ite_eq_right (by omega)]
    exact hf i

/-- The sum of the absolute values of the entries of a convolution is at most the product of
the sums of the absolute values of the two rows, on every range of entries. -/
theorem sum_abs_conv_le (n m N : ℕ) (a b : ℕ → ℝ) :
    ∑ q ∈ range N, |∑ i ∈ range n, ∑ j ∈ range m, if i + j = q then a i * b j else 0| ≤
      (∑ i ∈ range n, |a i|) * ∑ j ∈ range m, |b j| := by
  calc ∑ q ∈ range N, |∑ i ∈ range n, ∑ j ∈ range m, if i + j = q then a i * b j else 0|
      ≤ ∑ q ∈ range N, ∑ i ∈ range n, ∑ j ∈ range m,
          (if i + j = q then |a i| * |b j| else 0) := by
        refine sum_le_sum fun q _ ↦ ?_
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
        split_ifs
        · exact (abs_mul _ _).le
        · simp
    _ = ∑ i ∈ range n, ∑ j ∈ range m, ∑ q ∈ range N,
          (if i + j = q then |a i| * |b j| else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ ↦ sum_comm
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range m, |a i| * |b j| := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
        rw [sum_ite_eq]
        split_ifs
        · exact le_rfl
        · positivity
    _ = (∑ i ∈ range n, |a i|) * ∑ j ∈ range m, |b j| := (sum_mul_sum _ _ _ _).symm

/-! ### Expressions -/

/-- A row expression over leaves `ι` and scalars `κ`: a leaf, a sum, a multiple by a scalar, a
product (the convolution of the entries) or a shift up by `d` slots. -/
inductive RowExpr (ι κ : Type) : Type where
  /-- The row of the leaf `i`. -/
  | leaf (i : ι) : RowExpr ι κ
  /-- The entrywise sum of two rows. -/
  | add (a b : RowExpr ι κ) : RowExpr ι κ
  /-- The multiple of a row by the scalar `k`. -/
  | smul (k : κ) (a : RowExpr ι κ) : RowExpr ι κ
  /-- The product of two rows: the convolution of their entries. -/
  | mul (a b : RowExpr ι κ) : RowExpr ι κ
  /-- A row moved up by `d` slots. -/
  | shift (d : ℕ) (a : RowExpr ι κ) : RowExpr ι κ

namespace RowExpr

variable {ι κ : Type}

/-- The number of slots of an expression whose leaves have `n i` slots: the larger one for a
sum, one less than the sum of the two for a product, `d` more for a shift. -/
def len (n : ι → ℕ) : RowExpr ι κ → ℕ
  | leaf i => n i
  | add a b => max (len n a) (len n b)
  | smul _ a => len n a
  | mul a b => len n a + len n b - 1
  | shift d a => len n a + d

/-- The packed value of an expression in slots of width `W`, for packed leaves `x` and integer
scalars `z`: integer sums and products, and `zUp` for a shift. -/
def pack (W : ℕ) (x : ι → ℤ) (z : κ → ℤ) : RowExpr ι κ → ℤ
  | leaf i => x i
  | add a b => Int.add (pack W x z a) (pack W x z b)
  | smul k a => Int.mul (z k) (pack W x z a)
  | mul a b => Int.mul (pack W x z a) (pack W x z b)
  | shift d a => zUp W d (pack W x z a)

/-- The entries of an expression over a commutative ring, for leaves with the entries `c i`
below `n i` and scalars `z`: the entries of a leaf cut at its length, entrywise sums, multiples,
the convolution of the entries of the two factors, and the entries moved up by `d`. -/
def coeff {R : Type*} [CommRing R] (n : ι → ℕ) (c : ι → ℕ → R) (z : κ → R) :
    RowExpr ι κ → ℕ → R
  | leaf i, q => if q < n i then c i q else 0
  | add a b, q => coeff n c z a q + coeff n c z b q
  | smul k a, q => z k * coeff n c z a q
  | mul a b, q => ∑ i ∈ range (len n a), ∑ j ∈ range (len n b),
      if i + j = q then coeff n c z a i * coeff n c z b j else 0
  | shift d a, q => if d ≤ q then coeff n c z a (q - d) else 0

/-- The exponent of the power of two between the integer and the real entries, for leaves at
the scales `p i` and scalars at the scales `s k`: the scales add in a product and in a multiple;
a sum has the scale of its first term. -/
def scale (p : ι → ℕ) (s : κ → ℕ) : RowExpr ι κ → ℕ
  | leaf i => p i
  | add a _ => scale p s a
  | smul k a => s k + scale p s a
  | mul a b => scale p s a + scale p s b
  | shift _ a => scale p s a

/-- Every sum of the expression adds two rows of the same scale. -/
def Scaled (p : ι → ℕ) (s : κ → ℕ) : RowExpr ι κ → Prop
  | leaf _ => True
  | add a b => Scaled p s a ∧ Scaled p s b ∧ scale p s a = scale p s b
  | smul _ a => Scaled p s a
  | mul a b => Scaled p s a ∧ Scaled p s b
  | shift _ a => Scaled p s a

/-- The bound of the sum of the absolute values of the entries, from bounds `S i` for the leaves
and `Z k` for the scalars. -/
def size (S : ι → ℝ) (Z : κ → ℝ) : RowExpr ι κ → ℝ
  | leaf i => S i
  | add a b => size S Z a + size S Z b
  | smul k a => Z k * size S Z a
  | mul a b => size S Z a * size S Z b
  | shift _ a => size S Z a

/-- The bound of the distance of the entries at two families of leaves and scalars, from the
entrywise distances `ε i` of the leaves, the distances `δ k` of the scalars and the sizes of the
second family. -/
def err (n : ι → ℕ) (ε S : ι → ℝ) (δ Z : κ → ℝ) : RowExpr ι κ → ℝ
  | leaf i => ε i
  | add a b => err n ε S δ Z a + err n ε S δ Z b
  | smul k a => Z k * err n ε S δ Z a + δ k * (size S Z a + err n ε S δ Z a)
  | mul a b => err n ε S δ Z a * (size S Z b + len n b * err n ε S δ Z b) +
      size S Z a * err n ε S δ Z b
  | shift _ a => err n ε S δ Z a

/-! ### The entries and the packed value -/

/-- An entry at or past the length of an expression is zero. -/
theorem coeff_eq_zero {R : Type*} [CommRing R] (n : ι → ℕ) (c : ι → ℕ → R) (z : κ → R)
    (e : RowExpr ι κ) {q : ℕ} (hq : len n e ≤ q) : coeff n c z e q = 0 := by
  induction e generalizing q with
  | leaf i =>
    simp only [len] at hq
    simp only [coeff]
    rw [ite_eq_right (by omega)]
  | add a b iha ihb =>
    simp only [len] at hq
    simp only [coeff]
    rw [iha ((le_max_left _ _).trans hq), ihb ((le_max_right _ _).trans hq), add_zero]
  | smul k a ih =>
    simp only [len] at hq
    simp only [coeff]
    rw [ih hq, mul_zero]
  | mul a b _ _ =>
    simp only [len] at hq
    simp only [coeff]
    refine sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ ?_
    rw [mem_range] at hi hj
    rw [ite_eq_right (by omega)]
  | shift d a ih =>
    simp only [len] at hq
    simp only [coeff]
    rw [ite_eq_left (by omega), ih (by omega)]

/-- The sum of the absolute values of the entries over a range that contains the length is the
sum over the length. -/
theorem sum_abs_coeff_eq (n : ι → ℕ) (c : ι → ℕ → ℝ) (z : κ → ℝ) (e : RowExpr ι κ) {N : ℕ}
    (hN : len n e ≤ N) :
    ∑ q ∈ range N, |coeff n c z e q| = ∑ q ∈ range (len n e), |coeff n c z e q| := by
  refine (sum_subset (range_subset_range.2 hN) fun q hq hq' ↦ ?_).symm
  rw [coeff_eq_zero n c z e (by simpa using hq'), abs_zero]

/-- **The packed value of an expression is the packing of its entries**, for leaves that are
packings of their entries, with no condition on the entries. -/
theorem pack_eq_zPack {W : ℕ} {n : ι → ℕ} {x : ι → ℤ} {c : ι → ℕ → ℤ} (z : κ → ℤ)
    (hx : ∀ i, x i = zPack W (n i) (c i)) (e : RowExpr ι κ) :
    pack W x z e = zPack W (len n e) (coeff n c z e) := by
  induction e with
  | leaf i =>
    simp only [pack, len]
    rw [hx i]
    exact zPack_congr fun q hq ↦ by simp only [coeff]; rw [ite_eq_left hq]
  | add a b iha ihb =>
    have ea : zPack W (len n a) (coeff n c z a) =
        zPack W (max (len n a) (len n b)) (coeff n c z a) :=
      (zPack_extend (le_max_left _ _) fun q hq _ ↦ coeff_eq_zero n c z a hq).symm
    have eb : zPack W (len n b) (coeff n c z b) =
        zPack W (max (len n a) (len n b)) (coeff n c z b) :=
      (zPack_extend (le_max_right _ _) fun q hq _ ↦ coeff_eq_zero n c z b hq).symm
    change pack W x z a + pack W x z b = _
    rw [iha, ihb, ea, eb, zPack_add]
    rfl
  | smul k a ih =>
    change z k * pack W x z a = _
    rw [ih, zPack_smul]
    rfl
  | mul a b iha ihb =>
    change pack W x z a * pack W x z b = _
    rw [iha, ihb, zPack_mul']
    rfl
  | shift d a ih =>
    simp only [pack]
    rw [ih, zUp_zPack]
    rfl

/-- **Integer entries are `2 ^ scale` times real entries**, when every integer leaf is `2 ^ p i`
times a real leaf below its length, every integer scalar is `2 ^ s k` times a real scalar, and
every sum of the expression adds rows of the same scale. -/
theorem cast_coeff {n : ι → ℕ} {p : ι → ℕ} {s : κ → ℕ} {c : ι → ℕ → ℤ} {ρ : ι → ℕ → ℝ}
    {z : κ → ℤ} {ζ : κ → ℝ} (hc : ∀ i, ∀ q < n i, (c i q : ℝ) = 2 ^ p i * ρ i q)
    (hz : ∀ k, (z k : ℝ) = 2 ^ s k * ζ k) (e : RowExpr ι κ) (he : Scaled p s e) (q : ℕ) :
    ((coeff n c z e q : ℤ) : ℝ) = 2 ^ scale p s e * coeff n ρ ζ e q := by
  induction e generalizing q with
  | leaf i =>
    simp only [coeff, scale]
    split_ifs with h
    · exact hc i q h
    · simp
  | add a b iha ihb =>
    obtain ⟨ha, hb, hab⟩ := he
    simp only [coeff, scale]
    rw [Int.cast_add, iha ha, ihb hb, hab, mul_add]
  | smul k a ih =>
    simp only [coeff, scale]
    rw [Int.cast_mul, hz k, ih he, pow_add]
    ring
  | mul a b iha ihb =>
    obtain ⟨ha, hb⟩ := he
    simp only [coeff, scale]
    rw [Int.cast_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Int.cast_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [Int.cast_mul, iha ha, ihb hb, pow_add]
      ring
    · simp
  | shift d a ih =>
    simp only [coeff, scale]
    split_ifs with h
    · exact ih he _
    · simp

/-! ### The perturbation of the entries -/

/-- The three statements of the perturbation, proved together by induction: the distance of the
entries, the sum of the absolute values at the second family, and that the error is nonnegative. -/
private theorem perturbation {n : ι → ℕ} {ρ ρ' : ι → ℕ → ℝ} {ζ ζ' : κ → ℝ} {ε S : ι → ℝ}
    {δ Z : κ → ℝ} (hρ : ∀ i, ∀ q < n i, |ρ i q - ρ' i q| ≤ ε i)
    (hS : ∀ i, ∑ q ∈ range (n i), |ρ' i q| ≤ S i) (hζ : ∀ k, |ζ k - ζ' k| ≤ δ k)
    (hZ : ∀ k, |ζ' k| ≤ Z k) (hε : ∀ i, 0 ≤ ε i) (e : RowExpr ι κ) :
    (∀ q, |coeff n ρ ζ e q - coeff n ρ' ζ' e q| ≤ err n ε S δ Z e) ∧
      ∑ q ∈ range (len n e), |coeff n ρ' ζ' e q| ≤ size S Z e ∧ 0 ≤ err n ε S δ Z e := by
  have hδ : ∀ k, 0 ≤ δ k := fun k ↦ (abs_nonneg _).trans (hζ k)
  have hZ0 : ∀ k, 0 ≤ Z k := fun k ↦ (abs_nonneg _).trans (hZ k)
  induction e with
  | leaf i =>
    refine ⟨fun q ↦ ?_, ?_, hε i⟩
    · simp only [coeff, err]
      split_ifs with h
      · exact hρ i q h
      · simpa using hε i
    · simp only [len, size]
      refine le_of_eq_of_le (sum_congr rfl fun q hq ↦ ?_) (hS i)
      simp only [coeff]
      rw [ite_eq_left (mem_range.mp hq)]
  | add a b iha ihb =>
    obtain ⟨ha, hsa, ha0⟩ := iha
    obtain ⟨hb, hsb, hb0⟩ := ihb
    refine ⟨fun q ↦ ?_, ?_, add_nonneg ha0 hb0⟩
    · simp only [coeff, err]
      have h := abs_add_le (coeff n ρ ζ a q - coeff n ρ' ζ' a q)
        (coeff n ρ ζ b q - coeff n ρ' ζ' b q)
      rw [show coeff n ρ ζ a q + coeff n ρ ζ b q - (coeff n ρ' ζ' a q + coeff n ρ' ζ' b q) =
        coeff n ρ ζ a q - coeff n ρ' ζ' a q + (coeff n ρ ζ b q - coeff n ρ' ζ' b q) by ring]
      exact h.trans (add_le_add (ha q) (hb q))
    · simp only [len, size]
      calc ∑ q ∈ range (max (len n a) (len n b)), |coeff n ρ' ζ' (add a b) q|
          ≤ ∑ q ∈ range (max (len n a) (len n b)),
              (|coeff n ρ' ζ' a q| + |coeff n ρ' ζ' b q|) :=
            sum_le_sum fun q _ ↦ by simp only [coeff]; exact abs_add_le _ _
        _ = ∑ q ∈ range (len n a), |coeff n ρ' ζ' a q| +
              ∑ q ∈ range (len n b), |coeff n ρ' ζ' b q| := by
            rw [sum_add_distrib, sum_abs_coeff_eq n ρ' ζ' a (le_max_left _ _),
              sum_abs_coeff_eq n ρ' ζ' b (le_max_right _ _)]
        _ ≤ size S Z a + size S Z b := add_le_add hsa hsb
  | smul k a ih =>
    obtain ⟨ha, hsa, ha0⟩ := ih
    have hsize0 : 0 ≤ size S Z a := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans hsa
    have hentry : ∀ q, |coeff n ρ' ζ' a q| ≤ size S Z a := fun q ↦ by
      by_cases hq : q < len n a
      · exact (single_le_sum (f := fun q ↦ |coeff n ρ' ζ' a q|) (fun _ _ ↦ abs_nonneg _)
          (mem_range.mpr hq)).trans hsa
      · rw [coeff_eq_zero n ρ' ζ' a (not_lt.mp hq), abs_zero]
        exact hsize0
    refine ⟨fun q ↦ ?_, ?_, add_nonneg (mul_nonneg (hZ0 k) ha0)
      (mul_nonneg (hδ k) (add_nonneg hsize0 ha0))⟩
    · simp only [coeff, err]
      have hx : |coeff n ρ ζ a q| ≤ size S Z a + err n ε S δ Z a := by
        have h := abs_sub_abs_le_abs_sub (coeff n ρ ζ a q) (coeff n ρ' ζ' a q)
        linarith [ha q, hentry q]
      rw [show ζ k * coeff n ρ ζ a q - ζ' k * coeff n ρ' ζ' a q =
        ζ' k * (coeff n ρ ζ a q - coeff n ρ' ζ' a q) + (ζ k - ζ' k) * coeff n ρ ζ a q by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul (hZ k) (ha q) (abs_nonneg _) (hZ0 k)
      · rw [abs_mul]
        exact mul_le_mul (hζ k) hx (abs_nonneg _) (hδ k)
    · simp only [len, size]
      calc ∑ q ∈ range (len n a), |coeff n ρ' ζ' (smul k a) q|
          = |ζ' k| * ∑ q ∈ range (len n a), |coeff n ρ' ζ' a q| := by
            rw [mul_sum]
            exact sum_congr rfl fun q _ ↦ by simp only [coeff]; rw [abs_mul]
        _ ≤ Z k * size S Z a := mul_le_mul (hZ k) hsa (sum_nonneg fun _ _ ↦ abs_nonneg _) (hZ0 k)
  | mul a b iha ihb =>
    obtain ⟨ha, hsa, ha0⟩ := iha
    obtain ⟨hb, hsb, hb0⟩ := ihb
    have hsa0 : 0 ≤ size S Z a := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans hsa
    have hsb0 : 0 ≤ size S Z b := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans hsb
    have hbsum : ∑ j ∈ range (len n b), |coeff n ρ ζ b j| ≤
        size S Z b + len n b * err n ε S δ Z b := by
      calc ∑ j ∈ range (len n b), |coeff n ρ ζ b j|
          ≤ ∑ j ∈ range (len n b), (|coeff n ρ' ζ' b j| + err n ε S δ Z b) :=
            sum_le_sum fun j _ ↦ by
              have h := abs_sub_abs_le_abs_sub (coeff n ρ ζ b j) (coeff n ρ' ζ' b j)
              linarith [hb j]
        _ = ∑ j ∈ range (len n b), |coeff n ρ' ζ' b j| + len n b * err n ε S δ Z b := by
            rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        _ ≤ size S Z b + len n b * err n ε S δ Z b := by linarith
    refine ⟨fun q ↦ ?_, ?_, add_nonneg (mul_nonneg ha0 (add_nonneg hsb0
      (mul_nonneg (Nat.cast_nonneg _) hb0))) (mul_nonneg hsa0 hb0)⟩
    · simp only [coeff, err]
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i ∈ range (len n a),
          |∑ j ∈ range (len n b), (if i + j = q then coeff n ρ ζ a i * coeff n ρ ζ b j else 0) -
            ∑ j ∈ range (len n b),
              (if i + j = q then coeff n ρ' ζ' a i * coeff n ρ' ζ' b j else 0)| ≤
          ∑ j ∈ range (len n b),
            ((if i + j = q then err n ε S δ Z a * |coeff n ρ ζ b j| else 0) +
              (if i + j = q then |coeff n ρ' ζ' a i| * err n ε S δ Z b else 0)) := by
        intro i _
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
        split_ifs with h
        · rw [show coeff n ρ ζ a i * coeff n ρ ζ b j - coeff n ρ' ζ' a i * coeff n ρ' ζ' b j =
            (coeff n ρ ζ a i - coeff n ρ' ζ' a i) * coeff n ρ ζ b j +
              coeff n ρ' ζ' a i * (coeff n ρ ζ b j - coeff n ρ' ζ' b j) by ring]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
        · simp
      refine (sum_le_sum hterm).trans ?_
      simp only [sum_add_distrib]
      refine add_le_add ?_ ?_
      · refine (sum_sum_ite_add_le_right (f := fun j ↦ err n ε S δ Z a * |coeff n ρ ζ b j|)
          fun j ↦ mul_nonneg ha0 (abs_nonneg _)).trans ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hbsum ha0
      · refine (sum_sum_ite_add_le_left (f := fun i ↦ |coeff n ρ' ζ' a i| * err n ε S δ Z b)
          fun i ↦ mul_nonneg (abs_nonneg _) hb0).trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hsa hb0
    · simp only [len, size]
      refine (sum_abs_conv_le (len n a) (len n b) (len n a + len n b - 1) (coeff n ρ' ζ' a)
        (coeff n ρ' ζ' b)).trans ?_
      exact mul_le_mul hsa hsb (sum_nonneg fun _ _ ↦ abs_nonneg _) hsa0
  | shift d a ih =>
    obtain ⟨ha, hsa, ha0⟩ := ih
    refine ⟨fun q ↦ ?_, ?_, ha0⟩
    · simp only [coeff, err]
      split_ifs with h
      · exact ha _
      · simpa using ha0
    · simp only [len, size]
      rw [Nat.add_comm, sum_range_add, sum_eq_zero fun q hq ↦ by
        simp only [coeff]
        rw [ite_eq_right (by have := mem_range.mp hq; omega), abs_zero], zero_add]
      refine le_of_eq_of_le (sum_congr rfl fun q _ ↦ ?_) hsa
      simp only [coeff]
      rw [ite_eq_left (Nat.le_add_right d q), Nat.add_sub_cancel_left]

/-- **The perturbation of the entries of an expression.** If the leaves are entrywise within
`ε i`, the second family of leaves has sums of absolute values at most `S i`, the scalars are
within `δ k` and those of the second family at most `Z k` in absolute value, then every entry of
the expression at the first family is within `err` of the entry at the second. -/
theorem abs_coeff_sub_le {n : ι → ℕ} {ρ ρ' : ι → ℕ → ℝ} {ζ ζ' : κ → ℝ} {ε S : ι → ℝ}
    {δ Z : κ → ℝ} (hρ : ∀ i, ∀ q < n i, |ρ i q - ρ' i q| ≤ ε i)
    (hS : ∀ i, ∑ q ∈ range (n i), |ρ' i q| ≤ S i) (hζ : ∀ k, |ζ k - ζ' k| ≤ δ k)
    (hZ : ∀ k, |ζ' k| ≤ Z k) (hε : ∀ i, 0 ≤ ε i) (e : RowExpr ι κ) (q : ℕ) :
    |coeff n ρ ζ e q - coeff n ρ' ζ' e q| ≤ err n ε S δ Z e :=
  (perturbation hρ hS hζ hZ hε e).1 q

/-- The sum of the absolute values of the entries of an expression is at most `size`, from the
sums `S i` of the leaves and the bounds `Z k` of the scalars. -/
theorem sum_abs_coeff_le {n : ι → ℕ} {ρ' : ι → ℕ → ℝ} {ζ' : κ → ℝ} {S : ι → ℝ} {Z : κ → ℝ}
    (hS : ∀ i, ∑ q ∈ range (n i), |ρ' i q| ≤ S i) (hZ : ∀ k, |ζ' k| ≤ Z k) (e : RowExpr ι κ) :
    ∑ q ∈ range (len n e), |coeff n ρ' ζ' e q| ≤ size S Z e :=
  (perturbation (ρ := ρ') (ζ := ζ') (ε := fun _ ↦ 0) (δ := fun _ ↦ 0)
    (fun _ _ _ ↦ by simp) hS (fun _ ↦ by simp) hZ (fun _ ↦ le_rfl) e).2.1

/-- Every entry of an expression is at most `size` in absolute value. -/
theorem abs_coeff_le {n : ι → ℕ} {ρ' : ι → ℕ → ℝ} {ζ' : κ → ℝ} {S : ι → ℝ} {Z : κ → ℝ}
    (hS : ∀ i, ∑ q ∈ range (n i), |ρ' i q| ≤ S i) (hZ : ∀ k, |ζ' k| ≤ Z k) (e : RowExpr ι κ)
    (q : ℕ) : |coeff n ρ' ζ' e q| ≤ size S Z e := by
  have h := sum_abs_coeff_le hS hZ e
  by_cases hq : q < len n e
  · exact (single_le_sum (f := fun q ↦ |coeff n ρ' ζ' e q|) (fun _ _ ↦ abs_nonneg _)
      (mem_range.mpr hq)).trans h
  · rw [coeff_eq_zero n ρ' ζ' e (not_lt.mp hq), abs_zero]
    exact (sum_nonneg fun _ _ ↦ abs_nonneg _).trans h

/-- The error of an expression is nonnegative, for nonnegative distances of the leaves and
nonnegative bounds of the scalars and of the leaves. -/
theorem err_nonneg {n : ι → ℕ} {ε S : ι → ℝ} {δ Z : κ → ℝ} (hε : ∀ i, 0 ≤ ε i)
    (hS : ∀ i, 0 ≤ S i) (hδ : ∀ k, 0 ≤ δ k) (hZ : ∀ k, 0 ≤ Z k) (e : RowExpr ι κ) :
    0 ≤ err n ε S δ Z e ∧ 0 ≤ size S Z e := by
  induction e with
  | leaf i => exact ⟨hε i, hS i⟩
  | add a b iha ihb => exact ⟨add_nonneg iha.1 ihb.1, add_nonneg iha.2 ihb.2⟩
  | smul k a ih =>
    obtain ⟨h1, h2⟩ := ih
    exact ⟨add_nonneg (mul_nonneg (hZ k) h1) (mul_nonneg (hδ k) (add_nonneg h2 h1)),
      mul_nonneg (hZ k) h2⟩
  | mul a b iha ihb =>
    obtain ⟨h1, h2⟩ := iha
    obtain ⟨h3, h4⟩ := ihb
    exact ⟨add_nonneg (mul_nonneg h1 (add_nonneg h4 (mul_nonneg (Nat.cast_nonneg _) h3)))
      (mul_nonneg h2 h3), mul_nonneg h2 h4⟩
  | shift d a ih => exact ih

end RowExpr

end CAS.Numerics
