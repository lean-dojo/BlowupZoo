/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FinalSum
public import CAS.Numerics.PairChecks

/-!
# The two sums over the nodes of the period as sums of natural numbers

## Motivation

`EigenResidual.FinalSum` bounds the sum of the upper products over the nodes by a sum of
integers, and the sum of the lower products from below. The kernel adds natural numbers fast
and integers slowly, and a sum over 8032 nodes with their stored data should not be one
declaration. Which natural-number sums, checked in ranges, give the two bounds, and how are
the widened ends of a row sum written with one denominator for all nodes?

## The idea

An integer is kept as a pair of natural numbers with its value `p - q`. The upper product of
pairs (`upperProdPair`) picks `w · hi` or `w · lo` by one comparison of the entries of `w`, and
its value is the integer upper product. So the sum of the upper products is the difference of
two sums of natural numbers, the sums of the first and of the second entries, and each of them
is checked in ranges (`RangeSum`) that `rangeSum_append` joins.

The upper end of a widened row sum has the denominator `2^k U` and the lower end
`(2^k + 1) 2^r U`, where `κ = 2^-k` may depend on the node. With a multiplier `m` that brings
the denominator to a common `d U`, the two ends are pairs over `d U` (`rowHiPair`,
`rowLoPair`). The term of `δ = dn / dd` is replaced by the natural number `deltaTermNat` above
it, a quotient rounded down plus one, so that no constant has to be stored.

Two bounds `(A - B) / (D_W D U)` with units `U_E = c U_M` are compared by one inequality of
natural numbers (`bounds_compare`).

## Main results

All for natural and real data of any size (scope: all).

* `RangeSum`, `rangeSum_append`, `sum_of_rangeSum`: sums of natural numbers in ranges.
* `upperProdPair`, `lowerProdPair`, `pairValue_upperProdPair`, `pairValue_lowerProdPair`: the
  products on pairs.
* `sum_upperProd_le_of_pairs`, `le_sum_lowerProd_of_pairs`: the two sums over the nodes from
  two sums of natural numbers each.
* `deltaTermNat`, `le_deltaTermNat_mul`, `deltaTerm_le_of_nat`: the term of `δ`.
* `rowHiPair`, `rowLoPair`, `rowUpper_le_of_nat`, `rowLower_ge_of_nat`: the widened ends of a
  row sum as pairs over a common denominator.
* `joinWords`: a natural number from its pieces of 256 bits.
* `bounds_compare`: the comparison of the two bounds.

## Relations

`sum_upperProd_le_of_int`, `le_sum_lowerProd_of_int`, `rowUpper_le_of_int` and
`int_le_rowLower` are those of `EigenResidual.FinalSum`; `pairValue`, `pairMul` and
`pairNonneg` are SymLean's. `RangeSum` is to sums what SymLean's `RangeAll` is to tests.
`EigenResidual.FinalSums` has the instance for the November eigenpair.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics Finset

/-! ### Sums of natural numbers in ranges -/

/-- The `count` values `f start`, `f (start + 1)`, … add up to `v`. -/
def RangeSum (f : ℕ → ℕ) (start count v : ℕ) : Prop :=
  natSum count (fun i ↦ f (start + i)) = v

/-- Adjacent ranges of a sum form one range, and their values add up. -/
theorem rangeSum_append {f : ℕ → ℕ} {start left right u v : ℕ}
    (hleft : RangeSum f start left u) (hright : RangeSum f (start + left) right v) :
    RangeSum f start (left + right) (u + v) := by
  unfold RangeSum at hleft hright ⊢
  rw [natSum_eq_sum] at hleft hright ⊢
  have e : ∀ i ∈ range right, f (start + (left + i)) = f (start + left + i) := fun i _ ↦ by
    rw [Nat.add_assoc]
  rw [sum_range_add, hleft, sum_congr rfl e, hright]

/-- A range that starts at `0` is the sum over `Finset.range`. -/
theorem sum_of_rangeSum {f : ℕ → ℕ} {n v : ℕ} (h : RangeSum f 0 n v) :
    ∑ i ∈ range n, f i = v := by
  unfold RangeSum at h
  rw [natSum_eq_sum] at h
  rw [← h]
  exact sum_congr rfl fun i _ ↦ by rw [Nat.zero_add]

/-! ### Products of pairs -/

/-- The upper product on pairs: `w · hi` if the value of `w` is nonnegative and `w · lo`
otherwise. -/
def upperProdPair (w lo hi : ℕ × ℕ) : ℕ × ℕ := cond (pairNonneg w) (pairMul w hi) (pairMul w lo)

/-- The lower product on pairs: `w · lo` if the value of `w` is nonnegative and `w · hi`
otherwise. -/
def lowerProdPair (w lo hi : ℕ × ℕ) : ℕ × ℕ := cond (pairNonneg w) (pairMul w lo) (pairMul w hi)

/-- The value of the upper product of pairs is the integer upper product of their values. -/
theorem pairValue_upperProdPair (w lo hi : ℕ × ℕ) :
    pairValue (upperProdPair w lo hi) =
      upperProdInt (pairValue w) (pairValue lo) (pairValue hi) := by
  unfold upperProdPair upperProdInt
  by_cases h : 0 ≤ pairValue w
  · rw [show pairNonneg w = true from (pairNonneg_iff w).mpr h, Bool.cond_true, ite_eq_left h,
      pairValue_pairMul]
  · rw [show pairNonneg w = false from
        Bool.eq_false_iff.mpr fun e ↦ h ((pairNonneg_iff w).mp e),
      Bool.cond_false, ite_eq_right h, pairValue_pairMul]

/-- The value of the lower product of pairs is the integer lower product of their values. -/
theorem pairValue_lowerProdPair (w lo hi : ℕ × ℕ) :
    pairValue (lowerProdPair w lo hi) =
      lowerProdInt (pairValue w) (pairValue lo) (pairValue hi) := by
  unfold lowerProdPair lowerProdInt
  by_cases h : 0 ≤ pairValue w
  · rw [show pairNonneg w = true from (pairNonneg_iff w).mpr h, Bool.cond_true, ite_eq_left h,
      pairValue_pairMul]
  · rw [show pairNonneg w = false from
        Bool.eq_false_iff.mpr fun e ↦ h ((pairNonneg_iff w).mp e),
      Bool.cond_false, ite_eq_right h, pairValue_pairMul]

/-- The sum of the values of pairs is the difference of the sums of their entries. -/
theorem sum_pairValue (n : ℕ) (T : ℕ → ℕ × ℕ) :
    ∑ i ∈ range n, pairValue (T i) =
      ((∑ i ∈ range n, (T i).1 : ℕ) : ℤ) - ((∑ i ∈ range n, (T i).2 : ℕ) : ℤ) := by
  simp only [pairValue, sum_sub_distrib, Nat.cast_sum]

/-- **The sum of the upper products from two sums of natural numbers.** If the weight bounds
are the values of the pairs `w i` over `D_W`, the intervals `[lo i, hi i]` lie between the
values of the pairs `loP i` and `hiP i` over `D_S`, and the first and the second entries of the
upper products of the pairs add up to `A` and `B`, then the sum of the upper products is at
most `(A - B) / (D_W D_S)`. -/
theorem sum_upperProd_le_of_pairs {n A B : ℕ} {whi lo hi : ℕ → ℝ} {w loP hiP : ℕ → ℕ × ℕ}
    {DW DS : ℝ} (hDW : 0 < DW) (hDS : 0 < DS)
    (hw : ∀ i < n, whi i = ((pairValue (w i) : ℤ) : ℝ) / DW)
    (hlo : ∀ i < n, ((pairValue (loP i) : ℤ) : ℝ) / DS ≤ lo i)
    (hhi : ∀ i < n, hi i ≤ ((pairValue (hiP i) : ℤ) : ℝ) / DS)
    (hA : ∑ i ∈ range n, (upperProdPair (w i) (loP i) (hiP i)).1 = A)
    (hB : ∑ i ∈ range n, (upperProdPair (w i) (loP i) (hiP i)).2 = B) :
    ∑ i ∈ range n, upperProd (whi i) (lo i) (hi i) ≤ ((A : ℝ) - B) / (DW * DS) := by
  have e : ∑ i ∈ range n,
      upperProdInt (pairValue (w i)) (pairValue (loP i)) (pairValue (hiP i)) = (A : ℤ) - B := by
    rw [← hA, ← hB]
    refine Eq.trans
      (sum_congr rfl fun i _ ↦ (pairValue_upperProdPair (w i) (loP i) (hiP i)).symm) ?_
    exact sum_pairValue n fun i ↦ upperProdPair (w i) (loP i) (hiP i)
  have e' : ((∑ i ∈ range n,
      upperProdInt (pairValue (w i)) (pairValue (loP i)) (pairValue (hiP i)) : ℤ) : ℝ) =
        (A : ℝ) - B := by
    rw [e, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  rw [← e']
  exact sum_upperProd_le_of_int hDW hDS hw hlo hhi

/-- **The sum of the lower products from two sums of natural numbers.** The twin of
`sum_upperProd_le_of_pairs`: with lower weight bounds and the lower products of the pairs, the
sum of the lower products is at least `(A - B) / (D_W D_S)`. -/
theorem le_sum_lowerProd_of_pairs {n A B : ℕ} {wlo lo hi : ℕ → ℝ} {w loP hiP : ℕ → ℕ × ℕ}
    {DW DS : ℝ} (hDW : 0 < DW) (hDS : 0 < DS)
    (hw : ∀ i < n, wlo i = ((pairValue (w i) : ℤ) : ℝ) / DW)
    (hlo : ∀ i < n, ((pairValue (loP i) : ℤ) : ℝ) / DS ≤ lo i)
    (hhi : ∀ i < n, hi i ≤ ((pairValue (hiP i) : ℤ) : ℝ) / DS)
    (hA : ∑ i ∈ range n, (lowerProdPair (w i) (loP i) (hiP i)).1 = A)
    (hB : ∑ i ∈ range n, (lowerProdPair (w i) (loP i) (hiP i)).2 = B) :
    ((A : ℝ) - B) / (DW * DS) ≤ ∑ i ∈ range n, lowerProd (wlo i) (lo i) (hi i) := by
  have e : ∑ i ∈ range n,
      lowerProdInt (pairValue (w i)) (pairValue (loP i)) (pairValue (hiP i)) = (A : ℤ) - B := by
    rw [← hA, ← hB]
    refine Eq.trans
      (sum_congr rfl fun i _ ↦ (pairValue_lowerProdPair (w i) (loP i) (hiP i)).symm) ?_
    exact sum_pairValue n fun i ↦ lowerProdPair (w i) (loP i) (hiP i)
  have e' : ((∑ i ∈ range n,
      lowerProdInt (pairValue (w i)) (pairValue (loP i)) (pairValue (hiP i)) : ℤ) : ℝ) =
        (A : ℝ) - B := by
    rw [e, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  rw [← e']
  exact le_sum_lowerProd_of_int hDW hDS hw hlo hhi

/-! ### The term of `δ` -/

/-- A natural number above `a · 3δ² · b u` for `δ = dn / dd`: the quotient of
`a · 3 dn² · b u` by `dd²`, rounded down, plus one. -/
def deltaTermNat (a b u dn dd : ℕ) : ℕ := a * (3 * dn ^ 2) * (b * u) / dd ^ 2 + 1

/-- `deltaTermNat` times `dd²` is at least `a · 3 dn² · b u`, for every `dd > 0`. -/
theorem le_deltaTermNat_mul (a b u dn : ℕ) {dd : ℕ} (hdd : 0 < dd) :
    a * (3 * dn ^ 2) * (b * u) ≤ deltaTermNat a b u dn dd * dd ^ 2 := by
  have h := Nat.lt_div_mul_add (a := a * (3 * dn ^ 2) * (b * u)) (pow_pos hdd 2)
  unfold deltaTermNat
  rw [Nat.add_mul, Nat.one_mul]
  exact h.le

/-- From natural numbers to the reals: if `a · 3 dn² · b u ≤ C dd²` with `dd > 0`, then
`a · 3 (dn / dd)² · b u ≤ C`. -/
theorem deltaTerm_le_of_nat {a b u C dn dd : ℕ} (hdd : 0 < dd)
    (h : a * (3 * dn ^ 2) * (b * u) ≤ C * dd ^ 2) :
    (a : ℝ) * (3 * ((dn : ℝ) / dd) ^ 2) * ((b : ℝ) * u) ≤ C := by
  have hd2 : (0 : ℝ) < (dd : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hdd) 2
  have h' : (a : ℝ) * (3 * (dn : ℝ) ^ 2) * ((b : ℝ) * u) ≤ C * (dd : ℝ) ^ 2 := by
    exact_mod_cast h
  have e : (a : ℝ) * (3 * ((dn : ℝ) / dd) ^ 2) * ((b : ℝ) * u) =
      a * (3 * (dn : ℝ) ^ 2) * ((b : ℝ) * u) / (dd : ℝ) ^ 2 := by
    rw [div_pow]
    ring
  rw [e, div_le_iff₀ hd2]
  exact h'

/-! ### The widened ends of a row sum over a common denominator -/

/-- The upper end of a widened row sum as a pair over `d U` with `d = 2^k m`: the numerator
`((2^k + 1) (st + tl) + C) m`, which is not negative. -/
def rowHiPair (k C m st tl : ℕ) : ℕ × ℕ := (((2 ^ k + 1) * (st + tl) + C) * m, 0)

/-- The lower end of a widened row sum as a pair over `d U` with `d = (2^k + 1) 2^r m` and
`R = 2^r - 1`: the numerator `2^k (R (st - tl) - C) m`, which can be negative. -/
def rowLoPair (k R C m st tl : ℕ) : ℕ × ℕ := (2 ^ k * (R * st) * m, 2 ^ k * (R * tl + C) * m)

/-- **The upper end of a widened row sum over a common denominator.** For `κ = 2^-k`, a stored
sum `st`, a tolerance `tl`, a unit `u > 0`, `δ = dn / dd` with `dd > 0`, a multiplier `m > 0`
with `2^k m = d`, and a natural number `C` with `(1 + 2^k) · 3 dn² · 2^k u ≤ C dd²`:
`(1 + κ) (st + tl) / u + (1 + 1/κ) 3δ²` is at most the value of `rowHiPair k C m st tl` over
`d u`. -/
theorem rowUpper_le_of_nat {st tl k C m d u dn dd : ℕ} {δ : ℝ} (hu : 0 < u) (hm : 0 < m)
    (hdd : 0 < dd) (hδ : δ = (dn : ℝ) / dd) (hd : 2 ^ k * m = d)
    (hC : (1 + 2 ^ k) * (3 * dn ^ 2) * (2 ^ k * u) ≤ C * dd ^ 2) :
    (1 + 1 / 2 ^ k) * (((st : ℝ) + tl) / u) + (1 + 1 / (1 / 2 ^ k)) * (3 * δ ^ 2) ≤
      ((pairValue (rowHiPair k C m st tl) : ℤ) : ℝ) / ((d : ℝ) * u) := by
  subst hδ hd
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hC' : (1 + 2 ^ k) * (3 * ((dn : ℝ) / dd) ^ 2) * (2 ^ k * (u : ℝ)) ≤ C := by
    exact_mod_cast deltaTerm_le_of_nat hdd hC
  refine (rowUpper_le_of_int st tl k hu' hC').trans (le_of_eq ?_)
  simp only [rowHiPair, pairValue]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **The lower end of a widened row sum over a common denominator.** For `κ = 2^-k`,
`ρ = 2^-r` with `R + 1 = 2^r`, a stored sum `st`, a tolerance `tl`, a unit `u > 0`,
`δ = dn / dd` with `dd > 0`, a multiplier `m > 0` with `(2^k + 1) 2^r m = d`, and a natural
number `C` with `(1 + 2^k) · 3 dn² · 2^r u ≤ C dd²`: the value of `rowLoPair k R C m st tl`
over `d u` is at most `((1 - ρ) (st - tl) / u - (1 + 1/κ) 3δ²) / (1 + κ)`. -/
theorem rowLower_ge_of_nat {st tl k r R C m d u dn dd : ℕ} {δ : ℝ} (hu : 0 < u) (hm : 0 < m)
    (hdd : 0 < dd) (hδ : δ = (dn : ℝ) / dd) (hR : R + 1 = 2 ^ r)
    (hd : (2 ^ k + 1) * 2 ^ r * m = d)
    (hC : (1 + 2 ^ k) * (3 * dn ^ 2) * (2 ^ r * u) ≤ C * dd ^ 2) :
    ((pairValue (rowLoPair k R C m st tl) : ℤ) : ℝ) / ((d : ℝ) * u) ≤
      ((1 - 1 / 2 ^ r) * (((st : ℝ) - tl) / u) - (1 + 1 / (1 / 2 ^ k)) * (3 * δ ^ 2)) /
        (1 + 1 / 2 ^ k) := by
  subst hδ hd
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hR' : (R : ℝ) = 2 ^ r - 1 := by
    have h : (R : ℝ) + 1 = 2 ^ r := by exact_mod_cast hR
    linarith
  have hC' : (1 + 2 ^ k) * (3 * ((dn : ℝ) / dd) ^ 2) * (2 ^ r * (u : ℝ)) ≤ C := by
    exact_mod_cast deltaTerm_le_of_nat hdd hC
  refine le_trans (le_of_eq ?_) (int_le_rowLower st tl k r hu' hC')
  simp only [rowLoPair, pairValue]
  push_cast
  rw [hR', div_eq_div_iff (by positivity) (by positivity)]
  ring

/-! ### Large literals and the comparison of the two bounds -/

/-- A natural number from its pieces of 256 bits, the most significant first. It is
`Nat.ofDigits (2 ^ 256)` of the reversed list, written with `Nat.add` and `Nat.shiftLeft` so that
the kernel computes it with its arithmetic on literals and unfolds no instance. -/
def joinWords (ws : List ℕ) : ℕ := ws.foldl (fun acc w ↦ Nat.add (Nat.shiftLeft acc 256) w) 0

/-- **The comparison of the two bounds.** Let the energy bound be `(A_E - B_E) / (D_W D u_E)`
and the mass bound `(A_M - B_M) / (D_W D u_M)`, with positive `D_W`, `D`, `u_M`, `c`, `e` and
`u_E = c u_M`. If `B_M < A_M` and `A_E e + n c B_M ≤ n c A_M + B_E e` in natural numbers, then
the mass bound is positive and the energy bound is at most `n / e` times the mass bound. -/
theorem bounds_compare {AE BE AM BM uE uM c n e : ℕ} {DW D : ℝ} (hDW : 0 < DW) (hD : 0 < D)
    (huM : 0 < uM) (hc : 0 < c) (he : 0 < e) (hu : uE = c * uM) (hpos : BM < AM)
    (h : AE * e + n * c * BM ≤ n * c * AM + BE * e) :
    0 < ((AM : ℝ) - BM) / (DW * (D * uM)) ∧
      ((AE : ℝ) - BE) / (DW * (D * uE)) ≤ (n : ℝ) / e * (((AM : ℝ) - BM) / (DW * (D * uM))) := by
  subst hu
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hpos' : (0 : ℝ) < (AM : ℝ) - BM := by
    have h0 : (BM : ℝ) < AM := by exact_mod_cast hpos
    linarith
  have hY : (0 : ℝ) < DW * (D * uM) := by positivity
  have h' : (AE : ℝ) * e + n * c * BM ≤ n * c * AM + BE * e := by exact_mod_cast h
  have h1 : (AE : ℝ) - BE ≤ n * c * ((AM : ℝ) - BM) / e := by
    rw [le_div_iff₀ he']
    have e1 : ((AE : ℝ) - BE) * e = AE * e - BE * e := by ring
    have e2 : (n : ℝ) * c * ((AM : ℝ) - BM) = n * c * AM - n * c * BM := by ring
    rw [e1, e2]
    linarith
  have h2 : ((AE : ℝ) - BE) / c ≤ n / e * ((AM : ℝ) - BM) := by
    rw [div_le_iff₀ hc']
    calc (AE : ℝ) - BE ≤ n * c * ((AM : ℝ) - BM) / e := h1
      _ = n / e * ((AM : ℝ) - BM) * c := by ring
  refine ⟨div_pos hpos' hY, ?_⟩
  calc ((AE : ℝ) - BE) / (DW * (D * ((c * uM : ℕ) : ℝ)))
      = ((AE : ℝ) - BE) / c / (DW * (D * uM)) := by
        rw [div_div]
        congr 1
        push_cast
        ring
    _ ≤ n / e * ((AM : ℝ) - BM) / (DW * (D * uM)) := div_le_div_of_nonneg_right h2 hY.le
    _ = n / e * (((AM : ℝ) - BM) / (DW * (D * uM))) := mul_div_assoc _ _ _

end NavierStokes.Nonuniqueness.Exact.EigenResidual
