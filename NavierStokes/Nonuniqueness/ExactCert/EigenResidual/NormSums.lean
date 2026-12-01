/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TableNorms
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddTableSound
public import CAS.Numerics.WeightedAbsSums

/-!
# The norms of the factor tables of the stored odd field as natural numbers

## Motivation

The norm of each of the 29 factor tables of the stored odd field is at most a weighted sum of the
absolute values of an array (`EigenResidual.TableNorms`). The certificate needs this bound for the
stored data rows and for arrays close to zero. Which natural numbers, that the kernel can compute,
give the two bounds?

## The idea

The entries of packed data rows are signed slots over `2^120`, and the weights are natural
numbers, over `2^(4L)` for the radial and the polar array. So the weighted sum of the data rows is
the natural number `CAS.Numerics.weightedAbsSum` of the rows over `2^(120 + shift)`. For an array
whose entries are at most `η` in absolute value the weighted sum is at most `η` times the product
of the sum of the weights in `m` and the sum of the weights in `l`, over `2^shift`. The angular
weights `∑_j (2j+1)^e c_{l,j}` enter as a function `num e l` with the hypothesis that it is their
numerator over `2^(4L)`; `oddAngularNumeratorOf` computes this numerator from a table of central
binomial coefficients. Both statements are proved for a shape `(k, a, b)`: an array `k` and the
numbers `a` and `b` of maps in `β` and in `θ`. The 29 factors are the shapes `eigenNormShape t`,
so nothing is proved factor by factor.

## Main results

All for every `M` and `L`, all rows and every function `num` of numerators of the weighted
angular norms (scope: all).

* `oddAngularNumeratorOf`, `oddAngularNorm_eq_of`: the weighted angular norms as natural numbers.
* `oddNormRows`, `oddNormData`, `oddNormWeightθ`, `oddNormShift`, `oddNormNumerator`,
  `oddNormDelta`, `oddNormEta`: the numbers of a shape.
* `absWeightedSum_dataArray_eq`, `absWeightedSum_le_of_abs_le`: the weighted sum of packed data
  rows, and of an array with small entries, for all weights.
* `oddNormSum_dataArray_eq`, `oddNormSum_le_of_abs_le`: the two bounds of a shape.
* `eigenNormShift`, `eigenNormNumerator`, `eigenNormDelta`, `eigenNormEta`: the numbers of the
  factor `t`.
* `eigenTableNorm_dataArray_le`, `eigenTableNorm_le_of_abs_le`: for every `t < 29`, the norm of
  the factor table `t` of the data rows, and of arrays with small entries.

## Relations

This is the twin of `Residual.NormSums` of the certificate of (4.65)
(`l1Norm_factorTable_le`, `l1Norm_factorTable_delta_le`, with one case for each of the 26
factors). Here each statement has four cases, one for each array. The sums are
`CAS.Numerics.sum_abs_mul_eq_weightedAbsSum` and `natSum_eq_sum`, the conversion numerators are
`oddConversionNumeratorOf_eq` (`EigenResidual.OddTableSound`), and the bound of a factor is
`eigenTableNorm_le_oddNormSum` (`EigenResidual.TableNorms`). `EigenResidual.NormBounds`,
`Norms` and `Deltas` check the numbers of the November rows, and `EigenResidual.EigenNorms` states
the two bounds for these rows.

## What stays open

The bound for arrays with small entries does not use that the first column of the later radial
and polar arrays is zero. It counts that column with the others.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-! ### The weighted angular norms as natural numbers -/

/-- The numerator over `2^(4L)` of the weighted angular norm `oddAngularNorm L e l`, from a table
`lit` of central binomial coefficients in slots of `wb` bits: the sum over `j < L` of `(2j+1)^e`
times the conversion numerator `oddConversionNumeratorOf wb lit L l j`. -/
def oddAngularNumeratorOf (wb lit L e l : ℕ) : ℕ :=
  natSum L fun j ↦ Nat.mul (oddFreqWeight 1 e j) (oddConversionNumeratorOf wb lit L l j)

/-- If the table holds the central binomial coefficients below `nb ≥ 2 L`, the weighted angular
norm of the index `l < L` is its natural numerator over `2^(4L)`, for every exponent `e`. -/
theorem oddAngularNorm_eq_of {wb lit nb L e l : ℕ}
    (hcb : ∀ k < nb, slot wb k lit = centralBinomRec k) (hn : 2 * L ≤ nb) (hl : l < L) :
    oddAngularNorm L e l = (oddAngularNumeratorOf wb lit L e l : ℝ) / 2 ^ (4 * L) := by
  rw [oddAngularNorm, oddAngularNumeratorOf, natSum_eq_sum, Nat.cast_sum, sum_div,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ ((Nat.mul (oddFreqWeight 1 e j)
      (oddConversionNumeratorOf wb lit L l j) : ℕ) : ℝ) / 2 ^ (4 * L)) L]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [oddConversionNumeratorOf_eq hcb (by have := j.isLt; omega), Nat.mul_eq, Nat.cast_mul,
    mul_div_assoc]

/-! ### The numbers of a shape -/

/-- The number of data rows of the array `k`: `M + 1` for the polar array, `M` for the others. -/
def oddNormRows (M : ℕ) (k : OddArray) : ℕ :=
  match k with
  | .radial => M
  | .polar => M + 1
  | .swirl => M
  | .pressure => M

/-- The data rows of the array `k`. -/
def oddNormData (radRow polRow swRow prRow : ℕ → ℕ) (k : OddArray) : ℕ → ℕ :=
  match k with
  | .radial => radRow
  | .polar => polRow
  | .swirl => swRow
  | .pressure => prRow

/-- The weight in `l` of a factor of the array `k` with `b` maps in `θ`, over
`2 ^ oddNormShift L k`: the numerator `num b l` of the weighted angular norm for the radial array,
`num (b + 1) l` for the polar array, `(2l+2)^b` for the swirl and `(2l+1)^b` for the pressure. -/
def oddNormWeightθ (num : ℕ → ℕ → ℕ) (k : OddArray) (b : ℕ) : ℕ → ℕ :=
  match k with
  | .radial => num b
  | .polar => num (b + 1)
  | .swirl => oddFreqWeight 2 b
  | .pressure => oddFreqWeight 1 b

/-- The power of two under the weight in `l`: `4 L` for the radial and the polar array, `0` for
the swirl and the pressure. -/
def oddNormShift (L : ℕ) (k : OddArray) : ℕ :=
  match k with
  | .radial => 4 * L
  | .polar => 4 * L
  | .swirl => 0
  | .pressure => 0

/-- The numerator of the norm bound of a factor of the shape `(k, a, b)` over
`2 ^ (120 + oddNormShift L k)`, for data rows of `L` slots: the weighted sum of the absolute data
slots of the array `k` with the weights `(2m+2)^a` and `oddNormWeightθ num k b`. -/
def oddNormNumerator (L M : ℕ) (num : ℕ → ℕ → ℕ) (radRow polRow swRow prRow : ℕ → ℕ)
    (k : OddArray) (a b : ℕ) : ℕ :=
  weightedAbsSum (oddNormRows M k) L 224 (oddNormData radRow polRow swRow prRow k)
    (oddFreqWeight 2 a) (oddNormWeightθ num k b)

/-- `oddNormNumerator` with the weights in `l` stored in an array and each data row read once,
for compiled code. -/
def oddNormNumeratorFast (L M : ℕ) (num : ℕ → ℕ → ℕ) (radRow polRow swRow prRow : ℕ → ℕ)
    (k : OddArray) (a b : ℕ) : ℕ :=
  let w := Array.ofFn (n := L) fun l ↦ oddNormWeightθ num k b l
  let row := oddNormData radRow polRow swRow prRow k
  natSum (oddNormRows M k) fun m ↦
    let r := row m
    Nat.mul (oddFreqWeight 2 a m) (natSum L fun l ↦
      Nat.mul (slotAbs 224 l r) (if h : l < w.size then w[l] else oddNormWeightθ num k b l))

/-- Compiled code evaluates `oddNormNumerator` as `oddNormNumeratorFast`; proofs and kernel checks
are unchanged. -/
@[csimp] theorem oddNormNumerator_eq_oddNormNumeratorFast :
    @oddNormNumerator = @oddNormNumeratorFast := by
  funext L M num radRow polRow swRow prRow k a b
  unfold oddNormNumeratorFast oddNormNumerator weightedAbsSum
  simp only [Array.size_ofFn, Array.getElem_ofFn, dite_eq_ite, ite_self]

/-- The product of the two sums of weights of a factor of the shape `(k, a, b)`: the numerator of
the norm bound of its table for arrays within `1` of zero, over `2 ^ oddNormShift L k`. -/
def oddNormDelta (L M : ℕ) (num : ℕ → ℕ → ℕ) (k : OddArray) (a b : ℕ) : ℕ :=
  Nat.mul (natSum (oddNormRows M k) (oddFreqWeight 2 a)) (natSum L (oddNormWeightθ num k b))

/-- The bound of the entries of the array `k`, among the four bounds of the radial, the polar,
the swirl and the pressure array. -/
noncomputable def oddNormEta (ηR ηP ηS ηA : ℝ) (k : OddArray) : ℝ :=
  match k with
  | .radial => ηR
  | .polar => ηP
  | .swirl => ηS
  | .pressure => ηA

/-- The bound of the entries of an array is nonnegative if the four bounds are. -/
theorem oddNormEta_nonneg {ηR ηP ηS ηA : ℝ} (hR : 0 ≤ ηR) (hP : 0 ≤ ηP) (hS : 0 ≤ ηS)
    (hA : 0 ≤ ηA) (k : OddArray) : 0 ≤ oddNormEta ηR ηP ηS ηA k := by
  cases k
  exacts [hR, hP, hS, hA]

/-! ### Weighted sums of packed rows and of small arrays -/

/-- **The weighted sum of packed data rows.** For every `L`, every number of rows and all
weights: if the weights in `l` are the natural numbers `wθ l` over `2^d` for `l < L`, the weighted
sum of the absolute values of `dataArray L M' row` is the natural number
`weightedAbsSum M' L 224 row wβ wθ` over `2^(120 + d)`. -/
theorem absWeightedSum_dataArray_eq {L M' : ℕ} (row : ℕ → ℕ) (wβ wθ : ℕ → ℕ) (d : ℕ)
    {W : ℕ → ℝ} (hW : ∀ l < L, W l = (wθ l : ℝ) / 2 ^ d) :
    absWeightedSum (dataArray L M' row) wβ W =
      (weightedAbsSum M' L 224 row wβ wθ : ℝ) / 2 ^ (120 + d) := by
  rw [← sum_abs_mul_eq_weightedAbsSum row (fun m l ↦ algebraMap ℚ ℝ (dataArray L M' row m l))
    (fun m l ↦ (eq_ratCast (algebraMap ℚ ℝ) (dataArray L M' row m l)).trans (cast_dataArray m l))
    wβ wθ (fun m ↦ (wβ m : ℝ)) (fun l ↦ (wθ l : ℝ) / 2 ^ d) (fun _ ↦ rfl) (fun _ ↦ rfl),
    absWeightedSum]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [hW l l.isLt]

/-- **The weighted sum of an array with small entries.** For every `L`, every number of rows and
all weights: if every entry of the rational array `Δ` is at most `η` in absolute value and the
weights in `l` are the natural numbers `wθ l` over `2^d` for `l < L`, the weighted sum of the
absolute values of `Δ` is at most `η` times the product of the sum of the `wβ m` and the sum of
the `wθ l`, over `2^d`. -/
theorem absWeightedSum_le_of_abs_le {L M' : ℕ} (Δ : Fin M' → Fin L → ℚ) {η : ℝ}
    (hη : ∀ m l, |(Δ m l : ℝ)| ≤ η) (wβ wθ : ℕ → ℕ) (d : ℕ) {W : ℕ → ℝ}
    (hW : ∀ l < L, W l = (wθ l : ℝ) / 2 ^ d) :
    absWeightedSum Δ wβ W ≤ η * (Nat.mul (natSum M' wβ) (natSum L wθ) : ℝ) / 2 ^ d := by
  calc absWeightedSum Δ wβ W
      = ∑ m : Fin M', ∑ l : Fin L,
          |algebraMap ℚ ℝ (Δ m l)| * ((wβ m : ℝ) * ((wθ l : ℝ) / 2 ^ d)) := by
        rw [absWeightedSum]
        refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
        rw [hW l l.isLt]
    _ ≤ ∑ m : Fin M', ∑ l : Fin L, η * ((wβ m : ℝ) * ((wθ l : ℝ) / 2 ^ d)) := by
        refine sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_
        have hΔ : |algebraMap ℚ ℝ (Δ m l)| ≤ η := by
          rw [eq_ratCast]
          exact hη m l
        exact mul_le_mul_of_nonneg_right hΔ (by positivity)
    _ = η * (Nat.mul (natSum M' wβ) (natSum L wθ) : ℝ) / 2 ^ d := by
        rw [Nat.mul_eq, Nat.cast_mul, natSum_eq_sum, natSum_eq_sum, Nat.cast_sum, Nat.cast_sum,
          sum_mul_sum, ← Fin.sum_univ_eq_sum_range, mul_sum, sum_div]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [← Fin.sum_univ_eq_sum_range, mul_sum, sum_div]
        refine sum_congr rfl fun l _ ↦ ?_
        field_simp

/-! ### The two bounds of a shape -/

/-- **The bound of a shape for packed data rows.** For every `M` and `L`, all rows, every shape
`(k, a, b)` and every function `num` such that `num e l` is the numerator over `2^(4L)` of the
weighted angular norm `oddAngularNorm L e l` for `l < L`: the bound `oddNormSum` of the arrays of
the data rows is the natural number `oddNormNumerator` over `2^(120 + oddNormShift L k)`. -/
theorem oddNormSum_dataArray_eq {M L : ℕ} {num : ℕ → ℕ → ℕ}
    (hnum : ∀ e, ∀ l < L, oddAngularNorm L e l = (num e l : ℝ) / 2 ^ (4 * L))
    (radRow polRow swRow prRow : ℕ → ℕ) (k : OddArray) (a b : ℕ) :
    oddNormSum (dataArray L M radRow) (dataArray L (M + 1) polRow) (dataArray L M swRow)
        (dataArray L M prRow) k a b =
      (oddNormNumerator L M num radRow polRow swRow prRow k a b : ℝ) /
        2 ^ (120 + oddNormShift L k) := by
  cases k
  · exact absWeightedSum_dataArray_eq (W := oddAngularNorm L b) radRow (oddFreqWeight 2 a)
      (num b) (4 * L) fun l hl ↦ hnum b l hl
  · exact absWeightedSum_dataArray_eq (W := oddAngularNorm L (b + 1)) polRow (oddFreqWeight 2 a)
      (num (b + 1)) (4 * L) fun l hl ↦ hnum (b + 1) l hl
  · exact absWeightedSum_dataArray_eq (W := fun l ↦ (oddFreqWeight 2 b l : ℝ)) swRow
      (oddFreqWeight 2 a) (oddFreqWeight 2 b) 0 fun l _ ↦ by simp
  · exact absWeightedSum_dataArray_eq (W := fun l ↦ (oddFreqWeight 1 b l : ℝ)) prRow
      (oddFreqWeight 2 a) (oddFreqWeight 1 b) 0 fun l _ ↦ by simp

/-- **The bound of a shape for arrays with small entries.** For every `M` and `L`, every shape
`(k, a, b)`, every function `num` of numerators of the weighted angular norms and all rational
arrays whose entries are at most `ηR`, `ηP`, `ηS`, `ηA` in absolute value: the bound `oddNormSum`
of the arrays is at most the bound of the entries of the array `k` times `oddNormDelta`, over
`2^(oddNormShift L k)`. -/
theorem oddNormSum_le_of_abs_le {M L : ℕ} {num : ℕ → ℕ → ℕ}
    (hnum : ∀ e, ∀ l < L, oddAngularNorm L e l = (num e l : ℝ) / 2 ^ (4 * L))
    {ΔR : Fin M → Fin L → ℚ} {ΔP : Fin (M + 1) → Fin L → ℚ} {ΔS ΔA : Fin M → Fin L → ℚ}
    {ηR ηP ηS ηA : ℝ} (hR : ∀ m l, |(ΔR m l : ℝ)| ≤ ηR) (hP : ∀ m l, |(ΔP m l : ℝ)| ≤ ηP)
    (hS : ∀ m l, |(ΔS m l : ℝ)| ≤ ηS) (hA : ∀ m l, |(ΔA m l : ℝ)| ≤ ηA) (k : OddArray)
    (a b : ℕ) :
    oddNormSum ΔR ΔP ΔS ΔA k a b ≤
      oddNormEta ηR ηP ηS ηA k * (oddNormDelta L M num k a b : ℝ) / 2 ^ oddNormShift L k := by
  cases k
  · exact absWeightedSum_le_of_abs_le (W := oddAngularNorm L b) ΔR hR (oddFreqWeight 2 a)
      (num b) (4 * L) fun l hl ↦ hnum b l hl
  · exact absWeightedSum_le_of_abs_le (W := oddAngularNorm L (b + 1)) ΔP hP (oddFreqWeight 2 a)
      (num (b + 1)) (4 * L) fun l hl ↦ hnum (b + 1) l hl
  · exact absWeightedSum_le_of_abs_le (W := fun l ↦ (oddFreqWeight 2 b l : ℝ)) ΔS hS
      (oddFreqWeight 2 a) (oddFreqWeight 2 b) 0 fun l _ ↦ by simp
  · exact absWeightedSum_le_of_abs_le (W := fun l ↦ (oddFreqWeight 1 b l : ℝ)) ΔA hA
      (oddFreqWeight 2 a) (oddFreqWeight 1 b) 0 fun l _ ↦ by simp

/-! ### The 29 factors -/

/-- The power of two under the weight in `l` of the factor `t`: `4 L` for the factors of the
radial and of the polar array, `0` for those of the swirl and of the pressure. -/
def eigenNormShift (L t : ℕ) : ℕ := oddNormShift L (eigenNormShape t).1

/-- The numerator of the norm bound of the factor table `t` over `2 ^ (120 + eigenNormShift L t)`,
for data rows of `L` slots: `oddNormNumerator` at the shape of the factor. -/
def eigenNormNumerator (L M : ℕ) (num : ℕ → ℕ → ℕ) (radRow polRow swRow prRow : ℕ → ℕ)
    (t : ℕ) : ℕ :=
  oddNormNumerator L M num radRow polRow swRow prRow (eigenNormShape t).1 (eigenNormShape t).2.1
    (eigenNormShape t).2.2

/-- The product of the two sums of weights of the factor `t`: `oddNormDelta` at the shape of the
factor. -/
def eigenNormDelta (L M : ℕ) (num : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  oddNormDelta L M num (eigenNormShape t).1 (eigenNormShape t).2.1 (eigenNormShape t).2.2

/-- The bound of the entries of the array of the factor `t`. -/
noncomputable def eigenNormEta (ηR ηP ηS ηA : ℝ) (t : ℕ) : ℝ :=
  oddNormEta ηR ηP ηS ηA (eigenNormShape t).1

/-- The bound of the entries of the array of the factor `t` is nonnegative if the four bounds
are. -/
theorem eigenNormEta_nonneg {ηR ηP ηS ηA : ℝ} (hR : 0 ≤ ηR) (hP : 0 ≤ ηP) (hS : 0 ≤ ηS)
    (hA : 0 ≤ ηA) (t : ℕ) : 0 ≤ eigenNormEta ηR ηP ηS ηA t :=
  oddNormEta_nonneg hR hP hS hA _

/-- **The norms of the 29 factor tables of packed data rows.** For every `M` and `L`, all rows,
every function `num` such that `num e l` is the numerator over `2^(4L)` of the weighted angular
norm `oddAngularNorm L e l` for `l < L`, and every `t < 29`: the norm of the factor table `t` of
the arrays of the data rows is at most the natural number `eigenNormNumerator` over
`2^(120 + eigenNormShift L t)`. -/
theorem eigenTableNorm_dataArray_le {M L : ℕ} {num : ℕ → ℕ → ℕ}
    (hnum : ∀ e, ∀ l < L, oddAngularNorm L e l = (num e l : ℝ) / 2 ^ (4 * L))
    {radRow polRow swRow prRow : ℕ → ℕ} {t : ℕ} (ht : t < 29) :
    eigenTableNorm (dataArray L M radRow) (dataArray L (M + 1) polRow) (dataArray L M swRow)
        (dataArray L M prRow) t ≤
      (eigenNormNumerator L M num radRow polRow swRow prRow t : ℝ) /
        2 ^ (120 + eigenNormShift L t) :=
  (eigenTableNorm_le_oddNormSum _ _ _ _ ht).trans
    (le_of_eq (oddNormSum_dataArray_eq hnum radRow polRow swRow prRow _ _ _))

/-- **The norms of the 29 factor tables of arrays with small entries.** For every `M` and `L`,
every function `num` of numerators of the weighted angular norms, all rational arrays whose
entries are at most `ηR`, `ηP`, `ηS`, `ηA` in absolute value, and every `t < 29`: the norm of the
factor table `t` of the arrays is at most the bound of the entries of its array times
`eigenNormDelta`, over `2^(eigenNormShift L t)`. -/
theorem eigenTableNorm_le_of_abs_le {M L : ℕ} {num : ℕ → ℕ → ℕ}
    (hnum : ∀ e, ∀ l < L, oddAngularNorm L e l = (num e l : ℝ) / 2 ^ (4 * L))
    {ΔR : Fin M → Fin L → ℚ} {ΔP : Fin (M + 1) → Fin L → ℚ} {ΔS ΔA : Fin M → Fin L → ℚ}
    {ηR ηP ηS ηA : ℝ} (hR : ∀ m l, |(ΔR m l : ℝ)| ≤ ηR) (hP : ∀ m l, |(ΔP m l : ℝ)| ≤ ηP)
    (hS : ∀ m l, |(ΔS m l : ℝ)| ≤ ηS) (hA : ∀ m l, |(ΔA m l : ℝ)| ≤ ηA) {t : ℕ}
    (ht : t < 29) :
    eigenTableNorm ΔR ΔP ΔS ΔA t ≤
      eigenNormEta ηR ηP ηS ηA t * (eigenNormDelta L M num t : ℝ) / 2 ^ eigenNormShift L t :=
  (eigenTableNorm_le_oddNormSum _ _ _ _ ht).trans
    (oddNormSum_le_of_abs_le hnum hR hP hS hA _ _ _)

end NavierStokes.Nonuniqueness.Exact.EigenResidual
