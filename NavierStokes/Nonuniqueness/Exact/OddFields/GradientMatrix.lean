/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.AngularMatrix
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientPrograms
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRowForm

/-!
# The integer matrices of the gradient rows of a stored odd field

## Motivation

(4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 43-44) needs a matrix above
the gradient Gram matrix of the 25 odd inverse fields. The kernel programs of the gradient rows
(`Exact/OddFields/GradientPrograms.lean`) pair the rounded first-stage rows of two fields with
the integer matrices `gradientEntry T t c` of two triples of rows. Are these integer matrices
above the scaled Gram numbers of the angular parts, as quadratic forms on the 150 columns?

## The idea

Five of the six matrices are as in the mass program. Three are diagonal with a diagonal that is
rounded up, so the forms compare term by term. The swirl matrix of triple `0` is `swirlEntry`,
which is within `1/2` of `2^213` times the Gram number and has `75` on the diagonal.

The sixth is the matrix of the three tangential swirl entries. Its Gram number is a moment part
plus the Gram number `evenSineQuotientGram l k` of the regular quotients
`sin((2l+2)θ) / sin θ`. That number is `∑_{i≤k} (1/(2l+2i+3) + 1/(2l-2i+1))`. With
`H n = ∑_{j<n} 1/(2j+1)` it equals `H (l+k+2) - H |l-k|`: one more term `i = k+1` adds
`1/(2(l+k+2)+1)` to the first sum and moves `|l-k|` by one, and the term that leaves or enters
`H |l-k|` is `1/(2l-2k-1)` with its sign. The program reads `2^195 H n` from a table whose slot
`n` is `∑_{j<n} ⌊2^195/(2j+1)⌋`, so a slot is below `2^195 H n` by at most `n`. The moment part
is one quotient rounded down. The three roundings have known signs, so an entry is within
`l + l' + 3` of `2^195` times the Gram number, at most `301` for `l, l' < 150`. The errors of a
form add up to at most `150 · 301 ∑ v_l² ≤ 2^16 ∑ v_l²` by the Cauchy-Schwarz inequality, and
the program adds `2^16` on the diagonal.

## Main results

* `Eigenpair.evenSineQuotientGram_eq_sub`, `evenSineQuotientGram_eq_sum_Ioc`,
  `evenSineQuotientGram_comm` (scope: all `l`, `k`): the Gram number of the regular quotients
  is `H (l+k+2) - H |l-k|`, which is `∑_{|l-k| < j ≤ l+k+2} 1/(2j-1)`, and it is symmetric.
* `FiniteRank.sum_sum_mul_mul_eq_of_diag` (all `n`, all vectors, all matrices that vanish off
  the diagonal) and `FiniteRank.sum_sum_mul_mul_le_of_abs_sub_shift_le` (all `n`, all vectors,
  all pairs of matrices): the form of a diagonal matrix, and the comparison of two forms whose
  entries are within `ε` after a shift `δ ≥ n ε` of one diagonal.
* `slot_of_oddReciprocalCheck`, `slot_oddReciprocal_mem`, `abs_slot_sub_oddReciprocal_le` (all
  exponents `e`, all lengths `n`, all tables that pass `oddReciprocalCheck e n`, all slots
  `k < n`), with `sum_range_div_odd_mem` (all `a`, `k`): the slots are the sums of the quotients
  rounded down, between `2^e H k - k` and `2^e H k`.
* `abs_swirlTangentialEntry_sub_le` (all tables that pass `oddReciprocalCheck 195 n`, all
  `l`, `l'` with `l + l' + 2 < n`) and `abs_swirlTangentialEntry_sub_le_of_lt` (the 150 columns
  and `n = 302`): an entry without the `2^16` of its diagonal is within `l + l' + 3`, so within
  `301`, of `2^195` times the Gram number.
* `two_mul_div_le_angularDiag`, `div_le_tangentialDiag`, `div_le_angularDiag_one` (all columns):
  the three diagonals are above their numbers.
* `sum_sum_mul_mul_radialGradient_le`, `sum_sum_mul_mul_gradientEntry_zero_one`,
  `sum_sum_mul_mul_swirlGradient_le`, `sum_sum_mul_mul_tangentialDiag_le`,
  `sum_sum_mul_mul_slopeDiag_le`, `sum_sum_mul_mul_swirlTangential_le` (all vectors on the 150
  columns; the last one for every table that passes `oddReciprocalCheck 195 302`): for each of
  the six rows `(t, c)` the form of `gradientEntry T t c` is at least the form of the scaled
  Gram numbers (it is zero for the row that is not used).
* `gradientCol_lt` (all tables, triples, components, columns): a packed column has 150 slots.

## Relations

Uses `evenSineQuotientGram` (`GradientSwirlQuotientGram.lean`), `angularGram`
(`StageValues.lean`), `PDE.Analysis.quarterSinMoment`, the definitions `tangentialDiag`,
`swirlTangentialEntry`, `gradientEntry`, `gradientCol`, `oddReciprocalCheck`
(`GradientPrograms.lean`), `angularDiag`, `swirlEntry` (`StagePrograms.lean`),
`abs_angularGram_sub_swirlEntry_le` (`AngularMatrix.lean`), SymLean's
`CAS.Numerics.sum_sum_mul_mul_le_of_abs_sub_le` (`CAS/Numerics/MapNormChecks.lean`),
`natCast_div_mem` (`CAS/Numerics/TrigFixedPoint.lean`), `le_natCast_ceilDiv`
(`CAS/Numerics/SinWeightBounds.lean`), `natAll_spec` (`CAS/Numerics/MatrixPositivity.lean`),
`biasedPack_lt` (`CAS/Numerics/PackedSlots.lean`). `swirlGradientGram l k`
(`GradientRowForm.lean`) is the right side of `integral_swirl_tangential_mul_sin`.
`sum_sum_mul_mul_swirlGram_le` of `AngularMatrix.lean` is a case of
`sum_sum_mul_mul_le_of_abs_sub_shift_le` (`ε = 1/2`, `δ = 75`); it is not rewritten here. The
mass twin of this module is `AngularMatrix.lean`.

## What stays open

`GradientMatrixSlots.lean` brings the six forms to the shape that `rowFormFive_le_rowGramOf`
takes, and `GradientRowConstant.lean` uses `evenSineQuotientGram_eq_sum_Ioc`. The sizes of the
entries (`natAbs_gradientEntry_le`, at most `2^216` for `l, l' < 150`) and the slots of the
packed columns (`signedSlot_gradientCol`), the hypotheses `hMb` and `hM` of level 8's
`massEntry_eq`, are theorems of `GradientMatrixSlots.lean`. The table of the
November data passes `oddReciprocalCheck 195 302`: `oddReciprocalTable_check`
(`ExactCert/OddFields/GradientPrograms.lean`), a kernel check. This module does not import it.
The six forms are used together, in that shape, in `rowFormFive_le_gradientRowGram`
(`GradientRowFinal.lean`). (4.82) is a theorem with no hypothesis
(`OddMatrix.grad_amplification_le`, `ExactCert/OddMatrix/GradientTest.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open Finset

/-! ### The Gram numbers of the regular quotients as sums of odd reciprocals -/

/-- The distance of two natural numbers with the truncated subtraction:
`max l k - min l k = (l - k) + (k - l)`. -/
private theorem max_sub_min_eq_add (l k : ℕ) : max l k - min l k = (l - k) + (k - l) := by
  rcases le_total l k with h | h
  · rw [max_eq_right h, min_eq_left h]
    omega
  · rw [max_eq_left h, min_eq_right h]
    omega

/-- The first `k` terms of `evenSineQuotientGram l`, for all `l`, `k`: with
`H n = ∑_{j<n} 1/(2j+1)` their sum is `H (l+k+1) - H |l+1-k|`. Induction on `k`: the term `k`
adds `1/(2(l+k+1)+1)` to the first sum, and `1/(2l-2k+1)` is the term that leaves `H |l+1-k|`
for `k ≤ l` and minus the term that enters it for `k > l`. -/
private theorem sum_range_quotient_terms (l k : ℕ) :
    ∑ i ∈ range k, (1 / (2 * (l : ℝ) + 2 * i + 3) + 1 / (2 * (l : ℝ) - 2 * i + 1)) =
      (∑ j ∈ range (l + k + 1), 1 / (2 * (j : ℝ) + 1)) -
        ∑ j ∈ range (l + 1 - k + (k - (l + 1))), 1 / (2 * (j : ℝ) + 1) := by
  induction k with
  | zero =>
    have e : l + 1 - 0 + (0 - (l + 1)) = l + 0 + 1 := by omega
    rw [e, sub_self, sum_range_zero]
  | succ k ih =>
    have hF : ∑ i ∈ range (k + 1),
        (1 / (2 * (l : ℝ) + 2 * i + 3) + 1 / (2 * (l : ℝ) - 2 * i + 1)) =
        (∑ i ∈ range k, (1 / (2 * (l : ℝ) + 2 * i + 3) + 1 / (2 * (l : ℝ) - 2 * i + 1))) +
          (1 / (2 * (l : ℝ) + 2 * k + 3) + 1 / (2 * (l : ℝ) - 2 * k + 1)) :=
      sum_range_succ _ k
    have hS : ∑ j ∈ range (l + k + 1 + 1), 1 / (2 * (j : ℝ) + 1) =
        (∑ j ∈ range (l + k + 1), 1 / (2 * (j : ℝ) + 1)) +
          1 / (2 * ((l + k + 1 : ℕ) : ℝ) + 1) :=
      sum_range_succ _ (l + k + 1)
    have e1 : l + (k + 1) + 1 = l + k + 1 + 1 := by omega
    have ha : 2 * ((l + k + 1 : ℕ) : ℝ) + 1 = 2 * (l : ℝ) + 2 * k + 3 := by
      push_cast
      ring
    rw [hF, ih, e1, hS, ha]
    rcases Nat.lt_or_ge l k with h | h
    · -- `l < k`: the distance grows by one and the new term has a negative denominator
      have h1 : l + 1 ≤ k := by omega
      obtain ⟨m, hm⟩ : ∃ m, k = l + 1 + m := Nat.exists_eq_add_of_le h1
      have eD : l + 1 - k + (k - (l + 1)) = m := by omega
      have eD' : l + 1 - (k + 1) + (k + 1 - (l + 1)) = m + 1 := by omega
      have hD : ∑ j ∈ range (m + 1), 1 / (2 * (j : ℝ) + 1) =
          (∑ j ∈ range m, 1 / (2 * (j : ℝ) + 1)) + 1 / (2 * (m : ℝ) + 1) :=
        sum_range_succ _ m
      have hk : (k : ℝ) = (l : ℝ) + 1 + m := by exact_mod_cast hm
      have hpos : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      have hb : 1 / (2 * (l : ℝ) - 2 * k + 1) = -(1 / (2 * (m : ℝ) + 1)) := by
        have h2 : 2 * (l : ℝ) - 2 * k + 1 = -(2 * (m : ℝ) + 1) := by
          linear_combination (-2 : ℝ) * hk
        rw [h2, div_eq_iff (neg_ne_zero.mpr hpos), neg_mul_neg, one_div_mul_cancel hpos]
      rw [eD, eD', hD, hb]
      ring
    · -- `k ≤ l`: the distance falls by one
      have h1 : k ≤ l := by omega
      obtain ⟨m, hm⟩ : ∃ m, l = k + m := Nat.exists_eq_add_of_le h1
      have eD : l + 1 - k + (k - (l + 1)) = m + 1 := by omega
      have eD' : l + 1 - (k + 1) + (k + 1 - (l + 1)) = m := by omega
      have hD : ∑ j ∈ range (m + 1), 1 / (2 * (j : ℝ) + 1) =
          (∑ j ∈ range m, 1 / (2 * (j : ℝ) + 1)) + 1 / (2 * (m : ℝ) + 1) :=
        sum_range_succ _ m
      have hl : (l : ℝ) = (k : ℝ) + m := by exact_mod_cast hm
      have hb : 2 * (l : ℝ) - 2 * k + 1 = 2 * (m : ℝ) + 1 := by
        linear_combination (2 : ℝ) * hl
      rw [eD, eD', hD, hb]
      ring

/-- **The Gram number of the regular quotients as a difference of two sums of odd
reciprocals.** For all `l`, `k`, with `H n = ∑_{j<n} 1/(2j+1)`,
`evenSineQuotientGram l k = H (l+k+2) - H ((l-k) + (k-l))`. The second index is the distance
`|l-k|`, written with the truncated subtraction as in `swirlTangentialEntry`. It is
`sum_range_quotient_terms` with `k + 1` terms. -/
theorem evenSineQuotientGram_eq_sub (l k : ℕ) :
    evenSineQuotientGram l k =
      (∑ j ∈ range (l + k + 2), 1 / (2 * (j : ℝ) + 1)) -
        ∑ j ∈ range ((l - k) + (k - l)), 1 / (2 * (j : ℝ) + 1) := by
  have h := sum_range_quotient_terms l (k + 1)
  have e1 : l + (k + 1) + 1 = l + k + 2 := by omega
  have e2 : l + 1 - (k + 1) + (k + 1 - (l + 1)) = (l - k) + (k - l) := by omega
  rw [e1, e2] at h
  exact h

/-- The sum of `1/(2j-1)` over `d < j ≤ d + m` is `H (d+m) - H d` with
`H n = ∑_{j<n} 1/(2j+1)`, for all `d`, `m`. Induction on `m`. -/
private theorem sum_Ioc_odd_reciprocal (d m : ℕ) :
    ∑ j ∈ Ioc d (d + m), 1 / (2 * (j : ℝ) - 1) =
      (∑ j ∈ range (d + m), 1 / (2 * (j : ℝ) + 1)) -
        ∑ j ∈ range d, 1 / (2 * (j : ℝ) + 1) := by
  induction m with
  | zero => rw [Nat.add_zero, Ioc_self, sum_empty, sub_self]
  | succ m ih =>
    have hI : ∑ j ∈ Ioc d (d + m + 1), 1 / (2 * (j : ℝ) - 1) =
        (∑ j ∈ Ioc d (d + m), 1 / (2 * (j : ℝ) - 1)) +
          1 / (2 * ((d + m + 1 : ℕ) : ℝ) - 1) :=
      sum_Ioc_succ_top (Nat.le_add_right d m) _
    have hS : ∑ j ∈ range (d + m + 1), 1 / (2 * (j : ℝ) + 1) =
        (∑ j ∈ range (d + m), 1 / (2 * (j : ℝ) + 1)) +
          1 / (2 * ((d + m : ℕ) : ℝ) + 1) :=
      sum_range_succ _ (d + m)
    have e : 2 * ((d + m + 1 : ℕ) : ℝ) - 1 = 2 * ((d + m : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [← Nat.add_assoc, hI, hS, ih, e]
    ring

/-- **The Gram number of the regular quotients in the form of the table.** For all `l`, `k`,
`evenSineQuotientGram l k = ∑_{|l-k| < j ≤ l+k+2} 1/(2j-1)`, with `|l-k| = max l k - min l k`.
The terms of the definition with `i > l` cancel in pairs (`evenSineQuotientGram_eq_sub`). -/
theorem evenSineQuotientGram_eq_sum_Ioc (l k : ℕ) :
    evenSineQuotientGram l k =
      ∑ j ∈ Ioc (max l k - min l k) (l + k + 2), 1 / (2 * (j : ℝ) - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, l + k + 2 = (l - k) + (k - l) + m :=
    Nat.exists_eq_add_of_le (by omega)
  rw [max_sub_min_eq_add, hm, sum_Ioc_odd_reciprocal, ← hm]
  exact evenSineQuotientGram_eq_sub l k

/-- The Gram numbers of the regular quotients are symmetric in the two columns, for all `l`,
`k`: both sides are `H (l+k+2) - H |l-k|` (`evenSineQuotientGram_eq_sub`). -/
theorem evenSineQuotientGram_comm (l k : ℕ) :
    evenSineQuotientGram l k = evenSineQuotientGram k l := by
  rw [evenSineQuotientGram_eq_sub l k, evenSineQuotientGram_eq_sub k l, Nat.add_comm (l - k),
    Nat.add_comm l k]


end NavierStokes.SpectralProfile.Eigenpair

namespace NavierStokes.Nonuniqueness.FiniteRank

open Finset

/-! ### Quadratic forms on `range n` -/

/-- **The form of a diagonal matrix.** If `D` vanishes off the diagonal, its form on `range n`
is `∑ l, D l l · v l ²`, for every `n` and every vector. Only the term `l' = l` of the inner sum
is not zero. -/
theorem sum_sum_mul_mul_eq_of_diag {n : ℕ} (v : ℕ → ℝ) {D : ℕ → ℕ → ℝ}
    (hD : ∀ l l', l ≠ l' → D l l' = 0) :
    ∑ l ∈ range n, ∑ l' ∈ range n, v l * v l' * D l l' =
      ∑ l ∈ range n, D l l * v l ^ 2 := by
  refine sum_congr rfl fun l hl ↦ ?_
  rw [sum_eq_single l (fun l' _ hl' ↦ by rw [hD l l' (Ne.symm hl'), mul_zero])
    (fun h' ↦ absurd hl h')]
  ring

/-- **A form whose entries are close to another with a raised diagonal.** Let `0 ≤ ε`,
`n ε ≤ δ`, and let every entry `A l l'` with `l, l' < n` be within `ε` of `B l l'` minus `δ` on
the diagonal. Then the form of `A` on `range n` is at most the form of `B`, for every vector.
SymLean's `CAS.Numerics.sum_sum_mul_mul_le_of_abs_sub_le` bounds the errors by `n ε ∑ v_l²`,
and the shift of the diagonal is `δ ∑ v_l²`. -/
theorem sum_sum_mul_mul_le_of_abs_sub_shift_le {n : ℕ} (v : ℕ → ℝ) {A B : ℕ → ℕ → ℝ}
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : n * ε ≤ δ)
    (h : ∀ l < n, ∀ l' < n, |A l l' - (B l l' - if l = l' then δ else 0)| ≤ ε) :
    ∑ l ∈ range n, ∑ l' ∈ range n, v l * v l' * A l l' ≤
      ∑ l ∈ range n, ∑ l' ∈ range n, v l * v l' * B l l' := by
  have h' := CAS.Numerics.sum_sum_mul_mul_le_of_abs_sub_le (A := fun i j : Fin n ↦ A i j)
    (B := fun i j : Fin n ↦ B i j - if (i : ℕ) = j then δ else 0) hε
    (fun i j ↦ h i i.isLt j j.isLt) (fun i : Fin n ↦ v i)
  have e : ∀ C : ℕ → ℕ → ℝ, ∑ i : Fin n, ∑ j : Fin n, v i * v j * C i j =
      ∑ l ∈ range n, ∑ l' ∈ range n, v l * v l' * C l l' := fun C ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ ∑ j : Fin n, v l * v j * C l j) n]
    exact sum_congr rfl fun l _ ↦ Fin.sum_univ_eq_sum_range (fun l' ↦ v l * v l' * C l l') n
  rw [e A, e (fun l l' ↦ B l l' - if l = l' then δ else 0),
    Fin.sum_univ_eq_sum_range (fun l ↦ v l ^ 2) n] at h'
  have hsplit : ∀ l l' : ℕ, v l * v l' * (B l l' - if l = l' then δ else 0) =
      v l * v l' * B l l' - v l * v l' * (if l = l' then δ else 0) := fun _ _ ↦ mul_sub _ _ _
  have hshift : ∑ l ∈ range n, ∑ l' ∈ range n, v l * v l' * (if l = l' then δ else 0) =
      δ * ∑ l ∈ range n, v l ^ 2 := by
    rw [sum_sum_mul_mul_eq_of_diag v (D := fun l l' ↦ if l = l' then δ else 0)
      (fun _ _ hll ↦ ite_eq_right hll), mul_sum]
    exact sum_congr rfl fun l _ ↦ by rw [ite_eq_left (rfl : l = l)]
  simp only [hsplit, sum_sub_distrib] at h'
  rw [hshift] at h'
  have hV : 0 ≤ ∑ l ∈ range n, v l ^ 2 := sum_nonneg fun l _ ↦ sq_nonneg (v l)
  have hle := mul_le_mul_of_nonneg_right hδ hV
  linarith

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.SpectralProfile.Eigenpair NavierStokes.Nonuniqueness.FiniteRank
open Finset

/-! ### The table of the sums of odd reciprocals -/

/-- **The slots of a checked table.** For every exponent `e`, every length `n` and every table
`T` with `oddReciprocalCheck e n T = true`, the slot `k < n` of width `204` of `T` is
`∑_{j<k} ⌊2^e / (2j+1)⌋`. Induction on `k` with the two parts of the check. -/
theorem slot_of_oddReciprocalCheck {e n T : ℕ} (h : oddReciprocalCheck e n T = true) {k : ℕ}
    (hk : k < n) : slot 204 k T = ∑ j ∈ range k, 2 ^ e / (2 * j + 1) := by
  unfold oddReciprocalCheck at h
  obtain ⟨h0, hall⟩ := Bool.and_eq_true_iff.mp h
  induction k with
  | zero =>
    rw [sum_range_zero]
    exact Nat.eq_of_beq_eq_true h0
  | succ k ih =>
    have hk1 : k < n - 1 := by omega
    have hstep : slot 204 (k + 1) T = slot 204 k T + 2 ^ e / (2 * k + 1) :=
      Nat.eq_of_beq_eq_true (natAll_spec hall hk1)
    rw [sum_range_succ, ← ih (by omega)]
    exact hstep

/-- **A sum of quotients rounded down.** For all natural `a`, `k`, the sum
`∑_{j<k} ⌊a / (2j+1)⌋` is between `a H k - k` and `a H k` with `H k = ∑_{j<k} 1/(2j+1)`: each
quotient loses less than one (`CAS.Numerics.natCast_div_mem`). -/
theorem sum_range_div_odd_mem (a k : ℕ) :
    ((∑ j ∈ range k, a / (2 * j + 1) : ℕ) : ℝ) ∈
      Set.Icc ((a : ℝ) * (∑ j ∈ range k, 1 / (2 * (j : ℝ) + 1)) - k)
        ((a : ℝ) * ∑ j ∈ range k, 1 / (2 * (j : ℝ) + 1)) := by
  have hterm : ∀ j : ℕ, ((a / (2 * j + 1) : ℕ) : ℝ) ∈
      Set.Icc ((a : ℝ) * (1 / (2 * (j : ℝ) + 1)) - 1) ((a : ℝ) * (1 / (2 * (j : ℝ) + 1))) := by
    intro j
    have h := natCast_div_mem a (2 * j + 1)
    have e : (a : ℝ) / ((2 * j + 1 : ℕ) : ℝ) = (a : ℝ) * (1 / (2 * (j : ℝ) + 1)) := by
      push_cast
      ring
    rw [e] at h
    exact ⟨h.1.le, h.2⟩
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := hterm k
    obtain ⟨i1, i2⟩ := ih
    rw [sum_range_succ, sum_range_succ, Nat.cast_add, Nat.cast_add, Nat.cast_one, mul_add]
    exact ⟨by linarith, by linarith⟩

/-- **The slots of a checked table as real numbers.** For every table `T` with
`oddReciprocalCheck e n T = true` and every `k < n`, the slot `k` is between `2^e H k - k` and
`2^e H k` with `H k = ∑_{j<k} 1/(2j+1)`: it is below its number, by at most `k`. -/
theorem slot_oddReciprocal_mem {e n T : ℕ} (h : oddReciprocalCheck e n T = true) {k : ℕ}
    (hk : k < n) :
    (slot 204 k T : ℝ) ∈
      Set.Icc ((2 : ℝ) ^ e * (∑ j ∈ range k, 1 / (2 * (j : ℝ) + 1)) - k)
        ((2 : ℝ) ^ e * ∑ j ∈ range k, 1 / (2 * (j : ℝ) + 1)) := by
  have hc : ((2 ^ e : ℕ) : ℝ) = 2 ^ e := by norm_num
  rw [slot_of_oddReciprocalCheck h hk, ← hc]
  exact sum_range_div_odd_mem (2 ^ e) k

/-- **The slots of a checked table are within `k` of their numbers**: for every table `T` with
`oddReciprocalCheck e n T = true` and every `k < n`,
`|slot 204 k T - 2^e ∑_{j<k} 1/(2j+1)| ≤ k`. The two-sided form is `slot_oddReciprocal_mem`. -/
theorem abs_slot_sub_oddReciprocal_le {e n T : ℕ} (h : oddReciprocalCheck e n T = true) {k : ℕ}
    (hk : k < n) :
    |(slot 204 k T : ℝ) - 2 ^ e * ∑ j ∈ range k, 1 / (2 * (j : ℝ) + 1)| ≤ k := by
  obtain ⟨h1, h2⟩ := slot_oddReciprocal_mem h hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### The matrix of the tangential swirl entries -/

/-- The moment combination on the diagonal, for real numbers: with `x = 4s² > 1`,
`A (1 + 1/(1 - x)) = A (x - 2) / (x - 1)`. -/
private theorem mul_one_add_inv {A x : ℝ} (hx : 1 < x) :
    A * (1 + 1 / (1 - x)) = A * (x - 2) / (x - 1) := by
  have h1 : 1 - x ≠ 0 := (sub_neg.mpr hx).ne
  have h2 : x - 1 ≠ 0 := (sub_pos.mpr hx).ne'
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / (1 - x) := ⟨_, rfl⟩
  have hy1 : y * (1 - x) = 1 := by rw [hy, one_div_mul_cancel h1]
  rw [← hy, eq_div_iff h2]
  linear_combination (-A) * hy1

/-- The moment combination off the diagonal, for real numbers: with `x = 4d² > 1` and
`z = 4s² > 1`, `A (1/(1 - x) + 1/(1 - z)) = -(A (x + z - 2) / ((x - 1)(z - 1)))`. -/
private theorem mul_inv_add_inv {A x z : ℝ} (hx : 1 < x) (hz : 1 < z) :
    A * (1 / (1 - x) + 1 / (1 - z)) = -(A * (x + z - 2) / ((x - 1) * (z - 1))) := by
  have h1 : 1 - x ≠ 0 := (sub_neg.mpr hx).ne
  have h2 : 1 - z ≠ 0 := (sub_neg.mpr hz).ne
  have h3 : (x - 1) * (z - 1) ≠ 0 := (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hz)).ne'
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / (1 - x) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / (1 - z) := ⟨_, rfl⟩
  have hy1 : y * (1 - x) = 1 := by rw [hy, one_div_mul_cancel h1]
  have hw1 : w * (1 - z) = 1 := by rw [hw, one_div_mul_cancel h2]
  rw [← hy, ← hw, ← neg_div, eq_div_iff h3]
  linear_combination (-(A * (z - 1))) * hy1 + (-(A * (x - 1))) * hw1

/-- The moment part of a tangential swirl entry in the diagonal form of the program, for all
`l`, `l'`: with `s = l + l' + 2`, the rational number
`2(l+1)(l'+1) 2^195 (4s²-2) / (4s²-1)` is `2^195` times `(2l+2)(2l'+2)/2 · (1 + m_s)`,
`m_s = 1/(1-4s²)`. -/
private theorem tangentialMoment_diag (l l' : ℕ) :
    ((2 * (l + 1) * (l' + 1) * 2 ^ 195 * (4 * (l + l' + 2) ^ 2 - 2) : ℕ) : ℝ) /
        ((4 * (l + l' + 2) ^ 2 - 1 : ℕ) : ℝ) =
      2 ^ 195 * ((2 * (l : ℝ) + 2) * (2 * (l' : ℝ) + 2) / 2 *
        (1 + PDE.Analysis.quarterSinMoment (l + l' + 2))) := by
  have hm : ∀ k : ℕ, PDE.Analysis.quarterSinMoment k = 1 / (1 - 4 * (k : ℝ) ^ 2) := fun _ ↦ rfl
  have h4 : ∀ k : ℕ, 0 < k → (1 : ℝ) < 4 * (k : ℝ) ^ 2 := fun k hk ↦ by
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
    nlinarith [mul_self_nonneg ((k : ℝ) - 1)]
  have hs : 0 < l + l' + 2 := by omega
  have hs2 : 2 ≤ 4 * (l + l' + 2) ^ 2 := by
    have := pow_pos hs 2
    omega
  have hs1 : 1 ≤ 4 * (l + l' + 2) ^ 2 := by omega
  have hz := h4 _ hs
  have hN : ((2 * (l + 1) * (l' + 1) * 2 ^ 195 * (4 * (l + l' + 2) ^ 2 - 2) : ℕ) : ℝ) =
      2 ^ 195 * ((2 * (l : ℝ) + 2) * (2 * (l' : ℝ) + 2) / 2) *
        (4 * ((l + l' + 2 : ℕ) : ℝ) ^ 2 - 2) := by
    push_cast [Nat.cast_sub hs2]
    ring
  have hD : ((4 * (l + l' + 2) ^ 2 - 1 : ℕ) : ℝ) = 4 * ((l + l' + 2 : ℕ) : ℝ) ^ 2 - 1 := by
    push_cast [Nat.cast_sub hs1]
    ring
  rw [hN, hD, hm, ← mul_one_add_inv hz]
  exact mul_assoc _ _ _

/-- The moment part of a tangential swirl entry in the off-diagonal form of the program, for
all `l ≠ l'`: with `d = (l - l') + (l' - l) > 0` and `s = l + l' + 2`, `2^195` times
`(2l+2)(2l'+2)/2 · (m_d + m_s)` is minus the rational number
`2(l+1)(l'+1) 2^195 (4d²+4s²-2) / ((4d²-1)(4s²-1))`. -/
private theorem tangentialMoment_offDiag {l l' : ℕ} (hd0 : 0 < (l - l') + (l' - l)) :
    2 ^ 195 * ((2 * (l : ℝ) + 2) * (2 * (l' : ℝ) + 2) / 2 *
        (PDE.Analysis.quarterSinMoment ((l - l') + (l' - l)) +
          PDE.Analysis.quarterSinMoment (l + l' + 2))) =
      -(((2 * (l + 1) * (l' + 1) * 2 ^ 195 *
          (4 * ((l - l') + (l' - l)) ^ 2 + 4 * (l + l' + 2) ^ 2 - 2) : ℕ) : ℝ) /
        (((4 * ((l - l') + (l' - l)) ^ 2 - 1) * (4 * (l + l' + 2) ^ 2 - 1) : ℕ) : ℝ)) := by
  have hm : ∀ k : ℕ, PDE.Analysis.quarterSinMoment k = 1 / (1 - 4 * (k : ℝ) ^ 2) := fun _ ↦ rfl
  have h4 : ∀ k : ℕ, 0 < k → (1 : ℝ) < 4 * (k : ℝ) ^ 2 := fun k hk ↦ by
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
    nlinarith [mul_self_nonneg ((k : ℝ) - 1)]
  have hs : 0 < l + l' + 2 := by omega
  have hs1 : 1 ≤ 4 * (l + l' + 2) ^ 2 := by
    have := pow_pos hs 2
    omega
  have hd1 : 1 ≤ 4 * ((l - l') + (l' - l)) ^ 2 := by
    have := pow_pos hd0 2
    omega
  have h2 : 2 ≤ 4 * ((l - l') + (l' - l)) ^ 2 + 4 * (l + l' + 2) ^ 2 := by omega
  have hx := h4 _ hd0
  have hz := h4 _ hs
  have hN : ((2 * (l + 1) * (l' + 1) * 2 ^ 195 *
      (4 * ((l - l') + (l' - l)) ^ 2 + 4 * (l + l' + 2) ^ 2 - 2) : ℕ) : ℝ) =
      2 ^ 195 * ((2 * (l : ℝ) + 2) * (2 * (l' : ℝ) + 2) / 2) *
        (4 * (((l - l') + (l' - l) : ℕ) : ℝ) ^ 2 + 4 * ((l + l' + 2 : ℕ) : ℝ) ^ 2 - 2) := by
    push_cast [Nat.cast_sub h2]
    ring
  have hD : (((4 * ((l - l') + (l' - l)) ^ 2 - 1) * (4 * (l + l' + 2) ^ 2 - 1) : ℕ) : ℝ) =
      (4 * (((l - l') + (l' - l) : ℕ) : ℝ) ^ 2 - 1) *
        (4 * ((l + l' + 2 : ℕ) : ℝ) ^ 2 - 1) := by
    push_cast [Nat.cast_sub hd1, Nat.cast_sub hs1]
    ring
  rw [hN, hD, hm, hm, ← mul_inv_add_inv hx hz]
  exact (mul_assoc _ _ _).symm

/-- **The tangential swirl entries are the rounded Gram numbers.** For every table `T` with
`oddReciprocalCheck 195 n T = true` and all `l`, `l'` with `l + l' + 2 < n`, the entry
`swirlTangentialEntry T l l'` without the `2^16` of its diagonal is within `l + l' + 3` of
`2^195` times `swirlGradientGram l l'`. The quotient of the moment part is rounded down, and
the two slots of the table are below `2^195 H (l+l'+2)` and `2^195 H |l-l'|` by at most
`l + l' + 2` and `|l-l'|` (`slot_oddReciprocal_mem`), with `evenSineQuotientGram_eq_sub`. -/
theorem abs_swirlTangentialEntry_sub_le {n T : ℕ} (hT : oddReciprocalCheck 195 n T = true)
    {l l' : ℕ} (hn : l + l' + 2 < n) :
    |(swirlTangentialEntry T l l' : ℝ) - (if l = l' then (2 : ℝ) ^ 16 else 0) -
        2 ^ 195 * swirlGradientGram l l'| ≤ (l : ℝ) + l' + 3 := by
  have hG : swirlGradientGram l l' = (2 * (l : ℝ) + 2) * (2 * (l' : ℝ) + 2) / 2 *
      (PDE.Analysis.quarterSinMoment (max l l' - min l l') +
        PDE.Analysis.quarterSinMoment (l + l' + 2)) + evenSineQuotientGram l l' := rfl
  obtain ⟨s1, s2⟩ := slot_oddReciprocal_mem hT hn
  obtain ⟨d1, d2⟩ := slot_oddReciprocal_mem hT (show (l - l') + (l' - l) < n by omega)
  have hds : (((l - l') + (l' - l) : ℕ) : ℝ) ≤ ((l + l' + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show (l - l') + (l' - l) ≤ l + l' + 2 by omega)
  have hsc : ((l + l' + 2 : ℕ) : ℝ) = (l : ℝ) + l' + 2 := by
    push_cast
    ring
  rw [hG, evenSineQuotientGram_eq_sub, max_sub_min_eq_add, mul_add ((2 : ℝ) ^ 195),
    mul_sub ((2 : ℝ) ^ 195)]
  by_cases h : l = l'
  · -- the diagonal
    have hEz : swirlTangentialEntry T l l' =
        (((2 * (l + 1) * (l' + 1) * 2 ^ 195 * (4 * (l + l' + 2) ^ 2 - 2)) /
            (4 * (l + l' + 2) ^ 2 - 1) + 2 ^ 16 : ℕ) : ℤ) +
          ((slot 204 (l + l' + 2) T : ℤ) - (slot 204 ((l - l') + (l' - l)) T : ℤ)) := by
      unfold swirlTangentialEntry
      rw [h, Nat.beq_refl]
      exact congrArg (fun z ↦ Int.add z _) Bool.cond_true
    have hE : (swirlTangentialEntry T l l' : ℝ) =
        (((2 * (l + 1) * (l' + 1) * 2 ^ 195 * (4 * (l + l' + 2) ^ 2 - 2)) /
            (4 * (l + l' + 2) ^ 2 - 1) : ℕ) : ℝ) + 2 ^ 16 +
          ((slot 204 (l + l' + 2) T : ℝ) - (slot 204 ((l - l') + (l' - l)) T : ℝ)) := by
      rw [hEz]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
      push_cast
      ring
    have hq := natCast_div_mem (2 * (l + 1) * (l' + 1) * 2 ^ 195 * (4 * (l + l' + 2) ^ 2 - 2))
      (4 * (l + l' + 2) ^ 2 - 1)
    obtain ⟨q1, q2⟩ := hq
    have hd : (l - l') + (l' - l) = 0 := by omega
    have hm0 : PDE.Analysis.quarterSinMoment ((l - l') + (l' - l)) = 1 := by
      rw [hd]
      simp [PDE.Analysis.quarterSinMoment]
    rw [hE, ite_eq_left h, hm0, ← tangentialMoment_diag l l', abs_le]
    exact ⟨by linarith, by linarith⟩
  · -- off the diagonal
    have hd0' : 0 < (l - l') + (l' - l) := by omega
    have hEz : swirlTangentialEntry T l l' =
        -(((2 * (l + 1) * (l' + 1) * 2 ^ 195 *
            (4 * ((l - l') + (l' - l)) ^ 2 + 4 * (l + l' + 2) ^ 2 - 2)) /
          ((4 * ((l - l') + (l' - l)) ^ 2 - 1) * (4 * (l + l' + 2) ^ 2 - 1)) : ℕ) : ℤ) +
          ((slot 204 (l + l' + 2) T : ℤ) - (slot 204 ((l - l') + (l' - l)) T : ℤ)) := by
      have hb : Nat.beq l l' = false :=
        Bool.eq_false_iff.mpr fun h' ↦ h (Nat.eq_of_beq_eq_true h')
      unfold swirlTangentialEntry
      rw [hb]
      exact congrArg (fun z ↦ Int.add z _) Bool.cond_false
    have hE : (swirlTangentialEntry T l l' : ℝ) =
        -(((2 * (l + 1) * (l' + 1) * 2 ^ 195 *
            (4 * ((l - l') + (l' - l)) ^ 2 + 4 * (l + l' + 2) ^ 2 - 2)) /
          ((4 * ((l - l') + (l' - l)) ^ 2 - 1) * (4 * (l + l' + 2) ^ 2 - 1)) : ℕ) : ℝ) +
          ((slot 204 (l + l' + 2) T : ℝ) - (slot 204 ((l - l') + (l' - l)) T : ℝ)) := by
      rw [hEz]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast]
    have hq := natCast_div_mem
      (2 * (l + 1) * (l' + 1) * 2 ^ 195 *
        (4 * ((l - l') + (l' - l)) ^ 2 + 4 * (l + l' + 2) ^ 2 - 2))
      ((4 * ((l - l') + (l' - l)) ^ 2 - 1) * (4 * (l + l' + 2) ^ 2 - 1))
    obtain ⟨q1, q2⟩ := hq
    rw [hE, ite_eq_right h, tangentialMoment_offDiag hd0', abs_le]
    exact ⟨by linarith, by linarith⟩

/-- **The tangential swirl entries of the 150 columns**: for every table `T` with
`oddReciprocalCheck 195 302 T = true` and all `l, l' < 150`, the entry without the `2^16` of its
diagonal is within `301` of `2^195` times the Gram number. A row of 150 errors is below `2^16`.
It is `abs_swirlTangentialEntry_sub_le` with `l + l' + 3 ≤ 301`. -/
theorem abs_swirlTangentialEntry_sub_le_of_lt {T : ℕ}
    (hT : oddReciprocalCheck 195 302 T = true) {l l' : ℕ} (hl : l < 150) (hl' : l' < 150) :
    |(swirlTangentialEntry T l l' : ℝ) - (if l = l' then (2 : ℝ) ^ 16 else 0) -
        2 ^ 195 * swirlGradientGram l l'| ≤ 301 := by
  have h1 : (l : ℝ) ≤ 149 := by exact_mod_cast (show l ≤ 149 by omega)
  have h2 : (l' : ℝ) ≤ 149 := by exact_mod_cast (show l' ≤ 149 by omega)
  exact (abs_swirlTangentialEntry_sub_le hT (l := l) (l' := l') (by omega)).trans
    (by linarith)

/-! ### The three diagonals -/

/-- The radial diagonal of triple `0`: `2 · 2^213 / (4l+3)` is at most twice `angularDiag 0 l`,
for every column. The program rounds `2^213 / (4l+3)` up. -/
theorem two_mul_div_le_angularDiag (l : ℕ) :
    2 * 2 ^ 213 / (4 * (l : ℝ) + 3) ≤ ((Nat.mul 2 (angularDiag 0 l) : ℕ) : ℝ) := by
  have hD : angularDiag 0 l = (2 ^ 213 + (4 * l + 2)) / (4 * l + 3) := rfl
  have e : ∀ A : ℕ, A + (4 * l + 3) - 1 = A + (4 * l + 2) := fun A ↦ by omega
  have hceil := le_natCast_ceilDiv (2 ^ 213) (4 * l + 3) (by omega)
  rw [e, ← hD] at hceil
  have hc : (2 : ℝ) ^ 213 / (4 * (l : ℝ) + 3) ≤ (angularDiag 0 l : ℝ) := by
    exact_mod_cast hceil
  have hcast : ((Nat.mul 2 (angularDiag 0 l) : ℕ) : ℝ) = 2 * (angularDiag 0 l : ℝ) := by
    change ((2 * angularDiag 0 l : ℕ) : ℝ) = 2 * (angularDiag 0 l : ℝ)
    push_cast
    ring
  rw [hcast, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

/-- The diagonal of the row `A` of triple `1`: `((2l+1)(2l+2) - 2) 2^195 / (4l+3)` is at most
`tangentialDiag l`, for every column. The program rounds the quotient down and adds one
(`CAS.Numerics.natCast_div_mem`). -/
theorem div_le_tangentialDiag (l : ℕ) :
    ((2 * (l : ℝ) + 1) * (2 * l + 2) - 2) * 2 ^ 195 / (4 * l + 3) ≤ (tangentialDiag l : ℝ) := by
  have hD : tangentialDiag l =
      ((2 * l + 1) * (2 * l + 2) - 2) * 2 ^ 195 / (4 * l + 3) + 1 := rfl
  have h2' : 1 * 2 ≤ (2 * l + 1) * (2 * l + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 2 ≤ (2 * l + 1) * (2 * l + 2) := by omega
  have hN : ((((2 * l + 1) * (2 * l + 2) - 2) * 2 ^ 195 : ℕ) : ℝ) / ((4 * l + 3 : ℕ) : ℝ) =
      ((2 * (l : ℝ) + 1) * (2 * l + 2) - 2) * 2 ^ 195 / (4 * l + 3) := by
    push_cast [Nat.cast_sub h2]
    ring
  have h := (natCast_div_mem (((2 * l + 1) * (2 * l + 2) - 2) * 2 ^ 195) (4 * l + 3)).1
  rw [hN] at h
  have hT : (tangentialDiag l : ℝ) =
      ((((2 * l + 1) * (2 * l + 2) - 2) * 2 ^ 195 / (4 * l + 3) : ℕ) : ℝ) + 1 := by
    rw [hD]
    exact Nat.cast_add_one _
  rw [hT]
  linarith

/-- The diagonal of the slope row of triple `1`: `2^211 / ((2l+1)(2l+2)(4l+3))` is at most
`angularDiag 1 l`, for every column. The program rounds the quotient up. -/
theorem div_le_angularDiag_one (l : ℕ) :
    2 ^ 211 / ((2 * (l : ℝ) + 1) * (2 * l + 2) * (4 * l + 3)) ≤ (angularDiag 1 l : ℝ) := by
  have hD : angularDiag 1 l = (2 ^ 211 + ((2 * l + 1) * (2 * l + 2) * (4 * l + 3) - 1)) /
      ((2 * l + 1) * (2 * l + 2) * (4 * l + 3)) := rfl
  have hb : 0 < (2 * l + 1) * (2 * l + 2) * (4 * l + 3) := by positivity
  have hb1 : 1 ≤ (2 * l + 1) * (2 * l + 2) * (4 * l + 3) := Nat.succ_le_of_lt hb
  have hceil := le_natCast_ceilDiv (2 ^ 211) ((2 * l + 1) * (2 * l + 2) * (4 * l + 3)) hb
  rw [Nat.add_sub_assoc hb1, ← hD] at hceil
  exact_mod_cast hceil

/-! ### The six forms -/

/-- A diagonal entry given by `cond` on the diagonal. -/
private theorem cond_beq_self (l : ℕ) (x y : ℤ) : cond (Nat.beq l l) x y = x := by
  rw [Nat.beq_refl]
  exact Bool.cond_true

/-- A diagonal entry given by `cond` off the diagonal. -/
private theorem cond_beq_of_ne {l l' : ℕ} (h : l ≠ l') (x y : ℤ) :
    cond (Nat.beq l l') x y = y := by
  have hb : Nat.beq l l' = false := Bool.eq_false_iff.mpr fun h' ↦ h (Nat.eq_of_beq_eq_true h')
  rw [hb]
  exact Bool.cond_false

/-- **A real diagonal below a natural diagonal.** If `g l ≤ d l` for every `l`, the form of the
diagonal matrix with the entries `g l` is at most the form of the integer matrix with
`d l` on the diagonal, written with `cond` as in the programs, on `range n`, for every `n` and
every vector. Both forms are single sums (`FiniteRank.sum_sum_mul_mul_eq_of_diag`). -/
private theorem sum_sum_mul_mul_le_condDiag {g : ℕ → ℝ} {d : ℕ → ℕ} (h : ∀ l, g l ≤ (d l : ℝ))
    (v : ℕ → ℝ) (n : ℕ) :
    ∑ l ∈ range n, ∑ l' ∈ range n, v l * v l' * (if l = l' then g l else 0) ≤
      ∑ l ∈ range n, ∑ l' ∈ range n,
        v l * v l' * ((cond (Nat.beq l l') ((d l : ℕ) : ℤ) 0 : ℤ) : ℝ) := by
  rw [sum_sum_mul_mul_eq_of_diag v (D := fun l l' ↦ if l = l' then g l else 0)
      (fun _ _ hll ↦ ite_eq_right hll),
    sum_sum_mul_mul_eq_of_diag v
      (D := fun l l' ↦ ((cond (Nat.beq l l') ((d l : ℕ) : ℤ) 0 : ℤ) : ℝ))
      (fun _ _ hll ↦ by simp only [cond_beq_of_ne hll, Int.cast_zero])]
  refine sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg (v l))
  rw [ite_eq_left (rfl : l = l), cond_beq_self, Int.cast_natCast]
  exact h l

/-- **Triple `0`, row `X`**: the form of `2 · 2^213 / (4l+3)` on the diagonal is at most the
form of `gradientEntry T 0 0`, on the 150 columns, for every table and every vector. The
matrix is diagonal with twice `angularDiag 0 l` (`two_mul_div_le_angularDiag`). -/
theorem sum_sum_mul_mul_radialGradient_le (T : ℕ) (v : ℕ → ℝ) :
    ∑ l ∈ range 150, ∑ l' ∈ range 150,
        v l * v l' * (if l = l' then 2 * 2 ^ 213 / (4 * (l : ℝ) + 3) else 0) ≤
      ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (gradientEntry T 0 0 l l' : ℝ) := by
  have hE : ∀ l l' : ℕ, gradientEntry T 0 0 l l' =
      cond (Nat.beq l l') ((Nat.mul 2 (angularDiag 0 l) : ℕ) : ℤ) 0 := fun _ _ ↦ rfl
  simp only [hE]
  exact sum_sum_mul_mul_le_condDiag (g := fun l ↦ 2 * 2 ^ 213 / (4 * (l : ℝ) + 3))
    (d := fun l ↦ Nat.mul 2 (angularDiag 0 l)) two_mul_div_le_angularDiag v 150

/-- **Triple `0`, the row that is not used**: `gradientEntry T 0 1` is the zero matrix, for
every table and all `l`, `l'`. -/
theorem gradientEntry_zero_one (T l l' : ℕ) : gradientEntry T 0 1 l l' = 0 := rfl

/-- The form of the zero matrix `gradientEntry T 0 1` is zero, for every table and every
vector. -/
theorem sum_sum_mul_mul_gradientEntry_zero_one (T : ℕ) (v : ℕ → ℝ) :
    ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (gradientEntry T 0 1 l l' : ℝ) = 0 := by
  simp only [gradientEntry_zero_one, Int.cast_zero, mul_zero, sum_const_zero]

/-- **Triple `0`, row `-dC`**: the form of `2^213` times the swirl Gram numbers `angularGram 2`
is at most the form of `gradientEntry T 0 2`, which is `swirlEntry`, on the 150 columns, for
every table and every vector. Every entry without the diagonal `75` is within `1/2`
(`abs_angularGram_sub_swirlEntry_le`), and `75 = 150 / 2`. -/
theorem sum_sum_mul_mul_swirlGradient_le (T : ℕ) (v : ℕ → ℝ) :
    ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (2 ^ 213 * angularGram 2 l l') ≤
      ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (gradientEntry T 0 2 l l' : ℝ) := by
  have hE : ∀ l l' : ℕ, gradientEntry T 0 2 l l' = swirlEntry l l' := fun _ _ ↦ rfl
  have e213 : ((2 ^ 213 : ℕ) : ℝ) = 2 ^ 213 := by norm_num
  simp only [hE]
  refine sum_sum_mul_mul_le_of_abs_sub_shift_le (n := 150) v (ε := 1 / 2) (δ := 75)
    (by norm_num) (by norm_num) fun l _ l' _ ↦ ?_
  have h := abs_angularGram_sub_swirlEntry_le l l'
  rw [e213] at h
  exact h

/-- **Triple `1`, row `A`**: the form of `((2l+1)(2l+2) - 2) 2^195 / (4l+3)` on the diagonal is
at most the form of `gradientEntry T 1 0`, on the 150 columns, for every table and every
vector. The matrix is diagonal with `tangentialDiag l` (`div_le_tangentialDiag`). -/
theorem sum_sum_mul_mul_tangentialDiag_le (T : ℕ) (v : ℕ → ℝ) :
    ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' *
        (if l = l' then ((2 * (l : ℝ) + 1) * (2 * l + 2) - 2) * 2 ^ 195 / (4 * l + 3) else 0) ≤
      ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (gradientEntry T 1 0 l l' : ℝ) := by
  have hE : ∀ l l' : ℕ, gradientEntry T 1 0 l l' =
      cond (Nat.beq l l') ((tangentialDiag l : ℕ) : ℤ) 0 := fun _ _ ↦ rfl
  simp only [hE]
  exact sum_sum_mul_mul_le_condDiag
    (g := fun l ↦ ((2 * (l : ℝ) + 1) * (2 * l + 2) - 2) * 2 ^ 195 / (4 * l + 3))
    (d := tangentialDiag) div_le_tangentialDiag v 150

/-- **Triple `1`, the slope row**: the form of `2^211 / ((2l+1)(2l+2)(4l+3))` on the diagonal
is at most the form of `gradientEntry T 1 1`, on the 150 columns, for every table and every
vector. The matrix is diagonal with `angularDiag 1 l` (`div_le_angularDiag_one`). -/
theorem sum_sum_mul_mul_slopeDiag_le (T : ℕ) (v : ℕ → ℝ) :
    ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' *
        (if l = l' then 2 ^ 211 / ((2 * (l : ℝ) + 1) * (2 * l + 2) * (4 * l + 3)) else 0) ≤
      ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (gradientEntry T 1 1 l l' : ℝ) := by
  have hE : ∀ l l' : ℕ, gradientEntry T 1 1 l l' =
      cond (Nat.beq l l') ((angularDiag 1 l : ℕ) : ℤ) 0 := fun _ _ ↦ rfl
  simp only [hE]
  exact sum_sum_mul_mul_le_condDiag
    (g := fun l ↦ 2 ^ 211 / ((2 * (l : ℝ) + 1) * (2 * l + 2) * (4 * l + 3)))
    (d := angularDiag 1) div_le_angularDiag_one v 150

/-- **Triple `1`, row `C`**: for every table `T` with `oddReciprocalCheck 195 302 T = true`,
the form of `2^195` times the Gram numbers `swirlGradientGram` of the three tangential swirl
entries is at most the form of `gradientEntry T 1 2`, which is `swirlTangentialEntry T`, on the
150 columns, for every vector. Every entry without the diagonal `2^16` is within `301`
(`abs_swirlTangentialEntry_sub_le_of_lt`), and `150 · 301 ≤ 2^16`. -/
theorem sum_sum_mul_mul_swirlTangential_le {T : ℕ} (hT : oddReciprocalCheck 195 302 T = true)
    (v : ℕ → ℝ) :
    ∑ l ∈ range 150, ∑ l' ∈ range 150,
        v l * v l' * (2 ^ 195 * swirlGradientGram l l') ≤
      ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (gradientEntry T 1 2 l l' : ℝ) := by
  have hE : ∀ l l' : ℕ, gradientEntry T 1 2 l l' = swirlTangentialEntry T l l' :=
    fun _ _ ↦ rfl
  simp only [hE]
  refine sum_sum_mul_mul_le_of_abs_sub_shift_le (n := 150) v (ε := 301) (δ := 2 ^ 16)
    (by norm_num) (by norm_num) fun l hl l' hl' ↦ ?_
  rw [abs_sub_comm]
  exact abs_swirlTangentialEntry_sub_le_of_lt hT hl hl'

/-! ### The packed columns -/

/-- A packed column of the gradient matrices has 150 slots of width `massWidth`, for every
table, triple, component and column: the hypothesis `hMlt` of level 8's `massEntry_eq`. It is a
`biasedPack`. Twin of `massCol_lt`. -/
theorem gradientCol_lt (T t c l' : ℕ) : gradientCol T t c l' < 2 ^ (massWidth * 150) :=
  biasedPack_lt massWidth 150 _

end NavierStokes.Nonuniqueness.Exact.OddFields
