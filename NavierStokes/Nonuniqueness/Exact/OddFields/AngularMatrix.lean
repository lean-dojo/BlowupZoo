/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.AngularGram
public import NavierStokes.Nonuniqueness.Exact.OddFields.StageValues
public import CAS.Numerics.SinWeightBounds
public import CAS.Numerics.MapNormChecks
public import Upstream.SymLean.Numerics.RoundedQuotient

/-!
# The integer matrices of the angular parts of a stored odd field

## Motivation

The mass form of the 25 odd inverse fields is behind (4.81) of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 43-44). The kernel pairs the rounded first-stage rows of
two fields with the packed columns `massCol` of an integer matrix `angularEntry`
(`Exact/OddFields/StagePrograms.lean`). Is that integer matrix, over `2^193`, above the Gram
matrix of the scaled angular parts as a quadratic form, and do its columns meet the conditions
of level 8's `massEntry_eq`?

## The idea

The Gram numbers `angularGram` of the angular parts for the weight `sin θ` on `[0, π/2]` are
rational. For the radial and the polar component the matrix is diagonal, and after division by
the squares of the scales of the first stage the diagonal number is `2²⁰ / (4l+3)` or
`2¹⁸ / ((2l+1)(2l+2)(4l+3))`. The program takes `2^193` times these numbers rounded up, so
each diagonal entry is above its Gram number and the two forms compare term by term.

For the swirl the matrix is dense: `2²⁰` times the moments `(μ_|l-l'| - μ_(l+l'+2)) / 2` with
`μ_k = 1/(1 - 4k²)`. The program rounds `2^213` times a moment to the nearest integer, so every
entry is within `1/2`. For a vector `v` the errors add up to at most
`(1/2) (∑ |v_l|)² ≤ 75 ∑ v_l²` by the Cauchy-Schwarz inequality on 150 terms, and the program
adds `75` on the diagonal. So the form of the stored matrix is above the form of the moments.

The sizes are read off the same formulas: a quotient rounded up is at most its numerator, and
a rounded quotient `(a + b) / (2b)` is at most `m + 1` when `a ≤ 2bm`.

## Main results

* `angularDiag_le`, `natAbs_swirlEntry_le` (scope: all components, all columns): the sizes of
  the entries.
* `natAbs_angularEntry_le`, `massCol_lt`, `signedSlot_massCol` (all components `c`, all
  columns): the entries are at most `2^216` in absolute value, a packed column has 150 slots,
  and its slot `149 - l` holds the entry `l` for `l < 150`.
* `abs_angularGram_sub_swirlEntry_le` (all `l`, `l'`): a swirl entry without its diagonal `75`
  is within `1/2` of `2^213` times the moment.
* `sum_sum_mul_mul_angularGram_le` (all three components, all vectors on the 150 columns): the
  integer matrix over `2^193` is above the scaled Gram numbers as a quadratic form.

## Relations

Uses `CAS.Numerics.le_natCast_ceilDiv` (`CAS/Numerics/SinWeightBounds.lean`),
`CAS.Numerics.biasedPack_lt`, `signedSlot_biasedPack`, `fitsSlot_of_natAbs_le`
(`CAS/Numerics/PackedSlots.lean`), and the definitions
`angularDiag`, `swirlEntry`, `angularEntry`, `massCol` (`StagePrograms.lean`), `angularGram`,
`stageScale` (`StageValues.lean`), `PDE.Analysis.quarterSinMoment`. The theorems
`massCol_lt`, `signedSlot_massCol`, `natAbs_angularEntry_le` are the hypotheses `hMlt`, `hM`,
`hMb` of level 8's `massEntry_eq` (`Profile/FiniteRank/MassGramRows.lean`), and
`sum_sum_mul_mul_angularGram_le` is the twin of level 8's `sum_sum_massTheta_le_massHatPlus`
(`Profile/FiniteRank/MassMomentColumns.lean`). The rounding of a quotient is
`CAS.Numerics.abs_div_two_mul_sub_round_le` with `add_div_two_mul_le`
(`Upstream/SymLean/Numerics/RoundedQuotient.lean`, staged), the perturbation of a form SymLean's
`CAS.Numerics.sum_sum_mul_mul_le_of_abs_sub_le` (`CAS/Numerics/MapNormChecks.lean`), and the
size of a quotient rounded up Mathlib's `Nat.add_pred_div_lt`.

## What stays open

The sine rule on the two parts of one component from rounded rows, the twin of
`FiniteRank.sum_quarterSinWeight_mul_sq_le_massEntry_grid`, is not in this module: it is
`sum_quarterSinWeight_mul_sq_le_massEntry` in `MassRows.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.SpectralProfile.Eigenpair NavierStokes.Nonuniqueness.FiniteRank
open Finset

/-! ### Quadratic forms on `range n` -/

/-- A double sum divided by a constant, term by term. -/
private theorem sum_sum_mul_mul_div (n : ℕ) (v : ℕ → ℝ) (E : ℕ → ℕ → ℝ) (K : ℝ) :
    (∑ l ∈ range n, ∑ l' ∈ range n, v l * v l' * E l l') / K =
      ∑ l ∈ range n, ∑ l' ∈ range n, v l * v l' * (E l l' / K) := by
  rw [sum_div]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_div]
  exact sum_congr rfl fun l' _ ↦ mul_div_assoc _ _ _

/-- The form of a constant multiple of the identity is the constant times the sum of the
squares. Only the term `l' = l` of the inner sum is not zero. -/
private theorem sum_sum_mul_mul_ite (n : ℕ) (v : ℕ → ℝ) (c : ℝ) :
    ∑ l ∈ range n, ∑ l' ∈ range n, v l * v l' * (if l = l' then c else 0) =
      c * ∑ l ∈ range n, v l ^ 2 := by
  rw [mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [sum_eq_single l (fun l' _ hl' ↦ by simp [Ne.symm hl']) (fun h' ↦ absurd hl h')]
  simp only [ite_true]
  ring

/-- **Two diagonal forms.** If `A` and `B` vanish off the diagonal and `A l l ≤ B l l` for
`l < n`, the form of `A` on `range n` is at most the form of `B`, for every vector. The two
double sums compare term by term. -/
private theorem sum_sum_mul_mul_le_of_diag {n : ℕ} (v : ℕ → ℝ) {A B : ℕ → ℕ → ℝ}
    (hA : ∀ l l', l ≠ l' → A l l' = 0) (hB : ∀ l l', l ≠ l' → B l l' = 0)
    (h : ∀ l < n, A l l ≤ B l l) :
    ∑ l ∈ range n, ∑ l' ∈ range n, v l * v l' * A l l' ≤
      ∑ l ∈ range n, ∑ l' ∈ range n, v l * v l' * B l l' := by
  refine sum_le_sum fun l hl ↦ sum_le_sum fun l' _ ↦ ?_
  by_cases hll : l = l'
  · rw [← hll]
    exact mul_le_mul_of_nonneg_left (h l (mem_range.mp hl)) (mul_self_nonneg (v l))
  · exact le_of_eq (by rw [hA l l' hll, hB l l' hll])

/-- A form whose entries are within `ε` of another, on `range n`: SymLean's
`CAS.Numerics.sum_sum_mul_mul_le_of_abs_sub_le` for vectors and matrices indexed by natural
numbers. -/
private theorem sum_sum_range_mul_mul_le_of_abs_sub_le {n : ℕ} (v : ℕ → ℝ) {A B : ℕ → ℕ → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ l < n, ∀ l' < n, |A l l' - B l l'| ≤ ε) :
    ∑ l ∈ range n, ∑ l' ∈ range n, v l * v l' * A l l' ≤
      (∑ l ∈ range n, ∑ l' ∈ range n, v l * v l' * B l l') +
        n * ε * ∑ l ∈ range n, v l ^ 2 := by
  have h' := sum_sum_mul_mul_le_of_abs_sub_le (A := fun i j : Fin n ↦ A i j)
    (B := fun i j : Fin n ↦ B i j) hε (fun i j ↦ h i i.isLt j j.isLt) (fun i : Fin n ↦ v i)
  have e : ∀ C : ℕ → ℕ → ℝ, ∑ i : Fin n, ∑ j : Fin n, v i * v j * C i j =
      ∑ l ∈ range n, ∑ l' ∈ range n, v l * v l' * C l l' := fun C ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ ∑ j : Fin n, v l * v j * C l j) n]
    exact sum_congr rfl fun l _ ↦ Fin.sum_univ_eq_sum_range (fun l' ↦ v l * v l' * C l l') n
  rw [e A, e B, Fin.sum_univ_eq_sum_range (fun l ↦ v l ^ 2) n] at h'
  exact h'

/-! ### Sizes and packed columns -/

/-- The diagonal entries of the radial and the polar matrix are at most `2^213`, for every
component and every column: a quotient rounded up is at most its numerator. -/
theorem angularDiag_le (c l : ℕ) : angularDiag c l ≤ 2 ^ 213 := by
  have e : 4 * l + 3 - 1 = 4 * l + 2 := by omega
  have h0 : (2 ^ 213 + (4 * l + 2)) / (4 * l + 3) ≤ 2 ^ 213 := by
    have h := (Nat.add_pred_div_lt (b := 4 * l + 3) (n := 2 ^ 213) (by omega) (by norm_num)).le
    rw [Nat.add_sub_assoc (by omega), e] at h
    exact h
  have hb : 1 < (2 * l + 1) * (2 * l + 2) * (4 * l + 3) := by
    have h3 : 1 * 2 * 3 ≤ (2 * l + 1) * (2 * l + 2) * (4 * l + 3) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  have h1 : (2 ^ 211 + ((2 * l + 1) * (2 * l + 2) * (4 * l + 3) - 1)) /
      ((2 * l + 1) * (2 * l + 2) * (4 * l + 3)) ≤ 2 ^ 213 := by
    have h := (Nat.add_pred_div_lt (n := 2 ^ 211) hb (by norm_num)).le
    rw [Nat.add_sub_assoc (by omega)] at h
    exact h.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  unfold angularDiag
  cases Nat.beq c 0
  · exact h1
  · exact h0

/-- The swirl entries are at most `2^213 + 76` in absolute value, for all `l`, `l'`: the
rounded quotient is at most `2^213 + 1` in both branches, and the diagonal adds `75`. -/
theorem natAbs_swirlEntry_le (l l' : ℕ) : (swirlEntry l l').natAbs ≤ 2 ^ 213 + 76 := by
  have hS : 2 ≤ 4 * (l + l' + 2) ^ 2 := by
    have := pow_pos (show 0 < l + l' + 2 by omega) 2
    omega
  unfold swirlEntry
  cases h : Nat.beq l l'
  · have hne : l ≠ l' := by
      intro e
      rw [e, Nat.beq_refl] at h
      exact absurd h (by decide)
    have hD : 2 ≤ 4 * ((l - l') + (l' - l)) ^ 2 := by
      have := pow_pos (show 0 < (l - l') + (l' - l) by omega) 2
      omega
    have h1 : 4 * (l + l' + 2) ^ 2 - 1 ≤
        (4 * ((l - l') + (l' - l)) ^ 2 - 1) * (4 * (l + l' + 2) ^ 2 - 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h2 : 2 ^ 213 * (4 * (l + l' + 2) ^ 2 - 4 * ((l - l') + (l' - l)) ^ 2) ≤
        2 * ((4 * ((l - l') + (l' - l)) ^ 2 - 1) * (4 * (l + l' + 2) ^ 2 - 1)) * 2 ^ 213 := by
      rw [Nat.mul_comm _ (2 ^ 213)]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [Bool.cond_false, Int.natAbs_negOfNat]
    exact (add_div_two_mul_le h2).trans (Nat.add_le_add_left (by norm_num) _)
  · have h2 : 2 ^ 213 * (4 * (l + l' + 2) ^ 2) ≤ 2 * (4 * (l + l' + 2) ^ 2 - 1) * 2 ^ 213 := by
      rw [Nat.mul_comm _ (2 ^ 213)]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [Bool.cond_true, Int.natAbs_ofNat']
    exact (Nat.add_le_add_right (add_div_two_mul_le h2) 75).trans
      (le_of_eq (Nat.add_assoc _ 1 75))

/-- **The entries fit the bound of level 8's `massEntry_eq`**: at most `2^216` in absolute
value, for every component and all `l`, `l'` (no bound on the columns is needed). The entry is
`0`, a diagonal entry `angularDiag`, or a swirl entry. -/
theorem natAbs_angularEntry_le (c l l' : ℕ) : (angularEntry c l l').natAbs ≤ 2 ^ 216 := by
  have h213 : 2 ^ 213 + 76 ≤ 2 ^ 216 := by norm_num
  unfold angularEntry
  cases Nat.beq c 2
  · rw [Bool.cond_false]
    cases Nat.beq l l'
    · rw [Bool.cond_false, Int.natAbs_zero]
      exact Nat.zero_le _
    · rw [Bool.cond_true, Int.natAbs_ofNat']
      exact (angularDiag_le c l).trans ((Nat.le_add_right _ 76).trans h213)
  · rw [Bool.cond_true]
    exact (natAbs_swirlEntry_le l l').trans h213

/-- A packed column has 150 slots of width `massWidth`: the hypothesis `hMlt` of
`massEntry_eq`. It is a `biasedPack`. -/
theorem massCol_lt (c l' : ℕ) : massCol c l' < 2 ^ (massWidth * 150) :=
  biasedPack_lt massWidth 150 _

/-- **The packed column holds the entries**: the hypothesis `hM` of `massEntry_eq`, for every
component, every `l < 150` and every column `l'`. Slot `149 - l` of the pack holds the entry
`149 - (149 - l) = l`, which fits because it is at most `2^216` in absolute value. -/
theorem signedSlot_massCol {c l : ℕ} (hl : l < 150) (l' : ℕ) :
    signedSlot massWidth (149 - l) (massCol c l') = angularEntry c l l' := by
  have hw : 2 * 2 ^ 216 < 2 ^ massWidth := by
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right (by norm_num) (by decide)
  have e : 149 - (149 - l) = l := by omega
  have hfit : FitsSlot massWidth (angularEntry c (149 - (149 - l)) l') :=
    fitsSlot_of_natAbs_le (natAbs_angularEntry_le c _ l') hw
  have h : signedSlot massWidth (149 - l) (massCol c l') =
      angularEntry c (149 - (149 - l)) l' :=
    signedSlot_biasedPack (n := 150) (f := fun k ↦ angularEntry c (Nat.sub 149 k) l')
      (by omega) hfit
  rw [h, e]

/-- Off the swirl the integer matrix is diagonal: for a component `c ≠ 2` the entry is
`angularDiag c l` for `l = l'` and `0` otherwise. -/
theorem angularEntry_of_ne_two {c : ℕ} (hc : c ≠ 2) (l l' : ℕ) :
    angularEntry c l l' = if l = l' then (angularDiag c l : ℤ) else 0 := by
  have hb : Nat.beq c 2 = false := Bool.eq_false_iff.mpr fun h ↦ hc (Nat.eq_of_beq_eq_true h)
  unfold angularEntry
  rw [hb, Bool.cond_false]
  by_cases h : l = l'
  · rw [ite_eq_left h, ← h, Nat.beq_refl]
    exact Bool.cond_true
  · have hb' : Nat.beq l l' = false :=
      Bool.eq_false_iff.mpr fun h' ↦ h (Nat.eq_of_beq_eq_true h')
    rw [ite_eq_right h, hb']
    exact Bool.cond_false

/-! ### The radial and the polar matrix -/

/-- **A scaled diagonal number below its ceiling.** With `g q = p`, `(s t)² = p²` and a number
`D` above `t² K / (p q)`, the scaled number `g / s²` is at most `D / K`. Both sides are
multiplied by `K s² p²`. -/
private theorem div_mul_self_le_div {g s p q t K D : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : s ≠ 0)
    (hK : 0 < K) (hg0 : 0 ≤ g) (hg : g * q = p) (hst : (s * t) ^ 2 = p ^ 2)
    (hc : t * t * K / (p * q) ≤ D) : g / (s * s) ≤ D / K := by
  have hss : 0 < s * s := mul_self_pos.mpr hs
  rw [div_le_div_iff₀ hss hK]
  rw [div_le_iff₀ (mul_pos hp hq)] at hc
  have h3 := mul_le_mul_of_nonneg_right hc (mul_nonneg hg0 hss.le)
  have e1 : t * t * K * (g * (s * s)) = g * K * (p * p) := by linear_combination (g * K) * hst
  have e2 : D * (p * q) * (g * (s * s)) = D * (s * s) * (p * p) := by
    linear_combination (D * p * (s * s)) * hg
  rw [e1, e2] at h3
  exact le_of_mul_le_mul_right h3 (mul_pos hp hp)

/-- The radial diagonal: `2²⁰ / (4l+3)`, the Gram number over the square of the scale, is at
most `angularDiag 0 l / 2^193`, for every column. The program rounds `2^213 / (4l+3)` up. -/
theorem angularGram_zero_div_le (l : ℕ) :
    angularGram 0 l l / (stageScale 0 l * stageScale 0 l) ≤ (angularDiag 0 l : ℝ) / 2 ^ 193 := by
  have hG : angularGram 0 l l = 1 / (4 * (l : ℝ) + 3) :=
    (rfl : angularGram 0 l l = if l = l then 1 / (4 * (l : ℝ) + 3) else 0).trans
      (ite_eq_left rfl)
  have hs : stageScale 0 l = 1 / 2 ^ 10 := rfl
  have hD : angularDiag 0 l = (2 ^ 213 + (4 * l + 2)) / (4 * l + 3) := rfl
  have hq : (0 : ℝ) < 4 * (l : ℝ) + 3 := by positivity
  have ht : (2 : ℝ) ^ 10 ≠ 0 := pow_ne_zero 10 two_ne_zero
  have e : ∀ A : ℕ, A + (4 * l + 3) - 1 = A + (4 * l + 2) := fun A ↦ by omega
  have hceil := le_natCast_ceilDiv (2 ^ 213) (4 * l + 3) (by omega)
  rw [e, ← hD] at hceil
  have hc : (2 : ℝ) ^ 10 * 2 ^ 10 * 2 ^ 193 / (1 * (4 * (l : ℝ) + 3)) ≤
      (angularDiag 0 l : ℝ) := by
    have h213 : (2 : ℝ) ^ 10 * 2 ^ 10 * 2 ^ 193 = 2 ^ 213 := by norm_num
    rw [h213, one_mul]
    exact_mod_cast hceil
  rw [hG, hs]
  exact div_mul_self_le_div one_pos hq (one_div_ne_zero ht) (by positivity) (by positivity)
    (one_div_mul_cancel hq.ne') (by rw [one_div_mul_cancel ht]) hc

/-- The polar diagonal: `2¹⁸ / ((2l+1)(2l+2)(4l+3))`, the Gram number over the square of the
scale, is at most `angularDiag 1 l / 2^193`, for every column. The program rounds
`2^211 / ((2l+1)(2l+2)(4l+3))` up. -/
theorem angularGram_one_div_le (l : ℕ) :
    angularGram 1 l l / (stageScale 1 l * stageScale 1 l) ≤ (angularDiag 1 l : ℝ) / 2 ^ 193 := by
  have hG : angularGram 1 l l = (2 * (l : ℝ) + 1) * (2 * l + 2) / (4 * l + 3) :=
    (rfl : angularGram 1 l l =
      if l = l then (2 * (l : ℝ) + 1) * (2 * l + 2) / (4 * l + 3) else 0).trans
      (ite_eq_left rfl)
  have hs : stageScale 1 l = -((2 * (l : ℝ) + 1) * (2 * l + 2)) / 2 ^ 9 := rfl
  have hD : angularDiag 1 l = (2 ^ 211 + ((2 * l + 1) * (2 * l + 2) * (4 * l + 3) - 1)) /
      ((2 * l + 1) * (2 * l + 2) * (4 * l + 3)) := rfl
  have hp : (0 : ℝ) < (2 * (l : ℝ) + 1) * (2 * l + 2) := by positivity
  have hq : (0 : ℝ) < 4 * (l : ℝ) + 3 := by positivity
  have ht : (2 : ℝ) ^ 9 ≠ 0 := pow_ne_zero 9 two_ne_zero
  have hb : 0 < (2 * l + 1) * (2 * l + 2) * (4 * l + 3) := by positivity
  have hb1 : 1 ≤ (2 * l + 1) * (2 * l + 2) * (4 * l + 3) := Nat.succ_le_of_lt hb
  have hceil := le_natCast_ceilDiv (2 ^ 211) ((2 * l + 1) * (2 * l + 2) * (4 * l + 3)) hb
  rw [Nat.add_sub_assoc hb1, ← hD] at hceil
  have hc : (2 : ℝ) ^ 9 * 2 ^ 9 * 2 ^ 193 /
      ((2 * (l : ℝ) + 1) * (2 * l + 2) * (4 * l + 3)) ≤ (angularDiag 1 l : ℝ) := by
    have h211 : (2 : ℝ) ^ 9 * 2 ^ 9 * 2 ^ 193 = 2 ^ 211 := by norm_num
    rw [h211]
    exact_mod_cast hceil
  rw [hG, hs]
  exact div_mul_self_le_div hp hq (div_ne_zero (neg_ne_zero.mpr hp.ne') ht) (by positivity)
    (div_pos hp hq).le (div_mul_cancel₀ _ hq.ne')
    (by rw [div_mul_cancel₀ _ ht, neg_sq]) hc

/-- **The radial and the polar matrix are above their Gram numbers**, as quadratic forms on
the 150 columns, for the components `c ≠ 2` and every vector. Both matrices are diagonal, and
the diagonal entries are the Gram numbers rounded up on the grid `2⁻¹⁹³`. -/
theorem sum_sum_mul_mul_diagGram_le {c : Fin 3} (hc : c ≠ 2) (v : ℕ → ℝ) :
    ∑ l ∈ range 150, ∑ l' ∈ range 150,
        v l * v l' * (angularGram c l l' / (stageScale c l * stageScale c l')) ≤
      (∑ l ∈ range 150, ∑ l' ∈ range 150,
        v l * v l' * (angularEntry c l l' : ℝ)) / 2 ^ 193 := by
  have hc' : (c : ℕ) ≠ 2 := fun h ↦ hc (Fin.ext h)
  have hE : ∀ l : ℕ, (angularEntry c l l : ℝ) = (angularDiag c l : ℝ) := by
    intro l
    rw [angularEntry_of_ne_two hc', ite_eq_left (rfl : l = l), Int.cast_natCast]
  have hdiag : ∀ l : ℕ, angularGram c l l / (stageScale c l * stageScale c l) ≤
      (angularDiag c l : ℝ) / 2 ^ 193 := by
    intro l
    fin_cases c
    · exact angularGram_zero_div_le l
    · exact angularGram_one_div_le l
    · exact absurd rfl hc
  rw [sum_sum_mul_mul_div 150 v (fun l l' ↦ (angularEntry c l l' : ℝ)) (2 ^ 193)]
  refine sum_sum_mul_mul_le_of_diag v (fun l l' h ↦ ?_) (fun l l' h ↦ ?_) fun l _ ↦ ?_
  · rw [angularGram_of_ne hc h, zero_div]
  · rw [angularEntry_of_ne_two hc', ite_eq_right h, Int.cast_zero, zero_div]
  · rw [hE l]
    exact hdiag l

/-! ### The swirl matrix -/

/-- The moment combination on the diagonal, for real numbers: with `x = 4s² > 1`,
`A (1 - 1/(1 - x)) / 2 = A x / (2 (x - 1))`. -/
private theorem mul_one_sub_inv_div_two {A x : ℝ} (hx : 1 < x) :
    A * ((1 - 1 / (1 - x)) / 2) = A * x / (2 * (x - 1)) := by
  have h1 : 1 - x ≠ 0 := (sub_neg.mpr hx).ne
  have h2 : 2 * (x - 1) ≠ 0 := (mul_pos two_pos (sub_pos.mpr hx)).ne'
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / (1 - x) := ⟨_, rfl⟩
  have hy1 : y * (1 - x) = 1 := by rw [hy, one_div_mul_cancel h1]
  rw [← hy, eq_div_iff h2]
  linear_combination A * hy1

/-- The moment combination off the diagonal, for real numbers: with `x = 4d² > 1` and
`z = 4s² > 1`, `A (1/(1 - x) - 1/(1 - z)) / 2 = -A (z - x) / (2 (x - 1)(z - 1))`. -/
private theorem mul_inv_sub_inv_div_two {A x z : ℝ} (hx : 1 < x) (hz : 1 < z) :
    A * ((1 / (1 - x) - 1 / (1 - z)) / 2) = -(A * (z - x) / (2 * ((x - 1) * (z - 1)))) := by
  have h1 : 1 - x ≠ 0 := (sub_neg.mpr hx).ne
  have h2 : 1 - z ≠ 0 := (sub_neg.mpr hz).ne
  have h3 : 2 * ((x - 1) * (z - 1)) ≠ 0 :=
    (mul_pos two_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hz))).ne'
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / (1 - x) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / (1 - z) := ⟨_, rfl⟩
  have hy1 : y * (1 - x) = 1 := by rw [hy, one_div_mul_cancel h1]
  have hw1 : w * (1 - z) = 1 := by rw [hw, one_div_mul_cancel h2]
  rw [← hy, ← hw, ← neg_div, eq_div_iff h3]
  linear_combination (-(A * (z - 1))) * hy1 + (A * (x - 1)) * hw1

/-- `4k² > 1` in the real numbers for a positive natural number `k`. -/
private theorem one_lt_four_mul_cast_sq {k : ℕ} (hk : 0 < k) : (1 : ℝ) < 4 * (k : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  nlinarith [mul_self_nonneg ((k : ℝ) - 1)]

/-- **The swirl entries are the rounded moments.** For all `l`, `l'`, the entry `swirlEntry`
without the `75` of its diagonal is within `1/2` of `2^213` times the Gram number of
`sin((2l+2)θ)` and `sin((2l'+2)θ)`. Both are the same rational number, which the program rounds
to the nearest integer. -/
theorem abs_angularGram_sub_swirlEntry_le (l l' : ℕ) :
    |((2 ^ 213 : ℕ) : ℝ) * angularGram 2 l l' -
        ((swirlEntry l l' : ℝ) - if l = l' then 75 else 0)| ≤ 1 / 2 := by
  have hG : angularGram 2 l l' = (PDE.Analysis.quarterSinMoment (max l l' - min l l') -
      PDE.Analysis.quarterSinMoment (l + l' + 2)) / 2 := rfl
  have hm : ∀ k : ℕ, PDE.Analysis.quarterSinMoment k = 1 / (1 - 4 * (k : ℝ) ^ 2) := fun _ ↦ rfl
  have hs : 0 < l + l' + 2 := by omega
  have hs2 : 1 ≤ 4 * (l + l' + 2) ^ 2 := by
    have := pow_pos hs 2
    omega
  have hz := one_lt_four_mul_cast_sq hs
  rw [hG]
  by_cases h : l = l'
  · -- the diagonal
    have hd : max l l' - min l l' = 0 := by rw [h]; simp
    have hE : swirlEntry l l' =
        (((2 ^ 213 * (4 * (l + l' + 2) ^ 2) + (4 * (l + l' + 2) ^ 2 - 1)) /
          (2 * (4 * (l + l' + 2) ^ 2 - 1)) + 75 : ℕ) : ℤ) := by
      unfold swirlEntry
      rw [h, Nat.beq_refl]
      exact Bool.cond_true
    have e75 : ∀ q : ℕ, (((q + 75 : ℕ) : ℤ) : ℝ) - 75 = (q : ℝ) := fun q ↦ by
      push_cast
      ring
    have hm0 : PDE.Analysis.quarterSinMoment 0 = 1 := by simp [PDE.Analysis.quarterSinMoment]
    have hmom : ((2 ^ 213 : ℕ) : ℝ) * ((PDE.Analysis.quarterSinMoment 0 -
        PDE.Analysis.quarterSinMoment (l + l' + 2)) / 2) =
        ((2 ^ 213 * (4 * (l + l' + 2) ^ 2) : ℕ) : ℝ) /
          (2 * ((4 * (l + l' + 2) ^ 2 - 1 : ℕ) : ℝ)) := by
      rw [hm0, hm, mul_one_sub_inv_div_two hz]
      push_cast [Nat.cast_sub hs2]
      ring
    rw [hd, hmom, hE, ite_eq_left h, e75]
    exact abs_div_two_mul_sub_round_le _ (by omega)
  · -- off the diagonal
    have hd0 : 0 < (l - l') + (l' - l) := by omega
    have hd : max l l' - min l l' = (l - l') + (l' - l) := by
      rcases le_total l l' with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]
        omega
      · rw [max_eq_left hle, min_eq_right hle]
        omega
    have hd2 : 1 ≤ 4 * ((l - l') + (l' - l)) ^ 2 := by
      have := pow_pos hd0 2
      omega
    have hds : 4 * ((l - l') + (l' - l)) ^ 2 ≤ 4 * (l + l' + 2) ^ 2 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
    have hx := one_lt_four_mul_cast_sq hd0
    have hE : swirlEntry l l' =
        -(((2 ^ 213 * (4 * (l + l' + 2) ^ 2 - 4 * ((l - l') + (l' - l)) ^ 2) +
            (4 * ((l - l') + (l' - l)) ^ 2 - 1) * (4 * (l + l' + 2) ^ 2 - 1)) /
          (2 * ((4 * ((l - l') + (l' - l)) ^ 2 - 1) * (4 * (l + l' + 2) ^ 2 - 1))) : ℕ) : ℤ) := by
      have hb : Nat.beq l l' = false :=
        Bool.eq_false_iff.mpr fun h' ↦ h (Nat.eq_of_beq_eq_true h')
      unfold swirlEntry
      rw [hb]
      exact Bool.cond_false
    have e0 : ∀ (r : ℝ) (q : ℕ), -r - (((-(q : ℤ) : ℤ) : ℝ) - 0) = -(r - (q : ℝ)) :=
      fun r q ↦ by
        push_cast
        ring
    have hmom : ((2 ^ 213 : ℕ) : ℝ) *
        ((PDE.Analysis.quarterSinMoment ((l - l') + (l' - l)) -
          PDE.Analysis.quarterSinMoment (l + l' + 2)) / 2) =
        -(((2 ^ 213 * (4 * (l + l' + 2) ^ 2 - 4 * ((l - l') + (l' - l)) ^ 2) : ℕ) : ℝ) /
          (2 * (((4 * ((l - l') + (l' - l)) ^ 2 - 1) * (4 * (l + l' + 2) ^ 2 - 1) : ℕ) : ℝ))) := by
      rw [hm, hm, mul_inv_sub_inv_div_two hx hz]
      push_cast [Nat.cast_sub hs2, Nat.cast_sub hd2, Nat.cast_sub hds]
      ring
    rw [hd, hmom, hE, ite_eq_right h, e0, abs_neg]
    exact abs_div_two_mul_sub_round_le _
      (Nat.mul_pos (by omega) (by omega))

/-- **The swirl matrix is above its Gram numbers**, as a quadratic form on the 150 columns, for
every vector. Every entry without the diagonal `75` is within `1/2` of `2^213` times the moment,
and `75 = 150 / 2` on the diagonal pays for the 150 by 150 errors. -/
theorem sum_sum_mul_mul_swirlGram_le (v : ℕ → ℝ) :
    ∑ l ∈ range 150, ∑ l' ∈ range 150,
        v l * v l' * (angularGram 2 l l' / (stageScale 2 l * stageScale 2 l')) ≤
      (∑ l ∈ range 150, ∑ l' ∈ range 150,
        v l * v l' * (angularEntry ((2 : Fin 3) : ℕ) l l' : ℝ)) / 2 ^ 193 := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ 193 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have ht : (2 : ℝ) ^ 10 ≠ 0 := pow_ne_zero 10 two_ne_zero
  have hA : ((2 ^ 213 : ℕ) : ℝ) = 2 ^ 10 * 2 ^ 10 * K := by rw [hK]; norm_num
  have hst : (1 : ℝ) / 2 ^ 10 * 2 ^ 10 = 1 := one_div_mul_cancel ht
  have hs : ∀ l : ℕ, stageScale 2 l = 1 / 2 ^ 10 := fun _ ↦ rfl
  have hE : ∀ l l' : ℕ, angularEntry ((2 : Fin 3) : ℕ) l l' = swirlEntry l l' := fun _ _ ↦ rfl
  -- the scaled Gram number is `2^213` times the moment over `2^193`
  have hscale : ∀ l l' : ℕ, angularGram 2 l l' / (stageScale 2 l * stageScale 2 l') =
      ((2 ^ 213 : ℕ) : ℝ) * angularGram 2 l l' / K := by
    intro l l'
    have hss : (1 : ℝ) / 2 ^ 10 * (1 / 2 ^ 10) ≠ 0 :=
      mul_ne_zero (one_div_ne_zero ht) (one_div_ne_zero ht)
    rw [hs, hs, div_eq_div_iff hss hK0.ne', hA]
    linear_combination (-(angularGram 2 l l' * K * (1 / 2 ^ 10 * 2 ^ 10 + 1))) * hst
  have hround : ∀ l l' : ℕ, |angularGram 2 l l' / (stageScale 2 l * stageScale 2 l') -
      ((swirlEntry l l' : ℝ) - if l = l' then 75 else 0) / K| ≤ 1 / 2 / K := by
    intro l l'
    rw [hscale, ← sub_div, abs_div, abs_of_pos hK0]
    exact div_le_div_of_nonneg_right (abs_angularGram_sub_swirlEntry_le l l') hK0.le
  have hmain := sum_sum_range_mul_mul_le_of_abs_sub_le (n := 150) v
    (A := fun l l' ↦ angularGram 2 l l' / (stageScale 2 l * stageScale 2 l'))
    (B := fun l l' ↦ ((swirlEntry l l' : ℝ) - if l = l' then 75 else 0) / K)
    (ε := 1 / 2 / K) (div_nonneg (by norm_num) hK0.le) (fun l _ l' _ ↦ hround l l')
  rw [← hK]
  refine hmain.trans (le_of_eq ?_)
  have hsplit : ∀ l l' : ℕ, v l * v l' * (((swirlEntry l l' : ℝ) - if l = l' then 75 else 0) / K) =
      v l * v l' * ((swirlEntry l l' : ℝ) / K) -
        v l * v l' * (if l = l' then 75 / K else 0) := by
    intro l l'
    split_ifs <;> ring
  simp only [hsplit, sum_sub_distrib, hE]
  rw [sum_sum_mul_mul_ite, sum_sum_mul_mul_div]
  push_cast
  ring

/-! ### The three components -/

/-- **The integer matrix is above the scaled Gram numbers**, as a quadratic form on the 150
columns, for each of the three components and every vector: the form of
`angularGram c l l' / (λ_l λ_l')` with the scales `λ = stageScale c` is at most the form of
`angularEntry c` over `2^193`. The radial and the polar matrix are diagonal and rounded up; the
swirl matrix is rounded to the nearest integer with `75` added on the diagonal. -/
theorem sum_sum_mul_mul_angularGram_le (c : Fin 3) (v : ℕ → ℝ) :
    ∑ l ∈ Finset.range 150, ∑ l' ∈ Finset.range 150,
        v l * v l' * (angularGram c l l' / (stageScale c l * stageScale c l')) ≤
      (∑ l ∈ Finset.range 150, ∑ l' ∈ Finset.range 150,
        v l * v l' * (angularEntry c l l' : ℝ)) / 2 ^ 193 := by
  by_cases hc : c = 2
  · rw [hc]
    exact sum_sum_mul_mul_swirlGram_le v
  · exact sum_sum_mul_mul_diagGram_le hc v

end NavierStokes.Nonuniqueness.Exact.OddFields
