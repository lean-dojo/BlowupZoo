/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorLeafNear

/-!
# The 27 leaves of the row program of the operator, in the sum of absolute values

## Motivation

The certificate of the operator part of (4.77) of arXiv:2509.25116v3 (p. 43) needs, for each of
the 27 leaves of its row expressions, the sum over the slots of the absolute differences of
the integer leaf over its grid and the exact leaf. Which exact scalars and which exact angular
rows does each leaf stand against, and what is the bound?

## The idea

Each exact leaf is one combination of angular rows, or a sum of two, by its definition or by
the identities of `OperatorLeafNear.lean`, and the program holds the sum of products of the
integers of a vector of scalars and of a family of stored rows. So every leaf is a case of the
three general statements with numbers: a rounded leaf is within `E A₁ + Hs (n η) + n / 2^(p+1)`,
a leaf moved up within `E A₁ + Hs (n η)`, and a sum of two series within the sum of two such
bounds, where `E` bounds the sum over the columns of the distances of the scalars, `Hs` the sum
of the sizes of the exact scalars, `A₁ 2 ^ b` the sums of the absolute values of the integers
of a stored row, and `η` the distance of an entry of a stored row from the exact row. These six
hypotheses on a series are one record `SeriesNear a b n s Λ H R E Hs A₁ η`, so the statement of
a leaf names only what is its own: the exact scalars `H`, the exact rows `R` and the exact
leaf. The leaf `23` is the row `(1, 0, 1)` of `2 cos θ` on both sides.

## Main results

All for every even field `B`, profile `A`, table coefficients `c`, every `β`, and all integer
data `s`, `Λ` (scope: all). The program minus the exact leaf, summed over `n` slots; each
hypothesis `h` is a record `SeriesNear` with the exact scalars and the exact rows of the leaf.

* `sum_abs_leaf_six_sub_le`, …, `sum_abs_leaf_twelve_sub_le`: the weighted derivatives, the `θ`
  derivatives and the swirl quotient of the field (`opLeaves B A c β 6`, …, `12`), rounded.
* `sum_abs_leaf_thirteen_sub_le`, …, `sum_abs_leaf_twentyTwo_sub_le`: the ten series of the
  profile (`opLeaves B A c β 13`, …, `22`), rounded.
* `sum_abs_leaf_zero_sub_le`, `sum_abs_leaf_one_sub_le`, `sum_abs_leaf_two_sub_le`:
  `B.scale ^ 2` times the field-only parts (`opLeaves B A c β 0`, `1`, `2`), two series each,
  moved up; they need `B.scale ≠ 0`.
* `sum_abs_table_leaf_sub_le`, `sum_abs_leaf_twentyFour_sub_le`,
  `sum_abs_leaf_twentyFive_sub_le`, `sum_abs_leaf_twentySix_sub_le`: `B.scale ^ 2` times the
  rows of the table (`opLeaves B A c β 24`, `25`, `26`), moved up. `tabTheta_two` (all `L`):
  the third row of the tables is the swirl row.
* `sum_abs_leaf_twentyThree_sub`: the leaf `23` has distance `0`.

## Relations

`SeriesNear`, `sum_abs_round_div_sub_le_of_stored`, `sum_abs_cast_mul_div_sub_le_of_stored`,
`sum_abs_cast_mul_div_sub_add_le_of_stored`, `evFieldW_one_eq_scaled`,
`evFieldDθ_one_eq_scaled`, `sq_smul_evFieldF_zero_series`, `sq_smul_evFieldF_one_series`,
`sq_smul_evFieldF_two_series`, `smul_tableLaurentRow`, and the leaves `3`, `4`, `5`
(`Exact/InverseResidual/OperatorLeafNear.lean`); `profU_one_eq`, `profW_one_eq`,
`profDθ_one_eq` (`Exact/InverseResidual/OperatorSeriesNear.lean`); `opLeaves`, `twoCosRow`
(`Exact/InverseResidual/OperatorRowsNear.lean`); `OperatorKernel.leaf_twentyThree`
(`Exact/InverseResidual/OperatorRowSpec.lean`). The hypotheses on the stored rows have the
form of `abs_angEntry_…_sub_le` (`Exact/InverseResidual/AngularRowSound.lean`) and of the exact
families (`Exact/InverseResidual/AngularRowExact.lean`); those on the scalars come from the
first stages and, for the rounded vectors of `scalarsOf`, from
`OperatorKernel.abs_weightedVec_sub_le`, `abs_driftVec_sub_le`, `abs_driftQuot_sub_le`,
`abs_cos_mul_sub_le`, `abs_neg_cos_mul_sub_le`. The bounds are the hypothesis `hρ` of
`RowExpr.sum_abs_coeff_sub_le` (`Upstream/SymLean/Numerics/RowExprL1.lean`).

## What stays open

That the leaves of the program are the packed rows of the integers on the left sides (the
fits of the vectors of scalars and of the series) is not proved here. For the November data
it is proved in `ExactCert/OperatorRows/LeafRounded.lean` and `LeafMoved.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile (CandidateCoefficients evenAngularEigenvalue)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients rowCombination)
open NavierStokes.Nonuniqueness.Determinant (profScalarLaurent profScalarDerivLaurent
  profPolarLaurent profPolarDerivLaurent profSwirlLaurent profSwirlDerivLaurent
  profSwirlQuotLaurent profU profW profDθ profQ profRow sinMode sinModeDeriv)
open NavierStokes.Nonuniqueness.EvenResidual

variable {M L N K Kt : ℕ} (B : DecayingCoefficients M L) (A : CandidateCoefficients N K)
  (c : Fin 3 → Fin (Kt + 1) → Fin L → ℝ) {β : ℝ} {a b n : ℕ}

/-! ### The series of the field: the leaves `6` to `12` -/

section FieldSeriesLeaves

variable {r p : ℕ} {s : ℕ → ℤ} {Λ : ℕ → ℕ → ℤ} {E Hs η : ℝ} {A₁ : ℤ}

/-- **The leaf `6`: the weighted `β` derivative of the radial series of the field.** As
`sum_abs_leaf_three_sub_le`, with the integers of the vector `3` of `scalarsOf` against
`cos β` times the first stage of the derivative minus `sin β` times the first stage, and the
stored rows of the family `0` against the scalar rows. -/
theorem sum_abs_leaf_six_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin L ↦ Real.cos β * fieldRow B 0 evenModeDeriv l β -
      Real.sin β * fieldRow B 0 evenMode l β) (profScalarLaurent L) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range L, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 6 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) :=
  sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `7`: the weighted `β` derivative of the polar series of the field.** As
`sum_abs_leaf_three_sub_le`, with the integers of the vector `4` of `scalarsOf` against
`cos β` times the stage `4 μ_l fieldRow B 1 evenModeDeriv l β` minus `sin β` times the stage
`4 μ_l fieldRow B 1 evenMode l β`, and the stored rows of the family `3` against `1 / (4 μ_l)`
times the polar rows. -/
theorem sum_abs_leaf_seven_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin L ↦
        Real.cos β * (4 * evenAngularEigenvalue l * fieldRow B 1 evenModeDeriv l β) -
          Real.sin β * (4 * evenAngularEigenvalue l * fieldRow B 1 evenMode l β))
      (fun (l : Fin L) (k : ℕ) ↦ 1 / (4 * evenAngularEigenvalue l) * profPolarLaurent L l k)
      E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range L, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 7 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) := by
  rw [show opLeaves B A c β 7 = evFieldW B 1 β from rfl, evFieldW_one_eq_scaled]
  exact sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `8`: the weighted `β` derivative of the azimuthal series of the field.** As
`sum_abs_leaf_six_sub_le`, with the vector `5` of `scalarsOf`, the swirl first stages and the
stored rows of the family `6` against the swirl rows. -/
theorem sum_abs_leaf_eight_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin L ↦ Real.cos β * fieldRow B 2 evenModeDeriv l β -
      Real.sin β * fieldRow B 2 evenMode l β) (profSwirlLaurent L) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range L, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 8 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) :=
  sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `9`: the `θ` derivative of the radial series of the field.** As
`sum_abs_leaf_three_sub_le`, with the vector `0` of `scalarsOf` against the radial first
stages and the stored rows of the family `1` against the derivatives of the scalar rows. -/
theorem sum_abs_leaf_nine_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin L ↦ fieldRow B 0 evenMode l β)
      (profScalarDerivLaurent L) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range L, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 9 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) :=
  sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `10`: the `θ` derivative of the polar series of the field.** As
`sum_abs_leaf_four_sub_le`, with the vector `1` of `scalarsOf` against the stages
`4 μ_l fieldRow B 1 evenMode l β` and the stored rows of the family `4` against `1 / (4 μ_l)`
times the derivatives of the polar rows. -/
theorem sum_abs_leaf_ten_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ
      (fun l : Fin L ↦ 4 * evenAngularEigenvalue l * fieldRow B 1 evenMode l β)
      (fun (l : Fin L) (k : ℕ) ↦
        1 / (4 * evenAngularEigenvalue l) * profPolarDerivLaurent L l k) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range L, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 10 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) := by
  rw [show opLeaves B A c β 10 = evFieldDθ B 1 β from rfl, evFieldDθ_one_eq_scaled]
  exact sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `11`: the `θ` derivative of the azimuthal series of the field.** As
`sum_abs_leaf_five_sub_le`, with the vector `2` of `scalarsOf` against the swirl first stages
and the stored rows of the family `7` against the derivatives of the swirl rows. -/
theorem sum_abs_leaf_eleven_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin L ↦ fieldRow B 2 evenMode l β)
      (profSwirlDerivLaurent L) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range L, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 11 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) :=
  sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `12`: the swirl quotient of the field.** As `sum_abs_leaf_five_sub_le`, with
the vector `2` of `scalarsOf` against the swirl first stages and the stored rows of the family
`8` against the rows of the swirl quotient. -/
theorem sum_abs_leaf_twelve_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin L ↦ fieldRow B 2 evenMode l β)
      (profSwirlQuotLaurent L) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range L, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 12 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) :=
  sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

end FieldSeriesLeaves

/-! ### The series of the profile: the leaves `13` to `22` -/

section ProfileLeaves

variable {r p : ℕ} {s : ℕ → ℤ} {Λ : ℕ → ℕ → ℤ} {E Hs η : ℝ} {A₁ : ℤ}

/-- **The leaf `13`: the radial velocity series of the profile.** Let `s_l` be the integers of
the scalars of the profile (the vector `17` of `scalarsOf`) and `Λ_l k` the integers of the
stored scalar rows of the profile (profile family `0`), for the `K` columns of the profile,
with the numbers of `SeriesNear` against the first stages `profRow A 0 sinMode l β` and the
rows `profScalarLaurent K l`. Then the rounded leaf over `2 ^ p`, `a + b = r + p`, is within
`E A₁ + Hs (n η) + n / 2 ^ (p + 1)` of `opLeaves B A c β 13`, in the sum over the `n` slots. -/
theorem sum_abs_leaf_thirteen_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin K ↦ profRow A 0 sinMode l β)
      (profScalarLaurent K) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range K, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 13 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) :=
  sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `14`: the polar velocity series of the profile.** As
`sum_abs_leaf_thirteen_sub_le`, with the integers of the vector `18` of `scalarsOf` against
the stages `-(2 μ_l) profRow A 1 sinMode l β` of the transposed stencil, and the stored rows
of the profile family `2` against `-(1 / (2 μ_l))` times the polar rows. -/
theorem sum_abs_leaf_fourteen_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ
      (fun l : Fin K ↦ -(2 * evenAngularEigenvalue l) * profRow A 1 sinMode l β)
      (fun (l : Fin K) (k : ℕ) ↦
        -(1 / (2 * evenAngularEigenvalue l)) * profPolarLaurent K l k) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range K, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 14 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) := by
  rw [show opLeaves B A c β 14 = profU A 1 β from rfl, profU_one_eq]
  exact sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `15`: the azimuthal velocity series of the profile.** As
`sum_abs_leaf_thirteen_sub_le`, with the vector `19` of `scalarsOf` against the swirl first
stages and the stored rows of the profile family `4` against the swirl rows. -/
theorem sum_abs_leaf_fifteen_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin K ↦ profRow A 2 sinMode l β)
      (profSwirlLaurent K) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range K, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 15 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) :=
  sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `16`: the weighted `β` derivative of the radial series of the profile.** As
`sum_abs_leaf_thirteen_sub_le`, with the vector `20` of `scalarsOf` against `cos β` times the
first stage of the derivative minus `sin β` times the first stage. -/
theorem sum_abs_leaf_sixteen_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin K ↦ Real.cos β * profRow A 0 sinModeDeriv l β -
      Real.sin β * profRow A 0 sinMode l β) (profScalarLaurent K) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range K, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 16 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) :=
  sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `17`: the weighted `β` derivative of the polar series of the profile.** As
`sum_abs_leaf_fourteen_sub_le`, with the vector `21` of `scalarsOf` against `cos β` times the
stage `-(2 μ_l) profRow A 1 sinModeDeriv l β` minus `sin β` times the stage
`-(2 μ_l) profRow A 1 sinMode l β`. -/
theorem sum_abs_leaf_seventeen_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin K ↦
        Real.cos β * (-(2 * evenAngularEigenvalue l) * profRow A 1 sinModeDeriv l β) -
          Real.sin β * (-(2 * evenAngularEigenvalue l) * profRow A 1 sinMode l β))
      (fun (l : Fin K) (k : ℕ) ↦
        -(1 / (2 * evenAngularEigenvalue l)) * profPolarLaurent K l k) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range K, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 17 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) := by
  rw [show opLeaves B A c β 17 = profW A 1 β from rfl, profW_one_eq]
  exact sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `18`: the weighted `β` derivative of the azimuthal series of the profile.** As
`sum_abs_leaf_sixteen_sub_le`, with the vector `22` of `scalarsOf`, the swirl first stages and
the stored rows of the profile family `4` against the swirl rows. -/
theorem sum_abs_leaf_eighteen_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin K ↦ Real.cos β * profRow A 2 sinModeDeriv l β -
      Real.sin β * profRow A 2 sinMode l β) (profSwirlLaurent K) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range K, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 18 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) :=
  sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `19`: the `θ` derivative of the radial series of the profile.** As
`sum_abs_leaf_thirteen_sub_le`, with the vector `17` of `scalarsOf` and the stored rows of the
profile family `1` against the derivatives of the scalar rows. -/
theorem sum_abs_leaf_nineteen_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin K ↦ profRow A 0 sinMode l β)
      (profScalarDerivLaurent K) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range K, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 19 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) :=
  sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `20`: the `θ` derivative of the polar series of the profile.** As
`sum_abs_leaf_fourteen_sub_le`, with the vector `18` of `scalarsOf` and the stored rows of the
profile family `3` against `-(1 / (2 μ_l))` times the derivatives of the polar rows. -/
theorem sum_abs_leaf_twenty_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ
      (fun l : Fin K ↦ -(2 * evenAngularEigenvalue l) * profRow A 1 sinMode l β)
      (fun (l : Fin K) (k : ℕ) ↦
        -(1 / (2 * evenAngularEigenvalue l)) * profPolarDerivLaurent K l k) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range K, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 20 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) := by
  rw [show opLeaves B A c β 20 = profDθ A 1 β from rfl, profDθ_one_eq]
  exact sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `21`: the `θ` derivative of the azimuthal series of the profile.** As
`sum_abs_leaf_fifteen_sub_le`, with the vector `19` of `scalarsOf` and the stored rows of the
profile family `5` against the derivatives of the swirl rows. -/
theorem sum_abs_leaf_twentyOne_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin K ↦ profRow A 2 sinMode l β)
      (profSwirlDerivLaurent K) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range K, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 21 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) :=
  sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `22`: the swirl quotient of the profile.** As `sum_abs_leaf_fifteen_sub_le`,
with the vector `19` of `scalarsOf` and the stored rows of the profile family `6` against the
rows of the swirl quotient. -/
theorem sum_abs_leaf_twentyTwo_sub_le (hr : 1 ≤ r) (hp : a + b = r + p)
    (h : SeriesNear a b n s Λ (fun l : Fin K ↦ profRow A 2 sinMode l β)
      (profSwirlQuotLaurent K) E Hs A₁ η) :
    ∑ k ∈ range n,
        |(((∑ l ∈ range K, s l * Λ l k + 2 ^ (r - 1)) / 2 ^ r : ℤ) : ℝ) / 2 ^ p -
          opLeaves B A c β 22 k| ≤
      E * A₁ + Hs * (n * η) + n / 2 ^ (p + 1) :=
  sum_abs_round_div_sub_le_of_stored hr hp h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

end ProfileLeaves

/-! ### The field-only parts: the leaves `0`, `1`, `2` -/

section FieldOnlyLeaves

variable {s₁ s₂ : ℕ → ℤ} {Λ₁ Λ₂ : ℕ → ℕ → ℤ} {E₁ E₂ Hs₁ Hs₂ η₁ η₂ : ℝ} {A₁ A₂ : ℤ}

/-- **The leaf `0`: `B.scale ^ 2` times the radial field-only part.** Let `s₁_l`, `s₂_l` be
the integers of the vectors `6` and `7` of `scalarsOf` and `Λ₁_l k`, `Λ₂_l k` those of the
stored rows of the families `0` and `2`. The first vector stands against
`nodeU H + nodeD1 H' + nodeD2 H'' + (cos β / 2) (4 R + 4 μ_l P)` and the scalar rows, the
second against `cos β R` and `μ_l` times the scalar rows, where `H`, `H'`, `H''`, `R` are the
radial first stages of the mode, its two derivatives and its quotient and `P` the polar first
stage of the quotient. With the numbers of `SeriesNear` for each series, the sum of the two
series moved up by `u` bits, over `2 ^ (a + b + u)`, is within
`E₁ A₁ + Hs₁ (n η₁) + (E₂ A₂ + Hs₂ (n η₂))` of `opLeaves B A c β 0`, in the sum over the `n`
slots. -/
theorem sum_abs_leaf_zero_sub_le (hs : B.scale ≠ 0) (u : ℕ)
    (h₁ : SeriesNear a b n s₁ Λ₁ (fun l : Fin L ↦
        nodeU B.scale (Real.sin β) (Real.cos β) * fieldRow B 0 evenMode l β +
          nodeD1 B.scale (Real.sin β) (Real.cos β) * fieldRow B 0 evenModeDeriv l β +
          nodeD2 (Real.sin β) (Real.cos β) * fieldRow B 0 evenModeDeriv2 l β +
          Real.cos β / 2 * (4 * fieldRow B 0 evenModeQuot l β +
            4 * evenAngularEigenvalue l * fieldRow B 1 evenModeQuot l β))
      (profScalarLaurent L) E₁ Hs₁ A₁ η₁)
    (h₂ : SeriesNear a b n s₂ Λ₂ (fun l : Fin L ↦ Real.cos β * fieldRow B 0 evenModeQuot l β)
      (fun (l : Fin L) (k : ℕ) ↦ evenAngularEigenvalue l * profScalarLaurent L l k)
      E₂ Hs₂ A₂ η₂) :
    ∑ k ∈ range n,
        |((2 ^ u * (∑ l ∈ range L, s₁ l * Λ₁ l k + ∑ l ∈ range L, s₂ l * Λ₂ l k) : ℤ) : ℝ) /
            2 ^ (a + b + u) - opLeaves B A c β 0 k| ≤
      E₁ * A₁ + Hs₁ * (n * η₁) + (E₂ * A₂ + Hs₂ * (n * η₂)) := by
  rw [show opLeaves B A c β 0 = B.scale ^ 2 • evFieldF B 0 β from rfl,
    sq_smul_evFieldF_zero_series B hs β]
  exact sum_abs_cast_mul_div_sub_add_le_of_stored u h₁.scal h₁.size h₁.rows h₁.rows_nonneg
    h₁.near h₁.near_nonneg h₂.scal h₂.size h₂.rows h₂.rows_nonneg h₂.near h₂.near_nonneg

/-- **The leaf `1`: `B.scale ^ 2` times the polar field-only part.** As
`sum_abs_leaf_zero_sub_le`, with the vectors `8` and `9` of `scalarsOf` and the stored rows of
the families `3` and `5`. The first vector stands against `nodeU Z + nodeD1 Z' + nodeD2 Z''`
and `1 / (4 μ_l)` times the polar rows, the second against `cos β (Z_Q + 8 R)` and a quarter
of the polar rows, where `Z = 4 μ_l fieldRow B 1 κ l β` are the stages of the mode, its two
derivatives and its quotient and `R` is the radial first stage of the quotient. -/
theorem sum_abs_leaf_one_sub_le (hs : B.scale ≠ 0) (u : ℕ)
    (h₁ : SeriesNear a b n s₁ Λ₁ (fun l : Fin L ↦
        nodeU B.scale (Real.sin β) (Real.cos β) *
            (4 * evenAngularEigenvalue l * fieldRow B 1 evenMode l β) +
          nodeD1 B.scale (Real.sin β) (Real.cos β) *
            (4 * evenAngularEigenvalue l * fieldRow B 1 evenModeDeriv l β) +
          nodeD2 (Real.sin β) (Real.cos β) *
            (4 * evenAngularEigenvalue l * fieldRow B 1 evenModeDeriv2 l β))
      (fun (l : Fin L) (k : ℕ) ↦ 1 / (4 * evenAngularEigenvalue l) * profPolarLaurent L l k)
      E₁ Hs₁ A₁ η₁)
    (h₂ : SeriesNear a b n s₂ Λ₂ (fun l : Fin L ↦ Real.cos β *
        (4 * evenAngularEigenvalue l * fieldRow B 1 evenModeQuot l β +
          8 * fieldRow B 0 evenModeQuot l β))
      (fun (l : Fin L) (k : ℕ) ↦ 1 / 4 * profPolarLaurent L l k) E₂ Hs₂ A₂ η₂) :
    ∑ k ∈ range n,
        |((2 ^ u * (∑ l ∈ range L, s₁ l * Λ₁ l k + ∑ l ∈ range L, s₂ l * Λ₂ l k) : ℤ) : ℝ) /
            2 ^ (a + b + u) - opLeaves B A c β 1 k| ≤
      E₁ * A₁ + Hs₁ * (n * η₁) + (E₂ * A₂ + Hs₂ * (n * η₂)) := by
  rw [show opLeaves B A c β 1 = B.scale ^ 2 • evFieldF B 1 β from rfl,
    sq_smul_evFieldF_one_series B hs β]
  exact sum_abs_cast_mul_div_sub_add_le_of_stored u h₁.scal h₁.size h₁.rows h₁.rows_nonneg
    h₁.near h₁.near_nonneg h₂.scal h₂.size h₂.rows h₂.rows_nonneg h₂.near h₂.near_nonneg

/-- **The leaf `2`: `B.scale ^ 2` times the azimuthal field-only part.** As
`sum_abs_leaf_zero_sub_le`, with the vectors `10` and `11` of `scalarsOf` and the stored rows
of the families `6` and `9`. The first vector stands against `nodeU H + nodeD1 H' + nodeD2 H''`
and the swirl rows, the second against `-(cos β R)` and the rows of the angular Laplacian,
for the swirl first stages. -/
theorem sum_abs_leaf_two_sub_le (hs : B.scale ≠ 0) (u : ℕ)
    (h₁ : SeriesNear a b n s₁ Λ₁ (fun l : Fin L ↦
        nodeU B.scale (Real.sin β) (Real.cos β) * fieldRow B 2 evenMode l β +
          nodeD1 B.scale (Real.sin β) (Real.cos β) * fieldRow B 2 evenModeDeriv l β +
          nodeD2 (Real.sin β) (Real.cos β) * fieldRow B 2 evenModeDeriv2 l β)
      (profSwirlLaurent L) E₁ Hs₁ A₁ η₁)
    (h₂ : SeriesNear a b n s₂ Λ₂
      (fun l : Fin L ↦ -(Real.cos β * fieldRow B 2 evenModeQuot l β))
      (evenSwirlLapLaurent L) E₂ Hs₂ A₂ η₂) :
    ∑ k ∈ range n,
        |((2 ^ u * (∑ l ∈ range L, s₁ l * Λ₁ l k + ∑ l ∈ range L, s₂ l * Λ₂ l k) : ℤ) : ℝ) /
            2 ^ (a + b + u) - opLeaves B A c β 2 k| ≤
      E₁ * A₁ + Hs₁ * (n * η₁) + (E₂ * A₂ + Hs₂ * (n * η₂)) := by
  rw [show opLeaves B A c β 2 = B.scale ^ 2 • evFieldF B 2 β from rfl,
    sq_smul_evFieldF_two_series B hs β]
  exact sum_abs_cast_mul_div_sub_add_le_of_stored u h₁.scal h₁.size h₁.rows h₁.rows_nonneg
    h₁.near h₁.near_nonneg h₂.scal h₂.size h₂.rows h₂.rows_nonneg h₂.near h₂.near_nonneg

end FieldOnlyLeaves

/-! ### The rows of the table: the leaves `24`, `25`, `26` -/

section TableLeaves

variable {s : ℕ → ℤ} {Λ : ℕ → ℕ → ℤ} {E Hs η : ℝ} {A₁ : ℤ}

/-- **`B.scale ^ 2` times a row of the table.** Let `s_l` be the integers of the first stage
of the component `kc` of the table (the vectors `12`, `13`, `14` of `scalarsOf`) and `Λ_l k`
those of the stored rows of its angular family (`10`, `11`, `6`), with the numbers of
`SeriesNear` against the exact first stages `B.scale ^ 2 ∑_m c kc m l cos (2mβ)` and the rows
`tabTheta L kc l`. Then the series moved up by `u` bits, over `2 ^ (a + b + u)`, is within
`E A₁ + Hs (n η)` of `B.scale ^ 2 • tableLaurentRow c kc β`, in the sum over the `n` slots. -/
theorem sum_abs_table_leaf_sub_le (kc : Fin 3) (u : ℕ)
    (h : SeriesNear a b n s Λ (fun l : Fin L ↦
        B.scale ^ 2 * ∑ m : Fin (Kt + 1), c kc m l * Real.cos (2 * m * β))
      (tabTheta L kc) E Hs A₁ η) :
    ∑ k ∈ range n,
        |((2 ^ u * (∑ l ∈ range L, s l * Λ l k) : ℤ) : ℝ) / 2 ^ (a + b + u) -
          (B.scale ^ 2 • tableLaurentRow c kc β) k| ≤
      E * A₁ + Hs * (n * η) := by
  rw [smul_tableLaurentRow]
  exact sum_abs_cast_mul_div_sub_le_of_stored u h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg

/-- **The leaf `24`: `B.scale ^ 2` times the radial row of the table**:
`sum_abs_table_leaf_sub_le` for the component `0`, the vector `12` of `scalarsOf` and the
stored rows of the family `10` (`cos 2lθ`). -/
theorem sum_abs_leaf_twentyFour_sub_le (u : ℕ)
    (h : SeriesNear a b n s Λ (fun l : Fin L ↦
        B.scale ^ 2 * ∑ m : Fin (Kt + 1), c 0 m l * Real.cos (2 * m * β))
      (tabTheta L 0) E Hs A₁ η) :
    ∑ k ∈ range n,
        |((2 ^ u * (∑ l ∈ range L, s l * Λ l k) : ℤ) : ℝ) / 2 ^ (a + b + u) -
          opLeaves B A c β 24 k| ≤
      E * A₁ + Hs * (n * η) :=
  sum_abs_table_leaf_sub_le B c 0 u h

/-- **The leaf `25`: `B.scale ^ 2` times the polar row of the table**:
`sum_abs_table_leaf_sub_le` for the component `1`, the vector `13` of `scalarsOf` and the
stored rows of the family `11` (`sin 2lθ`). -/
theorem sum_abs_leaf_twentyFive_sub_le (u : ℕ)
    (h : SeriesNear a b n s Λ (fun l : Fin L ↦
        B.scale ^ 2 * ∑ m : Fin (Kt + 1), c 1 m l * Real.cos (2 * m * β))
      (tabTheta L 1) E Hs A₁ η) :
    ∑ k ∈ range n,
        |((2 ^ u * (∑ l ∈ range L, s l * Λ l k) : ℤ) : ℝ) / 2 ^ (a + b + u) -
          opLeaves B A c β 25 k| ≤
      E * A₁ + Hs * (n * η) :=
  sum_abs_table_leaf_sub_le B c 1 u h

/-- The third row of the tables is the swirl row `sin ((2l+1)θ)`. The first two are
`tabTheta_zero` and `tabTheta_one` (`AngularRowExact.lean`). -/
theorem tabTheta_two (L : ℕ) (l : Fin L) : tabTheta L 2 l = profSwirlLaurent L l := rfl

/-- **The leaf `26`: `B.scale ^ 2` times the swirl row of the table**:
`sum_abs_table_leaf_sub_le` for the component `2`, the vector `14` of `scalarsOf` and the
stored rows of the family `6` (`sin (2l+1)θ`). -/
theorem sum_abs_leaf_twentySix_sub_le (u : ℕ)
    (h : SeriesNear a b n s Λ (fun l : Fin L ↦
        B.scale ^ 2 * ∑ m : Fin (Kt + 1), c 2 m l * Real.cos (2 * m * β))
      (tabTheta L 2) E Hs A₁ η) :
    ∑ k ∈ range n,
        |((2 ^ u * (∑ l ∈ range L, s l * Λ l k) : ℤ) : ℝ) / 2 ^ (a + b + u) -
          opLeaves B A c β 26 k| ≤
      E * A₁ + Hs * (n * η) :=
  sum_abs_table_leaf_sub_le B c 2 u h

end TableLeaves

/-! ### The row of `2 cos θ`: the leaf `23` -/

/-- **The leaf `23` is exact**: the integers `(1, 0, 1)` of `OperatorKernel.leaf_twentyThree`
over the grid `2^0` are the entries of `opLeaves B A c β 23`, the row of `2 cos θ`, so the
sum of the absolute differences over any number of slots is `0`. -/
theorem sum_abs_leaf_twentyThree_sub :
    ∑ k ∈ range n,
      |((if k = 0 ∨ k = 2 then 1 else 0 : ℤ) : ℝ) / 2 ^ 0 - opLeaves B A c β 23 k| = 0 := by
  refine sum_eq_zero fun k _ ↦ ?_
  have e : ((if k = 0 ∨ k = 2 then 1 else 0 : ℤ) : ℝ) / 2 ^ 0 = twoCosRow k := by
    unfold twoCosRow
    by_cases hk : k = 0 ∨ k = 2
    · rw [ite_eq_left hk, ite_eq_left hk, Int.cast_one, pow_zero, div_one]
    · rw [ite_eq_right hk, ite_eq_right hk, Int.cast_zero, zero_div]
  rw [show opLeaves B A c β 23 = twoCosRow from rfl, e, sub_self, abs_zero]

end NavierStokes.Nonuniqueness.Exact.InverseResidual
