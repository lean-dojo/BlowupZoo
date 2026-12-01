/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ProfileBudgetPrograms
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.BandMass
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorDataNear
import NavierStokes.Nonuniqueness.Exact.Transport.RowValues
import CAS.Numerics.Binary64Words
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The frequency budgets of the rows of a profile, from its stored rows

## Motivation

The residual table of a stored odd field of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) at a
profile reads ten series of the profile, the leaves `13` to `22` of its row expressions. The
radial rule of the ball family of (4.78) needs a bound by frequency of each of these rows as
functions of `β` (`HasRowBudget`). Which band list is a budget of each of the ten leaves, in
terms of natural numbers that a kernel computes from the stored rows of the profile?

## The idea

A leaf of the profile is the series over the angular columns `l` of an exact vector of scalars
against fixed rows in `θ`. An exact vector is a sum of at most two terms: a coefficient
function of `β` (`1`, `cos β` or `-sin β`) times the value of a source of the profile under a
transform. The value of a source is a sum over the radial rows `k` of a coefficient of the
profile times a mode of `β`. For the radial and the swirl source the modes are
`sin ((2k+1)β)` or their derivatives, of degree `2k + 1`. The polar array of a profile is the
divergence stencil of its radial array, and by summation by parts `-2 μ_l` times the polar
column sum is the sum of the radial coefficients against the transposed modes
`3 κ_k + (k+1) κ_(k+1) - k κ_(k-1)`, of degree `2k + 3`. This holds for real coefficients, with
no error.

So the series of one term on rows `R l` puts, for every radial row `k`, the mass
`norm · weight k · ∑_l |a k l| ρ l` at the exponent `degree k + degree of the coefficient`,
with `ρ l` a bound of the sum of the absolute values of the row `R l`. This is the general
statement about one term of `FrequencyBudgetBands.lean`, summed over a list of terms
(`hasRowBudget_bandPoly_list_termBands`). The stored rows of a profile are within one unit of
their grid of its coefficients, so `|a k l|` is at most `(|slot| + 1)` over the grid, and the
mass of a row is the kernel's number `nearRowMass`. A table of these masses that passed its
check gives masses of the rows, and a stored row of the masses of the ten series that passed
its check gives the band lists `profileLeafCaps` of the ten leaves.

## Main results

* `profileMode`, `profileSourceMode`, `profileSourceEntry`, `profileSourceValue`
  (definitions), `isTrigSumLE_profileSourceMode`, `profileSourceValue_eq_sum` (all profiles,
  sources, transforms, rows and `β`).
* `profVecExact_eq_sum_profVecTerms`, `rowCombination_profVecExact_eq_sum` (all profiles, all
  vectors): an exact vector of a profile is the sum of its terms.
* `ProfileMasses`, `profileTermListBands`, `hasRowBudget_bandPoly_profileTermSeries` (all
  profiles with masses, all lists of terms whose pairs have masses, all rows with the column
  norms of a family, all `Δ > 0`), `hasRowBudget_bandPoly_residualLeaves_profile` (the leaves
  `13` to `22`, every stored odd field).
* `cast_nearRowMass`, `profileMasses_tableMass` (all profiles whose stored rows are within one
  unit of the grid of the coefficients, all column sizes, all tables that pass their checks).
* `getD_profileTermListBands`, `getD_profileTermListBands_of_le` (all lists of terms, all
  masses, all numbers of bands): the entries of the band list of a list of terms are the
  kernel's numbers `profileTermListMass` over `8 · 2^p`, and zero at the indices `b ≥ nb`.
* `profileSeriesMass_le_of_check` (all stored rows that pass `profileSeriesMassCheck`),
  `profileSeriesMass_eq_profileTermListMass` (one list: the ten series of `profileSeries`
  are those of the leaves `13` to `22`, in their order).
* `profileLeafCaps`, `hasRowBudget_bandPoly_residualLeaves_profile_of_check` (all profiles
  with such stored rows, tables and a stored row of masses that passes its check, the leaves
  `13` to `22`): the leaf `i` has the budget `bandPoly Δ (profileLeafCaps nb (G + g) lit i)`.

## Relations

`hasRowBudget_bandPoly_list_termBands`, `getD_foldr_bandAdd_termBands`,
`getD_foldr_bandAdd_termBands_of_le`, `termBands`, `getD_bandAdd`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/FrequencyBudgetBands.lean`): the
series of a list of terms on one family of rows, for lists over any index type;
`HasRowBudget.congr`, `HasRowBudget.mono_bandPoly` (`FrequencyBudget.lean`,
`FrequencyBudgetRows.lean`); `bandPoly`, `bandAdd` (`RowExprBudget.lean`); `bandIndex`,
`termMass` (`BandIndex.lean`). `hasRowBudget_bandPoly_termSeries` (`StageBudgets.lean`) and
`getD_termListBands`, `getD_termListBands_of_le` (`BandMass.lean`) are the cases of the three
statements about lists of terms for the terms of a stored odd field.

`InverseResidual.neg_two_mul_profRow_one_eq_sum`
(`Exact/InverseResidual/OperatorDataNear.lean`): the polar column sum of a profile with real
coefficients as the sum of its radial coefficients against the transposed family
`profTransposed` (`Exact/InverseResidual/PolarTransposed.lean`), with no error.
`isTrigSumLE_sinMode`, `isTrigSumLE_sinModeDeriv`, `isTrigSumLE_profTransposed_sinMode`,
`isTrigSumLE_profTransposed_sinModeDeriv`, `coefFun`, `coefNorm`, `isTrigSumLE_coefFun`,
`coefNorm_eq_coefNorm8_div` (`ModeBudgets.lean`); `profVecExact`
(`Exact/InverseResidual/OperatorVecDefs.lean`); `profileStageReals`, `profileFamilyLaurent`,
`residualLeaves_eq_rowCombination_of_profile` (`VectorNear.lean`); `leafVec`, `leafFam`,
`leafVec_of_profile` (`LeafRows.lean`); the programs of `ProfileBudgetPrograms.lean` and
`massTableCheck`, `tableMass` (`BudgetPrograms.lean`); `le_slot_of_massTableCheck`,
`seriesCaps`, `getD_le_getD_seriesCaps` (`BandMass.lean`). `StageBudgets.lean`,
`LeafBudgets.lean` and `BandMass.lean` are the same construction for the series of a stored
odd field. The instance for the stored profile is in
`ExactCert/OddPrograms/TableBudgetRows.lean`.

## What stays open

That the stored rows are near the coefficients, that the column sizes bound the exact angular
rows, and the two kernel checks are hypotheses here; they are proved for the stored profile in
`ExactCert/OddPrograms/`. The bounds use absolute values of the stored coefficients, so they
do not see cancellation between radial rows or between terms.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics Finset
open CAS.Numerics.Binary64Word (beq_eq_false_of_ne)
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank (rowCombination)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (abs_le_add_of_abs_sub_le)
open NavierStokes.Nonuniqueness.Determinant (profRow sinMode sinModeDeriv)
open NavierStokes.Nonuniqueness.Exact.InverseResidual

variable {M L N K : ℕ}

/-! ### The sources of a profile: modes, data and values -/

/-- The family of the profile under the transform `t`: `sin ((2m+1)β)` for `t = 0`, its
derivative `(2m+1) cos ((2m+1)β)` for every other `t`. -/
def profileMode (t : ℕ) : ℕ → ℝ → ℝ := if t = 0 then sinMode else sinModeDeriv

/-- The family of modes of the data rows of the source `p` of a profile under the transform
`t`: the transposed family `3 κ_i + (i+1) κ_(i+1) - i κ_(i-1)` of `profileMode t` for the
polar source `p = 1`, the family `profileMode t` for every other source. -/
def profileSourceMode (p t : ℕ) : ℕ → ℝ → ℝ :=
  if p = 1 then profTransposed (profileMode t) else profileMode t

/-- The entry `(k, l)` of the data of the source `p` of a profile, with the row a natural
number: the swirl coefficient for `p = 2`, the radial coefficient for every other source (the
polar source reads the radial array), and zero for the rows `k ≥ N`. -/
def profileSourceEntry (A : SpectralProfile.CandidateCoefficients N K) (p k : ℕ) (l : Fin K) :
    ℝ :=
  if h : k < N then (if p = 2 then A.swirl else A.radial) ⟨k, h⟩ l else 0

/-- The value at `β` of the source `p` of a profile under the transform `t`, at the column
`l`: `-2 μ_l` times the polar column sum for `p = 1`, the swirl column sum for `p = 2`, the
radial column sum for every other `p`, each against the family `profileMode t`. For `p < 3`
and `t < 2` it is the exact first stage `profileStageReals A β (17 + 3 t + p) l`. -/
def profileSourceValue (A : SpectralProfile.CandidateCoefficients N K) (p t : ℕ) (β : ℝ)
    (l : Fin K) : ℝ :=
  if p = 1 then -(2 * evenAngularEigenvalue l) * profRow A 1 (profileMode t) l β
  else if p = 2 then profRow A 2 (profileMode t) l β else profRow A 0 (profileMode t) l β

/-- The family of the profile under the transform `0` is `sin ((2m+1)β)`. -/
theorem profileMode_zero : profileMode 0 = sinMode := by
  rw [profileMode, ite_eq_left rfl]

/-- The family of the profile under a transform `t ≠ 0` is `(2m+1) cos ((2m+1)β)`. -/
theorem profileMode_of_ne {t : ℕ} (ht : t ≠ 0) : profileMode t = sinModeDeriv := by
  rw [profileMode, ite_eq_right ht]

/-- The modes of the polar source are the transposed modes of the family of the transform. -/
theorem profileSourceMode_one (t : ℕ) :
    profileSourceMode 1 t = profTransposed (profileMode t) := by
  rw [profileSourceMode, ite_eq_left rfl]

/-- The modes of a source `p ≠ 1` are the family of the transform. -/
theorem profileSourceMode_of_ne {p : ℕ} (hp : p ≠ 1) (t : ℕ) :
    profileSourceMode p t = profileMode t := by
  rw [profileSourceMode, ite_eq_right hp]

/-- The data of the swirl source at a row `k < N` are the swirl coefficients. -/
theorem profileSourceEntry_two (A : SpectralProfile.CandidateCoefficients N K) {k : ℕ}
    (hk : k < N) (l : Fin K) : profileSourceEntry A 2 k l = A.swirl ⟨k, hk⟩ l := by
  rw [profileSourceEntry, dite_eq_left hk, ite_eq_left rfl]

/-- The data of a source `p ≠ 2` at a row `k < N` are the radial coefficients. -/
theorem profileSourceEntry_of_ne (A : SpectralProfile.CandidateCoefficients N K) {p : ℕ}
    (hp : p ≠ 2) {k : ℕ} (hk : k < N) (l : Fin K) :
    profileSourceEntry A p k l = A.radial ⟨k, hk⟩ l := by
  rw [profileSourceEntry, dite_eq_left hk, ite_eq_right hp]

/-- The value of the polar source is `-2 μ_l` times the polar column sum. -/
theorem profileSourceValue_one (A : SpectralProfile.CandidateCoefficients N K) (t : ℕ)
    (β : ℝ) (l : Fin K) :
    profileSourceValue A 1 t β l =
      -(2 * evenAngularEigenvalue l) * profRow A 1 (profileMode t) l β := by
  rw [profileSourceValue, ite_eq_left rfl]

/-- The value of the swirl source is the swirl column sum. -/
theorem profileSourceValue_two (A : SpectralProfile.CandidateCoefficients N K) (t : ℕ)
    (β : ℝ) (l : Fin K) :
    profileSourceValue A 2 t β l = profRow A 2 (profileMode t) l β := by
  rw [profileSourceValue, ite_eq_right (show ¬(2 : ℕ) = 1 by decide), ite_eq_left rfl]

/-- The value of a source `p` other than `1` and `2` is the radial column sum. -/
theorem profileSourceValue_of_ne (A : SpectralProfile.CandidateCoefficients N K) {p : ℕ}
    (h1 : p ≠ 1) (h2 : p ≠ 2) (t : ℕ) (β : ℝ) (l : Fin K) :
    profileSourceValue A p t β l = profRow A 0 (profileMode t) l β := by
  rw [profileSourceValue, ite_eq_right h1, ite_eq_right h2]

/-! ### The programs of the degrees, the weights and the data rows, case by case -/

/-- The degree of the mode of the row `m` of the polar source is `2m + 3`. -/
theorem profileDegree_one (m : ℕ) : profileDegree 1 m = 2 * m + 3 := rfl

/-- The degree of the mode of the row `m` of a source `p ≠ 1` is `2m + 1`. -/
theorem profileDegree_of_ne {p : ℕ} (hp : p ≠ 1) (m : ℕ) : profileDegree p m = 2 * m + 1 := by
  rw [profileDegree, beq_eq_false_of_ne hp, Bool.cond_false, Nat.add_eq, Nat.mul_eq]

/-- The degree of the mode of the row `m` of a source of a profile is at most `2m + 3`, for
every source. -/
theorem profileDegree_le (p m : ℕ) : profileDegree p m ≤ 2 * m + 3 := by
  by_cases hp : p = 1
  · subst hp
    exact le_of_eq (profileDegree_one m)
  · rw [profileDegree_of_ne hp]
    omega

/-- The weights of the polar source under the transform `0` are `stageWPolar`. -/
theorem profileWeight_one_zero : profileWeight 1 0 = stageWPolar := rfl

/-- The weights of the polar source under a transform `t ≠ 0` are `stageWPolarDeriv`. -/
theorem profileWeight_one_of_ne {t : ℕ} (ht : t ≠ 0) :
    profileWeight 1 t = stageWPolarDeriv := by
  rw [profileWeight, Nat.beq_refl, Bool.cond_true, beq_eq_false_of_ne ht, Bool.cond_false]

/-- The weights of a source `p ≠ 1` under the transform `0` are `stageWOne`. -/
theorem profileWeight_zero_of_ne {p : ℕ} (hp : p ≠ 1) : profileWeight p 0 = stageWOne := by
  rw [profileWeight, beq_eq_false_of_ne hp, Bool.cond_false, Nat.beq_refl, Bool.cond_true]

/-- The weights of a source `p ≠ 1` under a transform `t ≠ 0` are `stageWOdd`. -/
theorem profileWeight_of_ne_of_ne {p t : ℕ} (hp : p ≠ 1) (ht : t ≠ 0) :
    profileWeight p t = stageWOdd := by
  rw [profileWeight, beq_eq_false_of_ne hp, Bool.cond_false, beq_eq_false_of_ne ht,
    Bool.cond_false]

/-- The data rows of the swirl source are the swirl rows. -/
theorem profileData_two (prad psw : ℕ → ℕ) (k : ℕ) : profileData prad psw 2 k = psw k := rfl

/-- The data rows of a source `p ≠ 2` are the radial rows. -/
theorem profileData_of_ne {p : ℕ} (hp : p ≠ 2) (prad psw : ℕ → ℕ) (k : ℕ) :
    profileData prad psw p k = prad k := by
  rw [profileData, beq_eq_false_of_ne hp, Bool.cond_false]

/-! ### The modes are trigonometric sums, and the value of a source is its data sum -/

/-- **The mode of a data row of a source of a profile is a trigonometric sum.** For every
source `p`, every transform `t` and every row `k`: the mode `profileSourceMode p t k` is a
trigonometric sum of degree at most `profileDegree p k` whose coefficients add up to at most
the natural weight `profileWeight p t k`. -/
theorem isTrigSumLE_profileSourceMode (p t k : ℕ) :
    IsTrigSumLE (profileSourceMode p t k) (profileDegree p k) (profileWeight p t k) := by
  by_cases hp : p = 1
  · subst hp
    by_cases ht : t = 0
    · subst ht
      rw [profileSourceMode_one, profileMode_zero, profileDegree_one, profileWeight_one_zero]
      exact isTrigSumLE_profTransposed_sinMode k
    · rw [profileSourceMode_one, profileMode_of_ne ht, profileDegree_one,
        profileWeight_one_of_ne ht]
      exact isTrigSumLE_profTransposed_sinModeDeriv k
  · by_cases ht : t = 0
    · subst ht
      rw [profileSourceMode_of_ne hp, profileMode_zero, profileDegree_of_ne hp,
        profileWeight_zero_of_ne hp]
      exact isTrigSumLE_sinMode k
    · rw [profileSourceMode_of_ne hp, profileMode_of_ne ht, profileDegree_of_ne hp,
        profileWeight_of_ne_of_ne hp ht]
      exact isTrigSumLE_sinModeDeriv k

/-- **The value of a source of a profile is its data sum.** For every profile, every source
`p`, every transform `t`, every `β` and every column `l`: the value of the source is the sum
over the radial rows `k < N` of the entry `(k, l)` of its data times the mode
`profileSourceMode p t k` at `β`. For the polar source this is the summation by parts
`neg_two_mul_profRow_one_eq_sum`. -/
theorem profileSourceValue_eq_sum (A : SpectralProfile.CandidateCoefficients N K) (p t : ℕ)
    (β : ℝ) (l : Fin K) :
    profileSourceValue A p t β l =
      ∑ k ∈ Finset.range N, profileSourceEntry A p k l * profileSourceMode p t k β := by
  rw [Finset.sum_range]
  by_cases h1 : p = 1
  · subst h1
    rw [profileSourceValue_one, neg_two_mul_profRow_one_eq_sum, profileSourceMode_one]
    exact sum_congr rfl fun k _ ↦ by
      rw [profileSourceEntry_of_ne A (show (1 : ℕ) ≠ 2 by decide) k.isLt]
  · by_cases h2 : p = 2
    · subst h2
      rw [profileSourceValue_two, profileSourceMode_of_ne h1]
      exact sum_congr rfl fun k _ ↦ by rw [profileSourceEntry_two A k.isLt]
    · rw [profileSourceValue_of_ne A h1 h2, profileSourceMode_of_ne h1]
      exact sum_congr rfl fun k _ ↦ by rw [profileSourceEntry_of_ne A h2 k.isLt]

/-! ### The exact vectors as sums of terms -/

/-- **An exact vector of a profile is the sum of its terms.** For every profile, all `β`,
every index `v` and every column `l`: the entry `l` of the exact vector `v` of scalars
(`profVecExact` at the exact first stages `profileStageReals A β`) is the sum over the terms
`(a, p, t)` of `profVecTerms v` of the coefficient function `coefFun σ lam a` at `β` times the
value of the source `p` under the transform `t`. The terms of a profile have the codes
`0, 1, 2` only, whose functions `1`, `cos β`, `-sin β` do not read `σ` or `lam`, so the
statement holds for all `σ` and `lam`. Outside `17 ≤ v < 23` both sides are zero. -/
theorem profVecExact_eq_sum_profVecTerms (A : SpectralProfile.CandidateCoefficients N K)
    (σ lam β : ℝ) (v : ℕ) (l : Fin K) :
    profVecExact (Real.sin β) (Real.cos β) (profileStageReals A β) v l =
      ((profVecTerms v).map fun τ ↦
        coefFun σ lam τ.1 β * profileSourceValue A τ.2.1 τ.2.2 β l).sum := by
  rcases Nat.lt_or_ge v 17 with hv | hv
  · interval_cases v <;> rfl
  rcases Nat.lt_or_ge v 23 with hv' | hv'
  · interval_cases v
    · change profRow A 0 sinMode l β = 1 * profRow A 0 sinMode l β + 0
      ring
    · change -(2 * evenAngularEigenvalue l) * profRow A 1 sinMode l β =
        1 * (-(2 * evenAngularEigenvalue l) * profRow A 1 sinMode l β) + 0
      ring
    · change profRow A 2 sinMode l β = 1 * profRow A 2 sinMode l β + 0
      ring
    · change Real.cos β * profRow A 0 sinModeDeriv l β -
          Real.sin β * profRow A 0 sinMode l β =
        Real.cos β * profRow A 0 sinModeDeriv l β +
          (-Real.sin β * profRow A 0 sinMode l β + 0)
      ring
    · change Real.cos β * (-(2 * evenAngularEigenvalue l) * profRow A 1 sinModeDeriv l β) -
          Real.sin β * (-(2 * evenAngularEigenvalue l) * profRow A 1 sinMode l β) =
        Real.cos β * (-(2 * evenAngularEigenvalue l) * profRow A 1 sinModeDeriv l β) +
          (-Real.sin β * (-(2 * evenAngularEigenvalue l) * profRow A 1 sinMode l β) + 0)
      ring
    · change Real.cos β * profRow A 2 sinModeDeriv l β -
          Real.sin β * profRow A 2 sinMode l β =
        Real.cos β * profRow A 2 sinModeDeriv l β +
          (-Real.sin β * profRow A 2 sinMode l β + 0)
      ring
  · have h1 : profVecExact (Real.sin β) (Real.cos β) (profileStageReals A β) (v - 23 + 23) l =
        0 := rfl
    have h2 : profVecTerms (v - 23 + 23) = [] := rfl
    rw [← Nat.sub_add_cancel hv', h1, h2, List.map_nil, List.sum_nil]

/-- **The series of an exact vector of a profile is the series of its terms.** For every
profile, all `β`, every vector `v`, all rows `R` and every slot `q`: the entry `q` of the
combination of the exact vector `v` with the rows `R` is the sum over the columns `l` of the
sum of the terms of `profVecTerms v` at `l` times `R l q`. -/
theorem rowCombination_profVecExact_eq_sum (A : SpectralProfile.CandidateCoefficients N K)
    (β : ℝ) (v : ℕ) (R : Fin K → ℕ → ℝ) (q : ℕ) :
    rowCombination (profVecExact (Real.sin β) (Real.cos β) (profileStageReals A β) v) R q =
      ∑ l, ((profVecTerms v).map fun τ ↦
        coefFun 22 0 τ.1 β * profileSourceValue A τ.2.1 τ.2.2 β l).sum * R l q := by
  rw [rowCombination]
  exact sum_congr rfl fun l _ ↦ by rw [profVecExact_eq_sum_profVecTerms A 22 0 β v l]

/-! ### The masses of the data rows and the band lists -/

/-- **The column-weighted masses of the data rows of a profile.** For every pair of a source
`p` and a family `f` of angular rows with the property `P p f`, and every radial row `k < N`:
`mass p f k / 2^g` bounds the sum over the columns `l` of the absolute value of the entry
`(k, l)` of the data of the source times the column norm `ρ f l` of the family. -/
structure ProfileMasses (A : SpectralProfile.CandidateCoefficients N K) (ρ : ℕ → Fin K → ℝ)
    (g : ℕ) (P : ℕ → ℕ → Prop) (mass : ℕ → ℕ → ℕ → ℕ) : Prop where
  /-- The mass of a data row of a pair with the property bounds its column-weighted sum. -/
  le : ∀ p f, P p f → ∀ k < N,
    ∑ l : Fin K, |profileSourceEntry A p k l| * ρ f l ≤ (mass p f k : ℝ) / 2 ^ g

/-- The band list of a list `T` of terms of a profile with `N` radial rows on the family `f`
of angular rows, for the band width `Δ`, `nb` bands and masses on the grid `2^-g`: the sum
over the terms `(a, p, t)` of the band lists `termBands` of the term, with the norm and the
degree of the coefficient function `a` (at `λ = 0`: no term of a profile reads `λ`), the
degrees and the weights of the modes of the source `p` under the transform `t`, and the masses
of the pair `(p, f)`. -/
def profileTermListBands (Δ nb N g : ℕ) (mass : ℕ → ℕ → ℕ → ℕ) (T : List (ℕ × ℕ × ℕ))
    (f : ℕ) : List ℚ :=
  (T.map fun τ ↦ termBands Δ nb N (coefNorm 0 τ.1) (coefDegree τ.1) (profileDegree τ.2.1)
    (profileWeight τ.2.1 τ.2.2) (mass τ.2.1 f) g).foldr bandAdd []

/-- **The series of a list of terms of a profile on a family of angular rows, in bands.** Let
a profile have masses `ProfileMasses` on the grid `2^-g` for the pairs with the property `P`.
Let `R l`, `l < K`, be rows of `n` slots whose absolute values add up to at most the column
norms `ρ f l` of a family `f`, let `Δ > 0`, and let `T` be a list of terms `(a, p, t)` with
`P p f` whose exponents are in the bands below `nb`. Then the row of the series over the
columns `l` of the vector `∑_{(a, p, t) ∈ T} coefFun 22 0 a β · profileSourceValue A p t β l`
on the rows `R l`, as functions of `β`, has the budget
`bandPoly Δ (profileTermListBands Δ nb N g mass T f)`. -/
theorem hasRowBudget_bandPoly_profileTermSeries (A : SpectralProfile.CandidateCoefficients N K)
    {ρ : ℕ → Fin K → ℝ} {g : ℕ} {P : ℕ → ℕ → Prop} {mass : ℕ → ℕ → ℕ → ℕ}
    (hm : ProfileMasses A ρ g P mass) {f n : ℕ} {R : Fin K → ℕ → ℝ}
    (hR : ∀ l, ∑ q ∈ Finset.range n, |R l q| ≤ ρ f l) {Δ nb : ℕ} (hΔ : 0 < Δ)
    (T : List (ℕ × ℕ × ℕ)) (hT : ∀ τ ∈ T, P τ.2.1 f)
    (hnb : ∀ τ ∈ T, ∀ k < N, bandIndex Δ (profileDegree τ.2.1 k + coefDegree τ.1) < nb) :
    HasRowBudget n
      (fun β q ↦ ∑ l, (T.map fun τ ↦
        coefFun 22 0 τ.1 β * profileSourceValue A τ.2.1 τ.2.2 β l).sum * R l q)
      (bandPoly Δ (profileTermListBands Δ nb N g mass T f)) := by
  unfold profileTermListBands
  refine (hasRowBudget_bandPoly_list_termBands T (rows := fun _ ↦ N)
    (a := fun τ ↦ profileSourceEntry A τ.2.1) (κ := fun τ ↦ profileSourceMode τ.2.1 τ.2.2)
    (dg := fun τ ↦ profileDegree τ.2.1) (W := fun τ ↦ profileWeight τ.2.1 τ.2.2)
    (mass := fun τ ↦ mass τ.2.1 f) (z := fun τ ↦ coefFun 22 0 τ.1)
    (e := fun τ ↦ coefDegree τ.1) (c := fun τ ↦ coefNorm 0 τ.1)
    (fun τ _ k _ ↦ isTrigSumLE_profileSourceMode τ.2.1 τ.2.2 k) hR
    (fun τ hτ k hk ↦ hm.le τ.2.1 f (hT τ hτ) k hk)
    (fun τ _ ↦ isTrigSumLE_coefFun (by simp) τ.1) hΔ hnb).congr fun q _ β ↦ ?_
  simp only [profileSourceValue_eq_sum]

/-! ### The leaves of the profile -/

/-- **The leaves of a profile, in bands.** Let a profile `A` with `N` radial rows and `K`
columns have masses `ProfileMasses` on the grid `2^-g` for a property `P` that holds on the
stored pairs `profilePairs`. Let `ρ f l` bound the sum of the absolute values of the exact row
`profileFamilyLaurent K f l` on its `4K + 1` slots, for the 7 families, let `Δ > 0`, and let
the band of the exponent `2N + 2` be below `nb`. Then for every stored odd field `B`, every
`lam` and every leaf `13 ≤ i ≤ 22` the row of the exact leaf `residualLeaves B A lam β i`, as
functions of `β`, has the budget of the band list of the terms of the vector `leafVec i` on
the family `leafFam i`. The largest exponent is `2 (N - 1) + 3` of the last polar mode plus
the degree `1` of `cos β` and `sin β`. -/
theorem hasRowBudget_bandPoly_residualLeaves_profile (B : Eigenpair.CandidateCoefficients M L)
    (A : SpectralProfile.CandidateCoefficients N K) {ρ : ℕ → Fin K → ℝ} {g : ℕ}
    {P : ℕ → ℕ → Prop} {mass : ℕ → ℕ → ℕ → ℕ} (hm : ProfileMasses A ρ g P mass)
    (hpairs : ∀ p f, (p, f) ∈ profilePairs → P p f)
    (hρ : ∀ f < 7, ∀ l, ∑ q ∈ Finset.range (4 * K + 1), |profileFamilyLaurent K f l q| ≤
      ρ f l)
    {Δ nb : ℕ} (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * N + 2) < nb) (lam : ℝ) {i : ℕ}
    (h13 : 13 ≤ i) (h22 : i ≤ 22) :
    HasRowBudget (4 * K + 1) (fun β ↦ residualLeaves B A lam β i)
      (bandPoly Δ (profileTermListBands Δ nb N g mass (profVecTerms (leafVec i))
        (leafFam i))) := by
  have hfam : leafFam i < 7 := (leafVec_of_profile h13 h22).2.2
  have hterms : ∀ τ ∈ profVecTerms (leafVec i),
      (τ.2.1, leafFam i) ∈ profilePairs ∧ coefDegree τ.1 ≤ 1 := by
    interval_cases i <;> cega
  refine (hasRowBudget_bandPoly_profileTermSeries A hm (hρ _ hfam) hΔ
    (profVecTerms (leafVec i)) (fun τ hτ ↦ hpairs _ _ (hterms τ hτ).1)
    fun τ hτ k hk ↦ ?_).congr fun q _ β ↦
      (congrFun (residualLeaves_eq_rowCombination_of_profile B A lam β h13 h22) q).trans
        (rowCombination_profVecExact_eq_sum A β (leafVec i) _ q)
  have h1 := profileDegree_le τ.2.1 k
  have h2 := (hterms τ hτ).2
  exact lt_of_le_of_lt (bandIndex_le_bandIndex (by omega)) hnb

/-! ### The masses that the kernel computes -/

/-- **The mass of a row near its entries as a real number**: `nearRowMass w L x colw` is the
sum over the `L` slots `l` of `(|slot l of x| + 1) · colw l`. For all widths, rows and column
sizes. -/
theorem cast_nearRowMass (w L x : ℕ) (colw : ℕ → ℕ) :
    (nearRowMass w L x colw : ℝ) =
      ∑ l : Fin L, (|(signedSlot w l x : ℝ)| + 1) * (colw l : ℝ) := by
  rw [nearRowMass, natSum_eq_sum, Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun l ↦ (|(signedSlot w l x : ℝ)| + 1) * (colw l : ℝ)) L]
  refine sum_congr rfl fun l _ ↦ ?_
  have h : ((slotAbs w l x : ℕ) : ℝ) = |(signedSlot w l x : ℝ)| := by
    rw [← Int.cast_abs, ← cast_slotAbs, Int.cast_natCast]
  rw [Nat.mul_eq, Nat.add_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_one, h]

/-- **The masses read from stored tables that pass their checks are masses of the profile.**
Let the radial and the swirl coefficients of a profile be within `1 / 2^G` of the slots of the
stored rows `prad`, `psw` over `2^G`, and let the tables `tab p f` pass the check
`massTableCheck` against the masses `profileMass` of the rows for the column sizes `colw`, for
the pairs of `profilePairs`. Then for every `g` the numbers `tableMass Wm tab` are masses
`ProfileMasses` of the profile on the grid `2^-(G + g)` for the column norms
`colw f l / 2^g` and the property `(p, f) ∈ profilePairs`. -/
theorem profileMasses_tableMass (A : SpectralProfile.CandidateCoefficients N K) {w G : ℕ}
    {prad psw : ℕ → ℕ}
    (hrad : ∀ (m : Fin N) (l : Fin K),
      |A.radial m l - (signedSlot w l (prad m) : ℝ) / 2 ^ G| ≤ 1 / 2 ^ G)
    (hsw : ∀ (m : Fin N) (l : Fin K),
      |A.swirl m l - (signedSlot w l (psw m) : ℝ) / 2 ^ G| ≤ 1 / 2 ^ G)
    {colw : ℕ → ℕ → ℕ} (g : ℕ) {Wm : ℕ} {tab : ℕ → ℕ → ℕ}
    (htab : ∀ p ∈ profilePairs, massTableCheck Wm N
      (profileMass w K prad psw colw p.1 p.2) (tab p.1 p.2) = true) :
    ProfileMasses A (fun f l ↦ (colw f l : ℝ) / 2 ^ g) (G + g)
      (fun p f ↦ (p, f) ∈ profilePairs) (tableMass Wm tab) := by
  refine ⟨fun p f hpf k hk ↦ ?_⟩
  have hG : (0 : ℝ) < 2 ^ G := by positivity
  -- every entry of the data row is within one unit of the grid of its slot
  have hnear : ∀ l : Fin K, |profileSourceEntry A p k l| ≤
      (|(signedSlot w l (profileData prad psw p k) : ℝ)| + 1) / 2 ^ G := fun l ↦ by
    have h : |profileSourceEntry A p k l -
        (signedSlot w l (profileData prad psw p k) : ℝ) / 2 ^ G| ≤ 1 / 2 ^ G := by
      by_cases hp : p = 2
      · subst hp
        rw [profileSourceEntry_two A hk, profileData_two]
        exact hsw ⟨k, hk⟩ l
      · rw [profileSourceEntry_of_ne A hp hk, profileData_of_ne hp]
        exact hrad ⟨k, hk⟩ l
    have hs : |(signedSlot w l (profileData prad psw p k) : ℝ) / 2 ^ G| ≤
        |(signedSlot w l (profileData prad psw p k) : ℝ)| / 2 ^ G :=
      le_of_eq (by rw [abs_div, abs_of_pos hG])
    have h1 := abs_le_add_of_abs_sub_le hs h
    rw [add_div]
    exact h1
  have hk' : profileMass w K prad psw colw p f k ≤ tableMass Wm tab p f k :=
    le_slot_of_massTableCheck (htab (p, f) hpf) hk
  calc ∑ l : Fin K, |profileSourceEntry A p k l| * ((colw f l : ℝ) / 2 ^ g)
      ≤ ∑ l : Fin K, (|(signedSlot w l (profileData prad psw p k) : ℝ)| + 1) / 2 ^ G *
          ((colw f l : ℝ) / 2 ^ g) :=
        sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hnear l) (by positivity)
    _ = (profileMass w K prad psw colw p f k : ℝ) / 2 ^ (G + g) := by
        rw [profileMass, cast_nearRowMass, sum_div]
        exact sum_congr rfl fun l _ ↦ by rw [pow_add, div_mul_div_comm]
    _ ≤ (tableMass Wm tab p f k : ℝ) / 2 ^ (G + g) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hk') (by positivity)

/-! ### The band lists as the natural numbers of the kernel -/

/-- **The entries of the band list of a list of terms of a profile are the kernel's natural
numbers**: for `b < nb` the entry `b` of `profileTermListBands Δ nb N p mass T f` is
`profileTermListMass Δ N mass T f b` over `8 · 2^p`. For all lists of terms and all masses. -/
theorem getD_profileTermListBands {Δ nb N p : ℕ} (mass : ℕ → ℕ → ℕ → ℕ)
    (T : List (ℕ × ℕ × ℕ)) (f : ℕ) {b : ℕ} (hb : b < nb) :
    (profileTermListBands Δ nb N p mass T f).getD b 0 =
      (profileTermListMass Δ N mass T f b : ℚ) / (8 * 2 ^ p) := by
  unfold profileTermListBands profileTermListMass
  -- the bounds at `λ = 0` are the natural numbers of the kernel over `8`
  have hc : ∀ a : ℕ, coefNorm 0 a = (coefNorm8 0 a : ℚ) / 8 := fun a ↦ by
    have h := coefNorm_eq_coefNorm8_div 0 a
    rw [Nat.cast_zero, zero_div] at h
    exact h
  exact getD_foldr_bandAdd_termBands T Δ nb (fun _ ↦ N) (c₈ := fun τ ↦ coefNorm8 0 τ.1)
    (fun τ _ ↦ hc τ.1) (fun τ ↦ coefDegree τ.1)
    (fun τ ↦ profileDegree τ.2.1) (fun τ ↦ profileWeight τ.2.1 τ.2.2)
    (fun τ ↦ mass τ.2.1 f) p hb

/-- Past the last band the band list of a list of terms of a profile reads zero: for `b ≥ nb`
the entry `b` of `profileTermListBands Δ nb N p mass T f`, with the default `0`, is `0`. -/
theorem getD_profileTermListBands_of_le {Δ nb N p : ℕ} (mass : ℕ → ℕ → ℕ → ℕ)
    (T : List (ℕ × ℕ × ℕ)) (f : ℕ) {b : ℕ} (hb : nb ≤ b) :
    (profileTermListBands Δ nb N p mass T f).getD b 0 = 0 := by
  unfold profileTermListBands
  exact getD_foldr_bandAdd_termBands_of_le T Δ nb (fun _ ↦ N) (fun τ ↦ coefNorm 0 τ.1)
    (fun τ ↦ coefDegree τ.1) (fun τ ↦ profileDegree τ.2.1)
    (fun τ ↦ profileWeight τ.2.1 τ.2.2) (fun τ ↦ mass τ.2.1 f) p hb

/-- **What a passed check of a stored row of the masses of the series of a profile says**: for
every series `s < 10` and every band `b < nb` the mass of the series in the band is at most
the slot `nb s + b` of the stored row. -/
theorem profileSeriesMass_le_of_check {Δ nb N : ℕ} {mass : ℕ → ℕ → ℕ → ℕ} {lit : ℕ}
    (h : profileSeriesMassCheck Δ nb N mass lit = true) {s b : ℕ} (hs : s < 10)
    (hb : b < nb) : profileSeriesMass Δ N mass s b ≤ slot 320 (nb * s + b) lit := by
  unfold profileSeriesMassCheck at h
  exact Nat.le_of_ble_eq_true (natAll_spec (natAll_spec h hs) hb)

/-- **The series of a leaf of the profile.** For `13 ≤ i ≤ 22` the mass of the series `i - 13`
of `profileSeries` in a band is the mass of the terms of the vector `leafVec i` on the family
`leafFam i`: the ten series are those of the leaves `13` to `22`, in their order. -/
theorem profileSeriesMass_eq_profileTermListMass (Δ N : ℕ) (mass : ℕ → ℕ → ℕ → ℕ) {i : ℕ}
    (h13 : 13 ≤ i) (h22 : i ≤ 22) (b : ℕ) :
    profileSeriesMass Δ N mass (i - 13) b =
      profileTermListMass Δ N mass (profVecTerms (leafVec i)) (leafFam i) b := by
  interval_cases i <;> rfl

/-! ### The leaves of a profile whose masses pass their checks -/

/-- The band list of the leaf `13 ≤ i ≤ 22` of the residual table from a stored row `lit` of
the masses of the ten series of the profile in `nb` bands, on the grid `8 · 2^p`: the band
list `seriesCaps` of the series `i - 13`. Its entry `b < nb` is the slot `nb (i - 13) + b` of
width `320` of the row over `8 · 2^p`. -/
def profileLeafCaps (nb p lit i : ℕ) : List ℚ := seriesCaps nb p lit (i - 13)

/-- **The leaves of the profile whose masses pass their checks, in bands.** Let the radial and
the swirl coefficients of a profile `A` with `N` radial rows and `K` columns be within
`1 / 2^G` of the slots of the stored rows `prad`, `psw` over `2^G`. Let `colw f l / 2^g` bound
the sum of the absolute values of the exact angular row `profileFamilyLaurent K f l` on its
`4K + 1` slots, for the 7 families. Let the tables `tab p f` of the pairs of `profilePairs`
pass the check `massTableCheck` against the masses of the rows, and let the stored row `lit`
pass the check `profileSeriesMassCheck` of the masses of the ten series in `nb` bands of width
`Δ > 0`, computed from the tables, with the band of the exponent `2N + 2` below `nb`. Then for
every stored odd field `B`, every `lam` and every leaf `13 ≤ i ≤ 22` the row of the exact leaf
`residualLeaves B A lam β i`, as functions of `β`, has the budget
`bandPoly Δ (profileLeafCaps nb (G + g) lit i)` on its `4K + 1` slots. -/
theorem hasRowBudget_bandPoly_residualLeaves_profile_of_check
    (B : Eigenpair.CandidateCoefficients M L) (A : SpectralProfile.CandidateCoefficients N K)
    {w G g : ℕ} {prad psw : ℕ → ℕ} {colw : ℕ → ℕ → ℕ} {lit Δ nb : ℕ}
    (hrad : ∀ (m : Fin N) (l : Fin K),
      |A.radial m l - (signedSlot w l (prad m) : ℝ) / 2 ^ G| ≤ 1 / 2 ^ G)
    (hsw : ∀ (m : Fin N) (l : Fin K),
      |A.swirl m l - (signedSlot w l (psw m) : ℝ) / 2 ^ G| ≤ 1 / 2 ^ G)
    (hcolw : ∀ f < 7, ∀ l, ∑ q ∈ Finset.range (4 * K + 1), |profileFamilyLaurent K f l q| ≤
      (colw f l : ℝ) / 2 ^ g)
    {Wm : ℕ} {tab : ℕ → ℕ → ℕ}
    (htab : ∀ p ∈ profilePairs, massTableCheck Wm N (profileMass w K prad psw colw p.1 p.2)
      (tab p.1 p.2) = true)
    (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * N + 2) < nb)
    (hcheck : profileSeriesMassCheck Δ nb N (tableMass Wm tab) lit = true) (lam : ℝ)
    {i : ℕ} (h13 : 13 ≤ i) (h22 : i ≤ 22) :
    HasRowBudget (4 * K + 1) (fun β ↦ residualLeaves B A lam β i)
      (bandPoly Δ (profileLeafCaps nb (G + g) lit i)) := by
  have hm := profileMasses_tableMass A hrad hsw g htab
  have hleaf := hasRowBudget_bandPoly_residualLeaves_profile B A hm (fun _ _ h ↦ h) hcolw hΔ hnb
    lam h13 h22
  have hs : i - 13 < 10 := by omega
  rw [profileLeafCaps]
  exact hleaf.mono_bandPoly (getD_le_getD_seriesCaps
    (m := fun b ↦ profileTermListMass Δ N (tableMass Wm tab) (profVecTerms (leafVec i))
      (leafFam i) b)
    (fun b hb ↦ getD_profileTermListBands _ _ _ hb)
    (fun b hb ↦ getD_profileTermListBands_of_le _ _ _ hb)
    fun b hb ↦ le_of_eq_of_le (profileSeriesMass_eq_profileTermListMass Δ N _ h13 h22 b).symm
      (profileSeriesMass_le_of_check hcheck hs hb))

end NavierStokes.Nonuniqueness.Exact.OddPrograms
