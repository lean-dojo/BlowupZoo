/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.NodeModes
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.PolarStencil
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The first stages of the operator rows from integer data and stored words

## Motivation

A row of the operator part of the residuals of (4.77) of arXiv:2509.25116v3 (p. 43) at a node
`β` starts from first stages: sums `∑_m a_{m l} κ_m(β)` of the coefficients of a field, of the
profile or of a table with the values of a family of functions of `β`. A kernel program forms
the integer `∑_m D_{m l} (coef_m - bias)` from integer data and biased words. How far is the
first stage from this integer, at the scale of the data and of the words?

## The idea

If `a_{m l} = D_{m l} / 2^g` and `κ_m(β)` is within `w_m 2^-62` of `(coef_m - bias) / 2^62`,
then the first stage is within `(∑_m |a_{m l}| w_m) 2^-62` of the integer over `2^(g+62)`: the
data are exact, so only the words contribute, each with the weight of its coefficient. The
integer is not rounded.

The polar component of an even field or of a profile has no stored coefficients: it is the
polar overwrite of the radial column, a stencil with three terms divided by `4 μ_l` (even
field) or `2 μ_l` (profile), `μ_l = (2l+2)(2l+3)`. So `-4 μ_l` or `-2 μ_l` times the polar
first stage is a first stage of the integer stencil of the radial data, with one more row, and
no division enters.

## Main results

* `abs_sum_range_mul_sub_stage_le`, `abs_sum_fin_mul_sub_stage_le` (all integer data, all
  functions and coefficients with a bound on each mode): the general first stage, over
  `range n` and over `Fin n`.
* `mul_sum_mul_eq_sum_mul_mul` (all finite sets, every semiring): a factor of a sum of products
  moved into the first factors; `abs_mul_sum_fin_mul_sub_stage_le` (all integer data, every
  scale `s`): the first stage of coefficients `c` with `s c_m = P_m / 2^g`.
* `abs_fieldRow_zero_sub_stage_le`, `abs_fieldRow_two_sub_stage_le`,
  `abs_pressRow_sub_stage_le` (all even fields), `abs_profRow_zero_sub_stage_le`,
  `abs_profRow_two_sub_stage_le` (all profiles), `abs_tableRow_sub_stage_le` (all tables of
  cosines of even frequencies): the radial and swirl first stages, the pressure and the table.
* `zeroExt`, `evenPolarStencil`, `profPolarStencil`: a column of integers read as zero beyond
  its modes, and the two integer stencils.
* `neg_four_mul_overwrittenPolar_eq_stencil` (all even fields with integer radial data),
  `neg_two_mul_overwrittenPolar_eq_stencil` (all profiles with integer radial data): the
  overwritten polar coefficients from the stencils, with no error.
* `abs_mul_fieldRow_one_sub_stage_le`, `abs_mul_profRow_one_sub_stage_le` (all even fields,
  all profiles, every scale `s` and all integers `P m` with `s` times the overwritten polar
  coefficient equal to `P m / 2^g`): the polar first stages from any stored numerators.
* `abs_fieldRow_one_sub_stage_le`, `abs_profRow_one_sub_stage_le`: the polar first stages with
  the stencils of the radial data, the scales `-4 μ_l` and `-2 μ_l`.
* `abs_fieldRow_zero_evenModeDeriv_node_sub_le`, `abs_fieldRow_one_evenModeQuot_node_sub_le`
  (scope: family, two of the pairs of a source and a mode): the composition with the bounds of
  `NodeModes` at a node of a mesh with sound words.

## Relations

The first stages are `EvenResidual.fieldRow`, `EvenResidual.pressRow`
(`EvenResidual/FieldRows.lean`, `PressureLaurent.lean`) and `Determinant.profRow`
(`Determinant/ProfileLaurent.lean`); the table rows are those of
`FiniteRank.intermediateTable` (`Profile/FiniteRank/IntermediateTable.lean`). The stencils are
level 8's `FiniteRank.DecayingCoefficients.overwrittenPolar_eq_stencil`
(`Profile/FiniteRank/PolarStencil.lean`) and
`SpectralProfile.CompactifiedTrig.polarOverwrite_eq` with
`CandidateCoefficients.overwrittenPolar_eq` (`Profile/PolarStencil.lean`,
`Profile/CandidateTrig.lean`), read on integer data. Level 8 has the even stencil on its own
data as `EvenResidual.evStencilAt` with `evDataInt_polar` and `evStage_polar`
(`EvenResidual/DataValues.lean`, `ExactStage.lean`), on the halves of the radial numerators,
so with the factor `-2 μ_l`. The hypothesis on the modes is supplied by
`InverseResidual.NodeModes` (`abs_evenMode_node_sub_le` and its companions). The comparison of
two sums with nearby data and nearby modes, with a bound on the modes, is
`EigenResidual.abs_sum_fin_mul_sub_sum_range_mul_le`; here the data are exact and no bound on
the modes is asked.

## What stays open

The integer data of the November fields, of the November profile and of the tables are not
supplied here, and no bound on the size of a stage is stated. The two examples of the last
section stand for the other pairs of a source and a mode, which are the same line each.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.SpectralProfile (CandidateCoefficients evenAngularEigenvalue)
open NavierStokes.SpectralProfile.CompactifiedTrig (radialExtend polarOverwrite_eq)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients WordsSound)
open NavierStokes.Nonuniqueness.Determinant (betaNode profRow)
open NavierStokes.Nonuniqueness.EvenResidual (evenModeDeriv evenModeQuot fieldRow pressRow)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE betaCoefDCosE betaCoefQE)

/-! ### The general first stage -/

/-- **A first stage with integer data, over `range n`.** If each `φ_m` is within `w_m 2⁻⁶²` of
`(coef_m - bias) / 2^62`, then `∑_m (D_m / 2^g) φ_m` is within `(∑_m |D_m / 2^g| w_m) 2⁻⁶²` of
the integer `∑_m D_m (coef_m - bias)` over `2^(g+62)`, for all integer data, every grid and
every weight. -/
theorem abs_sum_range_mul_sub_stage_le (n g : ℕ) (D : ℕ → ℤ) {φ : ℕ → ℝ} {coef : ℕ → ℕ}
    {bias : ℕ} {w : ℕ → ℝ}
    (hφ : ∀ m < n, |φ m - ((coef m : ℝ) - bias) / 2 ^ 62| ≤ w m / 2 ^ 62) :
    |∑ m ∈ range n, (D m : ℝ) / 2 ^ g * φ m -
        (∑ m ∈ range n, (D m : ℝ) * ((coef m : ℝ) - bias)) / 2 ^ (g + 62)| ≤
      (∑ m ∈ range n, |(D m : ℝ) / 2 ^ g| * w m) / 2 ^ 62 := by
  have e : (∑ m ∈ range n, (D m : ℝ) * ((coef m : ℝ) - bias)) / 2 ^ (g + 62) =
      ∑ m ∈ range n, (D m : ℝ) / 2 ^ g * (((coef m : ℝ) - bias) / 2 ^ 62) := by
    rw [sum_div]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [pow_add, div_mul_div_comm]
  rw [e, ← sum_sub_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
  rw [← mul_sub, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hφ m (mem_range.mp hm)) (abs_nonneg _)

/-- **A first stage with integer data, over `Fin n`.** If `c_m = D_m / 2^g` for the `n` real
coefficients `c` and each `κ_m(β)` is within `w_m 2⁻⁶²` of `(coef_m - bias) / 2^62`, then
`∑_m c_m κ_m(β)` is within `(∑_m |D_m / 2^g| w_m) 2⁻⁶²` of the integer
`∑_m D_m (coef_m - bias)` over `2^(g+62)`. -/
theorem abs_sum_fin_mul_sub_stage_le {n g : ℕ} (c : Fin n → ℝ) (D : ℕ → ℤ)
    (hD : ∀ m : Fin n, c m = (D m : ℝ) / 2 ^ g) (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ}
    {bias : ℕ} {w : ℕ → ℝ}
    (hκ : ∀ m < n, |κ m β - ((coef m : ℝ) - bias) / 2 ^ 62| ≤ w m / 2 ^ 62) :
    |∑ m : Fin n, c m * κ m β -
        (∑ m ∈ range n, (D m : ℝ) * ((coef m : ℝ) - bias)) / 2 ^ (g + 62)| ≤
      (∑ m ∈ range n, |(D m : ℝ) / 2 ^ g| * w m) / 2 ^ 62 := by
  have e : ∑ m : Fin n, c m * κ m β = ∑ m ∈ range n, (D m : ℝ) / 2 ^ g * κ m β := by
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ (D m : ℝ) / 2 ^ g * κ m β) n]
    exact sum_congr rfl fun m _ ↦ by rw [hD m]
  rw [e]
  exact abs_sum_range_mul_sub_stage_le n g D hκ

/-- A factor of a sum of products moved into the first factors: `a ∑_i f_i g_i` is
`∑_i (a f_i) g_i`, over every finite set and in every semiring. -/
theorem mul_sum_mul_eq_sum_mul_mul {ι R : Type*} [Semiring R] (s : Finset ι) (a : R)
    (f g : ι → R) : a * ∑ i ∈ s, f i * g i = ∑ i ∈ s, a * f i * g i := by
  rw [mul_sum]
  exact sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm

/-- **A scaled first stage with integer data, over `Fin n`.** If `s c_m = P_m / 2^g` for the
`n` real coefficients `c` and each `κ_m(β)` is within `w_m 2⁻⁶²` of `(coef_m - bias) / 2^62`,
then `s ∑_m c_m κ_m(β)` is within `(∑_m |P_m / 2^g| w_m) 2⁻⁶²` of the integer
`∑_m P_m (coef_m - bias)` over `2^(g+62)`, for every scale `s`. -/
theorem abs_mul_sum_fin_mul_sub_stage_le {n g : ℕ} (s : ℝ) (c : Fin n → ℝ) (P : ℕ → ℤ)
    (hP : ∀ m : Fin n, s * c m = (P m : ℝ) / 2 ^ g) (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ}
    {bias : ℕ} {w : ℕ → ℝ}
    (hκ : ∀ m < n, |κ m β - ((coef m : ℝ) - bias) / 2 ^ 62| ≤ w m / 2 ^ 62) :
    |s * ∑ m : Fin n, c m * κ m β -
        (∑ m ∈ range n, (P m : ℝ) * ((coef m : ℝ) - bias)) / 2 ^ (g + 62)| ≤
      (∑ m ∈ range n, |(P m : ℝ) / 2 ^ g| * w m) / 2 ^ 62 := by
  rw [mul_sum_mul_eq_sum_mul_mul (univ : Finset (Fin n)) s c fun m ↦ κ m β]
  exact abs_sum_fin_mul_sub_stage_le (fun m ↦ s * c m) P hP κ β hκ

/-! ### The radial and swirl sources, the pressure and the table -/

/-- **The radial first stage of an even field.** For an even field whose radial coefficients
at the angular index `l` are `D m l / 2^g`, a family `κ` of functions of `β` and coefficients
with `κ_m(β)` within `w_m 2⁻⁶²` of `(coef_m - bias) / 2^62`: `fieldRow B 0 κ l β` is within
`(∑_m |D m l / 2^g| w_m) 2⁻⁶²` of `∑_m D m l (coef_m - bias)` over `2^(g+62)`. -/
theorem abs_fieldRow_zero_sub_stage_le {M L : ℕ} (B : DecayingCoefficients M L)
    {D : ℕ → ℕ → ℤ} {g : ℕ} (l : Fin L) (hD : ∀ m : Fin M, B.radial m l = (D m l : ℝ) / 2 ^ g)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {bias : ℕ} {w : ℕ → ℝ}
    (hκ : ∀ m < M, |κ m β - ((coef m : ℝ) - bias) / 2 ^ 62| ≤ w m / 2 ^ 62) :
    |fieldRow B 0 κ l β -
        (∑ m ∈ range M, (D m l : ℝ) * ((coef m : ℝ) - bias)) / 2 ^ (g + 62)| ≤
      (∑ m ∈ range M, |(D m l : ℝ) / 2 ^ g| * w m) / 2 ^ 62 := by
  change |∑ m : Fin M, B.radial m l * κ m β - _| ≤ _
  exact abs_sum_fin_mul_sub_stage_le (fun m ↦ B.radial m l) (fun m ↦ D m l) hD κ β hκ

/-- **The swirl first stage of an even field.** The statement of
`abs_fieldRow_zero_sub_stage_le` for the swirl coefficients `D m l / 2^g` and
`fieldRow B 2 κ l β`. -/
theorem abs_fieldRow_two_sub_stage_le {M L : ℕ} (B : DecayingCoefficients M L)
    {D : ℕ → ℕ → ℤ} {g : ℕ} (l : Fin L) (hD : ∀ m : Fin M, B.swirl m l = (D m l : ℝ) / 2 ^ g)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {bias : ℕ} {w : ℕ → ℝ}
    (hκ : ∀ m < M, |κ m β - ((coef m : ℝ) - bias) / 2 ^ 62| ≤ w m / 2 ^ 62) :
    |fieldRow B 2 κ l β -
        (∑ m ∈ range M, (D m l : ℝ) * ((coef m : ℝ) - bias)) / 2 ^ (g + 62)| ≤
      (∑ m ∈ range M, |(D m l : ℝ) / 2 ^ g| * w m) / 2 ^ 62 := by
  change |∑ m : Fin M, B.swirl m l * κ m β - _| ≤ _
  exact abs_sum_fin_mul_sub_stage_le (fun m ↦ B.swirl m l) (fun m ↦ D m l) hD κ β hκ

/-- **The first stage of the pressure of an even field.** The statement of
`abs_fieldRow_zero_sub_stage_le` for the pressure coefficients `D m l / 2^g` and
`pressRow B κ l β`. -/
theorem abs_pressRow_sub_stage_le {M L : ℕ} (B : DecayingCoefficients M L)
    {D : ℕ → ℕ → ℤ} {g : ℕ} (l : Fin L)
    (hD : ∀ m : Fin M, B.pressure m l = (D m l : ℝ) / 2 ^ g)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {bias : ℕ} {w : ℕ → ℝ}
    (hκ : ∀ m < M, |κ m β - ((coef m : ℝ) - bias) / 2 ^ 62| ≤ w m / 2 ^ 62) :
    |pressRow B κ l β -
        (∑ m ∈ range M, (D m l : ℝ) * ((coef m : ℝ) - bias)) / 2 ^ (g + 62)| ≤
      (∑ m ∈ range M, |(D m l : ℝ) / 2 ^ g| * w m) / 2 ^ 62 := by
  change |∑ m : Fin M, B.pressure m l * κ m β - _| ≤ _
  exact abs_sum_fin_mul_sub_stage_le (fun m ↦ B.pressure m l) (fun m ↦ D m l) hD κ β hκ

/-- **The radial first stage of a profile.** The statement of
`abs_fieldRow_zero_sub_stage_le` for the radial coefficients `D m l / 2^g` of a profile and
`profRow A 0 κ l β`. -/
theorem abs_profRow_zero_sub_stage_le {M L : ℕ} (A : CandidateCoefficients M L)
    {D : ℕ → ℕ → ℤ} {g : ℕ} (l : Fin L) (hD : ∀ m : Fin M, A.radial m l = (D m l : ℝ) / 2 ^ g)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {bias : ℕ} {w : ℕ → ℝ}
    (hκ : ∀ m < M, |κ m β - ((coef m : ℝ) - bias) / 2 ^ 62| ≤ w m / 2 ^ 62) :
    |profRow A 0 κ l β -
        (∑ m ∈ range M, (D m l : ℝ) * ((coef m : ℝ) - bias)) / 2 ^ (g + 62)| ≤
      (∑ m ∈ range M, |(D m l : ℝ) / 2 ^ g| * w m) / 2 ^ 62 := by
  change |∑ m : Fin M, A.radial m l * κ m β - _| ≤ _
  exact abs_sum_fin_mul_sub_stage_le (fun m ↦ A.radial m l) (fun m ↦ D m l) hD κ β hκ

/-- **The swirl first stage of a profile.** The statement of
`abs_fieldRow_zero_sub_stage_le` for the swirl coefficients `D m l / 2^g` of a profile and
`profRow A 2 κ l β`. -/
theorem abs_profRow_two_sub_stage_le {M L : ℕ} (A : CandidateCoefficients M L)
    {D : ℕ → ℕ → ℤ} {g : ℕ} (l : Fin L) (hD : ∀ m : Fin M, A.swirl m l = (D m l : ℝ) / 2 ^ g)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {bias : ℕ} {w : ℕ → ℝ}
    (hκ : ∀ m < M, |κ m β - ((coef m : ℝ) - bias) / 2 ^ 62| ≤ w m / 2 ^ 62) :
    |profRow A 2 κ l β -
        (∑ m ∈ range M, (D m l : ℝ) * ((coef m : ℝ) - bias)) / 2 ^ (g + 62)| ≤
      (∑ m ∈ range M, |(D m l : ℝ) / 2 ^ g| * w m) / 2 ^ 62 := by
  change |∑ m : Fin M, A.swirl m l * κ m β - _| ≤ _
  exact abs_sum_fin_mul_sub_stage_le (fun m ↦ A.swirl m l) (fun m ↦ D m l) hD κ β hκ

/-- **The first stage of a table of cosines of even frequencies.** For a table with the
coefficients `c k m l`, `m ≤ K`, whose component `k` at the angular index `l` is
`D m l / 2^g`, and coefficients with `cos (2mβ)` within `w_m 2⁻⁶²` of
`(coef_m - bias) / 2^62`: the sum `∑_m c k m l cos (2mβ)` is within
`(∑_m |D m l / 2^g| w_m) 2⁻⁶²` of `∑_m D m l (coef_m - bias)` over `2^(g+62)`. -/
theorem abs_tableRow_sub_stage_le {K L : ℕ} (c : Fin 3 → Fin (K + 1) → Fin L → ℝ) (k : Fin 3)
    {D : ℕ → ℕ → ℤ} {g : ℕ} (l : Fin L)
    (hD : ∀ m : Fin (K + 1), c k m l = (D m l : ℝ) / 2 ^ g) (β : ℝ) {coef : ℕ → ℕ}
    {bias : ℕ} {w : ℕ → ℝ}
    (hκ : ∀ m < K + 1,
      |Real.cos (2 * (m : ℝ) * β) - ((coef m : ℝ) - bias) / 2 ^ 62| ≤ w m / 2 ^ 62) :
    |∑ m : Fin (K + 1), c k m l * Real.cos (2 * m * β) -
        (∑ m ∈ range (K + 1), (D m l : ℝ) * ((coef m : ℝ) - bias)) / 2 ^ (g + 62)| ≤
      (∑ m ∈ range (K + 1), |(D m l : ℝ) / 2 ^ g| * w m) / 2 ^ 62 :=
  abs_sum_fin_mul_sub_stage_le (fun m ↦ c k m l) (fun m ↦ D m l) hD
    (fun m β ↦ Real.cos (2 * (m : ℝ) * β)) β hκ

/-! ### The integer stencils of the polar overwrite -/

/-- A column of integer data read as zero from the index `M` on. -/
def zeroExt (M : ℕ) (x : ℕ → ℤ) (i : ℕ) : ℤ := if i < M then x i else 0

/-- The integer stencil of the polar overwrite of an even field: for a column `x` of radial
numerators with `M` modes it is `6 x_m + (2m+1) x_{m-1} - (2m+3) x_{m+1}`, with `x` read as
zero from the index `M` on and the middle term only for `m ≥ 1`. -/
def evenPolarStencil (M : ℕ) (x : ℕ → ℤ) (m : ℕ) : ℤ :=
  6 * zeroExt M x m + (if 1 ≤ m then (2 * (m : ℤ) + 1) * zeroExt M x (m - 1) else 0) -
    (2 * (m : ℤ) + 3) * zeroExt M x (m + 1)

/-- The integer stencil of the polar overwrite of a profile: for a column `x` of radial
numerators with `M` modes it is `3 x_m + m x_{m-1} - (m+1) x_{m+1}`, with `x` read as zero
from the index `M` on. -/
def profPolarStencil (M : ℕ) (x : ℕ → ℤ) (m : ℕ) : ℤ :=
  3 * zeroExt M x m + (m : ℤ) * zeroExt M x (m - 1) - ((m : ℤ) + 1) * zeroExt M x (m + 1)

/-- A real column whose entries are the integers `x_m` over `2^g`, extended by zero, is the
extension by zero of `x` over `2^g`, at every index. -/
theorem radialExtend_eq_cast_zeroExt {M : ℕ} (c : Fin M → ℝ) (x : ℕ → ℤ) (g : ℕ)
    (hc : ∀ m : Fin M, c m = (x m : ℝ) / 2 ^ g) (i : ℕ) :
    radialExtend c i = (zeroExt M x i : ℝ) / 2 ^ g := by
  unfold radialExtend zeroExt
  split_ifs with h
  · exact hc ⟨i, h⟩
  · rw [Int.cast_zero, zero_div]

/-- `-a (-E / a) = E` for a real number `a ≠ 0`. -/
theorem neg_mul_neg_div_cancel {a : ℝ} (ha : a ≠ 0) (E : ℝ) : -a * (-E / a) = E := by
  rw [neg_div, neg_mul_neg, mul_div_cancel₀ E ha]

/-- The even stencil over `2^g` as a real expression in the extended column over `2^g`. -/
theorem cast_evenPolarStencil_div (M : ℕ) (x : ℕ → ℤ) (g m : ℕ) :
    (evenPolarStencil M x m : ℝ) / 2 ^ g =
      6 * ((zeroExt M x m : ℝ) / 2 ^ g) +
          (if 1 ≤ m then (2 * (m : ℝ) + 1) * ((zeroExt M x (m - 1) : ℝ) / 2 ^ g) else 0) -
        (2 * (m : ℝ) + 3) * ((zeroExt M x (m + 1) : ℝ) / 2 ^ g) := by
  unfold evenPolarStencil
  by_cases hm : 1 ≤ m
  · rw [ite_eq_left hm, ite_eq_left hm]
    push_cast
    ring
  · rw [ite_eq_right hm, ite_eq_right hm]
    push_cast
    ring

/-- The stencil of a profile over `2^g` as a real expression in the extended column over
`2^g`. -/
theorem cast_profPolarStencil_div (M : ℕ) (x : ℕ → ℤ) (g m : ℕ) :
    (profPolarStencil M x m : ℝ) / 2 ^ g =
      3 * ((zeroExt M x m : ℝ) / 2 ^ g) + (m : ℝ) * ((zeroExt M x (m - 1) : ℝ) / 2 ^ g) -
        ((m : ℝ) + 1) * ((zeroExt M x (m + 1) : ℝ) / 2 ^ g) := by
  unfold profPolarStencil
  push_cast
  ring

/-- **The overwritten polar coefficients of an even field from the integer stencil.** For an
even field whose radial coefficients at the angular index `l` are `D m l / 2^g`: `-4 μ_l`
times the overwritten polar coefficient `(m, l)`, `m ≤ M`, is the stencil of the radial
integers over `2^g`, with no error. -/
theorem neg_four_mul_overwrittenPolar_eq_stencil {M L : ℕ} (B : DecayingCoefficients M L)
    {D : ℕ → ℕ → ℤ} {g : ℕ} (l : Fin L) (hD : ∀ m : Fin M, B.radial m l = (D m l : ℝ) / 2 ^ g)
    (m : Fin (M + 1)) :
    -(4 * evenAngularEigenvalue l) * B.overwrittenPolar m l =
      (evenPolarStencil M (fun i ↦ D i l) m : ℝ) / 2 ^ g := by
  have hμ : evenAngularEigenvalue (l : ℕ) ≠ 0 := by unfold evenAngularEigenvalue; positivity
  have h4 : 4 * evenAngularEigenvalue (l : ℕ) ≠ 0 := mul_ne_zero (by norm_num) hμ
  have hx := radialExtend_eq_cast_zeroExt (fun k ↦ B.radial k l) (fun i ↦ D i l) g hD
  rw [B.overwrittenPolar_eq_stencil, neg_mul_neg_div_cancel h4, hx, hx, hx]
  exact (cast_evenPolarStencil_div M (fun i ↦ D i l) g m).symm

/-- **The overwritten polar coefficients of a profile from the integer stencil.** For a
profile whose radial coefficients at the angular index `l` are `D m l / 2^g`: `-2 μ_l` times
the overwritten polar coefficient `(m, l)`, `m ≤ M`, is the stencil of the radial integers
over `2^g`, with no error. -/
theorem neg_two_mul_overwrittenPolar_eq_stencil {M L : ℕ} (A : CandidateCoefficients M L)
    {D : ℕ → ℕ → ℤ} {g : ℕ} (l : Fin L) (hD : ∀ m : Fin M, A.radial m l = (D m l : ℝ) / 2 ^ g)
    (m : Fin (M + 1)) :
    -(2 * evenAngularEigenvalue l) * A.overwrittenPolar m l =
      (profPolarStencil M (fun i ↦ D i l) m : ℝ) / 2 ^ g := by
  have hμ : evenAngularEigenvalue (l : ℕ) ≠ 0 := by unfold evenAngularEigenvalue; positivity
  have h2 : 2 * evenAngularEigenvalue (l : ℕ) ≠ 0 := mul_ne_zero (by norm_num) hμ
  have hx := radialExtend_eq_cast_zeroExt (fun k ↦ A.radial k l) (fun i ↦ D i l) g hD
  have hp : A.overwrittenPolar m l =
      -(3 * radialExtend (fun k ↦ A.radial k l) m +
          ((m : ℕ) : ℝ) * radialExtend (fun k ↦ A.radial k l) ((m : ℕ) - 1) -
        (((m : ℕ) : ℝ) + 1) * radialExtend (fun k ↦ A.radial k l) ((m : ℕ) + 1)) /
        (2 * evenAngularEigenvalue (l : ℕ)) := by
    rw [A.overwrittenPolar_eq]
    exact polarOverwrite_eq A.radial m l
  rw [hp, neg_mul_neg_div_cancel h2, hx, hx, hx]
  exact (cast_profPolarStencil_div M (fun i ↦ D i l) g m).symm

/-! ### The polar sources -/

/-- **The polar first stage of an even field from any integer numerators.** The statement of
`abs_mul_sum_fin_mul_sub_stage_le` for the overwritten polar coefficients of an even field at
the angular index `l` and `fieldRow B 1 κ l β`: for every scale `s` and every sign convention
of the stored numerators `P m`, `m ≤ M`. -/
theorem abs_mul_fieldRow_one_sub_stage_le {M L : ℕ} (B : DecayingCoefficients M L) (s : ℝ)
    (P : ℕ → ℤ) {g : ℕ} (l : Fin L)
    (hP : ∀ m : Fin (M + 1), s * B.overwrittenPolar m l = (P m : ℝ) / 2 ^ g)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {bias : ℕ} {w : ℕ → ℝ}
    (hκ : ∀ m < M + 1, |κ m β - ((coef m : ℝ) - bias) / 2 ^ 62| ≤ w m / 2 ^ 62) :
    |s * fieldRow B 1 κ l β -
        (∑ m ∈ range (M + 1), (P m : ℝ) * ((coef m : ℝ) - bias)) / 2 ^ (g + 62)| ≤
      (∑ m ∈ range (M + 1), |(P m : ℝ) / 2 ^ g| * w m) / 2 ^ 62 := by
  change |s * ∑ m : Fin (M + 1), B.overwrittenPolar m l * κ m β - _| ≤ _
  exact abs_mul_sum_fin_mul_sub_stage_le s (fun m ↦ B.overwrittenPolar m l) P hP κ β hκ

/-- **The polar first stage of a profile from any integer numerators.** The statement of
`abs_mul_fieldRow_one_sub_stage_le` for the overwritten polar coefficients of a profile and
`profRow A 1 κ l β`. -/
theorem abs_mul_profRow_one_sub_stage_le {M L : ℕ} (A : CandidateCoefficients M L) (s : ℝ)
    (P : ℕ → ℤ) {g : ℕ} (l : Fin L)
    (hP : ∀ m : Fin (M + 1), s * A.overwrittenPolar m l = (P m : ℝ) / 2 ^ g)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {bias : ℕ} {w : ℕ → ℝ}
    (hκ : ∀ m < M + 1, |κ m β - ((coef m : ℝ) - bias) / 2 ^ 62| ≤ w m / 2 ^ 62) :
    |s * profRow A 1 κ l β -
        (∑ m ∈ range (M + 1), (P m : ℝ) * ((coef m : ℝ) - bias)) / 2 ^ (g + 62)| ≤
      (∑ m ∈ range (M + 1), |(P m : ℝ) / 2 ^ g| * w m) / 2 ^ 62 := by
  change |s * ∑ m : Fin (M + 1), A.overwrittenPolar m l * κ m β - _| ≤ _
  exact abs_mul_sum_fin_mul_sub_stage_le s (fun m ↦ A.overwrittenPolar m l) P hP κ β hκ

/-- **The polar first stage of an even field.** For an even field whose radial coefficients at
the angular index `l` are `D m l / 2^g`, a family `κ` of functions of `β` and coefficients
with `κ_m(β)` within `w_m 2⁻⁶²` of `(coef_m - bias) / 2^62` for `m ≤ M`: `-4 μ_l` times
`fieldRow B 1 κ l β` is within `(∑_m |S_m / 2^g| w_m) 2⁻⁶²` of `∑_m S_m (coef_m - bias)` over
`2^(g+62)`, where `S_m` is the integer stencil of the radial column, `m ≤ M`. -/
theorem abs_fieldRow_one_sub_stage_le {M L : ℕ} (B : DecayingCoefficients M L)
    {D : ℕ → ℕ → ℤ} {g : ℕ} (l : Fin L) (hD : ∀ m : Fin M, B.radial m l = (D m l : ℝ) / 2 ^ g)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {bias : ℕ} {w : ℕ → ℝ}
    (hκ : ∀ m < M + 1, |κ m β - ((coef m : ℝ) - bias) / 2 ^ 62| ≤ w m / 2 ^ 62) :
    |-(4 * evenAngularEigenvalue l) * fieldRow B 1 κ l β -
        (∑ m ∈ range (M + 1), (evenPolarStencil M (fun i ↦ D i l) m : ℝ) *
          ((coef m : ℝ) - bias)) / 2 ^ (g + 62)| ≤
      (∑ m ∈ range (M + 1), |(evenPolarStencil M (fun i ↦ D i l) m : ℝ) / 2 ^ g| * w m) /
        2 ^ 62 :=
  abs_mul_fieldRow_one_sub_stage_le B (-(4 * evenAngularEigenvalue l))
    (evenPolarStencil M (fun i ↦ D i l)) l
    (fun m ↦ neg_four_mul_overwrittenPolar_eq_stencil B l hD m) κ β hκ

/-- **The polar first stage of a profile.** For a profile whose radial coefficients at the
angular index `l` are `D m l / 2^g`, a family `κ` of functions of `β` and coefficients with
`κ_m(β)` within `w_m 2⁻⁶²` of `(coef_m - bias) / 2^62` for `m ≤ M`: `-2 μ_l` times
`profRow A 1 κ l β` is within `(∑_m |S_m / 2^g| w_m) 2⁻⁶²` of `∑_m S_m (coef_m - bias)` over
`2^(g+62)`, where `S_m` is the integer stencil of the radial column, `m ≤ M`. -/
theorem abs_profRow_one_sub_stage_le {M L : ℕ} (A : CandidateCoefficients M L)
    {D : ℕ → ℕ → ℤ} {g : ℕ} (l : Fin L) (hD : ∀ m : Fin M, A.radial m l = (D m l : ℝ) / 2 ^ g)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {bias : ℕ} {w : ℕ → ℝ}
    (hκ : ∀ m < M + 1, |κ m β - ((coef m : ℝ) - bias) / 2 ^ 62| ≤ w m / 2 ^ 62) :
    |-(2 * evenAngularEigenvalue l) * profRow A 1 κ l β -
        (∑ m ∈ range (M + 1), (profPolarStencil M (fun i ↦ D i l) m : ℝ) *
          ((coef m : ℝ) - bias)) / 2 ^ (g + 62)| ≤
      (∑ m ∈ range (M + 1), |(profPolarStencil M (fun i ↦ D i l) m : ℝ) / 2 ^ g| * w m) /
        2 ^ 62 :=
  abs_mul_profRow_one_sub_stage_le A (-(2 * evenAngularEigenvalue l))
    (profPolarStencil M (fun i ↦ D i l)) l
    (fun m ↦ neg_two_mul_overwrittenPolar_eq_stencil A l hD m) κ β hκ

/-! ### Two compositions with the mode bounds at a node -/

/-- **The radial first stage with the derivative of the even sine mode at a node.** For an
even field with the radial coefficients `D m l / 2^g` and a mesh with sound words: at the node
`a`, `fieldRow B 0 evenModeDeriv l` is within `(∑_m |D m l / 2^g| (2m+2)) 2⁻⁶²` of
`∑_m D m l (betaCoefDCosE_m - betaBiasE M)` over `2^(g+62)`. -/
theorem abs_fieldRow_zero_evenModeDeriv_node_sub_le {M L : ℕ} (B : DecayingCoefficients M L)
    {D : ℕ → ℕ → ℤ} {g : ℕ} (l : Fin L) (hD : ∀ m : Fin M, B.radial m l = (D m l : ℝ) / 2 ^ g)
    {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ) :
    |fieldRow B 0 evenModeDeriv l (betaNode N a) -
        (∑ m ∈ range M, (D m l : ℝ) * ((betaCoefDCosE N M lit a m : ℝ) - betaBiasE M)) /
          2 ^ (g + 62)| ≤
      (∑ m ∈ range M, |(D m l : ℝ) / 2 ^ g| * (2 * (m : ℝ) + 2)) / 2 ^ 62 :=
  abs_fieldRow_zero_sub_stage_le B l hD evenModeDeriv (betaNode N a)
    (fun _ hm ↦ abs_evenModeDeriv_node_sub_le hN hlit a hm.le)

/-- **The polar first stage with the quotient of the even sine mode at a node.** For an even
field with the radial coefficients `D m l / 2^g`, `M < 2^14` modes and a mesh with sound
words: at the node `a`, `-4 μ_l` times `fieldRow B 1 evenModeQuot l` is within
`(∑_m |S_m / 2^g| (2m+2)) 2⁻⁶²` of `∑_m S_m (betaCoefQE_m - betaBiasE M)` over `2^(g+62)`,
with the integer stencil `S_m` of the radial column, `m ≤ M`. -/
theorem abs_fieldRow_one_evenModeQuot_node_sub_le {M L : ℕ} (B : DecayingCoefficients M L)
    {D : ℕ → ℕ → ℤ} {g : ℕ} (l : Fin L) (hD : ∀ m : Fin M, B.radial m l = (D m l : ℝ) / 2 ^ g)
    (hM : M < 2 ^ 14) {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ) :
    |-(4 * evenAngularEigenvalue l) * fieldRow B 1 evenModeQuot l (betaNode N a) -
        (∑ m ∈ range (M + 1), (evenPolarStencil M (fun i ↦ D i l) m : ℝ) *
          ((betaCoefQE N M lit a m : ℝ) - betaBiasE M)) / 2 ^ (g + 62)| ≤
      (∑ m ∈ range (M + 1), |(evenPolarStencil M (fun i ↦ D i l) m : ℝ) / 2 ^ g| *
        (2 * (m : ℝ) + 2)) / 2 ^ 62 :=
  abs_fieldRow_one_sub_stage_le B l hD evenModeQuot (betaNode N a)
    (fun _ hm ↦ abs_evenModeQuot_node_sub_le hN hlit a hM (Nat.lt_succ_iff.mp hm))

end NavierStokes.Nonuniqueness.Exact.InverseResidual
