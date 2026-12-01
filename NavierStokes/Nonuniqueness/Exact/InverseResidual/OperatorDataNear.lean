/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageNodes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The first stages of a program record whose profile rows are only near their grid

## Motivation

The first stages of the row program of the operator family of (4.77) of arXiv:2509.25116v3
(p. 43) read the profile from packed rows on a grid `2^-G`. For the November data the words of
the profile are finer than the grid: the tree knows only that every radial and every swirl
coefficient is within `2^-120` of its stored slot over `2^120`. How far are the three first
stages of the profile from the exact ones when the radial rows, too, are only near?

## The idea

The polar coefficients of a profile after the overwrite are a linear stencil of its radial
coefficients, so summation by parts gives, for every profile and with no hypothesis on its
coefficients, `-2 μ_l profRow A 1 κ l β = ∑_i A.radial i l (3 κ_i + (i+1) κ_{i+1} - i κ_{i-1})`
at `β`. So the polar stage is a first stage of the radial rows with the transposed modes, and
a distance `δ` of the radial coefficients to the stored slots costs `N₁ δ` times a bound of the
modes (of the transposed modes for the polar stage), as for the swirl rows.

## Main results

* `neg_two_mul_profRow_one_eq_sum` (all profiles, all families, every `β`): the polar first
  stage of a profile as a first stage of its real radial coefficients.
* `abs_profTransposed_le` (all families with bounds at three indices): the size of a
  transposed mode.
* `OperatorKernel.DataNear` (all records): what the eight data arrays of a record hold, for a
  family of fields, a pressure array, tables and a profile: a slot of a row over the grid is
  the coefficient (fields, tables), `4 μ_l` times the polar coefficient after the overwrite
  (the stored polar numerators), `2^D` times the stored pressure, or within `δ` of the
  coefficient (both arrays of the profile).
* `OperatorKernel.DataNear.abs_radEntry_sub_le`, `abs_polEntry_sub_le`, `abs_swEntry_sub_le`,
  `abs_prEntry_sub_le`, `abs_tabEntry_sub_le` (all records, fields `j < K.F`, columns,
  coefficient functions with the bound of their modes): the slot of a column of a stage over
  `2^e` against `fieldRow (B j) 0`, `4 μ_l fieldRow (B j) 1`, `fieldRow (B j) 2`, the sum of
  the stored pressure and `22²` times the sum of the table.
* `OperatorKernel.DataNear.abs_pradEntry_sub_le`, `abs_ppolEntry_sub_le`,
  `abs_pswEntry_sub_le` (all records, columns, coefficient functions with the bound and the
  size of their modes): the same against `profRow A 0`, `-2 μ_l profRow A 1` and
  `profRow A 2`, each with the extra term `N₁ δ Bκ`.

## Relations

`abs_stageEntry_one_div_sub_sum_fin_le`, `abs_stageEntry_one_div_sub_sum_fin_le_of_near`
(`Exact/InverseResidual/OperatorStageSound.lean`); `abs_stageEntry_div_sub_sum_fin_le`
(`Exact/InverseResidual/StageSound.lean`); `profTransposed`, `sum_range_succ_stencil`,
`neg_two_mul_profRow_one_eq` (the statement for integer radial data, of which
`neg_two_mul_profRow_one_eq_sum` is the general form)
(`Exact/InverseResidual/PolarTransposed.lean`); `neg_mul_neg_div_cancel`,
`mul_sum_mul_eq_sum_mul_mul` (`Exact/InverseResidual/FirstStages.lean`);
`CompactifiedTrig.polarOverwrite_eq`, `radialExtend` (`Profile/PolarStencil.lean`);
`EvenResidual.fieldRow` (`EvenResidual/FieldRows.lean`), `Determinant.profRow`
(`Determinant/ProfileLaurent.lean`). Level 8 records its data rows of one field in
`FiniteRank.FieldRows` (`Profile/FiniteRank/InteractionFactors.lean`), with the denominator
`angularScale κ l · 2^D`; the fields `rad_eq`, `pol_eq`, `sw_eq` of `DataNear` are its three
equations for the field `j` at the slots `K.L j + l`. The tree's distances of the profile are
`Residual.abs_u1_sub_profileRad_le`, `abs_u3_sub_profileSw_le`
(`ExactCert/Residual/ProfileRows.lean`), and `November.opKernel_dataNear`
(`ExactCert/OperatorRows/InstanceData.lean`) is `DataNear` for the November record.

## What stays open

The entries of the 23 first stages at a mesh node, summed over the columns, and the fits of
the stages from sums of the data rows are in `Exact/InverseResidual/OperatorStageEntries.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset
open NavierStokes.SpectralProfile (CandidateCoefficients evenAngularEigenvalue)
open NavierStokes.SpectralProfile.CompactifiedTrig (radialExtend polarOverwrite_eq)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients)
open NavierStokes.Nonuniqueness.Determinant (profRow)
open NavierStokes.Nonuniqueness.EvenResidual (fieldRow)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE)

/-! ### The polar first stage of any profile -/

/-- **The polar first stage of a profile as a first stage of its radial coefficients.** For
every profile, every family `κ` and every `β`: `-2 μ_l` times `profRow A 1 κ l β` is the sum
over the `M` radial modes of the radial coefficient `(i, l)` times the transposed mode
`3 κ_i + (i+1) κ_{i+1} - i κ_{i-1}` at `β`. No hypothesis on the coefficients. -/
theorem neg_two_mul_profRow_one_eq_sum {M L : ℕ} (A : CandidateCoefficients M L) (l : Fin L)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) :
    -(2 * evenAngularEigenvalue l) * profRow A 1 κ l β =
      ∑ i : Fin M, A.radial i l * profTransposed κ i β := by
  have hμ : evenAngularEigenvalue (l : ℕ) ≠ 0 := by unfold evenAngularEigenvalue; positivity
  have h2 : 2 * evenAngularEigenvalue (l : ℕ) ≠ 0 := mul_ne_zero (by norm_num) hμ
  have hp : ∀ m : Fin (M + 1), -(2 * evenAngularEigenvalue l) * A.overwrittenPolar m l =
      3 * radialExtend (fun k ↦ A.radial k l) m +
          ((m : ℕ) : ℝ) * radialExtend (fun k ↦ A.radial k l) ((m : ℕ) - 1) -
        (((m : ℕ) : ℝ) + 1) * radialExtend (fun k ↦ A.radial k l) ((m : ℕ) + 1) := fun m ↦ by
    have hq : A.overwrittenPolar m l =
        -(3 * radialExtend (fun k ↦ A.radial k l) m +
            ((m : ℕ) : ℝ) * radialExtend (fun k ↦ A.radial k l) ((m : ℕ) - 1) -
          (((m : ℕ) : ℝ) + 1) * radialExtend (fun k ↦ A.radial k l) ((m : ℕ) + 1)) /
          (2 * evenAngularEigenvalue (l : ℕ)) := by
      rw [A.overwrittenPolar_eq]
      exact polarOverwrite_eq A.radial m l
    rw [hq, neg_mul_neg_div_cancel h2]
  have hz : ∀ i, M ≤ i → radialExtend (fun k ↦ A.radial k l) i = 0 := fun i hi ↦ by
    unfold radialExtend
    exact dite_eq_right (Nat.not_lt.mpr hi)
  have hx : ∀ i : Fin M, radialExtend (fun k ↦ A.radial k l) (i : ℕ) = A.radial i l :=
    fun i ↦ by
      unfold radialExtend
      exact dite_eq_left i.isLt
  have e1 : -(2 * evenAngularEigenvalue l) * profRow A 1 κ l β =
      ∑ m ∈ range (M + 1), (3 * κ m β * radialExtend (fun k ↦ A.radial k l) m +
        (m : ℝ) * κ m β * radialExtend (fun k ↦ A.radial k l) (m - 1) -
        ((m : ℝ) + 1) * κ m β * radialExtend (fun k ↦ A.radial k l) (m + 1)) := by
    change -(2 * evenAngularEigenvalue l) *
      ∑ m : Fin (M + 1), A.overwrittenPolar m l * κ m β = _
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun m ↦ 3 * κ m β * radialExtend (fun k ↦ A.radial k l) m +
        (m : ℝ) * κ m β * radialExtend (fun k ↦ A.radial k l) (m - 1) -
        ((m : ℝ) + 1) * κ m β * radialExtend (fun k ↦ A.radial k l) (m + 1)) (M + 1)]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← mul_assoc, hp m]
    ring
  have e2 := sum_range_succ_stencil M (z := radialExtend (fun k ↦ A.radial k l)) hz
    (fun m ↦ 3 * κ m β) (fun m ↦ (m : ℝ) * κ m β) (fun m ↦ ((m : ℝ) + 1) * κ m β)
    (by rw [Nat.cast_zero, zero_mul])
  have er : ∀ i ∈ range M,
      (3 * κ i β + ((i + 1 : ℕ) : ℝ) * κ (i + 1) β -
          (if 1 ≤ i then (((i - 1 : ℕ) : ℝ) + 1) * κ (i - 1) β else 0)) *
        radialExtend (fun k ↦ A.radial k l) i =
      radialExtend (fun k ↦ A.radial k l) i * profTransposed κ i β := fun i _ ↦ by
    unfold profTransposed
    by_cases h1 : 1 ≤ i
    · rw [ite_eq_left h1, Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]
      push_cast
      ring
    · obtain rfl : i = 0 := by omega
      rw [ite_eq_right h1]
      push_cast
      ring
  have e4 : ∑ i : Fin M, A.radial i l * profTransposed κ i β =
      ∑ i ∈ range M, radialExtend (fun k ↦ A.radial k l) i * profTransposed κ i β := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun i ↦ radialExtend (fun k ↦ A.radial k l) i * profTransposed κ i β) M]
    exact sum_congr rfl fun i _ ↦ by rw [← hx i]
  rw [e1, e2, e4]
  exact sum_congr rfl er

/-- The statement for integer radial data (`neg_two_mul_profRow_one_eq`) is the case of
`neg_two_mul_profRow_one_eq_sum` in which the radial coefficients are `D i l / 2^g`. -/
example {M L : ℕ} (A : CandidateCoefficients M L) {D : ℕ → ℕ → ℤ} {g : ℕ} (l : Fin L)
    (hD : ∀ m : Fin M, A.radial m l = (D m l : ℝ) / 2 ^ g) (κ : ℕ → ℝ → ℝ) (β : ℝ) :
    -(2 * evenAngularEigenvalue l) * profRow A 1 κ l β =
      ∑ i ∈ range M, (D i l : ℝ) / 2 ^ g * profTransposed κ i β := by
  rw [neg_two_mul_profRow_one_eq_sum A l κ β, ← Fin.sum_univ_eq_sum_range
    (fun i ↦ (D i l : ℝ) / 2 ^ g * profTransposed κ i β) M]
  exact sum_congr rfl fun i _ ↦ by rw [hD i]

/-- **The size of a transposed mode.** If `|κ_m(β)| ≤ b_m` at the three indices `i`, `i + 1`,
`i - 1`, then the transposed mode `3 κ_i + (i+1) κ_{i+1} - i κ_{i-1}` at `β` is at most
`3 b_i + (i+1) b_{i+1} + i b_{i-1}` in absolute value. -/
theorem abs_profTransposed_le {κ : ℕ → ℝ → ℝ} {β : ℝ} {b : ℕ → ℝ} {i : ℕ}
    (h0 : |κ i β| ≤ b i) (h1 : |κ (i + 1) β| ≤ b (i + 1)) (h2 : |κ (i - 1) β| ≤ b (i - 1)) :
    |profTransposed κ i β| ≤ 3 * b i + ((i : ℝ) + 1) * b (i + 1) + (i : ℝ) * b (i - 1) := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hi1 : (0 : ℝ) ≤ (i : ℝ) + 1 := by linarith
  have a0 := abs_le.mp h0
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have p1u := mul_le_mul_of_nonneg_left a1.2 hi1
  have p1l := mul_le_mul_of_nonneg_left a1.1 hi1
  have p2u := mul_le_mul_of_nonneg_left a2.2 hi
  have p2l := mul_le_mul_of_nonneg_left a2.1 hi
  unfold profTransposed
  rw [abs_le]
  constructor <;> nlinarith [a0.1, a0.2, p1u, p1l, p2u, p2l]

namespace OperatorKernel

variable (K : OperatorKernel)

/-! ### The data of a record with a profile near its grid -/

/-- **The data of a program record, with the profile near its grid.** For fields `B j`,
`j < K.F`, a stored pressure `p`, tables `c j` and a profile `A`, with the grids `2^-D` of the
fields, `2^-Dt` of the tables and `2^-G` of the profile: at the slot `K.L j + l` of the field
`j`, the radial and swirl rows hold the coefficients, the polar rows hold `4 μ_l` times the
polar coefficients after the overwrite, the pressure rows hold `2^D` times the stored pressure,
the rows of the tables hold their coefficients; for the profile, both the radial and the swirl
coefficients are within `δ` of the slots of their rows over `2^G`. -/
structure DataNear (D Dt G : ℕ) (δ : ℝ) (B : ℕ → DecayingCoefficients K.M K.L)
    (p : ℕ → ℕ → ℕ → ℝ) (c : ℕ → Fin 3 → Fin (K.M + 1) → Fin K.L → ℝ)
    (A : CandidateCoefficients K.N₁ K.K) : Prop where
  /-- The radial coefficients of the field `j` are the slots of the radial rows over `2^D`. -/
  rad_eq : ∀ j < K.F, ∀ (m : Fin K.M) (l : Fin K.L),
    (B j).radial m l = (signedSlot K.w (K.L * j + l) (K.rad m) : ℝ) / 2 ^ D
  /-- `4 μ_l` times the polar coefficients of the field `j` after the overwrite are the slots of
  the rows of the polar numerators over `2^D`. -/
  pol_eq : ∀ j < K.F, ∀ (m : Fin (K.M + 1)) (l : Fin K.L),
    4 * evenAngularEigenvalue l * (B j).overwrittenPolar m l =
      (signedSlot K.w (K.L * j + l) (K.pol m) : ℝ) / 2 ^ D
  /-- The swirl coefficients of the field `j` are the slots of the swirl rows over `2^D`. -/
  sw_eq : ∀ j < K.F, ∀ (m : Fin K.M) (l : Fin K.L),
    (B j).swirl m l = (signedSlot K.w (K.L * j + l) (K.sw m) : ℝ) / 2 ^ D
  /-- The slots of the pressure rows are `2^D` times the stored pressure of the field `j`. -/
  pr_eq : ∀ j < K.F, ∀ m < K.M, ∀ l < K.L,
    (signedSlot K.w (K.L * j + l) (K.pr m) : ℝ) = 2 ^ D * p j m l
  /-- The coefficients of the table of the field `j` are the slots of its rows over `2^Dt`. -/
  tab_eq : ∀ j < K.F, ∀ (k : Fin 3) (m : Fin (K.M + 1)) (l : Fin K.L),
    c j k m l = (signedSlot K.wt (K.L * j + l) (K.tab k m) : ℝ) / 2 ^ Dt
  /-- The radial coefficients of the profile are within `δ` of the slots of its radial rows
  over `2^G`. -/
  prad_near : ∀ (m : Fin K.N₁) (l : Fin K.K),
    |A.radial m l - (signedSlot K.v l (K.prad m) : ℝ) / 2 ^ G| ≤ δ
  /-- The swirl coefficients of the profile are within `δ` of the slots of its swirl rows over
  `2^G`. -/
  psw_near : ∀ (m : Fin K.N₁) (l : Fin K.K),
    |A.swirl m l - (signedSlot K.v l (K.psw m) : ℝ) / 2 ^ G| ≤ δ

variable {K} {D Dt G : ℕ} {δ : ℝ} {B : ℕ → DecayingCoefficients K.M K.L} {p : ℕ → ℕ → ℕ → ℝ}
  {c : ℕ → Fin 3 → Fin (K.M + 1) → Fin K.L → ℝ} {A : CandidateCoefficients K.N₁ K.K}

namespace DataNear

/-! ### The stages of the fields -/

/-- **The radial first stage of a field.** For `j < K.F`, a column `l`, a family `κ` with
`κ_m(β)` within `ω_m 2⁻⁶²` of `(coef_m - bias) / 2^62` and the grid `2^-e`, `K.r + e = D + 62`:
the slot `K.L j + l` of the stage over `2^e` is within `(∑_m |D_m| ω_m) 2⁻⁶² + 2^-(e+1)` of
`fieldRow (B j) 0 κ l β`, with `D_m` the data over `2^D`. -/
theorem abs_radEntry_sub_le (h : K.DataNear D Dt G δ B p c A) {j : ℕ} (hj : j < K.F)
    (l : Fin K.L) {e : ℕ} (hr : 1 ≤ K.r) (he : K.r + e = D + 62) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {coef : ℕ → ℕ} {ω : ℕ → ℝ}
    (hκ : ∀ m < K.M, |κ m β - ((coef m : ℝ) - betaBiasE K.M) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    |(stageEntry 1 K.w K.M (betaBiasE K.M) K.r coef K.rad (K.L * j + l) : ℝ) / 2 ^ e -
        fieldRow (B j) 0 κ l β| ≤
      (∑ m ∈ range K.M, |(signedSlot K.w (K.L * j + l) (K.rad m) : ℝ) / 2 ^ D| * ω m) / 2 ^ 62 +
        1 / 2 ^ (e + 1) := by
  change |_ - ∑ m : Fin K.M, (B j).radial m l * κ m β| ≤ _
  exact abs_stageEntry_one_div_sub_sum_fin_le (w := K.w) (data := K.rad) (K.L * j + l) hr he
    (fun m ↦ (B j).radial m l) (fun m ↦ h.rad_eq j hj m l) κ β hκ

/-- **The polar first stage of a field.** The statement of `abs_radEntry_sub_le` for the
`M + 1` rows of the polar numerators and `4 μ_l fieldRow (B j) 1 κ l β`. -/
theorem abs_polEntry_sub_le (h : K.DataNear D Dt G δ B p c A) {j : ℕ} (hj : j < K.F)
    (l : Fin K.L) {e : ℕ} (hr : 1 ≤ K.r) (he : K.r + e = D + 62) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {coef : ℕ → ℕ} {ω : ℕ → ℝ}
    (hκ : ∀ m < K.M + 1, |κ m β - ((coef m : ℝ) - betaBiasE K.M) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    |(stageEntry 1 K.w (K.M + 1) (betaBiasE K.M) K.r coef K.pol (K.L * j + l) : ℝ) / 2 ^ e -
        4 * evenAngularEigenvalue l * fieldRow (B j) 1 κ l β| ≤
      (∑ m ∈ range (K.M + 1),
          |(signedSlot K.w (K.L * j + l) (K.pol m) : ℝ) / 2 ^ D| * ω m) / 2 ^ 62 +
        1 / 2 ^ (e + 1) := by
  change |_ - 4 * evenAngularEigenvalue l *
    ∑ m : Fin (K.M + 1), (B j).overwrittenPolar m l * κ m β| ≤ _
  rw [mul_sum_mul_eq_sum_mul_mul (univ : Finset (Fin (K.M + 1))) (4 * evenAngularEigenvalue l)
    (fun m ↦ (B j).overwrittenPolar m l) fun m ↦ κ m β]
  exact abs_stageEntry_one_div_sub_sum_fin_le (w := K.w) (data := K.pol) (K.L * j + l) hr he
    (fun m ↦ 4 * evenAngularEigenvalue l * (B j).overwrittenPolar m l)
    (fun m ↦ h.pol_eq j hj m l) κ β hκ

/-- **The swirl first stage of a field.** The statement of `abs_radEntry_sub_le` for the swirl
rows and `fieldRow (B j) 2 κ l β`. -/
theorem abs_swEntry_sub_le (h : K.DataNear D Dt G δ B p c A) {j : ℕ} (hj : j < K.F)
    (l : Fin K.L) {e : ℕ} (hr : 1 ≤ K.r) (he : K.r + e = D + 62) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {coef : ℕ → ℕ} {ω : ℕ → ℝ}
    (hκ : ∀ m < K.M, |κ m β - ((coef m : ℝ) - betaBiasE K.M) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    |(stageEntry 1 K.w K.M (betaBiasE K.M) K.r coef K.sw (K.L * j + l) : ℝ) / 2 ^ e -
        fieldRow (B j) 2 κ l β| ≤
      (∑ m ∈ range K.M, |(signedSlot K.w (K.L * j + l) (K.sw m) : ℝ) / 2 ^ D| * ω m) / 2 ^ 62 +
        1 / 2 ^ (e + 1) := by
  change |_ - ∑ m : Fin K.M, (B j).swirl m l * κ m β| ≤ _
  exact abs_stageEntry_one_div_sub_sum_fin_le (w := K.w) (data := K.sw) (K.L * j + l) hr he
    (fun m ↦ (B j).swirl m l) (fun m ↦ h.sw_eq j hj m l) κ β hκ

/-- **The first stage of the stored pressure of a field.** The slot `K.L j + l` of the rounded
combination of the pressure rows, over `2^e` with `K.rp + e = D + 62`, is within
`(∑_m |D_m| ω_m) 2⁻⁶² + 2^-(e+1)` of `∑_m p j m l κ_m(β)`. The stage of the program is minus
this combination (`pressStage_eq_zPack`), near the first stage of minus the stored pressure. -/
theorem abs_prEntry_sub_le (h : K.DataNear D Dt G δ B p c A) {j : ℕ} (hj : j < K.F)
    (l : Fin K.L) {e : ℕ} (hr : 1 ≤ K.rp) (he : K.rp + e = D + 62) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {coef : ℕ → ℕ} {ω : ℕ → ℝ}
    (hκ : ∀ m < K.M, |κ m β - ((coef m : ℝ) - betaBiasE K.M) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    |(stageEntry 1 K.w K.M (betaBiasE K.M) K.rp coef K.pr (K.L * j + l) : ℝ) / 2 ^ e -
        ∑ m : Fin K.M, p j m l * κ m β| ≤
      (∑ m ∈ range K.M, |(signedSlot K.w (K.L * j + l) (K.pr m) : ℝ) / 2 ^ D| * ω m) / 2 ^ 62 +
        1 / 2 ^ (e + 1) :=
  abs_stageEntry_one_div_sub_sum_fin_le (w := K.w) (data := K.pr) (K.L * j + l) hr he
    (fun m : Fin K.M ↦ p j m l) (fun m ↦ by
      rw [h.pr_eq j hj m m.isLt l l.isLt, mul_div_cancel_left₀ _ (by positivity)]) κ β hκ

/-- **The first stage of a component of the table of a field.** For `j < K.F`, a component
`k`, a column `l`, coefficients with `cos (2mβ)` within `ω_m 2⁻⁶²` of `(coef_m - bias) / 2^62`
and the grid `2^-e`, `K.rt + e = Dt + 62`: the slot `K.L j + l` of the entries with the factor
`484` over `2^e` is within `484 (∑_m |D_m| ω_m) 2⁻⁶² + 2^-(e+1)` of `484` times the sum
`∑_m c j k m l cos (2mβ)`. The factor appears as the cast of the integer `484`. -/
theorem abs_tabEntry_sub_le (h : K.DataNear D Dt G δ B p c A) {j : ℕ} (hj : j < K.F)
    (k : Fin 3) (l : Fin K.L) {e : ℕ} (hr : 1 ≤ K.rt) (he : K.rt + e = Dt + 62) (β : ℝ)
    {coef : ℕ → ℕ} {ω : ℕ → ℝ}
    (hκ : ∀ m < K.M + 1, |Real.cos (2 * (m : ℝ) * β) -
      ((coef m : ℝ) - betaBiasE K.M) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    |(stageEntry 484 K.wt (K.M + 1) (betaBiasE K.M) K.rt coef (K.tab k) (K.L * j + l) : ℝ) /
          2 ^ e -
        ((484 : ℤ) : ℝ) * ∑ m : Fin (K.M + 1), c j k m l * Real.cos (2 * m * β)| ≤
      |((484 : ℤ) : ℝ)| * ((∑ m ∈ range (K.M + 1),
          |(signedSlot K.wt (K.L * j + l) (K.tab k m) : ℝ) / 2 ^ Dt| * ω m) / 2 ^ 62) +
        1 / 2 ^ (e + 1) :=
  abs_stageEntry_div_sub_sum_fin_le (w := K.wt) (data := K.tab k) 484 (K.L * j + l) hr he
    (fun m ↦ c j k m l) (fun m ↦ h.tab_eq j hj k m l) (fun m β ↦ Real.cos (2 * (m : ℝ) * β)) β
    hκ

/-! ### The stages of the profile -/

/-- **The radial first stage of the profile, near.** For a column `l`, a family `κ` with
`κ_m(β)` within `ω_m 2⁻⁶²` of `(coef_m - bias) / 2^62` and `|κ_m(β)| ≤ Bκ`, and the grid
`2^-e`, `K.rq + e = G + 62`: the slot `l` of the stage over `2^e` is within
`(∑_m |D_m| ω_m) 2⁻⁶² + 2^-(e+1) + N₁ δ Bκ` of `profRow A 0 κ l β`. -/
theorem abs_pradEntry_sub_le (h : K.DataNear D Dt G δ B p c A) (l : Fin K.K) {e : ℕ}
    (hr : 1 ≤ K.rq) (he : K.rq + e = G + 62) (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {α : ℕ}
    {ω : ℕ → ℝ} (hκ : ∀ m < K.N₁, |κ m β - ((coef m : ℝ) - α) / 2 ^ 62| ≤ ω m / 2 ^ 62)
    {Bκ : ℝ} (hB : ∀ m < K.N₁, |κ m β| ≤ Bκ) :
    |(stageEntry 1 K.v K.N₁ α K.rq coef K.prad l : ℝ) / 2 ^ e - profRow A 0 κ l β| ≤
      (∑ m ∈ range K.N₁, |(signedSlot K.v l (K.prad m) : ℝ) / 2 ^ G| * ω m) / 2 ^ 62 +
        1 / 2 ^ (e + 1) + K.N₁ * (δ * Bκ) := by
  change |_ - ∑ m : Fin K.N₁, A.radial m l * κ m β| ≤ _
  exact abs_stageEntry_one_div_sub_sum_fin_le_of_near (w := K.v) (α := α) (coef := coef)
    (data := K.prad) l hr he (fun m ↦ A.radial m l) (fun m ↦ h.prad_near m l) κ β hκ hB

/-- **The polar first stage of the profile, near.** For a column `l` and coefficients with the
transposed mode `3 κ_i + (i+1) κ_{i+1} - i κ_{i-1}` at `β` within `ω_i 2⁻⁶²` of
`(coef_i - α) / 2^62` and at most `Bκ` in absolute value: the slot `l` of the rounded
combination of the radial rows with `coef`, over `2^e` with `K.rq + e = G + 62`, is within
`(∑_i |D_i| ω_i) 2⁻⁶² + 2^-(e+1) + N₁ δ Bκ` of `-2 μ_l profRow A 1 κ l β`. -/
theorem abs_ppolEntry_sub_le (h : K.DataNear D Dt G δ B p c A) (l : Fin K.K) {e : ℕ}
    (hr : 1 ≤ K.rq) (he : K.rq + e = G + 62) (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {α : ℕ}
    {ω : ℕ → ℝ}
    (hφ : ∀ i < K.N₁,
      |profTransposed κ i β - ((coef i : ℝ) - α) / 2 ^ 62| ≤ ω i / 2 ^ 62)
    {Bκ : ℝ} (hB : ∀ i < K.N₁, |profTransposed κ i β| ≤ Bκ) :
    |(stageEntry 1 K.v K.N₁ α K.rq coef K.prad l : ℝ) / 2 ^ e -
        -(2 * evenAngularEigenvalue l) * profRow A 1 κ l β| ≤
      (∑ i ∈ range K.N₁, |(signedSlot K.v l (K.prad i) : ℝ) / 2 ^ G| * ω i) / 2 ^ 62 +
        1 / 2 ^ (e + 1) + K.N₁ * (δ * Bκ) := by
  rw [neg_two_mul_profRow_one_eq_sum A l κ β]
  exact abs_stageEntry_one_div_sub_sum_fin_le_of_near (w := K.v) (α := α) (coef := coef)
    (data := K.prad) l hr he (fun m ↦ A.radial m l) (fun m ↦ h.prad_near m l)
    (fun i β ↦ profTransposed κ i β) β hφ hB

/-- **The swirl first stage of the profile, near.** The statement of `abs_pradEntry_sub_le`
for the swirl rows, the shift `K.rs` and `profRow A 2 κ l β`. -/
theorem abs_pswEntry_sub_le (h : K.DataNear D Dt G δ B p c A) (l : Fin K.K) {e : ℕ}
    (hr : 1 ≤ K.rs) (he : K.rs + e = G + 62) (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {α : ℕ}
    {ω : ℕ → ℝ} (hκ : ∀ m < K.N₁, |κ m β - ((coef m : ℝ) - α) / 2 ^ 62| ≤ ω m / 2 ^ 62)
    {Bκ : ℝ} (hB : ∀ m < K.N₁, |κ m β| ≤ Bκ) :
    |(stageEntry 1 K.v K.N₁ α K.rs coef K.psw l : ℝ) / 2 ^ e - profRow A 2 κ l β| ≤
      (∑ m ∈ range K.N₁, |(signedSlot K.v l (K.psw m) : ℝ) / 2 ^ G| * ω m) / 2 ^ 62 +
        1 / 2 ^ (e + 1) + K.N₁ * (δ * Bκ) := by
  change |_ - ∑ m : Fin K.N₁, A.swirl m l * κ m β| ≤ _
  exact abs_stageEntry_one_div_sub_sum_fin_le_of_near (w := K.v) (α := α) (coef := coef)
    (data := K.psw) l hr he (fun m ↦ A.swirl m l) (fun m ↦ h.psw_near m l) κ β hκ hB

end DataNear

end OperatorKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual
