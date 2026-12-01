/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.LaterPolarRound
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.PolarStencil
public import NavierStokes.Nonuniqueness.Exact.Odd.SineTables

/-!
# The polar coefficients of the columns `l ≥ 1` of a stored odd field against the polar rows

## Motivation

The eight polar factors of the columns `l ≥ 1` of the certificate of (4.66) of
arXiv:2509.25116v3 ask for a rational array equal to the later polar array `B.laterPolar` of
the stored odd field, close to the numbers of the polar rows. The polar rows are not data:
they are the rounded stencil of the radial rows. Which rational array is it, and how far is it
from the polar rows, given the distance of the radial coefficients from the radial rows?

## The idea

At a column `l ≥ 1` the radial family of the odd layout is the even sines, so the divergence
stencil is that of the even sine branch, whose row form level 8 has. The overwritten polar
coefficient `m` of the column `l` is therefore
`((2m+3) c_(m+1) - 6 c_m - (2m+1) c_(m-1)) / (4 μ_l)`, with `c` the radial coefficients of the
column, zero from the index `M` on, without the last term for `m = 0`, and
`μ_l = (2l+1)(2l+2)`. This is a formula over any field, so a rational radial array gives a
rational later polar array. The stencil of the numbers of the radial rows differs from it by
at most `(4m + 10) / (4 μ_l)` times the distance of the radial coefficients from the radial
rows, and the rounded polar row is within `2^-121` of that stencil
(`EigenResidual.LaterPolarRound`). For `l ≥ 1` and `m ≤ M` the factor is at most
`(4M + 10) / 48`. Column 0 of both arrays is zero.

## Main results

All for every stored odd field `B` (scope: all), unless a line says otherwise.

* `divergenceCoefficients_of_ne_zero` (all columns `l ≥ 1`, all coefficients): the divergence
  coefficients of the odd layout are those of the even sine branch.
* `overwrittenPolar_of_ne_zero`: the overwritten polar coefficient of a column `l ≥ 1` as the
  stencil of the radial coefficients over `4 μ_l`.
* `laterRadialOf`, `laterPolarOf` (all arrays over any field): the later radial array and the
  stencil form of the later polar array. `laterRadial_eq_laterRadialOf`,
  `laterPolar_eq_laterPolarOf`: they are `B.laterRadial` and `B.laterPolar` at `B.radial`.
* `laterRadial_eq_cast`, `laterPolar_eq_cast` (all `B` whose radial array is rational): the
  later radial and the later polar array are the real values of rational arrays.
* `abs_laterPolar_sub_dataArray_le_of_ne_zero`, `laterPolar_sub_dataArray_of_eq_zero`,
  `abs_laterPolar_sub_dataArray_le`: for packed radial rows, polar rows that are their rounded
  stencils, and radial coefficients of the columns `l ≥ 1` within `ε_d` of the radial rows, the
  later polar array is within `(4m + 10) / (4 μ_l) · ε_d + 2^-121` of the polar rows for
  `l ≥ 1`, equal to them for `l = 0`, and within `(4M + 10) / 48 · ε_d + 2^-121` for all `l`.
* `abs_laterPolar_sub_dataArray_eigenPol_le` (the stored rows of the November eigenfunction,
  every `B` with 300 radial rows and 150 columns, from the hypothesis that the stored radial
  rows are packed data): the bound `605 / 24 · ε_d + 2^-121` for the rows `eigenRad` and
  `eigenPol`.

## Relations

The row form of the even sine branch is level 8's
`FiniteRank.divergenceCoefficients_evenSineBranch_apply` (`Profile/FiniteRank/PolarStencil.lean`),
with `CompactifiedTrig.radialExtend`. The overwrite is level 8's
`Eigenpair.CandidateCoefficients.overwrittenPolar` and `Eigenpair.polarCoefficients`, and
`laterRadial`, `laterPolar` are those of `Exact/Odd/SineTables.lean`. This module is the twin
of `EigenResidual.FirstPolarData`, which treats column 0; `divergenceCoefficients_zero` there
and `divergenceCoefficients_of_ne_zero` here are the two branches of the stencil. The
equalities `laterRadial_eq_cast` and `laterPolar_eq_cast` have the form of the hypothesis `h`
of `OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_0` to `_14`, `_23` and `_24`
(`EigenResidual.FactorChain`), and the bounds are bounds of the entries of the difference of
the arrays in their hypothesis `hΔ`. For the November rows the hypothesis on the polar rows is
`eigenPol_eq_oddPolarRound` (`EigenResidual.PolarRowChecks`).

## What stays open

That the stored radial rows `eigenRad` are packed data and that the radial coefficients of the
stored November eigenpair are within `2^-120` of them are hypotheses of the last theorem. Both
are proved in `EigenResidual.EigenArrays` from kernel checks of the rows. `laterRadialOf` is
general and belongs next to `laterRadial` in `Exact/Odd/SineTables.lean`; it is here because
that module is not edited.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual
open NavierStokes.SpectralProfile.CompactifiedTrig (radialExtend)

variable {M L : ℕ}

/-! ### The overwrite of a column `l ≥ 1` as a stencil -/

/-- At a column `l ≥ 1`, the divergence coefficients of the odd layout are those of the even
sine branch, for every column of coefficients. -/
theorem divergenceCoefficients_of_ne_zero {l : ℕ} (hl : l ≠ 0) (c : Fin M → ℝ) :
    Eigenpair.divergenceCoefficients l c =
      Eigenpair.divergenceCoefficients Eigenpair.evenSineBranch c := by
  unfold Eigenpair.divergenceCoefficients
  refine sum_congr rfl fun m _ ↦ ?_
  have hu : Eigenpair.upperCoefficient l m =
      Eigenpair.upperCoefficient Eigenpair.evenSineBranch m := by
    rw [Eigenpair.upperCoefficient, Eigenpair.upperCoefficient, ite_eq_right hl,
      ite_eq_right Eigenpair.evenSineBranch_ne_zero]
  have hlo : Eigenpair.lowerCoefficient l m =
      Eigenpair.lowerCoefficient Eigenpair.evenSineBranch m := by
    rw [Eigenpair.lowerCoefficient, Eigenpair.lowerCoefficient, ite_eq_right hl,
      ite_eq_right Eigenpair.evenSineBranch_ne_zero]
  rw [Eigenpair.divergenceColumn, Eigenpair.divergenceColumn, hu, hlo]

/-- **The overwritten polar coefficient of a column `l ≥ 1` as a stencil of the radial
coefficients**: `((2m+3) c_(m+1) - 6 c_m - (2m+1) c_(m-1)) / (4 μ_l)`, with `c` the column `l`
of the radial array, zero from the index `M` on, without the last term for `m = 0`, and `μ_l`
the spherical eigenvalue `(2l+1)(2l+2)`; for every stored odd field. -/
theorem overwrittenPolar_of_ne_zero (B : Eigenpair.CandidateCoefficients M L)
    (m : Fin (M + 1)) {l : Fin L} (hl : (l : ℕ) ≠ 0) :
    B.overwrittenPolar m l =
      ((2 * ((m : ℕ) : ℝ) + 3) * radialExtend (fun k ↦ B.radial k l) ((m : ℕ) + 1) -
        6 * radialExtend (fun k ↦ B.radial k l) m -
        (2 * ((m : ℕ) : ℝ) + 1) *
          (if (m : ℕ) = 0 then 0 else radialExtend (fun k ↦ B.radial k l) ((m : ℕ) - 1))) /
        (4 * Eigenpair.angularEigenvalue l) := by
  rw [Eigenpair.CandidateCoefficients.overwrittenPolar, Eigenpair.polarCoefficients,
    Pi.smul_apply, smul_eq_mul, divergenceCoefficients_of_ne_zero hl,
    FiniteRank.divergenceCoefficients_evenSineBranch_apply]
  by_cases hm : (m : ℕ) = 0
  · rw [ite_eq_right (by omega : ¬1 ≤ (m : ℕ)), ite_eq_left hm]
    ring
  · rw [ite_eq_left (by omega : 1 ≤ (m : ℕ)), ite_eq_right hm]
    ring

/-- The spherical eigenvalue `(2l+1)(2l+2)` of a column `l ≥ 1` is at least `12`. -/
theorem twelve_le_angularEigenvalue {l : Fin L} (hl : (l : ℕ) ≠ 0) :
    12 ≤ Eigenpair.angularEigenvalue l := by
  have h0 : 1 ≤ (l : ℕ) := by omega
  have h1 : (1 : ℝ) ≤ ((l : ℕ) : ℝ) := by exact_mod_cast h0
  rw [Eigenpair.angularEigenvalue]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1)]

/-! ### The later columns of an array over any field -/

section Field

variable {R : Type} [Field R]

/-- The radial array of the columns `l ≥ 1`, over any field: the array with column 0 set to
zero. -/
def laterRadialOf (a : Fin M → Fin L → R) (m : Fin M) (l : Fin L) : R :=
  if (l : ℕ) = 0 then 0 else a m l

/-- The polar array of the columns `l ≥ 1` of the stored odd layout as the stencil of a radial
array `a`, over any field: zero in column 0, and
`((2m+3) a_(m+1) - 6 a_m - (2m+1) a_(m-1)) / (4 (2l+1)(2l+2))` in the column `l ≥ 1`, with the
column of `a` zero from the index `M` on and without the last term for `m = 0`. -/
def laterPolarOf (a : Fin M → Fin L → R) (m : Fin (M + 1)) (l : Fin L) : R :=
  if (l : ℕ) = 0 then 0 else
    ((2 * ((m : ℕ) : R) + 3) * radialExtend (fun k ↦ a k l) ((m : ℕ) + 1) -
      6 * radialExtend (fun k ↦ a k l) m -
      (2 * ((m : ℕ) : R) + 1) *
        (if (m : ℕ) = 0 then 0 else radialExtend (fun k ↦ a k l) ((m : ℕ) - 1))) /
      (4 * ((2 * ((l : ℕ) : R) + 1) * (2 * ((l : ℕ) : R) + 2)))

end Field

/-- The later radial array of a stored odd field is `laterRadialOf` of its radial array. -/
theorem laterRadial_eq_laterRadialOf (B : Eigenpair.CandidateCoefficients M L) :
    B.laterRadial = laterRadialOf B.radial := by
  funext m l
  rfl

/-- **The later polar array of a stored odd field is the stencil of its radial array**:
`B.laterPolar = laterPolarOf B.radial`, for every stored odd field. -/
theorem laterPolar_eq_laterPolarOf (B : Eigenpair.CandidateCoefficients M L) :
    B.laterPolar = laterPolarOf B.radial := by
  funext m l
  rw [Eigenpair.CandidateCoefficients.laterPolar, laterPolarOf]
  by_cases hl : (l : ℕ) = 0
  · rw [ite_eq_left hl, ite_eq_left hl]
  · rw [ite_eq_right hl, ite_eq_right hl]
    exact overwrittenPolar_of_ne_zero B m hl

/-- The real values of `laterRadialOf` of a rational array are `laterRadialOf` of its real
values. -/
theorem cast_laterRadialOf (a : Fin M → Fin L → ℚ) (m : Fin M) (l : Fin L) :
    ((laterRadialOf a m l : ℚ) : ℝ) = laterRadialOf (fun m l ↦ ((a m l : ℚ) : ℝ)) m l := by
  rw [laterRadialOf, laterRadialOf]
  by_cases hl : (l : ℕ) = 0
  · rw [ite_eq_left hl, ite_eq_left hl, Rat.cast_zero]
  · rw [ite_eq_right hl, ite_eq_right hl]

/-- The real values of `laterPolarOf` of a rational array are `laterPolarOf` of its real
values. -/
theorem cast_laterPolarOf (a : Fin M → Fin L → ℚ) (m : Fin (M + 1)) (l : Fin L) :
    ((laterPolarOf a m l : ℚ) : ℝ) = laterPolarOf (fun m l ↦ ((a m l : ℚ) : ℝ)) m l := by
  have hx : ∀ i, ((radialExtend (fun k ↦ a k l) i : ℚ) : ℝ) =
      radialExtend (fun k ↦ ((a k l : ℚ) : ℝ)) i := by
    intro i
    unfold radialExtend
    split_ifs <;> simp
  rw [laterPolarOf, laterPolarOf]
  by_cases hl : (l : ℕ) = 0
  · rw [ite_eq_left hl, ite_eq_left hl, Rat.cast_zero]
  · rw [ite_eq_right hl, ite_eq_right hl]
    by_cases hm : (m : ℕ) = 0
    · rw [ite_eq_left hm, ite_eq_left hm]
      push_cast
      simp only [hx]
    · rw [ite_eq_right hm, ite_eq_right hm]
      push_cast
      simp only [hx]

/-- **The later radial array of a stored odd field with a rational radial array is
rational**: if `B.radial` is the real array of the rational array `a`, then `B.laterRadial` is
the real array of `laterRadialOf a`. -/
theorem laterRadial_eq_cast (B : Eigenpair.CandidateCoefficients M L) {a : Fin M → Fin L → ℚ}
    (h : B.radial = fun m l ↦ ((a m l : ℚ) : ℝ)) :
    B.laterRadial = fun m l ↦ ((laterRadialOf a m l : ℚ) : ℝ) := by
  funext m l
  rw [laterRadial_eq_laterRadialOf, h, cast_laterRadialOf]

/-- **The later polar array of a stored odd field with a rational radial array is rational**:
if `B.radial` is the real array of the rational array `a`, then `B.laterPolar` is the real
array of `laterPolarOf a`. -/
theorem laterPolar_eq_cast (B : Eigenpair.CandidateCoefficients M L) {a : Fin M → Fin L → ℚ}
    (h : B.radial = fun m l ↦ ((a m l : ℚ) : ℝ)) :
    B.laterPolar = fun m l ↦ ((laterPolarOf a m l : ℚ) : ℝ) := by
  funext m l
  rw [laterPolar_eq_laterPolarOf, h, cast_laterPolarOf]

/-! ### The later polar array against the rounded polar rows -/

/-- Three numbers within `ε` of three others: the stencil with the weights `2m+3`, `6` and
`2m+1` over `d > 0` changes by at most `(4m + 10) / d · ε`, for `m ≥ 0`. -/
private theorem abs_stencil_sub_le {m d ε a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} (hm : 0 ≤ m) (hd : 0 < d)
    (h₁ : |a₁ - b₁| ≤ ε) (h₂ : |a₂ - b₂| ≤ ε) (h₃ : |a₃ - b₃| ≤ ε) :
    |((2 * m + 3) * a₁ - 6 * a₂ - (2 * m + 1) * a₃) / d -
        ((2 * m + 3) * b₁ - 6 * b₂ - (2 * m + 1) * b₃) / d| ≤ (4 * m + 10) / d * ε := by
  have t₁ := abs_le.mp h₁
  have t₂ := abs_le.mp h₂
  have t₃ := abs_le.mp h₃
  have p₁ := mul_le_mul_of_nonneg_left t₁.2 (by linarith : (0 : ℝ) ≤ 2 * m + 3)
  have p₂ := mul_le_mul_of_nonneg_left t₁.1 (by linarith : (0 : ℝ) ≤ 2 * m + 3)
  have p₃ := mul_le_mul_of_nonneg_left t₃.2 (by linarith : (0 : ℝ) ≤ 2 * m + 1)
  have p₄ := mul_le_mul_of_nonneg_left t₃.1 (by linarith : (0 : ℝ) ≤ 2 * m + 1)
  have hnum : |(2 * m + 3) * (a₁ - b₁) - 6 * (a₂ - b₂) - (2 * m + 1) * (a₃ - b₃)| ≤
      (4 * m + 10) * ε :=
    abs_le.mpr ⟨by linarith [t₂.1, t₂.2], by linarith [t₂.1, t₂.2]⟩
  have e : ((2 * m + 3) * a₁ - 6 * a₂ - (2 * m + 1) * a₃) / d -
      ((2 * m + 3) * b₁ - 6 * b₂ - (2 * m + 1) * b₃) / d =
      ((2 * m + 3) * (a₁ - b₁) - 6 * (a₂ - b₂) - (2 * m + 1) * (a₃ - b₃)) / d := by ring
  rw [e, abs_div, abs_of_pos hd, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hnum hd.le

/-- **The later polar array against the rounded polar rows, columns `l ≥ 1`.** Let `B` be a
stored odd field, let the `M` radial rows `radRow` be packed data with
`(4M + 10) 2^125 < 2^224`, let the polar rows be their rounded stencils, and let the radial
coefficients of the columns `l ≥ 1` be within `ε_d` of the numbers of the radial rows. Then
for `l ≥ 1` the later polar coefficient `(m, l)` is within
`(4m + 10) / (4 μ_l) · ε_d + 2^-121` of the number of slot `l` of the polar row `m`, with
`μ_l` the spherical eigenvalue `(2l+1)(2l+2)`. -/
theorem abs_laterPolar_sub_dataArray_le_of_ne_zero (B : Eigenpair.CandidateCoefficients M L)
    {radRow polRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    (hM : (4 * M + 10) * 2 ^ 125 < 2 ^ 224)
    (hpol : ∀ m < M + 1, polRow m = oddPolarRoundRowOf L M radRow m) {εd : ℝ} (hε : 0 ≤ εd)
    (hdata : ∀ (m : Fin M) (l : Fin L), (l : ℕ) ≠ 0 →
      |B.radial m l - ((dataArray L M radRow m l : ℚ) : ℝ)| ≤ εd)
    (m : Fin (M + 1)) {l : Fin L} (hl : (l : ℕ) ≠ 0) :
    |B.laterPolar m l - ((dataArray L (M + 1) polRow m l : ℚ) : ℝ)| ≤
      (4 * ((m : ℕ) : ℝ) + 10) / (4 * Eigenpair.angularEigenvalue l) * εd + 1 / 2 ^ 121 := by
  have hfit : ∀ k < L, (laterPolarStencil M radRow m k).natAbs < 2 ^ 224 := fun k hk ↦
    natAbs_laterPolarStencil_lt_of_packedData hrad hM m.isLt hk
  have hμ : 0 < Eigenpair.angularEigenvalue l := by
    unfold Eigenpair.angularEigenvalue
    positivity
  have hcy : ∀ i : ℕ, |radialExtend (fun k ↦ B.radial k l) i -
      (laterSigned M radRow i l : ℝ) / 2 ^ 120| ≤ εd := fun i ↦ by
    by_cases hi : i < M
    · have e₁ : radialExtend (fun k ↦ B.radial k l) i = B.radial ⟨i, hi⟩ l := by
        rw [radialExtend, dite_eq_left hi]
      have e₂ := hdata ⟨i, hi⟩ l hl
      rewrite [cast_dataArray] at e₂
      rw [e₁, laterSigned_of_lt radRow hi]
      exact e₂
    · have e₁ : radialExtend (fun k ↦ B.radial k l) i = 0 := by
        rw [radialExtend, dite_eq_right hi]
      rw [e₁, laterSigned_of_ge radRow (not_lt.mp hi), Int.cast_zero, zero_div, sub_zero,
        abs_zero]
      exact hε
  have hcz : |(if (m : ℕ) = 0 then 0 else
        radialExtend (fun k ↦ B.radial k l) ((m : ℕ) - 1)) -
      (laterSignedBelow M radRow m l : ℝ) / 2 ^ 120| ≤ εd := by
    rw [laterSignedBelow_eq]
    by_cases hm : (m : ℕ) = 0
    · rw [ite_eq_left hm, ite_eq_left hm, Int.cast_zero, zero_div, sub_zero, abs_zero]
      exact hε
    · rw [ite_eq_right hm, ite_eq_right hm]
      exact hcy ((m : ℕ) - 1)
  have h₁ := abs_signedSlot_oddPolarRound_div_sub_le hfit l.isLt hl
  have eA : (laterPolarStencil M radRow m l : ℝ) /
      (4 * ((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2))) / 2 ^ 120 =
      ((2 * ((m : ℕ) : ℝ) + 3) * ((laterSigned M radRow ((m : ℕ) + 1) l : ℝ) / 2 ^ 120) -
        6 * ((laterSigned M radRow m l : ℝ) / 2 ^ 120) -
        (2 * ((m : ℕ) : ℝ) + 1) * ((laterSignedBelow M radRow m l : ℝ) / 2 ^ 120)) /
          (4 * Eigenpair.angularEigenvalue l) := by
    rw [laterPolarStencil, Eigenpair.angularEigenvalue]
    push_cast
    ring
  rewrite [eA] at h₁
  have hm0 : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg _
  have h₂ := abs_stencil_sub_le hm0 (mul_pos four_pos hμ) (hcy ((m : ℕ) + 1)) (hcy m) hcz
  have t := abs_le.mp h₂
  have u := abs_le.mp h₁
  rw [cast_dataArray, hpol m m.isLt, Eigenpair.CandidateCoefficients.laterPolar,
    ite_eq_right hl, overwrittenPolar_of_ne_zero B m hl, abs_le]
  constructor <;> linarith [t.1, t.2, u.1, u.2]

/-- **Column 0 of the later polar array and of the rounded polar rows.** For a stored odd
field `B`, packed radial rows with `(4M + 10) 2^125 < 2^224` and polar rows that are their
rounded stencils, the later polar coefficient `(m, 0)` and the number of slot `0` of the polar
row `m` are both zero, so their difference is zero. -/
theorem laterPolar_sub_dataArray_of_eq_zero (B : Eigenpair.CandidateCoefficients M L)
    {radRow polRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    (hM : (4 * M + 10) * 2 ^ 125 < 2 ^ 224)
    (hpol : ∀ m < M + 1, polRow m = oddPolarRoundRowOf L M radRow m)
    (m : Fin (M + 1)) {l : Fin L} (hl : (l : ℕ) = 0) :
    B.laterPolar m l - ((dataArray L (M + 1) polRow m l : ℚ) : ℝ) = 0 := by
  have hfit : ∀ k < L, (laterPolarStencil M radRow m k).natAbs < 2 ^ 224 := fun k hk ↦
    natAbs_laterPolarStencil_lt_of_packedData hrad hM m.isLt hk
  rw [cast_dataArray, hpol m m.isLt, Eigenpair.CandidateCoefficients.laterPolar,
    ite_eq_left hl, hl, signedSlot_zero_oddPolarRoundRowOf hfit l.pos, Int.cast_zero, zero_div,
    sub_zero]

/-- **The later polar array against the rounded polar rows, all columns.** Let `B` be a
stored odd field, let the `M` radial rows `radRow` be packed data with
`(4M + 10) 2^125 < 2^224`, let the polar rows be their rounded stencils, and let the radial
coefficients of the columns `l ≥ 1` be within `ε_d` of the numbers of the radial rows. Then
every later polar coefficient `(m, l)` is within `(4M + 10) / 48 · ε_d + 2^-121` of the number
of slot `l` of the polar row `m`. -/
theorem abs_laterPolar_sub_dataArray_le (B : Eigenpair.CandidateCoefficients M L)
    {radRow polRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    (hM : (4 * M + 10) * 2 ^ 125 < 2 ^ 224)
    (hpol : ∀ m < M + 1, polRow m = oddPolarRoundRowOf L M radRow m) {εd : ℝ} (hε : 0 ≤ εd)
    (hdata : ∀ (m : Fin M) (l : Fin L), (l : ℕ) ≠ 0 →
      |B.radial m l - ((dataArray L M radRow m l : ℚ) : ℝ)| ≤ εd)
    (m : Fin (M + 1)) (l : Fin L) :
    |B.laterPolar m l - ((dataArray L (M + 1) polRow m l : ℚ) : ℝ)| ≤
      (4 * (M : ℝ) + 10) / 48 * εd + 1 / 2 ^ 121 := by
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  by_cases hl : (l : ℕ) = 0
  · rw [laterPolar_sub_dataArray_of_eq_zero B hrad hM hpol m hl, abs_zero]
    positivity
  · have hμ := twelve_le_angularEigenvalue hl
    have hm' : (m : ℕ) ≤ M := Nat.lt_succ_iff.mp m.isLt
    have hm : ((m : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm'
    have hfrac : (4 * ((m : ℕ) : ℝ) + 10) / (4 * Eigenpair.angularEigenvalue l) ≤
        (4 * (M : ℝ) + 10) / 48 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have := mul_le_mul_of_nonneg_left hμ (by linarith : (0 : ℝ) ≤ 4 * (M : ℝ) + 10)
      linarith
    exact (abs_laterPolar_sub_dataArray_le_of_ne_zero B hrad hM hpol hε hdata m hl).trans
      (add_le_add (mul_le_mul_of_nonneg_right hfrac hε) le_rfl)

/-- **The stored polar rows of the columns `l ≥ 1` of the November eigenfunction.** If the 300
stored radial rows `eigenRad` are packed data, then for every stored odd field `B` with 300
radial rows and 150 columns whose radial coefficients of the columns `l ≥ 1` are within `ε_d`
of the numbers of the rows `eigenRad`, every later polar coefficient `(m, l)` is within
`605 / 24 · ε_d + 2^-121` of the number of slot `l` of the stored row `eigenPol m`. The
hypothesis of `abs_laterPolar_sub_dataArray_le` on the polar rows holds for the stored rows. -/
theorem abs_laterPolar_sub_dataArray_eigenPol_le (hrad : PackedData 150 300 eigenRad)
    (B : Eigenpair.CandidateCoefficients 300 150) {εd : ℝ} (hε : 0 ≤ εd)
    (hdata : ∀ (m : Fin 300) (l : Fin 150), (l : ℕ) ≠ 0 →
      |B.radial m l - ((dataArray 150 300 eigenRad m l : ℚ) : ℝ)| ≤ εd)
    (m : Fin (300 + 1)) (l : Fin 150) :
    |B.laterPolar m l - ((dataArray 150 (300 + 1) eigenPol m l : ℚ) : ℝ)| ≤
      605 / 24 * εd + 1 / 2 ^ 121 := by
  have h := abs_laterPolar_sub_dataArray_le B hrad (by norm_num)
    (fun m hm ↦ eigenPol_eq_oddPolarRound ⟨m, hm⟩) hε hdata m l
  have e : (4 * ((300 : ℕ) : ℝ) + 10) / 48 = 605 / 24 := by norm_num
  rewrite [e] at h
  exact h

end NavierStokes.Nonuniqueness.Exact.EigenResidual
