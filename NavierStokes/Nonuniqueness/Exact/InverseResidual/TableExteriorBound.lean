/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.TableExteriorSound
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.TableCoefSums
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorEnergy

/-!
# The energy form outside the ball is at most the exterior program, for every layout

## Motivation

The energy outside the ball of radius `32` of the field of a stored table is a quadratic form of
its coefficients with the exact moments of the cosines and of the angular modes
(arXiv:2509.25116v3, p. 43: the part of (4.77) of Hou, Wang and Yang outside the ball). The
exterior program evaluates the form with moments rounded to `2 ^ (-56)`. By how much can the
exact form exceed the program's value?

## The idea

Scale the two exact moments by `2 ^ 57`. Each is within `2` of its rounded integer matrix and at
most `2 ^ 57` in absolute value, so a product of two exact moments is within `2 ^ 59` of the
product of the rounded ones. Summed against the coefficients, the exact form is at most the
rounded form plus `2 ^ 59 (∑ |C|)²`. The rounded form is the value of the program
(`tableExtValue_eq`), and `∑ |C|` is the program `tableCoefAbsNat`. Dividing by the scale
`2 ^ (2 · grid + 114)` gives the bound for the real coefficients. The first part does not use
the table: it is stated for every real array.

## Main results

* `extBetaMoment`, `extThetaMoment`: the exact moments times `2 ^ 57`.
* `abs_extBetaMoment_sub_le`, `abs_extThetaMoment_sub_le`, `abs_extBetaMoment_le` (all indices
  below `301` and `150`, literals within one unit of the moments): the rounding errors.
* `sum_mul_extMoments_le` (all real arrays `C`): the exact form is at most the rounded form plus
  `2 ^ 59 (∑ |C|)²`.
* `tableExterior_form_le_component`, `tableExterior_form_le` (all layouts with `0 < coefWidth`,
  all rows, all fields): the form of the real coefficients of a stored table is at most
  `∑_k (tableExtValue + 2 ^ 59 tableCoefAbsNat²) / 2 ^ (2 · grid + 114)`.

## Relations

`tableExtValue_eq` (`TableExteriorSound.lean`), `tableCoefAbsNat_eq` (`TableCoefSums.lean`),
`tableCoeffs` (`TableRowSound.lean`); level 8's `ballMoment`, `integral_cos_mul_cos_ballAngle`,
`integral_thetaMode_mul_thetaMode_mul_sin` (`Profile/FiniteRank/ExteriorMoments.lean`),
`ExteriorLiterals.natAbs_thetaMatrix_le`. Level 8's `integral_integral_exterior_le`
(`Profile/FiniteRank/ExteriorEnergy.lean`) is the case of its layout; the `example` at the end
derives it. `ExactCert/InverseResidualOutside/Bound.lean` uses `tableExterior_form_le` for the
stored table of the inverse residuals.

## What stays open

Nothing here. `abs_integral_cos_mul_cos_ballAngle_le` repeats a private lemma of level 8's
`ExteriorEnergy.lean`, which cannot be imported.
-/

@[expose] public noncomputable section

open PDE.Analysis CAS.Numerics Real Finset
open NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

/-! ### The exact moments at the scale of the rounded ones -/

/-- `2 ^ 57` times the moment `∫_{β₁}^{π/2} cos 2mβ cos 2m'β dβ` outside the ball, the exact
number that `betaMatrix L m m'` rounds. -/
def extBetaMoment (m m' : ℕ) : ℝ :=
  2 ^ 57 * ∫ β in ballAngle..(π / 2), cos (2 * m * β) * cos (2 * m' * β)

/-- `2 ^ 57` times the angular moment `∫₀^{π/2} Θ_{k,l} Θ_{k,l'} sin θ dθ`, the exact number that
`thetaMatrix L k l l'` rounds. -/
def extThetaMoment (k : Fin 3) (l l' : ℕ) : ℝ :=
  2 ^ 57 * ∫ θ in (0 : ℝ)..(π / 2), thetaMode k l θ * thetaMode k l' θ * sin θ

/-- The moment of two cosines over `[β₁, π/2]` is at most `1` in absolute value: the interval
is shorter than `1`. -/
theorem abs_integral_cos_mul_cos_ballAngle_le (m m' : ℕ) :
    |∫ β in ballAngle..(π / 2), cos (2 * m * β) * cos (2 * m' * β)| ≤ 1 := by
  have hle := ballAngle_lt.le
  refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
  have hb : ∫ _ in ballAngle..(π / 2), (1 : ℝ) = π / 2 - ballAngle := by simp
  calc ∫ β in ballAngle..(π / 2), |cos (2 * m * β) * cos (2 * m' * β)|
      ≤ ∫ _ in ballAngle..(π / 2), (1 : ℝ) := intervalIntegral.integral_mono_on hle
        ((by fun_prop : Continuous fun β : ℝ ↦
          |cos (2 * m * β) * cos (2 * m' * β)|).intervalIntegrable _ _)
        intervalIntegrable_const fun β _ ↦ by
          rw [abs_mul]
          calc |cos (2 * m * β)| * |cos (2 * m' * β)| ≤ 1 * 1 :=
                mul_le_mul (abs_cos_le_one _) (abs_cos_le_one _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
    _ = π / 2 - ballAngle := hb
    _ ≤ 1 := by
      have := ballAngle_eq
      have := arctan_pos.mpr (by norm_num : (0 : ℝ) < 5 / 27)
      have := pi_le_four
      linarith

/-- The scaled moment of the cosines is at most `2 ^ 57` in absolute value. -/
theorem abs_extBetaMoment_le (m m' : ℕ) : |extBetaMoment m m'| ≤ 2 ^ 57 := by
  simp only [extBetaMoment, abs_mul, abs_pow, abs_two]
  exact mul_le_of_le_one_right (by positivity) (abs_integral_cos_mul_cos_ballAngle_le m m')

/-- **The rounding of the moments of the cosines**: if every `Ĵ_n` is within one unit of
`2 ^ 56 J_n`, the scaled exact moment is within `2` of `betaMatrix L m m'`, for `m, m' ≤ 300`. -/
theorem abs_extBetaMoment_sub_le (L : ExteriorLiterals)
    (hJ : ∀ n < 601, |(L.jHat n : ℝ) - 2 ^ 56 * ballMoment n| ≤ 1) {m m' : ℕ} (hm : m < 301)
    (hm' : m' < 301) : |extBetaMoment m m' - betaMatrix L m m'| ≤ 2 := by
  simp only [extBetaMoment, integral_cos_mul_cos_ballAngle, betaMatrix]
  have h1 := hJ (Nat.dist m m') (by simp only [Nat.dist]; omega)
  have h2 := hJ (m + m') (by omega)
  push_cast
  calc |2 ^ 57 * ((ballMoment (Nat.dist m m') + ballMoment (m + m')) / 2) -
        ((L.jHat (Nat.dist m m') : ℝ) + L.jHat (m + m'))|
      = |-((L.jHat (Nat.dist m m') : ℝ) - 2 ^ 56 * ballMoment (Nat.dist m m')) -
          ((L.jHat (m + m') : ℝ) - 2 ^ 56 * ballMoment (m + m'))| := by ring_nf
    _ ≤ 1 + 1 := (abs_sub _ _).trans (add_le_add (by rw [abs_neg]; exact h1) h2)
    _ = 2 := by norm_num

/-- **The rounding of the angular moments**: if every `μ̂_e` is within one unit of `2 ^ 56 μ_e`,
the scaled exact moment is within `2` of `thetaMatrix L k l l'`, for `l, l' < 150`. -/
theorem abs_extThetaMoment_sub_le (L : ExteriorLiterals)
    (hμ : ∀ e < 301, |(L.muHat e : ℝ) - 2 ^ 56 * quarterSinMoment e| ≤ 1) (k : Fin 3)
    {l l' : ℕ} (hl : l < 150) (hl' : l' < 150) :
    |extThetaMoment k l l' - thetaMatrix L k l l'| ≤ 2 := by
  have hδ : thetaShift k ≤ 1 := by unfold thetaShift; split_ifs <;> simp
  have hδ' : (thetaShiftNat k) = thetaShift k := by
    unfold thetaShiftNat thetaShift
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    all_goals rfl
  have hs : ((thetaSignInt k : ℤ) : ℝ) = thetaSign k := by
    unfold thetaSignInt thetaSign
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    all_goals norm_num
  have hs1 : |thetaSign k| = 1 := by
    unfold thetaSign
    split_ifs <;> norm_num
  simp only [extThetaMoment, integral_thetaMode_mul_thetaMode_mul_sin, thetaMatrix, hδ']
  have h1 := hμ (Nat.dist l l') (by simp only [Nat.dist]; omega)
  have h2 := hμ (l + l' + thetaShift k) (by omega)
  push_cast
  rw [hs]
  calc |2 ^ 57 * ((quarterSinMoment (Nat.dist l l') +
          thetaSign k * quarterSinMoment (l + l' + thetaShift k)) / 2) -
        ((L.muHat (Nat.dist l l') : ℝ) + thetaSign k * L.muHat (l + l' + thetaShift k))|
      = |-((L.muHat (Nat.dist l l') : ℝ) - 2 ^ 56 * quarterSinMoment (Nat.dist l l')) -
          thetaSign k * ((L.muHat (l + l' + thetaShift k) : ℝ) -
            2 ^ 56 * quarterSinMoment (l + l' + thetaShift k))| := by ring_nf
    _ ≤ 1 + 1 := (abs_sub _ _).trans (add_le_add (by rw [abs_neg]; exact h1)
        (by rw [abs_mul, hs1, one_mul]; exact h2))
    _ = 2 := by norm_num

/-! ### The exact form against the rounded form, for every real array -/

/-- **The exact form is at most the rounded form plus `2 ^ 59 (∑ |C|)²`**, for every real array
`C` on `m ≤ 300`, `l < 150`, every frame component `k` and checked literals within one unit of
the moments. A product of two scaled exact moments is within `2 ^ 59` of the product of the two
rounded matrices, and the error is summed against `|C_{m l}| |C_{m' l'}|`. Nothing here depends
on a table; this is the analytic half of the bound of the energy outside the ball. -/
theorem sum_mul_extMoments_le (L : ExteriorLiterals) (hL : L.check = true)
    (hJ : ∀ n < 601, |(L.jHat n : ℝ) - 2 ^ 56 * ballMoment n| ≤ 1)
    (hμ : ∀ e < 301, |(L.muHat e : ℝ) - 2 ^ 56 * quarterSinMoment e| ≤ 1) (k : Fin 3)
    (C : ℕ → ℕ → ℝ) :
    ∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
        C m l * C m' l' * (extBetaMoment m m' * extThetaMoment k l l') ≤
      (∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
        C m l * C m' l' * ((betaMatrix L m m' : ℝ) * thetaMatrix L k l l')) +
        2 ^ 59 * (∑ m ∈ range 301, ∑ l ∈ range 150, |C m l|) ^ 2 := by
  have hyb : ∀ l < 150, ∀ l' < 150, |(thetaMatrix L k l l' : ℝ)| ≤ 2 ^ 57 := fun l hl l' hl' ↦ by
    have := L.natAbs_thetaMatrix_le hL k hl hl'
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast this
  have hterm : ∀ m ∈ range 301, ∀ l ∈ range 150, ∀ m' ∈ range 301, ∀ l' ∈ range 150,
      C m l * C m' l' * (extBetaMoment m m' * extThetaMoment k l l') ≤
        C m l * C m' l' * ((betaMatrix L m m' : ℝ) * thetaMatrix L k l l') +
          2 ^ 59 * (|C m l| * |C m' l'|) := by
    intro m hm l hl m' hm' l' hl'
    have hm := mem_range.mp hm
    have hl := mem_range.mp hl
    have hm' := mem_range.mp hm'
    have hl' := mem_range.mp hl'
    have hd : |extBetaMoment m m' * extThetaMoment k l l' -
        (betaMatrix L m m' : ℝ) * thetaMatrix L k l l'| ≤ 2 ^ 59 := by
      have e : extBetaMoment m m' * extThetaMoment k l l' -
          (betaMatrix L m m' : ℝ) * thetaMatrix L k l l' =
          extBetaMoment m m' * (extThetaMoment k l l' - thetaMatrix L k l l') +
            (extBetaMoment m m' - betaMatrix L m m') * thetaMatrix L k l l' := by ring
      rw [e]
      have h1 := mul_le_mul (abs_extBetaMoment_le m m')
        (abs_extThetaMoment_sub_le L hμ k hl hl') (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (abs_extBetaMoment_sub_le L hJ hm hm') (hyb l hl l' hl')
        (abs_nonneg _) (by norm_num)
      calc _ ≤ |extBetaMoment m m' * (extThetaMoment k l l' - thetaMatrix L k l l')| +
            |(extBetaMoment m m' - betaMatrix L m m') * thetaMatrix L k l l'| := abs_add_le _ _
        _ = |extBetaMoment m m'| * |extThetaMoment k l l' - thetaMatrix L k l l'| +
            |extBetaMoment m m' - betaMatrix L m m'| * |(thetaMatrix L k l l' : ℝ)| := by
          rw [abs_mul (extBetaMoment m m'), abs_mul (extBetaMoment m m' - _)]
        _ ≤ 2 ^ 57 * 2 + 2 * 2 ^ 57 := add_le_add h1 h2
        _ = 2 ^ 59 := by norm_num
    have hcc : |C m l * C m' l'| = |C m l| * |C m' l'| := abs_mul _ _
    have key : C m l * C m' l' * (extBetaMoment m m' * extThetaMoment k l l' -
        (betaMatrix L m m' : ℝ) * thetaMatrix L k l l') ≤ |C m l| * |C m' l'| * 2 ^ 59 := by
      rw [← hcc]
      calc _ ≤ |C m l * C m' l' * (extBetaMoment m m' * extThetaMoment k l l' -
            (betaMatrix L m m' : ℝ) * thetaMatrix L k l l')| := le_abs_self _
        _ = |C m l * C m' l'| * |extBetaMoment m m' * extThetaMoment k l l' -
            (betaMatrix L m m' : ℝ) * thetaMatrix L k l l'| := abs_mul _ _
        _ ≤ |C m l * C m' l'| * 2 ^ 59 := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    nlinarith
  have hsq : ∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
      2 ^ 59 * (|C m l| * |C m' l'|) =
        2 ^ 59 * (∑ m ∈ range 301, ∑ l ∈ range 150, |C m l|) ^ 2 := by
    have h4 : ∀ f : ℕ → ℕ → ℝ, (∑ m ∈ range 301, ∑ l ∈ range 150, f m l) ^ 2 =
        ∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
          f m l * f m' l' := fun f ↦ by
      rw [sq, sum_mul]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [sum_mul]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun m' _ ↦ by rw [mul_sum]
    rw [h4, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun m' _ ↦ by rw [mul_sum]
  calc ∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
        C m l * C m' l' * (extBetaMoment m m' * extThetaMoment k l l')
      ≤ ∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
        (C m l * C m' l' * ((betaMatrix L m m' : ℝ) * thetaMatrix L k l l') +
          2 ^ 59 * (|C m l| * |C m' l'|)) :=
        sum_le_sum fun m hm ↦ sum_le_sum fun l hl ↦ sum_le_sum fun m' hm' ↦
          sum_le_sum fun l' hl' ↦ hterm m hm l hl m' hm' l' hl'
    _ = (∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
          C m l * C m' l' * ((betaMatrix L m m' : ℝ) * thetaMatrix L k l l')) +
        2 ^ 59 * (∑ m ∈ range 301, ∑ l ∈ range 150, |C m l|) ^ 2 := by
        rw [← hsq]
        simp only [← sum_add_distrib]

/-! ### The form of a stored table -/

/-- **One frame component of the energy form of a stored table**, for every layout with
`0 < coefWidth`, any rows, every field `c` and component `k`, and checked literals within one
unit of the moments: the quadratic form of the real coefficients with the exact moments is at
most `(tableExtValue + 2 ^ 59 tableCoefAbsNat²) / 2 ^ (2 · grid + 114)`. -/
theorem tableExterior_form_le_component (L : ExteriorLiterals) (hL : L.check = true)
    (hJ : ∀ n < 601, |(L.jHat n : ℝ) - 2 ^ 56 * ballMoment n| ≤ 1)
    (hμ : ∀ e < 301, |(L.muHat e : ℝ) - 2 ^ 56 * quarterSinMoment e| ≤ 1)
    (T : TableLayout) (hw : 0 < T.coefWidth) (narrow : Fin 3 → ℕ → ℕ) (c : ℕ) (k : Fin 3) :
    ∑ m, ∑ l, ∑ m', ∑ l',
        tableCoeffs T narrow c k m l * tableCoeffs T narrow c k m' l' *
          ((∫ β in ballAngle..(π / 2), cos (2 * m * β) * cos (2 * m' * β)) *
            ∫ θ in (0 : ℝ)..(π / 2), thetaMode k l θ * thetaMode k l' θ * sin θ) ≤
      ((tableExtValue L T narrow c k : ℝ) +
        2 ^ 59 * (tableCoefAbsNat T (narrow k) c : ℝ) ^ 2) / 2 ^ (2 * T.grid + 114) := by
  set C : ℕ → ℕ → ℝ := fun m l ↦
    ((signedSlot T.coefWidth (150 * c + l) (narrow k m) : ℤ) : ℝ)
  -- the rounded quadratic form is the program value
  have hprog : (tableExtValue L T narrow c k : ℝ) = ∑ m ∈ range 301, ∑ l ∈ range 150,
      ∑ m' ∈ range 301, ∑ l' ∈ range 150,
        C m l * C m' l' * ((betaMatrix L m m' : ℝ) * thetaMatrix L k l l') := by
    rw [tableExtValue_eq L hL T hw narrow c k]
    push_cast
    simp only [sum_mul, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [sum_congr rfl fun l' _ ↦ Finset.sum_comm (s := range 301) (t := range 150),
      Finset.sum_comm (s := range 150) (t := range 150)]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm (s := range 150) (t := range 301)]
    refine sum_congr rfl fun m' _ ↦ sum_congr rfl fun l' _ ↦ ?_
    simp only [C]
    ring
  -- the exact form
  have hexact : ∑ m, ∑ l, ∑ m', ∑ l',
      tableCoeffs T narrow c k m l * tableCoeffs T narrow c k m' l' *
        ((∫ β in ballAngle..(π / 2), cos (2 * m * β) * cos (2 * m' * β)) *
          ∫ θ in (0 : ℝ)..(π / 2), thetaMode k l θ * thetaMode k l' θ * sin θ) =
      (∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
        C m l * C m' l' * (extBetaMoment m m' * extThetaMoment k l l')) /
          2 ^ (2 * T.grid + 114) := by
    simp only [Finset.sum_range, sum_div]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun m' _ ↦
      sum_congr rfl fun l' _ ↦ ?_
    simp only [tableCoeffs, C, extBetaMoment, extThetaMoment]
    ring
  -- the sum of the absolute values
  have hS : (tableCoefAbsNat T (narrow k) c : ℝ) =
      ∑ m ∈ range 301, ∑ l ∈ range 150, |C m l| := by
    rw [tableCoefAbsNat_eq]
    simp only [C]
    push_cast
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hexact, div_le_div_iff_of_pos_right (by positivity), hprog, hS]
  exact sum_mul_extMoments_le L hL hJ hμ k C

/-- **The energy form of a stored table is at most the exterior program, for every layout.**
For checked literals within one unit of the moments, a layout with `0 < coefWidth`, any rows and
a field `c`: the quadratic form of the real coefficients of the field with the moments
`∫_{β₁}^{π/2} cos 2mβ cos 2m'β` and `∫₀^{π/2} Θ_{k,l} Θ_{k,l'} sin θ` is at most
`∑_k (tableExtValue + 2 ^ 59 tableCoefAbsNat²) / 2 ^ (2 · grid + 114)`. With the factor of the
energy outside the ball this turns the integers that the kernel computes into a bound of the
part of (4.77) outside the ball. -/
theorem tableExterior_form_le (L : ExteriorLiterals) (hL : L.check = true)
    (hJ : ∀ n < 601, |(L.jHat n : ℝ) - 2 ^ 56 * ballMoment n| ≤ 1)
    (hμ : ∀ e < 301, |(L.muHat e : ℝ) - 2 ^ 56 * quarterSinMoment e| ≤ 1)
    (T : TableLayout) (hw : 0 < T.coefWidth) (narrow : Fin 3 → ℕ → ℕ) (c : ℕ) :
    ∑ k, ∑ m, ∑ l, ∑ m', ∑ l',
        tableCoeffs T narrow c k m l * tableCoeffs T narrow c k m' l' *
          ((∫ β in ballAngle..(π / 2), cos (2 * m * β) * cos (2 * m' * β)) *
            ∫ θ in (0 : ℝ)..(π / 2), thetaMode k l θ * thetaMode k l' θ * sin θ) ≤
      ∑ k, ((tableExtValue L T narrow c k : ℝ) +
        2 ^ 59 * (tableCoefAbsNat T (narrow k) c : ℝ) ^ 2) / 2 ^ (2 * T.grid + 114) :=
  sum_le_sum fun k _ ↦ tableExterior_form_le_component L hL hJ hμ T hw narrow c k

/-! ### Level 8's statement is the case of its layout -/

/-- Level 8's `integral_integral_exterior_le` is `tableExterior_form_le_component` at its layout
and its rows. -/
example : type_of% @integral_integral_exterior_le := by
  intro L hL hJ hμ j
  rw [integral_integral_sum_sq_intermediateTable]
  refine sum_le_sum fun k _ ↦ ?_
  have hS : (coeffAbsSum j k : ℝ) =
      (tableCoefAbsNat ⟨19, 25, 30⟩ (intermediateTableRow k) j : ℝ) :=
    congrArg (Nat.cast : ℕ → ℝ) (tableCoefAbsNat_eq ⟨19, 25, 30⟩ (intermediateTableRow k) j).symm
  rw [hS]
  exact tableExterior_form_le_component L hL hJ hμ ⟨19, 25, 30⟩ (by decide)
    intermediateTableRow j k

end NavierStokes.Nonuniqueness.Exact.InverseResidual
