/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.EigenBridge
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.EigenSizes
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowBound
public import NavierStokes.Nonuniqueness.Exact.Transport.RowParts
public import NavierStokes.Nonuniqueness.Exact.Transport.RowCheckSpec
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two parts of the November eigenfunction at a checked row, with closed numbers

## Motivation

The bound of a row of the fields `F_j` of (4.57) of arXiv:2509.25116v3 (p. 40) needs, for the
raw eigenfunction, the transported values of its columns `l ≥ 1` and of its column `0` against
the cosine series of the parts of the row program, and bounds of these series. Which numbers do
a passed check of the row and the kernel checks of the stored rows give?

## The idea

A passed check `forcingRowCheckAt a S = true` contains the guards of the six first stages and
of the nine parts of the program of the later columns. With the sizes of the stored rows
(`ExactCert/ForcingGram/EigenSizes.lean`) and the sum `1` of the conversion coefficients of
each of the 150 odd modes (a kernel check of the stored conversion rows), every term of the
error `oddPartError` of the bridge of the odd class is a number: the error is at most `10⁻⁹`
(it is about `8.1 · 10⁻¹¹`). For column `0` the error of its bridge is at most `10⁻⁹` too (it
is about `1.4 · 10⁻¹⁷`), and the series of its parts are at most `2`.

One fact is not proved here: that the stored rows are within `2⁻¹⁰⁰` of the raw eigenfunction
(`EigenRowsNear`). It is a hypothesis of the two bridges and of nothing else, and it is the
theorem `eigenRowsNear` (`EigenNear.lean`).

## Main results

* `LaurentKernel.stageOne_guard_of_stageGuards` (all programs): the six stage guards.
* `abs_laurentCos_firstPartVals_le`, `abs_six_le_of_firstPartVals_le` (all windows `T ≥ 1`): the
  series of a part of a field with one angular mode from a bound of its entries.
* `sum_abs_angularConversion_le_one` (one example, 150 odd modes): the absolute conversion
  coefficients of a mode add up to at most `1`.
* `EigenRowsNear`: the statement about the stored rows; `eigenRowsNear` (`EigenNear.lean`)
  proves it.
* `forcingRowCheckAt_eigenGuards` (one example): the guards of the program of the later columns
  from a passed check.
* `abs_forcingLaterValue_sub_partVec_le`, `abs_forcingFirstValue_sub_partVec_le` (one example,
  conditional on `EigenRowsNear`): the two bridges with the error `10⁻⁹`, at every `θ`.
* `abs_forcingFirstVals_le_two_pow`, `abs_laurentCos_forcingFirstVals_le` (one example): the
  bounds of the entries and of the series of the parts of column `0`.

## Relations

`abs_forcingLaterValue_sub_cosPart_le` (`ExactCert/ForcingGram/EigenBridge.lean`);
`eigenRowsFit`, `eigen_coeffSumCheck`, the sizes of
column `0` (`ExactCert/ForcingGram/EigenSizes.lean`); `eigenKernel_laterData`
(`Exact/Transport/NovemberOddBridge.lean`); `abs_oddAngularPart_le`, `oddTang`,
`eigenKernel_dataCoeffSum_le` (`Exact/Transport/OddErrorBounds.lean`);
`abs_firstTransportedValue_sub_le`, `abs_forcingFirstVals_le`, `laurentCos_intPair`,
`laurentCos_intSingle` (`Exact/Transport/FirstBridge.lean`); `forcingRowCheck_entries`
(`Exact/Transport/RowCheckSpec.lean`); `partVec_eq_sinFactor_mul`
(`Exact/Transport/RowParts.lean`); `orbitNode_eq` (`ExactCert/ForcingGram/RowBound.lean`);
`oddTables_sound`, `angularConversion_eq_numerator` (`ExactCert/EigenResidual/`). The results
are the hypotheses `hε₀`, `hy₁`, `hy₀`, `hb₀` of the bounds of a row from a passed check
(`ExactCert/ForcingGram/RowFinal.lean`, `Final.lean`); the series of the parts of the later
columns are bounded there (`abs_laurentCos_eigenPart_le`, `eigenSeriesBound`).

## What stays open

`EigenRowsNear` is a hypothesis here. It is the theorem `eigenRowsNear` (`EigenNear.lean`), from
the bounds of the certificate of (4.66) for the stored rows
(`ExactCert/EigenResidual/EigenArrays.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis CAS.Numerics Finset

namespace LaurentKernel

variable {K : LaurentKernel}

/-- **The six stage guards of a node**: a passed `stageGuards` is the guard of each of the six
first-stage vectors. For all programs. -/
theorem stageOne_guard_of_stageGuards {gS a : ℕ} (h : K.stageGuards gS a = true) :
    ∀ A < 3, ∀ βk : Bool,
      signedGuardCheck K.w₁ gS (K.F * K.L) (K.stageOne a A βk) = true := by
  simp only [stageGuards, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩ := h
  intro A hA βk
  interval_cases A <;> cases βk <;> assumption

end LaurentKernel

/-! ### The parts of a field with one angular mode -/

/-- The six numbers of the parts of a field with one angular mode are entries of the parts: a
bound of all entries bounds the six numbers. On every window `T ≥ 1`. -/
theorem abs_six_le_of_firstPartVals_le {T : ℕ} {fh f₁ gh g₁ dfh dg C : ℤ}
    (h : ∀ v i, |firstPartVals T fh f₁ gh g₁ dfh dg v i| ≤ C) :
    |fh| ≤ C ∧ |f₁| ≤ C ∧ |gh| ≤ C ∧ |g₁| ≤ C ∧ |dfh| ≤ C ∧ |dg| ≤ C := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [firstPartVals] using h 0 (T + 1)
  · simpa [firstPartVals] using h 6 T
  · simpa [firstPartVals] using h 7 (T + 1)
  · simpa [firstPartVals] using h 1 T
  · simpa [firstPartVals] using h 3 (T + 1)
  · simpa [firstPartVals] using h 4 T

/-- **The series of a part of a field with one angular mode**: if the six numbers of the parts
are at most `C` in absolute value, the cosine series of every part on the grid `2^-p` is at most
`2 C / 2^p` at every `θ`, on every window `T ≥ 1`. A part has one entry at the centre or one
entry at the two slots next to it. -/
theorem abs_laurentCos_firstPartVals_le {T : ℕ} (hT : 1 ≤ T) (p : ℕ)
    {fh f₁ gh g₁ dfh dg C : ℤ} (hC : 0 ≤ C) (hfh : |fh| ≤ C) (hf : |f₁| ≤ C) (hgh : |gh| ≤ C)
    (hg : |g₁| ≤ C) (hdfh : |dfh| ≤ C) (hdg : |dg| ≤ C) {w : ℕ} (hw : w < 10) (θ : ℝ) :
    |laurentCos T (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg w i : ℝ) / 2 ^ p) θ| ≤
      2 * ((C : ℝ) / 2 ^ p) := by
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  have hCr : (0 : ℝ) ≤ (C : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hC) hp.le
  have h2C : (0 : ℝ) ≤ 2 * ((C : ℝ) / 2 ^ p) := mul_nonneg (by norm_num) hCr
  have hdiv : ∀ x : ℤ, |x| ≤ C → |(x : ℝ) / 2 ^ p| ≤ (C : ℝ) / 2 ^ p := by
    intro x hx
    have hx' : |(x : ℝ)| ≤ (C : ℝ) := by exact_mod_cast hx
    rw [abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right hx' hp.le
  have hsingle : ∀ x : ℤ, |x| ≤ C → |(x : ℝ) / 2 ^ p| ≤ 2 * ((C : ℝ) / 2 ^ p) := by
    intro x hx
    have h1 := hdiv x hx
    linarith
  have hpair : ∀ x : ℤ, |x| ≤ C →
      |2 * ((x : ℝ) / 2 ^ p) * Real.cos θ| ≤ 2 * ((C : ℝ) / 2 ^ p) := by
    intro x hx
    have h1 := hdiv x hx
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |(x : ℝ) / 2 ^ p| * |Real.cos θ| ≤ 2 * ((C : ℝ) / 2 ^ p) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (Real.abs_cos_le_one θ)
            (abs_nonneg _) h2C
      _ = 2 * ((C : ℝ) / 2 ^ p) := mul_one _
  have hzero : ∀ v' : ℕ, (∀ i, firstPartVals T fh f₁ gh g₁ dfh dg v' i = 0) →
      laurentCos T (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg v' i : ℝ) / 2 ^ p) θ = 0 := by
    intro v' h
    simp [laurentCos, h]
  interval_cases w
  · rw [show laurentCos T (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 0 i : ℝ) / 2 ^ p) θ =
        2 * ((fh : ℝ) / 2 ^ p) * Real.cos θ from laurentCos_intPair hT p fh θ]
    exact hpair fh hfh
  · rw [show laurentCos T (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 1 i : ℝ) / 2 ^ p) θ =
        (g₁ : ℝ) / 2 ^ p from laurentCos_intSingle T p g₁ θ]
    exact hsingle g₁ hg
  · rw [hzero 2 (fun _ ↦ rfl), abs_zero]
    exact h2C
  · rw [show laurentCos T (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 3 i : ℝ) / 2 ^ p) θ =
        2 * ((dfh : ℝ) / 2 ^ p) * Real.cos θ from laurentCos_intPair hT p dfh θ]
    exact hpair dfh hdfh
  · rw [show laurentCos T (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 4 i : ℝ) / 2 ^ p) θ =
        (dg : ℝ) / 2 ^ p from laurentCos_intSingle T p dg θ]
    exact hsingle dg hdg
  · rw [hzero 5 (fun _ ↦ rfl), abs_zero]
    exact h2C
  · rw [show laurentCos T (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 6 i : ℝ) / 2 ^ p) θ =
        ((-f₁ : ℤ) : ℝ) / 2 ^ p from laurentCos_intSingle T p (-f₁) θ]
    exact hsingle (-f₁) (by rw [abs_neg]; exact hf)
  · rw [show laurentCos T (fun i ↦ (firstPartVals T fh f₁ gh g₁ dfh dg 7 i : ℝ) / 2 ^ p) θ =
        2 * ((gh : ℝ) / 2 ^ p) * Real.cos θ from laurentCos_intPair hT p gh θ]
    exact hpair gh hgh
  · rw [hzero 8 (fun _ ↦ rfl), abs_zero]
    exact h2C
  · rw [hzero 9 (fun _ ↦ rfl), abs_zero]
    exact h2C

end NavierStokes.Nonuniqueness.FiniteRank.Laurent

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The data array of every transported value is one of the three arrays. -/
theorem factorArray_lt (v : ℕ) : factorArray v < 3 := by
  unfold factorArray
  cases Nat.beq v 9
  · rw [Bool.cond_false]
    exact Nat.mod_lt _ (by norm_num)
  · rw [Bool.cond_true]
    norm_num

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.November

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics CAS.Analysis Finset
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.FiniteRank.Laurent
open NavierStokes.Nonuniqueness.FiniteRank.Laurent.LaurentKernel
open NavierStokes.Nonuniqueness.Exact.EigenResidual
open NavierStokes.SpectralProfile.Eigenpair (angularConversion)

local notation "Kf" => eigenKernel forcingLamLit forcingMomentLit

set_option Elab.async false

/-! ### The conversion coefficients of 150 odd modes -/

-- The bound `2⁶⁰⁰` is above the default threshold of an exponent.
set_option exponentiation.threshold 1000 in
/-- The stored conversion numerators of each of the 150 odd modes add up to at most `2⁶⁰⁰`. -/
theorem oddConv_sum_check :
    natAll 150 (fun l ↦
      Nat.ble (natSum 150 (fun j ↦ slotAbs 840 j (oddConvRows l))) (2 ^ 600)) = true := by
  cega

-- The bound `2⁶⁰⁰` is above the default threshold of an exponent.
set_option exponentiation.threshold 1000 in
/-- **The absolute conversion coefficients of an odd mode add up to at most `1`**, for each of
the 150 modes: the stored numerators are the conversion numerators over `2⁶⁰⁰`
(`oddTables_sound`), and the kernel adds them up. -/
theorem sum_abs_angularConversion_le_one (l : Fin 150) :
    ∑ j : Fin 150, |(angularConversion 150 l j : ℝ)| ≤ 1 := by
  have h := Nat.le_of_ble_eq_true (natAll_spec oddConv_sum_check l.isLt)
  have hC : ((natSum 150 (fun j ↦ slotAbs 840 j (oddConvRows l)) : ℕ) : ℝ) ≤
      ((2 ^ 600 : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [natSum_eq_sum, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hC
  have hslot : ∀ j : Fin 150, |(angularConversion 150 l j : ℝ)| =
      ((slotAbs 840 j (oddConvRows l) : ℕ) : ℝ) / 2 ^ (4 * 150) := by
    intro j
    have h1 : signedSlot 840 j (oddConvRows l) = ((oddConversionNumerator 150 l j : ℕ) : ℤ) :=
      oddTables_sound.conv_slot l l.isLt j j.isLt
    have h2 := cast_slotAbs 840 j (oddConvRows l)
    rw [h1, abs_of_nonneg (Int.natCast_nonneg _)] at h2
    have h3 : slotAbs 840 j (oddConvRows l) = oddConversionNumerator 150 l j := by
      exact_mod_cast h2
    rw [angularConversion_eq_numerator, h3, abs_of_nonneg (by positivity)]
  calc ∑ j : Fin 150, |(angularConversion 150 l j : ℝ)| =
        (∑ j : Fin 150, ((slotAbs 840 j (oddConvRows l) : ℕ) : ℝ)) / 2 ^ (4 * 150) := by
        rw [sum_div]
        exact sum_congr rfl fun j _ ↦ hslot j
    _ = (∑ j ∈ range 150, ((slotAbs 840 j (oddConvRows l) : ℕ) : ℝ)) / 2 ^ (4 * 150) := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((slotAbs 840 j (oddConvRows l) : ℕ) : ℝ)) 150]
    _ ≤ 2 ^ 600 / 2 ^ (4 * 150) := div_le_div_of_nonneg_right hC (by positivity)
    _ = 1 := by norm_num

/-! ### The statement about the stored rows -/

/-- **The stored rows of the November eigenfunction are within `2⁻¹⁰⁰` of the raw
eigenfunction**: the numerators of `eigenRad`, `eigenPol`, `eigenSw` over `2¹²⁰` against the
radial array, the overwritten polar array (both without their first column) and the swirl
array, and the numbers of `eigenA0`, `eigenB0` against column `0` of the radial and of the
overwritten polar array. This statement is the one hypothesis of the two bridges of this
module, which does not prove it; `eigenRowsNear` (`EigenNear.lean`) does. -/
def EigenRowsNear : Prop :=
  (∀ (m : Fin 300) (l : Fin 150),
      |rawEigenfunction.laterRadial m l - (signedSlot 224 l (eigenRad m) : ℝ) / 2 ^ 120| ≤
        1 / 2 ^ 100) ∧
    (∀ (m : Fin (300 + 1)) (l : Fin 150),
      |rawEigenfunction.laterPolar m l - (signedSlot 224 l (eigenPol m) : ℝ) / 2 ^ 120| ≤
        1 / 2 ^ 100) ∧
    (∀ (m : Fin 300) (l : Fin 150),
      |rawEigenfunction.swirl m l - (signedSlot 224 l (eigenSw m) : ℝ) / 2 ^ 120| ≤
        1 / 2 ^ 100) ∧
    (∀ m : Fin 300,
      |rawEigenfunction.radial m ⟨0, by norm_num⟩ - firstData eigenA0 m| ≤ 1 / 2 ^ 100) ∧
    ∀ m : Fin (300 + 1),
      |rawEigenfunction.overwrittenPolar m ⟨0, by norm_num⟩ - firstData eigenB0 m| ≤
        1 / 2 ^ 100

/-! ### The guards of a passed check -/

/-- **The guards of the program of the later columns from a passed check** of the row of the
node `a`: the six first stages pass the guard `eigenStageGuard`, and the nine parts pass the
guards `eigenGuard`. -/
theorem forcingRowCheckAt_eigenGuards {a S : ℕ} (h : forcingRowCheckAt a S = true) :
    (∀ A < 3, ∀ βk : Bool,
        signedGuardCheck (Kf).w₁ eigenStageGuard ((Kf).F * (Kf).L) ((Kf).stageOne a A βk) =
          true) ∧
      (Kf).partGuards eigenGuard a 0 = true := by
  have h' : forcingRowCheck forcingKernel (eigenKernel forcingLamLit forcingMomentLit)
      forcingLayout forcingGuard eigenGuard forcingStageGuard eigenStageGuard (forcingFirst a)
      (zMoment (eigenKernel forcingLamLit forcingMomentLit).Wp
        (eigenKernel forcingLamLit forcingMomentLit).qp
        (eigenKernel forcingLamLit forcingMomentLit).c0
        (eigenKernel forcingLamLit forcingMomentLit).moment)
      (sinW 1212 trigTableLiteral1212 a) (cosW 1212 trigTableLiteral1212 a) a S = true := h
  obtain ⟨-, -, hst, hgv, -, -, -⟩ := forcingRowCheck_entries h'
  exact ⟨stageOne_guard_of_stageGuards hst, hgv⟩

/-! ### The numbers of the error of the later columns -/

/-- The bounds of the angular parts of 150 odd modes are not negative. -/
theorem oddTang_nonneg (κ : ℕ) : 0 ≤ oddTang 150 1 κ := by
  unfold oddTang
  split <;> norm_num

/-- The bounds of the angular parts of 150 odd modes are at most `300² = 90000`. -/
theorem oddTang_le (κ : ℕ) : oddTang 150 1 κ ≤ 90000 := by
  unfold oddTang
  split <;> norm_num

/-- The sum of the weights of the `β` parts of the rows of a program with 300 radial modes is
at most `301 · 602`. -/
theorem betaWeightSum_forcing_le (arr : ℕ) (βk : Bool) : betaWeightSum 300 arr βk ≤ 181202 := by
  have hw : ∀ m : ℕ, m ≤ 300 → betaWeight βk m ≤ 602 := by
    intro m hm
    have hm' : (m : ℝ) ≤ 300 := by exact_mod_cast hm
    cases βk
    · rw [betaWeight, Bool.cond_false]
      norm_num
    · rw [betaWeight, Bool.cond_true]
      linarith
  have hsum : ∀ n : ℕ, n ≤ 301 → ∑ m : Fin n, betaWeight βk m ≤ 181202 := by
    intro n hn
    have hn' : (n : ℝ) ≤ 301 := by exact_mod_cast hn
    calc ∑ m : Fin n, betaWeight βk m ≤ ∑ _m : Fin n, (602 : ℝ) :=
          sum_le_sum fun m _ ↦ hw m (by have := m.isLt; omega)
      _ = n * 602 := by rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 181202 := by linarith
  unfold betaWeightSum
  cases Nat.beq arr 1
  · rw [Bool.cond_false]
    exact hsum 300 (by norm_num)
  · rw [Bool.cond_true]
    exact hsum (300 + 1) (by norm_num)

/-- The weighted sums of the data of the program of the later columns are at most `16`. -/
theorem forcingDataCoeffSum_le {arr : ℕ} (harr : arr < 3) (βk : Bool) :
    (Kf).dataCoeffSum 0 150 arr βk ≤ 16 :=
  (eigenKernel_dataCoeffSum_le forcingLamLit forcingMomentLit eigenRowsFit eigen_coeffSumCheck
    harr βk).trans (le_of_eq (by norm_num))

-- The grids `2⁻²⁶⁹` and `2⁻²⁶⁸` of the error are above the default threshold of an exponent.
set_option exponentiation.threshold 1000 in
/-- **The error of the bridge of the later columns is at most `10⁻⁹`**, for the distance
`2⁻¹⁰⁰` of the field to the data, the bounds `oddTang 150 1` of the angular parts, the stage
guard `eigenStageGuard` and the bound `2⁶⁸` of the coefficient rows. It is about
`8.1 · 10⁻¹¹`: the rounding of the first stage by `2¹⁴¹` gives `601 · 150 · 2⁻⁵⁰`. -/
theorem oddPartError_forcing_le (v : ℕ) :
    oddPartError Kf (oddTang 150 1) 0 150 56 56 (2 ^ 68)
        ((slotBias eigenStageGuard : ℕ) : ℝ) (1 / 2 ^ 100) v ≤ ((1 / 10 ^ 9 : ℚ) : ℝ) := by
  have hT0 : 0 ≤ oddTang 150 1 (factorAngular v) := oddTang_nonneg _
  have hT : oddTang 150 1 (factorAngular v) ≤ 90000 := oddTang_le _
  have hW : betaWeightSum (Kf).M (factorArray v) (factorBeta v) ≤ 181202 :=
    betaWeightSum_forcing_le _ _
  have hC : (Kf).dataCoeffSum 0 150 (factorArray v) (factorBeta v) ≤ 16 :=
    forcingDataCoeffSum_le (factorArray_lt v) _
  have hL : ((Kf).L : ℝ) = 150 := by rw [show (Kf).L = 150 from rfl, Nat.cast_ofNat]
  have hTT : ((Kf).T : ℝ) = 300 := by rw [show (Kf).T = 300 from rfl, Nat.cast_ofNat]
  have hr : (Kf).r₁ = 141 := rfl
  have hS' : slotBias eigenStageGuard = 2 ^ 219 := slotBias_succ 219
  have hS : ((slotBias eigenStageGuard : ℕ) : ℝ) = 2 ^ 219 := by
    rw [hS', Nat.cast_pow, Nat.cast_ofNat]
  have h1 : (1 : ℝ) / 2 ^ 100 * betaWeightSum (Kf).M (factorArray v) (factorBeta v) *
      (150 * oddTang 150 1 (factorAngular v)) ≤ 1 / 2 ^ 100 * 181202 * (150 * 90000) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hW (by positivity))
      (mul_le_mul_of_nonneg_left hT (by norm_num)) (mul_nonneg (by norm_num) hT0)
      (by positivity)
  have h2 : (Kf).dataCoeffSum 0 150 (factorArray v) (factorBeta v) *
      (1 / 2 ^ 62 * oddTang 150 1 (factorAngular v)) ≤ 16 * (1 / 2 ^ 62 * 90000) :=
    mul_le_mul hC (mul_le_mul_of_nonneg_left hT (by positivity))
      (mul_nonneg (by positivity) hT0) (by norm_num)
  unfold oddPartError
  rw [hL, hTT, hr, hS]
  refine (add_le_add h1 (add_le_add h2 le_rfl)).trans ?_
  norm_num

/-! ### The later columns -/

/-- **The transported values of the later columns of the raw eigenfunction against the parts of
the row program, at a checked row.** If the stored rows are near the raw eigenfunction
(`EigenRowsNear`) and the check of the row `j` passes, then at every `θ` each of the ten
transported values of the tables of the columns `l ≥ 1` at the node `j + 1` is within `10⁻⁹` of
the value of the cosine series of the parts of `eigenKernel` on the grid `2⁻⁵⁶`. -/
theorem abs_forcingLaterValue_sub_partVec_le (hnear : EigenRowsNear) {j S : ℕ}
    (h : forcingRowCheckAt (j + 1) S = true) (θ : ℝ) (v : Fin 10) :
    |tableTransportedValues rawEigenfunction.laterVelocityTrig (orbitNode 1211 j) θ v -
        partVec (Real.sin θ)
          (fun w ↦ laurentCos 300
            (fun q ↦ ((Kf).cosPartVal (j + 1) w 0 q : ℝ) / 2 ^ 56) θ) v| ≤
      ((1 / 10 ^ 9 : ℚ) : ℝ) := by
  have hB : (Kf).LaterData rawEigenfunction 0 150 (1 / 2 ^ 100) :=
    eigenKernel_laterData forcingLamLit forcingMomentLit eigenRowsFit (by positivity) hnear.1
      hnear.2.1 hnear.2.2.1
  have hTa : ∀ κ < 7, ∀ (l : Fin (Kf).L) (θ' : ℝ),
      |oddAngularPart (Kf).L κ (trigModes θ') l| ≤ oddTang 150 1 κ :=
    fun κ hκ l θ' ↦ abs_oddAngularPart_le l θ' (sum_abs_angularConversion_le_one l) hκ
  have hb := abs_forcingLaterValue_sub_cosPart_le eigenRowsFit hB
    (forcingRowCheckAt_eigenGuards h).1 hTa v θ
  have hpv := partVec_eq_sinFactor_mul θ
    (a := fun w ↦ laurentCos 300 (fun q ↦ ((Kf).cosPartVal (j + 1) w 0 q : ℝ) / 2 ^ 56) θ)
    rfl v
  rw [hpv, orbitNode_eq]
  exact hb.trans (oddPartError_forcing_le v)

/-! ### Column 0 -/

/-- **The entries of the parts of column `0` are at most `2⁵⁵`**, at every node of the mesh
`1212`: `abs_forcingFirstVals_le` with the sizes and the norms of the stored rows. -/
theorem abs_forcingFirstVals_le_two_pow (a v i : ℕ) : |forcingFirstVals a v i| ≤ 2 ^ 55 :=
  abs_forcingFirstVals_le eigenA0_firstRows eigenB0_firstRows sum_abs_firstData_eigenA0_le
    sum_abs_firstData_eigenA0_mul_le sum_abs_firstData_eigenB0_le
    sum_abs_firstData_eigenB0_mul_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    a v i

/-- **The series of the parts of column `0` are at most `2`** (they are at most `1`), at every
node of the mesh `1212` and every `θ`. -/
theorem abs_laurentCos_forcingFirstVals_le (a : ℕ) {w : ℕ} (hw : w < 10) (θ : ℝ) :
    |laurentCos 300 (fun q ↦ (forcingFirstVals a w q : ℝ) / 2 ^ 56) θ| ≤ 2 := by
  have hent : ∀ v i, |forcingFirstVals a v i| ≤ 2 ^ 55 :=
    fun v i ↦ abs_forcingFirstVals_le_two_pow a v i
  unfold forcingFirstVals firstValsOf at hent ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := abs_six_le_of_firstPartVals_le hent
  have hb := abs_laurentCos_firstPartVals_le (T := 300) (by norm_num) 56 (by norm_num) h1 h2 h3
    h4 h5 h6 hw θ
  refine hb.trans ?_
  norm_num

/-- The error of the bridge of column `0` is at most `10⁻⁹`, for the distance `2⁻¹⁰⁰` of the
field to the data and the norms `2⁻⁹`, `2⁻⁵`, `2⁻⁷`, `2⁻²` of the stored rows. It is about
`1.4 · 10⁻¹⁷`. -/
theorem firstErrorOf_forcing_le (v : ℕ) :
    firstErrorOf (1 / 2 ^ 100) (1 / 2 ^ 9) (1 / 2 ^ 5) (1 / 2 ^ 7) (1 / 2 ^ 2) v ≤
      ((1 / 10 ^ 9 : ℚ) : ℝ) := by
  have s0 : ∀ n : ℕ, ∑ _m ∈ range n, (1 : ℝ) = n := fun n ↦ by
    rw [sum_const, card_range, nsmul_eq_mul, mul_one]
  have s1 : ∀ n : ℕ, ∑ m ∈ range n, ((2 * m + 1 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  unfold firstErrorOf
  rw [s0, s0, s1, s1]
  unfold firstPartErrorOf
  split <;> norm_num

/-- **The transported values of column `0` of the raw eigenfunction against the parts of the row
program.** If the stored rows are near the raw eigenfunction (`EigenRowsNear`), then at every
row `j` and every `θ` each of the ten transported values of the tables of column `0` at the node
`j + 1` is within `10⁻⁹` of the value of the cosine series of the parts `forcingFirstVals` on
the grid `2⁻⁵⁶`. -/
theorem abs_forcingFirstValue_sub_partVec_le (hnear : EigenRowsNear) (j : ℕ) (θ : ℝ)
    (v : Fin 10) :
    |tableTransportedValues rawEigenfunction.firstColumn.velocityTrig (orbitNode 1211 j) θ v -
        partVec (Real.sin θ)
          (fun w ↦ laurentCos 300 (fun q ↦ (forcingFirstVals (j + 1) w q : ℝ) / 2 ^ 56) θ)
          v| ≤
      ((1 / 10 ^ 9 : ℚ) : ℝ) := by
  have hb := abs_firstTransportedValue_sub_le eigenA0_firstRows eigenB0_firstRows
    hnear.2.2.2.1 hnear.2.2.2.2 sum_abs_firstData_eigenA0_le sum_abs_firstData_eigenA0_mul_le
    sum_abs_firstData_eigenB0_le sum_abs_firstData_eigenB0_mul_le (j + 1) v θ
  have hpv := partVec_eq_sinFactor_mul θ
    (a := fun w ↦ laurentCos 300 (fun q ↦ (forcingFirstVals (j + 1) w q : ℝ) / 2 ^ 56) θ)
    rfl v
  rw [hpv, orbitNode_eq, Nat.cast_ofNat]
  exact hb.trans (firstErrorOf_forcing_le v)

end NavierStokes.Nonuniqueness.Exact.November
