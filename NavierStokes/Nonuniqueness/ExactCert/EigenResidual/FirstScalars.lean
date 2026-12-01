/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.ExactVars
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.BetaBounds
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.ModeFormBounds
public import CAS.Numerics.PackedRowSums

/-!
# The ten numbers of column 0: the program against the exact values

## Motivation

The node formula of the certificate of (4.66) of arXiv:2509.25116v3 has ten variables, `40` to
`49`, that belong to column 0 of the stored eigenfunction: `f`, `f'`, `f''`, `g`, `g'`, `g''`,
the two origin quotients and the two quotients by `cos β`. The program forms each of them at a
row `β_j` as one first stage on rows of one slot (`firstScalar`). How far is each program value
from the exact variable of `eigenExactVars`, and how large is it?

## The idea

A first stage is `∑_m (coefficient_m - bias) · (row_m - bias)`, exactly, if nothing overflows
(`CAS.Numerics.signedSlot_packedRowCombination`). Each coefficient decodes to `2^62` times a
form of the stored modes (`betaCoefCosO_sub` to `betaCoefDCO_sub`), so the scaled program value
is `∑_m ã_m μ_m`: the numbers `ã_m` of the rows times the stored forms `μ_m`.

The exact variable is `∑_m a_m φ_m(β)`. Each exact function `φ_m` is the same form at the
exact modes `trigModes β`: this is clear for `cos ((2m+1)β)` and its two derivatives, it is
proved here for the origin quotient (`originQuotientMode_eq_divSinOfCosModes`, a change of the
index of a sum), and for the quotient by `cos β` it is the staged
`TrigPoly2.oddCosineQuotient_eq_divCosModes`. Each form is a sum of modes with fixed weights,
so two families of modes within `r` of each other give values within `w_m r`, with the weight
`w_m` equal to `1`, `2m+1`, `(2m+1)²`, `2 (M+2)` or `2m+1` (staged, `ModeFormBounds.lean`).
With the zero family this bounds the exact function by `w_m`.

So `|∑ a_m φ_m - ∑ ã_m μ_m| ≤ ε_d ∑ w_m + ε ∑ |ã_m| w_m`, where `ε_d` bounds `|a_m - ã_m|` and
`ε` the error of a stored mode, and `|∑ ã_m μ_m| ≤ (1 + ε) ∑ |ã_m| w_m`. The sums
`∑ |ã_m| w_m` are numbers of the stored rows and enter as hypotheses, like the norms `ν` of the
certificate of (4.65).

## Main results

* `abs_sum_fin_mul_sub_sum_range_mul_le` (all real sequences): two sums of products with
  nearby factors.
* `cosMode_eq_trigModes`, `cosModeDeriv_eq_derivModes`, `cosModeDeriv2_eq_derivModes`,
  `originQuotientMode_eq_divSinOfCosModes` (scope: all `m`, `M`, `β`): four of the five
  functions of `β` of column 0 are the stored forms at the exact modes.
* `FirstRows`, `firstData`, `firstStageValue`, `firstStageValue_eq_sum` (all rows that fit,
  all coefficients that decode): the scaled value of a first stage on rows of one slot.
* `abs_firstColumnSum_sub_firstStageValue_le` (all arrays, all forms with a weight): the
  general comparison.
* `abs_firstColumnSum_sub_firstScalars_le` (all arrays with at most `M + 1` rows, `M < 2^14`,
  every mesh, literal and node, every `β` whose stored modes are within `ε`): the five numbers
  of one family of rows.
* `abs_eigenExactVars_firstRadial_sub_le`, `abs_eigenExactVars_firstPolar_sub_le` (all stored
  odd fields with `L > 0`, all profiles): the variables `40, 41, 42, 46, 48` and
  `43, 44, 45, 47, 49` against `firstScalarValue`, with the error and the size of each.
* `scaledVars_eigenProgramVars_first` (all tables and rows, `i < 10`): `firstScalarValue` is
  the scaled variable `i + 40` of `eigenProgramVars`.
* `firstPick`, `firstScalar_eq_firstPick`, `firstScalarValue_radial`, `firstScalarValue_polar`
  (all rows and coefficients): the ten program values are the scaled first stages. The kernel
  does not compare `firstScalar` at a given index with its stage in reasonable time (measured:
  186 and 259 seconds, then a failure by deep recursion), so the selection is stated on ten
  arbitrary numbers first.

## Relations

This is the twin, for column 0, of
`Residual.ThetaTables.Sound.abs_exactNodeVars_sub_chainNodeVars_le`
(`ExactCert/Residual/Chain.lean`). The results have the form of the hypotheses `hX` and `he` of
`EigenResidual.abs_comboFormula_sub_le` at the indices `40` to `49`. The program is
`firstScalar` and `eigenProgramVars` (`EigenResidual.Program`), the exact variables are
`eigenExactVars` with `firstColumnSum`, `originQuotientMode` (`EigenResidual.ExactVars`),
`FiniteRank.cosMode`, `cosModeDeriv`, `Determinant.cosModeDeriv2` and
`CAS.Analysis.oddCosineQuotient`. The decodings are `betaCoefCosO_sub`, `betaCoefDSinNegO_sub`,
`betaCoefDDCosNegO_sub`, `betaCoefQO_sub`, `betaCoefDCO_sub`, and the sizes of the coefficients
`natAbs_betaCoefCosO_sub_le` to `natAbs_betaCoefDCO_sub_le` (`EigenResidual.BetaBounds`). The
closed forms of the stored forms are the staged `TrigPoly2.divCosModes_odd` and
`TrigPoly2.divSinOfCosModes_odd`, and the changes of the forms with the modes are the staged
`TrigPoly2.abs_derivModes_zero_sub_le` to `TrigPoly2.abs_divSinOfCosModes_odd_sub_le`
(`Upstream/PDEAtlas/.../ModeFormBounds.lean`). The hypothesis `hmodes` on the stored modes, at
`β = j π / (2N)` with `ε = 2^-62`, is level 8's `SpectralProfile.abs_betaModesOf_sub_le` for a
stored table that is `trigTable N 62`.

## What stays open

* The hypothesis on the polar rows, `|B.overwrittenPolar m 0 - firstData b0Row m| ≤ ε_d`, is
  not derived here. `abs_overwrittenPolar_zero_sub_firstData_le`
  (`EigenResidual.FirstPolarData`) derives it from the same bound for the radial rows, for
  polar rows that are the rounded stencils of the radial rows (`firstPolarRoundRowOf`).
* For the stored November rows, `FirstRows` holds (`eigenA0_firstRows`, `eigenB0_firstRows`
  in `EigenResidual.FirstRowsCheck`) and the three norms of each family are bounded
  (`eigenA0_norms`, `eigenB0_norms` in `EigenResidual.FirstNorms`). The distance `ε_d` of
  column 0 of the stored eigenpair from the rows is in `EigenResidual.EigenArrays`.
* `EigenResidual.NodeVars` puts the ten bounds together with those of the other 43 variables.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.SpectralProfile NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.FiniteRank (cosMode cosModeDeriv)
open NavierStokes.Nonuniqueness.Determinant (cosModeDeriv2)
open CAS.Analysis (oddCosineQuotient)


/-! ### Two sums of products -/

/-- **Two sums of products with nearby factors.** Let `a_m` be within `ε_d` of `a'_m`, and let
`φ_m` be at most `w_m` in absolute value and within `w_m ε` of `μ_m`, for the `n` indices. Then
`∑ a_m φ_m` and `∑ a'_m μ_m` differ by at most `ν_Δ + ν ε`, and the second sum is at most
`ν (1 + ε)`, for every `ν ≥ ∑ |a'_m| w_m` and `ν_Δ ≥ ε_d ∑ w_m`. -/
theorem abs_sum_fin_mul_sub_sum_range_mul_le {n : ℕ} (a : Fin n → ℝ) (a' φ μ : ℕ → ℝ)
    {w : ℕ → ℝ} {ε εd ν νΔ : ℝ} (hφ : ∀ m < n, |φ m| ≤ w m)
    (hμ : ∀ m < n, |φ m - μ m| ≤ w m * ε)
    (ha : ∀ m : Fin n, |a m - a' m| ≤ εd) (hν : ∑ m ∈ range n, |a' m| * w m ≤ ν)
    (hΔ : εd * ∑ m ∈ range n, w m ≤ νΔ) (hε : 0 ≤ ε) :
    |∑ m : Fin n, a m * φ m - ∑ m ∈ range n, a' m * μ m| ≤ νΔ + ν * ε ∧
      |∑ m ∈ range n, a' m * μ m| ≤ ν * (1 + ε) := by
  have hμ' : ∀ m < n, |μ m| ≤ w m * (1 + ε) := fun m hm ↦ by
    have h1 := abs_sub_abs_le_abs_sub (μ m) (φ m)
    have h2 := hφ m hm
    have h3 := hμ m hm
    rw [abs_sub_comm] at h3
    linarith
  have hsum : ∑ m ∈ range n, |a' m * μ m| ≤ ν * (1 + ε) :=
    calc ∑ m ∈ range n, |a' m * μ m| ≤ ∑ m ∈ range n, |a' m| * w m * (1 + ε) :=
          sum_le_sum fun m hm ↦ by
            rw [abs_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hμ' m (mem_range.mp hm)) (abs_nonneg _)
      _ = (∑ m ∈ range n, |a' m| * w m) * (1 + ε) := (sum_mul _ _ _).symm
      _ ≤ ν * (1 + ε) := mul_le_mul_of_nonneg_right hν (by linarith)
  refine ⟨?_, (abs_sum_le_sum_abs _ _).trans hsum⟩
  have hterm : ∀ m : Fin n, |a m * φ m - a' m * μ m| ≤ εd * w m + |a' m| * w m * ε :=
    fun m ↦ by
      have e : a m * φ m - a' m * μ m = (a m - a' m) * φ m + a' m * (φ m - μ m) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, mul_assoc]
      exact add_le_add
        (mul_le_mul (ha m) (hφ m m.isLt) (abs_nonneg _) ((abs_nonneg _).trans (ha m)))
        (mul_le_mul_of_nonneg_left (hμ m m.isLt) (abs_nonneg _))
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ a' m * μ m) n, ← sum_sub_distrib]
  calc |∑ m : Fin n, (a m * φ m - a' m * μ m)|
      ≤ ∑ m : Fin n, |a m * φ m - a' m * μ m| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin n, (εd * w m + |a' m| * w m * ε) := sum_le_sum fun m _ ↦ hterm m
    _ = εd * ∑ m ∈ range n, w m + (∑ m ∈ range n, |a' m| * w m) * ε := by
        rw [sum_add_distrib, ← mul_sum, ← sum_mul, Fin.sum_univ_eq_sum_range (fun m ↦ w m) n,
          Fin.sum_univ_eq_sum_range (fun m ↦ |a' m| * w m) n]
    _ ≤ νΔ + ν * ε := add_le_add hΔ (mul_le_mul_of_nonneg_right hν hε)

/-! ### The functions of `β` of column 0 as forms of the exact modes -/

/-- `cos ((2m+1)β)` is the exact cosine mode of frequency `2m+1`, for every `m` and `β`. -/
theorem cosMode_eq_trigModes (m : ℕ) (β : ℝ) : cosMode m β = trigModes β 0 (2 * m + 1) := by
  have hk : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  change Real.cos ((2 * (m : ℝ) + 1) * β) = Real.cos (((2 * m + 1 : ℕ) : ℝ) * β)
  rw [hk]

/-- `-(2m+1) sin ((2m+1)β)` is the derivative form of the exact modes at the frequency `2m+1`,
for every `m` and `β`. -/
theorem cosModeDeriv_eq_derivModes (m : ℕ) (β : ℝ) :
    cosModeDeriv m β = derivModes (trigModes β) 0 (2 * m + 1) := by
  have hk : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  change -(2 * (m : ℝ) + 1) * Real.sin ((2 * (m : ℝ) + 1) * β) =
    -((2 * m + 1 : ℕ) : ℝ) * Real.sin (((2 * m + 1 : ℕ) : ℝ) * β)
  rw [hk]

/-- `-(2m+1)² cos ((2m+1)β)` is the second derivative form of the exact modes at the frequency
`2m+1`, for every `m` and `β`. -/
theorem cosModeDeriv2_eq_derivModes (m : ℕ) (β : ℝ) :
    cosModeDeriv2 m β = derivModes (derivModes (trigModes β)) 0 (2 * m + 1) := by
  have hk : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  change -(2 * (m : ℝ) + 1) ^ 2 * Real.cos ((2 * (m : ℝ) + 1) * β) =
    -((2 * m + 1 : ℕ) : ℝ) *
      (((2 * m + 1 : ℕ) : ℝ) * Real.cos (((2 * m + 1 : ℕ) : ℝ) * β))
  rw [hk]
  ring

/-- **The origin quotient of a mode is the stored form at the exact modes.** For `m ≤ M + 1`
and every `β`, `originQuotientMode M m β`, which is `2 ∑_{m < s ≤ M+1} sin (2sβ)`, is
`divSinOfCosModes (2 (M+1) + 1)` of the exact modes at the frequency `2m+1`. The two sums
differ by the index: `s = m + 1 + i`. -/
theorem originQuotientMode_eq_divSinOfCosModes {M m : ℕ} (hm : m ≤ M + 1) (β : ℝ) :
    originQuotientMode M m β =
      divSinOfCosModes (2 * (M + 1) + 1) (trigModes β) 0 (2 * m + 1) := by
  rw [divSinOfCosModes_odd, sum_range_ite_lt _ hm, originQuotientMode]
  refine sum_congr rfl fun i _ ↦ ?_
  have hk : ((2 * (m + 1 + i) : ℕ) : ℝ) = 2 * ((m + i : ℕ) : ℝ) + 2 := by push_cast; ring
  change 2 * Real.sin ((2 * ((m + i : ℕ) : ℝ) + 2) * β) =
    2 * Real.sin (((2 * (m + 1 + i) : ℕ) : ℝ) * β)
  rw [hk]

/-! ### A first stage on rows of one slot -/

/-- The number that a row of one slot of width 224 stands for: its signed value over
`2^120`. -/
def firstData (rows : ℕ → ℕ) (m : ℕ) : ℝ := (signedSlot 224 0 (rows m) : ℝ) / 2 ^ 120

/-- What a first stage of the odd layout needs of `n` rows of one slot of width 224: no
soundness, only sizes. -/
structure FirstRows (n M : ℕ) (rows : ℕ → ℕ) (D : ℕ) : Prop where
  /-- Every row is one slot: it is below `2^224`. -/
  lt : ∀ m < n, rows m < 2 ^ 224
  /-- The signed value of every row is at most `D` in absolute value. -/
  natAbs_le : ∀ m < n, (signedSlot 224 0 (rows m)).natAbs ≤ D
  /-- The sum of `n` products with coefficients of the odd layout fits a slot. -/
  fits : 2 * n * ((2 * M + 3) ^ 2 * 2 ^ 63) * D < 2 ^ 224

/-- The scaled value of a first stage on `n` rows of one slot with the coefficients `coef`
and the bias `betaBiasE M`: the stage without the bias of its slot, over `2^182`. -/
def firstStageValue (n M : ℕ) (coef rows : ℕ → ℕ) : ℝ :=
  (((packedRowCombination 224 1 n (betaBiasE M) coef rows : ℤ) - slotBias 224 : ℤ) : ℝ) /
    2 ^ 182

/-- **The value of a first stage on rows of one slot.** If the rows fit (`FirstRows`), every
coefficient is within `(2M+3)² 2^63` of the bias, and coefficient `m` without the bias is
`2^62 μ_m`, then the scaled value of the stage is `∑_m firstData rows m · μ_m`, with no error:
the stage does not round. -/
theorem firstStageValue_eq_sum {n M D : ℕ} {coef rows : ℕ → ℕ} (hrows : FirstRows n M rows D)
    (hcoef : ∀ m < n, ((coef m : ℤ) - betaBiasE M).natAbs ≤ (2 * M + 3) ^ 2 * 2 ^ 63)
    {μ : ℕ → ℝ} (hdec : ∀ m < n, (coef m : ℝ) - betaBiasE M = 2 ^ 62 * μ m) :
    firstStageValue n M coef rows = ∑ m ∈ range n, firstData rows m * μ m := by
  have hrows' : ∀ m < n, rows m < 2 ^ (224 * 1) := fun m hm ↦ by
    rw [Nat.mul_one]
    exact hrows.lt m hm
  have hfit : ∀ k < 1, FitsSlot 224
      (∑ m ∈ range n, ((coef m : ℤ) - betaBiasE M) * signedSlot 224 k (rows m)) :=
    fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      exact fitsSlot_sum_mul hcoef hrows.natAbs_le hrows.fits
  have hlt : packedRowCombination 224 1 n (betaBiasE M) coef rows < 2 ^ 224 := by
    have h := packedRowCombination_lt hrows' hfit
    rw [Nat.mul_one] at h
    exact h
  have hs := signedSlot_packedRowCombination hrows' hfit (k := 0) Nat.zero_lt_one
  rw [signedSlot, slot_of_lt hlt, ite_eq_left rfl] at hs
  rw [firstStageValue, hs, Int.cast_sum, sum_div]
  refine sum_congr rfl fun m hm ↦ ?_
  push_cast
  rw [hdec m (mem_range.mp hm), firstData]
  ring

variable {M L : ℕ}

/-- For `L > 0` a sum over column 0 is the sum over the rows at the column `0`. -/
theorem firstColumnSum_eq {n : ℕ} (hL : 0 < L) (c : Fin n → Fin L → ℝ) (φ : ℕ → ℝ → ℝ)
    (β : ℝ) : firstColumnSum c φ β = ∑ m : Fin n, c m ⟨0, hL⟩ * φ m β := by
  rw [firstColumnSum, sum_eq_single (⟨0, hL⟩ : Fin L), ite_eq_left rfl]
  · intro l _ hl
    exact ite_eq_right fun h ↦ hl (Fin.ext h)
  · intro h
    exact absurd (mem_univ _) h

/-- **A sum over column 0 against a first stage.** Let `c` be an array with `n` rows and
`L > 0` columns whose column 0 is within `ε_d` of the numbers of `n` rows that fit. Let the
coefficients decode to `2^62` times a form `F m` of the stored modes of the node `j`, where
`F m` vanishes at the zero family and changes by at most `w_m r` when the modes change by at
most `r`, and let the exact function `φ_m(β)` be `F m` at the exact modes. If the stored modes
are within `ε` of the exact modes at `β`, then the exact sum and the scaled value of the stage
differ by at most `ν_Δ + ν ε`, and the scaled value is at most `ν (1 + ε)`, for every
`ν ≥ ∑ |firstData rows m| w_m` and `ν_Δ ≥ ε_d ∑ w_m`. -/
theorem abs_firstColumnSum_sub_firstStageValue_le {n D N lit j : ℕ} (hL : 0 < L)
    (c : Fin n → Fin L → ℝ) {rows coef : ℕ → ℕ} (hrows : FirstRows n M rows D)
    (hcoef : ∀ m < n, ((coef m : ℤ) - betaBiasE M).natAbs ≤ (2 * M + 3) ^ 2 * 2 ^ 63)
    {F : ℕ → (Fin 2 → ℕ → ℝ) → ℝ} {w : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {β ε εd ν νΔ : ℝ}
    (hdec : ∀ m < n, (coef m : ℝ) - betaBiasE M = 2 ^ 62 * F m (betaModesOf N lit j))
    (hbridge : ∀ m < n, φ m β = F m (trigModes β))
    (hzero : ∀ m < n, F m (fun _ _ ↦ 0) = 0)
    (hLip : ∀ m < n, ∀ (X Y : Fin 2 → ℕ → ℝ) (r : ℝ), (∀ i k, |X i k - Y i k| ≤ r) →
      |F m X - F m Y| ≤ w m * r)
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit j i k - trigModes β i k| ≤ ε)
    (hdata : ∀ m : Fin n, |c m ⟨0, hL⟩ - firstData rows m| ≤ εd)
    (hν : ∑ m ∈ range n, |firstData rows m| * w m ≤ ν)
    (hΔ : εd * ∑ m ∈ range n, w m ≤ νΔ) (hε : 0 ≤ ε) :
    |firstColumnSum c φ β - firstStageValue n M coef rows| ≤ νΔ + ν * ε ∧
      |firstStageValue n M coef rows| ≤ ν * (1 + ε) := by
  have hT1 : ∀ (i : Fin 2) (k : ℕ), |trigModes β i k - 0| ≤ 1 := fun i k ↦ by
    rw [sub_zero]
    exact abs_trigMode_le_one i _
  have hφ : ∀ m < n, |φ m β| ≤ w m := fun m hm ↦ by
    have h := hLip m hm (trigModes β) (fun _ _ ↦ 0) 1 hT1
    rw [hzero m hm, sub_zero, mul_one, ← hbridge m hm] at h
    exact h
  have hμ : ∀ m < n, |φ m β - F m (betaModesOf N lit j)| ≤ w m * ε := fun m hm ↦ by
    rw [hbridge m hm]
    exact hLip m hm (trigModes β) (betaModesOf N lit j) ε fun i k ↦ by
      rw [abs_sub_comm]
      exact hmodes i k
  rw [firstStageValue_eq_sum hrows hcoef hdec, firstColumnSum_eq hL]
  exact abs_sum_fin_mul_sub_sum_range_mul_le (fun m ↦ c m ⟨0, hL⟩) (firstData rows)
    (fun m ↦ φ m β) (fun m ↦ F m (betaModesOf N lit j)) hφ hμ hdata hν hΔ hε

/-! ### The five numbers of a family of rows -/

/-- **The five numbers of one family of rows of column 0.** Let `c` be an array with
`n ≤ M + 1` rows and `L > 0` columns whose column 0 is within `ε_d` of the numbers of `n` rows
that fit, let `M < 2^14`, and let the stored modes of the node `j` be within `ε` of the exact
modes at `β`. With `ν₀`, `ν₁`, `ν₂` bounds of the sums of `|firstData rows m|` with the weights
`1`, `2m+1` and `(2m+1)²`: the sums of column 0 with `cos ((2m+1)β)`, its two derivatives, its
origin quotient and its quotient by `cos β` are within the stated errors of the scaled values
of the five first stages with `betaCoefCosO`, `betaCoefDSinNegO`, `betaCoefDDCosNegO`,
`betaCoefQO` and `betaCoefDCO`, and each scaled value is at most its norm times `1 + ε`. The
error of a number is `ε_d` times the sum of its weights plus `ε` times its norm. -/
theorem abs_firstColumnSum_sub_firstScalars_le {n D N lit : ℕ} (hL : 0 < L)
    (c : Fin n → Fin L → ℝ) {rows : ℕ → ℕ} (hrows : FirstRows n M rows D) (hn : n ≤ M + 1)
    (hM : M < 2 ^ 14) (j : ℕ) {β ε εd ν₀ ν₁ ν₂ : ℝ}
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit j i k - trigModes β i k| ≤ ε)
    (hdata : ∀ m : Fin n, |c m ⟨0, hL⟩ - firstData rows m| ≤ εd)
    (hν₀ : ∑ m ∈ range n, |firstData rows m| ≤ ν₀)
    (hν₁ : ∑ m ∈ range n, |firstData rows m| * ((2 * m + 1 : ℕ) : ℝ) ≤ ν₁)
    (hν₂ : ∑ m ∈ range n, |firstData rows m| * ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ ν₂)
    (hε : 0 ≤ ε) :
    (|firstColumnSum c cosMode β - firstStageValue n M (betaCoefCosO N M lit j) rows| ≤
        εd * ∑ _m ∈ range n, (1 : ℝ) + ν₀ * ε ∧
      |firstStageValue n M (betaCoefCosO N M lit j) rows| ≤ ν₀ * (1 + ε)) ∧
    (|firstColumnSum c cosModeDeriv β -
          firstStageValue n M (betaCoefDSinNegO N M lit j) rows| ≤
        εd * ∑ m ∈ range n, ((2 * m + 1 : ℕ) : ℝ) + ν₁ * ε ∧
      |firstStageValue n M (betaCoefDSinNegO N M lit j) rows| ≤ ν₁ * (1 + ε)) ∧
    (|firstColumnSum c cosModeDeriv2 β -
          firstStageValue n M (betaCoefDDCosNegO N M lit j) rows| ≤
        εd * ∑ m ∈ range n, ((2 * m + 1 : ℕ) : ℝ) ^ 2 + ν₂ * ε ∧
      |firstStageValue n M (betaCoefDDCosNegO N M lit j) rows| ≤ ν₂ * (1 + ε)) ∧
    (|firstColumnSum c (originQuotientMode M) β -
          firstStageValue n M (betaCoefQO N M lit j) rows| ≤
        εd * ∑ _m ∈ range n, ((M + 1 + 1 : ℕ) : ℝ) * 2 +
          ν₀ * (((M + 1 + 1 : ℕ) : ℝ) * 2) * ε ∧
      |firstStageValue n M (betaCoefQO N M lit j) rows| ≤
        ν₀ * (((M + 1 + 1 : ℕ) : ℝ) * 2) * (1 + ε)) ∧
    (|firstColumnSum c oddCosineQuotient β -
          firstStageValue n M (betaCoefDCO N M lit j) rows| ≤
        εd * ∑ m ∈ range n, ((2 * m + 1 : ℕ) : ℝ) + ν₁ * ε ∧
      |firstStageValue n M (betaCoefDCO N M lit j) rows| ≤ ν₁ * (1 + ε)) := by
  have hle : ∀ m < n, m ≤ M := fun m hm ↦ by omega
  have h0 : ∑ m ∈ range n, |firstData rows m| * (1 : ℝ) ≤ ν₀ :=
    (sum_congr rfl fun m _ ↦ mul_one _).trans_le hν₀
  have hq : ∑ m ∈ range n, |firstData rows m| * (((M + 1 + 1 : ℕ) : ℝ) * 2) ≤
      ν₀ * (((M + 1 + 1 : ℕ) : ℝ) * 2) :=
    (sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hν₀ (by positivity))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact abs_firstColumnSum_sub_firstStageValue_le hL c hrows
      (fun m _ ↦ natAbs_betaCoefCosO_sub_le m j) (F := fun m X ↦ X 0 (2 * m + 1))
      (w := fun _ ↦ 1) (fun m _ ↦ betaCoefCosO_sub m j)
      (fun m _ ↦ cosMode_eq_trigModes m β) (fun _ _ ↦ rfl)
      (fun m _ _ _ r h ↦ (h 0 (2 * m + 1)).trans_eq (one_mul r).symm) hmodes hdata h0 le_rfl
      hε
  · exact abs_firstColumnSum_sub_firstStageValue_le hL c hrows
      (fun m hm ↦ natAbs_betaCoefDSinNegO_sub_le (hle m hm) j)
      (F := fun m X ↦ derivModes X 0 (2 * m + 1)) (w := fun m ↦ ((2 * m + 1 : ℕ) : ℝ))
      (fun m hm ↦ betaCoefDSinNegO_sub (hle m hm) j)
      (fun m _ ↦ cosModeDeriv_eq_derivModes m β)
      (fun m _ ↦ derivModes_const_zero 0 (2 * m + 1))
      (fun m _ _ _ _ h ↦ abs_derivModes_zero_sub_le h (2 * m + 1)) hmodes hdata hν₁ le_rfl hε
  · exact abs_firstColumnSum_sub_firstStageValue_le hL c hrows
      (fun m hm ↦ natAbs_betaCoefDDCosNegO_sub_le (hle m hm) j)
      (F := fun m X ↦ derivModes (derivModes X) 0 (2 * m + 1))
      (w := fun m ↦ ((2 * m + 1 : ℕ) : ℝ) ^ 2)
      (fun m hm ↦ betaCoefDDCosNegO_sub (hle m hm) j)
      (fun m _ ↦ cosModeDeriv2_eq_derivModes m β)
      (fun m _ ↦ derivModes_derivModes_const_zero (2 * m + 1))
      (fun m _ _ _ _ h ↦ abs_derivModes_derivModes_zero_sub_le h (2 * m + 1)) hmodes hdata
      hν₂ le_rfl hε
  · exact abs_firstColumnSum_sub_firstStageValue_le hL c hrows
      (fun m hm ↦ natAbs_betaCoefQO_sub_le hM (hle m hm) j)
      (F := fun m X ↦ divSinOfCosModes (2 * (M + 1) + 1) X 0 (2 * m + 1))
      (w := fun _ ↦ ((M + 1 + 1 : ℕ) : ℝ) * 2)
      (fun m hm ↦ betaCoefQO_sub hM (hle m hm) j)
      (fun m hm ↦ originQuotientMode_eq_divSinOfCosModes (Nat.le_succ_of_le (hle m hm)) β)
      (fun m _ ↦ divSinOfCosModes_const_zero _ 0 (2 * m + 1))
      (fun m _ _ _ _ h ↦ abs_divSinOfCosModes_odd_sub_le h (M + 1) m) hmodes hdata hq le_rfl
      hε
  · exact abs_firstColumnSum_sub_firstStageValue_le hL c hrows
      (fun m hm ↦ natAbs_betaCoefDCO_sub_le hM (hle m hm) j)
      (F := fun m X ↦ divCosModes X 0 (2 * m + 1)) (w := fun m ↦ ((2 * m + 1 : ℕ) : ℝ))
      (fun m hm ↦ betaCoefDCO_sub hM (hle m hm) j)
      (fun m _ ↦ oddCosineQuotient_eq_divCosModes m β)
      (fun m _ ↦ divCosModes_const_zero 0 (2 * m + 1))
      (fun m _ _ _ _ h ↦ abs_divCosModes_odd_sub_le h m) hmodes hdata hν₁ le_rfl hε

/-! ### The variables `40` to `49` of the program -/

/-- The scaled program value of the number `i < 10` of column 0 at the row `j`: `firstScalar`
without the bias of its slot, over `2^182`. -/
def firstScalarValue (N M lit : ℕ) (a0Row b0Row : ℕ → ℕ) (j i : ℕ) : ℝ :=
  (((firstScalar N M lit a0Row b0Row j i : ℤ) - slotBias 224 : ℤ) : ℝ) / 2 ^ 182

/-- The number `i` of ten numbers, and `0` for `i ≥ 10`: the selection that `firstScalar` makes
among its ten first stages. With the stages as arguments, the selection at a given index
reduces without unfolding a stage. -/
def firstPick (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : ℕ) (i : ℕ) : ℕ :=
  match i with
  | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄ | 5 => x₅ | 6 => x₆ | 7 => x₇ | 8 => x₈
  | 9 => x₉ | _ => 0

/-- `firstScalar` is the selection `firstPick` of its ten first stages, at every index, for
all rows and coefficients. -/
theorem firstScalar_eq_firstPick (N M lit : ℕ) (a0Row b0Row : ℕ → ℕ) (j i : ℕ) :
    firstScalar N M lit a0Row b0Row j i = firstPick
      (packedRowCombination 224 1 M (betaBiasE M) (betaCoefCosO N M lit j) a0Row)
      (packedRowCombination 224 1 M (betaBiasE M) (betaCoefDSinNegO N M lit j) a0Row)
      (packedRowCombination 224 1 M (betaBiasE M) (betaCoefDDCosNegO N M lit j) a0Row)
      (packedRowCombination 224 1 (M + 1) (betaBiasE M) (betaCoefCosO N M lit j) b0Row)
      (packedRowCombination 224 1 (M + 1) (betaBiasE M) (betaCoefDSinNegO N M lit j) b0Row)
      (packedRowCombination 224 1 (M + 1) (betaBiasE M) (betaCoefDDCosNegO N M lit j) b0Row)
      (packedRowCombination 224 1 M (betaBiasE M) (betaCoefQO N M lit j) a0Row)
      (packedRowCombination 224 1 (M + 1) (betaBiasE M) (betaCoefQO N M lit j) b0Row)
      (packedRowCombination 224 1 M (betaBiasE M) (betaCoefDCO N M lit j) a0Row)
      (packedRowCombination 224 1 (M + 1) (betaBiasE M) (betaCoefDCO N M lit j) b0Row) i :=
  rfl

/-- The scaled program values of the five numbers of the radial column 0 (the indices `0`,
`1`, `2`, `6`, `8`) are the scaled first stages on the `M` rows `a0Row` with the five
coefficients of column 0, for all rows and coefficients. -/
theorem firstScalarValue_radial (N M lit : ℕ) (a0Row b0Row : ℕ → ℕ) (j : ℕ) :
    firstScalarValue N M lit a0Row b0Row j 0 =
        firstStageValue M M (betaCoefCosO N M lit j) a0Row ∧
      firstScalarValue N M lit a0Row b0Row j 1 =
        firstStageValue M M (betaCoefDSinNegO N M lit j) a0Row ∧
      firstScalarValue N M lit a0Row b0Row j 2 =
        firstStageValue M M (betaCoefDDCosNegO N M lit j) a0Row ∧
      firstScalarValue N M lit a0Row b0Row j 6 =
        firstStageValue M M (betaCoefQO N M lit j) a0Row ∧
      firstScalarValue N M lit a0Row b0Row j 8 =
        firstStageValue M M (betaCoefDCO N M lit j) a0Row := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [firstScalarValue, firstStageValue, firstScalar_eq_firstPick, firstPick]

/-- The scaled program values of the five numbers of the polar column 0 (the indices `3`,
`4`, `5`, `7`, `9`) are the scaled first stages on the `M + 1` rows `b0Row` with the five
coefficients of column 0, for all rows and coefficients. -/
theorem firstScalarValue_polar (N M lit : ℕ) (a0Row b0Row : ℕ → ℕ) (j : ℕ) :
    firstScalarValue N M lit a0Row b0Row j 3 =
        firstStageValue (M + 1) M (betaCoefCosO N M lit j) b0Row ∧
      firstScalarValue N M lit a0Row b0Row j 4 =
        firstStageValue (M + 1) M (betaCoefDSinNegO N M lit j) b0Row ∧
      firstScalarValue N M lit a0Row b0Row j 5 =
        firstStageValue (M + 1) M (betaCoefDDCosNegO N M lit j) b0Row ∧
      firstScalarValue N M lit a0Row b0Row j 7 =
        firstStageValue (M + 1) M (betaCoefQO N M lit j) b0Row ∧
      firstScalarValue N M lit a0Row b0Row j 9 =
        firstStageValue (M + 1) M (betaCoefDCO N M lit j) b0Row := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [firstScalarValue, firstStageValue, firstScalar_eq_firstPick, firstPick]

/-- `firstScalarValue` is the scaled node variable `i + 40` of the row program, for `i < 10`,
at every `θ` node, for all tables and rows. -/
theorem scaledVars_eigenProgramVars_first {Lp Lo P : ℕ} (T : Residual.ThetaTables Lp P)
    (O : OddTables Lo) (N Mp M lit : ℕ)
    (pRad pPol pSw pPr radRow polRow swRow prRow a0Row b0Row : ℕ → ℕ) (j n : ℕ) {i : ℕ}
    (hi : i < 10) :
    scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow prRow
        a0Row b0Row j n) (i + 40) = firstScalarValue N M lit a0Row b0Row j i :=
  scaledVars_eigenNodeVars_first _ _ _ _ _ _ n hi

variable (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
  (A : SpectralProfile.CandidateCoefficients Np Kp)

/-- **The five numbers of the radial column 0: the variables `40`, `41`, `42`, `46`, `48`.**
For a stored odd field `B` with `L > 0` whose radial column 0 is within `ε_d` of the numbers of
the `M` rows `a0Row`, which fit, `M < 2^14`, and a `β` at which the stored modes of the node
`j` are within `ε` of the exact ones: `f`, `f'`, `f''`, `q_f` and `f / cos β` of
`eigenExactVars` are within the stated errors of the program values `firstScalarValue` with
the indices `0`, `1`, `2`, `6`, `8`, and each program value is at most its norm times `1 + ε`.
The norms `ν₀`, `ν₁`, `ν₂` bound the sums of `|firstData a0Row m|` with the weights `1`,
`2m+1`, `(2m+1)²`. The rows `b0Row` and the angle `θ` play no part. -/
theorem abs_eigenExactVars_firstRadial_sub_le {D N lit : ℕ} (hL : 0 < L) {a0Row : ℕ → ℕ}
    (b0Row : ℕ → ℕ) (hrows : FirstRows M M a0Row D) (hM : M < 2 ^ 14) (j : ℕ)
    {β ε εd ν₀ ν₁ ν₂ : ℝ} (θ : ℝ)
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit j i k - trigModes β i k| ≤ ε)
    (hdata : ∀ m : Fin M, |B.radial m ⟨0, hL⟩ - firstData a0Row m| ≤ εd)
    (hν₀ : ∑ m ∈ range M, |firstData a0Row m| ≤ ν₀)
    (hν₁ : ∑ m ∈ range M, |firstData a0Row m| * ((2 * m + 1 : ℕ) : ℝ) ≤ ν₁)
    (hν₂ : ∑ m ∈ range M, |firstData a0Row m| * ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ ν₂)
    (hε : 0 ≤ ε) :
    (|eigenExactVars B A β θ 40 - firstScalarValue N M lit a0Row b0Row j 0| ≤
        εd * ∑ _m ∈ range M, (1 : ℝ) + ν₀ * ε ∧
      |firstScalarValue N M lit a0Row b0Row j 0| ≤ ν₀ * (1 + ε)) ∧
    (|eigenExactVars B A β θ 41 - firstScalarValue N M lit a0Row b0Row j 1| ≤
        εd * ∑ m ∈ range M, ((2 * m + 1 : ℕ) : ℝ) + ν₁ * ε ∧
      |firstScalarValue N M lit a0Row b0Row j 1| ≤ ν₁ * (1 + ε)) ∧
    (|eigenExactVars B A β θ 42 - firstScalarValue N M lit a0Row b0Row j 2| ≤
        εd * ∑ m ∈ range M, ((2 * m + 1 : ℕ) : ℝ) ^ 2 + ν₂ * ε ∧
      |firstScalarValue N M lit a0Row b0Row j 2| ≤ ν₂ * (1 + ε)) ∧
    (|eigenExactVars B A β θ 46 - firstScalarValue N M lit a0Row b0Row j 6| ≤
        εd * ∑ _m ∈ range M, ((M + 1 + 1 : ℕ) : ℝ) * 2 +
          ν₀ * (((M + 1 + 1 : ℕ) : ℝ) * 2) * ε ∧
      |firstScalarValue N M lit a0Row b0Row j 6| ≤
        ν₀ * (((M + 1 + 1 : ℕ) : ℝ) * 2) * (1 + ε)) ∧
    (|eigenExactVars B A β θ 48 - firstScalarValue N M lit a0Row b0Row j 8| ≤
        εd * ∑ m ∈ range M, ((2 * m + 1 : ℕ) : ℝ) + ν₁ * ε ∧
      |firstScalarValue N M lit a0Row b0Row j 8| ≤ ν₁ * (1 + ε)) := by
  have h := abs_firstColumnSum_sub_firstScalars_le hL B.radial hrows (Nat.le_succ M) hM j
    hmodes hdata hν₀ hν₁ hν₂ hε
  obtain ⟨e₀, e₁, e₂, e₆, e₈⟩ := firstScalarValue_radial N M lit a0Row b0Row j
  rw [e₀, e₁, e₂, e₆, e₈]
  simp only [eigenExactVars, List.getD_cons_zero, List.getD_cons_succ]
  exact h

/-- **The five numbers of the polar column 0: the variables `43`, `44`, `45`, `47`, `49`.**
For a stored odd field `B` with `L > 0` whose overwritten polar column 0 is within `ε_d` of the
numbers of the `M + 1` rows `b0Row`, which fit, `M < 2^14`, and a `β` at which the stored modes
of the node `j` are within `ε` of the exact ones: `g`, `g'`, `g''`, `q_g` and `g / cos β` of
`eigenExactVars` are within the stated errors of the program values `firstScalarValue` with
the indices `3`, `4`, `5`, `7`, `9`, and each program value is at most its norm times `1 + ε`.
The norms `ν₀`, `ν₁`, `ν₂` bound the sums of `|firstData b0Row m|` with the weights `1`,
`2m+1`, `(2m+1)²`. The rows `a0Row` and the angle `θ` play no part. The bound `ε_d` of the
polar rows is a hypothesis: the stencil of the overwrite is not used here. -/
theorem abs_eigenExactVars_firstPolar_sub_le {D N lit : ℕ} (hL : 0 < L) (a0Row : ℕ → ℕ)
    {b0Row : ℕ → ℕ} (hrows : FirstRows (M + 1) M b0Row D) (hM : M < 2 ^ 14) (j : ℕ)
    {β ε εd ν₀ ν₁ ν₂ : ℝ} (θ : ℝ)
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit j i k - trigModes β i k| ≤ ε)
    (hdata : ∀ m : Fin (M + 1), |B.overwrittenPolar m ⟨0, hL⟩ - firstData b0Row m| ≤ εd)
    (hν₀ : ∑ m ∈ range (M + 1), |firstData b0Row m| ≤ ν₀)
    (hν₁ : ∑ m ∈ range (M + 1), |firstData b0Row m| * ((2 * m + 1 : ℕ) : ℝ) ≤ ν₁)
    (hν₂ : ∑ m ∈ range (M + 1), |firstData b0Row m| * ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ ν₂)
    (hε : 0 ≤ ε) :
    (|eigenExactVars B A β θ 43 - firstScalarValue N M lit a0Row b0Row j 3| ≤
        εd * ∑ _m ∈ range (M + 1), (1 : ℝ) + ν₀ * ε ∧
      |firstScalarValue N M lit a0Row b0Row j 3| ≤ ν₀ * (1 + ε)) ∧
    (|eigenExactVars B A β θ 44 - firstScalarValue N M lit a0Row b0Row j 4| ≤
        εd * ∑ m ∈ range (M + 1), ((2 * m + 1 : ℕ) : ℝ) + ν₁ * ε ∧
      |firstScalarValue N M lit a0Row b0Row j 4| ≤ ν₁ * (1 + ε)) ∧
    (|eigenExactVars B A β θ 45 - firstScalarValue N M lit a0Row b0Row j 5| ≤
        εd * ∑ m ∈ range (M + 1), ((2 * m + 1 : ℕ) : ℝ) ^ 2 + ν₂ * ε ∧
      |firstScalarValue N M lit a0Row b0Row j 5| ≤ ν₂ * (1 + ε)) ∧
    (|eigenExactVars B A β θ 47 - firstScalarValue N M lit a0Row b0Row j 7| ≤
        εd * ∑ _m ∈ range (M + 1), ((M + 1 + 1 : ℕ) : ℝ) * 2 +
          ν₀ * (((M + 1 + 1 : ℕ) : ℝ) * 2) * ε ∧
      |firstScalarValue N M lit a0Row b0Row j 7| ≤
        ν₀ * (((M + 1 + 1 : ℕ) : ℝ) * 2) * (1 + ε)) ∧
    (|eigenExactVars B A β θ 49 - firstScalarValue N M lit a0Row b0Row j 9| ≤
        εd * ∑ m ∈ range (M + 1), ((2 * m + 1 : ℕ) : ℝ) + ν₁ * ε ∧
      |firstScalarValue N M lit a0Row b0Row j 9| ≤ ν₁ * (1 + ε)) := by
  have h := abs_firstColumnSum_sub_firstScalars_le hL B.overwrittenPolar hrows le_rfl hM j
    hmodes hdata hν₀ hν₁ hν₂ hε
  obtain ⟨e₃, e₄, e₅, e₇, e₉⟩ := firstScalarValue_polar N M lit a0Row b0Row j
  rw [e₃, e₄, e₅, e₇, e₉]
  simp only [eigenExactVars, List.getD_cons_zero, List.getD_cons_succ]
  exact h

end NavierStokes.Nonuniqueness.Exact.EigenResidual
