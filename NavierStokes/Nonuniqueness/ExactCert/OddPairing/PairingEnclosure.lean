/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.PeriodSums
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.PairingBound
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightBounds
public import Upstream.SymLean.Numerics.PiDecimals

/-!
# The pairings of the odd residuals with the eigenfunction, and its norm, between rational ends

## Motivation

`PeriodSums.lean` writes the 25 pairings `∫ ⟨R_i, v_raw⟩` for (4.87) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43), and the mass `∫ |v_raw|²`, as `4π · 22³` times sums over the 8032
nodes of the weight of the node times a number near an integer between two stored ends. Which
rational numbers, that a kernel can compute from the stored values of the nodes, enclose these
integrals, and which comparisons of rational numbers give the 25 pairings `⟨E_j, v̄⟩` of (4.87)
and the norm of `v_raw`?

## The idea

The weights of the nodes lie between stored integers over one denominator (the family of the
raw residual). So the sum over the nodes lies between the two interval sums of
`sum_mul_mem_of_intervals`, formed from the ends of the weights and the ends of the forms, up
to the radius of a node times the sum of the larger absolute ends of the weights. The stored
ends of the forms are multiples of one power of two; the factor leaves the sums
(`sum_mul_mem_of_intervals_radii_mul_right`), so the kernel adds up the ends on the grid of the
stored numbers, in 251 blocks of 32 nodes (`quarterSumLower`, `quarterSumUpper`,
`weightAbsSum`), 283 levels deep and not 8032. The kernel does not carry these sums through
rational arithmetic: it compares each with a stored integer (`L ≤ quarterSumLower`,
`quarterSumUpper ≤ U`, `weightAbsSum ≤ A`), and the rational ends `sumLowQ`, `sumHighQ` are
formed from the stored integers. The factor `4π · 22³` is taken with the two ends of `π` to 20
decimals, the smaller product below and the larger one above (`piScaleLow`, `piScaleHigh`),
because the sum may have either sign. With
`abs_integral_inner_rawResidualOddAt_vbar_le_of_pairing` the 25 pairings of (4.87) follow from
50 comparisons of a sum with an integer and 100 comparisons of rational numbers, and the norm
of `v_raw` from two and two.

## Main results

One example, the November data at the mesh `2008`; all stored values `S a` whose tests pass
and all stored bounds `L`, `U`, `A` of the sums.

* `piScaleLow_le`, `le_piScaleHigh` (all rational `x` and real `y`): the ends of `4π · 22³ y`.
* `piScale_mem_of_sum` (all sequences `I`, ends `lo`, `hi` and factors `c > 0`):
  `4π · 22³ ∑ W_a I_a` between `piScaleLow (sumLowQ L A D e)` and
  `piScaleHigh (sumHighQ U A D e)`.
* `integral_inner_rawResidual_mem`: `pairingLowQ ≤ ∫ ⟨R_i, v_raw⟩ ≤ pairingHighQ` for every
  `i : Fin 25`, when both declarations of every node pass.
* `integral_inner_cartesianVelocity_mem`: `massLowQ ≤ ∫ |v_raw|² ≤ massHighQ`.
* `abs_integral_inner_rawResidualOddAt_vbar_le_of_nodeChecks`: `|⟨E_j, v̄⟩| ≤ 99 · 10⁻⁶` for
  every `j` (the field `pairings` of `OddMatrix.AuxiliaryEnclosures`), if for every `j` the two
  ends are within `45 · 10⁻⁶` of `μ_j - sourcePairingQ j` and at most `21` in absolute value.
* `abs_inv_rawNorm_sub_one_le_of_nodeChecks`: `|‖v_raw‖⁻¹ - 1| ≤ 10⁻⁹`, if the two ends of the
  mass are within `10⁻⁹` of `1`.

## Relations

`exists_integral_inner_rawResidual_eq_sum`, `exists_integral_inner_cartesianVelocity_eq_sum`
(`PeriodSums.lean`); `RowPairing.sum_mul_mem_of_intervals_radii_mul_right`,
`sum_const_mul_absEnd`, `intervalLower`, `intervalUpper`, `absEndSum`, `intervalLowerBlocks`,
`intervalUpperBlocks`, `absEndSumBlocks` (`Exact/RowPairing/WeightedSums.lean`);
`CAS.Numerics.pi_mul_ten_pow_twenty_mem` (`Upstream/SymLean/Numerics/PiDecimals.lean`);
`weightLow`, `weightUp`, `pairingLowGrid`, `pairingHighGrid`, `normLowGrid`, `normHighGrid`,
`formLow_eq_gridLow_mul`, `formHigh_eq_gridHigh_mul` (`StoredEnds.lean`);
`EigenResidual.eigenWeightLower_le_quarterPeriodWeight`,
`quarterPeriodWeight_le_eigenWeightUpper` (`ExactCert/EigenResidual/PeriodWeightBounds.lean`);
`abs_integral_inner_rawResidualOddAt_vbar_le_of_pairing`, `abs_inv_rawNorm_sub_one_le_of_mass`
(`PairingBound.lean`); `OddFields.abs_inv_rawNorm_sub_one_le`
(`ExactCert/OddFields/CrossFinal.lean`); `November.sourcePairingQ`
(`ExactCert/OddCentres/Bound.lean`).

## What stays open

The hypotheses: the tests of all nodes, the bounds of the stored caps, the comparisons of the
sums with stored integers, which are kernel checks on the stored values of all nodes, and the
comparisons of the rational ends. None of them is proved here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open PDE.Analysis Finset MeasureTheory CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.RowPairing NavierStokes.Nonuniqueness.Exact.November
open NavierStokes.Nonuniqueness.Exact.EigenResidual
open scoped RealInnerProductSpace

/-! ### The rational programs -/

/-- The denominator `4 · 10^20 · 4016 · 2^103` of the stored ends of the weights, as a rational
number. -/
def weightDenQ : ℚ := 4 * 10 ^ 20 * (4016 * 2 ^ 103)

/-- The radius `pairingRadius` of a node of the pairings, as a rational number. -/
def pairingRadiusQ (capX capY : ℕ) : ℚ :=
  3 * (14 / 10 ^ 13 * (capY / 2 ^ 80) + capX / (22 ^ 2 * 2 ^ 222) * (1 / 2 ^ 51) +
    2 * (14 / 10 ^ 13 * (1 / 2 ^ 51)) +
    1 / 2 ^ 81 * (capX / (22 ^ 2 * 2 ^ 222) * (capY / 2 ^ 80)))

/-- The radius `normRadius` of a node of the mass, as a rational number. -/
def normRadiusQ (capY : ℕ) : ℚ :=
  3 * (1 / 2 ^ 51 * (capY / 2 ^ 80) + capY / 2 ^ 80 * (1 / 2 ^ 51) +
    2 * (1 / 2 ^ 51 * (1 / 2 ^ 51)) + 1 / 2 ^ 81 * (capY / 2 ^ 80 * (capY / 2 ^ 80)))

/-- The smaller of the two products of `x` with `4 · 22³` times an end of `π` to 20 decimals:
a lower end of `4π · 22³ y` for `y ≥ x` of either sign. -/
def piScaleLow (x : ℚ) : ℚ :=
  min (4 * (314159265358979323846 / 10 ^ 20) * 22 ^ 3 * x)
    (4 * (314159265358979323847 / 10 ^ 20) * 22 ^ 3 * x)

/-- The larger of the two products of `x` with `4 · 22³` times an end of `π` to 20 decimals:
an upper end of `4π · 22³ y` for `y ≤ x` of either sign. -/
def piScaleHigh (x : ℚ) : ℚ :=
  max (4 * (314159265358979323846 / 10 ^ 20) * 22 ^ 3 * x)
    (4 * (314159265358979323847 / 10 ^ 20) * 22 ^ 3 * x)

/-- The lower interval sum over the 8032 nodes with the stored ends of the weights, in 251
blocks of 32 nodes: a kernel evaluates it `251 + 32` levels deep, the plain sum 8032. -/
def quarterSumLower (lo hi : ℕ → ℤ) : ℤ := intervalLowerBlocks 251 32 weightLow weightUp lo hi

/-- The upper interval sum over the 8032 nodes with the stored ends of the weights, in 251
blocks of 32 nodes. -/
def quarterSumUpper (lo hi : ℕ → ℤ) : ℤ := intervalUpperBlocks 251 32 weightLow weightUp lo hi

/-- The sum over the 8032 nodes of the larger absolute end of the weight, in 251 blocks of 32
nodes. -/
def weightAbsSum : ℕ := absEndSumBlocks 251 32 weightLow weightUp

/-- The lower end of a sum over the 8032 nodes of the weight times a number within `e` of an
integer over `D c` between `lo a c` and `hi a c`, from an integer `L` at most the lower interval
sum of the ends `lo a`, `hi a` and a number `A` at least the sum of the larger absolute ends of
the weights: `L` over the denominators, less `e A`. -/
def sumLowQ (L : ℤ) (A : ℕ) (D e : ℚ) : ℚ := (L : ℚ) / weightDenQ / D - e * (A / weightDenQ)

/-- The upper end of a sum over the 8032 nodes, from an integer `U` at least the upper interval
sum and a number `A` at least the sum of the larger absolute ends of the weights. -/
def sumHighQ (U : ℤ) (A : ℕ) (D e : ℚ) : ℚ := (U : ℚ) / weightDenQ / D + e * (A / weightDenQ)

/-- The lower end of a pairing `∫ ⟨R_i, v_raw⟩` from an integer `L` at most the lower interval
sum of its ends on the grid `1 / (22² · 2^50)`, a bound `A` of the sum of the absolute ends of
the weights and two bounds of the stored caps. -/
def pairingLowQ (L : ℤ) (A capX capY : ℕ) : ℚ :=
  piScaleLow (sumLowQ L A (22 ^ 2 * 2 ^ 50) (pairingRadiusQ capX capY))

/-- The upper end of a pairing `∫ ⟨R_i, v_raw⟩` from an integer `U` at least the upper interval
sum of its ends on the grid. -/
def pairingHighQ (U : ℤ) (A capX capY : ℕ) : ℚ :=
  piScaleHigh (sumHighQ U A (22 ^ 2 * 2 ^ 50) (pairingRadiusQ capX capY))

/-- The lower end of the mass `∫ |v_raw|²` from an integer `L` at most the lower interval sum
of its ends on the grid `2^-60`, a bound `A` of the sum of the absolute ends of the weights and
a bound of the stored caps. -/
def massLowQ (L : ℤ) (A capY : ℕ) : ℚ := piScaleLow (sumLowQ L A (2 ^ 60) (normRadiusQ capY))

/-- The upper end of the mass `∫ |v_raw|²` from an integer `U` at least the upper interval sum
of its ends on the grid. -/
def massHighQ (U : ℤ) (A capY : ℕ) : ℚ := piScaleHigh (sumHighQ U A (2 ^ 60) (normRadiusQ capY))

/-! ### Their meaning -/

/-- The rational denominator of the weights is `eigenWeightDen`. -/
theorem cast_weightDenQ : ((weightDenQ : ℚ) : ℝ) = eigenWeightDen := by
  unfold weightDenQ eigenWeightDen
  push_cast
  norm_num

/-- The block form of the lower interval sum is the sum over the 8032 nodes. -/
theorem quarterSumLower_eq (lo hi : ℕ → ℤ) :
    quarterSumLower lo hi = intervalLower (2 * 4016) weightLow weightUp lo hi :=
  intervalLowerBlocks_eq 251 32 weightLow weightUp lo hi

/-- The block form of the upper interval sum is the sum over the 8032 nodes. -/
theorem quarterSumUpper_eq (lo hi : ℕ → ℤ) :
    quarterSumUpper lo hi = intervalUpper (2 * 4016) weightLow weightUp lo hi :=
  intervalUpperBlocks_eq 251 32 weightLow weightUp lo hi

/-- The block form of the sum of the absolute ends is the sum over the 8032 nodes. -/
theorem weightAbsSum_eq : weightAbsSum = absEndSum (2 * 4016) weightLow weightUp :=
  absEndSumBlocks_eq 251 32 weightLow weightUp

/-- The rational radius of a node of the pairings is `pairingRadius`. -/
theorem cast_pairingRadiusQ (capX capY : ℕ) :
    ((pairingRadiusQ capX capY : ℚ) : ℝ) = pairingRadius capX capY := by
  push_cast [pairingRadiusQ, pairingRadius]
  ring

/-- The rational radius of a node of the mass is `normRadius`. -/
theorem cast_normRadiusQ (capY : ℕ) : ((normRadiusQ capY : ℚ) : ℝ) = normRadius capY := by
  push_cast [normRadiusQ, normRadius]
  ring

/-- **Every weight of the rule between its two stored integer ends**: for `a < 8032`,
`weightLow a / eigenWeightDen ≤ quarterPeriodWeight 4016 a ≤ weightUp a / eigenWeightDen`. -/
theorem quarterPeriodWeight_mem_weightLow_weightUp {a : ℕ} (ha : a < 2 * 4016) :
    (weightLow a : ℝ) / eigenWeightDen ≤ quarterPeriodWeight 4016 a ∧
      quarterPeriodWeight 4016 a ≤ (weightUp a : ℝ) / eigenWeightDen :=
  ⟨eigenWeightLower_le_quarterPeriodWeight a (by omega),
    quarterPeriodWeight_le_eigenWeightUpper a (by omega)⟩

/-- `piScaleLow x` is at most `4π · 22³ y` for every real `y ≥ x`: for `x ≥ 0` by the lower end
of `π`, for `x ≤ 0` by the upper one. -/
theorem piScaleLow_le {x : ℚ} {y : ℝ} (h : (x : ℝ) ≤ y) :
    ((piScaleLow x : ℚ) : ℝ) ≤ 4 * Real.pi * 22 ^ 3 * y := by
  have h0 : (314159265358979323846 / 10 ^ 20 : ℝ) ≤ Real.pi :=
    (div_le_iff₀ (by positivity)).mpr pi_mul_ten_pow_twenty_mem.1
  have h1 : Real.pi ≤ (314159265358979323847 / 10 ^ 20 : ℝ) :=
    (le_div_iff₀ (by positivity)).mpr pi_mul_ten_pow_twenty_mem.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [piScaleLow]
  push_cast
  rcases le_total 0 (x : ℝ) with hx | hx
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h0 (by norm_num)) (by norm_num)) hx)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by norm_num)) hx)

/-- `4π · 22³ y` is at most `piScaleHigh x` for every real `y ≤ x`: it is `piScaleLow_le` at
`-x` and `-y`, because `piScaleHigh x = -piScaleLow (-x)`. -/
theorem le_piScaleHigh {x : ℚ} {y : ℝ} (h : y ≤ (x : ℝ)) :
    4 * Real.pi * 22 ^ 3 * y ≤ ((piScaleHigh x : ℚ) : ℝ) := by
  have e : piScaleHigh x = -piScaleLow (-x) := by
    rw [piScaleHigh, piScaleLow, mul_neg, mul_neg, min_neg_neg, neg_neg]
  have h' := piScaleLow_le (x := -x) (y := -y) (by push_cast; linarith)
  rw [e]
  push_cast
  linarith

/-- **`4π · 22³` times a sum over the nodes between its two rational ends.** Let every `I a`,
`a < 8032`, be within `e` of `F / (D c)` for an integer `F` between `lo a · c` and `hi a · c`,
with an integer `c > 0`, and let `L ≤ quarterSumLower lo hi`, `quarterSumUpper lo hi ≤ U`,
`weightAbsSum ≤ A`. Then `4π · 22³ ∑_a quarterPeriodWeight 4016 a · I a` lies between
`piScaleLow (sumLowQ L A D e)` and `piScaleHigh (sumHighQ U A D e)`. The common factor `c` of
the ends leaves the sums (`intervalLower_mul_right`), so the kernel adds up the ends `lo a`,
`hi a`. The rational `D`, `e` enter the hypothesis through their real values `D'`, `e'`. -/
theorem piScale_mem_of_sum {I : ℕ → ℝ} {lo hi : ℕ → ℤ} {c : ℤ} {D e : ℚ} {D' e' : ℝ}
    {L U : ℤ} {A : ℕ} (hc : 0 < c) (hD : 0 < D) (hD' : (D : ℝ) * c = D') (he' : (e : ℝ) = e')
    (hI : ∀ a < 2 * 4016, ∃ F : ℤ, lo a * c ≤ F ∧ F ≤ hi a * c ∧ |I a - F / D'| ≤ e')
    (hL : L ≤ quarterSumLower lo hi) (hU : quarterSumUpper lo hi ≤ U) (hA : weightAbsSum ≤ A) :
    ((piScaleLow (sumLowQ L A D e) : ℚ) : ℝ) ≤
        4 * Real.pi * 22 ^ 3 * ∑ a ∈ range (2 * 4016), quarterPeriodWeight 4016 a * I a ∧
      4 * Real.pi * 22 ^ 3 * ∑ a ∈ range (2 * 4016), quarterPeriodWeight 4016 a * I a ≤
        ((piScaleHigh (sumHighQ U A D e) : ℚ) : ℝ) := by
  subst hD' he'
  have hDr : (0 : ℝ) < D := Rat.cast_pos.mpr hD
  have hW : (0 : ℝ) < eigenWeightDen := eigenWeightDen_pos
  -- the sums of the ends on the grid: the common factor cancels against the denominator
  have hs := sum_mul_mem_of_intervals_radii_mul_right (W := quarterPeriodWeight 4016)
    (wl := weightLow) (wu := weightUp) (e := fun _ ↦ (e : ℝ)) hc hDr hW hI
    (fun a ha ↦ quarterPeriodWeight_mem_weightLow_weightUp ha)
  simp only [sum_const_mul_absEnd] at hs
  rw [← quarterSumLower_eq, ← quarterSumUpper_eq, ← weightAbsSum_eq] at hs
  -- the radius is not negative
  have he : (0 : ℝ) ≤ e := by
    obtain ⟨F, -, -, h⟩ := hI 0 (by norm_num)
    exact (abs_nonneg _).trans h
  have hA' : (e : ℝ) * ((weightAbsSum : ℝ) / eigenWeightDen) ≤ e * ((A : ℝ) / eigenWeightDen) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hA) hW.le) he
  refine ⟨piScaleLow_le ?_, le_piScaleHigh ?_⟩
  · have hL' : (L : ℝ) / eigenWeightDen / D ≤ (quarterSumLower lo hi : ℝ) / eigenWeightDen / D :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hL) hW.le)
        hDr.le
    rw [sumLowQ]
    push_cast [cast_weightDenQ]
    linarith [hs.1]
  · have hU' : (quarterSumUpper lo hi : ℝ) / eigenWeightDen / D ≤ (U : ℝ) / eigenWeightDen / D :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hU) hW.le)
        hDr.le
    rw [sumHighQ]
    push_cast [cast_weightDenQ]
    linarith [hs.2]

/-! ### The pairings and the mass -/

-- the factor `2^332` of the stored ends is above the default threshold of evaluated powers
set_option exponentiation.threshold 700 in
/-- **A pairing `∫ ⟨R_i, v_raw⟩` between its rational ends.** Let both declarations of every
node `a < 8032` pass with the stored value `S a` (`NodeChecks`), let `capX`, `capY` bound the
stored caps of all nodes, with `capX · capY · 2^80 < 2^639`, and for a field `i` let
`L ≤ quarterSumLower`, `quarterSumUpper ≤ U` for the two interval sums of the ends of its forms
on the grid (`pairingLowGrid`, `pairingHighGrid`), and `weightAbsSum ≤ A`. Then
`pairingLowQ L A capX capY ≤ ∫ ⟨R_i, v_raw⟩ ≤ pairingHighQ U A capX capY`, where
`R_i = (𝓛^U - λ_raw) Φ_i - ∇p_i` is the residual of the stored odd inverse field `i` at the
stored eigenvalue. The fields `0` to `12` are those of the first declaration of a node, `13`
to `24` those of the second. -/
theorem integral_inner_rawResidual_mem {S : ℕ → ℕ} (hc : ∀ a < 2 * 4016, NodeChecks a (S a))
    {capX capY : ℕ} (hX : ∀ a < 2 * 4016, storedCapX (S a) ≤ capX)
    (hY : ∀ a < 2 * 4016, storedCapY (S a) ≤ capY)
    (hfit : (capX : ℤ) * capY * 2 ^ 80 < 2 ^ 639) (i : Fin 25) {L U : ℤ} {A : ℕ}
    (hL : L ≤ quarterSumLower (fun a ↦ pairingLowGrid (S a) i) (fun a ↦ pairingHighGrid (S a) i))
    (hU : quarterSumUpper (fun a ↦ pairingLowGrid (S a) i) (fun a ↦ pairingHighGrid (S a) i) ≤ U)
    (hA : weightAbsSum ≤ A) :
    ((pairingLowQ L A capX capY : ℚ) : ℝ) ≤
        ∫ x, ⟪(rawInverseOdd i).rawResidual profile rawEigenvalue x,
          rawEigenfunction.cartesianVelocity x⟫ ∧
      ∫ x, ⟪(rawInverseOdd i).rawResidual profile rawEigenvalue x,
          rawEigenfunction.cartesianVelocity x⟫ ≤ ((pairingHighQ U A capX capY : ℚ) : ℝ) := by
  -- the record of the field `i` and its place in it
  obtain ⟨j₀, n, j, hF, hc', hj, hij⟩ := exists_fieldsCheck_of_nodeChecks hc i
  obtain rfl : i = ⟨j₀ + j, (Nat.add_lt_add_left hj j₀).trans_le hF⟩ := Fin.ext hij
  obtain ⟨I, hI, hd⟩ := exists_integral_inner_rawResidual_eq_sum hF hc' hX hY hfit hj
  have hI' : ∫ x, ⟪(rawInverseOdd ⟨j₀ + j, (Nat.add_lt_add_left hj j₀).trans_le hF⟩).rawResidual
        profile rawEigenvalue x, rawEigenfunction.cartesianVelocity x⟫ =
      4 * Real.pi * 22 ^ 3 * ∑ a ∈ range (2 * 4016), quarterPeriodWeight 4016 a * I a := by
    convert hI using 1
  rw [hI', pairingLowQ, pairingHighQ]
  -- the stored ends are the ends on the grid times `2^332`
  exact piScale_mem_of_sum (c := ((2 ^ 332 : ℕ) : ℤ)) (by positivity) (by positivity)
    (by push_cast; norm_num) (cast_pairingRadiusQ capX capY) hd hL hU hA

-- the factor `2^180` of the stored ends is near the default threshold of evaluated powers
set_option exponentiation.threshold 700 in
/-- **The mass of the stored eigenfunction between its rational ends.** Let the first
declaration of every node `a < 8032` pass with the stored value `S a`, let `capY` bound the
stored caps of the velocity rows, with `capY² · 2^80 < 2^639`, and let `L ≤ quarterSumLower`,
`quarterSumUpper ≤ U` for the two interval sums of the ends of the forms `⟨V, V⟩` on the grid
(`normLowGrid`, `normHighGrid`), and `weightAbsSum ≤ A`. Then
`massLowQ L A capY ≤ ∫ |v_raw|² ≤ massHighQ U A capY`. -/
theorem integral_inner_cartesianVelocity_mem {S : ℕ → ℕ}
    (hc : ∀ a < 2 * 4016, firstCheck a (S a) = true) {capY : ℕ}
    (hY : ∀ a < 2 * 4016, storedCapY (S a) ≤ capY)
    (hfit : (capY : ℤ) * capY * 2 ^ 80 < 2 ^ 639) {L U : ℤ} {A : ℕ}
    (hL : L ≤ quarterSumLower (fun a ↦ normLowGrid (S a)) (fun a ↦ normHighGrid (S a)))
    (hU : quarterSumUpper (fun a ↦ normLowGrid (S a)) (fun a ↦ normHighGrid (S a)) ≤ U)
    (hA : weightAbsSum ≤ A) :
    ((massLowQ L A capY : ℚ) : ℝ) ≤
        ∫ x, ⟪rawEigenfunction.cartesianVelocity x, rawEigenfunction.cartesianVelocity x⟫ ∧
      ∫ x, ⟪rawEigenfunction.cartesianVelocity x, rawEigenfunction.cartesianVelocity x⟫ ≤
        ((massHighQ U A capY : ℚ) : ℝ) := by
  obtain ⟨I, hI, hd⟩ := exists_integral_inner_cartesianVelocity_eq_sum hc hY hfit
  rw [hI, massLowQ, massHighQ]
  exact piScale_mem_of_sum (c := ((2 ^ 180 : ℕ) : ℤ)) (by positivity) (by positivity)
    (by push_cast; norm_num) (cast_normRadiusQ capY) hd hL hU hA

/-! ### The two criteria -/

/-- **The 25 pairings `⟨E_j, v̄⟩` of (4.87) from kernel sums and comparisons of rational
numbers.** Let both declarations of every node pass with the stored value `S a`, let `capX`,
`capY` bound the stored caps with `capX · capY · 2^80 < 2^639`, let `L j ≤ quarterSumLower`,
`quarterSumUpper ≤ U j` for the two interval sums of the ends on the grid of every field `j < 25`,
and `weightAbsSum ≤ A`, and for every `j` let the two rational ends `pairingLowQ`,
`pairingHighQ` be within `45 · 10⁻⁶` of `μ_j - sourcePairingQ j` and at most `21` in absolute
value. Then `|∫ ⟨E_j, v̄⟩| ≤ 99 · 10⁻⁶` for every raw residual column `E_j` at the stored
eigenvalue: the field `pairings` of `OddMatrix.AuxiliaryEnclosures`. It is
`abs_integral_inner_rawResidualOddAt_vbar_le_of_pairing` with `ρ = 2.001 · 10⁻⁶`, `σ = 21`,
`δ = 45 · 10⁻⁶`. The numbers `L j`, `U j`, `A` are stored bounds: the kernel compares them with
the sums, and the comparisons `ht` read the stored bounds only. -/
theorem abs_integral_inner_rawResidualOddAt_vbar_le_of_nodeChecks {S : ℕ → ℕ}
    (hc : ∀ a < 2 * 4016, NodeChecks a (S a)) {capX capY : ℕ}
    (hX : ∀ a < 2 * 4016, storedCapX (S a) ≤ capX)
    (hY : ∀ a < 2 * 4016, storedCapY (S a) ≤ capY)
    (hfit : (capX : ℤ) * capY * 2 ^ 80 < 2 ^ 639) {L U : ℕ → ℤ} {A : ℕ}
    (hL : ∀ j < 25,
      L j ≤ quarterSumLower (fun a ↦ pairingLowGrid (S a) j) (fun a ↦ pairingHighGrid (S a) j))
    (hU : ∀ j < 25,
      quarterSumUpper (fun a ↦ pairingLowGrid (S a) j) (fun a ↦ pairingHighGrid (S a) j) ≤ U j)
    (hA : weightAbsSum ≤ A)
    (ht : ∀ j : Fin 25,
      (binary64DyadicValue (Data.InverseOdd.multiplier j) - sourcePairingQ j - 45 / 10 ^ 6 ≤
          pairingLowQ (L j) A capX capY ∧
        pairingHighQ (U j) A capX capY ≤
          binary64DyadicValue (Data.InverseOdd.multiplier j) - sourcePairingQ j + 45 / 10 ^ 6) ∧
      (-21 ≤ pairingLowQ (L j) A capX capY ∧ pairingHighQ (U j) A capX capY ≤ 21))
    (j : Fin 25) :
    |∫ x, ⟪rawResidualOddAt rawEigenvalue j x, vbar x⟫| ≤ 99 / 10 ^ 6 := by
  have hm := fun k : Fin 25 ↦
    integral_inner_rawResidual_mem hc hX hY hfit k (hL k k.isLt) (hU k k.isLt) hA
  refine abs_integral_inner_rawResidualOddAt_vbar_le_of_pairing (σ := 21) (δ := 45 / 10 ^ 6)
    OddFields.abs_inv_rawNorm_sub_one_le (fun k ↦ ?_) (fun k ↦ ?_) (by norm_num) j
  · obtain ⟨hl, hu⟩ := hm k
    obtain ⟨-, h3, h4⟩ := ht k
    have h3' := (Rat.cast_le (K := ℝ)).mpr h3
    have h4' := (Rat.cast_le (K := ℝ)).mpr h4
    push_cast at h3' h4'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨hl, hu⟩ := hm k
    obtain ⟨⟨h1, h2⟩, -⟩ := ht k
    have h1' := (Rat.cast_le (K := ℝ)).mpr h1
    have h2' := (Rat.cast_le (K := ℝ)).mpr h2
    push_cast at h1' h2'
    -- the multiplier is the real cast of the dyadic value of its word
    rw [multiplier]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The inverse norm of the stored eigenfunction from kernel sums and two comparisons of
rational numbers.** Let the first declaration of every node pass with the stored value `S a`,
let `capY` bound the stored caps of the velocity rows with `capY² · 2^80 < 2^639`, let
`L ≤ quarterSumLower`, `quarterSumUpper ≤ U` for the two interval sums of the ends of the forms
`⟨V, V⟩` on the grid and `weightAbsSum ≤ A`, and let the two rational ends `massLowQ`,
`massHighQ` of the mass be within `10⁻⁹` of `1`. Then `|‖v_raw‖⁻¹ - 1| ≤ 10⁻⁹`. -/
theorem abs_inv_rawNorm_sub_one_le_of_nodeChecks {S : ℕ → ℕ}
    (hc : ∀ a < 2 * 4016, firstCheck a (S a) = true) {capY : ℕ}
    (hY : ∀ a < 2 * 4016, storedCapY (S a) ≤ capY)
    (hfit : (capY : ℤ) * capY * 2 ^ 80 < 2 ^ 639) {L U : ℤ} {A : ℕ}
    (hL : L ≤ quarterSumLower (fun a ↦ normLowGrid (S a)) (fun a ↦ normHighGrid (S a)))
    (hU : quarterSumUpper (fun a ↦ normLowGrid (S a)) (fun a ↦ normHighGrid (S a)) ≤ U)
    (hA : weightAbsSum ≤ A)
    (ht : 1 - 1 / 10 ^ 9 ≤ massLowQ L A capY ∧ massHighQ U A capY ≤ 1 + 1 / 10 ^ 9) :
    |rawNorm⁻¹ - 1| ≤ 1 / 10 ^ 9 := by
  obtain ⟨hl, hu⟩ := integral_inner_cartesianVelocity_mem hc hY hfit hL hU hA
  have h1 := (Rat.cast_le (K := ℝ)).mpr ht.1
  have h2 := (Rat.cast_le (K := ℝ)).mpr ht.2
  push_cast at h1 h2
  exact abs_inv_rawNorm_sub_one_le_of_mass (by norm_num)
    (abs_le.mpr ⟨by linarith, by linarith⟩)

end NavierStokes.Nonuniqueness.Exact.OddPairing
