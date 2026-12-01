/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.ColumnSums
public import NavierStokes.Nonuniqueness.Exact.OddFields.StageCoefs
public import NavierStokes.Nonuniqueness.Exact.Trial.MassRows
public import NavierStokes.Nonuniqueness.Exact.Construction.Harmonics
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Legendre.ZonalBernstein
public import CAS.Numerics.WeightedAbsSums

/-!
# The six tables of a stored odd field at the nodes of the mass rule, from rounded rows

## Motivation

(4.81) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) follows from
approximations of the six weighted tables of the 25 odd inverse fields at the nodes of the mass
rule (`integral_inner_sum_le_rowGramOf`, `MassRows.lean`). The kernel computes rounded first-stage
rows (`Exact/OddFields/StagePrograms.lean`). How far are the node values that these rows stand
for from the tables?

## The idea

A table at a node is a sum over the spherical columns of a column sum times an angular part
(`massNodeValue_eq_sum`). The column sum is the sum of the terms of the first stage: each term
is a numerator of the radial or swirl array times the number `stageMode`, up to the scale
`stageScale` (`sum_stageData_mul_stageMode`). So a table is a separable sum, and the bound of a
separable sum from a rounded first stage, which the even family uses
(`FiniteRank.abs_sepSum_sub_roundRow_le`), applies with the terms of this layout: the words are
within `stageWeight / 2^62` of the numbers, the angular parts are at most `2l + 1 ≤ 299`, and
the scaled angular parts at most `2¹⁰`.

The error of the words is multiplied by the sum `σ` of the absolute values of the scaled
coefficients of a component, over the 150 columns and the terms of the first stage. The bound
of each of the at most 90,000 numerators by one number `d` gives `σ ≤ 150 · 600 · 2¹⁰ d / 2^D`,
which is far above the sum for stored fields whose coefficients decay. So the bound is stated
with `σ` (`partNodeErrorOf`), and `σ` may come from the data: a scaled coefficient is at most
`2¹⁰ / 2^D` times its numerator in absolute value, and the kernel adds the absolute values of
the numerators of the 300 radial and of the 300 swirl rows (`stageAbsSum`). The terms of the
radial and of the polar component are the radial rows cut into the column `0` and the columns
`l ≥ 1`, so their numerators are those of the radial rows, each once.

## Main results

* `abs_columnAngular_le` (scope: all `L`, all columns, all `θ`): the angular parts are at most
  `1`, `2l + 1`, `1`.
* `sum_stageData_mul_stageMode` (all stored odd fields with 300 by 150 modes and data rows
  `FieldRows`, all components, columns and rows of the mass rule): the column sums from the
  terms of the first stage.
* `partNodeErrorOf`, `abs_massNodeValue_sub_roundedPartV_le_of_sum` (all families of such
  fields, all grids `2^-D`, all widths `w = r + 127` with `1 ≤ r ≤ D`, all bounds `d` that meet
  the two fit conditions, every literal of sound words, every bound `σ` of the sums of the
  absolute scaled coefficients of the three components of a field): every table at every node
  of the mass rule is within `partNodeErrorOf σ (D - r)` of the node value of the rounded rows
  `rowStage`.
* `partNodeError`, `partNodeError_eq`, `abs_massNodeValue_sub_roundedPartV_le` (the same
  scope, without `σ`): the bound `partNodeError D r d` from the bound `d` of every numerator,
  a case of the theorem with `σ` (`sum_sum_abs_signedSlot_stageData_div_le`, with
  `abs_div_stageScale_mul_le` and `stageCount_le_two_mul`).
* `sum_abs_signedSlot_stageData` (all widths, all `M`, all rows, all components, all columns):
  the absolute numerators of a column of the first-stage data are those of the column of the
  radial or of the swirl rows, each once.
* `stageAbsSum`, `stageAbsSumCheck`, `cast_stageAbsSum`, `sum_sum_abs_signedSlot_stageData_eq`,
  `stageAbsSum_le_of_stageAbsSumCheck` (all widths, all rows, all components): the kernel
  program for the sum of the absolute numerators of the first-stage data, its check against a
  bound `S`, the double sum it computes, and what a passing check gives.
* `sum_sum_abs_signedSlot_stageData_div_le_of_stageAbsSumCheck` (all widths, rows, components
  and grids, for rows that pass `stageAbsSumCheck w S`): `σ = 2¹⁰ S / 2^D` is a bound of the
  sums. With the theorem with `σ`, every table of such a field is within
  `partNodeErrorOf (2¹⁰ S / 2^D) (D - r)` of the node value of the rounded rows; the instance
  applies the two together.
* `roundedPartV_congr` (all grids, all rows, all tables and nodes): the node value of rounded
  rows depends on the rows of the field only.

## Relations

The tables at the nodes and the column sums are `massNodeValue_eq_sum`, `columnValue_one_eq`,
`four_mul_radialDivergence_radialMode`, `radialModeDerivative_pi_div_two` (`ColumnSums.lean`);
the slots of the data rows are `signedSlot_stageData`, `stageData_lt`,
`natAbs_signedSlot_stageData_le` (`StageSlots.lean`), the numbers of the terms
`abs_stageCoef_sub_le`, `abs_stageMode_le`, `natAbs_stageCoef_sub_le` (`StageCoefs.lean`). The
bounds of the angular parts are PDEAtlas's
`abs_zonalHarmonic_le_one` and `abs_iteratedDeriv_zonalHarmonicDeriv_le` (staged in
`Upstream/PDEAtlas/Analysis/SpecialFunctions/Legendre/ZonalBernstein.lean`) through
`Construction.eigenScalarAngularBasis_eq_zonalHarmonic`,
`eigenPolarAngularBasis_eq_neg_zonalHarmonicDeriv` (`Exact/Construction/Harmonics.lean`). The
fit of the first stage is SymLean's `natAbs_signedSlot_firstStage_le`. The statement is the
hypothesis `hδ` of `OddFields.integral_inner_sum_le_rowGramOf` (`MassRows.lean`); its even twin
is `FiniteRank.abs_massNodeValue_sub_roundedNodeV_le` (`Exact/Trial/MassRows.lean`). The
program `stageAbsSum` is SymLean's `CAS.Numerics.weightedAbsSum` with the weights `1`
(`CAS/Numerics/WeightedAbsSums.lean`, with `weightedAbsSum_eq`); it is defined here and not in
`StagePrograms.lean`, which the kernel families import. The gradient twin of the theorem with
the sum is `abs_sub_gradientStage_slot_le_sum` (`GradientSound.lean`).
`ExactCert/OddFields/MassFinal.lean` uses `abs_massNodeValue_sub_roundedPartV_le` for (4.81).
`ExactCert/OddFields/CoefficientSums.lean` runs `stageAbsSumCheck` on the rows of the November
data and applies `abs_massNodeValue_sub_roundedPartV_le_of_sum` with the bound of a passing
check, `sum_sum_abs_signedSlot_stageData_div_le_of_stageAbsSumCheck`; its node errors
and `roundedPartV_congr` serve the 26 fields of `ExactCert/OddFields/CrossFinal.lean`.

## What stays open

No kernel check is in this module: `stageAbsSumCheck` is stated for all rows, and the checks
of stored rows are in `ExactCert/OddFields/CoefficientSums.lean`. The bound is one number for
all tables of a field. The sum `σ` is taken with the weight `1` for every term: the numbers
`stageMode` are bounded by `stageWeight 300` for all terms, and no sum weighted by the size of
each term is used. The second part of the bound, the two roundings, does not depend on the
data.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics Finset
open NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients
open NavierStokes.Nonuniqueness.FiniteRank
open PDE.Analysis.SpecialFunctions

/-- A component is the radial, the polar or the swirl one. -/
private theorem fin_three_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  revert c
  decide

/-! ### Bounds of the angular parts -/

/-- **The angular parts are bounded**: the zonal harmonic by `1`, its derivative of degree
`2l + 1` by `2l + 1` (Bernstein), the sine by `1`. -/
theorem abs_columnAngular_le (L : ℕ) (c : Fin 3) (l : Fin L) (θ : ℝ) :
    |columnAngular L c l θ| ≤ ![1, 2 * (l : ℝ) + 1, 1] c := by
  fin_cases c
  · change |scalarAngularBasis L l θ| ≤ 1
    rw [Construction.eigenScalarAngularBasis_eq_zonalHarmonic]
    exact abs_zonalHarmonic_le_one _ _
  · change |polarAngularBasis L l θ| ≤ 2 * (l : ℝ) + 1
    rw [Construction.eigenPolarAngularBasis_eq_neg_zonalHarmonicDeriv, abs_neg]
    have h := abs_iteratedDeriv_zonalHarmonicDeriv_le (2 * l.val + 1) 0 θ
    rw [iteratedDeriv_zero, zero_add, pow_one] at h
    exact_mod_cast h
  · change |evenSineMode l θ| ≤ 1
    exact Real.abs_sin_le_one _

/-- The scale of the first stage is not zero. -/
theorem stageScale_ne_zero (c : Fin 3) (l : ℕ) : stageScale c l ≠ 0 := by
  fin_cases c
  · change (1 : ℝ) / 2 ^ 10 ≠ 0
    positivity
  · change -((2 * (l : ℝ) + 1) * (2 * l + 2)) / 2 ^ 9 ≠ 0
    have h : (0 : ℝ) < (2 * (l : ℝ) + 1) * (2 * l + 2) := by positivity
    exact div_ne_zero (neg_ne_zero.mpr h.ne') (by positivity)
  · change (1 : ℝ) / 2 ^ 10 ≠ 0
    positivity

/-- The inverse of the scale of the first stage is at most `2¹⁰`. -/
theorem one_div_abs_stageScale_le (c : Fin 3) (l : ℕ) : 1 / |stageScale c l| ≤ 2 ^ 10 := by
  fin_cases c
  · change 1 / |(1 : ℝ) / 2 ^ 10| ≤ 2 ^ 10
    rw [abs_of_pos (by positivity)]
    norm_num
  · change 1 / |-((2 * (l : ℝ) + 1) * (2 * l + 2)) / 2 ^ 9| ≤ 2 ^ 10
    have h : (2 : ℝ) ≤ (2 * (l : ℝ) + 1) * (2 * l + 2) := by
      have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith
    rw [neg_div, abs_neg, abs_of_pos (by positivity), one_div_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  · change 1 / |(1 : ℝ) / 2 ^ 10| ≤ 2 ^ 10
    rw [abs_of_pos (by positivity)]
    norm_num

/-- A number over the scale of the first stage times `2^D` is at most `2¹⁰ / 2^D` times the
number in absolute value, for every component, column and `D`: the inverse of the scale is at
most `2¹⁰` (`one_div_abs_stageScale_le`). -/
theorem abs_div_stageScale_mul_le (c : Fin 3) (l : ℕ) (x : ℝ) (D : ℕ) :
    |x / (stageScale c l * 2 ^ D)| ≤ |x| * (2 ^ 10 / 2 ^ D) := by
  have h2 := one_div_abs_stageScale_le c l
  have h3 : (0 : ℝ) < |stageScale c l| := abs_pos.mpr (stageScale_ne_zero c l)
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ D)]
  calc |x| / (|stageScale c l| * 2 ^ D) = |x| / 2 ^ D * (1 / |stageScale c l|) := by
        field_simp
    _ ≤ |x| / 2 ^ D * 2 ^ 10 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = |x| * (2 ^ 10 / 2 ^ D) := by ring

/-- The mask of a part is `0` or `1`. -/
theorem abs_partMask_le_one (i : Fin 2) (c : Fin 3) (l : ℕ) : |partMask i c l| ≤ 1 := by
  unfold partMask
  split_ifs <;> norm_num

/-- **The scaled angular parts are at most `2¹⁰`.** -/
theorem abs_partPhi_le (p : Fin 2 × Fin 3) (l : Fin 150) (θ : ℝ) :
    |partPhi 150 p l θ| ≤ 2 ^ 10 := by
  obtain ⟨i, c⟩ := p
  have hm := abs_partMask_le_one i c l
  have hA := abs_columnAngular_le 150 c l θ
  have hs := stageScale_ne_zero c l
  have key : |columnAngular 150 c l θ| / |stageScale c (l : ℕ)| ≤ 2 ^ 10 := by
    rw [div_le_iff₀ (abs_pos.mpr hs)]
    rcases fin_three_cases c with rfl | rfl | rfl
    · have h1 : |stageScale 0 (l : ℕ)| = 1 / 2 ^ 10 := by
        change |(1 : ℝ) / 2 ^ 10| = 1 / 2 ^ 10
        exact abs_of_pos (by positivity)
      have hA' : |columnAngular 150 0 l θ| ≤ 1 := hA
      rw [h1]
      linarith
    · have h1 : |stageScale 1 (l : ℕ)| =
          (2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2) / 2 ^ 9 := by
        change |-((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2)) / 2 ^ 9| = _
        rw [neg_div, abs_neg, abs_of_pos (by positivity)]
      have hA' : |columnAngular 150 1 l θ| ≤ 2 * ((l : ℕ) : ℝ) + 1 := hA
      have hl : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [h1]
      refine hA'.trans ?_
      have e : (2 : ℝ) ^ 10 * ((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2) / 2 ^ 9) =
          2 * ((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2)) := by ring
      rw [e]
      nlinarith
    · have h1 : |stageScale 2 (l : ℕ)| = 1 / 2 ^ 10 := by
        change |(1 : ℝ) / 2 ^ 10| = 1 / 2 ^ 10
        exact abs_of_pos (by positivity)
      have hA' : |columnAngular 150 2 l θ| ≤ 1 := hA
      rw [h1]
      linarith
  calc |partPhi 150 (i, c) l θ|
      = |partMask i c l| * (|columnAngular 150 c l θ| / |stageScale c (l : ℕ)|) := by
        rw [partPhi, abs_div, abs_mul, mul_div_assoc]
    _ ≤ 1 * 2 ^ 10 := mul_le_mul hm key (by positivity) (by norm_num)
    _ = 2 ^ 10 := one_mul _

/-! ### The numbers of the terms at a row of the mass rule -/

/-- The node `2a` of the words of the rule 606 is the node `a` of the mass rule. -/
private theorem node_eq (a : ℕ) :
    (((2 * a : ℕ) : ℝ)) * Real.pi / (2 * ((606 : ℕ) : ℝ)) = (a : ℝ) * Real.pi / (2 * 303) := by
  push_cast
  ring

/-- The flag of the last row. -/
private theorem beq_last {a : ℕ} : Nat.beq a 303 = decide (a = 303) := by
  by_cases h : a = 303
  · subst h
    rfl
  · rw [decide_eq_false h]
    exact Bool.eq_false_iff.mpr fun hb ↦ h (Nat.eq_of_beq_eq_true hb)

/-- **The column sums at a row of the mass rule from the terms of the first stage.** For a
field with data rows `FieldRows`, every component `c`, column `l` and row `a`: the sum over the
terms `k` of the signed slot `l` of the data row over `stageScale c l · 2^D`, times the number
`stageMode` of the term, is the column sum `massColumn c l a`. The terms `k < 300` carry the
columns `l ≥ 1` and the terms `k ≥ 300` the column `0`; the polar sum uses the divergence of
the radial modes. -/
theorem sum_stageData_mul_stageMode {B : CandidateCoefficients 300 150} {D w d : ℕ}
    {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (c : Fin 3) (l : Fin 150)
    (a : Fin 304) :
    ∑ k : Fin (stageCount 300 c),
        (signedSlot w l (stageData w 300 rad sw c k) : ℝ) / (stageScale c l * 2 ^ D) *
          stageMode 606 300 (2 * a) (Nat.beq a 303) c k = B.massColumn c l a := by
  have h2D : (2 : ℝ) ^ D ≠ 0 := by positivity
  have hrad : ∀ m : Fin 300, (signedSlot w l (rad m) : ℝ) = 2 ^ D * B.radial m l := fun m ↦ by
    rw [hB.rad_eq m l]
    field_simp
  have hsw : ∀ m : Fin 300, (signedSlot w l (sw m) : ℝ) = 2 ^ D * B.swirl m l := fun m ↦ by
    rw [hB.sw_eq m l]
    field_simp
  have hnode := node_eq a
  rw [beq_last]
  rcases fin_three_cases c with rfl | rfl | rfl
  · -- radial: the two branches
    change ∑ k : Fin (2 * 300), (signedSlot w l (stageData w 300 rad sw 0 k) : ℝ) /
      (1 / 2 ^ 10 * 2 ^ D) * stageMode 606 300 (2 * a) (decide ((a : ℕ) = 303)) 0 k = _
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (signedSlot w l (stageData w 300 rad sw 0 k) : ℝ) /
      (1 / 2 ^ 10 * 2 ^ D) * stageMode 606 300 (2 * a) (decide ((a : ℕ) = 303)) 0 k) (2 * 300),
      two_mul, sum_range_add]
    have hlate : ∀ k < 300, signedSlot w l (stageData w 300 rad sw 0 k) =
        if (l : ℕ) = 0 then 0 else signedSlot w l (rad k) := fun k hk ↦ by
      rw [signedSlot_stageData (c := 0) l.isLt,
        ite_eq_right (by norm_num), ite_eq_left hk]
    have hfirst : ∀ k < 300, signedSlot w l (stageData w 300 rad sw 0 (300 + k)) =
        if (l : ℕ) = 0 then signedSlot w 0 (rad k) else 0 := fun k hk ↦ by
      rw [signedSlot_stageData (c := 0) l.isLt,
        ite_eq_right (by norm_num), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have hmode : ∀ k < 300, stageMode 606 300 (2 * a) (decide ((a : ℕ) = 303)) 0 k =
        (if (a : ℕ) = 303 then radialModeDerivative 1 k (Real.pi / 2)
          else radialMode 1 k ((a : ℕ) * Real.pi / (2 * 303))) / 2 ^ 10 := fun k hk ↦ by
      rw [radialModeDerivative_pi_div_two, ← hnode]
      by_cases ha : (a : ℕ) = 303
      · simp only [stageMode, ha, decide_true, hk, or_true, ↓reduceIte, OfNat.zero_ne_ofNat,
          one_ne_zero, zero_ne_one]
      · simp only [stageMode, ha, decide_false, hk, or_true, ↓reduceIte, OfNat.zero_ne_ofNat,
          one_ne_zero, zero_ne_one, radialMode, evenSineMode, Bool.false_eq_true]
    have hmode' : ∀ k < 300, stageMode 606 300 (2 * a) (decide ((a : ℕ) = 303)) 0 (300 + k) =
        (if (a : ℕ) = 303 then radialModeDerivative 0 k (Real.pi / 2)
          else radialMode 0 k ((a : ℕ) * Real.pi / (2 * 303))) / 2 ^ 10 := fun k hk ↦ by
      have hk' : ¬ 300 + k < 300 := by omega
      rw [radialModeDerivative_pi_div_two, ← hnode]
      by_cases ha : (a : ℕ) = 303
      · simp only [stageMode, ha, decide_true, hk', or_false, ↓reduceIte, OfNat.zero_ne_ofNat,
          zero_ne_one, Nat.add_sub_cancel_left]
      · simp only [stageMode, ha, decide_false, hk', or_false, ↓reduceIte, OfNat.zero_ne_ofNat,
          zero_ne_one, Nat.add_sub_cancel_left, radialMode, oddCosineMode, Bool.false_eq_true]
    have hrhs : B.massColumn 0 l a = ∑ m : Fin 300, B.radial m l *
        (if (a : ℕ) = 303 then radialModeDerivative l m (Real.pi / 2)
          else radialMode l m ((a : ℕ) * Real.pi / (2 * 303))) := by
      unfold massColumn
      split_ifs with ha
      · rfl
      · change radialEvaluation 300 l _ (fun m ↦ B.radial m l) = _
        simp only [radialEvaluation, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hrhs, ← Fin.sum_univ_eq_sum_range (fun k ↦
        (signedSlot w l (stageData w 300 rad sw 0 k) : ℝ) /
        (1 / 2 ^ 10 * 2 ^ D) * stageMode 606 300 (2 * a) (decide ((a : ℕ) = 303)) 0 k) 300,
      ← Fin.sum_univ_eq_sum_range (fun k ↦
        (signedSlot w l (stageData w 300 rad sw 0 (300 + k)) : ℝ) /
        (1 / 2 ^ 10 * 2 ^ D) * stageMode 606 300 (2 * a) (decide ((a : ℕ) = 303)) 0 (300 + k)) 300,
      ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [hlate m m.isLt, hfirst m m.isLt, hmode m m.isLt, hmode' m m.isLt]
    by_cases hl0 : (l : ℕ) = 0
    · have hl' : l = ⟨0, by norm_num⟩ := Fin.ext hl0
      have hr := hrad m
      rw [hl'] at hr ⊢
      simp only [↓reduceIte, Int.cast_zero, zero_div, zero_mul, zero_add]
      rw [hr]
      field_simp
    · have hr := hrad m
      have h1 : radialMode l m = radialMode 1 m := by
        rw [radialMode_of_ne_zero hl0, radialMode_of_ne_zero one_ne_zero]
      have h2 : radialModeDerivative l m (Real.pi / 2) =
          radialModeDerivative 1 m (Real.pi / 2) := by
        simp only [radialModeDerivative, hl0, one_ne_zero, ↓reduceIte]
      simp only [hl0, ↓reduceIte, Int.cast_zero, zero_div, zero_mul, add_zero]
      rw [hr, h1, h2]
      field_simp
  · -- polar: the radial rows against the divergence of the modes
    change ∑ k : Fin (2 * 300), (signedSlot w l (stageData w 300 rad sw 1 k) : ℝ) /
      (-((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2)) / 2 ^ 9 * 2 ^ D) *
        stageMode 606 300 (2 * a) (decide ((a : ℕ) = 303)) 1 k = _
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (signedSlot w l (stageData w 300 rad sw 1 k) : ℝ) /
      (-((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2)) / 2 ^ 9 * 2 ^ D) *
        stageMode 606 300 (2 * a) (decide ((a : ℕ) = 303)) 1 k) (2 * 300),
      two_mul, sum_range_add]
    have hlate : ∀ k < 300, signedSlot w l (stageData w 300 rad sw 1 k) =
        if (l : ℕ) = 0 then 0 else signedSlot w l (rad k) := fun k hk ↦ by
      rw [signedSlot_stageData (c := 1) l.isLt,
        ite_eq_right (by norm_num), ite_eq_left hk]
    have hfirst : ∀ k < 300, signedSlot w l (stageData w 300 rad sw 1 (300 + k)) =
        if (l : ℕ) = 0 then signedSlot w 0 (rad k) else 0 := fun k hk ↦ by
      rw [signedSlot_stageData (c := 1) l.isLt,
        ite_eq_right (by norm_num), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have hmode : ∀ k < 300, stageMode 606 300 (2 * a) (decide ((a : ℕ) = 303)) 1 k =
        (if (a : ℕ) = 303 then 0
          else fourDivergence false k ((a : ℕ) * Real.pi / (2 * 303))) / 2 ^ 11 := fun k hk ↦ by
      rw [← hnode]
      by_cases ha : (a : ℕ) = 303
      · simp only [stageMode, ha, decide_true, ↓reduceIte, zero_div]
      · simp only [stageMode, ha, decide_false, hk, ↓reduceIte, Bool.false_eq_true]
    have hmode' : ∀ k < 300, stageMode 606 300 (2 * a) (decide ((a : ℕ) = 303)) 1 (300 + k) =
        (if (a : ℕ) = 303 then 0
          else fourDivergence true k ((a : ℕ) * Real.pi / (2 * 303))) / 2 ^ 11 := fun k hk ↦ by
      have hk' : ¬ 300 + k < 300 := by omega
      rw [← hnode]
      by_cases ha : (a : ℕ) = 303
      · simp only [stageMode, ha, decide_true, ↓reduceIte, zero_div]
      · simp only [stageMode, ha, decide_false, hk', ↓reduceIte, Bool.false_eq_true,
          Nat.add_sub_cancel_left]
    have hrhs : B.massColumn 1 l a = ∑ m : Fin 300, B.radial m l *
        (if (a : ℕ) = 303 then 0
          else -(angularEigenvalue l)⁻¹ * (fourDivergence (decide ((l : ℕ) = 0)) m
            ((a : ℕ) * Real.pi / (2 * 303)) / 4)) := by
      unfold massColumn
      split_ifs with ha
      · change (0 : ℝ) = _
        simp only [mul_zero, sum_const_zero]
      · rw [B.columnValue_one_eq l, mul_sum]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [← four_mul_radialDivergence_radialMode]
        ring
    rw [hrhs, ← Fin.sum_univ_eq_sum_range (fun k ↦
        (signedSlot w l (stageData w 300 rad sw 1 k) : ℝ) /
        (-((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2)) / 2 ^ 9 * 2 ^ D) *
          stageMode 606 300 (2 * a) (decide ((a : ℕ) = 303)) 1 k) 300,
      ← Fin.sum_univ_eq_sum_range (fun k ↦
        (signedSlot w l (stageData w 300 rad sw 1 (300 + k)) : ℝ) /
        (-((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2)) / 2 ^ 9 * 2 ^ D) *
          stageMode 606 300 (2 * a) (decide ((a : ℕ) = 303)) 1 (300 + k)) 300,
      ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [hlate m m.isLt, hfirst m m.isLt, hmode m m.isLt, hmode' m m.isLt]
    have hμ : angularEigenvalue l = (2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2) := rfl
    have hμ0 : (0 : ℝ) < (2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2) := by positivity
    rw [hμ]
    by_cases hl0 : (l : ℕ) = 0
    · have hl' : l = ⟨0, by norm_num⟩ := Fin.ext hl0
      have hr := hrad m
      rw [hl'] at hr ⊢
      simp only [↓reduceIte, Int.cast_zero, zero_div, zero_mul, zero_add, decide_true]
      rw [hr]
      split_ifs
      · simp only [zero_div, mul_zero]
      · field_simp
        ring
    · have hr := hrad m
      simp only [hl0, ↓reduceIte, Int.cast_zero, zero_div, zero_mul, add_zero, decide_false]
      rw [hr]
      split_ifs
      · simp only [zero_div, mul_zero]
      · field_simp
        ring
  · -- swirl
    change ∑ k : Fin 300, (signedSlot w l (stageData w 300 rad sw 2 k) : ℝ) /
      (1 / 2 ^ 10 * 2 ^ D) * stageMode 606 300 (2 * a) (decide ((a : ℕ) = 303)) 2 k = _
    have hrhs : B.massColumn 2 l a = ∑ m : Fin 300, B.swirl m l *
        (if (a : ℕ) = 303 then (2 * ((m : ℕ) : ℝ) + 2) *
            Real.cos ((2 * ((m : ℕ) : ℝ) + 2) * (Real.pi / 2))
          else evenSineMode m ((a : ℕ) * Real.pi / (2 * 303))) := by
      unfold massColumn
      split_ifs with ha <;> rfl
    rw [hrhs]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [signedSlot_stageData (c := 2) l.isLt,
      ite_eq_left rfl, hsw m, ← hnode]
    have hcos : Real.cos ((2 * ((m : ℕ) : ℝ) + 2) * (Real.pi / 2)) = (-1) ^ ((m : ℕ) + 1) := by
      rw [show (2 * ((m : ℕ) : ℝ) + 2) * (Real.pi / 2) = (((m : ℕ) + 1 : ℕ) : ℝ) * Real.pi by
        push_cast; ring]
      exact Real.cos_nat_mul_pi _
    by_cases ha : (a : ℕ) = 303
    · simp only [stageMode, ha, decide_true, true_or, ↓reduceIte, OfNat.ofNat_ne_one, hcos]
      field_simp
    · simp only [stageMode, ha, decide_false, true_or, ↓reduceIte, OfNat.ofNat_ne_one,
        Bool.false_eq_true, evenSineMode]
      field_simp

/-! ### The node error -/

/-- The first stage has at most `2M` terms, for every `M` and every component: `M` for the
swirl and `2M` otherwise (`stageCount_eq`). -/
theorem stageCount_le_two_mul (M c : ℕ) : stageCount M c ≤ 2 * M := by
  rw [stageCount_eq]
  split_ifs <;> omega

/-- The bound of the distance of a table of a stored odd field at a node of the mass rule from
the node value of its rounded first-stage rows on the grid `2^-g`, for a bound `σ` of the sum
of the absolute values of the scaled coefficients of a component: the first term is the error
of the words, with the bound `stageWeight 300` of the numbers of the terms and the bound `299`
of the angular parts, the second the two roundings of the 150 slots against the bound `2¹⁰` of
the scaled angular parts. -/
def partNodeErrorOf (σ : ℝ) (g : ℕ) : ℝ :=
  σ * stageWeight 300 * (1 / 2 ^ 62 * 299) + 150 * 2 ^ 10 * (1 / 2 + 1 / 2 ^ 63) / 2 ^ g

/-- The bound of the distance of a table of a stored odd field at a node of the mass rule from
the node value of its rounded first-stage rows, for data on the grid `2^-D` with numerators of
absolute value at most `d`, rounded by `2^r`: the first term is the error of the words, with
the bound `299` of the angular parts and the bound `2¹⁰` of the inverse scale, the second the
two roundings of the 150 slots against the bound `2¹⁰` of the scaled angular parts. -/
def partNodeError (D r d : ℕ) : ℝ :=
  150 * (600 * ((d : ℝ) / 2 ^ D * 2 ^ 10 * stageWeight 300)) * (1 / 2 ^ 62 * 299) +
    150 * 2 ^ 10 * (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r)

/-- The bound `partNodeError D r d` from one bound `d` of all numerators is `partNodeErrorOf`
on the grid `2^-(D-r)` with the sum at its crude value: each of the at most `150 · 600` scaled
coefficients at `2¹⁰ d / 2^D`. -/
theorem partNodeError_eq (D r d : ℕ) :
    partNodeError D r d =
      partNodeErrorOf (150 * (600 * ((d : ℝ) / 2 ^ D * 2 ^ 10))) (D - r) := by
  unfold partNodeError partNodeErrorOf
  ring

/-- **The six tables of a stored odd field at the nodes of the mass rule, from the rounded
first stage, with the sum of the coefficients.** For fields with data rows `FieldRows` on the
grid `2^-D` in slots of width `w = r + 127`, `1 ≤ r ≤ D`, with a numerator bound `d` that meets
the two fit conditions, a literal of sound words, and a field `j` such that for each of the
three components `c` the sum over the 150 columns `l` and the terms of the first stage of the
absolute values of the scaled coefficients, the signed slots of the data rows over
`stageScale c l · 2^D`, is at most `σ`: every table `p` at every node `(a, b)` is within
`partNodeErrorOf σ (D - r)` of the node value `roundedPartV` of the rows `rowStage`. The proof
writes the table as a separable sum (`massNodeValue_eq_sum`, `sum_stageData_mul_stageMode`) and
applies `abs_sepSum_sub_roundRow_le`, in which the error of the words is the sum of the
absolute scaled coefficients times `stageWeight 300 · 299 / 2^62`. -/
theorem abs_massNodeValue_sub_roundedPartV_le_of_sum {n : ℕ}
    {F : Fin n → CandidateCoefficients 300 150} {D w r d : ℕ} {rad sw : ℕ → ℕ → ℕ}
    (hF : ∀ j, FieldRows (F j) D w d (rad j) (sw j)) {lit : ℕ} (hlit : WordsSound 606 lit)
    (hr : 1 ≤ r) (hrw : r + 127 = w) (hrD : r ≤ D)
    (h₁ : 2 * 600 * ((4 * 300 + 10) * 2 ^ 52) * d < 2 ^ w)
    (h₂ : 600 * ((4 * 300 + 10) * 2 ^ 52) * d < 2 ^ (r + 125)) (j : Fin n) {σ : ℝ}
    (hσ : ∀ c : Fin 3, ∑ l : Fin 150, ∑ m : Fin (stageCount 300 c),
      |(signedSlot w l (stageData w 300 (rad j) (sw j) c m) : ℝ) / (stageScale c l * 2 ^ D)| ≤
        σ)
    (p : Fin 2 × Fin 3) (a : Fin 304) (b : Fin 613) :
    |(F j).massNodeValue p a b - roundedPartV (D - r) (rowStage w r lit rad sw) j p a b| ≤
      partNodeErrorOf σ (D - r) := by
  obtain ⟨i, c⟩ := p
  have hB := hF j
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ((b : ℕ) : ℝ) * Real.pi / (2 * 612) := ⟨_, rfl⟩
  obtain ⟨last, hlast⟩ : ∃ last : Bool, last = Nat.beq a 303 := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, n₁ = stageCount 300 c := ⟨_, rfl⟩
  have hn600 : n₁ ≤ 600 := by
    rw [hn₁]
    exact (stageCount_le_two_mul 300 c).trans (by norm_num)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = (4 * 300 + 10) * 2 ^ 52 := ⟨_, rfl⟩
  rw [← hρ] at h₁ h₂
  set α : ℕ := stageOffset 300 last (Nat.beq c 1) with hα
  set R : ℕ → ℕ := stageCoef 606 300 lit (2 * a) last c with hR
  set Drow : ℕ → ℕ := stageData w 300 (rad j) (sw j) c with hDrow
  set C : Fin n₁ → Fin 150 → ℝ := fun m l ↦
    (signedSlot w l (Drow m) : ℝ) / (stageScale c l * 2 ^ D) with hC
  set A : Fin 2 → ℕ → ℝ := fun _ k ↦ stageMode 606 300 (2 * a) last c k with hA
  set A' : Fin 2 → ℕ → ℝ := fun _ k ↦ (((R k : ℤ) : ℝ) - ((α : ℕ) : ℝ)) / 2 ^ 62 with hA'
  have hkn : ∀ m : ℕ, m < n₁ → m < stageCount 300 c := fun m hm ↦ hn₁ ▸ hm
  -- the hypotheses of the bound of a separable sum
  have hβ1 : ∀ m : Fin n₁, |A 0 m| ≤ stageWeight 300 := fun m ↦
    abs_stageMode_le 606 300 (2 * a) last (hkn m m.isLt)
  have hβ2 : ∀ m : Fin n₁, |A 0 m - A' 0 m| ≤ stageWeight 300 * (1 / 2 ^ 62) := fun m ↦ by
    have h := abs_stageCoef_sub_le (M := 300) (by norm_num : 0 < 606) hlit (2 * a) last
      (hkn m m.isLt)
    rw [abs_sub_comm]
    simp only [hA', hR, hα]
    push_cast at h ⊢
    exact h
  have hT : ∀ l : Fin 150, |partMask i c l * columnAngular 150 c l θ| ≤ 299 := fun l ↦ by
    rw [abs_mul]
    have h1 := abs_partMask_le_one i c l
    have h2 := abs_columnAngular_le 150 c l θ
    have h3 : (![1, 2 * (l : ℝ) + 1, 1] : Fin 3 → ℝ) c ≤ 299 := by
      have hl : ((l : ℕ) : ℝ) ≤ 149 := by exact_mod_cast Nat.le_of_lt_succ l.isLt
      fin_cases c
      · change (1 : ℝ) ≤ 299
        norm_num
      · change 2 * ((l : ℕ) : ℝ) + 1 ≤ 299
        linarith
      · change (1 : ℝ) ≤ 299
        norm_num
    calc |partMask i c l| * |columnAngular 150 c l θ| ≤ 1 * 299 :=
          mul_le_mul h1 (h2.trans h3) (abs_nonneg _) (by norm_num)
      _ = 299 := one_mul _
  have hlam : ∀ l : Fin 150, stageScale c (l : ℕ) ≠ 0 := fun l ↦ stageScale_ne_zero c l
  have hRα : ∀ m < n₁, ((R m : ℤ) - α : ℝ) = 2 ^ 62 * A' 0 m := fun m _ ↦ by
    simp only [hA']
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ 62 ≠ 0)]
  have het : ∀ l : Fin 150, |partMask i c l * columnAngular 150 c l θ -
      stageScale c (l : ℕ) * partPhi 150 (i, c) l θ| ≤ 0 := fun l ↦ by
    have h : partMask i c l * columnAngular 150 c l θ -
        stageScale c (l : ℕ) * partPhi 150 (i, c) l θ = 0 := by
      rw [partPhi]
      have := hlam l
      field_simp
      ring
    rw [h, abs_zero]
  have hD : ∀ m < n₁, Drow m < 2 ^ (w * 150) := fun m hm ↦
    stageData_lt hB.rad_lt hB.sw_lt (hkn m hm)
  have hRb : ∀ m < n₁, ((R m : ℤ) - α).natAbs ≤ (fun _ : ℕ ↦ ρ) m := fun m hm ↦ by
    rw [hρ]
    exact natAbs_stageCoef_sub_le (2 * a) last (hkn m hm)
  have hDb : ∀ m < n₁, ∀ l < 150, (signedSlot w l (Drow m)).natAbs ≤ d := fun m hm l hl ↦
    natAbs_signedSlot_stageData_le hB.rad_le hB.sw_le (hkn m hm) hl
  have hnρ : n₁ * ρ * d ≤ 600 * ρ * d :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn600)
  have h₁' : 2 * (∑ _m ∈ range n₁, ρ) * d < 2 ^ w := by
    rw [sum_const, card_range, smul_eq_mul]
    calc 2 * (n₁ * ρ) * d = 2 * (n₁ * ρ * d) := by ring
      _ ≤ 2 * (600 * ρ * d) := Nat.mul_le_mul_left _ hnρ
      _ = 2 * 600 * ρ * d := by ring
      _ < 2 ^ w := h₁
  have h₁'' : 2 * n₁ * ρ * d < 2 ^ w := by
    calc 2 * n₁ * ρ * d = 2 * (n₁ * ρ * d) := by ring
      _ ≤ 2 * (600 * ρ * d) := Nat.mul_le_mul_left _ hnρ
      _ = 2 * 600 * ρ * d := by ring
      _ < 2 ^ w := h₁
  have hfit : ∀ l < 150,
      (signedSlot w l (packedRowCombination w 150 n₁ α R Drow)).natAbs < 2 ^ (r + 125) :=
    fun l hl ↦ lt_of_le_of_lt
      ((natAbs_signedSlot_firstStage_le hD (fun m hm ↦ hRb m hm) hDb h₁'' hl).trans hnρ) h₂
  have key := abs_sepSum_sub_roundRow_le C (fun X m ↦ X 0 m)
    (fun _ l ↦ partMask i c l * columnAngular 150 c l θ) A A' A (fun _ ↦ stageWeight 300)
    hβ1 hβ2 (T := 299) (et := 0) (Φ := 2 ^ 10) hT (D := D) (w := w) (r := r) (α := α) (d := d)
    (fun l ↦ stageScale c (l : ℕ)) R Drow (fun _ ↦ ρ) (fun _ _ ↦ rfl) hlam hRα
    (fun l ↦ partPhi 150 (i, c) l θ) het (fun l ↦ abs_partPhi_le (i, c) l θ) hD hRb hDb hr hrw hrD
    h₁' hfit
  -- the two sides of the bound are the table and the node value of the rows
  have hval : (F j).massNodeValue (i, c) a b = ∑ l : Fin 150,
      (∑ m : Fin n₁, C m l * A 0 m) * (partMask i c l * columnAngular 150 c l θ) := by
    rw [(F j).massNodeValue_eq_sum (i, c) a b, ← hθ]
    refine sum_congr rfl fun l _ ↦ ?_
    have hcol := sum_stageData_mul_stageMode hB c l a
    rw [← hlast] at hcol
    have hsum : ∑ m : Fin n₁, C m l * A 0 m = (F j).massColumn c l a := by
      rw [← hcol]
      subst hn₁
      rfl
    rw [hsum]
    ring
  have hrow : roundedPartV (D - r) (rowStage w r lit rad sw) j (i, c) a b =
      (∑ l : Fin 150, (massRounded (roundRow w r (packedRowCombination w 150 n₁ α R Drow)) l : ℝ) *
        partPhi 150 (i, c) l θ) / 2 ^ (D - r) := by
    subst hn₁ hlast hθ
    rfl
  rw [hval, hrow]
  refine key.trans ?_
  -- the sum of the coefficients
  have hW : (0 : ℝ) ≤ stageWeight 300 := by
    unfold stageWeight
    positivity
  have hσc : ∑ l : Fin 150, ∑ m : Fin n₁, |C m l| ≤ σ := by
    subst hn₁
    exact hσ c
  have hsum : ∑ l : Fin 150, ∑ m : Fin n₁, |C m l| * stageWeight 300 ≤ σ * stageWeight 300 := by
    calc ∑ l : Fin 150, ∑ m : Fin n₁, |C m l| * stageWeight 300
        = (∑ l : Fin 150, ∑ m : Fin n₁, |C m l|) * stageWeight 300 := by
          simp only [sum_mul]
      _ ≤ σ * stageWeight 300 := mul_le_mul_of_nonneg_right hσc hW
  unfold partNodeErrorOf
  refine add_le_add ?_ (le_of_eq ?_)
  · have e : (1 : ℝ) / 2 ^ 62 * 299 + (1 + 1 / 2 ^ 62) * 0 = 1 / 2 ^ 62 * 299 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hsum (by positivity)
  · rfl

/-- **The crude bound of the sum of the absolute scaled coefficients.** For a field with data
rows `FieldRows` on the grid `2^-D`, whose numerators are at most `d` in absolute value, and
every component `c`: the sum over the 150 columns `l` and the terms of the first stage of the
absolute values of the signed slots of the data rows over `stageScale c l · 2^D` is at most
`150 · 600 · 2¹⁰ d / 2^D`. Each term is at most `2¹⁰ d / 2^D` (`abs_div_stageScale_mul_le`,
`natAbs_signedSlot_stageData_le`), and the first stage has at most 600 terms. -/
theorem sum_sum_abs_signedSlot_stageData_div_le {B : CandidateCoefficients 300 150}
    {D w d : ℕ} {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (c : Fin 3) :
    ∑ l : Fin 150, ∑ m : Fin (stageCount 300 c),
        |(signedSlot w l (stageData w 300 rad sw c m) : ℝ) / (stageScale c l * 2 ^ D)| ≤
      150 * (600 * ((d : ℝ) / 2 ^ D * 2 ^ 10)) := by
  have hterm : ∀ (l : Fin 150) (m : Fin (stageCount 300 c)),
      |(signedSlot w l (stageData w 300 rad sw c m) : ℝ) / (stageScale c l * 2 ^ D)| ≤
        (d : ℝ) / 2 ^ D * 2 ^ 10 := fun l m ↦ by
    have h1 : |((signedSlot w l (stageData w 300 rad sw c m) : ℤ) : ℝ)| ≤ d := by
      have h := natAbs_signedSlot_stageData_le hB.rad_le hB.sw_le m.isLt l.isLt (w := w)
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast h
    calc |(signedSlot w l (stageData w 300 rad sw c m) : ℝ) / (stageScale c l * 2 ^ D)|
        ≤ |(signedSlot w l (stageData w 300 rad sw c m) : ℝ)| * (2 ^ 10 / 2 ^ D) :=
          abs_div_stageScale_mul_le c l _ D
      _ ≤ (d : ℝ) * (2 ^ 10 / 2 ^ D) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (d : ℝ) / 2 ^ D * 2 ^ 10 := by ring
  have hn600 : stageCount 300 c ≤ 600 := (stageCount_le_two_mul 300 c).trans (by norm_num)
  have h600 : ((stageCount 300 c : ℕ) : ℝ) ≤ 600 := by exact_mod_cast hn600
  calc ∑ l : Fin 150, ∑ m : Fin (stageCount 300 c),
        |(signedSlot w l (stageData w 300 rad sw c m) : ℝ) / (stageScale c l * 2 ^ D)|
      ≤ ∑ _l : Fin 150, ∑ _m : Fin (stageCount 300 c), (d : ℝ) / 2 ^ D * 2 ^ 10 :=
        sum_le_sum fun l _ ↦ sum_le_sum fun m _ ↦ hterm l m
    _ = 150 * ((stageCount 300 c : ℕ) * ((d : ℝ) / 2 ^ D * 2 ^ 10)) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 150 * (600 * ((d : ℝ) / 2 ^ D * 2 ^ 10)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h600 (by positivity))
          (by norm_num)

/-- **The six tables of a stored odd field at the nodes of the mass rule, from the rounded
first stage.** For fields with data rows `FieldRows` on the grid `2^-D` in slots of width
`w = r + 127`, `1 ≤ r ≤ D`, with a numerator bound `d` that meets the two fit conditions, every
table `p` at every node `(a, b)` is within `partNodeError D r d` of the node value
`roundedPartV` of the rows `rowStage`. This is the hypothesis `hδ` of the mass bound from rows.
It is `abs_massNodeValue_sub_roundedPartV_le_of_sum` with the crude bound
`sum_sum_abs_signedSlot_stageData_div_le` of the sum of the coefficients (`partNodeError_eq`). -/
theorem abs_massNodeValue_sub_roundedPartV_le {n : ℕ} {F : Fin n → CandidateCoefficients 300 150}
    {D w r d : ℕ} {rad sw : ℕ → ℕ → ℕ} (hF : ∀ j, FieldRows (F j) D w d (rad j) (sw j))
    {lit : ℕ} (hlit : WordsSound 606 lit) (hr : 1 ≤ r) (hrw : r + 127 = w) (hrD : r ≤ D)
    (h₁ : 2 * 600 * ((4 * 300 + 10) * 2 ^ 52) * d < 2 ^ w)
    (h₂ : 600 * ((4 * 300 + 10) * 2 ^ 52) * d < 2 ^ (r + 125))
    (j : Fin n) (p : Fin 2 × Fin 3) (a : Fin 304) (b : Fin 613) :
    |(F j).massNodeValue p a b - roundedPartV (D - r) (rowStage w r lit rad sw) j p a b| ≤
      partNodeError D r d := by
  rw [partNodeError_eq]
  exact abs_massNodeValue_sub_roundedPartV_le_of_sum hF hlit hr hrw hrD h₁ h₂ j
    (fun c ↦ sum_sum_abs_signedSlot_stageData_div_le (hF j) c) p a b

/-! ### The sum of the absolute numerators, from the kernel -/

/-- **The absolute numerators of a column of the first-stage data are those of the rows, each
once.** For every width `w`, every number `M` of radial modes, all rows, every component `c`
and every column `l < 150`: the sum over the terms `k` of the first stage of the absolute
values of the signed slots `l` of the data rows `stageData w M rad sw c k` is the sum over
`m < M` of the absolute values of the signed slots `l` of the rows of the component, `sw m`
for `c = 2` and `rad m` otherwise. For `c ≠ 2` the terms `k < M` carry the columns `l ≥ 1` of
the radial rows and the terms `k ≥ M` the column `0` (`signedSlot_stageData`). -/
theorem sum_abs_signedSlot_stageData (w M : ℕ) (rad sw : ℕ → ℕ) (c : ℕ) {l : ℕ}
    (hl : l < 150) :
    ∑ k ∈ range (stageCount M c), |(signedSlot w l (stageData w M rad sw c k) : ℝ)| =
      ∑ m ∈ range M, |(signedSlot w l (cond (Nat.beq c 2) sw rad m) : ℝ)| := by
  rw [stageCount_eq]
  by_cases hc : c = 2
  · rw [ite_eq_left hc, Nat.beq_eq.mpr hc, Bool.cond_true]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [signedSlot_stageData hl, ite_eq_left hc]
  · rw [ite_eq_right hc, Bool.eq_false_iff.mpr (fun h ↦ hc (Nat.beq_eq.mp h)), Bool.cond_false,
      two_mul, sum_range_add, ← sum_add_distrib]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmM : m < M := mem_range.mp hm
    rw [signedSlot_stageData hl, signedSlot_stageData hl, ite_eq_right hc, ite_eq_right hc,
      ite_eq_left hmM, ite_eq_right (by omega : ¬M + m < M), Nat.add_sub_cancel_left]
    by_cases hl0 : l = 0
    · rw [ite_eq_left hl0, ite_eq_left hl0, hl0, Int.cast_zero, abs_zero, zero_add]
    · rw [ite_eq_right hl0, ite_eq_right hl0, Int.cast_zero, abs_zero, add_zero]

/-- The sum of the absolute values of the numerators of the first-stage data of component `c`:
the 150 signed slots of width `w` of the 300 swirl rows for `c = 2`, of the 300 radial rows
otherwise. It is SymLean's `weightedAbsSum` with the weights `1`: two nested `Nat.rec` sums of
`slotAbs`, which the kernel evaluates. -/
def stageAbsSum (w : ℕ) (rad sw : ℕ → ℕ) (c : ℕ) : ℕ :=
  weightedAbsSum 300 150 w (cond (Nat.beq c 2) sw rad) (fun _ ↦ 1) (fun _ ↦ 1)

/-- The check that the sums for the radial data (`c = 0`) and the swirl data (`c = 2`) are at
most `S`. -/
def stageAbsSumCheck (w S : ℕ) (rad sw : ℕ → ℕ) : Bool :=
  Nat.ble (stageAbsSum w rad sw 0) S && Nat.ble (stageAbsSum w rad sw 2) S

/-- **The program adds the absolute numerators.** For every width, all rows and every
component `c`, `stageAbsSum w rad sw c` is the sum over the 300 rows `m` and the 150 columns
`l` of the absolute values of the signed slots `l` of the rows of the component, `sw m` for
`c = 2` and `rad m` otherwise. By SymLean's `weightedAbsSum_eq`. -/
theorem cast_stageAbsSum (w : ℕ) (rad sw : ℕ → ℕ) (c : ℕ) :
    (stageAbsSum w rad sw c : ℝ) =
      ∑ m ∈ range 300, ∑ l ∈ range 150,
        |(signedSlot w l (cond (Nat.beq c 2) sw rad m) : ℝ)| := by
  rw [stageAbsSum, weightedAbsSum_eq]
  simp only [Nat.cast_one, mul_one]

/-- **The absolute numerators of the first-stage data add up to the program.** For every
width, all rows and every component `c`: the sum over the 150 columns and the terms of the
first stage of the absolute values of the signed slots of the data rows is
`stageAbsSum w rad sw c`. Column by column this is `sum_abs_signedSlot_stageData`, and the
program is the same double sum in the other order (`cast_stageAbsSum`). -/
theorem sum_sum_abs_signedSlot_stageData_eq (w : ℕ) (rad sw : ℕ → ℕ) (c : ℕ) :
    ∑ l : Fin 150, ∑ m : Fin (stageCount 300 c),
        |(signedSlot w l (stageData w 300 rad sw c m) : ℝ)| = (stageAbsSum w rad sw c : ℝ) :=
  calc ∑ l : Fin 150, ∑ m : Fin (stageCount 300 c),
        |(signedSlot w l (stageData w 300 rad sw c m) : ℝ)|
      = ∑ l ∈ range 150, ∑ m ∈ range 300,
          |(signedSlot w l (cond (Nat.beq c 2) sw rad m) : ℝ)| :=
        (Fin.sum_univ_eq_sum_range (fun l ↦ ∑ m : Fin (stageCount 300 c),
          |(signedSlot w l (stageData w 300 rad sw c m) : ℝ)|) 150).trans
          (sum_congr rfl fun l hl ↦ (Fin.sum_univ_eq_sum_range
            (fun k ↦ |(signedSlot w l (stageData w 300 rad sw c k) : ℝ)|)
            (stageCount 300 c)).trans
            (sum_abs_signedSlot_stageData w 300 rad sw c (mem_range.mp hl)))
    _ = ∑ m ∈ range 300, ∑ l ∈ range 150,
          |(signedSlot w l (cond (Nat.beq c 2) sw rad m) : ℝ)| := sum_comm
    _ = (stageAbsSum w rad sw c : ℝ) := (cast_stageAbsSum w rad sw c).symm

/-- **A passing check bounds the sum of every component.** If the rows pass
`stageAbsSumCheck w S`, then `stageAbsSum w rad sw c ≤ S` for every `c`: the check reads the
swirl rows (`c = 2`) and the radial rows (`c = 0`), and every other component reads the radial
rows. -/
theorem stageAbsSum_le_of_stageAbsSumCheck {w S : ℕ} {rad sw : ℕ → ℕ}
    (hS : stageAbsSumCheck w S rad sw = true) (c : ℕ) : stageAbsSum w rad sw c ≤ S := by
  simp only [stageAbsSumCheck, Bool.and_eq_true, Nat.ble_eq] at hS
  by_cases hc : c = 2
  · rw [hc]
    exact hS.2
  · have hb : Nat.beq c 2 = false := Bool.eq_false_iff.mpr (fun h ↦ hc (Nat.beq_eq.mp h))
    have hb0 : Nat.beq 0 2 = false := rfl
    have e : stageAbsSum w rad sw c = stageAbsSum w rad sw 0 := by
      unfold stageAbsSum
      rw [hb, hb0]
    rw [e]
    exact hS.1

/-- **The sum of the absolute scaled coefficients from the check.** If the rows pass
`stageAbsSumCheck w S`, then for every `D` and every component `c` the sum over the 150 columns
`l` and the terms of the first stage of the absolute values of the signed slots of the data
rows over `stageScale c l · 2^D` is at most `2¹⁰ S / 2^D`: a term is at most `2¹⁰ / 2^D` times
the absolute value of its numerator (`abs_div_stageScale_mul_le`), and the numerators add up to
`stageAbsSum w rad sw c ≤ S`. -/
theorem sum_sum_abs_signedSlot_stageData_div_le_of_stageAbsSumCheck {w S : ℕ}
    {rad sw : ℕ → ℕ} (hS : stageAbsSumCheck w S rad sw = true) (D : ℕ) (c : Fin 3) :
    ∑ l : Fin 150, ∑ m : Fin (stageCount 300 c),
        |(signedSlot w l (stageData w 300 rad sw c m) : ℝ) / (stageScale c l * 2 ^ D)| ≤
      2 ^ 10 * (S : ℝ) / 2 ^ D := by
  have hle : (stageAbsSum w rad sw c : ℝ) ≤ S := by
    exact_mod_cast stageAbsSum_le_of_stageAbsSumCheck hS c
  calc ∑ l : Fin 150, ∑ m : Fin (stageCount 300 c),
        |(signedSlot w l (stageData w 300 rad sw c m) : ℝ) / (stageScale c l * 2 ^ D)|
      ≤ ∑ l : Fin 150, ∑ m : Fin (stageCount 300 c),
          |(signedSlot w l (stageData w 300 rad sw c m) : ℝ)| * (2 ^ 10 / 2 ^ D) :=
        sum_le_sum fun l _ ↦ sum_le_sum fun m _ ↦ abs_div_stageScale_mul_le c l _ D
    _ = (∑ l : Fin 150, ∑ m : Fin (stageCount 300 c),
          |(signedSlot w l (stageData w 300 rad sw c m) : ℝ)|) * (2 ^ 10 / 2 ^ D) := by
        simp only [sum_mul]
    _ = (stageAbsSum w rad sw c : ℝ) * (2 ^ 10 / 2 ^ D) := by
        rw [sum_sum_abs_signedSlot_stageData_eq w rad sw c]
    _ ≤ (S : ℝ) * (2 ^ 10 / 2 ^ D) := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 2 ^ 10 * (S : ℝ) / 2 ^ D := by ring

/-! ### The node value depends on the rows of the field -/

/-- **The node value of rounded rows depends on the rows of the field only**: if the rows of
`X` at the field `j` are the rows of `X'` at the field `j'`, then
`roundedPartV g X j p a b = roundedPartV g X' j' p a b`, for all grids, tables and nodes. The
two fields may belong to families of different sizes. -/
theorem roundedPartV_congr {n n' : ℕ} (g : ℕ) {X X' : ℕ → ℕ → ℕ → ℕ} {j : Fin n} {j' : Fin n'}
    (h : ∀ c a, X j c a = X' j' c a) (p : Fin 2 × Fin 3) (a : Fin 304) (b : Fin 613) :
    roundedPartV g X j p a b = roundedPartV g X' j' p a b := by
  simp only [roundedPartV, h]

end NavierStokes.Nonuniqueness.Exact.OddFields
