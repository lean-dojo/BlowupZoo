/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.GramData
public import DeGregorio.Stability.Refined.Canonical.GramReplay
public import CAS.Continuum.Interval.Rational.FiniteSum
public import CAS.CEGA
public meta import DeGregorio.Stability.Refined.Canonical.GramData
public meta import DeGregorio.Stability.Refined.Canonical.GramReplay
public meta import CAS.Continuum.Interval.Rational.FiniteSum

/-!
# Integrating the canonical refined Gram enclosures

The grouped cells cover the regular part of the interval. Constant interval
enclosures bound each signed integral, and the analytic endpoint estimates
cover the two remaining pieces. The finite premise is successful computation
with all seven intervals contained in the recorded data. Real membership is
transferred to those recorded intervals before integration.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles CAS.Continuum RationalInterval Set MeasureTheory
open _root_.DeGregorio.LinearStability

/-- Multiply a signed cell-density range by the exact cell width. -/
def gramCellIntegralRange (k : ℕ) (box : GramCellBox) (i j : Fin 3 × Bool) :
    RationalInterval :=
  (box.densityRange i j).scaleNonneg
    ((gramCellStart (k + 1) - gramCellStart k : ℕ) / 800) (by positivity)

/-- The sum of the recorded signed integral enclosures on all regular cells. -/
def gramRegularIntegralRange (i j : Fin 3 × Bool) : RationalInterval :=
  RationalInterval.sum Finset.univ
    (fun k : Fin 1026 ↦ gramCellIntegralRange k.val (recordedGramCellBox k.val) i j)

/-- The certified total absolute contribution from the omitted endpoint panels. -/
def gramEndpointError (i j : Fin 3 × Bool) : ℚ :=
  28 / (3 * 800 ^ 3) + (7 / 6) * rightNumeratorResidueBound i * rightNumeratorResidueBound j

/-- The endpoint error is nonnegative for every signed Gram entry. -/
theorem gramEndpointError_nonneg (i j : Fin 3 × Bool) : 0 ≤ gramEndpointError i j := by
  revert i j
  cega [fast]

/-- Add the analytic endpoint error to the regular signed integral enclosure. -/
def gramGlobalIntegralRange (i j : Fin 3 × Bool) : RationalInterval :=
  (gramRegularIntegralRange i j).add
    (ofBounds (-gramEndpointError i j) (gramEndpointError i j)
      (neg_le_self (gramEndpointError_nonneg i j)))

noncomputable section

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)
local notation "W₀" => Refined.boundaryWeight 10 A₀ refinedCoefficientRightDeriv φ
local notation "n₀" => Refined.numerators 10 A₀ refinedCoefficientRightDeriv

private theorem intervalIntegrable_gramDensity (i j : Fin 3 × Bool) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    IntervalIntegrable (fun x ↦ n₀ i x * n₀ j x / W₀ x) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    ((integrableOn_gramDensity i j).mono_set (Ioo_subset_Ioo ha hb))

private theorem gramCell_real_geometry (k : Fin 1026) :
    0 ≤ (gramCellStart k.val : ℝ) / 800 ∧
      (gramCellStart k.val : ℝ) / 800 ≤ (gramCellStart (k.val + 1) : ℝ) / 800 ∧
      (gramCellStart (k.val + 1) : ℝ) / 800 ≤ 10 := by
  obtain ⟨ha, hab, hb, _⟩ := gramCell_geometry k
  have ha' : (1 : ℝ) ≤ gramCellStart k.val := by exact_mod_cast ha
  have hab' : (gramCellStart k.val : ℝ) < gramCellStart (k.val + 1) := by
    exact_mod_cast hab
  have hb' : (gramCellStart (k.val + 1) : ℝ) ≤ 7998 := by exact_mod_cast hb
  constructor
  · positivity
  constructor <;> linarith

/-- An outer box containing a successful cell output encloses the signed integral. -/
private theorem gramCellIntegralRange_mem_of_contained (k : Fin 1026) {box outer : GramCellBox}
    (hbox : gramCellBox k.val = some box) (houter : box.ContainedIn outer)
    (i j : Fin 3 × Bool) :
    (gramCellIntegralRange k.val outer i j).MemReal
      (∫ x in (gramCellStart k.val : ℝ) / 800..(gramCellStart (k.val + 1) : ℝ) / 800,
        n₀ i x * n₀ j x / W₀ x) := by
  obtain ⟨ha, hab, hb⟩ := gramCell_real_geometry k
  have hint := intervalIntegrable_gramDensity i j ha hab hb
  have hdensity {x : ℝ}
      (hx : x ∈ Ioo ((gramCellStart k.val : ℝ) / 800)
        ((gramCellStart (k.val + 1) : ℝ) / 800)) :
      (outer.densityRange i j).MemReal (n₀ i x * n₀ j x / W₀ x) := by
    have hx10 : x ∈ Ioo (0 : ℝ) 10 := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
    obtain ⟨hn, hw⟩ := gramCellBox_sound k hbox hx
    rw [gramDensity_eq_scaled hx10 i j, div_eq_mul_inv]
    exact mul_sound
      (mul_sound (houter.numerator_memReal (hn i)) (houter.numerator_memReal (hn j)))
      (houter.inverseWeight_memReal hw)
  have hwidth :
      (((gramCellStart (k.val + 1) - gramCellStart k.val : ℕ) : ℚ) / 800 : ℚ) =
        (gramCellStart (k.val + 1) : ℚ) / 800 - (gramCellStart k.val : ℚ) / 800 := by
    rw [Nat.cast_sub (gramCell_geometry k).2.1.le]
    cas
  have hlo := intervalIntegral.integral_mono_on_of_le_Ioo hab
    (intervalIntegrable_const (c := ((outer.densityRange i j).lo : ℝ))) hint
    (fun x hx ↦ (hdensity hx).1)
  have hhi := intervalIntegral.integral_mono_on_of_le_Ioo hab hint
    (intervalIntegrable_const (c := ((outer.densityRange i j).hi : ℝ)))
    (fun x hx ↦ (hdensity hx).2)
  rw [intervalIntegral.integral_const] at hlo hhi
  simp only [gramCellIntegralRange, MemReal, scaleNonneg_lo, scaleNonneg_hi, Rat.cast_mul, hwidth,
    Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
  exact ⟨hlo, hhi⟩

/-- The regular-cell bounds sum to an enclosure of the complete regular integral. -/
private theorem gramRegularIntegralRange_mem
    (hcheck : ∀ k : Fin 1026, ∃ box,
      gramCellBox k.val = some box ∧ box.ContainedIn (recordedGramCellBox k.val))
    (i j : Fin 3 × Bool) :
    (gramRegularIntegralRange i j).MemReal
      (∫ x in (1 / 800 : ℝ)..(3999 / 400 : ℝ), n₀ i x * n₀ j x / W₀ x) := by
  have hsum := RationalInterval.sum_sound
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin 1026))) ↦ by
      obtain ⟨box, hbox, houter⟩ := hcheck k
      exact gramCellIntegralRange_mem_of_contained k hbox houter i j)
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k ↦ (gramCellStart k : ℝ) / 800) (n := 1026)
    (fun k hk ↦ by
      obtain ⟨ha, hab, hb⟩ := gramCell_real_geometry ⟨k, hk⟩
      exact intervalIntegrable_gramDensity i j ha hab hb)
  rw [← Fin.sum_univ_eq_sum_range] at hadj
  rw [hadj] at hsum
  norm_num [gramCellStart] at hsum
  exact hsum

/-- Successful containment in every recorded cell bounds the full improper Gram integral. -/
theorem gramGlobalIntegralRange_mem
    (hcheck : ∀ k : Fin 1026, ∃ box,
      gramCellBox k.val = some box ∧ box.ContainedIn (recordedGramCellBox k.val))
    (i j : Fin 3 × Bool) :
    (gramGlobalIntegralRange i j).MemReal
      (∫ x in Ioo (0 : ℝ) 10, n₀ i x * n₀ j x / W₀ x) := by
  have ho := abs_integral_gramDensity_origin_le i j
  have hr := abs_integral_gramDensity_right_le i j
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 800)] at ho
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (3999 / 400 : ℝ) ≤ 10)] at hr
  have herror :
      |(∫ x in (0 : ℝ)..(1 / 800 : ℝ), n₀ i x * n₀ j x / W₀ x) +
        (∫ x in (3999 / 400 : ℝ)..(10 : ℝ), n₀ i x * n₀ j x / W₀ x)| ≤
        (gramEndpointError i j : ℝ) := by
    apply (abs_add_le _ _).trans
    convert add_le_add ho hr using 1
    simp only [gramEndpointError, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_ofNat]
  have he := abs_le.mp herror
  have hmem := add_sound (gramRegularIntegralRange_mem hcheck i j)
    (show (ofBounds (-gramEndpointError i j) (gramEndpointError i j)
      (neg_le_self (gramEndpointError_nonneg i j))).MemReal
        ((∫ x in (0 : ℝ)..(1 / 800 : ℝ), n₀ i x * n₀ j x / W₀ x) +
          (∫ x in (3999 / 400 : ℝ)..(10 : ℝ), n₀ i x * n₀ j x / W₀ x)) from
      ⟨by simpa only [ofBounds, Rat.cast_neg] using he.1, he.2⟩)
  have h01 := intervalIntegrable_gramDensity i j (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 800) (by norm_num : (1 / 800 : ℝ) ≤ 10)
  have h12 := intervalIntegrable_gramDensity i j (by norm_num : (0 : ℝ) ≤ 1 / 800)
    (by norm_num : (1 / 800 : ℝ) ≤ 3999 / 400) (by norm_num : (3999 / 400 : ℝ) ≤ 10)
  have h23 := intervalIntegrable_gramDensity i j (by norm_num : (0 : ℝ) ≤ 3999 / 400)
    (by norm_num : (3999 / 400 : ℝ) ≤ 10) le_rfl
  have hwhole :
      (∫ x in (1 / 800 : ℝ)..(3999 / 400 : ℝ), n₀ i x * n₀ j x / W₀ x) +
        ((∫ x in (0 : ℝ)..(1 / 800 : ℝ), n₀ i x * n₀ j x / W₀ x) +
          (∫ x in (3999 / 400 : ℝ)..(10 : ℝ), n₀ i x * n₀ j x / W₀ x)) =
        ∫ x in Ioo (0 : ℝ) 10, n₀ i x * n₀ j x / W₀ x := by
    rw [← add_assoc, add_comm
      (∫ x in (1 / 800 : ℝ)..(3999 / 400 : ℝ), n₀ i x * n₀ j x / W₀ x),
      intervalIntegral.integral_add_adjacent_intervals h01 h12,
      intervalIntegral.integral_add_adjacent_intervals (h01.trans h12) h23,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 10),
      integral_Ioc_eq_integral_Ioo]
  rw [hwhole] at hmem
  exact hmem

end

end DeGregorio.Stability.Refined.Canonical
