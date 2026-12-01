/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.LinearAlgebra.WeightedGram
public import DeGregorio.Stability.Refined.Canonical.EndpointNumerators
public import DeGregorio.Stability.Refined.Canonical.NumeratorDomains
import CAS.IntegrationTactic -- shake: keep (cas interval-integral frontend)

/-!
# Certified endpoint contributions to the refined Gram matrix

The first and last two spline panels are handled analytically. The origin
reserve has a fourth-order pole, whereas the numerators have at most simple
poles. At the right endpoint the explicit numerator residues cancel the
second-order reserve pole. The resulting bounds include the complete improper
endpoint integrals.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Set MeasureTheory
open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)
local notation "W₀" => Refined.boundaryWeight 10 A₀ refinedCoefficientRightDeriv φ
local notation "n₀" => Refined.numerators 10 A₀ refinedCoefficientRightDeriv

/-- The six proved vector domains make every signed Gram density integrable. -/
theorem integrableOn_gramDensity (i j : Fin 3 × Bool) :
    IntegrableOn (fun x ↦ n₀ i x * n₀ j x / W₀ x) (Ioo (0 : ℝ) 10) :=
  PDE.Analysis.integrable_mul_div_of_memLp_div_sqrt ae_boundaryWeight_pos
    (memLp_numerators_div_sqrt_boundaryWeight i)
    (memLp_numerators_div_sqrt_boundaryWeight j)

private theorem abs_mul_div_le_of_residues {r a b W c A B : ℝ}
    (hr : r ≠ 0) (hW : 0 < W) (hc : 0 < c) (hcW : c ≤ W * r ^ 2)
    (ha : |r * a| ≤ A) (hb : |r * b| ≤ B) : |a * b / W| ≤ A * B / c := by
  have hden : 0 < W * r ^ 2 := mul_pos hW (sq_pos_of_ne_zero hr)
  have hA : 0 ≤ A := (abs_nonneg _).trans ha
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  calc
    |a * b / W| = |r * a| * |r * b| / (W * r ^ 2) := by
      have heq : a * b / W = (r * a * (r * b)) / (W * r ^ 2) := by
        cas using hr hW
      rw [heq, abs_div, abs_of_pos hden, abs_mul]
    _ ≤ A * B / (W * r ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul ha hb (abs_nonneg _) hA) hden.le
    _ ≤ A * B / c := div_le_div_of_nonneg_left (mul_nonneg hA hB) hc hcW

/-- The first-panel Gram density vanishes at least quadratically at the origin. -/
private theorem abs_gramDensity_le_origin {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 800))
    (i j : Fin 3 × Bool) : |n₀ i x * n₀ j x / W₀ x| ≤ 28 * x ^ 2 := by
  have hx10 : x ∈ Ioo (0 : ℝ) 10 := ⟨hx.1, by linarith [hx.2]⟩
  have hfloor : (1 / 7 : ℝ) ≤ W₀ x * (x ^ 2) ^ 2 := by
    simpa only [← pow_mul] using
      (div_le_iff₀ (pow_pos hx.1 4)).mp (boundaryWeight_origin_floor hx10)
  have hres (k : Fin 3 × Bool) : |x ^ 2 * n₀ k x| ≤ 2 * x := by
    have heq : x ^ 2 * n₀ k x = x * (x * n₀ k x) := by cas
    rw [heq, abs_mul, abs_of_pos hx.1]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (abs_coord_mul_numerators_le_origin hx k) hx.1.le
  have h := abs_mul_div_le_of_residues (pow_ne_zero _ hx.1.ne')
    (boundaryWeight_pos hx10) (by norm_num : (0 : ℝ) < 1 / 7)
    hfloor (hres i) (hres j)
  calc
    _ ≤ (2 * x) * (2 * x) / (1 / 7) := h
    _ = _ := by cas

/-- The endpoint residue bounds control every Gram density on the last two panels. -/
private theorem abs_gramDensity_le_right {x : ℝ} (hx : x ∈ Ico (3999 / 400 : ℝ) 10)
    (i j : Fin 3 × Bool) :
    |n₀ i x * n₀ j x / W₀ x| ≤
      (1400 / 3 : ℝ) * rightNumeratorResidueBound i * rightNumeratorResidueBound j := by
  have hx10 : x ∈ Ioo (0 : ℝ) 10 := ⟨by linarith [hx.1], hx.2⟩
  have hr : 10 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have hfloor : (3 / 1400 : ℝ) ≤ W₀ x * (10 - x) ^ 2 := by
    have h := (div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne))).mp
      (boundaryWeight_endpoint_floor hx10)
    simpa only [sub_sq_comm] using h
  have h := abs_mul_div_le_of_residues hr (boundaryWeight_pos hx10)
    (by norm_num : (0 : ℝ) < 3 / 1400) hfloor
    (abs_sub_mul_numerators_le_right hx i) (abs_sub_mul_numerators_le_right hx j)
  calc
    _ ≤ (rightNumeratorResidueBound i : ℝ) * rightNumeratorResidueBound j /
        (3 / 1400) := h
    _ = _ := by cas

/-- The complete first-panel contribution to any signed Gram entry is tiny. -/
theorem abs_integral_gramDensity_origin_le (i j : Fin 3 × Bool) :
    |∫ x in Ioo (0 : ℝ) (1 / 800), n₀ i x * n₀ j x / W₀ x| ≤
      28 / (3 * 800 ^ 3) := by
  have hsub : Ioo (0 : ℝ) (1 / 800) ⊆ Ioo (0 : ℝ) 10 :=
    Ioo_subset_Ioo le_rfl (by norm_num)
  have hint := (integrableOn_gramDensity i j).mono_set hsub
  have hpoly : IntegrableOn (fun x : ℝ ↦ 28 * x ^ 2) (Ioo (0 : ℝ) (1 / 800)) :=
    (by fun_prop : Continuous (fun x : ℝ ↦ 28 * x ^ 2)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  calc
    _ ≤ ∫ x in Ioo (0 : ℝ) (1 / 800), |n₀ i x * n₀ j x / W₀ x| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioo (0 : ℝ) (1 / 800), 28 * x ^ 2 :=
      setIntegral_mono_on hint.abs hpoly measurableSet_Ioo
        (fun x hx ↦ abs_gramDensity_le_origin hx i j)
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 800)]
      cas

/-- The complete last-two-panel contribution is bounded by the certified residues. -/
theorem abs_integral_gramDensity_right_le (i j : Fin 3 × Bool) :
    |∫ x in Ioo (3999 / 400 : ℝ) 10, n₀ i x * n₀ j x / W₀ x| ≤
      (7 / 6 : ℝ) * rightNumeratorResidueBound i * rightNumeratorResidueBound j := by
  have hsub : Ioo (3999 / 400 : ℝ) 10 ⊆ Ioo (0 : ℝ) 10 :=
    Ioo_subset_Ioo (by norm_num) le_rfl
  have hint := (integrableOn_gramDensity i j).mono_set hsub
  have hc : IntegrableOn (fun _ : ℝ ↦
      (1400 / 3 : ℝ) * rightNumeratorResidueBound i * rightNumeratorResidueBound j)
      (Ioo (3999 / 400 : ℝ) 10) := integrableOn_const measure_Ioo_lt_top.ne
  calc
    _ ≤ ∫ x in Ioo (3999 / 400 : ℝ) 10, |n₀ i x * n₀ j x / W₀ x| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _x in Ioo (3999 / 400 : ℝ) 10,
        (1400 / 3 : ℝ) * rightNumeratorResidueBound i * rightNumeratorResidueBound j :=
      setIntegral_mono_on hint.abs hc measurableSet_Ioo
        (fun x hx ↦ abs_gramDensity_le_right ⟨hx.1.le, hx.2⟩ i j)
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (3999 / 400 : ℝ) ≤ 10),
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      cas

end DeGregorio.Stability.Refined.Canonical
