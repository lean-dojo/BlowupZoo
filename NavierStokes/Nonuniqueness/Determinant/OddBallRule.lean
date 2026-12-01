/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.OddBallRemainder
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallRule

/-!
# The ball energy of `q_a - T_a` for the odd fields by the radial rule

The odd analogue of `FiniteRank.abs_integral_ball_evenTable_sub_le`. The radial rule with `40`
panels on `[0, 32]` integrates the energy of the compensated odd field less the frozen table:
for node values `y` within `e` of `r² ∫₀^π ‖q_a - T_a‖² (point r θ 0) sin θ` at the nodes `r`,
`|∫_{B(0,32)} ‖q_a - T_a‖² - 2π V(y)| ≤ 2π (∑ₚ (32/40/2) ∑ᵢ |wᵢ| e p i + 2 · 10⁻¹¹)`
(**`abs_integral_ball_oddTable_sub_le`**), with the rule value `V` and the remainder of the
derivative bounds `5 · 10¹¹⁹` and `3 · 10¹³` (`abs_iteratedDeriv_oddTableRadial_le`), at most
`2 · 10⁻¹¹` (`oddTable_remainder_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open MeasureTheory Set Metric Real Finset PDE.Analysis PDE.CoordinateSystems.Spherical
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Ball CAS.Continuum
open NavierStokes.Nonuniqueness.FiniteRank (panelNode_mem_Ioo)
open scoped ContDiff

/-- The remainder terms of the rule for the energy of `q_a - T_a`. -/
theorem oddTable_remainder_le :
    40 * ((32 / 40 / 2 : ℝ) ^ 2 * (3 * 10 ^ 13) * (1 / 10 ^ 29) +
      (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * ((5 * 10 ^ 119) / ((2 * 32).factorial : ℝ) *
        (17 / 10 ^ 20))) ≤ 2 / 10 ^ 11 := by
  have hf : (2 * 32).factorial =
      126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 :=
    rfl
  rw [hf]
  norm_num

/-- **The ball energy of `q_a - T_a` by the radial rule.** -/
theorem abs_integral_ball_oddTable_sub_le (a : Fin 25) (y e : ℕ → Fin 32 → ℝ)
    (hy : ∀ p < 40, ∀ i, |radialRule.panelNode 0 32 40 p i ^ 2 * (∫ θ in (0 : ℝ)..π,
      ‖compensatedOddEigenfunction publishedCompensation a
          (point (radialRule.panelNode 0 32 40 p i) θ 0) -
        oddTableField 22 (frozenP a) (point (radialRule.panelNode 0 32 40 p i) θ 0)‖ ^ 2 *
          sin θ) - y p i| ≤ e p i) :
    |(∫ x in ball (0 : ℝ^3) 32,
        ‖compensatedOddEigenfunction publishedCompensation a x -
            oddTableField 22 (frozenP a) x‖ ^ 2) -
      2 * π * ballQuadratureValue radialRule 32 40 y| ≤
      2 * π * (∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i +
        2 / 10 ^ 11) := by
  have hy' : ∀ p < 40, ∀ i, |oddTableRadial a (radialRule.panelNode 0 32 40 p i) - y p i| ≤
      e p i := fun p hp i ↦ by
    rw [← sq_mul_integral_oddTable_eq a (panelNode_mem_Ioo hp i)]
    exact hy p hp i
  have hmem := integral_ball_mem radialRule radialRule_valid (P := 40) (by norm_num)
    (by norm_num : (0 : ℝ) < 32) (isInvariantUnderAxisRotation_oddTable a)
    (integrableOn_oddTable a) (contDiff_oddTableRadial a)
    (fun r hr ↦ sq_mul_integral_oddTable_eq a hr) (fun _ ↦ 5 * 10 ^ 119) (fun _ ↦ 3 * 10 ^ 13)
    (fun p hp x hx ↦ (abs_iteratedDeriv_oddTableRadial_le a (mem_Icc_of_mem_panel hp hx)).1)
    (fun p hp x hx ↦ (abs_iteratedDeriv_oddTableRadial_le a (mem_Icc_of_mem_panel hp hx)).2)
    y e hy'
  have hE : ballQuadratureError radialRule 32 40 (fun _ ↦ 5 * 10 ^ 119) (fun _ ↦ 3 * 10 ^ 13) e ≤
      ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i + 2 / 10 ^ 11 := by
    unfold ballQuadratureError
    simp only [Nat.cast_ofNat]
    rw [sum_add_distrib]
    refine add_le_add le_rfl ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have hs : (radialRule.slopeMass : ℝ) ≤ 1 / 10 ^ 29 := by
      have h := (Rat.cast_le (K := ℝ)).mpr radialRule_slopeMass_le
      push_cast at h
      exact h
    have hn : (radialRule.nodalSquareIntegral : ℝ) ≤ 17 / 10 ^ 20 := by
      have h := (Rat.cast_le (K := ℝ)).mpr radialRule_nodalSquareIntegral_le
      push_cast at h
      exact h
    refine le_trans ?_ oddTable_remainder_le
    push_cast
    gcongr
  obtain ⟨h1, h2⟩ := hmem
  beta_reduce at h1 h2
  set V := ballQuadratureValue radialRule 32 40 y
  set E := ballQuadratureError radialRule 32 40 (fun _ ↦ 5 * 10 ^ 119) (fun _ ↦ 3 * 10 ^ 13) e
  set S := ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i + 2 / 10 ^ 11
  set I := ∫ x in ball (0 : ℝ^3) 32,
    ‖compensatedOddEigenfunction publishedCompensation a x - oddTableField 22 (frozenP a) x‖ ^ 2
  have hpi : 0 ≤ 2 * π := by positivity
  have hE' := mul_le_mul_of_nonneg_left hE hpi
  rw [abs_le]
  constructor <;> nlinarith

end NavierStokes.Nonuniqueness.Determinant
