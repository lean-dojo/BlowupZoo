/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableTotal
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableAssembly
public import NavierStokes.Nonuniqueness.Ball.QGram.TableCenter

/-!
# The ball integrals of `‖Q ψ̄_a - P_a‖²` on the rule: the odd node data

For the odd fields `a < 25` and the frozen tables `P_a = oddTableField 22 (frozenP a)`, with the
flags of all `1280` nodes (`oddTabFlags`):
* `oddTab_hy`: at every node of the rule with `40` panels, `r² ∫₀^π ‖Q ψ̄_a - P_a‖² sin θ` is
  within `oddTabE a a p i` of `oddTabY a a p i`, the node hypothesis of
  `abs_integral_ball_oddTable_sub_le`;
* `oddTab_value_mem`: `2π` times the value of the rule of `oddTabY a a` lies within `10 ^ (-10)`
  of `oddTabCenterNum a / 2 ^ 60`;
* `oddTab_errSum_le`: `2π` times the weighted sum of the node errors is at most `3 · 10 ^ (-9)`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball
open PDE.CoordinateSystems.Spherical NavierStokes.Nonuniqueness.Determinant
open scoped RealInnerProductSpace

/-- Each of the 650 signed 256-bit total digits is the weighted sum of the corresponding node
pairing digit over all 40 by 32 nodes. The widened slots accommodate the sum without carries. -/
theorem oddTabTotal_slot {k : ℕ} (hk : k < 650) :
    signedSlot 256 k oddTabTotalLit = oddTabPairSum k := by
  have h := oddTabTotal
  have hp : ∀ p ∈ range 40, oddTabPanelSum p = zPack 256 650 fun j ↦
      ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * signedSlot 128 j (oddTabOut p i) :=
    fun p _ ↦ panelSum_eq_zPack (by norm_num) _ _ 32
  rw [sum_congr rfl hp, sum_zPack] at h
  refine signedSlot_of_eq_zPack (by norm_num) (zFits_of_abs_le (g := 213) (by norm_num)
    fun j _ ↦ ?_) h hk
  calc |∑ p ∈ range 40, ∑ i ∈ range 32,
        (gramNodeWeight p i : ℤ) * signedSlot 128 j (oddTabOut p i)|
      ≤ ∑ p ∈ range 40, ∑ i ∈ range 32, (2 : ℤ) ^ 75 * 2 ^ 127 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul (by
            rw [Nat.abs_cast]
            exact_mod_cast gramNodeWeight_le p (mem_range.mp hp) i (mem_range.mp hi))
          (abs_signedSlot_le 128 j _ (by norm_num)) (abs_nonneg _) (by positivity)
    _ ≤ 2 ^ 213 := by simp only [sum_const, card_range, nsmul_eq_mul]; norm_num

/-- The rational parts of the weighted pair sums (the slots `2 k`) are at most `2 ^ 180`; the parts
multiplying `π / 2` reach `2 ^ 180` and are not needed for the centres. -/
theorem oddTabPairSum_le : ∀ k < 325, |oddTabPairSum (2 * k)| ≤ 2 ^ 180 := by
  have h : ∀ k < 325, |signedSlot 256 (2 * k) oddTabTotalLit| ≤ 2 ^ 180 := by decide +kernel
  intro k hk
  rw [← oddTabTotal_slot (by omega)]
  exact h k hk

/-- The centre of `2π` times the rule value of the diagonal pair `(a, a)`, on the grid
`2 ^ (-60)`. -/
def oddTabCenterNum (a : Fin 25) : ℤ :=
  tabCenter (signedSlot 256 (2 * pairIdx 25 a a) oddTabTotalLit)
    (signedSlot 256 (2 * pairIdx 25 a a + 1) oddTabTotalLit)

/-- All 25 odd residual-energy centers have numerator magnitude at most `2^40` on the `2^-60` grid.
-/
theorem oddTabCenterNum_le : ∀ a : Fin 25, |oddTabCenterNum a| ≤ 2 ^ 40 := by
  unfold oddTabCenterNum
  decide +kernel

/-- **The diagonal node data of `‖Q ψ̄_a - P_a‖²` on the rule.** -/
theorem oddTab_hy (a : Fin 25) : ∀ p < 40, ∀ i : Fin 32,
    |radialRule.panelNode 0 32 40 p i ^ 2 * (∫ θ in (0 : ℝ)..π,
        ‖compensatedOddEigenfunction publishedCompensation a
            (point (radialRule.panelNode 0 32 40 p i) θ 0) -
          oddTableField 22 (frozenP a) (point (radialRule.panelNode 0 32 40 p i) θ 0)‖ ^ 2 *
          sin θ) - oddTabY a a p i| ≤ oddTabE a a p i :=
  oddTab_hy_diag_of oddTabFlags a

/-- **The value of the rule.** -/
theorem oddTab_value_mem (a : Fin 25) :
    |2 * π * ballQuadratureValue radialRule 32 40 (oddTabY a a) -
      (oddTabCenterNum a : ℝ) / 2 ^ 60| ≤ 1 / 10 ^ 10 := by
  have hlt : 2 * pairIdx 25 a a + 1 < 650 := by
    have := pairIdx_lt (n := 25) (le_refl a) a.isLt
    omega
  have hc : oddTabCenterNum a = tabCenter (oddTabPairSum (2 * pairIdx 25 a a))
      (oddTabPairSum (2 * pairIdx 25 a a + 1)) := by
    unfold oddTabCenterNum
    rw [oddTabTotal_slot (by omega), oddTabTotal_slot hlt]
  have h1 := oddTab_value_sub_le a a
  have h2 := abs_tabValue_sub_center_le (R := oddTabPairSum (2 * pairIdx 25 a a))
    (P := oddTabPairSum (2 * pairIdx 25 a a + 1)) (oddTabPairSum_le _ (by omega))
  rw [hc]
  have hπ : (3 : ℝ) < π := pi_gt_three
  have h3 : (1280 : ℝ) * 2 ^ 24 / (4 * π * 2 ^ 65) ≤ 1280 * 2 ^ 24 / (4 * 3 * 2 ^ 65) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  calc _ ≤ _ := abs_sub_le _ ((((oddTabPairSum (2 * pairIdx 25 a a) : ℤ) : ℝ) +
        π / 2 * (oddTabPairSum (2 * pairIdx 25 a a + 1) : ℤ) / 2 ^ 8) / (4 * π * 2 ^ 168)) _
    _ ≤ 1280 * 2 ^ 24 / (4 * π * 2 ^ 65) + 1 / 2 ^ 58 := add_le_add h1 h2
    _ ≤ 1 / 10 ^ 10 := by
        have : (1280 : ℝ) * 2 ^ 24 / (4 * 3 * 2 ^ 65) + 1 / 2 ^ 58 ≤ 1 / 10 ^ 10 := by norm_num
        linarith

/-- Internal rounding of an odd table node pairing contributes at most `3.4 * 10^-12`. -/
theorem oddTabRE_le : oddTabRE ≤ 34 / 10 ^ 13 := by
  unfold oddTabRE tableRoundErr
  norm_num

/-- The odd transformed-field row error against the frozen table is at most `6 * 10^-12` per
component, uniformly in the node and angle covered by the row estimates. -/
theorem oddTabRho_le : oddTabRho ≤ 6 / 10 ^ 12 := by
  have h1 := qRowsError_le
  have h2 := oddPsiError_le
  have h3 := sqrt_two_pi_le
  have h0 := qRowsError_nonneg
  have h0' := oddPsiError_nonneg
  unfold oddTabRho tableRowErr
  have a1 : qRowsError * 2 ≤ 8 / 10 ^ 14 * 2 := by nlinarith
  have a2 : 3 * (12 + qRowsError) * oddPsiError ≤ 3 * (12 + 8 / 10 ^ 14) * (1 / 10 ^ 13) := by
    have : 3 * (12 + qRowsError) ≤ 3 * (12 + 8 / 10 ^ 14) := by linarith
    exact mul_le_mul this h2 h0' (by positivity)
  have a3 : √(2 * π) * (76 / 2 ^ 47) ≤ 251 / 100 * (76 / 2 ^ 47) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have a4 : (24 + 76 / 2 ^ 47 : ℝ) / 2 ^ 60 ≤ 1 / 10 ^ 16 := by norm_num
  nlinarith

/-- The square root of `8 π² V + rE S` for a rule value `V` within `10 ^ (-10)` of a centre of size
at most `2 ^ 40` on the grid `2 ^ (-60)`. -/
theorem oddTab_sqrt_le (a : Fin 25) :
    √(8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (oddTabY a a) +
      oddTabRE * (10923 + 1280 / 2 ^ 65)) ≤ 1 / 250 := by
  have hπ : (3.14 : ℝ) < π := pi_gt_d2
  have hπ' : π < 3.15 := pi_lt_d2
  have hV := oddTab_value_mem a
  have hCR : |(oddTabCenterNum a : ℝ)| ≤ 2 ^ 40 := by exact_mod_cast oddTabCenterNum_le a
  set V := ballQuadratureValue radialRule 32 40 (oddTabY a a)
  have hV' : 2 * π * V ≤ 1 / 2 ^ 20 + 1 / 10 ^ 10 := by
    have : (oddTabCenterNum a : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 20 := by
      rw [div_le_iff₀ (by positivity)]
      have := (abs_le.mp hCR).2
      linarith
    linarith [(abs_le.mp hV).2]
  have hRE := oddTabRE_le
  have hRE0 := oddTabRE_nonneg
  have e : 8 * π ^ 2 * V = 4 * π * (2 * π * V) := by ring
  have hpos : 0 ≤ 4 * π := by positivity
  have h1 : 4 * π * (2 * π * V) ≤ 4 * π * (1 / 2 ^ 20 + 1 / 10 ^ 10) :=
    mul_le_mul_of_nonneg_left hV' hpos
  have h2 : 4 * π * (1 / 2 ^ 20 + 1 / 10 ^ 10) ≤ 4 * 3.15 * (1 / 2 ^ 20 + 1 / 10 ^ 10) := by
    nlinarith
  have h3 : oddTabRE * (10923 + 1280 / 2 ^ 65) ≤ 34 / 10 ^ 13 * 10924 :=
    mul_le_mul hRE (by norm_num) (by positivity) (by norm_num)
  rw [Real.sqrt_le_left (by norm_num)]
  have : 4 * 3.15 * (1 / 2 ^ 20 + 1 / 10 ^ 10) + 34 / 10 ^ 13 * 10924 ≤ ((1 : ℝ) / 250) ^ 2 := by
    norm_num
  linarith

/-- **The node errors on the rule.** -/
theorem oddTab_errSum_le (a : Fin 25) :
    2 * π * ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * oddTabE a a p i ≤
      3 / 10 ^ 9 := by
  have h := oddTab_errSum_le_of oddTabFlags a a
  have hπ : (3.14 : ℝ) < π := pi_gt_d2
  have hs1 := oddTab_sqrt_le a
  have hs2 : √(10923 + 1280 / 2 ^ 65 : ℝ) ≤ 105 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs6 : √6 ≤ 5 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hRE := oddTabRE_le
  have hRE0 := oddTabRE_nonneg
  have hρ := oddTabRho_le
  have hρ0 := oddTabRho_nonneg
  have hpos : 0 < 2 * π := by positivity
  set X := √(8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (oddTabY a a) +
    oddTabRE * (10923 + 1280 / 2 ^ 65))
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hnum : (oddTabRE + 6 * oddTabRho ^ 2) * (10923 + 1280 / 2 ^ 65) +
      √6 * oddTabRho * (√(10923 + 1280 / 2 ^ 65) * X + √(10923 + 1280 / 2 ^ 65) * X) ≤
      (34 / 10 ^ 13 + 6 * (6 / 10 ^ 12) ^ 2) * 10924 + (5 / 2) * (6 / 10 ^ 12) *
        (105 * (1 / 250) + 105 * (1 / 250)) := by
    have b1 : (oddTabRE + 6 * oddTabRho ^ 2) * (10923 + 1280 / 2 ^ 65) ≤
        (34 / 10 ^ 13 + 6 * (6 / 10 ^ 12) ^ 2) * 10924 := by
      have : oddTabRho ^ 2 ≤ (6 / 10 ^ 12) ^ 2 := pow_le_pow_left₀ hρ0 hρ 2
      exact mul_le_mul (by linarith) (by norm_num) (by positivity) (by positivity)
    have b2 : √6 * oddTabRho * (√(10923 + 1280 / 2 ^ 65) * X + √(10923 + 1280 / 2 ^ 65) * X) ≤
        (5 / 2) * (6 / 10 ^ 12) * (105 * (1 / 250) + 105 * (1 / 250)) := by
      have := Real.sqrt_nonneg 6
      have := Real.sqrt_nonneg (10923 + 1280 / 2 ^ 65 : ℝ)
      gcongr
    linarith
  calc 2 * π * ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * oddTabE a a p i
      ≤ 2 * π * (((oddTabRE + 6 * oddTabRho ^ 2) * (10923 + 1280 / 2 ^ 65) +
          √6 * oddTabRho * (√(10923 + 1280 / 2 ^ 65) * X + √(10923 + 1280 / 2 ^ 65) * X)) /
            (8 * π ^ 2)) := mul_le_mul_of_nonneg_left h hpos.le
    _ = ((oddTabRE + 6 * oddTabRho ^ 2) * (10923 + 1280 / 2 ^ 65) +
          √6 * oddTabRho * (√(10923 + 1280 / 2 ^ 65) * X + √(10923 + 1280 / 2 ^ 65) * X)) /
            (4 * π) := by
        field_simp; ring
    _ ≤ ((34 / 10 ^ 13 + 6 * (6 / 10 ^ 12) ^ 2) * 10924 + (5 / 2) * (6 / 10 ^ 12) *
          (105 * (1 / 250) + 105 * (1 / 250))) / (4 * 3.14) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hn0 : 0 ≤ (34 / 10 ^ 13 + 6 * (6 / 10 ^ 12) ^ 2 : ℝ) * 10924 + (5 / 2) *
            (6 / 10 ^ 12) * (105 * (1 / 250) + 105 * (1 / 250)) := by positivity
        nlinarith
    _ ≤ 3 / 10 ^ 9 := by norm_num

end NavierStokes.Nonuniqueness.Ball
