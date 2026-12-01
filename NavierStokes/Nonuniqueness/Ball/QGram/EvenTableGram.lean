/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableTotal
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableAssembly
public import NavierStokes.Nonuniqueness.Ball.QGram.TableCenter

/-!
# The ball integrals of `‖Q ψ̄_j - P_j‖²` on the rule: the node data

For the even fields `j < 19` and the intermediate fields `P_j`, with the flags and table bounds of
all `1280` nodes (`evenTabFlags`, `evenTabAbs`):
* `evenTab_hy`: at every node of the rule with `40` panels, `r² ∫₀^π ‖Q ψ̄_j - P_j‖² sin θ` is
  within `evenTabE j p i` of `evenTabY j p i`, the node hypothesis of
  `Ball.integral_ball_mem` for `F = ‖Q ψ̄_j - P_j‖²`;
* `evenTab_value_mem`: `2π` times the value of the rule of the node values `evenTabY j` lies
  within `10 ^ (-10)` of `evenTabCenterNum j / 2 ^ 60`;
* `evenTab_errSum_le`: `2π` times the weighted sum of the node errors is at most `3 · 10 ^ (-9)`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball
open PDE.CoordinateSystems.Spherical NavierStokes.Nonuniqueness.FiniteRank
open scoped RealInnerProductSpace

/-- Each of the 380 signed 256-bit total digits is the weighted sum of the corresponding node
pairing digit over all 40 by 32 nodes. A preliminary total bound prevents carries between these
widened digits. -/
theorem evenTabTotal_slot {k : ℕ} (hk : k < 380) :
    signedSlot 256 k evenTabTotalLit = evenTabPairSum k := by
  have h := evenTabTotal
  have hp : ∀ p ∈ range 40, evenTabPanelSum p = zPack 256 380 fun j ↦
      ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * signedSlot 128 j (evenTabOut p i) :=
    fun p _ ↦ panelSum_eq_zPack (by norm_num) _ _ 32
  rw [sum_congr rfl hp, sum_zPack] at h
  refine signedSlot_of_eq_zPack (by norm_num) (zFits_of_abs_le (g := 213) (by norm_num)
    fun j _ ↦ ?_) h hk
  calc |∑ p ∈ range 40, ∑ i ∈ range 32,
        (gramNodeWeight p i : ℤ) * signedSlot 128 j (evenTabOut p i)|
      ≤ ∑ p ∈ range 40, ∑ i ∈ range 32, (2 : ℤ) ^ 75 * 2 ^ 127 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul (by
            rw [Nat.abs_cast]
            exact_mod_cast gramNodeWeight_le p (mem_range.mp hp) i (mem_range.mp hi))
          (abs_signedSlot_le 128 j _ (by norm_num)) (abs_nonneg _) (by positivity)
    _ ≤ 2 ^ 213 := by simp only [sum_const, card_range, nsmul_eq_mul]; norm_num

/-- Every rational or `π/2` part of the 190 even table pair sums has magnitude at most `2^180`, as
decoded from the stored total. -/
theorem evenTabPairSum_le : ∀ k < 380, |evenTabPairSum k| ≤ 2 ^ 180 := by
  have h : ∀ k < 380, |signedSlot 256 k evenTabTotalLit| ≤ 2 ^ 180 := by decide +kernel
  intro k hk
  rw [← evenTabTotal_slot hk]
  exact h k hk

/-- The centre of `2π` times the rule value of the field `j`, on the grid `2 ^ (-60)`. -/
def evenTabCenterNum (j : Fin 19) : ℤ :=
  tabCenter (signedSlot 256 (2 * pairIdx 19 j j) evenTabTotalLit)
    (signedSlot 256 (2 * pairIdx 19 j j + 1) evenTabTotalLit)

/-- All 19 even residual-energy centers have numerator magnitude at most `2^40` on the `2^-60` grid.
-/
theorem evenTabCenterNum_le : ∀ j : Fin 19, |evenTabCenterNum j| ≤ 2 ^ 40 := by
  unfold evenTabCenterNum
  decide +kernel

/-- **The node data of `‖Q ψ̄_j - P_j‖²` on the rule.** -/
theorem evenTab_hy (j : Fin 19) : ∀ p < 40, ∀ i : Fin 32,
    |radialRule.panelNode 0 32 40 p i ^ 2 * (∫ θ in (0 : ℝ)..π,
        ‖publishedCompensation.cartesianOperator (point (radialRule.panelNode 0 32 40 p i) θ 0)
            (evenApproximateEigenfunction j (point (radialRule.panelNode 0 32 40 p i) θ 0)) -
          intermediateField j (point (radialRule.panelNode 0 32 40 p i) θ 0)‖ ^ 2 * sin θ) -
      evenTabY j p i| ≤ evenTabE j p i :=
  evenTab_hy_of evenTabFlags evenTabAbs j

/-- **The value of the rule.** -/
theorem evenTab_value_mem (j : Fin 19) :
    |2 * π * ballQuadratureValue radialRule 32 40 (evenTabY j) -
      (evenTabCenterNum j : ℝ) / 2 ^ 60| ≤ 1 / 10 ^ 10 := by
  have hlt : 2 * pairIdx 19 j j + 1 < 380 := by
    have := pairIdx_lt (n := 19) (le_refl j) j.isLt
    omega
  have hc : evenTabCenterNum j = tabCenter (evenTabPairSum (2 * pairIdx 19 j j))
      (evenTabPairSum (2 * pairIdx 19 j j + 1)) := by
    unfold evenTabCenterNum
    rw [evenTabTotal_slot (by omega), evenTabTotal_slot hlt]
  have h1 := evenTab_value_sub_le j
  have h2 := abs_tabValue_sub_center_le (R := evenTabPairSum (2 * pairIdx 19 j j))
    (P := evenTabPairSum (2 * pairIdx 19 j j + 1)) (evenTabPairSum_le _ (by omega))
  rw [hc]
  have hπ : (3 : ℝ) < π := pi_gt_three
  have h3 : (1280 : ℝ) * 2 ^ 24 / (4 * π * 2 ^ 65) ≤ 1280 * 2 ^ 24 / (4 * 3 * 2 ^ 65) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  calc _ ≤ _ := abs_sub_le _ ((((evenTabPairSum (2 * pairIdx 19 j j) : ℤ) : ℝ) +
        π / 2 * (evenTabPairSum (2 * pairIdx 19 j j + 1) : ℤ) / 2 ^ 8) / (4 * π * 2 ^ 168)) _
    _ ≤ 1280 * 2 ^ 24 / (4 * π * 2 ^ 65) + 1 / 2 ^ 58 := add_le_add h1 h2
    _ ≤ 1 / 10 ^ 10 := by
        have : (1280 : ℝ) * 2 ^ 24 / (4 * 3 * 2 ^ 65) + 1 / 2 ^ 58 ≤ 1 / 10 ^ 10 := by norm_num
        linarith

/-- Internal rounding of an even table node pairing contributes at most `3.4 * 10^-12`. -/
theorem evenTabRE_le : evenTabRE ≤ 34 / 10 ^ 13 := by
  unfold evenTabRE tableRoundErr
  norm_num

/-- The even transformed-field row error against the intermediate table is at most `2 * 10^-11` per
component, uniformly in the node and angle covered by the row estimates. -/
theorem evenTabRho_le : evenTabRho ≤ 2 / 10 ^ 11 := by
  have h1 := qRowsError_le
  have h2 := evenPsiError_le
  have h3 := sqrt_two_pi_le
  have h0 := qRowsError_nonneg
  have h0' := evenPsiError_nonneg
  unfold evenTabRho tableRowErr
  have a1 : qRowsError * 2 ≤ 8 / 10 ^ 14 * 2 := by nlinarith
  have a2 : 3 * (12 + qRowsError) * evenPsiError ≤ 3 * (12 + 8 / 10 ^ 14) * (4 / 10 ^ 13) := by
    have : 3 * (12 + qRowsError) ≤ 3 * (12 + 8 / 10 ^ 14) := by linarith
    exact mul_le_mul this h2 h0' (by positivity)
  have a3 : √(2 * π) * (150 / 2 ^ 47) ≤ 251 / 100 * (150 / 2 ^ 47) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have a4 : (16 + 150 / 2 ^ 47 : ℝ) / 2 ^ 60 ≤ 1 / 10 ^ 16 := by norm_num
  nlinarith

/-- **The node errors on the rule.** -/
theorem evenTab_errSum_le (j : Fin 19) :
    2 * π * ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * evenTabE j p i ≤
      3 / 10 ^ 9 := by
  have h := evenTab_errSum_le_of evenTabFlags evenTabAbs j
  have hπ : (3.14 : ℝ) < π := pi_gt_d2
  have hπ' : π < 3.15 := pi_lt_d2
  have hV := evenTab_value_mem j
  have hC := evenTabCenterNum_le j
  have hCR : |(evenTabCenterNum j : ℝ)| ≤ 2 ^ 40 := by exact_mod_cast hC
  set V := ballQuadratureValue radialRule 32 40 (evenTabY j)
  -- 8 π² V ≤ 4 π (2 ^ (-20) + 2 ^ (-57))
  have hV' : 2 * π * V ≤ 1 / 2 ^ 20 + 1 / 10 ^ 10 := by
    have : (evenTabCenterNum j : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 20 := by
      rw [div_le_iff₀ (by positivity)]
      have := (abs_le.mp hCR).2
      linarith
    linarith [(abs_le.mp hV).2]
  have hRE := evenTabRE_le
  have hRE0 := evenTabRE_nonneg
  have hρ := evenTabRho_le
  have hρ0 := evenTabRho_nonneg
  have hin : 8 * π ^ 2 * V + evenTabRE * (10923 + 1280 / 2 ^ 65) ≤ 4 * 3.15 * (1 / 2 ^ 20 +
      1 / 10 ^ 10) + 34 / 10 ^ 13 * 10924 := by
    have e : 8 * π ^ 2 * V = 4 * π * (2 * π * V) := by ring
    have hpos : 0 ≤ 4 * π := by positivity
    have : 4 * π * (2 * π * V) ≤ 4 * π * (1 / 2 ^ 20 + 1 / 10 ^ 10) :=
      mul_le_mul_of_nonneg_left hV' hpos
    have : 4 * π * (1 / 2 ^ 20 + 1 / 10 ^ 10) ≤ 4 * 3.15 * (1 / 2 ^ 20 + 1 / 10 ^ 10) := by
      nlinarith
    have : evenTabRE * (10923 + 1280 / 2 ^ 65) ≤ 34 / 10 ^ 13 * 10924 :=
      mul_le_mul hRE (by norm_num) (by positivity) (by norm_num)
    linarith
  have hs1 : √(8 * π ^ 2 * V + evenTabRE * (10923 + 1280 / 2 ^ 65)) ≤ 1 / 250 := by
    rw [Real.sqrt_le_left (by norm_num)]
    calc _ ≤ _ := hin
      _ ≤ (1 / 250) ^ 2 := by norm_num
  have hs2 : √(10923 + 1280 / 2 ^ 65 : ℝ) ≤ 105 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs6 : √6 ≤ 5 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hpos : 0 < 2 * π := by positivity
  have hnum : (evenTabRE + 6 * evenTabRho ^ 2) * (10923 + 1280 / 2 ^ 65) +
      2 * √6 * evenTabRho * √(10923 + 1280 / 2 ^ 65) *
        √(8 * π ^ 2 * V + evenTabRE * (10923 + 1280 / 2 ^ 65)) ≤
      (34 / 10 ^ 13 + 6 * (2 / 10 ^ 11) ^ 2) * 10924 + 2 * (5 / 2) * (2 / 10 ^ 11) * 105 *
        (1 / 250) := by
    have b1 : (evenTabRE + 6 * evenTabRho ^ 2) * (10923 + 1280 / 2 ^ 65) ≤
        (34 / 10 ^ 13 + 6 * (2 / 10 ^ 11) ^ 2) * 10924 := by
      have : evenTabRho ^ 2 ≤ (2 / 10 ^ 11) ^ 2 := pow_le_pow_left₀ hρ0 hρ 2
      exact mul_le_mul (by linarith) (by norm_num) (by positivity) (by positivity)
    have b2 : 2 * √6 * evenTabRho * √(10923 + 1280 / 2 ^ 65) *
        √(8 * π ^ 2 * V + evenTabRE * (10923 + 1280 / 2 ^ 65)) ≤
        2 * (5 / 2) * (2 / 10 ^ 11) * 105 * (1 / 250) := by
      have := Real.sqrt_nonneg 6
      have := Real.sqrt_nonneg (10923 + 1280 / 2 ^ 65 : ℝ)
      have := Real.sqrt_nonneg (8 * π ^ 2 * V + evenTabRE * (10923 + 1280 / 2 ^ 65))
      gcongr
    linarith
  calc 2 * π * ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * evenTabE j p i
      ≤ 2 * π * (((evenTabRE + 6 * evenTabRho ^ 2) * (10923 + 1280 / 2 ^ 65) +
          2 * √6 * evenTabRho * √(10923 + 1280 / 2 ^ 65) *
            √(8 * π ^ 2 * V + evenTabRE * (10923 + 1280 / 2 ^ 65))) / (8 * π ^ 2)) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = ((evenTabRE + 6 * evenTabRho ^ 2) * (10923 + 1280 / 2 ^ 65) +
          2 * √6 * evenTabRho * √(10923 + 1280 / 2 ^ 65) *
            √(8 * π ^ 2 * V + evenTabRE * (10923 + 1280 / 2 ^ 65))) / (4 * π) := by
        field_simp; ring
    _ ≤ ((34 / 10 ^ 13 + 6 * (2 / 10 ^ 11) ^ 2) * 10924 + 2 * (5 / 2) * (2 / 10 ^ 11) * 105 *
          (1 / 250)) / (4 * 3.14) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hn0 : 0 ≤ (34 / 10 ^ 13 + 6 * (2 / 10 ^ 11) ^ 2 : ℝ) * 10924 +
            2 * (5 / 2) * (2 / 10 ^ 11) * 105 * (1 / 250) := by positivity
        nlinarith
    _ ≤ 3 / 10 ^ 9 := by norm_num

end NavierStokes.Nonuniqueness.Ball
