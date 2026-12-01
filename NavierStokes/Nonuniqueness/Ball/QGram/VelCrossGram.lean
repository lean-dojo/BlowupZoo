/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossAssembly
public import NavierStokes.Nonuniqueness.Ball.QGram.TableCenter
public import NavierStokes.Nonuniqueness.Determinant.VelBallRule

/-!
# The ball integrals of `⟪Q ψ̄_a, F_b⟫` on the rule: the enclosures

For a kernel `K` holding the data of stored fields `B` (`IsVelData K B`), with the flags of all
`1280` nodes and a literal `lit` of the sum of the pair rows of the nodes with the node weights
(`(lit : ℤ) = ∑ₚ velCrossPanelSum K p + bias`), whose rational parts are at most `2^180`:
* `velCross_value_mem`: `2π` times the value of the rule of `velCrossY K a b` lies within
  `10 ^ (-7)` of `-512 velCrossCenterNum lit a b / 2 ^ 60`;
* `two_pi_mul_velCross_errSum_le`: `2π` times the weighted sum of the node errors is at most
  `3 · 10 ^ (-4)`;
* **`abs_integral_ball_velCross_sub_le_center`**: the ball integral `∫_{B(0,32)} ⟪Q ψ̄_a, F_b⟫` of
  the frozen velocity `F_b = -σ B b` is within `velCrossRadius = 10^-7 + 3 · 10^-4 + 1.9 · 10^-9`
  of `-512 velCrossCenterNum lit a b / 2 ^ 60`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball
open PDE.CoordinateSystems.Spherical NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients)
open scoped RealInnerProductSpace

variable {K : ResidualKernel} {B : ℕ → OddCoefficients 300 150}

/-- The slots of a literal of the weighted pair rows of all nodes are the weighted pair sums. -/
theorem velCrossTotal_slot {lit : ℕ}
    (hlit : (lit : ℤ) = ∑ p ∈ range 40, velCrossPanelSum K p + zBias 256 1250) {k : ℕ}
    (hk : k < 1250) : signedSlot 256 k lit = tabPairSum (velCrossOut K) k := by
  have h := hlit
  have hp : ∀ p ∈ range 40, velCrossPanelSum K p = zPack 256 1250 fun j ↦
      ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * signedSlot 128 j (velCrossOut K p i) := by
    intro p _
    unfold velCrossPanelSum
    simp only [pairsWide1250_eq, zPack_smul]
    unfold zPack
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_mul]
  rw [sum_congr rfl hp, sum_zPack] at h
  refine signedSlot_of_eq_zPack (by norm_num) (zFits_of_abs_le (g := 213) (by norm_num)
    fun j _ ↦ ?_) h hk
  calc |∑ p ∈ range 40, ∑ i ∈ range 32,
        (gramNodeWeight p i : ℤ) * signedSlot 128 j (velCrossOut K p i)|
      ≤ ∑ p ∈ range 40, ∑ i ∈ range 32, (2 : ℤ) ^ 75 * 2 ^ 127 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul (by
            rw [Nat.abs_cast]
            exact_mod_cast gramNodeWeight_le p (mem_range.mp hp) i (mem_range.mp hi))
          (abs_signedSlot_le 128 j _ (by norm_num)) (abs_nonneg _) (by positivity)
    _ ≤ 2 ^ 213 := by simp only [sum_const, card_range, nsmul_eq_mul]; norm_num

/-- The centre of `2π` times the rule value of the kernel's pair `(a, b)` on the grid `2 ^ (-60)`,
from the literal `lit` of the weighted pair rows (the ball integral of `⟪Q ψ̄_a, F_b⟫` is `-512`
times it). -/
def velCrossCenterNum (lit a b : ℕ) : ℤ :=
  tabCenter (signedSlot 256 (2 * (a * 25 + b)) lit) (signedSlot 256 (2 * (a * 25 + b) + 1) lit)

/-- **The value of the rule.** -/
theorem velCross_value_mem {lit : ℕ}
    (hlit : (lit : ℤ) = ∑ p ∈ range 40, velCrossPanelSum K p + zBias 256 1250)
    (hbound : ∀ k < 625, |signedSlot 256 (2 * k) lit| ≤ 2 ^ 180) (a : Fin 25) {b : ℕ}
    (hb : b < 25) :
    |2 * π * ballQuadratureValue radialRule 32 40 (velCrossY K a b) -
      -512 * ((velCrossCenterNum lit a b : ℝ) / 2 ^ 60)| ≤ 1 / 10 ^ 7 := by
  have hk : a * 25 + b < 625 := by have := a.isLt; nlinarith
  have hpair : |tabPairSum (velCrossOut K) (2 * (a * 25 + b))| ≤ 2 ^ 180 := by
    rw [← velCrossTotal_slot hlit (by omega)]
    exact hbound _ hk
  have hc : velCrossCenterNum lit a b = tabCenter (tabPairSum (velCrossOut K) (2 * (a * 25 + b)))
      (tabPairSum (velCrossOut K) (2 * (a * 25 + b) + 1)) := by
    unfold velCrossCenterNum
    rw [velCrossTotal_slot hlit (by omega), velCrossTotal_slot hlit (by omega)]
  have h1 := velCross_value_sub_le K a b
  have h2 := abs_tabValue_sub_center_le (R := tabPairSum (velCrossOut K) (2 * (a * 25 + b)))
    (P := tabPairSum (velCrossOut K) (2 * (a * 25 + b) + 1)) hpair
  rw [hc]
  set V := (((tabPairSum (velCrossOut K) (2 * (a * 25 + b)) : ℤ) : ℝ) +
    π / 2 * (tabPairSum (velCrossOut K) (2 * (a * 25 + b) + 1) : ℤ) / 2 ^ 8) / (4 * π * 2 ^ 168)
  set C := (tabCenter (tabPairSum (velCrossOut K) (2 * (a * 25 + b)))
    (tabPairSum (velCrossOut K) (2 * (a * 25 + b) + 1)) : ℝ) / 2 ^ 60
  have e : 2 * π * ballQuadratureValue radialRule 32 40 (velCrossY K a b) - -512 * C =
      (2 * π * ballQuadratureValue radialRule 32 40 (velCrossY K a b) - -512 * V) -
        512 * (V - C) := by ring
  rw [e]
  have h4 : |512 * (V - C)| ≤ 512 * (1 / 2 ^ 58) := by
    rw [abs_mul, show |(512 : ℝ)| = 512 by norm_num]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  calc _ ≤ |2 * π * ballQuadratureValue radialRule 32 40 (velCrossY K a b) - -512 * V| +
        |512 * (V - C)| := abs_sub _ _
    _ ≤ 512 * (1280 * 2 ^ 24 / (4 * π * 2 ^ 65)) + 512 * (1 / 2 ^ 58) := add_le_add h1 h4
    _ ≤ 1 / 10 ^ 7 := by cega

/-- The scaled velocity cross kernel's combined node error allowance is at most `5 * 10^-10`,
including symmetric entry rescaling, field errors and table approximation. -/
theorem velCrossErr_le : velCrossErr ≤ 5 / 10 ^ 10 := by
  have h1 := qRowsError_le
  have h2 := oddPsiError_le
  have h3 := sqrt_two_pi_le
  have h0 := qRowsError_nonneg
  have h0' := oddPsiError_nonneg
  have hs := Real.sqrt_nonneg (2 * π)
  unfold velCrossErr tableNodeErr tableRoundErr tableRowErr
  set ρa := 799 / 2 ^ 56 + (0 + (1 / 2 ^ 39 + 601 / 2 ^ 48)) / 2 ^ 60 +
    ((qRowsError / 8 + 601 / 2 / 2 ^ 52) * 2 + 3 * (12 + (qRowsError / 8 + 601 / 2 / 2 ^ 52)) *
      oddPsiError) + √(2 * π) * (1 / 2 ^ 39 + 601 / 2 ^ 48)
  set ρb := 799 / 2 ^ 56 + (1000 / 64 + (1 / 2 ^ 39 + 601 / 2 ^ 48)) / 2 ^ 60 +
    ((qRowsError / 8 + 601 / 2 / 2 ^ 52) * 0 + 3 * (12 + (qRowsError / 8 + 601 / 2 / 2 ^ 52)) *
      oddPsiError) + √(2 * π) * (1 / 2 ^ 39 + 601 / 2 ^ 48)
  have hq8 : qRowsError / 8 + 601 / 2 / 2 ^ 52 ≤ 8 / 10 ^ 14 / 8 + 601 / 2 / 2 ^ 52 := by
    linarith
  have hpsi : 3 * (12 + (qRowsError / 8 + 601 / 2 / 2 ^ 52)) * oddPsiError ≤
      3 * (12 + (8 / 10 ^ 14 / 8 + 601 / 2 / 2 ^ 52)) * (1 / 10 ^ 13) :=
    mul_le_mul (by linarith) h2 h0' (by positivity)
  have hsq : √(2 * π) * (1 / 2 ^ 39 + 601 / 2 ^ 48) ≤ 251 / 100 * (1 / 2 ^ 39 + 601 / 2 ^ 48) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have ha : ρa ≤ 14 / 10 ^ 12 := by
    simp only [ρa]
    have : (qRowsError / 8 + 601 / 2 / 2 ^ 52) * 2 ≤ (8 / 10 ^ 14 / 8 + 601 / 2 / 2 ^ 52) * 2 := by
      linarith
    nlinarith
  have hb : ρb ≤ 14 / 10 ^ 12 := by
    simp only [ρb]
    nlinarith
  have ha0 : 0 ≤ ρa := by simp only [ρa]; positivity
  have hb0 : 0 ≤ ρb := by simp only [ρb]; positivity
  have hab : ρa * ρb ≤ 14 / 10 ^ 12 * (14 / 10 ^ 12) := mul_le_mul ha hb hb0 (by positivity)
  nlinarith

/-- **The node errors on the rule.** -/
theorem two_pi_mul_velCross_errSum_le :
    2 * π * ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * velCrossE p i ≤
      3 / 10 ^ 4 := by
  have h := velCross_errSum_le
  have hπ : (3.14 : ℝ) < π := pi_gt_d2
  have hE := velCrossErr_le
  have hE0 := velCrossErr_nonneg
  have hpos : 0 < 2 * π := by positivity
  calc _ ≤ 2 * π * (512 * velCrossErr * (10923 + 1280 / 2 ^ 65) / (8 * π ^ 2)) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = 512 * velCrossErr * (10923 + 1280 / 2 ^ 65) / (4 * π) := by field_simp; ring
    _ ≤ 512 * (5 / 10 ^ 10) * (10923 + 1280 / 2 ^ 65) / (4 * 3.14) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 512 * velCrossErr * (10923 + 1280 / 2 ^ 65) ≤
            512 * (5 / 10 ^ 10) * (10923 + 1280 / 2 ^ 65) := by
          have := mul_le_mul_of_nonneg_right hE (by positivity : (0 : ℝ) ≤ 512 * (10923 + 1280 /
            2 ^ 65))
          nlinarith
        nlinarith
    _ ≤ 3 / 10 ^ 4 := by norm_num

/-- The radius `10^-7 + 3 · 10^-4 + 1.9 · 10^-9` of the enclosures of the ball cross integrals:
the value of the rule, the node errors and the rule remainder. -/
def velCrossRadius : ℚ := 1 / 10 ^ 7 + 3 / 10 ^ 4 + 19 / 10 ^ 10

/-- **The enclosures of the ball cross integrals.** The ball integral of `⟪Q ψ̄_a, F_b⟫` against
the frozen velocity `F_b = -σ B b` is within `velCrossRadius` of
`-512 velCrossCenterNum lit a b / 2 ^ 60`. -/
theorem abs_integral_ball_velCross_sub_le_center (hK : IsVelData K B)
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut K p i) = 1) {lit : ℕ}
    (hlit : (lit : ℤ) = ∑ p ∈ range 40, velCrossPanelSum K p + zBias 256 1250)
    (hbound : ∀ k < 625, |signedSlot 256 (2 * k) lit| ≤ 2 ^ 180) (a : Fin 25) {b : ℕ}
    (hb : b < 25) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32, ⟪compensatedOddEigenfunction publishedCompensation a x,
        ((-eigenvectorNormalization) • B b).cartesianVelocity x⟫) -
      -512 * ((velCrossCenterNum lit a b : ℝ) / 2 ^ 60)| ≤ (velCrossRadius : ℝ) := by
  have h := abs_integral_ball_velCross_sub_le hK a hb (velCrossY K a b) velCrossE
    (velCross_hy_of hK hflags a hb)
  have hv := velCross_value_mem hlit hbound a hb
  have he := two_pi_mul_velCross_errSum_le
  have hπ : π < 3.15 := pi_lt_d2
  have hε : (velCrossRadius : ℝ) = 1 / 10 ^ 7 + 3 / 10 ^ 4 + 19 / 10 ^ 10 := by
    unfold velCrossRadius
    push_cast
    ring
  rw [hε]
  rw [abs_le] at h hv ⊢
  rw [mul_add] at h
  constructor <;> nlinarith [pi_pos]

end NavierStokes.Nonuniqueness.Ball
