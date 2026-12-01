/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgramSpec
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorMoments
public import NavierStokes.Nonuniqueness.Determinant.ResidualExactEval

/-!
# The exterior energy of the odd tables from the program

The table `P` of the field `a` has the coefficients `C_{k m l} / 2^37` (`storedPCoeff`), and
`∑_{m, l} |C_{k m l}| ≤ 2^37` for every field and component (`sum_abs_oddPSlot_le`, from the
checked absolute columns of the residual kernel). With the moments rounded to `2^-56`
(`abs_jHat_sub_le`, `abs_oddJHat_sub_le`, `abs_muHat_sub_le`), the integral of
`∑ₖ (table)² sin θ` over `[β₁, π/2] × [0, π/2]` is at most `∑ₖ (oddExtValue a k + 2^133) / 2^188`
(`integral_integral_oddExterior_le`): the program gives the rounded quadratic form exactly
(`oddExtValue_eq`) and every rounded moment product is within `2^59` of the exact one.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open Shifted (resStageS resSrcCoeff sum_abs_resSrcCoeff_wt)
open Shifted.Zero (residualStages)
open PDE.Analysis CAS.Numerics Real Finset
open NavierStokes.Nonuniqueness.FiniteRank (ballAngle ballMoment ballAngle_lt ballAngle_eq thetaSign
  exteriorLiterals exteriorLiterals_check abs_jHat_sub_le abs_muHat_sub_le)

/-! ### The absolute sums of the coefficients -/

/-- The sums over the angular index of the absolute stored coefficients `∑_m |C_{akml}| 2^37` of
the components of `P` are at most `2^37` for every field. -/
def oddPAbsSumOk : Bool :=
  (List.range 25).all fun a ↦ (List.range 3).all fun k ↦
    Nat.ble (natSum 150 fun l ↦ resStageS residualStages (4 + k) 0 a l) (2 ^ 37)

/-- All 25 stored odd tables and three components pass the total source-integer absolute-sum bound
`2^37`, which controls the moment-product rounding error in the exterior energy. -/
theorem oddPAbsSumOk_eq : oddPAbsSumOk = true := by decide +kernel

/-- For each stored field, component and angular column, the absolute sum of its 301 signed table
integers is exactly the unweighted stored stage-sum numerator. -/
theorem sum_abs_oddPSlot {a k l : ℕ} (ha : a < 25) (hk : k < 3) (hl : l < 150) :
    ∑ m ∈ range 301, |(oddPSlot residualKernel k m (150 * a + l) : ℝ)| =
      resStageS residualStages (4 + k) 0 a l := by
  have h := sum_abs_resSrcCoeff_wt residualStages ha (show 4 + k < 7 by omega) hl
    (show 0 < 3 by norm_num)
  have hn : residualKernel.nrows (4 + k) = 301 := by interval_cases k <;> rfl
  have hc : ∀ m, resSrcCoeff residualStages.toResidualData a (4 + k) l m =
      (oddPSlot residualKernel k m (150 * a + l) : ℝ) / 2 ^ 37 := by
    intro m
    unfold resSrcCoeff
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rfl
  rw [hn] at h
  simp only [hc, resStageWt_zero, Nat.cast_one, mul_one, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 37)] at h
  have h' := congrArg (· * (2 : ℝ) ^ 37) h
  simp only [div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ 37 ≠ 0), sum_mul] at h'
  rw [← h']

/-- **The absolute sum of the coefficients** of one field and component of `P`. -/
theorem sum_abs_oddPSlot_le {a k : ℕ} (ha : a < 25) (hk : k < 3) :
    ∑ m ∈ range 301, ∑ l ∈ range 150, |(oddPSlot residualKernel k m (150 * a + l) : ℝ)| ≤
      2 ^ 37 := by
  have h := oddPAbsSumOk_eq
  unfold oddPAbsSumOk at h
  rw [List.all_eq_true] at h
  have h2 := h a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h2
  have h3 := h2 k (List.mem_range.mpr hk)
  rw [Nat.ble_eq, natSum_eq_sum] at h3
  have h4 : ∑ l ∈ range 150, (resStageS residualStages (4 + k) 0 a l : ℝ) ≤ 2 ^ 37 := by
    exact_mod_cast h3
  rw [Finset.sum_comm]
  calc _ = ∑ l ∈ range 150, (resStageS residualStages (4 + k) 0 a l : ℝ) :=
        sum_congr rfl fun l hl ↦ sum_abs_oddPSlot ha hk (mem_range.mp hl)
    _ ≤ 2 ^ 37 := h4

/-! ### The energy -/

private theorem abs_integral_sin_mul_sin_le (m m' : ℕ) :
    |∫ β in ballAngle..(π / 2), sin ((2 * (m : ℝ) + 1) * β) * sin ((2 * (m' : ℝ) + 1) * β)| ≤
      1 := by
  have hle := ballAngle_lt.le
  refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
  have hb : ∫ _ in ballAngle..(π / 2), (1 : ℝ) = π / 2 - ballAngle := by simp
  calc ∫ β in ballAngle..(π / 2), |sin ((2 * (m : ℝ) + 1) * β) * sin ((2 * (m' : ℝ) + 1) * β)|
      ≤ ∫ _ in ballAngle..(π / 2), (1 : ℝ) := intervalIntegral.integral_mono_on hle
        ((by fun_prop : Continuous fun β : ℝ ↦
          |sin ((2 * (m : ℝ) + 1) * β) * sin ((2 * (m' : ℝ) + 1) * β)|).intervalIntegrable _ _)
        intervalIntegrable_const fun β _ ↦ by
          rw [abs_mul]
          calc |sin ((2 * (m : ℝ) + 1) * β)| * |sin ((2 * (m' : ℝ) + 1) * β)| ≤ 1 * 1 :=
                mul_le_mul (abs_sin_le_one _) (abs_sin_le_one _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
    _ = π / 2 - ballAngle := hb
    _ ≤ 1 := by
      have := ballAngle_eq
      have := arctan_pos.mpr (by norm_num : (0 : ℝ) < 5 / 27)
      have := pi_le_four
      linarith

private theorem oddShiftNat_eq (k : Fin 3) : oddShiftNat k = oddThetaShift k := by
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  all_goals rfl

private theorem oddSignInt_eq (k : Fin 3) : ((oddSignInt k : ℤ) : ℝ) = thetaSign k := by
  unfold oddSignInt thetaSign
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  all_goals norm_num

/-- **The exterior energy of the odd table** of the field `a` from the program values. -/
theorem integral_integral_oddExterior_le {a : ℕ} (ha : a < 25) :
    ∫ β in ballAngle..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
      (∑ k, (oddPTable (storedPCoeff residualKernel a) k).eval β θ ^ 2) * sin θ ≤
      ∑ k : Fin 3, ((oddExtValue a k : ℝ) + 2 ^ 133) / 2 ^ 188 := by
  rw [integral_integral_sum_sq_oddPTable]
  refine sum_le_sum fun k _ ↦ ?_
  have hk : (k : ℕ) < 3 := k.isLt
  set C : ℕ → ℕ → ℝ := fun m l ↦ (oddPSlot residualKernel k m (150 * a + l) : ℝ)
  set x : ℕ → ℕ → ℝ := fun m m' ↦ 2 ^ 57 *
    ∫ β in ballAngle..(π / 2), sin ((2 * (m : ℝ) + 1) * β) * sin ((2 * (m' : ℝ) + 1) * β)
  set y : ℕ → ℕ → ℝ := fun l l' ↦ 2 ^ 57 * ∫ θ in (0 : ℝ)..(π / 2),
    oddThetaMode k l θ * oddThetaMode k l' θ * sin θ
  have hx : ∀ m < 301, ∀ m' < 301, |x m m' - oddBetaMatrix m m'| ≤ 2 := by
    intro m hm m' hm'
    simp only [x, integral_sin_odd_mul_sin_odd_ballAngle, oddBetaMatrix]
    have h1 := abs_jHat_sub_le (n := Nat.dist m m') (by simp only [Nat.dist]; omega)
    have h2 := abs_oddJHat_sub_le (n := m + m' + 1) (by omega) (by omega)
    push_cast
    calc |2 ^ 57 * ((ballMoment (Nat.dist m m') - ballMoment (m + m' + 1)) / 2) -
          ((exteriorLiterals.jHat (Nat.dist m m') : ℝ) - oddJLiterals.jHat (m + m' + 1))|
        = |-((exteriorLiterals.jHat (Nat.dist m m') : ℝ) -
              2 ^ 56 * ballMoment (Nat.dist m m')) +
            ((oddJLiterals.jHat (m + m' + 1) : ℝ) - 2 ^ 56 * ballMoment (m + m' + 1))| := by
          ring_nf
      _ ≤ 1 + 1 := (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact h1) h2)
      _ = 2 := by norm_num
  have hy : ∀ l < 150, ∀ l' < 150, |y l l' - oddThetaMatrix k l l'| ≤ 2 := by
    intro l hl l' hl'
    have hδ : oddThetaShift k ≤ 2 := by unfold oddThetaShift; split_ifs <;> simp
    have hs1 : |thetaSign k| = 1 := by
      unfold thetaSign
      split_ifs <;> norm_num
    simp only [y, integral_oddThetaMode_mul_oddThetaMode_mul_sin, oddThetaMatrix, oddShiftNat_eq]
    have h1 := abs_muHat_sub_le (e := Nat.dist l l') (by simp only [Nat.dist]; omega)
    have h2 := abs_muHat_sub_le (e := l + l' + oddThetaShift k) (by omega)
    push_cast
    rw [oddSignInt_eq]
    calc |2 ^ 57 * ((quarterSinMoment (Nat.dist l l') +
            thetaSign k * quarterSinMoment (l + l' + oddThetaShift k)) / 2) -
          ((exteriorLiterals.muHat (Nat.dist l l') : ℝ) +
            thetaSign k * exteriorLiterals.muHat (l + l' + oddThetaShift k))|
        = |-((exteriorLiterals.muHat (Nat.dist l l') : ℝ) -
              2 ^ 56 * quarterSinMoment (Nat.dist l l')) -
            thetaSign k * ((exteriorLiterals.muHat (l + l' + oddThetaShift k) : ℝ) -
              2 ^ 56 * quarterSinMoment (l + l' + oddThetaShift k))| := by ring_nf
      _ ≤ 1 + 1 := (abs_sub _ _).trans (add_le_add (by rw [abs_neg]; exact h1)
          (by rw [abs_mul, hs1, one_mul]; exact h2))
      _ = 2 := by norm_num
  have hxb : ∀ m m', |x m m'| ≤ 2 ^ 57 := fun m m' ↦ by
    simp only [x, abs_mul, abs_pow, abs_two]
    exact mul_le_of_le_one_right (by positivity) (abs_integral_sin_mul_sin_le m m')
  have hyb : ∀ l < 150, ∀ l' < 150, |(oddThetaMatrix k l l' : ℝ)| ≤ 2 ^ 57 := fun l hl l' hl' ↦ by
    have := natAbs_oddThetaMatrix_le k hl hl'
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast this
  -- the rounded quadratic form is the program value
  have hprog : (oddExtValue a k : ℝ) = ∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301,
      ∑ l' ∈ range 150, C m l * C m' l' * ((oddBetaMatrix m m' : ℝ) * oddThetaMatrix k l l') := by
    rw [oddExtValue_eq ha hk]
    push_cast
    simp only [sum_mul, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [sum_congr rfl fun l' _ ↦ Finset.sum_comm (s := range 301) (t := range 150),
      Finset.sum_comm (s := range 150) (t := range 150)]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm (s := range 150) (t := range 301)]
    refine sum_congr rfl fun m' _ ↦ sum_congr rfl fun l' _ ↦ ?_
    simp only [C]
    ring
  -- the exact form
  have hexact : ∑ m : Fin 301, ∑ l : Fin 150, ∑ m' : Fin 301, ∑ l' : Fin 150,
      storedPCoeff residualKernel a k m l * storedPCoeff residualKernel a k m' l' *
        ((∫ β in ballAngle..(π / 2),
            sin ((2 * ((m : ℕ) : ℝ) + 1) * β) * sin ((2 * ((m' : ℕ) : ℝ) + 1) * β)) *
          ∫ θ in (0 : ℝ)..(π / 2), oddThetaMode k l θ * oddThetaMode k l' θ * sin θ) =
      (∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
        C m l * C m' l' * (x m m' * y l l')) / 2 ^ 188 := by
    simp only [Finset.sum_range, sum_div]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun m' _ ↦
      sum_congr rfl fun l' _ ↦ ?_
    simp only [storedPCoeff, C, x, y]
    ring
  rw [hexact, div_le_div_iff_of_pos_right (by positivity)]
  -- the rounding error
  set S := ∑ m ∈ range 301, ∑ l ∈ range 150, |C m l|
  have hS : S ≤ 2 ^ 37 := sum_abs_oddPSlot_le ha hk
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hterm : ∀ m ∈ range 301, ∀ l ∈ range 150, ∀ m' ∈ range 301, ∀ l' ∈ range 150,
      C m l * C m' l' * (x m m' * y l l') ≤
        C m l * C m' l' * ((oddBetaMatrix m m' : ℝ) * oddThetaMatrix k l l') +
          2 ^ 59 * (|C m l| * |C m' l'|) := by
    intro m hm l hl m' hm' l' hl'
    have hm := mem_range.mp hm
    have hl := mem_range.mp hl
    have hm' := mem_range.mp hm'
    have hl' := mem_range.mp hl'
    have hd : |x m m' * y l l' - (oddBetaMatrix m m' : ℝ) * oddThetaMatrix k l l'| ≤ 2 ^ 59 := by
      have e : x m m' * y l l' - (oddBetaMatrix m m' : ℝ) * oddThetaMatrix k l l' =
          x m m' * (y l l' - oddThetaMatrix k l l') +
            (x m m' - oddBetaMatrix m m') * oddThetaMatrix k l l' := by ring
      rw [e]
      have h1 := mul_le_mul (hxb m m') (hy l hl l' hl') (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (hx m hm m' hm') (hyb l hl l' hl') (abs_nonneg _) (by norm_num)
      calc _ ≤ |x m m' * (y l l' - oddThetaMatrix k l l')| +
            |(x m m' - oddBetaMatrix m m') * oddThetaMatrix k l l'| := abs_add_le _ _
        _ = |x m m'| * |y l l' - oddThetaMatrix k l l'| +
            |x m m' - oddBetaMatrix m m'| * |(oddThetaMatrix k l l' : ℝ)| := by
          rw [abs_mul (x m m'), abs_mul (x m m' - _)]
        _ ≤ 2 ^ 57 * 2 + 2 * 2 ^ 57 := add_le_add h1 h2
        _ = 2 ^ 59 := by norm_num
    have hcc : |C m l * C m' l'| = |C m l| * |C m' l'| := abs_mul _ _
    have key : C m l * C m' l' * (x m m' * y l l' - (oddBetaMatrix m m' : ℝ) *
        oddThetaMatrix k l l') ≤ |C m l| * |C m' l'| * 2 ^ 59 := by
      rw [← hcc]
      calc _ ≤ |C m l * C m' l' * (x m m' * y l l' - (oddBetaMatrix m m' : ℝ) *
            oddThetaMatrix k l l')| := le_abs_self _
        _ = |C m l * C m' l'| * |x m m' * y l l' - (oddBetaMatrix m m' : ℝ) *
            oddThetaMatrix k l l'| := abs_mul _ _
        _ ≤ |C m l * C m' l'| * 2 ^ 59 := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    nlinarith
  have hsq : ∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
      2 ^ 59 * (|C m l| * |C m' l'|) = 2 ^ 59 * S ^ 2 := by
    have h4 : ∀ f : ℕ → ℕ → ℝ, (∑ m ∈ range 301, ∑ l ∈ range 150, f m l) ^ 2 =
        ∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
          f m l * f m' l' := fun f ↦ by
      rw [sq, sum_mul]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [sum_mul]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun m' _ ↦ by rw [mul_sum]
    rw [h4, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun m' _ ↦ by rw [mul_sum]
  calc ∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
        C m l * C m' l' * (x m m' * y l l')
      ≤ ∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
        (C m l * C m' l' * ((oddBetaMatrix m m' : ℝ) * oddThetaMatrix k l l') +
          2 ^ 59 * (|C m l| * |C m' l'|)) :=
        sum_le_sum fun m hm ↦ sum_le_sum fun l hl ↦ sum_le_sum fun m' hm' ↦
          sum_le_sum fun l' hl' ↦ hterm m hm l hl m' hm' l' hl'
    _ = (oddExtValue a k : ℝ) + 2 ^ 59 * S ^ 2 := by
        rw [hprog, ← hsq]
        simp only [← sum_add_distrib]
    _ ≤ (oddExtValue a k : ℝ) + 2 ^ 133 := by
        have : S ^ 2 ≤ (2 ^ 37) ^ 2 := pow_le_pow_left₀ hS0 hS 2
        nlinarith

end NavierStokes.Nonuniqueness.Determinant
