/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorMoments
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorProgram

/-!
# The exterior energy of the intermediate tables from the program

The tables of the field `j` have the coefficients `C_{k m l} / 2^30` (`intermediateCoeffs`). With
moments rounded to `2^-56` (`Ĵ_n` within `1` of `2^56 J_n`, `μ̂_e` within `1` of `2^56 μ_e`), the
integral of `∑ₖ (table)² sin θ` over `[β₁, π/2] × [0, π/2]` is at most
`∑ₖ (extValue + 2^59 S_k²) / 2^174` with `S_k = ∑ |C_{k m l}|`
(`integral_integral_exterior_le`): the program gives the rounded quadratic form exactly
(`extValue_eq`) and every rounded moment product is within `2^59` of the exact one.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis CAS.Numerics Real Finset

/-- The coefficient of `cos (2mβ) Θ_{k,l}(θ)` of the field `j` at natural indices. -/
def intermediateCoeffNat (j : Fin 19) (k : Fin 3) (m l : ℕ) : ℤ :=
  signedSlot 25 (150 * j.val + l) (intermediateTableRow k m)

/-- The real coefficients of the intermediate table of the field `j`. -/
def intermediateCoeffs (j : Fin 19) (k : Fin 3) (m : Fin 301) (l : Fin 150) : ℝ :=
  (intermediateCoeffNat j k m.val l.val : ℝ) / 2 ^ 30

/-- `S_k = ∑_{m, l} |C_{k m l}|`. -/
def coeffAbsSum (j : Fin 19) (k : Fin 3) : ℕ :=
  ∑ m ∈ range 301, ∑ l ∈ range 150, (intermediateCoeffNat j k m l).natAbs

private theorem abs_integral_cos_mul_cos_le (m m' : ℕ) :
    |∫ β in ballAngle..(π / 2), cos (2 * m * β) * cos (2 * m' * β)| ≤ 1 := by
  have hle := ballAngle_lt.le
  refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
  have hb : ∫ _ in ballAngle..(π / 2), (1 : ℝ) = π / 2 - ballAngle := by simp
  calc ∫ β in ballAngle..(π / 2), |cos (2 * m * β) * cos (2 * m' * β)|
      ≤ ∫ _ in ballAngle..(π / 2), (1 : ℝ) := intervalIntegral.integral_mono_on hle
        ((by fun_prop : Continuous fun β : ℝ ↦
          |cos (2 * m * β) * cos (2 * m' * β)|).intervalIntegrable _ _)
        intervalIntegrable_const fun β _ ↦ by
          rw [abs_mul]
          calc |cos (2 * m * β)| * |cos (2 * m' * β)| ≤ 1 * 1 :=
                mul_le_mul (abs_cos_le_one _) (abs_cos_le_one _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
    _ = π / 2 - ballAngle := hb
    _ ≤ 1 := by
      have := ballAngle_eq
      have := arctan_pos.mpr (by norm_num : (0 : ℝ) < 5 / 27)
      have := pi_le_four
      linarith

/-- **The exterior energy of the tables** of the field `j` from the program values. -/
theorem integral_integral_exterior_le (L : ExteriorLiterals) (hL : L.check = true)
    (hJ : ∀ n < 601, |(L.jHat n : ℝ) - 2 ^ 56 * ballMoment n| ≤ 1)
    (hμ : ∀ e < 301, |(L.muHat e : ℝ) - 2 ^ 56 * quarterSinMoment e| ≤ 1) (j : Fin 19) :
    ∫ β in ballAngle..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
      (∑ k, (intermediateTable (intermediateCoeffs j) k).eval β θ ^ 2) * sin θ ≤
      ∑ k, ((extValue L j k : ℝ) + 2 ^ 59 * (coeffAbsSum j k : ℝ) ^ 2) / 2 ^ 174 := by
  rw [integral_integral_sum_sq_intermediateTable]
  refine sum_le_sum fun k _ ↦ ?_
  set C : ℕ → ℕ → ℝ := fun m l ↦ (intermediateCoeffNat j k m l : ℝ)
  -- exact and rounded moments, scaled by `2^57`
  set x : ℕ → ℕ → ℝ := fun m m' ↦
    2 ^ 57 * ∫ β in ballAngle..(π / 2), cos (2 * m * β) * cos (2 * m' * β)
  set y : ℕ → ℕ → ℝ := fun l l' ↦ 2 ^ 57 * ∫ θ in (0 : ℝ)..(π / 2),
    thetaMode k l θ * thetaMode k l' θ * sin θ
  have hx : ∀ m < 301, ∀ m' < 301, |x m m' - betaMatrix L m m'| ≤ 2 := by
    intro m hm m' hm'
    simp only [x, integral_cos_mul_cos_ballAngle, betaMatrix]
    have h1 := hJ (Nat.dist m m') (by simp only [Nat.dist]; omega)
    have h2 := hJ (m + m') (by omega)
    push_cast
    calc |2 ^ 57 * ((ballMoment (Nat.dist m m') + ballMoment (m + m')) / 2) -
          ((L.jHat (Nat.dist m m') : ℝ) + L.jHat (m + m'))|
        = |-((L.jHat (Nat.dist m m') : ℝ) - 2 ^ 56 * ballMoment (Nat.dist m m')) -
            ((L.jHat (m + m') : ℝ) - 2 ^ 56 * ballMoment (m + m'))| := by ring_nf
      _ ≤ 1 + 1 := (abs_sub _ _).trans (add_le_add (by rw [abs_neg]; exact h1) h2)
      _ = 2 := by norm_num
  have hy : ∀ l < 150, ∀ l' < 150, |y l l' - thetaMatrix L k l l'| ≤ 2 := by
    intro l hl l' hl'
    have hδ : thetaShift k ≤ 1 := by unfold thetaShift; split_ifs <;> simp
    have hδ' : (thetaShiftNat k) = thetaShift k := by
      unfold thetaShiftNat thetaShift
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      all_goals rfl
    have hs : ((thetaSignInt k : ℤ) : ℝ) = thetaSign k := by
      unfold thetaSignInt thetaSign
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      all_goals norm_num
    have hs1 : |thetaSign k| = 1 := by
      unfold thetaSign
      split_ifs <;> norm_num
    simp only [y, integral_thetaMode_mul_thetaMode_mul_sin, thetaMatrix, hδ']
    have h1 := hμ (Nat.dist l l') (by simp only [Nat.dist]; omega)
    have h2 := hμ (l + l' + thetaShift k) (by omega)
    push_cast
    rw [hs]
    calc |2 ^ 57 * ((quarterSinMoment (Nat.dist l l') +
            thetaSign k * quarterSinMoment (l + l' + thetaShift k)) / 2) -
          ((L.muHat (Nat.dist l l') : ℝ) + thetaSign k * L.muHat (l + l' + thetaShift k))|
        = |-((L.muHat (Nat.dist l l') : ℝ) - 2 ^ 56 * quarterSinMoment (Nat.dist l l')) -
            thetaSign k * ((L.muHat (l + l' + thetaShift k) : ℝ) -
              2 ^ 56 * quarterSinMoment (l + l' + thetaShift k))| := by ring_nf
      _ ≤ 1 + 1 := (abs_sub _ _).trans (add_le_add (by rw [abs_neg]; exact h1)
          (by rw [abs_mul, hs1, one_mul]; exact h2))
      _ = 2 := by norm_num
  have hxb : ∀ m m', |x m m'| ≤ 2 ^ 57 := fun m m' ↦ by
    simp only [x, abs_mul, abs_pow, abs_two]
    exact mul_le_of_le_one_right (by positivity) (abs_integral_cos_mul_cos_le m m')
  have hyb : ∀ l < 150, ∀ l' < 150, |(thetaMatrix L k l l' : ℝ)| ≤ 2 ^ 57 := fun l hl l' hl' ↦ by
    have := L.natAbs_thetaMatrix_le hL k hl hl'
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast this
  -- the rounded quadratic form is the program value
  have hprog : (extValue L j k : ℝ) = ∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301,
      ∑ l' ∈ range 150, C m l * C m' l' * ((betaMatrix L m m' : ℝ) * thetaMatrix L k l l') := by
    rw [extValue_eq L hL j k]
    push_cast
    simp only [sum_mul, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [sum_congr rfl fun l' _ ↦ Finset.sum_comm (s := range 301) (t := range 150),
      Finset.sum_comm (s := range 150) (t := range 150)]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm (s := range 150) (t := range 301)]
    refine sum_congr rfl fun m' _ ↦ sum_congr rfl fun l' _ ↦ ?_
    simp only [C, intermediateCoeffNat]
    ring
  -- the exact form
  have hexact : ∑ m : Fin 301, ∑ l : Fin 150, ∑ m' : Fin 301, ∑ l' : Fin 150,
      intermediateCoeffs j k m l * intermediateCoeffs j k m' l' *
        ((∫ β in ballAngle..(π / 2), cos (2 * (m : ℕ) * β) * cos (2 * (m' : ℕ) * β)) *
          ∫ θ in (0 : ℝ)..(π / 2), thetaMode k l θ * thetaMode k l' θ * sin θ) =
      (∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
        C m l * C m' l' * (x m m' * y l l')) / 2 ^ 174 := by
    simp only [Finset.sum_range, sum_div]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun m' _ ↦
      sum_congr rfl fun l' _ ↦ ?_
    simp only [intermediateCoeffs, C, x, y]
    ring
  rw [hexact, div_le_div_iff_of_pos_right (by positivity)]
  -- the rounding error
  have hS : ((coeffAbsSum j k : ℕ) : ℝ) = ∑ m ∈ range 301, ∑ l ∈ range 150, |C m l| := by
    simp only [coeffAbsSum, C]
    push_cast
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hterm : ∀ m ∈ range 301, ∀ l ∈ range 150, ∀ m' ∈ range 301, ∀ l' ∈ range 150,
      C m l * C m' l' * (x m m' * y l l') ≤
        C m l * C m' l' * ((betaMatrix L m m' : ℝ) * thetaMatrix L k l l') +
          2 ^ 59 * (|C m l| * |C m' l'|) := by
    intro m hm l hl m' hm' l' hl'
    have hm := mem_range.mp hm
    have hl := mem_range.mp hl
    have hm' := mem_range.mp hm'
    have hl' := mem_range.mp hl'
    have hd : |x m m' * y l l' - (betaMatrix L m m' : ℝ) * thetaMatrix L k l l'| ≤ 2 ^ 59 := by
      have e : x m m' * y l l' - (betaMatrix L m m' : ℝ) * thetaMatrix L k l l' =
          x m m' * (y l l' - thetaMatrix L k l l') +
            (x m m' - betaMatrix L m m') * thetaMatrix L k l l' := by ring
      rw [e]
      have h1 := mul_le_mul (hxb m m') (hy l hl l' hl') (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (hx m hm m' hm') (hyb l hl l' hl') (abs_nonneg _) (by norm_num)
      calc _ ≤ |x m m' * (y l l' - thetaMatrix L k l l')| +
            |(x m m' - betaMatrix L m m') * thetaMatrix L k l l'| := abs_add_le _ _
        _ = |x m m'| * |y l l' - thetaMatrix L k l l'| +
            |x m m' - betaMatrix L m m'| * |(thetaMatrix L k l l' : ℝ)| := by
          rw [abs_mul (x m m'), abs_mul (x m m' - _)]
        _ ≤ 2 ^ 57 * 2 + 2 * 2 ^ 57 := add_le_add h1 h2
        _ = 2 ^ 59 := by norm_num
    have := abs_le.mp hd
    have hcc : |C m l * C m' l'| = |C m l| * |C m' l'| := abs_mul _ _
    have key : C m l * C m' l' * (x m m' * y l l' - (betaMatrix L m m' : ℝ) *
        thetaMatrix L k l l') ≤ |C m l| * |C m' l'| * 2 ^ 59 := by
      rw [← hcc]
      calc _ ≤ |C m l * C m' l' * (x m m' * y l l' - (betaMatrix L m m' : ℝ) *
            thetaMatrix L k l l')| := le_abs_self _
        _ = |C m l * C m' l'| * |x m m' * y l l' - (betaMatrix L m m' : ℝ) *
            thetaMatrix L k l l'| := abs_mul _ _
        _ ≤ |C m l * C m' l'| * 2 ^ 59 := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    nlinarith
  calc ∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
        C m l * C m' l' * (x m m' * y l l')
      ≤ ∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
        (C m l * C m' l' * ((betaMatrix L m m' : ℝ) * thetaMatrix L k l l') +
          2 ^ 59 * (|C m l| * |C m' l'|)) :=
        sum_le_sum fun m hm ↦ sum_le_sum fun l hl ↦ sum_le_sum fun m' hm' ↦
          sum_le_sum fun l' hl' ↦ hterm m hm l hl m' hm' l' hl'
    _ = (extValue L j k : ℝ) + 2 ^ 59 * (coeffAbsSum j k : ℝ) ^ 2 := by
        have hsq : ∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
            2 ^ 59 * (|C m l| * |C m' l'|) = 2 ^ 59 * (coeffAbsSum j k : ℝ) ^ 2 := by
          have h4 : ∀ f : ℕ → ℕ → ℝ, (∑ m ∈ range 301, ∑ l ∈ range 150, f m l) ^ 2 =
              ∑ m ∈ range 301, ∑ l ∈ range 150, ∑ m' ∈ range 301, ∑ l' ∈ range 150,
                f m l * f m' l' := fun f ↦ by
            rw [sq, sum_mul]
            refine sum_congr rfl fun m _ ↦ ?_
            rw [sum_mul]
            refine sum_congr rfl fun l _ ↦ ?_
            rw [mul_sum]
            exact sum_congr rfl fun m' _ ↦ by rw [mul_sum]
          rw [hS, h4, mul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun l _ ↦ ?_
          rw [mul_sum]
          exact sum_congr rfl fun m' _ ↦ by rw [mul_sum]
        rw [hprog, ← hsq]
        simp only [← sum_add_distrib]

end NavierStokes.Nonuniqueness.FiniteRank
