/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.AngularTables

/-!
# The accuracy of the angular values

For degrees `l, l' ≤ 99` with `angularModeCheck`, the stored angular value `angularModeFixed n`
is within `1/2 + 793 W / 2 ^ (20 + 2 (l + l'))` of `2 ^ 54` times the angular integral
`compensationAngularIntegral n`, `W` the weight sum of the two runs
(`abs_angularModeFixed_sub_le`): the fixed-point moments are within `W` of the scaled integral
(`abs_compensationAngularIntegral_sub_fixed_le`), the `π` part carries the error of `piFixed 71`
(at most `396` per unit, and the `π` part is at most `2 W`), and the rounding adds `1/2`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball PDE.Analysis Finset

/-- The integer coefficient of the sine moment's π-part has magnitude at most one. -/
theorem abs_sinPiInt_le (F : ℤ) : |sinPiInt F| ≤ 1 := by
  unfold sinPiInt
  split_ifs <;> simp_all

/-- The integer π-part of a product-to-sum pair has magnitude at most two, independently of its
frequencies and sine/cosine choices. -/
theorem abs_pairPiInt_le (s s' : Bool) (f B : ℤ) : |pairPiInt s s' f B| ≤ 2 := by
  unfold pairPiInt
  have h1 := abs_sinPiInt_le (f + B)
  have h2 := abs_sinPiInt_le (f - B)
  cases s <;> cases s' <;> simp only [abs_zero] <;> norm_num <;>
    first
    | (calc |sinPiInt (f + B) - sinPiInt (f - B)| ≤ |sinPiInt (f + B)| + |sinPiInt (f - B)| :=
          abs_sub _ _
        _ ≤ 2 := by linarith)
    | (calc |sinPiInt (f + B) + sinPiInt (f - B)| ≤ |sinPiInt (f + B)| + |sinPiInt (f - B)| :=
          abs_add_le _ _
        _ ≤ 2 := by linarith)

/-- The π-part of a nonnegatively weighted angular run is bounded by twice its total coefficient
weight. -/
theorem abs_scaledPiInt_le (N : ℕ) (wt : ℕ → ℕ) (f : ℕ → ℤ) (s : Bool) (t : TrigTerm) :
    |scaledPiInt N wt f s t| ≤ 2 * scaledWeight N wt := by
  unfold scaledPiInt scaledWeight
  calc |∑ k ∈ range N, (wt k : ℤ) * pairPiInt s t.isSin (f k) t.freq|
      ≤ ∑ k ∈ range N, |(wt k : ℤ) * pairPiInt s t.isSin (f k) t.freq| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range N, 2 * (wt k : ℤ) := sum_le_sum fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ wt k)]
        have := abs_pairPiInt_le s t.isSin (f k) t.freq
        nlinarith
    _ = 2 * ((∑ k ∈ range N, wt k : ℕ) : ℤ) := by rw [← mul_sum]; push_cast; rfl

/-- The combinations `X + Y`, `-X + Y` and `X - Y` share the bound twice the total run weight, so
all product-to-sum signs use one estimate. -/
theorem abs_two_runs_le {X Y : ℤ} {a b : ℕ} (hX : |X| ≤ 2 * (a : ℤ)) (hY : |Y| ≤ 2 * (b : ℤ)) :
    |X + Y| ≤ 2 * ((a + b : ℕ) : ℤ) ∧ |-X + Y| ≤ 2 * ((a + b : ℕ) : ℤ) ∧
      |X + -Y| ≤ 2 * ((a + b : ℕ) : ℤ) := by
  push_cast
  refine ⟨(abs_add_le _ _).trans (by linarith), (abs_add_le _ _).trans (by rw [abs_neg]; linarith),
    (abs_add_le _ _).trans (by rw [abs_neg]; linarith)⟩

/-- For any mode degrees, frame components and output frequency, the integer π-part of the collected
angular moment is bounded by twice its total run weight. -/
theorem abs_angularMomentPi_le (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3)
    (n : ℕ) : |angularMomentPi k l k' l' i j n| ≤ 2 * angularMomentWeight k l k' l' i j := by
  have hP := fun N wt f s t ↦ abs_scaledPiInt_le N wt f s t
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [angularMomentPi, angularMomentWeight, collectedAngularSum, h₁, h₂, id]
  · exact (abs_two_runs_le (hP _ _ _ _ _) (hP _ _ _ _ _)).1
  · exact (abs_two_runs_le (hP _ _ _ _ _) (hP _ _ _ _ _)).2.1
  · simp
  · exact (abs_two_runs_le (hP _ _ _ _ _) (hP _ _ _ _ _)).2.1
  · exact (abs_two_runs_le (hP _ _ _ _ _) (hP _ _ _ _ _)).2.2
  all_goals simp

/-- Computing the angular weight through coefficient convolutions gives exactly the sum of the
abstract run weights. -/
theorem angularWeightFast_eq (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) :
    angularWeightFast k l k' l' i j = angularMomentWeight k l k' l' i j := by
  unfold angularWeightFast angularMomentWeight
  simp only [scaledWeight_conv]

set_option exponentiation.threshold 600 in
/-- The stored angular value is within `1/2 + 793 W / 2 ^ (20 + 2 (l + l'))` of `2 ^ 54` times the
angular integral. -/
theorem abs_angularModeFixed_sub_le {k : ModeKind} {l : ℕ} {k' : ModeKind} {l' : ℕ}
    {i j : Fin 3} {n : ℕ} (hl : l ≤ 99) (hl' : l' ≤ 99)
    (hc : angularModeCheck k l k' l' i j = true) (hn : n < 150) :
    |(angularModeFixed k l k' l' i j n : ℝ) - 2 ^ 54 * compensationAngularIntegral k l k' l' i j n|
      ≤ 1 / 2 + 793 * (angularMomentWeight k l k' l' i j : ℝ) / 2 ^ (20 + 2 * (l + l')) := by
  unfold angularModeCheck at hc
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.mul_eq] at hc
  have hW : angularMomentWeight k l k' l' i j * 2 ^ (72 + 2) < 2 ^ 500 := by
    rw [← angularWeightFast_eq]; exact hc.1
  have hW' : angularMomentWeight k l k' l' i j < 2 ^ 500 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hW
  have hrat := angularMomentRatFast_eq (w := 72) (Wd := 500) (L := 150) k l k' l' i j hW hn
  have hpi := angularMomentPiFast_eq (Wd := 500) k l k' l' i j hW' n
  have hround := abs_roundShift_sub_le (20 + 2 * (l + l')) (by omega)
    (angularMomentRatFast 72 500 150 k l k' l' i j n +
      piFixed 71 * angularMomentPiFast 500 k l k' l' i j n)
  have hint := abs_compensationAngularIntegral_sub_fixed_le 72 k hl k' hl' i j n
  have hpif := abs_piFixed_sub_le 71
  have hPi := abs_angularMomentPi_le k l k' l' i j n
  unfold angularModeFixed
  rw [hrat, hpi] at hround ⊢
  set W := (angularMomentWeight k l k' l' i j : ℝ)
  set R := (angularMomentRat 72 k l k' l' i j n : ℝ)
  set P := (angularMomentPi k l k' l' i j n : ℝ)
  set A := compensationAngularIntegral k l k' l' i j n
  have hPiR : |P| ≤ 2 * W := by
    have h' : ((|angularMomentPi k l k' l' i j n| : ℤ) : ℝ) ≤
        ((2 * (angularMomentWeight k l k' l' i j : ℤ) : ℤ) : ℝ) := by exact_mod_cast hPi
    push_cast at h'
    exact h'
  have hg : (2 : ℝ) ^ (20 + 2 * (l + l')) * 2 ^ 54 = 2 ^ (72 + 1) * (2 * 4 ^ (l + l')) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ', ← pow_add, ← pow_add]
    congr 1
    omega
  have hgpos : (0 : ℝ) < 2 ^ (20 + 2 * (l + l')) := by positivity
  -- the error of the combination
  have hc1 : |(R + (piFixed 71 : ℝ) * P) - 2 ^ (72 + 1) * (2 * 4 ^ (l + l')) * A| ≤ 793 * W := by
    have e : (R + (piFixed 71 : ℝ) * P) - 2 ^ (72 + 1) * (2 * 4 ^ (l + l')) * A =
        -(2 ^ (72 + 1) * (2 * 4 ^ (l + l')) * A - (R + Real.pi * 2 ^ (72 + 1) * P / 4)) +
          ((piFixed 71 : ℝ) - 2 ^ 71 * Real.pi) * P := by ring
    rw [e]
    calc |-(2 ^ (72 + 1) * (2 * 4 ^ (l + l')) * A - (R + Real.pi * 2 ^ (72 + 1) * P / 4)) +
          ((piFixed 71 : ℝ) - 2 ^ 71 * Real.pi) * P|
        ≤ W + (5 * 71 + 41) * (2 * W) := by
          refine (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact hint) ?_)
          rw [abs_mul]
          exact mul_le_mul hpif hPiR (abs_nonneg _) (by norm_num)
      _ = 793 * W := by ring
  push_cast at hround ⊢
  have key : |(R + (piFixed 71 : ℝ) * P) / 2 ^ (20 + 2 * (l + l')) - 2 ^ 54 * A| ≤
      793 * W / 2 ^ (20 + 2 * (l + l')) := by
    rw [show (R + (piFixed 71 : ℝ) * P) / 2 ^ (20 + 2 * (l + l')) - 2 ^ 54 * A =
        ((R + (piFixed 71 : ℝ) * P) - 2 ^ (72 + 1) * (2 * 4 ^ (l + l')) * A) /
          2 ^ (20 + 2 * (l + l')) by rw [← hg]; field_simp, abs_div, abs_of_pos hgpos]
    exact div_le_div_of_nonneg_right hc1 hgpos.le
  calc _ ≤ |(roundShift (20 + 2 * (l + l')) (angularMomentRat 72 k l k' l' i j n +
        piFixed 71 * angularMomentPi k l k' l' i j n) : ℝ) -
          (R + (piFixed 71 : ℝ) * P) / 2 ^ (20 + 2 * (l + l'))| +
        |(R + (piFixed 71 : ℝ) * P) / 2 ^ (20 + 2 * (l + l')) - 2 ^ 54 * A| := abs_sub_le _ _ _
    _ ≤ 1 / 2 + 793 * W / 2 ^ (20 + 2 * (l + l')) := add_le_add hround key

end NavierStokes.Nonuniqueness.Ball
