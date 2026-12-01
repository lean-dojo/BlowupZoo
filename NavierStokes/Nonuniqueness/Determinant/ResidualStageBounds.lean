/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualInstanceSpec
public import NavierStokes.Nonuniqueness.Determinant.ResidualPressure
public import NavierStokes.Nonuniqueness.Determinant.FieldLaurent
public import NavierStokes.Nonuniqueness.Determinant.ProfileLaurent
public import NavierStokes.Nonuniqueness.Determinant.NodeModes
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualTrig
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable1806

/-!
# The first-stage vectors of the residual kernel against their real values

At the node `β_j = jπ/3612` (`resBeta`) the stored words of the residual kernel are within `1`
of `2^62` times the cosines and sines of the node (`storedTrig1806`), so the mode value of the
transform `tr` is within `modeErr tr m` of `2^62` times the real transform `resTransform tr m`:
the odd cosines `cos ((2m+1)β)`, their derivatives, their second derivatives over `2^12`, the
even sines `sin ((2m+2)β)`, their derivatives, the quotients of the even sines by `cos β` and the
odd sines (`abs_mode_sub_le`).

The rows of a field source of the kernel are the rows of the coefficients of a field
(`nrows_eq_srcRows`), and the transform `2` gives the radial, polar and swirl rows of a field
(`radialRowOf_resTransform_two`, `polarRowOf_resTransform_two`, `swirlRowOf_resTransform_two`).
The first-stage values of the data of a family of fields against their real values are
`Shifted.abs_stageVal_sub_le`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset FiniteRank ResidualKernel

/-! ### Nodes and stored words -/

/-- The node `β_j = jπ/3612` of the residual kernel. -/
def resBeta (j : ℕ) : ℝ := j * Real.pi / (2 * 1806)

/-- The trigonometric literal of the residual kernel stores `trigTable 1806 62`. -/
theorem storedTrig1806 : StoredTrig 1806 resTrigLit := fun k ↦ by
  rw [resTrigLit_eq, ← NavierStokes.SpectralProfile.pairedWordEntry_trigTableWords1806,
    NavierStokes.SpectralProfile.trigTableWords1806_eq]

/-- The residual kernel signed trigonometric word is exactly the 1806-grid stored-node decoder, with
the common 64-bit slot bias. -/
theorem trigWord_eq_nodeValue (i f j : ℕ) :
    residualKernel.trigWord i f j = nodeValue 1806 resTrigLit i f j := by
  unfold ResidualKernel.trigWord ResidualKernel.rawTrig nodeValue signedSlot
  rw [slotBias_succ 63]
  rfl

/-- At any frequency and node angle `j*π/3612`, the stored residual cosine word approximates the
real cosine at scale `2^62` within one integer unit. -/
theorem abs_trigWord_cos_sub_le (f j : ℕ) :
    |(residualKernel.trigWord 0 f j : ℝ) - 2 ^ 62 * Real.cos (f * resBeta j)| ≤ 1 := by
  have h := nodeValue_cos_sound (by norm_num) storedTrig1806 f j
  rw [trigWord_eq_nodeValue, resBeta]
  push_cast at h
  exact h

/-- At any frequency and node angle `j*π/3612`, the stored residual sine word approximates the real
sine at scale `2^62` within one integer unit. -/
theorem abs_trigWord_sin_sub_le (f j : ℕ) :
    |(residualKernel.trigWord 1 f j : ℝ) - 2 ^ 62 * Real.sin (f * resBeta j)| ≤ 1 := by
  have h := nodeValue_sin_sound (by norm_num) storedTrig1806 f j
  rw [trigWord_eq_nodeValue, resBeta]
  push_cast at h
  exact h

/-! ### The transforms -/

/-- The real transforms of the residual kernel at the scale `2^62` of the mode values: `0` the odd
cosines `cos ((2m+1)β)`, `1` their derivatives, `2` their second derivatives over `2^12`, `3` the
even sines `sin ((2m+2)β)`, `4` their derivatives, `5` their quotients by `cos β` (the sine sums
of `pressModeQuot`), `6` the odd sines `sin ((2m+1)β)`. -/
def resTransform (tr m : ℕ) (β : ℝ) : ℝ :=
  match tr with
  | 0 => cosMode m β
  | 1 => cosModeDeriv m β
  | 2 => cosModeDeriv2 m β / 2 ^ 12
  | 3 => pressMode m β
  | 4 => pressModeDeriv m β
  | 5 => pressModeQuot m β
  | _ => sinMode m β

/-- The bound of the error of the mode value of the transform `tr` at `2^62`. -/
def modeErr (tr m : ℕ) : ℝ :=
  match tr with
  | 0 => 1
  | 1 => 2 * m + 1
  | 2 => 1 / 2 + (2 * m + 1) ^ 2 / 2 ^ 12
  | 3 => 1
  | 4 => 2 * m + 2
  | 5 => 2 * m + 2
  | _ => 1

/-- The bound of the transform `tr` at every `β`. -/
def transformMax (tr m : ℕ) : ℝ :=
  match tr with
  | 0 => 1
  | 1 => 2 * m + 1
  | 2 => (2 * m + 1) ^ 2 / 2 ^ 12
  | 3 => 1
  | 4 => 2 * m + 2
  | 5 => 2 * m + 2
  | _ => 1

/-- The regularized quotient of the first even pressure sine by `cos β` is `2*sin β`, including
where the denominator vanishes. -/
theorem pressModeQuot_zero (β : ℝ) : pressModeQuot 0 β = 2 * Real.sin β := by
  simp [pressModeQuot]

/-- The pressure quotient recurrence reverses the preceding quotient and adds twice the next odd
sine, matching the integer kernel recurrence. -/
theorem pressModeQuot_succ (m : ℕ) (β : ℝ) :
    pressModeQuot (m + 1) β = -pressModeQuot m β + 2 * Real.sin ((2 * (m : ℝ) + 3) * β) := by
  simp only [pressModeQuot]
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, ← sum_neg_distrib]
  rw [show (2 * ((m + 1 : ℕ) : ℝ) + 1) = 2 * (m : ℝ) + 3 by push_cast; ring]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  have := mem_range.mp hk
  rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
  ring

/-- The regularized pressure quotient has magnitude at most `2*m+2` at every β, by summing its `m+1`
signed sine terms. -/
theorem abs_pressModeQuot_le (m : ℕ) (β : ℝ) : |pressModeQuot m β| ≤ 2 * m + 2 := by
  unfold pressModeQuot
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ range (m + 1), |2 * (-1 : ℝ) ^ (m - k) * Real.sin ((2 * (k : ℝ) + 1) * β)|
      ≤ ∑ _k ∈ range (m + 1), (2 : ℝ) := sum_le_sum fun k _ ↦ by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_two]
        nlinarith [Real.abs_sin_le_one ((2 * (k : ℝ) + 1) * β)]
    _ = 2 * m + 2 := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- Every residual real transform satisfies its uniform mode bound, with the derivative frequency
factors, second-derivative scaling and regularized pressure quotient included. -/
theorem abs_resTransform_le (tr m : ℕ) (β : ℝ) : |resTransform tr m β| ≤ transformMax tr m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  match tr with
  | 0 => exact Real.abs_cos_le_one _
  | 1 =>
    simp only [resTransform, transformMax, cosModeDeriv]
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * m + 1)]
    nlinarith [Real.abs_sin_le_one ((2 * (m : ℝ) + 1) * β)]
  | 2 =>
    simp only [resTransform, transformMax, cosModeDeriv2]
    rw [abs_div, abs_mul, abs_neg, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2 * m + 1),
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 12)]
    gcongr
    nlinarith [Real.abs_cos_le_one ((2 * (m : ℝ) + 1) * β), sq_nonneg (2 * (m : ℝ) + 1)]
  | 3 => exact Real.abs_sin_le_one _
  | 4 =>
    simp only [resTransform, transformMax, pressModeDeriv]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * m + 2)]
    nlinarith [Real.abs_cos_le_one ((2 * (m : ℝ) + 2) * β)]
  | 5 => exact abs_pressModeQuot_le m β
  | _ + 6 => exact Real.abs_sin_le_one _

/-- **The mode values.** For `m ≤ 301` and every node `j`, the mode value of the transform `tr`
is within `modeErr tr m` of `2^62` times the real transform at `β_j`. -/
theorem abs_mode_sub_le {tr m : ℕ} (htr : tr < 7) (hm : m ≤ 301) (j : ℕ) :
    |(residualKernel.mode tr j m : ℝ) - 2 ^ 62 * resTransform tr m (resBeta j)| ≤
      modeErr tr m := by
  have hα : residualKernel.α = 2 ^ 82 := rfl
  have hc := fun f ↦ abs_trigWord_cos_sub_le f j
  have hs := fun f ↦ abs_trigWord_sin_sub_le f j
  set β := resBeta j
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h603 : 2 * m + 1 ≤ 603 := by omega
  interval_cases tr
  · rw [mode_zero (by rw [hα]; norm_num)]
    have := hc (2 * m + 1)
    push_cast at this
    exact this
  · have hα1 : (2 * m + 1) * 2 ^ 63 ≤ residualKernel.α := by
      rw [hα]
      calc (2 * m + 1) * 2 ^ 63 ≤ 603 * 2 ^ 63 := Nat.mul_le_mul_right _ h603
        _ ≤ 2 ^ 82 := by norm_num
    have h := hs (2 * m + 1)
    push_cast at h
    calc _ = |-(2 * (m : ℝ) + 1) * ((residualKernel.trigWord 1 (2 * m + 1) j : ℝ) -
          2 ^ 62 * Real.sin ((2 * (m : ℝ) + 1) * β))| := by
          rw [mode_one hα1]; congr 1; simp only [resTransform, cosModeDeriv]; push_cast; ring
      _ = (2 * (m : ℝ) + 1) * |(residualKernel.trigWord 1 (2 * m + 1) j : ℝ) -
          2 ^ 62 * Real.sin ((2 * (m : ℝ) + 1) * β)| := by
          rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * m + 1)]
      _ ≤ (2 * (m : ℝ) + 1) * 1 := by gcongr
      _ = modeErr 1 m := by simp only [modeErr]; ring
  · have hα2 : (2 * m + 1) ^ 2 * 2 ^ 63 ≤ residualKernel.α * 2 ^ 12 := by
      rw [hα]
      calc (2 * m + 1) ^ 2 * 2 ^ 63 ≤ 603 ^ 2 * 2 ^ 63 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h603 2)
        _ ≤ 2 ^ 82 * 2 ^ 12 := by norm_num
    set w := residualKernel.trigWord 0 (2 * m + 1) j
    have hw := hc (2 * m + 1)
    push_cast at hw
    have hr : (-(2 * (m : ℤ) + 1) ^ 2 * w + 2 ^ 11) / 2 ^ 12 =
        roundShift 12 (-(2 * (m : ℤ) + 1) ^ 2 * w) := by
      unfold roundShift; norm_num
    have h1 := abs_roundShift_sub_le 12 (by norm_num) (-(2 * (m : ℤ) + 1) ^ 2 * w)
    have h2 : |((-(2 * (m : ℤ) + 1) ^ 2 * w : ℤ) : ℝ) / 2 ^ 12 - 2 ^ 62 * resTransform 2 m β| ≤
        ((2 * (m : ℝ) + 1) ^ 2 / 2 ^ 12 : ℝ) := by
      calc _ = |(2 * (m : ℝ) + 1) ^ 2 / 2 ^ 12 *
            ((w : ℝ) - 2 ^ 62 * Real.cos ((2 * (m : ℝ) + 1) * β))| := by
            rw [← abs_neg]; congr 1; simp only [resTransform, cosModeDeriv2]; push_cast; ring
        _ = (2 * (m : ℝ) + 1) ^ 2 / 2 ^ 12 *
            |(w : ℝ) - 2 ^ 62 * Real.cos ((2 * (m : ℝ) + 1) * β)| := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * m + 1) ^ 2 / 2 ^ 12)]
        _ ≤ (2 * (m : ℝ) + 1) ^ 2 / 2 ^ 12 * 1 := by gcongr
        _ = _ := mul_one _
    calc _ = |(roundShift 12 (-(2 * (m : ℤ) + 1) ^ 2 * w) : ℝ) - 2 ^ 62 * resTransform 2 m β| := by
          rw [mode_two hα2, hr]
      _ ≤ |(roundShift 12 (-(2 * (m : ℤ) + 1) ^ 2 * w) : ℝ) -
            ((-(2 * (m : ℤ) + 1) ^ 2 * w : ℤ) : ℝ) / 2 ^ 12| +
          |((-(2 * (m : ℤ) + 1) ^ 2 * w : ℤ) : ℝ) / 2 ^ 12 - 2 ^ 62 * resTransform 2 m β| :=
          abs_sub_le _ _ _
      _ ≤ 1 / 2 + (2 * m + 1) ^ 2 / 2 ^ 12 := add_le_add h1 h2
      _ = modeErr 2 m := rfl
  · rw [mode_three (by rw [hα]; norm_num)]
    have := hs (2 * m + 2)
    push_cast at this
    exact this
  · have hα4 : (2 * m + 2) * 2 ^ 63 ≤ residualKernel.α := by
      rw [hα]
      calc (2 * m + 2) * 2 ^ 63 ≤ 604 * 2 ^ 63 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 ^ 82 := by norm_num
    have h := hc (2 * m + 2)
    push_cast at h
    calc _ = |(2 * (m : ℝ) + 2) * ((residualKernel.trigWord 0 (2 * m + 2) j : ℝ) -
          2 ^ 62 * Real.cos ((2 * (m : ℝ) + 2) * β))| := by
          rw [mode_four hα4]; congr 1; simp only [resTransform, pressModeDeriv]; push_cast; ring
      _ = (2 * (m : ℝ) + 2) * |(residualKernel.trigWord 0 (2 * m + 2) j : ℝ) -
          2 ^ 62 * Real.cos ((2 * (m : ℝ) + 2) * β)| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * m + 2)]
      _ ≤ (2 * (m : ℝ) + 2) * 1 := by gcongr
      _ = modeErr 4 m := by simp only [modeErr]; ring
  · have key : ∀ n ≤ 301, |(residualKernel.mode 5 j n : ℝ) - 2 ^ 62 * pressModeQuot n β| ≤
        2 * (n : ℝ) + 2 := by
      intro n hn
      induction n with
      | zero =>
        rw [mode_five_zero (by rw [hα]; norm_num), pressModeQuot_zero]
        have := hs 1
        push_cast at this ⊢
        rw [one_mul] at this
        rw [abs_le] at this ⊢
        constructor <;> linarith [this.1, this.2]
      | succ n ih =>
        have hb := natAbs_mode_le hα (tr := 5) (by norm_num) (by omega : n ≤ 301) j
        have h1 : residualKernel.mode 5 j n ≤ 2 ^ 73 :=
          Int.le_natAbs.trans (by exact_mod_cast hb)
        rw [mode_five_succ (by rw [hα]; push_cast; linarith), pressModeQuot_succ]
        have h2 := hs (2 * n + 3)
        push_cast at h2 ⊢
        have ih' := ih (by omega)
        rw [abs_le] at h2 ih' ⊢
        constructor <;> linarith [h2.1, h2.2, ih'.1, ih'.2]
    exact key m hm
  · rw [mode_six (by rw [hα]; norm_num)]
    have := hs (2 * m + 1)
    push_cast at this
    exact this

/-! ### The rows of the field sources -/

/-- The field sources of the kernel have the rows of the coefficients of a field. -/
theorem nrows_eq_srcRows {src : ℕ} (hs : src < 3) :
    residualKernel.nrows src = srcRows 300 src := by
  interval_cases src <;> rfl

/-! ### The transform `2` as rows of the fields -/

section Rows

variable {M L : ℕ} (B : OddCoefficients M L) (l : Fin L) (β : ℝ)

/-- The radial row of the transform `2` is the radial row of the second derivatives over `2^12`. -/
theorem radialRowOf_resTransform_two :
    B.radialRowOf (resTransform 2) l β = B.radialRowOf cosModeDeriv2 l β / 2 ^ 12 := by
  simp only [OddCoefficients.radialRowOf, oddModeOf, resTransform, sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> ring

/-- The polar row of the transform `2` is the polar row of the second derivatives over `2^12`. -/
theorem polarRowOf_resTransform_two :
    B.polarRowOf (resTransform 2) l β = B.polarRowOf cosModeDeriv2 l β / 2 ^ 12 := by
  simp only [OddCoefficients.polarRowOf, oddModeOf, resTransform, sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> ring

/-- The swirl row of the transform `2` is the swirl row of the second derivatives over `2^12`. -/
theorem swirlRowOf_resTransform_two :
    B.swirlRowOf (resTransform 2) l β = B.swirlRowOf cosModeDeriv2 l β / 2 ^ 12 := by
  simp only [OddCoefficients.swirlRowOf, oddModeOf, resTransform, sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> ring

end Rows

end NavierStokes.Nonuniqueness.Determinant
