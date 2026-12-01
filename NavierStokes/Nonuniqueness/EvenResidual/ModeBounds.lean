/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.InstanceSpec
public import NavierStokes.Nonuniqueness.EvenResidual.FieldRows
public import NavierStokes.Nonuniqueness.Determinant.NodeModes
public import NavierStokes.Nonuniqueness.Determinant.ResidualStageBounds
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualTrig
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable1806

/-!
# The mode values of the even kernel against the real transforms

At the node `β_j = jπ/3612` (`evBeta`) the stored words of the even kernel are within `1` of
`2^62` times the cosines and sines of the node (`abs_evTrigWord_cos_sub_le`,
`abs_evTrigWord_sin_sub_le`), so the mode value of the transform `tr` is within `evModeErr tr m` of
`2^62` times the real transform `evTransform tr m` (`abs_evMode_sub_le`): the even sines
`sin ((2m+2)β)`, their derivatives, their second derivatives over `2^12`, the quotients of the even
sines by `sin β` (`2 ∑_{i ≤ m} cos ((2i+1)β)`), the derivatives of the odd cosines, the quotients
of the odd cosines by `cos β` by their recursion (`evCosQuot`) and the cosines `cos (2mβ)`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant

/-- The node `β_j = jπ/3612` of the even kernel. -/
def evBeta (j : ℕ) : ℝ := j * Real.pi / (2 * 1806)

/-- The even-kernel signed trigonometric word uses exactly the stored 1806-grid node decoder, with
its 64-bit biased-slot convention. -/
theorem evTrigWord_eq_nodeValue (i f j : ℕ) :
    evenKernel.trigWord i f j = nodeValue 1806 resTrigLit i f j := by
  unfold ResidualKernel.trigWord ResidualKernel.rawTrig nodeValue signedSlot
  rw [slotBias_succ 63]
  rfl

/-- At every node `β_j = j*π/3612` and frequency, the stored cosine word differs from
`2^62*cos(f*β_j)` by at most one. -/
theorem abs_evTrigWord_cos_sub_le (f j : ℕ) :
    |(evenKernel.trigWord 0 f j : ℝ) - 2 ^ 62 * Real.cos (f * evBeta j)| ≤ 1 := by
  have h := nodeValue_cos_sound (by norm_num) storedTrig1806 f j
  rw [evTrigWord_eq_nodeValue, evBeta]
  push_cast at h
  exact h

/-- At every node `β_j = j*π/3612` and frequency, the stored sine word differs from
`2^62*sin(f*β_j)` by at most one. -/
theorem abs_evTrigWord_sin_sub_le (f j : ℕ) :
    |(evenKernel.trigWord 1 f j : ℝ) - 2 ^ 62 * Real.sin (f * evBeta j)| ≤ 1 := by
  have h := nodeValue_sin_sound (by norm_num) storedTrig1806 f j
  rw [evTrigWord_eq_nodeValue, evBeta]
  push_cast at h
  exact h

/-! ### The transforms -/

/-- The quotients `cos ((2m+1)β) / cos β` by their recursion: `1`, then
`Q_{m+1} = -Q_m + 2 cos ((2m+2)β)`. -/
def evCosQuot (β : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => -evCosQuot β m + 2 * Real.cos ((2 * (m : ℝ) + 2) * β)

/-- The real transforms of the even kernel at the scale `2^62` of the mode values. -/
def evTransform (tr m : ℕ) (β : ℝ) : ℝ :=
  match tr with
  | 0 => evenMode m β
  | 1 => evenModeDeriv m β
  | 2 => evenModeDeriv2 m β / 2 ^ 12
  | 3 => evenModeQuot m β
  | 4 => -(2 * (m : ℝ) + 1) * Real.sin ((2 * (m : ℝ) + 1) * β)
  | 5 => evCosQuot β m
  | _ => Real.cos (2 * (m : ℝ) * β)

/-- The error of the mode value of the transform `tr` against `2^62` times the transform. -/
def evModeErr (tr m : ℕ) : ℝ :=
  match tr with
  | 0 => 1
  | 1 => 2 * m + 2
  | 2 => (2 * (m : ℝ) + 2) ^ 2 / 2 ^ 12 + 1
  | 3 => 2 * m + 2
  | 4 => 2 * m + 1
  | 5 => 2 * m
  | _ => 1

private theorem evenKernel_α : evenKernel.α = 2 ^ 82 := rfl

/-- The even sine mode inherits the unit error of its stored sine word at scale `2^62`, with no
restriction on the radial index. -/
theorem abs_evMode_sub_le_zero (j m : ℕ) :
    |(evMode evenKernel 0 j m : ℝ) - 2 ^ 62 * evTransform 0 m (evBeta j)| ≤ evModeErr 0 m := by
  rw [evMode_zero (by rw [evenKernel_α]; norm_num) j m]
  have h := abs_evTrigWord_sin_sub_le (2 * m + 2) j
  simp only [evTransform, evModeErr, evenMode]
  push_cast at h ⊢
  convert h using 3

/-- For `m ≤ 301`, the first even-mode derivative has error at most `2*m+2` at scale `2^62`,
obtained by weighting the cosine-word error by its frequency. -/
theorem abs_evMode_sub_le_one {j m : ℕ} (hm : m ≤ 301) :
    |(evMode evenKernel 1 j m : ℝ) - 2 ^ 62 * evTransform 1 m (evBeta j)| ≤ evModeErr 1 m := by
  rw [evMode_one (by rw [evenKernel_α]; nlinarith) j]
  have h := abs_evTrigWord_cos_sub_le (2 * m + 2) j
  simp only [evTransform, evModeErr, evenModeDeriv]
  push_cast at h ⊢
  rw [show (2 * (m : ℝ) + 2) * (evenKernel.trigWord 0 (2 * m + 2) j : ℝ) -
      2 ^ 62 * ((2 * m + 2) * Real.cos ((2 * m + 2) * evBeta j)) =
      (2 * m + 2) * ((evenKernel.trigWord 0 (2 * m + 2) j : ℝ) -
        2 ^ 62 * Real.cos ((2 * m + 2) * evBeta j)) by ring, abs_mul,
    abs_of_pos (by positivity)]
  have hp : (0 : ℝ) < 2 * m + 2 := by positivity
  have := mul_le_mul_of_nonneg_left h hp.le
  simpa using this

/-- For `m ≤ 301`, the second-derivative transform divided by `2^12` has error at most
`(2*m+2)^2/2^12+1`, including the integer-division rounding error. -/
theorem abs_evMode_sub_le_two {j m : ℕ} (hm : m ≤ 301) :
    |(evMode evenKernel 2 j m : ℝ) - 2 ^ 62 * evTransform 2 m (evBeta j)| ≤ evModeErr 2 m := by
  rw [evMode_two (by rw [evenKernel_α]; nlinarith) j]
  have h := abs_evTrigWord_sin_sub_le (2 * m + 2) j
  set w := evenKernel.trigWord 1 (2 * m + 2) j
  set X : ℤ := -(2 * m + 2) ^ 2 * w + 2 ^ 11
  have h1 := Int.ediv_mul_le X (by norm_num : (2 : ℤ) ^ 12 ≠ 0)
  have h2 := Int.lt_ediv_add_one_mul_self X (by norm_num : (0 : ℤ) < 2 ^ 12)
  have h1' : ((X / 2 ^ 12 : ℤ) : ℝ) * 2 ^ 12 ≤ (X : ℝ) := by exact_mod_cast h1
  have h2' : (X : ℝ) < ((X / 2 ^ 12 : ℤ) + 1 : ℝ) * 2 ^ 12 := by exact_mod_cast h2
  have hX : (X : ℝ) = -(2 * m + 2) ^ 2 * w + 2 ^ 11 := by simp only [X]; push_cast; ring
  simp only [evTransform, evModeErr, evenModeDeriv2]
  set s := Real.sin ((2 * (m : ℝ) + 2) * evBeta j)
  have hs : |(w : ℝ) - 2 ^ 62 * s| ≤ 1 := by
    have : ((2 * m + 2 : ℕ) : ℝ) * evBeta j = (2 * (m : ℝ) + 2) * evBeta j := by push_cast; ring
    rw [this] at h; exact h
  have hm2 : (0 : ℝ) ≤ (2 * m + 2) ^ 2 := by positivity
  rw [abs_le] at hs ⊢
  constructor
  · nlinarith
  · nlinarith

/-- For `m ≤ 301`, the regularized even-sine quotient accumulates error at most `2*m+2` at scale
`2^62`; the packed recurrence agrees with the sum of odd cosines. -/
theorem abs_evMode_sub_le_three (j : ℕ) : ∀ {m : ℕ}, m ≤ 301 →
    |(evMode evenKernel 3 j m : ℝ) - 2 ^ 62 * evTransform 3 m (evBeta j)| ≤ evModeErr 3 m := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [evMode_three_zero (by rw [evenKernel_α]; norm_num) j]
    have h := abs_evTrigWord_cos_sub_le 1 j
    have e : (((2 * evenKernel.trigWord 0 1 j : ℤ)) : ℝ) - 2 ^ 62 * evTransform 3 0 (evBeta j) =
        2 * ((evenKernel.trigWord 0 1 j : ℝ) - 2 ^ 62 * Real.cos ((1 : ℕ) * evBeta j)) := by
      simp only [evTransform, evenModeQuot, zero_add, range_one, sum_singleton]
      push_cast
      ring_nf
    rw [e, abs_mul, abs_two]
    simp only [evModeErr]
    push_cast at h ⊢
    linarith
  | succ n ih =>
    intro hm
    have hprev := ih (by omega)
    have hb := natAbs_evMode_le evenKernel_α (tr := 3) (m := n) (by norm_num) (by omega) j
    have hb' : |evMode evenKernel 3 j n| ≤ 2 ^ 73 := by rw [Int.abs_eq_natAbs]; exact_mod_cast hb
    have hb'' := abs_le.mp hb'
    have hr : (0 : ℤ) ≤ evenKernel.rawTrig 0 (2 * n + 3) j := Int.natCast_nonneg _
    rw [evMode_three_succ (by rw [evenKernel_α]; push_cast; linarith)]
    have h := abs_evTrigWord_cos_sub_le (2 * n + 3) j
    simp only [evTransform, evModeErr, evenModeQuot] at hprev ⊢
    rw [sum_range_succ]
    push_cast at h hprev ⊢
    have e : ((2 * n + 3 : ℕ) : ℝ) = 2 * ((n : ℝ) + 1) + 1 := by push_cast; ring
    rw [show (2 * (n : ℝ) + 3) = 2 * ((n : ℝ) + 1) + 1 by ring] at h
    rw [show (evMode evenKernel 3 j n : ℝ) + 2 * evenKernel.trigWord 0 (2 * n + 3) j -
        2 ^ 62 * (∑ i ∈ range (n + 1), 2 * Real.cos ((2 * (i : ℝ) + 1) * evBeta j) +
          2 * Real.cos ((2 * ((n : ℝ) + 1) + 1) * evBeta j)) =
        ((evMode evenKernel 3 j n : ℝ) -
          2 ^ 62 * ∑ i ∈ range (n + 1), 2 * Real.cos ((2 * (i : ℝ) + 1) * evBeta j)) +
        2 * ((evenKernel.trigWord 0 (2 * n + 3) j : ℝ) -
          2 ^ 62 * Real.cos ((2 * ((n : ℝ) + 1) + 1) * evBeta j)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith

/-- For `m ≤ 301`, the derivative of the odd pressure cosine has error at most `2*m+1` at scale
`2^62`, with the derivative sign included. -/
theorem abs_evMode_sub_le_four {j m : ℕ} (hm : m ≤ 301) :
    |(evMode evenKernel 4 j m : ℝ) - 2 ^ 62 * evTransform 4 m (evBeta j)| ≤ evModeErr 4 m := by
  rw [evMode_four (by rw [evenKernel_α]; nlinarith) j]
  have h := abs_evTrigWord_sin_sub_le (2 * m + 1) j
  simp only [evTransform, evModeErr]
  push_cast at h ⊢
  rw [show -(2 * (m : ℝ) + 1) * (evenKernel.trigWord 1 (2 * m + 1) j : ℝ) -
      2 ^ 62 * (-(2 * m + 1) * Real.sin ((2 * m + 1) * evBeta j)) =
      -(2 * m + 1) * ((evenKernel.trigWord 1 (2 * m + 1) j : ℝ) -
        2 ^ 62 * Real.sin ((2 * m + 1) * evBeta j)) by ring, abs_mul, abs_neg,
    abs_of_pos (by positivity)]
  have hp : (0 : ℝ) < 2 * m + 1 := by positivity
  have := mul_le_mul_of_nonneg_left h hp.le
  simpa using this

/-- For `m ≤ 301`, the recursively evaluated odd-cosine quotient has error at most `2*m` at scale
`2^62`; its constant initial mode is exact. -/
theorem abs_evMode_sub_le_five (j : ℕ) : ∀ {m : ℕ}, m ≤ 301 →
    |(evMode evenKernel 5 j m : ℝ) - 2 ^ 62 * evTransform 5 m (evBeta j)| ≤ evModeErr 5 m := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [evMode_five_zero j]
    simp [evTransform, evModeErr, evCosQuot]
    norm_num
  | succ n ih =>
    intro hm
    have hprev := ih (by omega)
    have hb := natAbs_evMode_le evenKernel_α (tr := 5) (m := n) (by norm_num) (by omega) j
    have hb' : |evMode evenKernel 5 j n| ≤ 2 ^ 73 := by rw [Int.abs_eq_natAbs]; exact_mod_cast hb
    have hb'' := abs_le.mp hb'
    rw [evMode_five_succ (by rw [evenKernel_α]; push_cast; linarith)]
    have h := abs_evTrigWord_cos_sub_le (2 * n + 2) j
    simp only [evTransform, evModeErr, evCosQuot] at hprev ⊢
    push_cast at h hprev ⊢
    rw [show -(evMode evenKernel 5 j n : ℝ) + 2 * evenKernel.trigWord 0 (2 * n + 2) j -
        2 ^ 62 * (-evCosQuot (evBeta j) n + 2 * Real.cos ((2 * n + 2) * evBeta j)) =
        -((evMode evenKernel 5 j n : ℝ) - 2 ^ 62 * evCosQuot (evBeta j) n) +
        2 * ((evenKernel.trigWord 0 (2 * n + 2) j : ℝ) -
          2 ^ 62 * Real.cos ((2 * n + 2) * evBeta j)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_two]
    linarith

/-- The table transform `cos (2*m*β)` inherits the unit cosine-word error at scale `2^62`, without a
radial-index restriction. -/
theorem abs_evMode_sub_le_six (j m : ℕ) :
    |(evMode evenKernel 6 j m : ℝ) - 2 ^ 62 * evTransform 6 m (evBeta j)| ≤ evModeErr 6 m := by
  rw [evMode_six (by rw [evenKernel_α]; norm_num) j m]
  have h := abs_evTrigWord_cos_sub_le (2 * m) j
  simp only [evTransform, evModeErr]
  push_cast at h ⊢
  exact h

/-- **The mode values.** Every mode value of index `m ≤ 301` is within `evModeErr tr m` of `2^62`
times its real transform at the node. -/
theorem abs_evMode_sub_le {tr m : ℕ} (htr : tr < 7) (hm : m ≤ 301) (j : ℕ) :
    |(evMode evenKernel tr j m : ℝ) - 2 ^ 62 * evTransform tr m (evBeta j)| ≤ evModeErr tr m := by
  interval_cases tr
  · exact abs_evMode_sub_le_zero j m
  · exact abs_evMode_sub_le_one hm
  · exact abs_evMode_sub_le_two hm
  · exact abs_evMode_sub_le_three j hm
  · exact abs_evMode_sub_le_four hm
  · exact abs_evMode_sub_le_five j hm
  · exact abs_evMode_sub_le_six j m

end NavierStokes.Nonuniqueness.EvenResidual
