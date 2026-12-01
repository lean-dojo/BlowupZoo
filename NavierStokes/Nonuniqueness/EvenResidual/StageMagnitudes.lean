/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvStageSums0
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvStageSums1
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvStageSums2
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvStageSums3
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvStageSums4
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvStageSums5
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvStageSums6
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.EvFamilySums

/-!
# Magnitudes of the stored data of the even kernel

The node-independent numbers of the row error budget of the even kernel, from the checked literals
of `Certificates/EvStageSums*` and `Certificates/EvFamilySums`. The real transforms are bounded at
every `β` by `evTransformMax` (`abs_evTransform_le`), so the real first-stage values and the error
sums of `abs_evStageVal_sub_le` are bounded by natural numbers over `2^12` read from the weighted
absolute columns: `|evStageReal a v l β| ≤ evStageAbsNum a v l / 2^12`
(`abs_evStageReal_le_num`) and `evStageErr a v l ≤ evStageErrNum a v l / 2^12`
(`evStageErr_le_num`), for the fields `a < 19`, the vectors `v < 17` and the columns `l < 150`.
The rows of the kernel family `f < 12` sum to `evFamAbsNum f l` in absolute value
(`sum_abs_evFamRowInt_eq_num`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant

/-! ### The transforms -/

/-- The bounds of the real transforms at every `β`. -/
def evTransformMax (tr m : ℕ) : ℝ :=
  match tr with
  | 0 => 1
  | 1 => 2 * m + 2
  | 2 => (2 * (m : ℝ) + 2) ^ 2 / 2 ^ 12
  | 3 => 2 * m + 2
  | 4 => 2 * m + 1
  | 5 => 2 * m + 1
  | _ => 1

/-- The regularized odd-cosine quotient has magnitude at most `2*m+1` at every β; its recurrence
adds at most two at each step. -/
theorem abs_evCosQuot_le (β : ℝ) (m : ℕ) : |evCosQuot β m| ≤ 2 * m + 1 := by
  induction m with
  | zero => simp [evCosQuot]
  | succ n ih =>
    simp only [evCosQuot]
    have hc := Real.abs_cos_le_one ((2 * (n : ℝ) + 2) * β)
    calc |-evCosQuot β n + 2 * Real.cos ((2 * (n : ℝ) + 2) * β)|
        ≤ |evCosQuot β n| + 2 * |Real.cos ((2 * (n : ℝ) + 2) * β)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_mul, abs_two]
      _ ≤ 2 * n + 1 + 2 * 1 := by linarith
      _ = 2 * ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- Each real transform obeys its mode-dependent uniform bound, including the derivative frequency
factors, the `2^-12` second-derivative scaling and the regularized quotient transforms. -/
theorem abs_evTransform_le (tr m : ℕ) (β : ℝ) : |evTransform tr m β| ≤ evTransformMax tr m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  match tr with
  | 0 => exact Real.abs_sin_le_one _
  | 1 =>
    simp only [evTransform, evTransformMax, evenModeDeriv]
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * m + 2)]
    have := Real.abs_cos_le_one ((2 * (m : ℝ) + 2) * β)
    nlinarith
  | 2 =>
    simp only [evTransform, evTransformMax, evenModeDeriv2]
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * m + 2) ^ 2),
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 12)]
    have := Real.abs_sin_le_one ((2 * (m : ℝ) + 2) * β)
    have h2 : (0 : ℝ) ≤ (2 * m + 2) ^ 2 := by positivity
    gcongr
    nlinarith
  | 3 =>
    simp only [evTransform, evTransformMax, evenModeQuot]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ range (m + 1), |2 * Real.cos ((2 * (i : ℝ) + 1) * β)|
        ≤ ∑ _i ∈ range (m + 1), (2 : ℝ) := sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_two]
          linarith [Real.abs_cos_le_one ((2 * (i : ℝ) + 1) * β)]
      _ = 2 * m + 2 := by rw [sum_const, card_range]; ring
  | 4 =>
    simp only [evTransform, evTransformMax]
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * m + 1)]
    have := Real.abs_sin_le_one ((2 * (m : ℝ) + 1) * β)
    nlinarith
  | 5 => exact abs_evCosQuot_le β m
  | tr + 6 => exact Real.abs_cos_le_one _

/-! ### The first stage -/

/-- The checked weighted absolute columns of the data source `src`. -/
def evStageLit (src : ℕ) : ℕ :=
  cond (Nat.beq src 0) evStageLit0 <| cond (Nat.beq src 1) evStageLit1 <|
  cond (Nat.beq src 2) evStageLit2 <| cond (Nat.beq src 3) evStageLit3 <|
  cond (Nat.beq src 4) evStageLit4 <| cond (Nat.beq src 5) evStageLit5 <| evStageLit6

/-- For every source below 7 and stored field below 19, the selected literal reproduces the three
weighted absolute-column sums checked by `evStageCheck`. -/
theorem evStageLit_check {src a : ℕ} (hs : src < 7) (ha : a < 19) :
    evStageCheck (evStageLit src) src a = true := by
  interval_cases src
  · exact evStageLit0_check ⟨a, ha⟩
  · exact evStageLit1_check ⟨a, ha⟩
  · exact evStageLit2_check ⟨a, ha⟩
  · exact evStageLit3_check ⟨a, ha⟩
  · exact evStageLit4_check ⟨a, ha⟩
  · exact evStageLit5_check ⟨a, ha⟩
  · exact evStageLit6_check ⟨a, ha⟩

/-- The weighted absolute column `j` (weights `1`, `2m + 1`, `(2m + 1)^2`) of the data source
`src` at the field `a` and the column `l`. -/
def evStageS (src j a l : ℕ) : ℕ := slot 128 (450 * a + (150 * j + l)) (evStageLit src)

/-- The three literal columns are exactly the source absolute sums with weights `1`, `2*m+1` and
`(2*m+1)^2`, for each valid source, stored field and angular column. -/
theorem sum_abs_evSrcInt_wt {a src l j : ℕ} (ha : a < 19) (hs : src < 7) (hl : l < 150)
    (hj : j < 3) :
    ∑ m ∈ range (evNrows evenKernel src), |(evSrcInt src a l m : ℝ)| * (resStageWt j m : ℝ) =
      (evStageS src j a l : ℝ) :=
  sum_abs_evSrcInt_of_check (evStageLit_check hs ha) ha hs hl hj

/-- The numerator over `2^12` of `∑_m |d_m| w_m` for the transform `tr` from the three columns:
the weights `evTransformMax tr` (`err = false`) or `evModeErr tr` (`err = true`). -/
def evTrNum (err : Bool) (tr S0 S1 S2 : ℕ) : ℕ :=
  match tr with
  | 1 => 2 ^ 12 * (S0 + S1)
  | 2 => cond err (S2 + 2 * S1 + S0 + 2 ^ 12 * S0) (S2 + 2 * S1 + S0)
  | 3 => 2 ^ 12 * (S0 + S1)
  | 4 => 2 ^ 12 * S1
  | 5 => 2 ^ 12 * S1
  | _ => 2 ^ 12 * S0

private theorem sum_comb_le (c : ℕ → ℝ) (n : ℕ) (x0 x1 x2 : ℝ) (f : ℕ → ℝ)
    (hf : ∀ m, f m ≤ x0 * resStageWt 0 m + x1 * resStageWt 1 m + x2 * resStageWt 2 m) :
    ∑ m ∈ range n, |c m| * f m ≤ x0 * ∑ m ∈ range n, |c m| * (resStageWt 0 m : ℝ) +
      x1 * ∑ m ∈ range n, |c m| * (resStageWt 1 m : ℝ) +
      x2 * ∑ m ∈ range n, |c m| * (resStageWt 2 m : ℝ) := by
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun m _ ↦ ?_
  have := mul_le_mul_of_nonneg_left (hf m) (abs_nonneg (c m))
  linarith

/-- The weighted sums of the entries of a source against the weights of a transform. -/
theorem sum_abs_evSrcInt_mul_le {a src l : ℕ} (ha : a < 19) (hs : src < 7) (hl : l < 150)
    (err : Bool) (tr : ℕ) :
    ∑ m ∈ range (evNrows evenKernel src), |(evSrcInt src a l m : ℝ)| *
        (cond err (evModeErr tr m) (evTransformMax tr m)) ≤
      (evTrNum err tr (evStageS src 0 a l) (evStageS src 1 a l) (evStageS src 2 a l) : ℝ) /
        2 ^ 12 := by
  have h := fun x0 x1 x2 (hf : ∀ m, cond err (evModeErr tr m) (evTransformMax tr m) ≤
      x0 * resStageWt 0 m + x1 * resStageWt 1 m + x2 * resStageWt 2 m) ↦
    sum_comb_le (fun m ↦ (evSrcInt src a l m : ℝ)) (evNrows evenKernel src) x0 x1 x2 _ hf
  simp only [sum_abs_evSrcInt_wt ha hs hl (show 0 < 3 by norm_num),
    sum_abs_evSrcInt_wt ha hs hl (show 1 < 3 by norm_num),
    sum_abs_evSrcInt_wt ha hs hl (show 2 < 3 by norm_num)] at h
  rcases tr with _ | _ | _ | _ | _ | _ | tr
  · refine (h 1 0 0 fun m ↦ by cases err <;> simp [evModeErr, evTransformMax, resStageWt]).trans
      (le_of_eq ?_)
    simp only [evTrNum]; push_cast; ring
  · refine (h 1 1 0 fun m ↦ by
      cases err <;> simp [evModeErr, evTransformMax, resStageWt] <;> linarith).trans
      (le_of_eq ?_)
    simp only [evTrNum]; push_cast; ring
  · cases err
    · refine (h (1 / 2 ^ 12) (2 / 2 ^ 12) (1 / 2 ^ 12) fun m ↦ by
        simp [evTransformMax, resStageWt]; ring_nf; rfl).trans (le_of_eq ?_)
      simp only [evTrNum, Bool.cond_false]; push_cast; ring
    · refine (h (1 / 2 ^ 12 + 1) (2 / 2 ^ 12) (1 / 2 ^ 12) fun m ↦ by
        simp [evModeErr, resStageWt]; ring_nf; rfl).trans (le_of_eq ?_)
      simp only [evTrNum, Bool.cond_true]; push_cast; ring
  · refine (h 1 1 0 fun m ↦ by
      cases err <;> simp [evModeErr, evTransformMax, resStageWt] <;> linarith).trans
      (le_of_eq ?_)
    simp only [evTrNum]; push_cast; ring
  · refine (h 0 1 0 fun m ↦ by cases err <;> simp [evModeErr, evTransformMax, resStageWt]).trans
      (le_of_eq ?_)
    simp only [evTrNum]; push_cast; ring
  · refine (h 0 1 0 fun m ↦ by cases err <;> simp [evModeErr, evTransformMax, resStageWt]).trans
      (le_of_eq ?_)
    simp only [evTrNum]; push_cast; ring
  · refine (h 1 0 0 fun m ↦ by cases err <;> simp [evModeErr, evTransformMax, resStageWt]).trans
      (le_of_eq ?_)
    simp only [evTrNum]; push_cast; ring

/-- The numerator over `2^12` of the bound of `|evStageReal a v l β|`. -/
def evStageAbsNum (a v l : ℕ) : ℕ :=
  evTrNum false (evVTr v) (evStageS (evVSrc v) 0 a l) (evStageS (evVSrc v) 1 a l)
    (evStageS (evVSrc v) 2 a l)

/-- The numerator over `2^12` of the bound of the error sum `evStageErr a v l`. -/
def evStageErrNum (a v l : ℕ) : ℕ :=
  evTrNum true (evVTr v) (evStageS (evVSrc v) 0 a l) (evStageS (evVSrc v) 1 a l)
    (evStageS (evVSrc v) 2 a l)

/-- **The first-stage magnitudes**, at every `β`. -/
theorem abs_evStageReal_le_num {a v l : ℕ} (ha : a < 19) (hv : v < 17) (hl : l < 150) (β : ℝ) :
    |evStageReal a v l β| ≤ (evStageAbsNum a v l : ℝ) / 2 ^ 12 := by
  refine le_trans ?_ (sum_abs_evSrcInt_mul_le ha (evVSrc_lt hv) hl false (evVTr v))
  unfold evStageReal
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul, Bool.cond_false]
  exact mul_le_mul_of_nonneg_left (abs_evTransform_le _ _ _) (abs_nonneg _)

/-- **The first-stage errors.** -/
theorem evStageErr_le_num {a v l : ℕ} (ha : a < 19) (hv : v < 17) (hl : l < 150) :
    evStageErr a v l ≤ (evStageErrNum a v l : ℝ) / 2 ^ 12 :=
  sum_abs_evSrcInt_mul_le ha (evVSrc_lt hv) hl true (evVTr v)

/-! ### The families -/

/-- The checked sum `∑_u |evFamRowInt f l (2u + parity)|` of the row `l` of the kernel family
`f`. -/
def evFamAbsNum (f l : ℕ) : ℕ := slot 128 (150 * f + l) evFamAbsLit

/-- For each of the twelve families and 150 angular rows, the stored family numerator equals the sum
of absolute integer coefficients over its parity-selected compact slots. -/
theorem sum_abs_evFamRowInt_eq_num {f l : ℕ} (hf : f < 12) (hl : l < 150) :
    ∑ u ∈ range (evenKernel.famLen f), |(evFamRowInt f l (2 * u + evFamPar f) : ℝ)| =
      evFamAbsNum f l :=
  sum_abs_evFamRowInt_of_check (evFamAbsLit_check ⟨f, hf⟩) hf hl

end NavierStokes.Nonuniqueness.EvenResidual
