/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualStageMagnitudes
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualMagnitudeSums

/-!
# Magnitudes of the data of the residual kernel of a family

For a family with its stored weighted columns (`R : ResidualStages 𝒟`), as in
`NavierStokes.Nonuniqueness.Determinant.ResidualStageMagnitudes`:
`stageAbs R a v l = stageAbsNum R a v l / 2^49` and the weighted error sum of `abs_stageVal_sub_le`
is `stageErrNum R a v l / 2^49` (`stageAbs_eq`, `stageErrSum_eq`), for the fields `a < 25`, the
vectors `v < 15` and the columns `l < 150`, so the first-stage values are within
`stageErrNum R a v l / 2^12` of `2^99` times their real values (`abs_stageVal_sub_le_num`). The
profile and family magnitudes are those of the route.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open CAS.Numerics Finset ResidualKernel

variable {𝒟 : TableFamily} (ℛ : ResidualStages 𝒟)

/-! ### The field first stage -/

/-- The weighted absolute column `j` (weights `1`, `2m + 1`, `(2m + 1)^2`) of the data source
`src` at the field `a` and the column `l`, at the scale `2^37`. -/
def resStageS (src j a l : ℕ) : ℕ := slot 128 (450 * a + (3 * l + j)) (ℛ.stageLit src)

/-- The weighted absolute sums of the coefficients of a source, from the checked columns. -/
theorem sum_abs_resSrcCoeff_wt {a src l j : ℕ} (ha : a < 25) (hs : src < 7) (hl : l < 150)
    (hj : j < 3) :
    ∑ m ∈ range (residualKernel.nrows src), |resSrcCoeff ℛ.toResidualData a src l m| *
        (resStageWt j m : ℝ) =
      (resStageS ℛ src j a l : ℝ) / 2 ^ 37 :=
  sum_abs_resSrcCoeff_of_check ℛ.toResidualData (ℛ.stageLit_check hs ha) ha hs hl hj

/-- A weighted absolute sum against a combination of the three weights. -/
private theorem sum_comb (c : ℕ → ℝ) (n : ℕ) (x0 x1 x2 : ℝ) (f : ℕ → ℝ)
    (hf : ∀ m, f m = x0 * resStageWt 0 m + x1 * resStageWt 1 m + x2 * resStageWt 2 m) :
    ∑ m ∈ range n, |c m| * f m = x0 * ∑ m ∈ range n, |c m| * (resStageWt 0 m : ℝ) +
      x1 * ∑ m ∈ range n, |c m| * (resStageWt 1 m : ℝ) +
      x2 * ∑ m ∈ range n, |c m| * (resStageWt 2 m : ℝ) := by
  simp only [hf, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun m _ ↦ by ring

/-- The weighted sums of the coefficients of a source against the weights of a transform. -/
theorem sum_abs_resSrcCoeff_mul {a src l : ℕ} (ha : a < 25) (hs : src < 7) (hl : l < 150)
    (err : Bool) (tr : ℕ) :
    ∑ m ∈ range (residualKernel.nrows src), |resSrcCoeff ℛ.toResidualData a src l m| *
        (cond err (modeErr tr m) (transformMax tr m)) =
      (resTrNum err tr (resStageS ℛ src 0 a l) (resStageS ℛ src 1 a l) (resStageS ℛ src 2 a l) : ℝ)
          /
        2 ^ 49 := by
  have h := fun x0 x1 x2 (hf : ∀ m, cond err (modeErr tr m) (transformMax tr m) =
      x0 * resStageWt 0 m + x1 * resStageWt 1 m + x2 * resStageWt 2 m) ↦
    sum_comb (resSrcCoeff ℛ.toResidualData a src l) (residualKernel.nrows src) x0 x1 x2 _ hf
  simp only [sum_abs_resSrcCoeff_wt ℛ ha hs hl (show 0 < 3 by norm_num),
    sum_abs_resSrcCoeff_wt ℛ ha hs hl (show 1 < 3 by norm_num),
    sum_abs_resSrcCoeff_wt ℛ ha hs hl (show 2 < 3 by norm_num)] at h
  rcases tr with _ | _ | _ | _ | _ | _ | tr
  · rw [h 1 0 0 fun m ↦ by cases err <;> simp [modeErr, transformMax, resStageWt]]
    simp only [resTrNum]; push_cast; ring
  · rw [h 0 1 0 fun m ↦ by cases err <;> simp [modeErr, transformMax, resStageWt]]
    simp only [resTrNum]; push_cast; ring
  · cases err
    · rw [h 0 0 (1 / 2 ^ 12) fun m ↦ by simp [transformMax, resStageWt]; ring]
      simp only [resTrNum, Bool.cond_false]; ring
    · rw [h (1 / 2) 0 (1 / 2 ^ 12) fun m ↦ by simp [modeErr, resStageWt]; ring]
      simp only [resTrNum, Bool.cond_true]; push_cast; ring
  · rw [h 1 0 0 fun m ↦ by cases err <;> simp [modeErr, transformMax, resStageWt]]
    simp only [resTrNum]; push_cast; ring
  · rw [h 1 1 0 fun m ↦ by cases err <;> simp [modeErr, transformMax, resStageWt] <;> ring]
    simp only [resTrNum]; push_cast; ring
  · rw [h 1 1 0 fun m ↦ by cases err <;> simp [modeErr, transformMax, resStageWt] <;> ring]
    simp only [resTrNum]; push_cast; ring
  · rw [h 1 0 0 fun m ↦ by cases err <;> simp [modeErr, transformMax, resStageWt]]
    simp only [resTrNum]; push_cast; ring

/-- The numerator over `2^49` of `stageAbs a v l`. -/
def stageAbsNum (a v l : ℕ) : ℕ :=
  resTrNum false (vTr v) (resStageS ℛ (vSrc v) 0 a l) (resStageS ℛ (vSrc v) 1 a l)
    (resStageS ℛ (vSrc v) 2 a l)

/-- The numerator over `2^49` of `∑_m |d_m| modeErr`, the error sum of `abs_stageVal_sub_le`. -/
def stageErrNum (a v l : ℕ) : ℕ :=
  resTrNum true (vTr v) (resStageS ℛ (vSrc v) 0 a l) (resStageS ℛ (vSrc v) 1 a l)
    (resStageS ℛ (vSrc v) 2 a l)

/-- **The field first-stage magnitudes.** -/
theorem stageAbs_eq {a v l : ℕ} (ha : a < 25) (hv : v < 15) (hl : l < 150) :
    stageAbs ℛ.toResidualData a v l = (stageAbsNum ℛ a v l : ℝ) / 2 ^ 49 :=
  sum_abs_resSrcCoeff_mul ℛ ha (vSrc_lt hv) hl false (vTr v)

/-- **The field first-stage errors.** -/
theorem stageErrSum_eq {a v l : ℕ} (ha : a < 25) (hv : v < 15) (hl : l < 150) :
    ∑ m ∈ range (residualKernel.nrows (vSrc v)), |resSrcCoeff ℛ.toResidualData a (vSrc v) l m| *
        modeErr (vTr v) m = (stageErrNum ℛ a v l : ℝ) / 2 ^ 49 :=
  sum_abs_resSrcCoeff_mul ℛ ha (vSrc_lt hv) hl true (vTr v)

/-- The first-stage values against their real values with the checked error numerator: within
`stageErrNum a v l / 2^12` of `2^99 resStage a v l β_j`. -/
theorem abs_stageVal_sub_le_num (j : ℕ) {a v l : ℕ} (ha : a < 25) (hv : v < 15) (hl : l < 150) :
    |(ℛ.kernel.stageVal (fun v ↦ ℛ.kernel.stage1 v j) a v l : ℝ) -
        2 ^ 99 * resStage ℛ.toResidualData a v l (resBeta j)| ≤
            (stageErrNum ℛ a v l : ℝ) / 2 ^ 12 := by
  have h := abs_stageVal_sub_le ℛ.toResidualData j ha hv hl
  rw [stageErrSum_eq ℛ ha hv hl] at h
  calc _ ≤ 2 ^ 37 * ((stageErrNum ℛ a v l : ℝ) / 2 ^ 49) := h
    _ = _ := by ring

/-- The real first-stage values with the checked numerator, at every `β`. -/
theorem abs_resStage_le_num {a v l : ℕ} (ha : a < 25) (hv : v < 15) (hl : l < 150) (β : ℝ) :
    |resStage ℛ.toResidualData a v l β| ≤ (stageAbsNum ℛ a v l : ℝ) / 2 ^ 49 :=
  (abs_resStage_le ℛ.toResidualData a v l β).trans (stageAbs_eq ℛ ha hv hl).le

end NavierStokes.Nonuniqueness.Shifted
