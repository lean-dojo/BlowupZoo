/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Stability.Nonlocal.Canonical.Curvature.InteriorCells
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Removing the support logarithm on the final panel

The velocity curvature is unbounded at the support endpoint. Its singular
part has a continuous primitive, however. Subtracting that primitive from
the first derivative leaves a function with bounded derivative on the last
open panel. Continuity then carries its mean-value estimate to the endpoint.
-/

@[expose] public section

noncomputable section

open Set PDE.Analysis CAS.Splines
open DeGregorio.Profiles DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Curvature

/-- A primitive of the logarithm contributed by the last slope jump. -/
def supportPrimitive (x : ℝ) : ℝ :=
  (x + 10) * Real.log (x + 10) - (x - 10) * Real.log (x - 10)

/-- The primitive stays continuous where its derivative is singular. -/
private theorem continuous_supportPrimitive : Continuous supportPrimitive :=
  (Real.continuous_mul_log.comp (continuous_id.add_const 10)).sub
    (Real.continuous_mul_log.comp (continuous_id.sub continuous_const))

/-- Away from the two support endpoints, the primitive differentiates to the
support logarithm in the curvature formula. -/
private theorem hasDerivAt_supportPrimitive {x : ℝ} (hp : x + 10 ≠ 0) (hn : x - 10 ≠ 0) :
    HasDerivAt supportPrimitive (Real.log (x + 10) - Real.log (x - 10)) x := by
  unfold supportPrimitive
  cas using And.intro hp hn

/-- The first derivative after removing its explicitly integrable endpoint term. -/
def regularFirst (x : ℝ) : ℝ :=
  deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x -
    GlobalReplay.candidateSlopes (Fin.last 8000) / Real.pi * supportPrimitive x

/-- Removing the support primitive preserves continuity at ten. -/
theorem continuous_regularFirst : Continuous regularFirst :=
  (contDiff_one_interpolatedVelocity
    GlobalReplay.candidateSlopes).continuous_deriv_one.sub
      (continuous_supportPrimitive.const_mul _)

/-- Only the interior logarithmic convolution remains after differentiating. -/
theorem hasDerivAt_regularFirst {x : ℝ} (hx : x ∈ Ioo (7999 / 800 : ℝ) 10) :
    HasDerivAt regularFirst (candidateCurvatureLogSum x / Real.pi) x := by
  let i : Fin 8000 := ⟨7999, by norm_num⟩
  have hx' : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
    norm_num [← panelLeftQ_cast, ← panelRightQ_cast, panelLeftQ, panelRightQ, i]
    exact hx
  have hk := referencePanel_ne_knot i hx'
  have hneg := neg_referencePanel_ne_knot i hx'
  have heq : deriv (interpolatedVelocity GlobalReplay.candidateSlopes) =
      hilbertPV (interpolatedProfile GlobalReplay.candidateSlopes) :=
    funext fun z ↦ (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes z).deriv
  have hfirst : HasDerivAt
      (deriv (interpolatedVelocity GlobalReplay.candidateSlopes))
      (deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x) x := by
    rw [heq]
    exact (hasDerivAt_hilbertPV_interpolatedProfile
      GlobalReplay.candidateSlopes x hk hneg).differentiableAt.hasDerivAt
  have h := hfirst.sub ((hasDerivAt_supportPrimitive
    (by linarith [hx.1]) (by linarith [hx.2])).const_mul
      (GlobalReplay.candidateSlopes (Fin.last 8000) / Real.pi))
  change HasDerivAt regularFirst _ x at h
  convert h using 1
  rw [candidateCurvature_eq x hk hneg]
  ring

/-- The regular remainder has derivative bounded by six on the final panel.
The midpoint curvature and the entire convolution error are already checked. -/
theorem abs_regularFirst_deriv_le {x : ℝ} (hx : x ∈ Ioo (7999 / 800 : ℝ) 10) :
    |deriv regularFirst x| ≤ 6 := by
  let i : Fin 8000 := ⟨7999, by norm_num⟩
  let m : ℝ := referenceMidpointQ i
  have hm : m = 15999 / 1600 := by norm_num [m, i, referenceMidpointQ]
  have hxm : |x - m| ≤ 1 / 1600 := by
    rw [hm, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hsum := abs_candidateCurvatureLogSum_sub_le_half_cell hxm
  have hc := Convolution.CurvatureBounds.candidateCurvature_mem i
  change deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) m ∈
    Icc (-1 : ℝ) 2 at hc
  have hca : |deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) m| ≤ 2 :=
    abs_le.mpr ⟨by linarith [hc.1], hc.2⟩
  have hlogBound (t : ℝ) (ht : t ∈ Icc (1 / 1600 : ℝ) (1 / 1600)) :
      |Real.log (20 - t) - Real.log t| ≤ 11 := by
    cega [enclose t in [1 / 1600, 1 / 1600]] (Real.log (20 - t) - Real.log t)
  have hlog : |Real.log (m + 10) - Real.log (m - 10)| ≤ 11 := by
    have h := hlogBound (1 / 1600) ⟨le_rfl, le_rfl⟩
    rw [hm]
    norm_num only [show (15999 / 1600 : ℝ) - 10 = -(1 / 1600) by norm_num,
      Real.log_neg_eq_log]
    convert h using 1
    norm_num
  have hs := abs_candidate_last_slope_le_one
  have he := candidateCurvature_eq m
    (by simpa [m] using referenceMidpoint_ne_knot false i)
    (by simpa [m] using referenceMidpoint_ne_knot true i)
  have he' : candidateCurvatureLogSum m =
      Real.pi * deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) m -
        GlobalReplay.candidateSlopes (Fin.last 8000) *
          (Real.log (m + 10) - Real.log (m - 10)) := by
    have := (eq_div_iff Real.pi_ne_zero).mp he
    linarith
  have hprod : |GlobalReplay.candidateSlopes (Fin.last 8000) *
      (Real.log (m + 10) - Real.log (m - 10))| ≤ 11 := by
    rw [abs_mul]
    exact (mul_le_mul hs hlog (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hmid : |candidateCurvatureLogSum m| ≤ Real.pi * 2 + 11 := by
    rw [he']
    calc
      _ ≤ |Real.pi *
          deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) m| +
          |GlobalReplay.candidateSlopes (Fin.last 8000) *
            (Real.log (m + 10) - Real.log (m - 10))| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        gcongr
  rw [(hasDerivAt_regularFirst hx).deriv, abs_div, abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).mpr
  have htriangle := abs_add_le
    (candidateCurvatureLogSum x - candidateCurvatureLogSum m)
    (candidateCurvatureLogSum m)
  rw [sub_add_cancel] at htriangle
  linarith [Real.pi_gt_three]

/-- The vanishing logarithmic primitive has a quantitative bound on the final
cell, including the endpoint where `log 0` is totalized. -/
theorem endpoint_mul_log_mem {x : ℝ} (hx : x ∈ Icc (7999 / 800 : ℝ) 10) :
    (x - 10) * Real.log (x - 10) ∈ Icc (0 : ℝ) (9 / 1000) := by
  let d := 10 - x
  have hd : d ∈ Icc (0 : ℝ) (1 / 800) := by
    dsimp [d]
    constructor <;> linarith [hx.1, hx.2]
  have exp_lower (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) (-1)) :
      1 / 800 ≤ Real.exp t := by cega
  have log_lower (t : ℝ) (ht : t ∈ Icc (1 / 800 : ℝ) (1 / 800)) :
      -7 ≤ Real.log t := by cega
  have he := exp_lower (-1) ⟨le_rfl, le_rfl⟩
  have hl := log_lower (1 / 800) ⟨le_rfl, le_rfl⟩
  have hm := Real.mul_log_strictAntiOn.antitoneOn
    (show d ∈ Icc (0 : ℝ) (Real.exp (-1)) from ⟨hd.1, hd.2.trans he⟩)
    (show (1 / 800 : ℝ) ∈ Icc (0 : ℝ) (Real.exp (-1)) from ⟨by norm_num, he⟩)
    hd.2
  have hnonpos := Real.mul_log_nonpos hd.1 (by linarith [hd.2] : d ≤ 1)
  rw [show x - 10 = -d by dsimp [d]; ring, Real.log_neg_eq_log, neg_mul]
  constructor <;> nlinarith

/-- The nonsingular branch of the primitive varies at most six times the
target displacement. -/
theorem abs_positive_mul_log_sub_le {x m : ℝ}
    (hx : x ∈ Icc (7999 / 800 : ℝ) 10)
    (hm : m ∈ Icc (7999 / 800 : ℝ) 10) :
    |(x + 10) * Real.log (x + 10) - (m + 10) * Real.log (m + 10)| ≤
      6 * |x - m| := by
  have hderiv (t : ℝ) (ht : t ∈ Icc (19 : ℝ) 21) :
      HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log t + 1) t := by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    cas using ht0
  have hb (t : ℝ) (ht : t ∈ Icc (19 : ℝ) 21) :
      ‖deriv (fun y : ℝ ↦ y * Real.log y) t‖ ≤ 6 := by
    rw [(hderiv t ht).deriv, Real.norm_eq_abs]
    cega [enclose t in [19, 21]] (Real.log t + 1)
  have he := (convex_Icc (19 : ℝ) 21).norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hderiv t ht).differentiableAt) hb
    (show m + 10 ∈ Icc (19 : ℝ) 21 by constructor <;> linarith [hm.1, hm.2])
    (show x + 10 ∈ Icc (19 : ℝ) 21 by constructor <;> linarith [hx.1, hx.2])
  simpa only [Real.norm_eq_abs, add_sub_add_right_eq_sub] using he

end DeGregorio.Stability.Nonlocal.Canonical.Curvature
