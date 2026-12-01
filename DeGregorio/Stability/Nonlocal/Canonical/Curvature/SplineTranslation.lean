/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Analysis.SpecialFunctions.Log.Bounds
public import CAS.Analysis.Fourier.HilbertTransform.LogPotential.TranslatedPolynomial
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourceBounds

/-!
# Variation of the second-jet logarithmic convolution

The source polynomials have a uniform bound on their closed panels. Summing
their integral errors before estimating the logarithmic kernel counts its
singularity once, rather than once per source panel.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory PDE.Analysis CAS.Splines
open CAS.Analysis
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open scoped Polynomial

namespace DeGregorio.Stability.Nonlocal.Canonical.Curvature

/-- On the full reflected support, moving by half a reference cell costs at most `9/20` in L¹. -/
theorem integral_abs_log_sub_le_half_cell {x m : ℝ} (hxm : |x - m| ≤ 1 / 1600) :
    (∫ y in (-10 : ℝ)..10, |Real.log (x - y) - Real.log (m - y)|) ≤ 9 / 20 := by
  have h := integral_abs_log_sub_le (a := -10) (b := 10) (ε := 1 / 16)
    (x := x) (m := m) (by norm_num) (by norm_num)
  norm_num at h
  linarith

private theorem integral_eq_sum_panels {n : ℕ} (mesh : StrictKnotMesh n) {g : ℝ → ℝ}
    (hg : ∀ a b, IntervalIntegrable g volume a b) :
    (∫ y in mesh.knot 0..mesh.knot (Fin.last n), g y) =
      ∑ i : Fin n, ∫ y in mesh.panelLeft i..mesh.panelRight i, g y := by
  let A (i : Fin (n + 1)) := ∫ y in mesh.knot 0..mesh.knot i, g y
  have hpanel (i : Fin n) :
      (∫ y in mesh.panelLeft i..mesh.panelRight i, g y) = A i.succ - A i.castSucc :=
    (intervalIntegral.integral_interval_sub_left (hg _ _) (hg _ _)).symm
  simp_rw [hpanel]
  rw [Finset.sum_sub_distrib]
  have hfirst := Fin.sum_univ_succ A
  have hlast := Fin.sum_univ_castSucc A
  have hzero : A 0 = 0 := intervalIntegral.integral_same
  change A (Fin.last n) = _
  linarith

/-- The interior logarithmic term in the frozen candidate's velocity curvature.
The outer slope-jump logarithm is kept separate. -/
def candidateCurvatureLogSum (x : ℝ) : ℝ :=
  ∑ i : Fin 8000,
    (polynomialLogPanel (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x -
      polynomialLogPanel (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x))

/-- The spline convolution changes by at most the full-support kernel error
times `421/200`, uniformly in the target points. -/
private theorem abs_candidateCurvatureLogSum_sub_le (x m : ℝ) :
    |candidateCurvatureLogSum x - candidateCurvatureLogSum m| ≤
      (421 / 200 : ℝ) *
        ∫ y in (-10 : ℝ)..10, |Real.log (x - y) - Real.log (m - y)| := by
  let e (y : ℝ) := |Real.log (x - y) - Real.log (m - y)|
  have he (a b : ℝ) : IntervalIntegrable e volume a b :=
    intervalIntegrable_abs_log_sub a b x m
  have heneg (a b : ℝ) : IntervalIntegrable (fun y ↦ e (-y)) volume a b := by
    simpa only [zero_sub, neg_neg] using (he (-a) (-b)).comp_sub_left 0
  have hpanel (i : Fin 8000) :
      |(polynomialLogPanel (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
            (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x -
          polynomialLogPanel (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
            (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x)) -
        (polynomialLogPanel (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
            (referenceMesh.panelLeft i) (referenceMesh.panelRight i) m -
          polynomialLogPanel (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
            (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-m))| ≤
        (421 / 200 : ℝ) *
          ((∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e y) +
            ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e (-y)) := by
    have hd := abs_polynomialLogPanel_sub_le
      (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
      (x := x) (m := m) (referenceMesh.panelLeft_lt_panelRight i).le
      (fun y hy ↦ Convolution.abs_candidate_second_jet_le i hy)
    have hr := abs_polynomialLogPanel_sub_le
      (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
      (x := -x) (m := -m) (referenceMesh.panelLeft_lt_panelRight i).le
      (fun y hy ↦ Convolution.abs_candidate_second_jet_le i hy)
    have hlogs (z y : ℝ) : Real.log (-z - y) = Real.log (z - -y) := by
      rw [show -z - y = -(z - -y) by ring, Real.log_neg_eq_log]
    simp only [hlogs] at hr
    change |_ - _| ≤ _ at hd hr
    have htriangle := abs_sub_le
      (polynomialLogPanel (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x -
        polynomialLogPanel (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) m)
      0
      (polynomialLogPanel (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x) -
        polynomialLogPanel (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-m))
    simp only [sub_zero, zero_sub, abs_neg] at htriangle
    rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by
      intros; ring]
    dsimp [e] at *
    linarith
  calc
    _ ≤ ∑ i : Fin 8000, (421 / 200 : ℝ) *
        ((∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e y) +
          ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e (-y)) := by
      rw [candidateCurvatureLogSum, candidateCurvatureLogSum, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hpanel i)
    _ = (421 / 200 : ℝ) * ((∫ y in (0 : ℝ)..10, e y) + ∫ y in (0 : ℝ)..10, e (-y)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        ← integral_eq_sum_panels referenceMesh he, ← integral_eq_sum_panels referenceMesh heneg,
        referenceMesh_endpoints.1, referenceMesh_endpoints.2]
    _ = _ := by
      rw [intervalIntegral.integral_comp_neg, neg_zero, add_comm,
        intervalIntegral.integral_add_adjacent_intervals (he _ _) (he _ _)]

/-- Moving by half a paper cell changes the second-jet log sum by at most `3789/4000`. -/
theorem abs_candidateCurvatureLogSum_sub_le_half_cell {x m : ℝ}
    (hxm : |x - m| ≤ 1 / 1600) :
    |candidateCurvatureLogSum x - candidateCurvatureLogSum m| ≤ 3789 / 4000 := by
  have h := abs_candidateCurvatureLogSum_sub_le x m
  have hkernel := integral_abs_log_sub_le_half_cell hxm
  linarith

end DeGregorio.Stability.Nonlocal.Canonical.Curvature
