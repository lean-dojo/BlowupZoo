/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.DerivativeTransfer
public import DeGregorio.Certificates.Residual.Panels.ThirdDerivative

/-!
# The small interior logarithms in the third velocity derivative

Rounded nodal slopes do not give a C² spline. Comparing with the exact slope
solution bounds the total mass of the interior second-jet jumps, including
the natural origin row. Telescoping separates these small logarithms from
the support boundary terms.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution

/-- The logarithmic kernel shared by the two reflected knot contributions. -/
def evenKnotLog (x y : ℝ) : ℝ := Real.log (x - y) + Real.log (-x - y)

/-- The second-jet jump at an interior knot of the frozen profile. -/
def candidateSecondJump (i : Fin 7999) : ℝ :=
  (profilePanel GlobalReplay.candidateSlopes i.succ).derivative.derivative.eval
      (referenceMesh.panelLeft i.succ) -
    (profilePanel GlobalReplay.candidateSlopes i.castSucc).derivative.derivative.eval
      (referenceMesh.panelRight i.castSucc)

/-- The candidate's origin curvature, which is small but need not vanish exactly. -/
def candidateOriginCurvature : ℝ :=
  (profilePanel GlobalReplay.candidateSlopes 0).derivative.derivative.eval 0

/-- All boundary logarithms absent from the exact C² spline equations. -/
def candidateThirdBoundaryError (x : ℝ) : ℝ :=
  candidateOriginCurvature * evenKnotLog x 0 +
    ∑ i : Fin 7999, candidateSecondJump i * evenKnotLog x (referenceMesh.panelLeft i.succ)

/-- The exact natural row controls the candidate origin curvature through slope error. -/
private theorem abs_candidateOriginCurvature_le :
    |candidateOriginCurvature| ≤ 4800 * GlobalReplay.slopeError := by
  have he : (profilePanel exactSlopes 0).derivative.derivative.eval 0 = 0 := by
    have h := (referenceInput exactSlopes).second_origin_eq_zero referenceMesh
      naturalOriginRow_exactSlopes
    simpa only [profilePanel, polynomialJet,
      Function.iterate_succ_apply', Function.iterate_zero_apply,
      show referenceMesh.panelLeft 0 = (0 : ℝ) by
        norm_num [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.knot]] using h
  have h := abs_panel_second_error_le 0
    (show (0 : ℝ) ∈ Icc (referenceMesh.panelLeft 0) (referenceMesh.panelRight 0) by
      norm_num [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
        StrictKnotMesh.knot])
  simpa only [he, zero_sub, abs_neg, candidateOriginCurvature] using h

/-- Exact second-jet matching bounds each candidate jump by two panel errors. -/
private theorem abs_candidateSecondJump_le (i : Fin 7999) :
    |candidateSecondJump i| ≤ 9600 * GlobalReplay.slopeError := by
  have hmatch :
      (profilePanel exactSlopes i.castSucc).derivative.derivative.eval
          (referenceMesh.panelRight i.castSucc) =
        (profilePanel exactSlopes i.succ).derivative.derivative.eval
          (referenceMesh.panelLeft i.succ) := by
    have hi : i.castSucc.val + 1 < 8000 := by
      have hi := i.isLt
      simp only [Fin.val_castSucc]
      omega
    have hn : StrictKnotMesh.rightNeighbor i.castSucc hi = i.succ := by
      apply Fin.ext
      rfl
    have hk : referenceMesh.panelRight i.castSucc = referenceMesh.panelLeft i.succ := by
      congr 1
    have h := ((referenceInput exactSlopes).toC2Spline referenceMesh
      c2SlopeEquations_exactSlopes).matchesJets i.castSucc hi 2 (by norm_num)
    rw [hn] at h
    simpa only [profilePanel, HermiteData.toC2Spline, polynomialJet,
      Function.iterate_succ_apply', Function.iterate_zero_apply, hk] using h
  have hl := abs_panel_second_error_le i.castSucc
    (show referenceMesh.panelRight i.castSucc ∈
      Icc (referenceMesh.panelLeft i.castSucc) (referenceMesh.panelRight i.castSucc) from
      ⟨(referenceMesh.panelLeft_lt_panelRight i.castSucc).le, le_rfl⟩)
  have hr := abs_panel_second_error_le i.succ
    (show referenceMesh.panelLeft i.succ ∈
      Icc (referenceMesh.panelLeft i.succ) (referenceMesh.panelRight i.succ) from
      ⟨le_rfl, (referenceMesh.panelLeft_lt_panelRight i.succ).le⟩)
  have h := abs_sub_le
    ((profilePanel GlobalReplay.candidateSlopes i.succ).derivative.derivative.eval
      (referenceMesh.panelLeft i.succ))
    ((profilePanel exactSlopes i.succ).derivative.derivative.eval
      (referenceMesh.panelLeft i.succ))
    ((profilePanel GlobalReplay.candidateSlopes i.castSucc).derivative.derivative.eval
      (referenceMesh.panelRight i.castSucc))
  rw [hmatch] at hl
  rw [abs_sub_comm] at hr
  change |candidateSecondJump i| ≤ _ at h
  linarith

/-- All 7999 jumps and the origin row have total absolute mass below `1.1·10⁻⁸`. -/
theorem candidate_second_jump_mass_le :
    |candidateOriginCurvature| + (∑ i : Fin 7999, |candidateSecondJump i|) ≤
      (11 / 10 ^ 9 : ℝ) := by
  have hsum : (∑ i : Fin 7999, |candidateSecondJump i|) ≤
      7999 * (9600 * GlobalReplay.slopeError) := by
    calc
      _ ≤ ∑ _i : Fin 7999, 9600 * GlobalReplay.slopeError :=
        Finset.sum_le_sum fun i _ ↦ abs_candidateSecondJump_le i
      _ = _ := by simp
  have h := abs_candidateOriginCurvature_le
  norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator] at h hsum ⊢
  linarith

private theorem sum_boundary_logs {n : ℕ}
    (a b : Fin (n + 1) → ℝ) (l : Fin (n + 2) → ℝ) :
    (∑ i : Fin (n + 1), (a i * l i.castSucc - b i * l i.succ)) =
      a 0 * l 0 - b (Fin.last n) * l (Fin.last (n + 1)) +
        ∑ i : Fin n, (a i.succ - b i.castSucc) * l i.succ.castSucc := by
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ (fun i ↦ a i * l i.castSucc),
    Fin.sum_univ_castSucc (fun i ↦ b i * l i.succ)]
  simp only [Fin.castSucc_zero, Fin.succ_last, sub_mul, Finset.sum_sub_distrib]
  have he : (∑ i : Fin n, b i.castSucc * l i.castSucc.succ) =
      ∑ i : Fin n, b i.castSucc * l i.succ.castSucc := rfl
  rw [he]
  cas

/-- Telescoping splits the boundary term into the small jump error, the support
logarithm at `10`, and the rational support term. -/
theorem velocityThirdBoundary_eq (x : ℝ) :
    velocityThirdBoundary GlobalReplay.candidateSlopes x =
      candidateThirdBoundaryError x -
        (profilePanel GlobalReplay.candidateSlopes (Fin.last 7999)).derivative.derivative.eval 10 *
          evenKnotLog x 10 +
        GlobalReplay.candidateSlopes (Fin.last 8000) * (1 / (x + 10) - 1 / (x - 10)) := by
  have h := sum_boundary_logs
    (fun i : Fin 8000 ↦ (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval
      (referenceMesh.panelLeft i))
    (fun i : Fin 8000 ↦ (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval
      (referenceMesh.panelRight i))
    (fun i : Fin 8001 ↦ evenKnotLog x (referenceMesh.knot i))
  simp only [referenceMesh_endpoints.1, referenceMesh_endpoints.2] at h
  unfold velocityThirdBoundary
  change (∑ i : Fin 8000,
    ((profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval
        (referenceMesh.panelLeft i) * evenKnotLog x (referenceMesh.knot i.castSucc) -
      (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval
        (referenceMesh.panelRight i) * evenKnotLog x (referenceMesh.knot i.succ))) + _ = _
  rw [h]
  change _ = (candidateOriginCurvature * evenKnotLog x 0 +
    (∑ i : Fin 7999, candidateSecondJump i * evenKnotLog x (referenceMesh.panelLeft i.succ))) -
      _ + _
  simp only [candidateSecondJump, candidateOriginCurvature,
    show referenceMesh.panelLeft 0 = (0 : ℝ) by
      norm_num [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.knot],
    show referenceMesh.panelRight (Fin.last 7999) = (10 : ℝ) by norm_num [referenceMesh,
      StrictKnotMesh.panelRight, StrictKnotMesh.knot]]
  rw [sub_add_eq_add_sub]
  rfl

end DeGregorio.Certificates.Residual.Convolution
