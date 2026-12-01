/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalization
public import DeGregorio.Certificates.Residual.Canonical.UniformTransfer
public import DeGregorio.Certificates.Residual.Convolution.MidpointSquares.Table
public import DeGregorio.Certificates.Residual.Derivative
public import DeGregorio.Certificates.ScalarClosure
public import CAS.Continuum.Quadrature.CompositeMidpointSquare

/-!
# From the checked midpoint sum to the ordinary residual integral

The midpoint square sum is already checked against the canonical profile. To
control the whole integral, we also need a bound on variation between a midpoint
and every other point of its panel.

A candidate derivative bound of `1/80` and a uniform canonical transfer error of
`10⁻¹²` suffice. The integration step takes the derivative bound as a
hypothesis, which `Convolution.GlobalRemainder` supplies.
-/

@[expose] public section

open MeasureTheory Set CAS.Splines CAS.Continuum
open DeGregorio.Profiles
open scoped Topology

namespace DeGregorio.Certificates.Residual

private theorem uniformMeshPoint_eq_reference_left (i : Fin 8000) :
    uniformMeshPoint 0 10 8000 i = referenceMesh.panelLeft i := by
  simp only [uniformMeshPoint, StrictKnotMesh.panelLeft, referenceMesh, StrictKnotMesh.knot,
    Fin.val_castSucc]
  norm_num
  ring

private theorem uniformMeshPoint_eq_reference_right (i : Fin 8000) :
    uniformMeshPoint 0 10 8000 (i + 1) = referenceMesh.panelRight i := by
  simp only [uniformMeshPoint, StrictKnotMesh.panelRight, referenceMesh, StrictKnotMesh.knot,
    Fin.val_succ, Nat.cast_add, Nat.cast_one]
  norm_num
  ring

private theorem uniform_midpoint_eq_reference (i : Fin 8000) :
    (uniformMeshPoint 0 10 8000 i + uniformMeshPoint 0 10 8000 (i + 1)) / 2 =
      (referenceMidpointQ i : ℝ) := by
  norm_num [uniformMeshPoint, referenceMidpointQ]
  ring

/-- The checked midpoint sum and a panel variation bound imply the paper's
ordinary residual-square budget `IF₃ ≤ 2 · 10⁻⁹`. -/
private theorem integral_canonicalResidual_sq_le_of_midpoint_variation
    (hvariation : ∀ i : Fin 8000,
      ∀ x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i),
        |canonicalResidual x - canonicalResidual (referenceMidpointQ i)| ≤
          (1 / 80 : ℝ) * |x - referenceMidpointQ i| + 2 / 10 ^ 12) :
    (∫ x in (0 : ℝ)..10, canonicalResidual x ^ 2) ≤ residualIntegralUpper := by
  have hbound := integral_sq_le_of_uniform_midpoint_deviation
    (g := canonicalResidual) (a := 0) (b := 10) (N := 8000)
    (M := 1 / 80) (ε := 2 / 10 ^ 12) (α := 1 / 2) (β := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      intro i x hx
      rw [uniformMeshPoint_eq_reference_left, uniformMeshPoint_eq_reference_right] at hx
      rw [uniform_midpoint_eq_reference]
      exact hvariation i x hx)
  simp_rw [uniform_midpoint_eq_reference] at hbound
  have hsum := Convolution.MidpointSquares.midpoint_square_sum_le
  norm_num [residualIntegralUpper] at hbound hsum ⊢
  linarith

/-- A derivative bound for each candidate panel closes `IF₃`. The proved transfer
error is counted at the midpoint as well as the integration point. -/
theorem integral_canonicalResidual_sq_le_of_candidate_deriv_bound
    (hderiv : ∀ i : Fin 8000,
      ∀ x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i),
        |deriv (candidatePanelResidual i) x| ≤ (1 / 80 : ℝ)) :
    (∫ x in (0 : ℝ)..10, canonicalResidual x ^ 2) ≤ residualIntegralUpper := by
  apply integral_canonicalResidual_sq_le_of_midpoint_variation
  intro i x hx
  have hwidth := referenceMesh_panel_width i
  have hab : referenceMesh.panelLeft i < referenceMesh.panelRight i := by linarith
  have hmid : (referenceMesh.panelLeft i + referenceMesh.panelRight i) / 2 =
      (referenceMidpointQ i : ℝ) := by
    rw [← uniformMeshPoint_eq_reference_left, ← uniformMeshPoint_eq_reference_right]
    exact uniform_midpoint_eq_reference i
  have hdiff : ∀ y ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i),
      DifferentiableAt ℝ (candidatePanelResidual i) y := by
    intro y hy
    apply HasDerivAt.differentiableAt
    apply (hasDerivAt_candidateResidual i hy).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    exact (candidateResidual_eq_panel i hz).symm
  have h := abs_sub_midpoint_le_of_approximation hab hdiff (hderiv i)
    (fun _ hy ↦ abs_canonicalResidual_sub_candidate_le i hy) hx
  rw [hmid] at h
  norm_num at h ⊢
  exact h

end DeGregorio.Certificates.Residual
