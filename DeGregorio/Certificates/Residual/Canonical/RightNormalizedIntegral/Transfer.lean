/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.IntegralEnergy
public import DeGregorio.Certificates.Residual.Canonical.BoundaryTransfer
public import DeGregorio.Certificates.Residual.Canonical.DerivativeEnergyTransfer.Factors
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Right-normalized residual transfer

The rounded candidate has the same endpoint zero and its own normalized
transport zero. Divided differences remove these zeros before division, so the
normalized residual is continuous at ten even though velocity curvature has a
logarithmic singularity there.

The boundary transfer then gives an `L²` error of at most `5 · 10⁻²⁴` between
the two normalized residuals. This isolates the candidate integral without
asking the rounded spline to satisfy the exact second-jet matching equations.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set CAS.Splines
open DeGregorio.Profiles
open scoped Topology

namespace DeGregorio.Certificates.Residual

local notation "Pc" =>
  HermiteData.assembledEvaluator (referenceInput GlobalReplay.candidateSlopes) referenceMesh
local notation "uc" => interpolatedVelocity GlobalReplay.candidateSlopes

/-- A continuous boundary quotient of the candidate residual, including its value at ten. -/
def candidateRightNormalizedResidual (x : ℝ) : ℝ :=
  (candidateNormalization + deriv uc x) * dslope Pc 10 x -
    dslope (fun y ↦ candidateNormalization * y + uc y) 10 x * deriv Pc x

/-- Divided differences of the two `C¹` factors extend continuously through ten. -/
theorem continuous_candidateRightNormalizedResidual :
    Continuous candidateRightNormalizedResidual := by
  have hu := contDiff_one_interpolatedVelocity GlobalReplay.candidateSlopes
  have hp := (referenceInput GlobalReplay.candidateSlopes).contDiff_assembledEvaluator referenceMesh
  have hs {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (dslope g 10) :=
    continuousOn_univ.mp
      ((continuousOn_dslope (univ_mem : (univ : Set ℝ) ∈ 𝓝 10)).mpr
        ⟨hg.continuous.continuousOn, hg.differentiable_one 10⟩)
  exact ((continuous_const.add hu.continuous_deriv_one).mul (hs hp)).sub
    ((hs ((contDiff_const.mul contDiff_id).add hu)).mul hp.continuous_deriv_one)

/-- On an open panel, the continuous normalization is the ordinary residual quotient. -/
theorem candidateRightNormalizedResidual_eq_panel (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    candidateRightNormalizedResidual x = candidatePanelResidual i x / (x - 10) := by
  have hr : referenceMesh.panelRight i ≤ 10 := by
    simpa only [StrictKnotMesh.panelRight, referenceMesh_endpoints.2] using
      referenceMesh.strictMono_knot.monotone (Fin.le_last i.succ)
  have hne : x - 10 ≠ 0 := sub_ne_zero.mpr (hx.2.trans_le hr).ne
  have hp : Pc 10 = 0 := by
    rw [← referenceMesh_endpoints.2,
      HermiteData.assembledEvaluator_knot _ _ (by norm_num)]
    exact (referenceInput_endpoints GlobalReplay.candidateSlopes).2
  have hb : candidateNormalization * 10 + uc 10 = 0 := by
    unfold candidateNormalization
    ring
  have hpe : Pc =ᶠ[𝓝 x] (profilePanel GlobalReplay.candidateSlopes i).eval := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact HermiteData.assembledEvaluator_eq_piece _ _ i (Ioo_subset_Icc_self hy)
  have hpd : deriv Pc x =
      (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x := by
    rw [hpe.deriv_eq, Polynomial.deriv]
  have hp' := sub_smul_dslope_of_zero hp x
  have hb' := sub_smul_dslope_of_zero
    (f := fun y ↦ candidateNormalization * y + uc y) (a := 10) hb x
  simp only [smul_eq_mul] at hp' hb'
  rw [hpe.eq_of_nhds] at hp'
  unfold candidateRightNormalizedResidual candidatePanelResidual
  rw [hpd]
  apply (eq_div_iff hne).mpr
  linear_combination (candidateNormalization + deriv uc x) * hp' -
    (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x * hb'

/-- Both normalized residual squares are ordinary integrable functions on the right half. -/
theorem intervalIntegrable_candidateRightNormalizedResidual_sq (a b : ℝ) :
    IntervalIntegrable (fun x ↦ candidateRightNormalizedResidual x ^ 2) volume a b :=
  (continuous_candidateRightNormalizedResidual.pow 2).intervalIntegrable _ _

/-- The boundary transfer holds almost everywhere, excluding only the finite knot set. -/
private theorem ae_abs_rightNormalizedResidual_sub_le :
    ∀ᵐ x ∂volume.restrict (Ioo (5 : ℝ) 10),
      |canonicalRightNormalizedResidual x - candidateRightNormalizedResidual x| ≤
        1 / 10 ^ 12 := by
  have hpanels := ae_restrict_of_ae_restrict_of_subset
    (show Ioo (5 : ℝ) 10 ⊆ Ioo (0 : ℝ) 10 from fun _ hx ↦
      ⟨(by norm_num : (0 : ℝ) < 5).trans hx.1, hx.2⟩)
    DerivativeEnergyTransfer.ae_mem_open_panel
  filter_upwards [hpanels] with x hx
  obtain ⟨i, hi⟩ := hx
  rw [candidateRightNormalizedResidual_eq_panel i hi]
  exact abs_canonicalRightNormalizedResidual_sub_candidate_le i hi

/-- The squared boundary-transfer error integrates to at most `5 · 10⁻²⁴`. -/
private theorem integral_rightNormalizedResidual_sub_sq_le :
    (∫ x in (5 : ℝ)..10, (canonicalRightNormalizedResidual x -
      candidateRightNormalizedResidual x) ^ 2) ≤ 5 / 10 ^ 24 := by
  have hd : IntervalIntegrable (fun x ↦ (canonicalRightNormalizedResidual x -
      candidateRightNormalizedResidual x) ^ 2) volume (5 : ℝ) 10 :=
    ((continuous_canonicalRightNormalizedResidual.sub
      continuous_candidateRightNormalizedResidual).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_of_le (by norm_num : (5 : ℝ) ≤ 10),
    integral_Ioc_eq_integral_Ioo]
  have hdi : IntegrableOn (fun x ↦ (canonicalRightNormalizedResidual x -
      candidateRightNormalizedResidual x) ^ 2) (Ioo (5 : ℝ) 10) := by
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hd
  calc
    _ ≤ ∫ _x in Ioo (5 : ℝ) 10, (1 / 10 ^ 12 : ℝ) ^ 2 := by
      apply integral_mono_ae hdi (integrable_const _)
      filter_upwards [ae_abs_rightNormalizedResidual_sub_le] with x hx
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
    _ = 5 / 10 ^ 24 := by norm_num [setIntegral_const, Real.volume_real_Ioo]

/-- Young's inequality transfers any candidate right-normalized integral bound.
Only the candidate quadrature budget remains an input. -/
theorem integral_canonicalResidual_rightWeighted_sq_le_of_candidate {q η : ℝ}
    (hη : 0 < η)
    (hcandidate : (∫ x in (5 : ℝ)..10, candidateRightNormalizedResidual x ^ 2) ≤ q) :
    (∫ x in (5 : ℝ)..10, canonicalResidual x ^ 2 / (x - 10) ^ 2) ≤
      (1 + η) * q + (1 + η⁻¹) * (5 / 10 ^ 24) := by
  have he := integral_rightNormalizedResidual_sub_sq_le
  rw [integral_canonicalResidual_rightWeighted_sq_eq_normalized]
  rw [intervalIntegral.integral_of_le (by norm_num : (5 : ℝ) ≤ 10),
    integral_Ioc_eq_integral_Ioo] at hcandidate he ⊢
  exact integral_sq_le_of_difference hη
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le
      (by norm_num : (5 : ℝ) ≤ 10)).mp
      ((continuous_canonicalRightNormalizedResidual.pow 2).intervalIntegrable 5 10))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le
      (by norm_num : (5 : ℝ) ≤ 10)).mp
      (intervalIntegrable_candidateRightNormalizedResidual_sq 5 10))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le
      (by norm_num : (5 : ℝ) ≤ 10)).mp
      (((continuous_canonicalRightNormalizedResidual.sub
        continuous_candidateRightNormalizedResidual).pow 2).intervalIntegrable 5 10)) hcandidate he

end DeGregorio.Certificates.Residual
