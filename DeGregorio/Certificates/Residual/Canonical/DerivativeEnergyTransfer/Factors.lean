/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.DerivativeIntegrability
public import DeGregorio.Certificates.Residual.Canonical.OriginTransfer.ProfileBounds
public import DeGregorio.Certificates.Residual.Canonical.OriginTransfer.VelocityQuotients

/-!
# Factors in the residual derivative error

Differentiating the residual cancels its mixed first-derivative products.
The remaining terms contain either a spline curvature error or a second
velocity derivative. Curvature errors have uniform bounds on open panels;
the Hilbert transform controls the velocity derivatives in L². Mesh knots
form a null set, so the rounded candidate needs no global C² assertion.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis CAS.Splines
open DeGregorio.Profiles Approximation
open scoped Topology NNReal

namespace DeGregorio.Certificates.Residual.DerivativeEnergyTransfer

local notation "H₀" => HermiteData.assembledEvaluator (referenceInput exactSlopes) referenceMesh
local notation "Hc" =>
  HermiteData.assembledEvaluator (referenceInput GlobalReplay.candidateSlopes) referenceMesh
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "uc" => interpolatedVelocity GlobalReplay.candidateSlopes
local notation "c₀" => normalization exactSlopes

/-- Every point except the finitely many mesh knots lies in an open panel. -/
theorem ae_mem_open_panel :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 10),
      ∃ i : Fin 8000, x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  have hn : ∀ᵐ x ∂volume, ∀ i : Fin 8001, x ≠ referenceMesh.knot i :=
    ae_all_iff.mpr fun i ↦ volume.ae_ne (referenceMesh.knot i)
  filter_upwards [ae_restrict_le hn, ae_restrict_mem measurableSet_Ioo] with x hx hs
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by decide)
    (by simpa only [referenceMesh_endpoints.1, referenceMesh_endpoints.2] using
      (Ioo_subset_Icc_self hs))
  exact ⟨i, lt_of_le_of_ne hi.1 (hx i.castSucc).symm,
    lt_of_le_of_ne hi.2 (hx i.succ)⟩

/-- Away from knots, an assembled spline has exactly its panel's second derivative. -/
theorem assembled_second_eq_panel (slopes : Fin 8001 → ℝ) (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    deriv (deriv ((referenceInput slopes).assembledEvaluator referenceMesh)) x =
      (profilePanel slopes i).derivative.derivative.eval x := by
  have heq : (referenceInput slopes).assembledEvaluator referenceMesh =ᶠ[𝓝 x]
      (profilePanel slopes i).eval := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact HermiteData.assembledEvaluator_eq_piece _ _ i (Ioo_subset_Icc_self hy)
  have hd (p : Polynomial ℝ) : deriv p.eval = p.derivative.eval :=
    funext fun y ↦ Polynomial.deriv p (x := y)
  rw [heq.deriv.deriv_eq, hd, hd]

/-- The rounded candidate's second velocity derivative is a global L² function. -/
theorem memLp_candidate_velocity_second :
    MemLp (deriv (deriv uc)) 2 volume :=
  (isHilbertPair_deriv_deriv_hilbertPVVelocity_of_lipschitzWith_compactSupport
    lipschitzWith_candidate_profile
    (hasCompactSupport_interpolatedProfile GlobalReplay.candidateSlopes)).memLp_right

/-- Plancherel and the compact Lipschitz bound control the candidate velocity curvature. -/
theorem integral_candidate_velocity_second_sq_le :
    (∫ x, deriv (deriv uc) x ^ 2) ≤ 320 := by
  let f := interpolatedProfile GlobalReplay.candidateSlopes
  have hf := lipschitzWith_candidate_profile
  have hc := hasCompactSupport_interpolatedProfile GlobalReplay.candidateSlopes
  have hp := isHilbertPair_deriv_deriv_hilbertPVVelocity_of_lipschitzWith_compactSupport hf hc
  change IsHilbertPair (deriv f) (deriv (deriv uc)) at hp
  rw [hp.integral_sq_eq]
  have hs : tsupport f ⊆ Icc (-10 : ℝ) 10 := by
    apply closure_minimal ?_ isClosed_Icc
    intro x hx
    exact abs_le.mp (le_of_not_ge fun h ↦ hx (interpolatedProfile_eq_zero _ h))
  have hi := (Calculus.memLp_deriv_of_lipschitzWith_compactSupport hf hc 2).integrable_sq
  have heq : (∫ x in Icc (-10 : ℝ) 10, deriv f x ^ 2) = ∫ x, deriv f x ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : deriv f x = 0 := by
      by_contra hn
      exact hx (hs (support_deriv_subset hn))
    simp only [hz, zero_pow (by decide : 2 ≠ 0)]
  rw [← heq]
  calc
    _ ≤ ∫ _x in Icc (-10 : ℝ) 10, (4 : ℝ) ^ 2 := by
      apply integral_mono hi.integrableOn (integrable_const _)
      intro x
      have h : |deriv f x| ≤ 4 := norm_deriv_le_of_lipschitz hf
      change deriv f x ^ 2 ≤ (4 : ℝ) ^ 2
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr h
    _ = 320 := by norm_num [setIntegral_const, Real.volume_real_Icc]

/-- The canonical and candidate curvature difference is small almost everywhere. -/
theorem ae_abs_assembled_second_error_le :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 10),
      |deriv (deriv H₀) x - deriv (deriv Hc) x| ≤ 4800 * GlobalReplay.slopeError := by
  filter_upwards [ae_mem_open_panel] with x hx
  obtain ⟨i, hi⟩ := hx
  rw [assembled_second_eq_panel _ i hi, assembled_second_eq_panel _ i hi]
  exact abs_panel_second_error_le i (Ioo_subset_Icc_self hi)

/-- The candidate curvature bound transfers to the canonical spline on the same panels. -/
theorem ae_abs_exact_second_le :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 10), |deriv (deriv H₀) x| ≤ 4 := by
  filter_upwards [ae_mem_open_panel, ae_abs_assembled_second_error_le] with x hx he
  obtain ⟨i, hi⟩ := hx
  have hc : |deriv (deriv Hc) x| ≤ 3 := by
    rw [assembled_second_eq_panel _ i hi]
    exact OriginTransfer.abs_candidate_second_le i (Ioo_subset_Icc_self hi)
  have h : |deriv (deriv H₀) x| ≤ 4800 * GlobalReplay.slopeError + 3 := by
    simpa only [sub_add_cancel] using
      (abs_add_le (deriv (deriv H₀) x - deriv (deriv Hc) x)
        (deriv (deriv Hc) x)).trans (add_le_add he hc)
  exact h.trans (by norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator])

/-- Dividing the exact profile by `x` preserves a uniform bound at the origin. -/
theorem abs_exact_assembled_div_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    |H₀ x / x| ≤ 3 := by
  have he := OriginTransfer.abs_assembledError_div_le hx
  have hc := OriginTransfer.abs_candidate_div_le hx
  have h := (abs_add_le (assembledError x / x) (Hc x / x)).trans (add_le_add he hc)
  have heq : assembledError x / x + Hc x / x = H₀ x / x := by
    unfold assembledError
    simp only [Pi.sub_apply]
    ring
  rw [heq] at h
  exact h.trans (by norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator])

/-- The transport difference has a zero at the origin, with a certified linear bound. -/
theorem abs_transport_error_div_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    |((c₀ * x + u₀ x) - (candidateNormalization * x + uc x)) / x| ≤
      6 * GlobalReplay.slopeError := by
  have heq : ((c₀ * x + u₀ x) - (candidateNormalization * x + uc x)) / x =
      (normalization exactSlopes - normalization GlobalReplay.candidateSlopes) +
        velocityError x / x := by
    unfold candidateNormalization normalization velocityError
    simp only [Pi.sub_apply]
    cas using hx.1.ne'
  rw [heq]
  have hv := abs_weighted_velocityError_le (x := x)
    ⟨by linarith [hx.1], hx.2.le⟩
  exact (abs_add_le _ _).trans ((add_le_add abs_normalization_error_le hv).trans_eq (by ring))

/-- A coarse bound for the normalized candidate transport, including its origin limit. -/
theorem abs_candidate_transport_div_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    |(candidateNormalization * x + uc x) / x| ≤ 201 := by
  have h := (convex_Icc (0 : ℝ) 10).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes y).differentiableAt)
    (fun y hy ↦ show ‖deriv uc y‖ ≤ (200 : ℝ) by
      simpa only [Real.norm_eq_abs] using abs_candidate_velocity_deriv_le hy)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 10 by norm_num) (Ioo_subset_Icc_self hx)
  simp only [interpolatedVelocity_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hx.1] at h
  have hu : |uc x / x| ≤ 200 := by
    rw [abs_div, abs_of_pos hx.1]
    exact (div_le_iff₀ hx.1).mpr h
  have heq : (candidateNormalization * x + uc x) / x =
      candidateNormalization + uc x / x := by cas using hx.1.ne'
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add abs_candidateNormalization_le hu).trans (by norm_num))

end DeGregorio.Certificates.Residual.DerivativeEnergyTransfer
