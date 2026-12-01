/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.LocalTrajectory.Basic
public import PDE.Fluid.DeGregorio.Iteration.Picard.Continuation.WeakH2Bound
public import PDE.Fluid.DeGregorio.Iteration.Picard.Continuation.SupportedContinuity

/-!
# Finite half-open normalized trajectories

Every shorter closed restriction has the local trajectory contract, with
the same initial datum, equal rates and fixed support. Locally bounded H² graphs
and an H¹ bound give uniform H² control on the whole half-open interval. The
coupled spatial derivative traces are consequently jointly continuous.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open SobolevSpace SobolevSpace.GraphSpace
open scoped Topology Sobolev

namespace DeGregorio

/-- The rescaled equation holds on `I` when every time of `I` lies in a set on which it holds. -/
theorem IsClassicalRescaledSolutionOn.of_forall_mem
    {fields : Fields} {a : ℝ} {cl cw : ℝ → ℝ} {I : Set ℝ}
    (h : ∀ t ∈ I, ∃ J : Set ℝ, t ∈ J ∧ IsClassicalRescaledSolutionOn a fields cl cw J) :
    IsClassicalRescaledSolutionOn a fields cl cw I := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x t ht
    obtain ⟨J, htJ, hsol⟩ := h t ht
    exact hsol.regularity.vorticity_differentiableAt htJ
  · intro x t ht
    obtain ⟨J, htJ, hsol⟩ := h t ht
    exact hsol.regularity.velocity_differentiableAt htJ
  · intro x t ht
    obtain ⟨J, htJ, hsol⟩ := h t ht
    exact hsol.transport htJ
  · intro t ht
    obtain ⟨J, htJ, hsol⟩ := h t ht
    exact hsol.biotSavart htJ

/-- A finite half-open trajectory retains the normalized local contract
on every shorter closed interval. It makes no assertion at the missing endpoint. -/
structure IsNormalizedHalfOpenTrajectory
    (w₀ : ℝ → ℝ) (fields : Fields) (ρ : ℝ → ℝ) (T : ℝ) : Prop where
  /-- The time interval has positive length. -/
  duration_pos : 0 < T
  /-- Each shorter closed interval is a normalized trajectory. -/
  restriction : ∀ s ∈ Ioo 0 T, IsNormalizedLocalTrajectory w₀ fields ρ s

namespace IsNormalizedHalfOpenTrajectory

variable {w₀ : ℝ → ℝ} {fields : Fields} {ρ : ℝ → ℝ} {T : ℝ}
    (h : IsNormalizedHalfOpenTrajectory w₀ fields ρ T)

include h

/-- Every time before the horizon belongs to a shorter closed trajectory. -/
theorem exists_restriction {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ s ∈ Ioo 0 T, t ∈ Icc 0 s ∧ IsNormalizedLocalTrajectory w₀ fields ρ s := by
  obtain ⟨s, hts, hsT⟩ := exists_between ht.2
  have hs : s ∈ Ioo 0 T := ⟨ht.1.trans_lt hts, hsT⟩
  exact ⟨s, hs, ⟨ht.1, hts.le⟩, h.restriction s hs⟩

/-- The half-open curve solves the normalized equation at every positive time. -/
theorem solution : IsClassicalRescaledSolutionOn 1 fields ρ ρ (Ioo 0 T) := by
  refine .of_forall_mem fun t ht ↦ ?_
  obtain ⟨s, hts, hsT⟩ := exists_between ht.2
  exact ⟨Ioo 0 s, ⟨ht.1, hts⟩, (h.restriction s ⟨ht.1.trans hts, hsT⟩).solution⟩

/-- The half-open joint vorticity trace includes the initial datum. -/
theorem continuous_vorticity :
    Continuous (fun p : ℝ × Ico (0 : ℝ) T ↦ fields.vorticity p.1 p.2) :=
  Iteration.continuous_halfOpen_of_closed_restrictions
    (fun s hs ↦ (h.restriction s hs).continuous_vorticity)

/-- The half-open joint velocity trace includes the initial principal-value velocity. -/
theorem continuous_velocity :
    Continuous (fun p : ℝ × Ico (0 : ℝ) T ↦ fields.velocity p.1 p.2) :=
  Iteration.continuous_halfOpen_of_closed_restrictions
    (fun s hs ↦ (h.restriction s hs).continuous_velocity)

/-- All spatial slices before the terminal time have the Picard C¹ regularity. -/
theorem spatial_vorticity {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ 1 (fun x ↦ fields.vorticity x t) := by
  obtain ⟨s, _, hts, hs⟩ := h.exists_restriction ht
  exact hs.spatial_vorticity t hts

/-- The velocity is based at zero throughout the half-open interval. -/
theorem origin {t : ℝ} (ht : t ∈ Ico 0 T) : fields.velocity 0 t = 0 := by
  obtain ⟨s, _, hts, hs⟩ := h.exists_restriction ht
  exact hs.origin t hts

/-- The common rate fixes the right boundary at ten. -/
theorem endpoint {t : ℝ} (ht : t ∈ Ico 0 T) :
    ρ t = -fields.velocity 10 t / 10 := by
  obtain ⟨s, _, hts, hs⟩ := h.exists_restriction ht
  exact hs.endpoint t hts

/-- Both fields are odd before the terminal time. -/
theorem odd {t : ℝ} (ht : t ∈ Ico 0 T) :
    Function.Odd (fun x ↦ fields.vorticity x t) ∧
      Function.Odd (fun x ↦ fields.velocity x t) := by
  obtain ⟨s, _, hts, hs⟩ := h.exists_restriction ht
  exact hs.odd t hts

/-- The normalized vorticity has fixed support on the half-open interval. -/
theorem support {t : ℝ} (ht : t ∈ Ico 0 T) :
    tsupport (fun x ↦ fields.vorticity x t) ⊆ Icc (-10) 10 := by
  obtain ⟨s, _, hts, hs⟩ := h.exists_restriction ht
  exact hs.support t hts

/-- The half-open velocity is the normalized principal-value primitive,
including the initial slice. -/
theorem velocity_eq_hilbertPVVelocity {t : ℝ} (ht : t ∈ Ico 0 T) :
    (fun x ↦ fields.velocity x t) = hilbertPVVelocity (fun x ↦ fields.vorticity x t) := by
  rcases eq_or_lt_of_le ht.1 with heq | hpos
  · have htzero : t = 0 := heq.symm
    subst t
    obtain ⟨s, _, _, hs⟩ := h.exists_restriction ht
    rw [show (fun x ↦ fields.vorticity x 0) = w₀ from funext hs.initial]
    exact funext hs.initial_velocity
  · exact h.solution.velocity_eq_hilbertPVVelocity ⟨hpos, ht.2⟩
      (h.spatial_vorticity ht)
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (h.support ht)) (h.origin ht)

/-- The spatial velocity derivative exists also at the initial time. -/
theorem spatial_velocity {t : ℝ} (ht : t ∈ Ico 0 T) :
    Differentiable ℝ (fun x ↦ fields.velocity x t) := by
  rw [h.velocity_eq_hilbertPVVelocity ht]
  exact fun x ↦ (hasDerivAt_hilbertPVVelocity_of_contDiff_one_compactSupport
    (h.spatial_vorticity ht)
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (h.support ht)) x).differentiableAt

omit h in
/-- Bounds on shorter closed intervals supply the interior local graph bounds
used by the weak H² energy theorem. -/
theorem local_h2 {F : ℝ → DerivLp 1 2 univ}
    (hlocal : ∀ s ∈ Ioo 0 T, ∃ B : NNReal, ∀ t ∈ Icc 0 s,
      F t ∈ supportedHkBaseBall 1 2 univ
        (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-10) 10) B) :
    ∀ c d : ℝ, Icc c d ⊆ Ioo 0 T →
      ∃ B : NNReal, ∀ t ∈ Icc c d, F t ∈ supportedHkBaseBall 1 2 univ
        (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-10) 10) B := by
  intro c d hcd
  by_cases hle : c ≤ d
  · obtain ⟨B, hB⟩ := hlocal d (hcd (right_mem_Icc.mpr hle))
    exact ⟨B, fun t ht ↦ hB t ⟨(hcd ht).1.le, ht.2⟩⟩
  · exact ⟨0, fun t ht ↦ False.elim (hle (ht.1.trans ht.2))⟩

/-- H¹ control makes a locally bounded supported H² graph uniformly bounded
through the finite horizon, including the initial slice. -/
theorem exists_uniform_h2 {F : ℝ → DerivLp 1 2 univ} {M : ℝ}
    (hlocal : ∀ s ∈ Ioo 0 T, ∃ B : NNReal, ∀ t ∈ Icc 0 s,
      F t ∈ supportedHkBaseBall 1 2 univ
        (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-10) 10) B)
    (hrep : ∀ t ∈ Ico 0 T,
      (oneDimensionalPushforwardL2 (F t) : ℝ → ℝ) =ᵐ[volume]
        fun x ↦ fields.vorticity x t)
    (hH1 : ∀ t ∈ Ioo 0 T,
      lpNorm (fun x ↦ fields.vorticity x t) 2 volume +
        lpNorm (deriv (fun x ↦ fields.vorticity x t)) 2 volume ≤ M) :
    ∃ B : NNReal, ∀ t ∈ Ico 0 T, F t ∈ supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-10) 10) B := by
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.mpr h.duration_pos
  obtain ⟨B₀, hB₀⟩ := hlocal t₀ ht₀
  obtain ⟨r, _, hbound⟩ := h.solution.exists_uniform_h2_of_local_h2_h1 ht₀
    (by norm_num : (0 : ℝ) < 10) isCompact_Icc (local_h2 hlocal)
    (fun t ht ↦ hrep t (Ioo_subset_Ico_self ht))
    (fun _ ht ↦ h.origin (Ioo_subset_Ico_self ht))
    (fun _ ht ↦ h.endpoint (Ioo_subset_Ico_self ht)) hH1
  let D := succOrderAssemblyNormBound 1 1 *
    (2 * M + Real.sqrt ((M ^ 2 + ‖r‖ ^ 2) * Real.exp (11 * M * (T - t₀))))
  refine ⟨B₀ + D.toNNReal, ?_⟩
  intro t ht
  by_cases hle : t ≤ t₀
  · obtain ⟨⟨W, hW, hWbase⟩, hs⟩ := hB₀ t ⟨ht.1, hle⟩
    exact ⟨⟨W, hW.trans (by simp), hWbase⟩, hs⟩
  · obtain ⟨⟨W, hW, hWbase⟩, hs⟩ := hbound t ⟨(not_le.mp hle).le, ht.2⟩
    refine ⟨⟨W, hW.trans ?_, hWbase⟩, hs⟩
    exact (Real.le_coe_toNNReal D).trans (by simp)

/-- Uniform H² control on a half-open trajectory gives joint continuity of all
coupled spatial derivatives. -/
theorem continuous_spatial_derivatives {F : ℝ → DerivLp 1 2 univ} {B : NNReal}
    (hbound : ∀ t ∈ Ico 0 T, F t ∈ supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-10) 10) B)
    (hrep : ∀ t ∈ Ico 0 T,
      (oneDimensionalPushforwardL2 (F t) : ℝ → ℝ) =ᵐ[volume]
        fun x ↦ fields.vorticity x t) :
    Continuous (fun p : ℝ × Ico (0 : ℝ) T ↦
      deriv (fun x ↦ fields.vorticity x p.2) p.1) ∧
    Continuous (fun p : ℝ × Ico (0 : ℝ) T ↦
      deriv (fun x ↦ fields.velocity x p.2) p.1) := by
  have hF : Continuous (fun t : Ico (0 : ℝ) T ↦ F t) :=
    Iteration.continuous_base_of_common_compact_support isCompact_Icc h.continuous_vorticity
      (fun t ↦ subset_closure.trans (h.support t.property)) (fun t ↦ hrep t t.property)
  have hs (t : Ico (0 : ℝ) T) : HasCompactSupport (fun x ↦ fields.vorticity x t) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (h.support t.property)
  have hux (t : Ico (0 : ℝ) T) (x : ℝ) :
      deriv (fun y ↦ fields.velocity y t) x =
        hilbertPV (fun y ↦ fields.vorticity y t) x := by
    rw [h.velocity_eq_hilbertPVVelocity t.property]
    exact (hasDerivAt_hilbertPVVelocity_of_contDiff_one_compactSupport
      (h.spatial_vorticity t.property) (hs t) x).deriv
  exact ⟨(continuous_representative_and_deriv_of_hkBaseBall hF
    (fun t ↦ (hbound t t.property).1)
    (fun t ↦ (h.spatial_vorticity t.property).continuous)
    (fun t ↦ hrep t t.property)).2,
    (Iteration.continuous_hilbertPV_and_velocity_of_h2_base hF
      (fun t ↦ (hbound t t.property).1) (fun t ↦ h.spatial_vorticity t.property)
      hs (fun t ↦ hrep t t.property)).1.congr (fun p ↦ (hux p.2 p.1).symm)⟩

end IsNormalizedHalfOpenTrajectory

end DeGregorio
