/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.Regularity

/-!
# Compactness and continuity facts for well-formed boxes

General facts used to show that box records are well formed in the sense of `Boxes.WellFormed`.
`confiningCore` is the core of every compact set used by the boxes (`|ψ|` bounded, flow maps of
determinant one and bounded norm, bounded amplitudes), and it is compact
(`isCompact_confiningCore`). The usual observables (`ψ`, `Ω`, `Pamp`, `ζ`, `|ζ|`, `ρ`, the
coordinates and tilt of `ehat`, `Aamp`) are continuous on the open set `Uopen` of the stage.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace BoxesWF

/-- States with `|ψ| ≤ psiB` and, for each layer, `det M = 1`, `‖M‖ ≤ R i`, `|Θ| ≤ ThB i` and
`|Ω| ≤ OmB i`. -/
@[expose] def confiningCore {m : ℕ} (psiB : ℝ) (R ThB OmB : Fin m → ℝ) : Set (StageState m) :=
  {x | |x.psi| ≤ psiB ∧ ∀ i : Fin m, Mat2.det (x.M i) = 1 ∧ ‖x.M i‖ ≤ R i ∧
    |x.Theta i| ≤ ThB i ∧ |x.Omega i| ≤ OmB i}

/-- `confiningCore` is closed. -/
theorem isClosed_confiningCore {m : ℕ} (psiB : ℝ) (R ThB OmB : Fin m → ℝ) :
    IsClosed (confiningCore (m := m) psiB R ThB OmB) := by
  have h : confiningCore (m := m) psiB R ThB OmB =
      {x : StageState m | |x.psi| ≤ psiB} ∩ ⋂ i : Fin m,
        ({x : StageState m | Mat2.det (x.M i) = 1} ∩ {x | ‖x.M i‖ ≤ R i} ∩
          {x | |x.Theta i| ≤ ThB i} ∩ {x | |x.Omega i| ≤ OmB i}) := by
    ext x
    simp only [confiningCore, mem_ofPred_eq, mem_inter_iff, mem_iInter, and_assoc]
  rw [h]
  refine (isClosed_le (continuous_abs.comp StageState.continuous_psi) continuous_const).inter
    (isClosed_iInter (fun i ↦ ?_))
  refine ((IsClosed.inter ?_ ?_).inter ?_).inter ?_
  · exact isClosed_eq (Mat2.continuous_det.comp (StageState.continuous_M i)) continuous_const
  · exact isClosed_le (continuous_norm.comp (StageState.continuous_M i)) continuous_const
  · exact isClosed_le (continuous_abs.comp (StageState.continuous_Theta i)) continuous_const
  · exact isClosed_le (continuous_abs.comp (StageState.continuous_Omega i)) continuous_const

/-- `confiningCore` is compact. -/
theorem isCompact_confiningCore {m : ℕ} (psiB : ℝ) (R ThB OmB : Fin m → ℝ) :
    IsCompact (confiningCore (m := m) psiB R ThB OmB) := by
  have : ProperSpace Mat2 := FiniteDimensional.proper ℝ Mat2
  set K : Set (StageState m) := (Metric.closedBall (0 : ℝ) psiB) ×ˢ
    (Set.pi univ (fun i : Fin m ↦ (Metric.closedBall (0 : Mat2) (R i)) ×ˢ
      ((Metric.closedBall (0 : ℝ) (ThB i)) ×ˢ (Metric.closedBall (0 : ℝ) (OmB i)))))
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod
    (isCompact_univ_pi (fun i ↦ (isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))
  refine hKc.of_isClosed_subset (isClosed_confiningCore psiB R ThB OmB) ?_
  intro x hx
  obtain ⟨hψ, hcore⟩ := hx
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact hψ
  · refine fun i _ ↦ ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (hcore i).2.1
    · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact (hcore i).2.2.1
    · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact (hcore i).2.2.2

/-- The covector `ζ_i = M_i^{-T} p_i` is continuous where the flow map `M_i` is invertible. -/
theorem continuousOn_zeta_det_ne {m : ℕ} (P : Planting m) (i : Fin m) :
    ContinuousOn (fun x : StageState m ↦ Readings.zeta P x i) {x | Mat2.det (x.M i) ≠ 0} := by
  unfold Readings.zeta
  have h := Mat2.continuousOn_cotrans.comp (s := {x : StageState m | Mat2.det (x.M i) ≠ 0})
    ((StageState.continuous_M i).prodMk (continuous_const (y := P.p i))).continuousOn
    (fun x hx ↦ hx)
  simp only [Function.comp_def] at h
  exact h

/-- On `confiningCore` every flow map has nonzero determinant. -/
theorem confiningCore_subset_det_ne {m : ℕ} (psiB : ℝ) (R ThB OmB : Fin m → ℝ) (i : Fin m) :
    confiningCore (m := m) psiB R ThB OmB ⊆ {x | Mat2.det (x.M i) ≠ 0} := by
  intro x hx
  have := (hx.2 i).1
  simp only [mem_ofPred_eq, this]
  exact one_ne_zero

/-- A function of the state whose lift to `ℝ × StageState` is `C^n` on the regularity domain
`Regularity.W P th` is continuous on `Uopen th P`. -/
private theorem continuousOn_Uopen_of_contDiffOn {m : ℕ} {P : Planting m}
    {th : StageField.Thresholds}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : StageState m → F} {n : WithTop ℕ∞}
    (h : ContDiffOn ℝ n (fun p : ℝ × StageState m ↦ g p.2) (Regularity.W P th)) :
    ContinuousOn g (StageField.Uopen th P) := by
  have hc := h.continuousOn
  have hi : ContinuousOn (fun x : StageState m ↦ ((0 : ℝ), x)) (StageField.Uopen th P) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have := hc.comp hi (fun x hx ↦ Regularity.mem_W.2 hx)
  simpa [Function.comp_def] using this

/-- The angle `ψ` is continuous on `Uopen`. -/
theorem continuousOn_Uopen_psi {m : ℕ} (th : StageField.Thresholds) (P : Planting m) :
    ContinuousOn (fun x : StageState m ↦ x.psi) (StageField.Uopen th P) :=
  StageState.continuous_psi.continuousOn

/-- The vorticity amplitude `Ω_i` is continuous on `Uopen`. -/
theorem continuousOn_Uopen_Omega {m : ℕ} (th : StageField.Thresholds) (P : Planting m) (i : Fin m) :
    ContinuousOn (fun x : StageState m ↦ x.Omega i) (StageField.Uopen th P) :=
  (StageState.continuous_Omega i).continuousOn

/-- The amplitude `Pamp_i = -Θ_i` is continuous on `Uopen`. -/
theorem continuousOn_Uopen_Pamp {m : ℕ} (th : StageField.Thresholds) (P : Planting m) (i : Fin m) :
    ContinuousOn (fun x : StageState m ↦ Readings.Pamp x i) (StageField.Uopen th P) :=
  (StageState.continuous_Theta i).neg.continuousOn

/-- The covector `ζ_i` is continuous on `Uopen` for nonnegative thresholds. -/
private theorem continuousOn_Uopen_zeta {m : ℕ} {th : StageField.Thresholds} (hth : th.Nonneg)
    (P : Planting m) (i : Fin m) :
    ContinuousOn (fun x : StageState m ↦ Readings.zeta P x i) (StageField.Uopen th P) :=
  continuousOn_Uopen_of_contDiffOn (Regularity.contDiffOn_zeta hth i)

/-- The covector length `|ζ_i|` is continuous on `Uopen` for nonnegative thresholds. -/
theorem continuousOn_Uopen_zetaNorm {m : ℕ} {th : StageField.Thresholds} (hth : th.Nonneg)
    (P : Planting m) (i : Fin m) :
    ContinuousOn (fun x : StageState m ↦ ‖Readings.zeta P x i‖) (StageField.Uopen th P) :=
  (continuousOn_Uopen_zeta hth P i).norm

/-- The log length `ρ_i = log |ζ_i|` is continuous on `Uopen` for nonnegative thresholds. -/
theorem continuousOn_Uopen_rho {m : ℕ} {th : StageField.Thresholds} (hth : th.Nonneg)
    (P : Planting m) (i : Fin m) :
    ContinuousOn (fun x : StageState m ↦ Readings.rho P x i) (StageField.Uopen th P) := by
  unfold Readings.rho
  exact (continuousOn_Uopen_zetaNorm hth P i).log (fun x hx ↦
    (norm_pos_iff.2 (norm_pos_iff.1 (hth.len.trans_lt (hx i).2.1))).ne')

/-- Each coordinate of the unit covector `ehat_i` is continuous on `Uopen` for nonnegative
thresholds. -/
private theorem continuousOn_Uopen_ehatCoord {m : ℕ} {th : StageField.Thresholds} (hth : th.Nonneg)
    (P : Planting m) (i : Fin m) (a : Fin 2) :
    ContinuousOn (fun x : StageState m ↦ (Readings.ehat P x i) a) (StageField.Uopen th P) :=
  continuousOn_Uopen_of_contDiffOn (Regularity.contDiffOn_ehatCoord hth i a)

/-- The tilt `arcsin (ehat_i 0)` is continuous on `Uopen` for nonnegative thresholds. -/
theorem continuousOn_Uopen_arcsinTilt {m : ℕ} {th : StageField.Thresholds} (hth : th.Nonneg)
    (P : Planting m) (i : Fin m) :
    ContinuousOn (fun x : StageState m ↦ Real.arcsin ((Readings.ehat P x i) 0))
      (StageField.Uopen th P) :=
  Real.continuous_arcsin.comp_continuousOn (continuousOn_Uopen_ehatCoord hth P i 0)

/-- The gradient size `Aamp_i = N_i |ζ_i| (-Θ_i)` is continuous on `Uopen` for nonnegative
thresholds. -/
theorem continuousOn_Uopen_Aamp {m : ℕ} {th : StageField.Thresholds} (hth : th.Nonneg)
    (P : Planting m) (i : Fin m) :
    ContinuousOn (fun x : StageState m ↦ Readings.Aamp P x i) (StageField.Uopen th P) := by
  unfold Readings.Aamp
  exact (continuousOn_const.mul (continuousOn_Uopen_zetaNorm hth P i)).mul
    (continuousOn_Uopen_Pamp th P i)

end BoxesWF
end StageAux
end Skeleton
end AffineCore
