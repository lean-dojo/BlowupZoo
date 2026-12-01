/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.Original.Layer.TimeRates.Core.RecipeRows
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import Mathlib.Analysis.Calculus.Deriv.Prod

public import BoussinesqBlowup.Original.Evolution.MemberRuns.HistoryFields
public import BoussinesqBlowup.Original.Layer.Strain

/-!
# Stage runs solve the tower equation

`run_solvesStagePre` shows that the history of a partial run of stage `k` solves the tower equation
`Z' = G(t, Z)` with the window law `lawW` before the manoeuvre and the open loop law `lawO` until
the crossing. `run_solvesStagePost` covers the over-tilt law `lawV` and the hold law `lawH` after
it. `volterra_unique_of_Ioo` and `volterra_dist_le_of_Ioo` are uniqueness and stability for
Volterra equations whose derivative is only known on the open interval, and `G_sub_le_of_laws`
shows that the tower field depends on the steering law only through the stirrer rate.
-/

public section

noncomputable section
open Real Set Filter Topology Metric
open scoped ContDiff
namespace BoussinesqBlowup
namespace Evolution
namespace Tower
open Layer PDE

/-- The identity `-(Strue k t) = Fψ (lawW) t` of `run_solvesStage_aux_windowLawIcc` on the open
interval `(T.t k, t₁)`. -/
private theorem run_solvesStage_aux_windowLaw {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr)
    (k : ℕ) (βnext Tera : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ R γ cc : ℝ)
    (r₀ : Fin (k + 1) → ℝ)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁) (hB : T'.BaseOK)
    (hFOK : FrameOK (frameOf T k βnext Tera) κ Tera R γ cc r₀) (ht₁ : t₁ ≤ Tera) (htk : 0 ≤ T.t k)
    (hcont : ContinuousOn (historyOf T T' k βnext Tera) (Icc 0 t₁))
    (hmem : ∀ s ∈ Icc 0 t₁, historyOf T T' k βnext Tera s ∈
      Region (frameOf T k βnext Tera) R γ cc r₀)
    (hH : HistOK (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) t₁ R)
    (t : ℝ) (ht : t ∈ Ioo (T.t k) t₁) :
    -(T'.Strue k t) = Fψ (frameOf T k βnext Tera) κ Pr (lawW (frameOf T k βnext Tera))
      (historyOf T T' k βnext Tera) t :=
  run_solvesStage_aux_windowLawIcc T T' k βnext Tera c t₁ R γ cc r₀ hrun hB hFOK ht₁ htk hcont
    hmem hH t ⟨ht.1.le, ht.2.le⟩

/-- After the manoeuvre starts and before the crossing, the stirrer angle of the run moves with the
rate that the open loop law `lawO` gives. -/
private theorem run_solvesStage_aux_openLaw {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr)
    (k : ℕ) (βnext Tera : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ R γ cc : ℝ)
    (r₀ : Fin (k + 1) → ℝ)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁) (hB : T'.BaseOK)
    (hFOK : FrameOK (frameOf T k βnext Tera) κ Tera R γ cc r₀) (ht₁ : t₁ ≤ Tera) (htk : 0 ≤ T.t k)
    (hcont : ContinuousOn (historyOf T T' k βnext Tera) (Icc 0 t₁))
    (hmem : ∀ s ∈ Icc 0 t₁, historyOf T T' k βnext Tera s ∈
      Region (frameOf T k βnext Tera) R γ cc r₀)
    (hH : HistOK (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) t₁ R)
    (hϖ : 0 < T'.varpiS k) (sv σv Cfloor Chi levFloor tEnd : ℝ) (hms : T'.manStart (k + 1) ≤ tEnd)
    (hte : tEnd ≤ t₁)
    (hnc : ∀ s ∈ Ico 0 (T'.slow k tEnd),
      overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) < 1)
    (t : ℝ) (ht : t ∈ Ioo (T'.manStart (k + 1)) tEnd) :
    HasDerivAt T'.ψ (Fψ (frameOf T k βnext Tera) κ Pr
      (lawO (frameOf T k βnext Tera) (phaseDataOf T' k sv σv c.D Cfloor Chi levFloor))
        (historyOf T T' k βnext Tera) t) t := by
  have htkm : T.t k < T'.manStart (k + 1) := hrun.2.2.2.2.1
  have ht' : t ∈ Ioo (T.t k) t₁ := ⟨htkm.trans ht.1, ht.2.trans_le hte⟩
  have hwin := run_solvesStage_aux_windowLaw T T' k βnext Tera c t₁ R γ cc r₀ hrun hB hFOK ht₁
      htk hcont hmem hH t ht'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hman, -⟩ := hrun
  obtain ⟨-, ψref, pe, C, SD, -, hψref, hexc, hCψ⟩ := hman (hms.trans hte)
  obtain ⟨sv', σv', hpos, _, heq, -, hpe, -⟩ := hexc
  have hslow : ∀ t', T'.slow k t' = T'.varpiS k * (t' - T'.manStart (k + 1)) := fun _ ↦ rfl
  have hofs : ∀ s, T'.slow k (T'.ofSlow k s) = s := fun s ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hsv : T'.slow k tEnd ≤ sv' := by
    by_contra hcon
    push Not at hcon
    have hofle : T'.ofSlow k sv' ∈ Icc (T'.manStart (k + 1)) t₁ := by
      unfold Tower.TowerData.ofSlow
      refine ⟨le_add_of_nonneg_right (div_nonneg hpos.le hϖ.le), ?_⟩
      have : sv' / T'.varpiS k < tEnd - T'.manStart (k + 1) := by
        rw [div_lt_iff₀ hϖ, mul_comm]; rw [hslow] at hcon; exact hcon
      linarith
    have hC := (hCψ _ hofle).1
    rw [hofs] at hC
    have := hnc sv' ⟨hpos.le, hcon⟩
    rw [← hC, heq] at this
    exact lt_irrefl _ this
  have hnear : ∀ᶠ t' in 𝓝 t, t' ∈ Ioo (T'.manStart (k + 1)) tEnd := Ioo_mem_nhds ht.1 ht.2
  have heqf :
      (fun t' ↦ ψref t' + T'.psi0 (k + 1) *
        flatStep (T'.varpiS k * (t' - T'.manStart (k + 1)))) =ᶠ[𝓝 t]
      T'.ψ := by
    refine hnear.mono fun t' ht'' ↦ ?_
    have hmem' : t' ∈ Icc (T'.manStart (k + 1)) t₁ := ⟨ht''.1.le, ht''.2.le.trans hte⟩
    have hs0 : 0 ≤ T'.slow k t' := by rw [hslow]; exact mul_nonneg hϖ.le (sub_nonneg.2 ht''.1.le)
    have hssv : T'.slow k t' ≤ sv' := by
      refine le_trans ?_ hsv
      rw [hslow, hslow]; exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht''.2.le _) hϖ.le
    rw [(hCψ t' hmem').2, hpe _ hs0]
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_left hssv]
    rfl
  have h1 : HasDerivAt ψref (-(T'.Strue k t)) t :=
    (hψref t ⟨ht.1.le, ht'.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht'.2)
  have h2 : HasDerivAt (fun t' ↦
      T'.psi0 (k + 1) * flatStep (T'.varpiS k * (t' - T'.manStart (k + 1))))
      (T'.psi0 (k + 1) * (deriv flatStep (T'.varpiS k * (t - T'.manStart (k + 1))) * T'.varpiS k))
        t := by
    have hf : HasDerivAt flatStep (deriv flatStep (T'.varpiS k * (t - T'.manStart (k + 1))))
        (T'.varpiS k * (t - T'.manStart (k + 1))) :=
      ((ReducedSystem.flatStep_contDiff.differentiable (by simp)) _).hasDerivAt
    have hg : HasDerivAt (fun t' ↦ T'.varpiS k * (t' - T'.manStart (k + 1))) (T'.varpiS k) t := by
      cas
    exact (hf.comp t hg).const_mul _
  have h := (h1.add h2).congr_of_eventuallyEq heqf.symm
  rw [hwin] at h
  refine h.congr_deriv ?_
  change lawW (frameOf T k βnext Tera) t (historyOf T T' k βnext Tera t)
      (siteGrads (frameOf T k βnext Tera) κ Pr
      (historyOf T T' k βnext Tera) t) + T'.psi0 (k + 1) *
      (deriv flatStep (T'.varpiS k * (t - T'.manStart (k + 1))) * T'.varpiS k) =
    lawW (frameOf T k βnext Tera) t (historyOf T T' k βnext Tera t)
      (siteGrads (frameOf T k βnext Tera) κ Pr
      (historyOf T T' k βnext Tera) t) + T'.varpiS k * T'.psi0 (k + 1) *
      deriv flatStep (T'.varpiS k * (t - T'.manStart (k + 1)))
  ring

/-- The four clauses of `SolvesStagePre`, proved as a conjunction. -/
theorem run_solvesStage_aux_pre {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ) (Γ : StepConsts k)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁) (hB : T'.BaseOK)
    (hΓ : StepFactsCore T T' k βnext c t₁ Γ) :
    ContinuousOn (historyOf T T' k βnext Γ.box.Tera) (Icc 0 t₁) ∧
    (∀ s ∈ Icc 0 t₁, historyOf T T' k βnext Γ.box.Tera s ∈
      Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) ∧
    (∀ t ∈ Ioo (T.t k) (min t₁ (T'.manStart (k + 1))),
      HasDerivAt (historyOf T T' k βnext Γ.box.Tera)
        (G (frameOf T k βnext Γ.box.Tera) κ Pr (lawW (frameOf T k βnext Γ.box.Tera)) t
          (historyOf T T' k βnext Γ.box.Tera)) t) ∧
    (∀ (sv σv tEnd : ℝ), T'.manStart (k + 1) ≤ tEnd → tEnd ≤ t₁ →
      (∀ s ∈ Ico 0 (T'.slow k tEnd),
        overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) < 1) →
      ∀ t ∈ Ioo (T'.manStart (k + 1)) tEnd,
        HasDerivAt (historyOf T T' k βnext Γ.box.Tera)
          (G (frameOf T k βnext Γ.box.Tera) κ Pr
            (lawO (frameOf T k βnext Γ.box.Tera)
              (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor)) t
            (historyOf T T' k βnext Γ.box.Tera)) t) := by
  have hmem : ∀ s ∈ Icc 0 t₁, historyOf T T' k βnext Γ.box.Tera s ∈
      Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ := fun s hs ↦
    hΓ.mem s hs (mem_closedBall_self hΓ.r_pos.le)
  have ht₁ : t₁ ≤ Γ.box.Tera := by linarith [hΓ.room, hΓ.r_pos]
  have hψc : ContinuousOn T'.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.1.continuousOn
  have hwin := hrun.2.2.2.2.2.2.2.2.1
  refine ⟨hΓ.cont, hmem, fun t ht ↦ ?_, fun sv σv tEnd hms hte hnc t ht ↦ ?_⟩
  · have ht' : t ∈ Ioo (T.t k) t₁ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have hψ : HasDerivAt T'.ψ (-(T'.Strue k t)) t :=
      (hwin t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [run_solvesStage_aux_windowLaw T T' k βnext Γ.box.Tera c t₁ Γ.R Γ.γ Γ.c Γ.r₀ hrun
        hB hΓ.frameOK ht₁
      hΓ.tk_nonneg hΓ.cont hmem hΓ.histOK t ht'] at hψ
    exact run_solvesStage_aux_ode T T' k βnext Γ.box.Tera c t₁ Γ.R Γ.γ Γ.c Γ.r₀ hrun hB
        hΓ.frameOK ht₁ hΓ.tk_nonneg
      hΓ.cont hmem hΓ.histOK hψc _ t ht' hψ
  · have htkm : T.t k < T'.manStart (k + 1) := hrun.2.2.2.2.1
    have hϖ : 0 < T'.varpiS k := hΓ.boxOK.varpi.trans_le (hΓ.varpi (hms.trans hte)).1
    have ht' : t ∈ Ioo (T.t k) t₁ := ⟨htkm.trans ht.1, ht.2.trans_le hte⟩
    exact run_solvesStage_aux_ode T T' k βnext Γ.box.Tera c t₁ Γ.R Γ.γ Γ.c Γ.r₀ hrun hB
        hΓ.frameOK ht₁ hΓ.tk_nonneg
      hΓ.cont hmem hΓ.histOK hψc _ t ht'
      (run_solvesStage_aux_openLaw T T' k βnext Γ.box.Tera c t₁ Γ.R Γ.γ Γ.c Γ.r₀ hrun hB
        hΓ.frameOK ht₁ hΓ.tk_nonneg
        hΓ.cont hmem hΓ.histOK hϖ sv σv Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor tEnd hms hte hnc t ht)

/-- The history of a partial run of stage `k` satisfies `SolvesStagePre`. Before the crossing it is
a continuous solution of the tower equation in the region, with the window law and then the open
loop law. -/
theorem run_solvesStagePre {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ) (Γ : StepConsts k)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁)
    (hB : T'.BaseOK) (hΓ : StepFactsCore T T' k βnext c t₁ Γ) :
      SolvesStagePre T T' k βnext c t₁ Γ := by
  obtain ⟨h1, h2, h3, h4⟩ := run_solvesStage_aux_pre T T' k βnext c t₁ Γ hrun hB hΓ
  exact ⟨h1, h2, h3, h4⟩

/-- Derivative of the cotangent ratio `ψ₀ (ξ · η) / (ξ^⊥ · η)` when `ξ` and `η` are transported by
the dual flows of `A₁ = a J + S₁` and `A₀ = a J + S₀`. The rotation parts cancel, so only the
strains `S₁` and `S₀` appear. -/
theorem run_solvesStagePost_aux_quot (ψ₀ a : ℝ) (ξ η : ℝ → R2) (S₁ S₀ A₁ A₀ P : R2 →L[ℝ] R2) (t : ℝ)
    (hP : ∀ v : R2, P v = perp v) (hA₁ : ∀ v, A₁ v = a • perp v + S₁ v)
    (hA₀ : ∀ v, A₀ v = a • perp v + S₀ v)
    (hξ : HasDerivAt ξ (-(ContinuousLinearMap.adjoint A₁ (ξ t))) t)
    (hη : HasDerivAt η (-(ContinuousLinearMap.adjoint A₀ (η t))) t)
    (hL : inner ℝ (perp (ξ t)) (η t) ≠ 0) :
    HasDerivAt (fun s ↦ ψ₀ * inner ℝ (ξ s) (η s) / inner ℝ (perp (ξ s)) (η s))
      (ψ₀ * (((-inner ℝ (ξ t) (S₁ (η t)) - inner ℝ (S₀ (ξ t)) (η t)) * inner ℝ (perp (ξ t)) (η t) -
        inner ℝ (ξ t) (η t) * (inner ℝ (ξ t) (S₁ (perp (η t))) - inner ℝ (S₀ (perp (ξ t))) (η t))) /
        inner ℝ (perp (ξ t)) (η t) ^ 2)) t := by
  obtain ⟨hN', hL'⟩ := Cdot_rigid a (ξ t) (η t) S₁ S₀
  have hN : HasDerivAt (fun s ↦ inner ℝ (ξ s) (η s)) (-inner ℝ (ξ t) (S₁ (η t)) -
      inner ℝ (S₀ (ξ t)) (η t)) t := by
    have h := hξ.inner ℝ hη
    refine h.congr_deriv ?_
    rw [inner_neg_right, inner_neg_left, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_left, hA₁, hA₀, ← hN']
    ring
  have hPξ : HasDerivAt (fun s ↦ perp (ξ s)) (-(P (ContinuousLinearMap.adjoint A₁ (ξ t)))) t := by
    have h := (P.hasFDerivAt.comp_hasDerivAt t hξ)
    have e1 : (fun s ↦ perp (ξ s)) = fun s ↦ P (ξ s) := funext fun s ↦ (hP _).symm
    rw [e1]
    exact h.congr_deriv (by rw [map_neg])
  have hLd : HasDerivAt (fun s ↦ inner ℝ (perp (ξ s)) (η s))
      (inner ℝ (ξ t) (S₁ (perp (η t))) - inner ℝ (S₀ (perp (ξ t))) (η t)) t := by
    have h := hPξ.inner ℝ hη
    refine h.congr_deriv ?_
    rw [inner_neg_right, inner_neg_left, hP, ContinuousLinearMap.adjoint_inner_right,
        inner_perp_left,
      ContinuousLinearMap.adjoint_inner_left, hA₁, hA₀, ← hL']
    ring
  have h := (hN.const_mul ψ₀).div hLd hL
  refine h.congr_deriv ?_
  ring

/-- The child coefficient `T'.childC k` has derivative `Cdot` at interior times where the level of
the history is nonzero, given that the two newest frequencies are dual transported a little beyond
`t`. -/
theorem run_solvesStagePost_aux_Cdot {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr)
    (k : ℕ) (βnext Tera : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ R γ cc : ℝ)
    (r₀ : Fin (k + 1) → ℝ)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁) (hB : T'.BaseOK)
    (hFOK : FrameOK (frameOf T k βnext Tera) κ Tera R γ cc r₀) (ht₁ : t₁ ≤ Tera) (htk : 0 ≤ T.t k)
    (hcont : ContinuousOn (historyOf T T' k βnext Tera) (Icc 0 t₁))
    (hmem : ∀ s ∈ Icc 0 t₁, (historyOf T T' k βnext Tera) s ∈
      Region (frameOf T k βnext Tera) R γ cc r₀)
    (hH : HistOK (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) t₁ R)
    (lam t : ℝ) (ht : t ∈ Ioo (T.t k) t₁)
    (hlev : lam ≤ level (frameOf T k βnext Tera) ((historyOf T T' k βnext Tera) t))
    (hlev0 : level (frameOf T k βnext Tera) ((historyOf T T' k βnext Tera) t) ≠ 0)
    (hξ' : ∃ s, t < s ∧ s ≤ t₁ ∧
      Tower.IsDualTransported (fun u ↦ T'.Dlt (k + 1) u) (Icc (T'.tIn (k + 1)) s) (T'.xiN (k + 1)))
    (hη' : 1 ≤ k → ∃ s, t < s ∧ s ≤ t₁ ∧
      Tower.IsDualTransported (fun u ↦ T'.Dlt k u) (Icc (T'.tIn k) s) (T'.xiN k)) :
    HasDerivAt (T'.childC k) (Cdot (frameOf T k βnext Tera) (T'.psi0 (k + 1)) lam
      ((historyOf T T' k βnext Tera) t)
      (siteGrads (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) t)) t := by
  have fields := run_solvesStage_aux_fields T T' k βnext Tera c t₁ R γ cc r₀ hrun hB hFOK ht₁
      htk hcont hmem hH
  obtain ⟨hA, -, -, htk1, -, -, -, -, -, hcd, -⟩ := hrun
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T k βnext Tera).tIn j = T.tIn j := fun j hj ↦ by
    change T.tIn (min j (k + 1)) = T.tIn j; rw [min_eq_left hj]
  have htInk : ∀ j, j ≤ k + 1 → T.tIn j ≤ T.t k := fun j hj ↦ by
    have := hFOK.tIn_mono j (k + 1) hj
    rw [hFtIn j hj, hFtIn (k + 1) le_rfl] at this
    exact this
  have htI : ∀ m, m ≤ k + 1 → T'.tIn m = T.tIn m := fun m hm ↦ by
    change T'.t (m - 1) = T.t (m - 1); exact (hA.times (m - 1) (by omega)).1
  set Mx : ℕ := (Finset.range (k + 2)).sup (fun m ↦
      ((frameOf T k βnext Tera).P m).M) + 1 with hMxdef
  obtain ⟨Cr, -, hCr⟩ := tower_layers_reg_aux_main (frameOf T k βnext Tera) κ Pr Tera R γ cc r₀
      hFOK Mx (k + 1)
  have h0t₁ : 0 ≤ t₁ := htk.trans htk1
  have hadm : Kit.VolterraAdm 0 t₁ t₁ (historyOf T T' k βnext Tera)
      (Region (frameOf T k βnext Tera) R γ cc r₀) (historyOf T T' k βnext Tera) :=
    ⟨fun _ _ ↦ rfl, hcont, fun s hs ↦ hmem s ⟨h0t₁.trans hs.1, hs.2⟩⟩
  have facts := hCr t₁ t₁ (historyOf T T' k βnext Tera) (historyOf T T' k βnext Tera) h0t₁ le_rfl
      ht₁ hcont hmem hH hadm
  have hdiff : ∀ i < k + 1,
      DifferentiableAt ℝ
      ((fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) i).u t) 0 := by
    intro i hi
    have hsm := (facts i (by omega) (by change i ≤ k; omega)).2.2.1
    have htI' : t ∈ Icc ((frameOf T k βnext Tera).tIn i) t₁ := by
      rw [hFtIn i (by omega)]; exact ⟨(htInk i (by omega)).trans ht.1.le, ht.2.le⟩
    exact ((contDiff_euclidean.2 fun q ↦ contDiffOn_univ.1 ((hsm q).smooth t htI')).differentiable
      (by simp)).differentiableAt
  have hcore := steeringProfile_core_jets Pr
  have hVd : HasFDerivAt (perpGrad Pr.H) (fderiv ℝ (perpGrad Pr.H) 0) 0 := by
    have hVc : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ perpGrad Pr.H x q) := by
      intro q; fin_cases q
      · rw [show (fun x ↦ perpGrad Pr.H x ((fun i ↦ i) ⟨0, by norm_num⟩)) =
            fun x ↦ (-1 : ℝ) * ∂[1] Pr.H x from funext fun x ↦ tower_layers_lip_aux_perp0 _ x]
        exact contDiff_const.mul (contDiff_top_iteratedPartialDeriv Pr.hH.smooth [1])
      · rw [show (fun x ↦ perpGrad Pr.H x ((fun i ↦ i) ⟨1, by norm_num⟩)) =
            fun x ↦ ∂[0] Pr.H x from funext fun x ↦ tower_layers_lip_aux_perp1 _ x]
        exact contDiff_top_iteratedPartialDeriv Pr.hH.smooth [0]
    exact (((contDiff_euclidean.2 hVc).differentiable (by simp)).differentiableAt).hasFDerivAt
  have hDlt : ∀ m, m ≤ k + 1 → T'.Dlt m t = deriv T'.ψ t • fderiv ℝ (perpGrad Pr.H) 0 +
      ∑ i ∈ Finset.range m, fderiv ℝ
        ((fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) i).u t) 0 := by
    intro m hm
    have hUlt : T'.Ult m t = deriv T'.ψ t • perpGrad Pr.H +
        ∑ i ∈ Finset.range m,
          (fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) i).u t := by
      funext x
      rw [Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
      change deriv T'.ψ t • perpGrad Pr.H x + ∑ i ∈ Finset.range m, T'.uL i t x = _
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by
        have hi' := Finset.mem_range.1 hi
        rw [(fields i (by omega) t ⟨(htInk i (by omega)).trans ht.1.le, ht.2.le⟩).2.2]
    change fderiv ℝ (fun x ↦ T'.Ult m (min t t) x) 0 = _
    rw [min_self, show (fun x ↦ T'.Ult m t x) = T'.Ult m t from rfl, hUlt]
    exact ((hVd.const_smul (deriv T'.ψ t)).add
      (HasFDerivAt.sum fun i hi ↦
        (hdiff i (by have := Finset.mem_range.1 hi; omega)).hasFDerivAt)).fderiv
  set J := siteGrads (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) t with hJ
  have hS₀ : sumOlder (frameOf T k βnext Tera) J = ∑ i ∈ Finset.range k,
      fderiv ℝ ((fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) i).u t) 0 :=
    local_step_repack_core_aux_sumOlder _ _ (fun i ↦
      fderiv ℝ ((fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) i).u t) 0)
      (fun _ _ ↦ rfl)
  have hS₁ : sumAll (frameOf T k βnext Tera) J = ∑ i ∈ Finset.range (k + 1),
      fderiv ℝ ((fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) i).u t) 0 := by
    unfold sumAll
    exact Fin.sum_univ_eq_sum_range (fun i ↦
        fderiv ℝ ((fieldOf (frameOf T k βnext Tera) κ Pr (historyOf T T' k βnext Tera) i).u t) 0)
        (k + 1)
  have hA₁ : ∀ v, T'.Dlt (k + 1) t v = deriv T'.ψ t • perp v +
      sumAll (frameOf T k βnext Tera) J v := fun v ↦ by
    rw [hDlt (k + 1) le_rfl, hS₁, add_apply, smul_apply, hcore.2.1]
  have hA₀ : ∀ v, T'.Dlt k t v = deriv T'.ψ t • perp v + sumOlder (frameOf T k βnext Tera) J v :=
    fun v ↦ by
    rw [hDlt k (by omega), hS₀, add_apply, smul_apply, hcore.2.1]
  obtain ⟨P, hP'⟩ := timeRows_props_aux_perpL
  have htkk : T.tIn (k + 1) = T.t k := by change T.t (k + 1 - 1) = T.t k; rw [Nat.add_sub_cancel]
  have hξ : HasDerivAt (T'.xiN (k + 1))
      (-(ContinuousLinearMap.adjoint (T'.Dlt (k + 1) t) (T'.xiN (k + 1) t))) t := by
    obtain ⟨s, hts, _, htr⟩ := hξ'
    have hlt : T'.tIn (k + 1) < t := by rw [htI _ le_rfl, htkk]; exact ht.1
    exact (htr t ⟨hlt.le, hts.le⟩).hasDerivAt (Icc_mem_nhds hlt hts)
  have hψd : HasDerivAt T'.ψ (deriv T'.ψ t) t :=
    ((hcd.differentiableOn (by simp)).differentiableAt
      (Icc_mem_nhds (htk.trans_lt ht.1) ht.2)).hasDerivAt
  have hη : HasDerivAt (T'.xiN k) (-(ContinuousLinearMap.adjoint (T'.Dlt k t) (T'.xiN k t))) t := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      obtain ⟨hd, hadj, -⟩ := TowerEstimates.TowerData.xiN_base_hasDeriv T' (S := univ)
          hψd.hasDerivWithinAt
      have hD0 : T'.Dlt 0 t = deriv T'.ψ t • Tower.Jop := by
        rw [hDlt 0 (by omega), Finset.range_zero, Finset.sum_empty, add_zero]
        congr 1
        exact ContinuousLinearMap.ext fun v ↦
            (hcore.2.1 v).trans (TowerEstimates.classM_rates_J_aux v).symm
      rw [hD0, ← hadj]; exact hasDerivWithinAt_univ.1 hd
    · obtain ⟨s, hts, _, htr⟩ := hη' hk
      have hlt : T'.tIn k < t := by rw [htI _ (by omega)]; exact (htInk k (by omega)).trans_lt ht.1
      exact (htr t ⟨hlt.le, hts.le⟩).hasDerivAt (Icc_mem_nhds hlt hts)
  obtain ⟨h1, h2, h3, -⟩ := historyOf_reads T T' k βnext Tera t (by rw [htkk]; exact ht.1.le)
    ((htInk k (by omega)).trans ht.1.le)
  have hL : inner ℝ (perp (T'.xiN (k + 1) t)) (T'.xiN k t) ≠ 0 := by rwa [h3] at hlev0
  have hlev' : lam ≤ inner ℝ (perp (T'.xiN (k + 1) t)) (T'.xiN k t) := by rwa [h3] at hlev
  have hq := run_solvesStagePost_aux_quot (T'.psi0 (k + 1)) (deriv T'.ψ t)
      (T'.xiN (k + 1)) (T'.xiN k)
    (sumAll (frameOf T k βnext Tera) J) (sumOlder (frameOf T k βnext Tera) J) (T'.Dlt (k + 1) t)
      (T'.Dlt k t) P t hP' hA₁ hA₀ hξ hη hL
  have heq : T'.childC k =ᶠ[𝓝 t]
      (fun s ↦ T'.psi0 (k + 1) * inner ℝ (T'.xiN (k + 1) s) (T'.xiN k s) /
        inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s)) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun s hs ↦ ?_
    obtain ⟨g1, g2, g3, g4⟩ := historyOf_reads T T' k βnext Tera s (by rw [htkk]; exact le_of_lt hs)
      ((htInk k (by omega)).trans (le_of_lt hs))
    rw [← g4]; unfold Cof; rw [g3, g1, g2]
  have hval : Cdot (frameOf T k βnext Tera) (T'.psi0 (k + 1)) lam ((historyOf T T' k βnext Tera) t)
      J = T'.psi0 (k + 1) *
      (((-inner ℝ (T'.xiN (k + 1) t) (sumAll (frameOf T k βnext Tera) J (T'.xiN k t)) -
        inner ℝ (sumOlder (frameOf T k βnext Tera) J (T'.xiN (k + 1) t)) (T'.xiN k t)) *
        inner ℝ (perp (T'.xiN (k + 1) t)) (T'.xiN k t) -
        inner ℝ (T'.xiN (k + 1) t) (T'.xiN k t) *
          (inner ℝ (T'.xiN (k + 1) t) (sumAll (frameOf T k βnext Tera) J (perp (T'.xiN k t))) -
          inner ℝ (sumOlder (frameOf T k βnext Tera) J (perp (T'.xiN (k + 1) t))) (T'.xiN k t))) /
        inner ℝ (perp (T'.xiN (k + 1) t)) (T'.xiN k t) ^ 2) := by
    unfold Cdot
    simp only [h3, h1, h2, max_eq_left hlev']
  exact (hq.congr_of_eventuallyEq heq).congr_deriv hval.symm

/-- The over-tilt vanishes at nonpositive slow times, where the flat control is off. -/
theorem run_solvesStagePost_aux_beta_nonpos (ψ₀ C s : ℝ) (hs : s ≤ 0) :
    overTilt ψ₀ (flatControl s) C = 0 := by
  have : flatStep s = 0 := by
    unfold flatStep
    rw [max_eq_right hs, min_eq_left zero_le_one, intervalIntegral.integral_same, zero_div]
  unfold overTilt flatControl
  rw [this, mul_zero, Real.tan_zero, mul_zero, zero_div]

/-- The crossing is unique. If `C` agrees with the child coefficient along the slow clock and its
over-tilt first reaches `1` at `sv'` with slope `σv'`, then `sv' = sv` and `σv' = σv` for the
crossing `sv` of the run. -/
theorem run_solvesStagePost_aux_align {κ : ℝ} {Pr : Profiles} (T' : Tower.TowerData κ Pr)
    (k : ℕ) (t₁ : ℝ)
    (hϖ : 0 < T'.varpiS k) (C : ℝ → ℝ) (sv' σv' sv σv : ℝ) (hpos' : 0 < sv')
    (hlt' : ∀ s ∈ Ico 0 sv', overTilt (T'.psi0 (k + 1)) (flatControl s) (C s) < 1)
    (heq' : overTilt (T'.psi0 (k + 1)) (flatControl sv') (C sv') = 1)
    (hslope' : HasDerivWithinAt (fun s ↦
      overTilt (T'.psi0 (k + 1)) (flatControl s) (C s)) σv' (Iic sv') sv')
    (hC : ∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, C (T'.slow k t') = T'.childC k t')
    (hX : Crossed T' k sv) (hS : CrossSlope T' k sv σv) (hle : T'.ofSlow k sv ≤ t₁) :
    sv' = sv ∧ σv' = σv := by
  have hslow : ∀ t', T'.slow k t' = T'.varpiS k * (t' - T'.manStart (k + 1)) := fun _ ↦ rfl
  have hofs : ∀ s, T'.slow k (T'.ofSlow k s) = s := fun s ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hof0 : ∀ s, 0 ≤ s → T'.manStart (k + 1) ≤ T'.ofSlow k s := fun s hs ↦ by
    unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖ.le)
  have hofmono : Monotone (T'.ofSlow k) := fun a b hab ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖ.le]
  have hCC : ∀ s, 0 ≤ s → s ≤ sv → C s = T'.childC k (T'.ofSlow k s) := fun s hs hsv ↦ by
    have := hC _ ⟨hof0 s hs, (hofmono hsv).trans hle⟩; rwa [hofs] at this
  have hsv : sv' = sv := by
    rcases lt_trichotomy sv' sv with h | h | h
    · have := hX.2.1 sv' ⟨hpos'.le, h⟩
      rw [← hCC sv' hpos'.le h.le, heq'] at this
      exact absurd this (lt_irrefl _)
    · exact h
    · have := hlt' sv ⟨hX.1.le, h⟩
      rw [hCC sv hX.1.le le_rfl, hX.2.2] at this
      exact absurd this (lt_irrefl _)
  subst hsv
  refine ⟨rfl, ?_⟩
  have hagree : ∀ s ∈ Iic sv', overTilt (T'.psi0 (k + 1)) (flatControl s) (C s) =
      overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) := by
    intro s hs
    rcases le_or_gt s 0 with h0 | h0
    · rw [run_solvesStagePost_aux_beta_nonpos _ _ s h0,
          run_solvesStagePost_aux_beta_nonpos _ _ s h0]
    · rw [hCC s h0.le hs]
  have h2 : HasDerivWithinAt (fun s ↦ overTilt (T'.psi0 (k + 1)) (flatControl s) (C s)) σv
      (Iic sv') sv' :=
    (show HasDerivWithinAt (fun s ↦
      overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s))) σv
      (Iic sv') sv' from hS).congr (fun s hs ↦ hagree s hs) (hagree sv' self_mem_Iic)
  exact (uniqueDiffWithinAt_Iic sv').eq_deriv _ hslope' h2

/-- During stage `k` the frequencies of layers `k + 1` and `k` (when `k ≥ 1`) are dual transported
on an interval that reaches past any time `t < t₁`. -/
private theorem run_solvesStagePost_aux_transports {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T T' : Tower.TowerData κ Pr)
    (k : ℕ) (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁)
    (hrec : 1 ≤ k → ∀ s ∈ Ico (T.t k) t₁, Tower.StageRecords Cg Cε T T' k s)
    (hwfc : ∀ s ∈ Ioo (T.t k) t₁, (T'.bg (k + 1) s).WellFormed) (t : ℝ) (ht : t ∈ Ioo (T.t k) t₁) :
    (∃ s, t < s ∧ s ≤ t₁ ∧ Tower.IsDualTransported (fun u ↦ T'.Dlt (k + 1) u)
      (Icc (T'.tIn (k + 1)) s) (T'.xiN (k + 1))) ∧
    (1 ≤ k → ∃ s, t < s ∧ s ≤ t₁ ∧
      Tower.IsDualTransported (fun u ↦ T'.Dlt k u) (Icc (T'.tIn k) s) (T'.xiN k)) := by
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, -, hlay⟩ := hrun
  set s : ℝ := (t + t₁) / 2 with hsdef
  have hts : t < s := by rw [hsdef]; linarith [ht.2]
  have hst : s < t₁ := by rw [hsdef]; linarith [ht.2]
  have hks : T.t k < s := ht.1.trans hts
  have htkk : T'.tIn (k + 1) = T.t k := by
    change T'.t (k + 1 - 1) = T.t k; rw [Nat.add_sub_cancel]; exact (hA.times k le_rfl).1
  refine ⟨⟨s, hts, hst.le, ?_⟩, fun hk ↦ ⟨s, hts, hst.le, ?_⟩⟩
  · obtain ⟨R, hR, -⟩ := hlay (k + 1) (by omega) le_rfl
    obtain ⟨R', hR', -⟩ :=
      Tower.isKinOn_restrict T' (k + 1) t₁ s ⟨by rw [htkk]; exact hks.le, hst.le⟩ R hR
    exact (TowerEstimates.TowerData.xiN_transport T' (k + 1) (by omega) s R'
        hR' (hwfc s ⟨hks, hst⟩)).1
  · obtain ⟨-, -, hpde, -, -⟩ := hrec hk s ⟨hks.le, hst⟩
    obtain ⟨⟨R, hR, -, K, hS4, -⟩, -⟩ := hpde k hk le_rfl
    exact (TowerEstimates.TowerData.xiN_transport T' k hk s R hR hS4.wf).1

/-- During the hump after the crossing, the stirrer angle of the run moves with the rate that the
over-tilt law `lawV` gives. -/
theorem run_solvesStagePost_aux_overLaw {κ : ℝ} {Pr : Profiles}
    (Cg Cε : ℝ → ℝ)
    (T T' : Tower.TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁) (hB : T'.BaseOK)
    (hΓ : StepFactsCore T T' k βnext c t₁ Γ)
    (hrec : 1 ≤ k → ∀ s ∈ Ico (T.t k) t₁, Tower.StageRecords Cg Cε T T' k s)
    (hwfc : ∀ s ∈ Ioo (T.t k) t₁, (T'.bg (k + 1) s).WellFormed) (hms : T'.manStart (k + 1) ≤ t₁)
    (sv σv : ℝ) (hX : Crossed T' k sv) (hS : CrossSlope T' k sv σv)
    (t : ℝ) (ht : t ∈ Ioo (T'.ofSlow k sv) (min t₁ (T'.ofSlow k (sv + c.D)))) :
    HasDerivAt T'.ψ (Fψ (frameOf T k βnext Γ.box.Tera) κ Pr
      (lawV (frameOf T k βnext Γ.box.Tera)
        (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor))
        (historyOf T T' k βnext Γ.box.Tera) t) t := by
  have hmem : ∀ s ∈ Icc 0 t₁, (historyOf T T' k βnext Γ.box.Tera) s ∈
      Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ := fun s hs ↦
    hΓ.mem s hs (mem_closedBall_self hΓ.r_pos.le)
  have ht₁ : t₁ ≤ Γ.box.Tera := by linarith [hΓ.room, hΓ.r_pos]
  have htt₁ : t < t₁ := ht.2.trans_le (min_le_left _ _)
  have htD : t < T'.ofSlow k (sv + c.D) := ht.2.trans_le (min_le_right _ _)
  have hD : 0 < c.D := by
    have h1 : Tower.flatScheme.u0 ≤ c.D := c.lo
    rw [Tower.flatScheme.u0_eq] at h1; linarith
  have hϖ : 0 < T'.varpiS k := hΓ.boxOK.varpi.trans_le (hΓ.varpi hms).1
  have hrun' := hrun
  obtain ⟨_, -, -, _, htkm, -, -, -, -, _, -, -, hman, -⟩ := hrun'
  have hslow : ∀ t', T'.slow k t' = T'.varpiS k * (t' - T'.manStart (k + 1)) := fun _ ↦ rfl
  have hofs : ∀ s, T'.slow k (T'.ofSlow k s) = s := fun s ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hof0 : ∀ s, 0 ≤ s → T'.manStart (k + 1) ≤ T'.ofSlow k s := fun s hs ↦ by
    unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖ.le)
  have hslmono : StrictMono (T'.slow k) := fun a b hab ↦ by cas
  have hmt : T'.manStart (k + 1) < t := (hof0 sv hX.1.le).trans_lt ht.1
  have ht' : t ∈ Ioo (T.t k) t₁ := ⟨htkm.trans hmt, htt₁⟩
  have hsvle : T'.ofSlow k sv ≤ t₁ := ht.1.le.trans htt₁.le
  obtain ⟨-, ψref, pe, C, SD, -, hψref, hexc, hCψ⟩ := hman hms
  obtain ⟨sv', σv', hpos', hlt', heq', hslope', hpe, -⟩ := hexc
  obtain ⟨rfl, rfl⟩ := run_solvesStagePost_aux_align T' k t₁ hϖ C sv' σv' sv σv hpos' hlt' heq'
      hslope' (fun t' ht' ↦ (hCψ t' ht').1) hX hS hsvle
  obtain ⟨hCf', hCh'⟩ := hΓ.reads sv' hX hsvle t ⟨ht.1.le, htt₁.le⟩ _
      (mem_closedBall_self hΓ.r_pos.le)
  have hCf := hCf'.le
  have hCh := hCh'.le
  have hlev' := hΓ.level t ⟨ht'.1.le, htt₁.le⟩ _ (mem_closedBall_self hΓ.r_pos.le)
  have hlev := hlev'.le
  have hlev0 := (hΓ.boxOK.lev.trans hlev').ne'
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T k βnext Γ.box.Tera).tIn j = T.tIn j := fun j hj ↦ by
    change T.tIn (min j (k + 1)) = T.tIn j; rw [min_eq_left hj]
  have hmk : T.tIn k ≤ T.t k := by
    have := hΓ.frameOK.tIn_mono k (k + 1) (by omega)
    rw [hFtIn k (by omega), hFtIn (k + 1) le_rfl] at this
    exact this
  obtain ⟨-, -, -, hC⟩ := historyOf_reads T T' k βnext Γ.box.Tera t
    (by change T.t (k + 1 - 1) ≤ t; rw [Nat.add_sub_cancel]; exact ht'.1.le) (hmk.trans ht'.1.le)
  have hCpos : 0 < T'.childC k t := by rw [← hC]; exact hΓ.boxOK.C.trans hCf'
  set pd : PhaseData := phaseDataOf T' k sv' σv' c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor
  have hclamp : clampC (frameOf T k βnext Γ.box.Tera) pd ((historyOf T T' k βnext Γ.box.Tera) t) =
      T'.childC k t := by
    rw [clampC_eq _ pd _ hlev hCf hCh]; exact hC
  obtain ⟨hξ', hη'⟩ := run_solvesStagePost_aux_transports Cg Cε T T' k βnext c t₁ hrun
      hrec hwfc t ht'
  have hCdot := run_solvesStagePost_aux_Cdot T T' k βnext Γ.box.Tera c t₁ Γ.R Γ.γ Γ.c Γ.r₀ hrun
      hB hΓ.frameOK ht₁
    hΓ.tk_nonneg hΓ.cont hmem hΓ.histOK Γ.box.levFloor t ht' hlev hlev0 hξ' hη'
  set u : ℝ → ℝ := fun t' ↦ T'.varpiS k * (t' - T'.manStart (k + 1)) - sv'
  have hnear : ∀ᶠ t' in 𝓝 t, t' ∈ Ioo (T'.ofSlow k sv') (min t₁ (T'.ofSlow k (sv' + c.D))) :=
    Ioo_mem_nhds ht.1 ht.2
  have heqf : T'.ψ =ᶠ[𝓝 t] fun t' ↦ ψref t' + T'.psi0 (k + 1) *
      ReducedSystem.flatOverTiltControl (T'.psi0 (k + 1)) σv' c.D (u t') (T'.childC k t') := by
    refine hnear.mono fun t' ht'' ↦ ?_
    have hmt' : T'.manStart (k + 1) ≤ t' := (hof0 sv' hX.1.le).trans ht''.1.le
    have ht'₁ : t' ≤ t₁ := ht''.2.le.trans (min_le_left _ _)
    have hs1 : sv' < T'.slow k t' := by rw [← hofs sv']; exact hslmono ht''.1
    have hs2 : T'.slow k t' ≤ sv' + c.D := by
      rw [← hofs (sv' + c.D)]; exact (hslmono (ht''.2.trans_le (min_le_right _ _))).le
    have hs0 : 0 ≤ T'.slow k t' := hX.1.le.trans hs1.le
    obtain ⟨hC', hψ'⟩ := hCψ t' ⟨hmt', ht'₁⟩
    rw [hψ', hpe _ hs0]
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (not_le.2 hs1), ite_eq_left hs2, hC']
    rfl
  have h1 : HasDerivAt ψref (-(T'.Strue k t)) t :=
    (hψref t ⟨hmt.le, htt₁.le⟩).hasDerivAt (Icc_mem_nhds hmt htt₁)
  set P3 : ℝ × ℝ × ℝ → ℝ :=
    fun w ↦ ReducedSystem.flatOverTiltControl (T'.psi0 (k + 1)) σv' w.1 w.2.1 w.2.2
  have hΩ : IsOpen {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)
  have hw : ((c.D, u t, T'.childC k t) : ℝ × ℝ × ℝ) ∈ {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
    ⟨hD.ne', hCpos.ne'⟩
  have hfd : HasFDerivAt P3 (fderiv ℝ P3 (c.D, u t, T'.childC k t)) (c.D, u t, T'.childC k t) :=
    (((flatOverTiltControl_contDiffOn (T'.psi0 (k + 1)) σv').differentiableOn (by simp)) _
      hw).differentiableAt
      (hΩ.mem_nhds hw) |>.hasFDerivAt
  have hu' : HasDerivAt u (T'.varpiS k) t := by cas
  have hγ : HasDerivAt (fun t' ↦ ((c.D, u t', T'.childC k t') : ℝ × ℝ × ℝ))
      ((0 : ℝ), T'.varpiS k, Cdot (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) Γ.box.levFloor
        ((historyOf T T' k βnext Γ.box.Tera) t)
        (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t)) t :=
    (hasDerivAt_const t c.D).prodMk (hu'.prodMk hCdot)
  have hcomp := hfd.comp_hasDerivAt t hγ
  have h2 : HasDerivAt (fun t' ↦
      T'.psi0 (k + 1) * ReducedSystem.flatOverTiltControl (T'.psi0 (k + 1)) σv' c.D (u t')
        (T'.childC k t'))
      (T'.psi0 (k + 1) * (fderiv ℝ P3 (c.D, u t, T'.childC k t))
        ((0 : ℝ), T'.varpiS k, Cdot (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) Γ.box.levFloor
          ((historyOf T T' k βnext Γ.box.Tera) t)
          (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t)))
          t :=
    hcomp.const_mul _
  have h := (h1.add h2).congr_of_eventuallyEq heqf
  obtain ⟨hsu, hsC, -⟩ := flatOverTiltControl_deriv_slices (T'.psi0 (k + 1)) σv' (D := c.D)
      (u := u t)
    (C := T'.childC k t) hD.ne' hCpos.ne'
  have hlin : (fderiv ℝ P3 (c.D, u t, T'.childC k t))
      ((0 : ℝ), T'.varpiS k, Cdot (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) Γ.box.levFloor
        ((historyOf T T' k βnext Γ.box.Tera) t)
        (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t)) =
      T'.varpiS k * (fderiv ℝ P3 (c.D, u t, T'.childC k t)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      Cdot (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) Γ.box.levFloor
        ((historyOf T T' k βnext Γ.box.Tera) t)
        (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t) *
        (fderiv ℝ P3 (c.D, u t, T'.childC k t)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    have e :
        (((0 : ℝ), T'.varpiS k, Cdot (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) Γ.box.levFloor
          ((historyOf T T' k βnext Γ.box.Tera) t)
        (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t)) : ℝ ×
          ℝ × ℝ) =
        T'.varpiS k • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        Cdot (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) Γ.box.levFloor
          ((historyOf T T' k βnext Γ.box.Tera) t)
          (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t) •
          ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      norm_num
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hwin := run_solvesStage_aux_windowLaw T T' k βnext Γ.box.Tera c t₁ Γ.R Γ.γ Γ.c Γ.r₀ hrun
      hB hΓ.frameOK ht₁
    hΓ.tk_nonneg hΓ.cont hmem hΓ.histOK t ht'
  have hueq : pd.varpi * (t - pd.tCross) = u t := by
    change T'.varpiS k * (t - T'.ofSlow k sv') = T'.varpiS k * (t - T'.manStart (k + 1)) - sv'
    unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  refine h.congr_deriv ?_
  rw [hwin, hlin]
  change Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawW (frameOf T k βnext Γ.box.Tera))
      (historyOf T T' k βnext Γ.box.Tera) t + _ =
    lawW (frameOf T k βnext Γ.box.Tera) t ((historyOf T T' k βnext Γ.box.Tera) t)
      (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t) +
      pd.varpi * pd.psi0 *
      (dPu pd (pd.varpi * (t - pd.tCross))
        (clampC (frameOf T k βnext Γ.box.Tera) pd ((historyOf T T' k βnext Γ.box.Tera) t)) +
        dPC pd (pd.varpi * (t - pd.tCross))
          (clampC (frameOf T k βnext Γ.box.Tera) pd ((historyOf T T' k βnext Γ.box.Tera) t)) *
          Cdot (frameOf T k βnext Γ.box.Tera) pd.psi0 pd.levFloor
            ((historyOf T T' k βnext Γ.box.Tera) t)
            (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t) /
            pd.varpi)
  rw [hclamp, hueq]
  unfold dPu dPC Fψ
  change lawW (frameOf T k βnext Γ.box.Tera) t ((historyOf T T' k βnext Γ.box.Tera) t)
      (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t) + _ =
    lawW (frameOf T k βnext Γ.box.Tera) t ((historyOf T T' k βnext Γ.box.Tera) t)
      (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t) +
      T'.varpiS k * T'.psi0 (k + 1) *
      (deriv (fun u' ↦ ReducedSystem.flatOverTiltControl (T'.psi0 (k + 1)) σv'
        c.D u' (T'.childC k t)) (u t) +
        deriv (fun C' ↦ ReducedSystem.flatOverTiltControl (T'.psi0 (k + 1)) σv' c.D (u t) C')
          (T'.childC k t) *
          Cdot (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) Γ.box.levFloor
            ((historyOf T T' k βnext Γ.box.Tera) t)
            (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t) /
            T'.varpiS k)
  rw [hsu, hsC]
  field_simp
  ring

/-- After the hump, the stirrer angle of the run moves with the rate that the hold law `lawH` gives.
-/
theorem run_solvesStagePost_aux_holdLaw {κ : ℝ} {Pr : Profiles}
    (Cg Cε : ℝ → ℝ)
    (T T' : Tower.TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁) (hB : T'.BaseOK)
    (hΓ : StepFactsCore T T' k βnext c t₁ Γ)
    (hrec : 1 ≤ k → ∀ s ∈ Ico (T.t k) t₁, Tower.StageRecords Cg Cε T T' k s)
    (hwfc : ∀ s ∈ Ioo (T.t k) t₁, (T'.bg (k + 1) s).WellFormed) (hms : T'.manStart (k + 1) ≤ t₁)
    (sv σv : ℝ) (hX : Crossed T' k sv) (hS : CrossSlope T' k sv σv)
    (t : ℝ) (ht : t ∈ Ioo (T'.ofSlow k (sv + c.D)) t₁) :
    HasDerivAt T'.ψ (Fψ (frameOf T k βnext Γ.box.Tera) κ Pr
      (lawH (frameOf T k βnext Γ.box.Tera)
        (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor))
        (historyOf T T' k βnext Γ.box.Tera) t) t := by
  have hmem : ∀ s ∈ Icc 0 t₁, (historyOf T T' k βnext Γ.box.Tera) s ∈
      Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ := fun s hs ↦
    hΓ.mem s hs (mem_closedBall_self hΓ.r_pos.le)
  have ht₁ : t₁ ≤ Γ.box.Tera := by linarith [hΓ.room, hΓ.r_pos]
  have hD : 0 < c.D := by
    have h1 : Tower.flatScheme.u0 ≤ c.D := c.lo
    rw [Tower.flatScheme.u0_eq] at h1; linarith
  have hϖ : 0 < T'.varpiS k := hΓ.boxOK.varpi.trans_le (hΓ.varpi hms).1
  have hψ₀ : 0 < T'.psi0 (k + 1) := hΓ.boxOK.psi.trans_le (hΓ.psi0 hms).1
  have hrun' := hrun
  obtain ⟨_, -, -, _, htkm, -, -, -, -, _, -, -, hman, -⟩ := hrun'
  have hslow : ∀ t', T'.slow k t' = T'.varpiS k * (t' - T'.manStart (k + 1)) := fun _ ↦ rfl
  have hofs : ∀ s, T'.slow k (T'.ofSlow k s) = s := fun s ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hof0 : ∀ s, 0 ≤ s → T'.manStart (k + 1) ≤ T'.ofSlow k s := fun s hs ↦ by
    unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖ.le)
  have hofmono : Monotone (T'.ofSlow k) := fun a b hab ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖ.le]
  have hslmono : StrictMono (T'.slow k) := fun a b hab ↦ by cas
  have hmt : T'.manStart (k + 1) < t := (hof0 _ (by linarith [hX.1])).trans_lt ht.1
  have ht' : t ∈ Ioo (T.t k) t₁ := ⟨htkm.trans hmt, ht.2⟩
  have hsvle : T'.ofSlow k sv ≤ t₁ :=
    ((hofmono (by linarith : sv ≤ sv + c.D)).trans ht.1.le).trans ht.2.le
  obtain ⟨-, ψref, pe, C, SD, -, hψref, hexc, hCψ⟩ := hman hms
  obtain ⟨sv', σv', hpos', hlt', heq', hslope', hpe, -⟩ := hexc
  obtain ⟨rfl, rfl⟩ := run_solvesStagePost_aux_align T' k t₁ hϖ C sv' σv' sv σv hpos'
      hlt' heq' hslope'
    (fun t' ht' ↦ (hCψ t' ht').1) hX hS hsvle
  obtain ⟨hCf', hCh'⟩ :=
    hΓ.reads sv' hX hsvle t ⟨(hofmono (by linarith : sv' ≤ sv' + c.D)).trans ht.1.le, ht.2.le⟩ _
    (mem_closedBall_self hΓ.r_pos.le)
  have hCf := hCf'.le
  have hCh := hCh'.le
  have hlev' := hΓ.level t ⟨ht'.1.le, ht.2.le⟩ _ (mem_closedBall_self hΓ.r_pos.le)
  have hlev := hlev'.le
  have hlev0 := (hΓ.boxOK.lev.trans hlev').ne'
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T k βnext Γ.box.Tera).tIn j = T.tIn j := fun j hj ↦ by
    change T.tIn (min j (k + 1)) = T.tIn j; rw [min_eq_left hj]
  have hmk : T.tIn k ≤ T.t k := by
    have := hΓ.frameOK.tIn_mono k (k + 1) (by omega)
    rw [hFtIn k (by omega), hFtIn (k + 1) le_rfl] at this
    exact this
  obtain ⟨-, -, -, hC⟩ := historyOf_reads T T' k βnext Γ.box.Tera t
    (by change T.t (k + 1 - 1) ≤ t; rw [Nat.add_sub_cancel]; exact ht'.1.le) (hmk.trans ht'.1.le)
  have hCpos : 0 < T'.childC k t := by rw [← hC]; exact hΓ.boxOK.C.trans hCf'
  set pd : PhaseData := phaseDataOf T' k sv' σv' c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor
  have hclamp : clampC (frameOf T k βnext Γ.box.Tera) pd ((historyOf T T' k βnext Γ.box.Tera) t) =
      T'.childC k t := by
    rw [clampC_eq _ pd _ hlev hCf hCh]; exact hC
  obtain ⟨hξ', hη'⟩ := run_solvesStagePost_aux_transports Cg Cε T T' k βnext c t₁ hrun
      hrec hwfc t ht'
  have hCdot := run_solvesStagePost_aux_Cdot T T' k βnext Γ.box.Tera c t₁ Γ.R Γ.γ Γ.c Γ.r₀ hrun
      hB hΓ.frameOK ht₁
    hΓ.tk_nonneg hΓ.cont hmem hΓ.histOK Γ.box.levFloor t ht' hlev hlev0 hξ' hη'
  have hnear : ∀ᶠ t' in 𝓝 t, t' ∈ Ioo (T'.ofSlow k (sv' + c.D)) t₁ := Ioo_mem_nhds ht.1 ht.2
  have heqf : T'.ψ =ᶠ[𝓝 t] fun t' ↦
      ψref t' + T'.psi0 (k + 1) * holdControl (T'.psi0 (k + 1)) (T'.childC k t') := by
    refine hnear.mono fun t' ht'' ↦ ?_
    have hmt' : T'.manStart (k + 1) ≤ t' := (hof0 _ (by linarith [hX.1])).trans ht''.1.le
    have hs1 : sv' + c.D < T'.slow k t' := by rw [← hofs (sv' + c.D)]; exact hslmono ht''.1
    have hs0 : 0 ≤ T'.slow k t' := by linarith [hX.1]
    obtain ⟨hC', hψ'⟩ := hCψ t' ⟨hmt', ht''.2.le⟩
    rw [hψ', hpe _ hs0]
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (by linarith), ite_eq_right (not_le.2 hs1), hC']
  have h1 : HasDerivAt ψref (-(T'.Strue k t)) t :=
    (hψref t ⟨hmt.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds hmt ht.2)
  have hΩ : IsOpen {w : ℝ × ℝ | w.1 ≠ 0 ∧ w.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const)
  have hw : ((T'.psi0 (k + 1), T'.childC k t) : ℝ × ℝ) ∈ {w : ℝ × ℝ | w.1 ≠ 0 ∧ w.2 ≠ 0} :=
    ⟨hψ₀.ne', hCpos.ne'⟩
  have hd2 : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ holdControl w.1 w.2)
      (T'.psi0 (k + 1), T'.childC k t) :=
    ((holdControl_contDiffOn2.differentiableOn (by simp)) _ hw).differentiableAt (hΩ.mem_nhds hw)
  have hd1 : DifferentiableAt ℝ (fun C' ↦ holdControl (T'.psi0 (k + 1)) C') (T'.childC k t) :=
    hd2.comp (T'.childC k t) ((differentiableAt_const _).prodMk differentiableAt_id)
  have hg := hd1.hasDerivAt.comp t hCdot
  have h2 := hg.const_mul (T'.psi0 (k + 1))
  have h := (h1.add h2).congr_of_eventuallyEq heqf
  have hwin := run_solvesStage_aux_windowLaw T T' k βnext Γ.box.Tera c t₁ Γ.R Γ.γ Γ.c Γ.r₀ hrun
      hB hΓ.frameOK ht₁
    hΓ.tk_nonneg hΓ.cont hmem hΓ.histOK t ht'
  refine h.congr_deriv ?_
  rw [hwin]
  change Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawW (frameOf T k βnext Γ.box.Tera))
      (historyOf T T' k βnext Γ.box.Tera) t + _ =
    lawW (frameOf T k βnext Γ.box.Tera) t ((historyOf T T' k βnext Γ.box.Tera) t)
      (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t) +
      pd.psi0 * dHold pd (clampC (frameOf T k βnext Γ.box.Tera) pd
        ((historyOf T T' k βnext Γ.box.Tera) t)) *
        Cdot (frameOf T k βnext Γ.box.Tera) pd.psi0 pd.levFloor
          ((historyOf T T' k βnext Γ.box.Tera) t)
          (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t)
  rw [hclamp]
  unfold dHold Fψ
  change lawW (frameOf T k βnext Γ.box.Tera) t ((historyOf T T' k βnext Γ.box.Tera) t)
      (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t) + _ =
    lawW (frameOf T k βnext Γ.box.Tera) t ((historyOf T T' k βnext Γ.box.Tera) t)
      (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t) +
      T'.psi0 (k + 1) *
      deriv (fun C' ↦ holdControl (T'.psi0 (k + 1)) C') (T'.childC k t) *
        Cdot (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) Γ.box.levFloor
          ((historyOf T T' k βnext Γ.box.Tera) t)
          (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t)
  ring

/-- The history of a partial run of stage `k` satisfies `SolvesStagePost`. After the crossing it
solves the tower equation with the over-tilt law and then the hold law. The extra hypotheses are the
stage records of the earlier layers and well-formed backgrounds for layer `k + 1`. -/
theorem run_solvesStagePost {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T T' : Tower.TowerData κ Pr)
    (k : ℕ) (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ) (Γ : StepConsts k)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁) (hB : T'.BaseOK)
    (hΓ : StepFactsCore T T' k βnext c t₁ Γ)
    (hrec : 1 ≤ k → ∀ s ∈ Ico (T.t k) t₁, Tower.StageRecords Cg Cε T T' k s)
    (hwfc : ∀ s ∈ Ioo (T.t k) t₁, (T'.bg (k + 1) s).WellFormed) :
      SolvesStagePost T T' k βnext c t₁ Γ := by
  have hmem : ∀ s ∈ Icc 0 t₁, historyOf T T' k βnext Γ.box.Tera s ∈
      Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ := fun s hs ↦
    hΓ.mem s hs (mem_closedBall_self hΓ.r_pos.le)
  have ht₁ : t₁ ≤ Γ.box.Tera := by linarith [hΓ.room, hΓ.r_pos]
  have hψc : ContinuousOn T'.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.1.continuousOn
  have htkm : T.t k < T'.manStart (k + 1) := hrun.2.2.2.2.1
  refine ⟨fun sv σv hms hX hS t ht ↦ ?_, fun sv σv hms hX hS t ht ↦ ?_⟩
  · have hψ := run_solvesStagePost_aux_overLaw Cg Cε T T' k βnext c t₁ Γ hrun hB hΓ hrec hwfc hms
        sv σv hX hS t ht
    have hϖ : 0 < T'.varpiS k := hΓ.boxOK.varpi.trans_le (hΓ.varpi hms).1
    have hmt : T'.manStart (k + 1) < t := by
      refine lt_of_le_of_lt ?_ ht.1
      unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hX.1.le hϖ.le)
    have ht' : t ∈ Ioo (T.t k) t₁ := ⟨htkm.trans hmt, ht.2.trans_le (min_le_left _ _)⟩
    exact run_solvesStage_aux_ode T T' k βnext Γ.box.Tera c t₁ Γ.R Γ.γ Γ.c Γ.r₀ hrun hB
        hΓ.frameOK ht₁ hΓ.tk_nonneg
      hΓ.cont hmem hΓ.histOK hψc _ t ht' hψ
  · have hψ := run_solvesStagePost_aux_holdLaw Cg Cε T T' k βnext c t₁ Γ hrun hB hΓ hrec hwfc hms
        sv σv hX hS t ht
    have hϖ : 0 < T'.varpiS k := hΓ.boxOK.varpi.trans_le (hΓ.varpi hms).1
    have hD : 0 < c.D := by
      have h1 : Tower.flatScheme.u0 ≤ c.D := c.lo
      rw [Tower.flatScheme.u0_eq] at h1; linarith
    have hmt : T'.manStart (k + 1) < t := by
      refine lt_of_le_of_lt ?_ ht.1
      unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right
          (div_nonneg (by linarith [hX.1]) hϖ.le)
    have ht' : t ∈ Ioo (T.t k) t₁ := ⟨htkm.trans hmt, ht.2⟩
    exact run_solvesStage_aux_ode T T' k βnext Γ.box.Tera c t₁ Γ.R Γ.γ Γ.c Γ.r₀ hrun hB
        hΓ.frameOK ht₁ hΓ.tk_nonneg
      hΓ.cont hmem hΓ.histOK hψc _ t ht' hψ

/-- Stability for Volterra equations known on the open interval. If `f₁` and `f₂` share their
history before `t₀`, solve `f' = G₁(t, f)` and `f' = G₂(t, f)` on `(t₀, T)`, `G₁` is `L`-Lipschitz
in the history and `‖G₁ - G₂‖ ≤ ε` along `f₂`, then `‖f₁ t - f₂ t‖ ≤ ε (t - t₀) e^{L (t - t₀)}` on
`[t₀, T]`. -/
theorem volterra_dist_le_of_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G₁ G₂ : ℝ → (ℝ → E) → E}
    {a t₀ T : ℝ} {h : ℝ → E} {S : Set E} {L ε : ℝ} (ha : a ≤ t₀) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hlip : ∀ f g : ℝ → E, Kit.VolterraAdm a t₀ T h S f → Kit.VolterraAdm a t₀ T h S g →
      ∀ t ∈ Icc t₀ T, ∀ C : ℝ, (∀ s ∈ Icc t₀ t, ‖f s - g s‖ ≤ C) → ‖G₁ t f - G₁ t g‖ ≤ L * C)
    {f₁ f₂ : ℝ → E} (hf₁ : Kit.VolterraAdm a t₀ T h S f₁) (hf₂ : Kit.VolterraAdm a t₀ T h S f₂)
    (hclose : ∀ t ∈ Icc t₀ T, ‖G₁ t f₂ - G₂ t f₂‖ ≤ ε)
    (hf₁' : ∀ t ∈ Ioo t₀ T, HasDerivAt f₁ (G₁ t f₁) t)
    (hf₂' : ∀ t ∈ Ioo t₀ T, HasDerivAt f₂ (G₂ t f₂) t) :
    ∀ t ∈ Icc t₀ T, ‖f₁ t - f₂ t‖ ≤ ε * (t - t₀) * Real.exp (L * (t - t₀)) := by
  rcases le_or_gt t₀ T with hT | hT
  swap
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hT)
  set φ : ℝ → E := fun t ↦ f₁ t - f₂ t with hφ
  have hφ0 : φ t₀ = 0 := by
    simp only [hφ, hf₁.hist t₀ ⟨ha, le_rfl⟩, hf₂.hist t₀ ⟨ha, le_rfl⟩, sub_self]
  have hφc : ContinuousOn φ (Icc t₀ T) :=
    (hf₁.cont.mono (Icc_subset_Icc_left ha)).sub (hf₂.cont.mono (Icc_subset_Icc_left ha))
  have hφ' : ∀ t ∈ Ioo t₀ T, HasDerivWithinAt φ (G₁ t f₁ - G₂ t f₂) (Icc t₀ T) t :=
    fun t ht ↦ ((hf₁' t ht).sub (hf₂' t ht)).hasDerivWithinAt
  have dbound : ∀ w ∈ Icc t₀ T, ∀ C, (∀ y ∈ Icc t₀ w, ‖φ y‖ ≤ C) → ‖G₁ w f₁ - G₂ w f₂‖ ≤
      L * C + ε := by
    intro w hw C hC
    calc ‖G₁ w f₁ - G₂ w f₂‖ = ‖(G₁ w f₁ - G₁ w f₂) + (G₁ w f₂ - G₂ w f₂)‖ := by congr 1; abel
      _ ≤ ‖G₁ w f₁ - G₁ w f₂‖ + ‖G₁ w f₂ - G₂ w f₂‖ := norm_add_le _ _
      _ ≤ L * C + ε := add_le_add (hlip f₁ f₂ hf₁ hf₂ w hw C hC) (hclose w hw)
  have main : ∀ η > 0, ∀ t ∈ Icc t₀ T, ‖φ t‖ ≤
      ((ε + η) * (t - t₀) + η) * Real.exp (L * (t - t₀)) := by
    intro η hη
    have hBderiv : ∀ x, HasDerivAt (fun x ↦ ((ε + η) * x + η) * Real.exp (L * x))
        ((ε + η) * Real.exp (L * x) + L * (((ε + η) * x + η) * Real.exp (L * x))) x := by
      intro x
      have h1 : HasDerivAt (fun x ↦ (ε + η) * x + η) (ε + η) x := by cas
      have h2 : HasDerivAt (fun x ↦ Real.exp (L * x)) (Real.exp (L * x) * L) x := by cas
      have h3 : HasDerivAt (fun x ↦ ((ε + η) * x + η) * Real.exp (L * x))
          ((ε + η) * Real.exp (L * x) + ((ε + η) * x + η) * (Real.exp (L * x) * L)) x := h1.mul h2
      exact h3.congr_deriv (by ring)
    have hBnn : ∀ x, 0 ≤ x → 0 ≤ ((ε + η) * x + η) * Real.exp (L * x) := fun x hx ↦ by positivity
    have hBmono : ∀ x y, 0 ≤ x → x ≤ y →
        ((ε + η) * x + η) * Real.exp (L * x) ≤ ((ε + η) * y + η) * Real.exp (L * y) := by
      intro x y hx hxy
      have h1 : (ε + η) * x + η ≤ (ε + η) * y + η := by nlinarith
      have h2 : Real.exp (L * x) ≤ Real.exp (L * y) := Real.exp_le_exp.2 (by nlinarith)
      have hy : 0 ≤ y := hx.trans hxy
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    have hBη : ∀ x, 0 ≤ x → η ≤ ((ε + η) * x + η) * Real.exp (L * x) := fun x hx ↦ by
      have h3 : 1 ≤ Real.exp (L * x) := Real.one_le_exp (mul_nonneg hL hx)
      nlinarith [mul_nonneg (add_nonneg hε hη.le) hx]
    obtain ⟨κ₀, hκ₀, hκ₀φ⟩ := Metric.continuousWithinAt_iff.1 (hφc t₀ ⟨le_rfl, hT⟩) η hη
    set t₁ : ℝ := min T (t₀ + κ₀ / 2)
    have ht₀₁ : t₀ ≤ t₁ := le_min hT (by linarith)
    have ht₁T : t₁ ≤ T := min_le_left _ _
    have hinit : ∀ y ∈ Icc t₀ t₁, ‖φ y‖ ≤ η := by
      intro y hy
      have hyT : y ∈ Icc t₀ T := ⟨hy.1, hy.2.trans ht₁T⟩
      have hd : dist y t₀ < κ₀ := by
        rw [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hy.1)]
        have : y ≤ t₀ + κ₀ / 2 := hy.2.trans (min_le_right _ _)
        linarith
      have := hκ₀φ hyT hd
      rw [hφ0, dist_zero_right] at this
      exact this.le
    rcases eq_or_lt_of_le hT with hTeq | hTlt
    · intro t ht
      have : t = t₀ := le_antisymm (hTeq ▸ ht.2) ht.1
      rw [this, hφ0, norm_zero]; exact hBnn _ (by simp)
    have ht₀₁' : t₀ < t₁ := lt_min hTlt (by linarith)
    set A : Set ℝ := {x | ‖φ x‖ ≤ ((ε + η) * (x - t₀) + η) * Real.exp (L * (x - t₀))} with hA
    have hAcl : IsClosed (A ∩ Icc t₁ T) := by
      have hc : ContinuousOn (fun x ↦ ‖φ x‖ - ((ε + η) * (x - t₀) + η) * Real.exp (L * (x - t₀)))
          (Icc t₁ T) := by
        apply (hφc.mono (Icc_subset_Icc_left ht₀₁)).norm.sub
        exact Continuous.continuousOn (by fun_prop)
      have : A ∩ Icc t₁ T = Icc t₁ T ∩
          (fun x ↦ ‖φ x‖ - ((ε + η) * (x - t₀) + η) * Real.exp (L * (x - t₀))) ⁻¹' Iic 0 := by
        ext x
        simp only [hA, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, sub_nonpos]
        tauto
      rw [this]
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have ht₁A : t₁ ∈ A := (hinit t₁ ⟨ht₀₁, le_rfl⟩).trans (hBη _ (sub_nonneg.2 ht₀₁))
    have key : Icc t₁ T ⊆ A := by
      apply hAcl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ht₁A
      intro x hx hAx
      have hγpos : 0 < η / (L + 1) := by positivity
      have hLγ : L * (η / (L + 1)) ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      have hxT : x ∈ Icc t₀ T := ⟨ht₀₁.trans hx.1, hx.2.le⟩
      obtain ⟨κ, hκ, hκφ⟩ := Metric.continuousWithinAt_iff.1 (hφc x hxT) _ hγpos
      have hxx₁ : x < min T (x + κ / 2) := lt_min hx.2 (by linarith)
      have hx₁T : min T (x + κ / 2) ≤ T := min_le_left _ _
      have hnear : ∀ y ∈ Icc x (min T (x + κ / 2)),
          ‖φ y‖ ≤ ((ε + η) * (x - t₀) + η) * Real.exp (L * (x - t₀)) + η / (L + 1) := by
        intro y hy
        have hyT : y ∈ Icc t₀ T := ⟨hxT.1.trans hy.1, hy.2.trans hx₁T⟩
        have hd : dist y x < κ := by
          rw [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hy.1)]
          have : y ≤ x + κ / 2 := hy.2.trans (min_le_right _ _)
          linarith
        have := hκφ hyT hd
        rw [dist_eq_norm] at this
        calc ‖φ y‖ = ‖φ x + (φ y - φ x)‖ := by congr 1; abel
          _ ≤ ‖φ x‖ + ‖φ y - φ x‖ := norm_add_le _ _
          _ ≤ _ := add_le_add (hAx ⟨hx.1, le_rfl⟩) this.le
      have claim : ∀ w ∈ Icc x (min T (x + κ / 2)),
          ‖φ w‖ ≤ ((ε + η) * (w - t₀) + η) * Real.exp (L * (w - t₀)) := by
        intro w hw
        refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f' := fun w ↦ G₁ w f₁ - G₂ w f₂)
          (B := fun w ↦ ((ε + η) * (w - t₀) + η) * Real.exp (L * (w - t₀)))
          (B' := fun w ↦ (ε + η) * Real.exp (L * (w - t₀)) +
            L * (((ε + η) * (w - t₀) + η) * Real.exp (L * (w - t₀))))
          (hφc.mono (Icc_subset_Icc hxT.1 hx₁T)) (fun w hw ↦ ?_) (hAx ⟨hx.1, le_rfl⟩) (fun w ↦ ?_)
          (fun w hw ↦ ?_) hw
        · have hwO : w ∈ Ioo t₀ T := ⟨ht₀₁'.trans_le (hx.1.trans hw.1), hw.2.trans_le hx₁T⟩
          exact (hφ' w hwO).mono_of_mem_nhdsWithin
            (mem_of_superset (Icc_mem_nhdsGE hwO.2) (Icc_subset_Icc_left hwO.1.le))
        · have := (hBderiv (w - t₀)).comp w ((hasDerivAt_id w).sub_const t₀)
          simpa [Function.comp_def] using this
        · have hwT : w ∈ Icc t₀ T := ⟨hxT.1.trans hw.1, hw.2.le.trans hx₁T⟩
          have hC : ∀ y ∈ Icc t₀ w,
              ‖φ y‖ ≤ ((ε + η) * (w - t₀) + η) * Real.exp (L * (w - t₀)) + η / (L + 1) := by
            intro y hy
            rcases le_or_gt y t₁ with hy₁ | hy₁
            · calc ‖φ y‖ ≤ η := hinit y ⟨hy.1, hy₁⟩
                _ ≤ ((ε + η) * (w - t₀) + η) * Real.exp (L * (w - t₀)) := hBη _ (sub_nonneg.2 hwT.1)
                _ ≤ _ := le_add_of_nonneg_right hγpos.le
            rcases le_or_gt y x with hyx | hyx
            · calc ‖φ y‖ ≤ ((ε + η) * (y - t₀) + η) * Real.exp (L * (y - t₀)) := hAx ⟨hy₁.le, hyx⟩
                _ ≤ ((ε + η) * (w - t₀) + η) * Real.exp (L * (w - t₀)) :=
                  hBmono _ _ (sub_nonneg.2 hy.1) (sub_le_sub_right hy.2 _)
                _ ≤ _ := le_add_of_nonneg_right hγpos.le
            · calc ‖φ y‖ ≤ ((ε + η) * (x - t₀) + η) * Real.exp (L * (x - t₀)) + η / (L + 1) :=
                  hnear y ⟨hyx.le, hy.2.trans hw.2.le⟩
                _ ≤ _ := by
                  have := hBmono _ _ (sub_nonneg.2 hxT.1) (sub_le_sub_right hw.1 t₀)
                  linarith
          have h1 := dbound w hwT _ hC
          have h3 : 1 ≤ Real.exp (L * (w - t₀)) :=
            Real.one_le_exp (mul_nonneg hL (sub_nonneg.2 hwT.1))
          have h2 : ε + η ≤ (ε + η) * Real.exp (L * (w - t₀)) := by nlinarith
          change ‖G₁ w f₁ - G₂ w f₂‖ ≤ (ε + η) * Real.exp (L * (w - t₀)) +
            L * (((ε + η) * (w - t₀) + η) * Real.exp (L * (w - t₀)))
          nlinarith [h1, h2, hLγ, hBnn (w - t₀) (sub_nonneg.2 hwT.1)]
      apply mem_of_superset (Ioo_mem_nhdsGT hxx₁)
      intro z hz
      exact claim z ⟨hz.1.le, hz.2.le⟩
    intro t ht
    rcases le_or_gt t t₁ with htt | htt
    · exact (hinit t ⟨ht.1, htt⟩).trans (hBη _ (sub_nonneg.2 ht.1))
    · exact key ⟨htt.le, ht.2⟩
  intro t ht
  have hcont : Continuous fun η : ℝ ↦ ((ε + η) * (t - t₀) + η) * Real.exp (L * (t - t₀)) := by
    fun_prop
  have hlim : Tendsto (fun η : ℝ ↦ ((ε + η) * (t - t₀) + η) * Real.exp (L * (t - t₀))) (𝓝[>] 0)
      (𝓝 (ε * (t - t₀) * Real.exp (L * (t - t₀)))) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun η hη ↦ main η hη t ht)

/-- Uniqueness for Volterra equations known on the open interval. Two admissible paths with the same
history that solve `f' = G(t, f)` on `(t₀, T)`, for a field `G` that is Lipschitz in the history,
are equal on `[a, T]`. -/
theorem volterra_unique_of_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Gv : ℝ → (ℝ → E) → E}
    {a t₀ T : ℝ} {h : ℝ → E} {S : Set E} {L : ℝ} (ha : a ≤ t₀)
    (hlip : ∀ f g : ℝ → E, Kit.VolterraAdm a t₀ T h S f → Kit.VolterraAdm a t₀ T h S g →
      ∀ t ∈ Icc t₀ T, ∀ C : ℝ, (∀ s ∈ Icc t₀ t, ‖f s - g s‖ ≤ C) → ‖Gv t f - Gv t g‖ ≤ L * C)
    {f g : ℝ → E} (hf : Kit.VolterraAdm a t₀ T h S f) (hg : Kit.VolterraAdm a t₀ T h S g)
    (hf' : ∀ t ∈ Ioo t₀ T, HasDerivAt f (Gv t f) t)
    (hg' : ∀ t ∈ Ioo t₀ T, HasDerivAt g (Gv t g) t) :
    ∀ t ∈ Icc a T, f t = g t := by
  intro t ht
  rcases le_or_gt t t₀ with htt | htt
  · rw [hf.hist t ⟨ht.1, htt⟩, hg.hist t ⟨ht.1, htt⟩]
  have hlip' : ∀ f g : ℝ → E, Kit.VolterraAdm a t₀ T h S f → Kit.VolterraAdm a t₀ T h S g →
      ∀ t ∈ Icc t₀ T, ∀ C : ℝ, (∀ s ∈ Icc t₀ t, ‖f s - g s‖ ≤ C) → ‖Gv t f - Gv t g‖ ≤
        max L 0 * C := by
    intro f g hf hg t ht C hC
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ ⟨le_rfl, ht.1⟩)
    exact (hlip f g hf hg t ht C hC).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hC0)
  have := volterra_dist_le_of_Ioo (G₂ := Gv) ha (le_max_right L 0) le_rfl hlip' hf hg
    (fun t _ ↦ by simp) hf' hg' t ⟨htt.le, ht.2⟩
  simpa [sub_eq_zero] using this

/-- Velocity jets are linear: the jet of `a V + U` is `a` times the jet of `V` plus the jet of `U`.
-/
private theorem G_sub_le_of_laws_aux_jets {V U : R2 → R2}
    (hV : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ V x q))
    (hU : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ U x q)) (a : ℝ) (m : Fin 2) (p q : ℕ) :
    Analysis.vjet (fun x ↦ a • V x + U x) m p q = a * Analysis.vjet V m p q +
      Analysis.vjet U m p q := by
  change iteratedPartialDeriv _ (fun x ↦ (a • V x + U x) m) 0 =
    a * iteratedPartialDeriv _ (fun x ↦ V x m) 0 + iteratedPartialDeriv _ (fun x ↦ U x m) 0
  have e1 : (fun x ↦ (a • V x + U x) m) = fun x ↦ a * V x m + U x m := by rfl
  rw [e1, Analysis.iterPartial_add (n := (List.replicate p 0 ++ List.replicate q 1).length)
    ((contDiff_const.mul (hV m)).of_le (by exact_mod_cast le_top))
      ((hU m).of_le (by exact_mod_cast le_top)) _
    (by simp), Analysis.iterPartial_const_mul]

/-- The rotation field `perpGrad Pr.H` is smooth, and each of its velocity jets is bounded by the
norm of its derivative at the origin. -/
private theorem G_sub_le_of_laws_aux_V {Pr : Profiles} :
    (∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ perpGrad Pr.H x q)) ∧
    ∀ (m : Fin 2) (p q : ℕ), |Analysis.vjet (perpGrad Pr.H) m p q| ≤
      ‖fderiv ℝ (perpGrad Pr.H) 0‖ := by
  have hVc : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ perpGrad Pr.H x q) := by
    intro q
    fin_cases q
    · rw [show (fun x ↦ perpGrad Pr.H x ((fun i ↦ i) ⟨0, by norm_num⟩)) =
          fun x ↦ (-1 : ℝ) * ∂[1] Pr.H x from funext fun x ↦ tower_layers_lip_aux_perp0 _ x]
      exact contDiff_const.mul (contDiff_top_iteratedPartialDeriv Pr.hH.smooth [1])
    · rw [show (fun x ↦ perpGrad Pr.H x ((fun i ↦ i) ⟨1, by norm_num⟩)) =
          fun x ↦ ∂[0] Pr.H x from funext fun x ↦ tower_layers_lip_aux_perp1 _ x]
      exact contDiff_top_iteratedPartialDeriv Pr.hH.smooth [0]
  have hVd : DifferentiableAt ℝ (perpGrad Pr.H) 0 :=
    ((contDiff_euclidean.2 hVc).differentiable (by simp)).differentiableAt
  refine ⟨hVc, fun m p q ↦ ?_⟩
  by_cases hpq : p + q = 1
  · have key : ∀ j : Fin 2, iteratedPartialDeriv [j] (fun x ↦ perpGrad Pr.H x m) 0 =
        fderiv ℝ (perpGrad Pr.H) 0 (e j) m := by
      intro j
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp (0 : R2) hVd.hasFDerivAt).fderiv
      change fderiv ℝ (fun x ↦ perpGrad Pr.H x m) 0 (e j) = _
      have e1 : (fun x ↦ perpGrad Pr.H x m) = (EuclideanSpace.proj m) ∘ perpGrad Pr.H := rfl
      rw [e1, hc]; rfl
    have hb : ∀ j : Fin 2, |fderiv ℝ (perpGrad Pr.H) 0 (e j) m| ≤ ‖fderiv ℝ (perpGrad Pr.H) 0‖ :=
      fun j ↦ by
      have h1 : |fderiv ℝ (perpGrad Pr.H) 0 (e j) m| ≤ ‖fderiv ℝ (perpGrad Pr.H) 0 (e j)‖ := by
        have := PiLp.norm_apply_le (fderiv ℝ (perpGrad Pr.H) 0 (e j)) m; simpa using this
      refine h1.trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      rw [show ‖(e j : R2)‖ = 1 by simp [e], mul_one]
    rcases (show (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change |iteratedPartialDeriv [0] (fun x ↦ perpGrad Pr.H x m) 0| ≤ _
      rw [key]; exact hb 0
    · change |iteratedPartialDeriv [1] (fun x ↦ perpGrad Pr.H x m) 0| ≤ _
      rw [key]; exact hb 1
  · have h0 := (steeringProfile_core_jets Pr).2.2.1 m p q hpq
    change |Analysis.mixedPartial p q (fun x ↦ perpGrad Pr.H x m) 0| ≤ _
    rw [h0, abs_zero]; exact norm_nonneg _

/-- The tower field depends on the steering law only through the stirrer rate. There is a constant
`CG` with `‖G φ₁ t Z - G φ₂ t Z‖ ≤ CG |Fψ φ₁ Z t - Fψ φ₂ Z t|` for every admissible path `Z` and all
steering laws `φ₁` and `φ₂`. -/
theorem G_sub_le_of_laws {κ : ℝ} {Pr : Profiles} (F : Frame)
    (Tera R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ) (hF : FrameOK F κ Tera R γ c r₀) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ (t₀ T' : ℝ) (h Z : ℝ → E F), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ Tera →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) → HistOK F κ Pr h t₀ R →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      ∀ (φ₁ φ₂ : SteeringLaw F), ∀ t ∈ Icc t₀ T',
        ‖G F κ Pr φ₁ t Z - G F κ Pr φ₂ t Z‖ ≤ CG * |Fψ F κ Pr φ₁ Z t - Fψ F κ Pr φ₂ Z t| := by
  obtain ⟨Rb, _, hreg⟩ := tower_layers_reg F κ Pr Tera R γ c r₀ hF
  obtain ⟨hVc, hjetV⟩ := G_sub_le_of_laws_aux_V (Pr := Pr)
  have hVd : DifferentiableAt ℝ (perpGrad Pr.H) 0 :=
    ((contDiff_euclidean.2 hVc).differentiable (by simp)).differentiableAt
  set nV : ℝ := ‖fderiv ℝ (perpGrad Pr.H) 0‖
  have hnV0 : 0 ≤ nV := norm_nonneg _
  choose Ct hCt0 hCt using fun i : Fin (F.k + 1) ↦
      truncField_sub_le (F.P (i.val + 1)).M (F.P (i.val + 1)).M
  have hR0 : 0 ≤ R := hF.R_nonneg
  set CG : ℝ := max 1 (nV * γ) + ∑ i, Ct i * R * nV
  have hsum0 : 0 ≤ ∑ i, Ct i * R * nV := Finset.sum_nonneg fun i _ ↦ by
    have := hCt0 i; positivity
  have hCG1 : 1 ≤ CG := (le_max_left _ _).trans (le_add_of_nonneg_right hsum0)
  have hCGγ : nV * γ ≤ CG := (le_max_right _ _).trans (le_add_of_nonneg_right hsum0)
  have hCGi : ∀ i, Ct i * R * nV ≤ CG := fun i ↦
    (Finset.single_le_sum (f := fun i ↦ Ct i * R * nV) (fun j _ ↦ by have := hCt0 j; positivity)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (le_trans zero_le_one (le_max_left _ _)))
  refine ⟨CG, zero_le_one.trans hCG1, fun t₀ T' h Z h0 h1 h2 hh hhR hH hadm φ₁ φ₂ t ht ↦ ?_⟩
  obtain ⟨-, hjets, -, hslices, -, -⟩ := hreg t₀ T' h Z h0 h1 h2 hh hhR hH hadm
  set a₁ : ℝ := Fψ F κ Pr φ₁ Z t
  set a₂ : ℝ := Fψ F κ Pr φ₂ Z t
  set d : ℝ := |a₁ - a₂|
  have hd0 : 0 ≤ d := abs_nonneg _
  have hz : |(Z t).1| ≤ R ∧ |(Z t).2.1| ≤ R ∧ ∀ i : Fin (F.k + 1),
        ‖((Z t).2.2 i).1‖ ≤ R ∧ IsUnit ((Z t).2.2 i).2.1 ∧ ‖((Z t).2.2 i).2.1‖ ≤ γ ∧
        ‖Ring.inverse ((Z t).2.2 i).2.1‖ ≤ γ ∧
        IsUnit ((Z t).2.2 i).2.2 ∧ ‖((Z t).2.2 i).2.2‖ ≤ R ∧ ‖Ring.inverse ((Z t).2.2 i).2.2‖ ≤ R ∧
        (i.val + 1 ≤ F.k → ∀ x ∈ ball (0 : R2) (r₀ i), c ≤
          gradSq (Analysis.Poly.eval ((Z t).2.2 i).1) x) ∧
        c ≤ ‖Analysis.Poly.linVec ((Z t).2.2 i).1‖ ∧
        ‖((Z t).2.2 i).2.1‖ ≤ γL F r₀ i ∧ ‖Ring.inverse ((Z t).2.2 i).2.1‖ ≤
          γL F r₀ i := hadm.mem t ht
  have hlayer : ∀ i : Fin (F.k + 1), ‖(G F κ Pr φ₁ t Z).2.2 i -
      (G F κ Pr φ₂ t Z).2.2 i‖ ≤ CG * d := by
    intro i
    have htI : t ∈ Icc (F.tIn (i.val + 1)) T' :=
      ⟨(hH.tIn_le (i.val + 1) (by omega)).trans ht.1, ht.2⟩
    obtain ⟨-, hUq, -⟩ := hslices i t htI
    set U : R2 → R2 := (bg0 F κ Pr Z (i.val + 1)).U t
    have hUd : DifferentiableAt ℝ U 0 :=
      ((contDiff_euclidean.2 hUq).differentiable (by simp)).differentiableAt
    have eU : ∀ (φ : SteeringLaw F), Ufull F κ Pr φ Z (i.val + 1) t = fun x ↦
        Fψ F κ Pr φ Z t • perpGrad Pr.H x + U x :=
      fun φ ↦ rfl
    have hjet : ∀ (a : ℝ) (m : Fin 2) (p q : ℕ),
        Analysis.vjet (fun x ↦ a • perpGrad Pr.H x + U x) m p q =
        a * Analysis.vjet (perpGrad Pr.H) m p q + Analysis.vjet U m p q := fun a m p q ↦
      G_sub_le_of_laws_aux_jets hVc hUq a m p q
    have hfd : ∀ a : ℝ, fderiv ℝ (fun x ↦ a • perpGrad Pr.H x + U x) 0 =
        a • fderiv ℝ (perpGrad Pr.H) 0 + fderiv ℝ U 0 := fun a ↦ by
      exact ((hVd.hasFDerivAt.const_smul a).add hUd.hasFDerivAt).fderiv
    have hjU : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ (F.P (i.val + 1)).M →
        |Analysis.vjet U m p q| ≤ Rb :=
      fun m p q hpq ↦
      ((hjets i p q hpq).2.2.2 t htI).2.1 m
    set P : Analysis.Poly (F.P (i.val + 1)).M := XtOf F Z i t
    have hPn : ‖P‖ ≤ R := (hz.2.2 i).1
    set J : ℝ := (|a₁| + |a₂|) * nV + Rb
    have hJj : ∀ (a : ℝ), |a| ≤ |a₁| + |a₂| → ∀ (m : Fin 2) (p q : ℕ), p + q ≤ (F.P (i.val + 1)).M →
        |Analysis.truncJet (F.P (i.val + 1)).M (fun x ↦ a • perpGrad Pr.H x + U x) m p q| ≤ J := by
      intro a ha m p q hpq
      unfold Analysis.truncJet
      rw [ite_eq_left hpq, hjet]
      calc |a * Analysis.vjet (perpGrad Pr.H) m p q + Analysis.vjet U m p q|
          ≤ |a| * |Analysis.vjet (perpGrad Pr.H) m p q| + |Analysis.vjet U m p q| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ (|a₁| + |a₂|) * nV + Rb :=
          add_le_add (mul_le_mul ha (hjetV m p q) (abs_nonneg _) (by positivity))
            (hjU m p q hpq)
    have hT :=
      (hCt i (Ufull F κ Pr φ₁ Z (i.val + 1)) (Ufull F κ Pr φ₂ Z (i.val + 1)) t P P J (d * nV)
      (fun m p q hpq ↦ by rw [eU]; exact hJj a₁ (le_add_of_nonneg_right (abs_nonneg _)) m p q hpq)
      (fun m p q hpq ↦ by rw [eU]; exact hJj a₂ (le_add_of_nonneg_left (abs_nonneg _)) m p q hpq)
      (fun m p q hpq ↦ by
        rw [eU, eU]
        unfold Analysis.truncJet
        rw [ite_eq_left hpq, ite_eq_left hpq, hjet, hjet]
        calc |a₁ * Analysis.vjet (perpGrad Pr.H) m p q + Analysis.vjet U m p q -
              (a₂ * Analysis.vjet (perpGrad Pr.H) m p q + Analysis.vjet U m p q)|
            = |a₁ - a₂| * |Analysis.vjet (perpGrad Pr.H) m p q| := by rw [← abs_mul]; congr 1; ring
          _ ≤ d * nV := mul_le_mul_of_nonneg_left (hjetV m p q) hd0)).1
    rw [sub_self, norm_zero, mul_zero, zero_add] at hT
    have hY : ‖(fderiv ℝ (Ufull F κ Pr φ₁ Z (i.val + 1) t) 0).comp (YOf F Z i t) -
        (fderiv ℝ (Ufull F κ Pr φ₂ Z (i.val + 1) t) 0).comp (YOf F Z i t)‖ ≤ nV * γ * d := by
      rw [eU, eU, ← ContinuousLinearMap.sub_comp, hfd, hfd,
        show a₁ • fderiv ℝ (perpGrad Pr.H) 0 + fderiv ℝ U 0 -
          (a₂ • fderiv ℝ (perpGrad Pr.H) 0 + fderiv ℝ U 0) =
          (a₁ - a₂) • fderiv ℝ (perpGrad Pr.H) 0 by
            rw [add_sub_add_right_eq_sub]; exact (sub_smul a₁ a₂ _).symm]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      calc |a₁ - a₂| * ‖fderiv ℝ (perpGrad Pr.H) 0‖ * ‖YOf F Z i t‖ ≤ d * nV * γ :=
            mul_le_mul_of_nonneg_left (hz.2.2 i).2.2.1 (mul_nonneg hd0 hnV0)
        _ = nV * γ * d := by ring
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le (hT.trans ?_) (max_le (hY.trans (mul_le_mul_of_nonneg_right hCGγ hd0)) ?_)
    · calc Ct i * (‖P‖ * (d * nV)) = (Ct i * ‖P‖ * nV) * d := by ring
        _ ≤ (Ct i * R * nV) * d := by gcongr; exact hCt0 i
        _ ≤ CG * d := mul_le_mul_of_nonneg_right (hCGi i) hd0
    · change ‖((bg0 F κ Pr Z (i.val + 1)).sigma κ •
          ampGen (aCoef (bg0 F κ Pr Z (i.val + 1)) (XtOf F Z i) t)
          (bCoef (XtOf F Z i) t)).comp (YROf F Z i t) -
        ((bg0 F κ Pr Z (i.val + 1)).sigma κ •
          ampGen (aCoef (bg0 F κ Pr Z (i.val + 1)) (XtOf F Z i) t)
          (bCoef (XtOf F Z i) t)).comp (YROf F Z i t)‖ ≤ CG * d
      rw [sub_self, norm_zero]; positivity
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le ?_ (max_le ?_ ?_)
  · change ‖a₁ - a₂‖ ≤ CG * d
    rw [Real.norm_eq_abs]; exact le_mul_of_one_le_left hd0 hCG1
  · change ‖κ * F.base.A0 * Real.sin (ψOf F Z t) - κ * F.base.A0 * Real.sin (ψOf F Z t)‖ ≤ CG * d
    rw [sub_self, norm_zero]; positivity
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ hlayer i

/-- The jet of the evaluation of a polynomial is the polynomial itself, transported along `M = M'`.
-/
theorem members_agree_aux_jetEval {M M' : ℕ} (h : M = M') (P : Analysis.Poly M) :
    Analysis.jet M' (Analysis.Poly.eval P) = h ▸ P := by
  subst h; exact Analysis.D3_1_jet_eval _ P

/-- The evaluated jet of a function does not depend on the degree index once `M = M'`. -/
theorem members_agree_aux_evalJet {M M' : ℕ} (h : M = M') (g : R2 → ℝ) :
    Analysis.Poly.eval (Analysis.jet M g) = Analysis.Poly.eval (Analysis.jet M' g) := by grind

/-- Two partial runs of stage `k` built on the same tower `T` have the same history up to `T.t k`.
-/
theorem members_agree_aux_prefix {κ : ℝ} {Pr : Profiles} (T T₁ T₂ : Tower.TowerData κ Pr) (k : ℕ)
    (βnext Tera : ℝ)
    (c₁ c₂ : Tower.ControlMember Tower.flatScheme) (t₁ t₂ : ℝ)
    (h₁ : Tower.IsPartialRun T T₁ k c₁ βnext t₁) (h₂ : Tower.IsPartialRun T T₂ k c₂ βnext t₂)
    (hmono : ∀ j, j ≤ k + 1 → T.tIn j ≤ T.t k) :
    ∀ s ∈ Icc 0 (T.t k), historyOf T T₁ k βnext Tera s = historyOf T T₂ k βnext Tera s := by
  intro s hs
  obtain ⟨hA₁, hβ₁, -, htk₁, -, -, -, -, -, -, -, -, -, hlay₁⟩ := h₁
  obtain ⟨hA₂, hβ₂, -, htk₂, -, -, -, -, -, -, -, -, -, hlay₂⟩ := h₂
  have hψ : ∀ s' ≤ T.t k, T₁.ψ s' = T₂.ψ s' := fun s' hs' ↦ by
    rw [hA₁.control s' hs', hA₂.control s' hs']
  have hbase : T₁.base = T₂.base := by rw [hA₁.base, hA₂.base]
  refine Prod.ext (hψ s hs.2) (Prod.ext ?_ (funext fun i ↦ ?_))
  · change T₁.Om0 s = T₂.Om0 s
    unfold Tower.TowerData.Om0
    rw [hbase, intervalIntegral.integral_congr fun τ hτ ↦ ?_]
    rw [uIcc_of_le hs.1] at hτ
    show Real.sin (T₁.ψ τ) = Real.sin (T₂.ψ τ); rw [hψ τ (hτ.2.trans hs.2)]
  · have hik : i.val < k + 1 := i.isLt
    set s' : ℝ := max s (T.tIn (i.val + 1)) with hs'
    have hs'le : s' ≤ T.t k := max_le hs.2 (hmono _ (by omega))
    by_cases him : i.val + 1 ≤ k
    · obtain ⟨_, -, -, hX₁⟩ := hA₁.fields (i.val + 1) him s' hs'le
      obtain ⟨_, -, -, hX₂⟩ := hA₂.fields (i.val + 1) him s' hs'le
      have hk₁ := hA₁.kin (i.val + 1) him (T.tIn (i.val + 1)) (hmono _ (by omega)) s' hs'le
      have hk₂ := hA₂.kin (i.val + 1) him (T.tIn (i.val + 1)) (hmono _ (by omega)) s' hs'le
      change (Analysis.jet (Pnorm T k βnext (i.val + 1)).M (T₁.X (i.val + 1) s'),
          T₁.Phi (i.val + 1) s' (T.tIn (i.val + 1)),
          T₁.Rhat (i.val + 1) s' (T.tIn (i.val + 1))) =
        (Analysis.jet (Pnorm T k βnext (i.val + 1)).M (T₂.X (i.val + 1) s'),
          T₂.Phi (i.val + 1) s' (T.tIn (i.val + 1)),
          T₂.Rhat (i.val + 1) s' (T.tIn (i.val + 1)))
      rw [hX₁, hX₂, hk₁.1, hk₂.1, hk₁.2, hk₂.2]
    · have hi : i.val = k := by omega
      have hTt0 : T.tIn (i.val + 1) = T.t k := by
        change T.t (i.val + 1 - 1) = T.t k; rw [hi, Nat.add_sub_cancel]
      have hs'k : s' = T.t k := le_antisymm hs'le (by rw [hs', hTt0]; exact le_max_right _ _)
      obtain ⟨R₁, hK₁, -⟩ := hlay₁ (i.val + 1) (by omega) (by omega)
      obtain ⟨R₂, hK₂, -⟩ := hlay₂ (i.val + 1) (by omega) (by omega)
      have ht₁ : T₁.tIn (i.val + 1) = T.t k := by
        change T₁.t (i.val + 1 - 1) = T.t k
        rw [hi, Nat.add_sub_cancel]
        exact (hA₁.times k le_rfl).1
      have ht₂ : T₂.tIn (i.val + 1) = T.t k := by
        change T₂.t (i.val + 1 - 1) = T.t k
        rw [hi, Nat.add_sub_cancel]
        exact (hA₂.times k le_rfl).1
      have hTt : T.tIn (i.val + 1) = T.t k := by
        change T.t (i.val + 1 - 1) = T.t k; rw [hi, Nat.add_sub_cancel]
      have hera₁ : T.t k ∈ Icc (T₁.tIn (i.val + 1)) t₁ := ⟨ht₁.le, htk₁⟩
      have hera₂ : T.t k ∈ Icc (T₂.tIn (i.val + 1)) t₂ := ⟨ht₂.le, htk₂⟩
      have hM₁ := run_solvesStage_aux_M T T₁ k βnext hA₁ hβ₁ (i.val + 1) (by omega)
      have hM₂ := run_solvesStage_aux_M T T₂ k βnext hA₂ hβ₂ (i.val + 1) (by omega)
      have hfr₁ : T₁.frameAt (i.val + 1) = T.frameAt (i.val + 1) := congrArg Background.frame
        (Tower.bg_eq_of_agrees T T₁ k hA₁ (i.val + 1) (by omega) (by rw [hTt]) (T.t k) le_rfl)
      have hfr₂ : T₂.frameAt (i.val + 1) = T.frameAt (i.val + 1) := congrArg Background.frame
        (Tower.bg_eq_of_agrees T T₂ k hA₂ (i.val + 1) (by omega) (by rw [hTt]) (T.t k) le_rfl)
      have hseed : Background.seedDir (T₁.bg (i.val + 1) t₁) =
          Background.seedDir (T₂.bg (i.val + 1) t₂) := by
        change frameE1 (T₁.frameAt (i.val + 1)) - Tower.TowerData.entryXOf (i.val + 1) •
            frameE2 (T₁.frameAt (i.val + 1)) =
          frameE1 (T₂.frameAt (i.val + 1)) - Tower.TowerData.entryXOf (i.val + 1) •
            frameE2 (T₂.frameAt (i.val + 1))
        rw [hfr₁, hfr₂]
      have hX : T₁.X (i.val + 1) s' = T₂.X (i.val + 1) s' := by
        rw [hs'k]
        funext x
        rw [← hK₁.X_eq _ hera₁ x, ← hK₂.X_eq _ hera₂ x]
        change Analysis.Poly.eval (R₁.Xt (T.t k)) x = Analysis.Poly.eval (R₂.Xt (T.t k)) x
        have e1 : R₁.Xt (T.t k) = phaseDatum (T₁.bg (i.val + 1) t₁) (T₁.P (i.val + 1)).M := by
          rw [← ht₁]; exact R₁.phase.datum
        have e2 : R₂.Xt (T.t k) = phaseDatum (T₂.bg (i.val + 1) t₂) (T₂.P (i.val + 1)).M := by
          rw [← ht₂]; exact R₂.phase.datum
        rw [e1, e2]
        unfold phaseDatum
        rw [hseed, members_agree_aux_evalJet (hM₁.trans hM₂.symm)]
      have hP₁ : T₁.Phi (i.val + 1) (T.t k) (T.t k) = ContinuousLinearMap.id ℝ R2 := by
        rw [← hK₁.Phi_eq _ hera₁ _ hera₁]; exact R₁.flow.init _ ⟨ht₁.le, htk₁⟩
      have hP₂ : T₂.Phi (i.val + 1) (T.t k) (T.t k) = ContinuousLinearMap.id ℝ R2 := by
        rw [← hK₂.Phi_eq _ hera₂ _ hera₂]; exact R₂.flow.init _ ⟨ht₂.le, htk₂⟩
      have hR₁ : T₁.Rhat (i.val + 1) (T.t k) (T.t k) = ContinuousLinearMap.id ℝ R2 := by
        rw [← hK₁.Rhat_eq _ hera₁ _ hera₁]; exact R₁.prop.init _ ⟨ht₁.le, htk₁⟩
      have hR₂ : T₂.Rhat (i.val + 1) (T.t k) (T.t k) = ContinuousLinearMap.id ℝ R2 := by
        rw [← hK₂.Rhat_eq _ hera₂ _ hera₂]; exact R₂.prop.init _ ⟨ht₂.le, htk₂⟩
      change (Analysis.jet (Pnorm T k βnext (i.val + 1)).M (T₁.X (i.val + 1) s'),
          T₁.Phi (i.val + 1) s' (T.tIn (i.val + 1)),
          T₁.Rhat (i.val + 1) s' (T.tIn (i.val + 1))) =
        (Analysis.jet (Pnorm T k βnext (i.val + 1)).M (T₂.X (i.val + 1) s'),
          T₂.Phi (i.val + 1) s' (T.tIn (i.val + 1)),
          T₂.Rhat (i.val + 1) s' (T.tIn (i.val + 1)))
      rw [hX, hTt, hs'k, hP₁, hP₂, hR₁, hR₂]

end Tower
end Evolution
end BoussinesqBlowup
