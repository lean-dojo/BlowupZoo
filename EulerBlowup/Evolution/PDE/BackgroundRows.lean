/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Evolution.Tower.Layers
import BoussinesqBlowup.Kit.ParamLinearOp
import BoussinesqBlowup.TowerEstimates.PDE
import EulerBlowup.Layer.Stage.Residual.LayerSizes

public import EulerBlowup.Evolution.PDE.BackgroundRows.Propagators

/-!
# The background rows above the threshold

`backgroundRowsRing_above` gives the background gauge rows at every frequency above a threshold,
from rows 2 and 3, global `C^k` bounds for the ring steering flow, and `C^j` bounds for the
velocity law of a source supported in the core and read around a centre. With the amplitude bound
the next rate of a recipe is at most `6 N^(β/2) P` (`sigmaNext_le_of_ampBound_ring`). Rows 2 and 3,
`row2_deform_stretch_ring` and `row3_propagator_ring`, are in
`EulerBlowup.Evolution.PDE.BackgroundRows.Propagators`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open PDE

/-- Iterated partial derivatives commute with finite sums of smooth functions on an open set. -/
private theorem backgroundRowsRing_above_s_unq_3_aux_sum_on {V : Set R2} (hV : IsOpen V)
    (F : ℕ → R2 → ℝ) :
    ∀ (s : Finset ℕ), (∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (F i) V) →
      ∀ (w : List (Fin 2)), ∀ x ∈ V,
        iteratedPartialDeriv w (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s,
          iteratedPartialDeriv w (F i) x := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro _ w x _
      simp only [Finset.sum_empty]
      rw [Analysis.iterPartial_zero w]
  | insert a s ha ih =>
      intro hF w x hx
      have hFa : ContDiffOn ℝ (⊤ : ℕ∞) (F a) V := hF a (Finset.mem_insert_self a s)
      have hFs : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (F i) V :=
        fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      have hS : ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ ∑ i ∈ s, F i y) V := ContDiffOn.sum hFs
      have hfun : (fun y ↦ ∑ i ∈ insert a s, F i y) = fun y ↦ F a y + ∑ i ∈ s, F i y :=
        funext fun y ↦ Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha, Layer.corrector_residual_small_N_s_rd_1_aux_iter_add hV hFa hS
          w x hx, ih hFs w x hx]

/-- Translating by `c` moves the support from the ball of radius `R` into the ball of radius
`R + ‖c‖`. -/
private theorem backgroundRowsRing_above_s_unq_3_aux_tsupp_translate (f : R2 → ℝ) (c : R2) (R : ℝ)
    (hf : tsupport f ⊆ Metric.closedBall (0 : R2) R) :
    tsupport (fun x ↦ f (c + x)) ⊆ Metric.closedBall (0 : R2) (R + ‖c‖) := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  have hmem : c + x ∈ tsupport f := subset_closure hx
  have h1 := hf hmem
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  calc ‖x‖ = ‖(c + x) - c‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖c + x‖ + ‖c‖ := norm_sub_le _ _
    _ ≤ R + ‖c‖ := by linarith

/-- The steering stream function has zero partial derivatives outside the core radius. -/
private theorem backgroundRowsRing_above_s_pot_2_aux_steerH_pd_zero (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η)
    (R₀ : ℝ) (hR : 0 < R₀)
    (x : R2) (hx : R₀ < ‖x‖) (i : Fin 2) : pd i (ReducedSystem.steerH η R₀) x = 0 := by
  have hzero : ∀ y : R2, R₀ ≤ ‖y‖ → ReducedSystem.steerH η R₀ y = 0 := by
    intro y hy
    have h1 : η (‖y‖ / R₀) = 0 := by
      apply hη.zero_off
      rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hR.le), le_div_iff₀ hR]
      linarith
    simp only [ReducedSystem.steerH, h1, zero_mul, zero_div]
  have hopen : IsOpen {z : R2 | R₀ < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hev : ReducedSystem.steerH η R₀ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hx, fun z hz ↦ hzero z (le_of_lt hz)⟩
  rw [pd, hev.fderiv_eq]
  simp

/-- Partial derivatives commute with translation. -/
private theorem backgroundRowsRing_above_s_pot_2_aux_pd_shift (f : R2 → ℝ) (c x : R2)
    (hf : DifferentiableAt ℝ f (c + x)) (j : Fin 2) :
    pd j f (c + x) = pd j (fun x' ↦ f (c + x')) x := by
  have h := hf.hasFDerivAt.comp x ((hasFDerivAt_id x).const_add c)
  have h' : HasFDerivAt (fun x' ↦ f (c + x'))
      ((fderiv ℝ f (c + x)).comp (ContinuousLinearMap.id ℝ R2)) x := h
  rw [pd, pd, h'.fderiv]
  simp

/-- Uniform `C^n` bounds on a ball for the steering velocity components and vorticity, over radii
`ρ ∈ [r₀/2, 3r₀/2]`. -/
private theorem backgroundRowsRing_above_s_pot_2_aux_families (g : RingGeom) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (n : ℕ) (r' : ℝ) (hr' : 0 < r') :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ ρ ∈ Icc (g.r₀ / 2) (3 * g.r₀ / 2),
      Analysis.cnormOn (Metric.ball (0 : R2) r') n
          (fun x ↦ ρ / (ρ + x 1) * (-(pd 1 (ReducedSystem.steerH η g.R₀) x))) ≤ ENNReal.ofReal b ∧
      Analysis.cnormOn (Metric.ball (0 : R2) r') n
          (fun x ↦ ρ / (ρ + x 1) * pd 0 (ReducedSystem.steerH η g.R₀) x) ≤ ENNReal.ofReal b ∧
      Analysis.cnormOn (Metric.ball (0 : R2) r') n
          (fun x ↦ ∂[0] (fun x' ↦ ρ / (ρ + x' 1) * pd 0 (ReducedSystem.steerH η g.R₀) x') x
            - ∂[1] (fun x' ↦ ρ / (ρ + x' 1) * (-(pd 1 (ReducedSystem.steerH η g.R₀) x'))) x) ≤
        ENNReal.ofReal b := by
  have hR := g.R₀_pos
  have hRle := g.R₀_le
  have hH := ReducedSystem.contDiff_steerH η hη g.R₀ hR
  have hpdH := (fun i ↦ contDiff_top_partialDeriv (i := i) hH)
  have hS : IsOpen (Metric.ball (0 : R2) (g.r₀ / 2)) := Metric.isOpen_ball
  have hden : Evolution.SmoothFam (Icc (g.r₀ / 2) (3 * g.r₀ / 2)) (Metric.ball (0 : R2) (g.r₀ / 2))
      (fun ρ x ↦ ρ + x 1) :=
    Evolution.smoothFam_add hS (Evolution.smoothFam_const _ continuousOn_id)
      (Evolution.smoothFam_coord _ _ 1)
  have hden0 : ∀ ρ ∈ Icc (g.r₀ / 2) (3 * g.r₀ / 2), ∀ x ∈ Metric.ball (0 : R2) (g.r₀ / 2),
      ρ + x 1 ≠ 0 := by
    intro ρ hρ x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h1 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; simpa using this
    have := abs_le.mp h1
    apply ne_of_gt
    linarith [hρ.1]
  have hq : Evolution.SmoothFam (Icc (g.r₀ / 2) (3 * g.r₀ / 2)) (Metric.ball (0 : R2) (g.r₀ / 2))
      (fun ρ x ↦ ρ / (ρ + x 1)) :=
    Evolution.smoothFam_div hS (Evolution.smoothFam_const _ continuousOn_id) hden hden0
  have hF0S : Evolution.SmoothFam (Icc (g.r₀ / 2) (3 * g.r₀ / 2)) (Metric.ball (0 : R2) (g.r₀ / 2))
      (fun ρ x ↦ ρ / (ρ + x 1) * (-(pd 1 (ReducedSystem.steerH η g.R₀) x))) :=
    Evolution.smoothFam_mul hS hq (Evolution.smoothFam_fixed _ _ (hpdH 1).neg)
  have hF1S : Evolution.SmoothFam (Icc (g.r₀ / 2) (3 * g.r₀ / 2)) (Metric.ball (0 : R2) (g.r₀ / 2))
      (fun ρ x ↦ ρ / (ρ + x 1) * pd 0 (ReducedSystem.steerH η g.R₀) x) :=
    Evolution.smoothFam_mul hS hq (Evolution.smoothFam_fixed _ _ (hpdH 0))
  have hz := backgroundRowsRing_above_s_pot_2_aux_steerH_pd_zero η hη g.R₀ hR
  have hlt : g.R₀ < g.r₀ / 2 := by linarith
  have hF0 := Evolution.smoothFam_univ_of_vanish hlt hF0S (fun ρ _ x hx ↦ by simp [hz x hx 1])
  have hF1 := Evolution.smoothFam_univ_of_vanish hlt hF1S (fun ρ _ x hx ↦ by simp [hz x hx 0])
  have hΩ :=
    Evolution.smoothFam_sub isOpen_univ
      (BoussinesqBlowup.Evolution.smoothFam_localOp_aux_pd isOpen_univ hF1 0)
    (BoussinesqBlowup.Evolution.smoothFam_localOp_aux_pd isOpen_univ hF0 1)
  have hPc : IsCompact (Icc (g.r₀ / 2) (3 * g.r₀ / 2)) := isCompact_Icc
  have hS' : IsCompact (closure (Metric.ball (0 : R2) r')) := by
    rw [closure_ball (0 : R2) hr'.ne']; exact isCompact_closedBall _ _
  obtain ⟨b0, hb0, hB0⟩ := hF0.exists_cnormOn_le hPc hS' (subset_univ _) n
  obtain ⟨b1, hb1, hB1⟩ := hF1.exists_cnormOn_le hPc hS' (subset_univ _) n
  obtain ⟨b2, hb2, hB2⟩ := hΩ.exists_cnormOn_le hPc hS' (subset_univ _) n
  refine ⟨b0 + b1 + b2, by positivity, fun ρ hρ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (hB0 ρ hρ).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · exact (hB1 ρ hρ).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · exact (hB2 ρ hρ).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- Iterated partial derivatives of the zero function vanish. -/
private theorem backgroundRowsRing_above_s_pot_2_aux_iterPartial_zero (w : List (Fin 2)) (x : R2) :
    iteratedPartialDeriv w (fun _ : R2 ↦ (0 : ℝ)) x = 0 :=
  iteratedPartialDeriv_zero w x

/-- A function vanishing outside the ball of radius `R₀` has global `C^k` norm at most its `C^k`
norm on the ball of radius `R₀ + 1`. -/
private theorem backgroundRowsRing_above_s_pot_2_aux_cnorm_of_vanish (f : R2 → ℝ) (R₀ : ℝ) (k : ℕ)
    (hz : ∀ x : R2, R₀ < ‖x‖ → f x = 0) :
    Analysis.cnorm k f ≤ Analysis.cnormOn (Metric.ball (0 : R2) (R₀ + 1)) k f := by
  unfold Analysis.cnorm Analysis.cnormOn
  refine iSup_mono fun w ↦ iSup_mono fun _ ↦ iSup_le fun x ↦ ?_
  by_cases hx : ‖x‖ < R₀ + 1
  · have hxB : x ∈ Metric.ball (0 : R2) (R₀ + 1) := by simpa using hx
    exact le_iSup_of_le x (le_iSup_of_le hxB le_rfl)
  · have hU : IsOpen {y : R2 | R₀ < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hEq : EqOn f (fun _ ↦ (0 : ℝ)) {y : R2 | R₀ < ‖y‖} := fun y hy ↦ hz y hy
    have hxU : x ∈ {y : R2 | R₀ < ‖y‖} := by grind
    rw [Evolution.iterPartial_congr hU hEq w hxU,
        backgroundRowsRing_above_s_pot_2_aux_iterPartial_zero]
    simp

/-- A function vanishing outside the ball of radius `R₀` has vanishing partials there. -/
theorem backgroundRowsRing_above_s_pot_2_aux_pd_vanish (f : R2 → ℝ) (R₀ : ℝ) (j : Fin 2)
    (hz : ∀ x : R2, R₀ < ‖x‖ → f x = 0) :
    ∀ x : R2, R₀ < ‖x‖ → ∂[j] f x = 0 := by
  intro x hx
  have hev : f =ᶠ[𝓝 x] fun _ ↦ 0 :=
    Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
      fun z hz' ↦ hz z hz'
  change fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) = 0
  rw [hev.fderiv_eq]; simp

/-- Global `C^k` bounds for the ring steering flow: its velocity components and vorticity are at
most `C |ψ'|` for a centre within `r₀/2`. -/
private theorem backgroundRowsRing_above_s_pot_2_aux_steer_cnorm_global (g : RingGeom) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (xc : ℝ → R2) (ψ : ℝ → ℝ) (t : ℝ), ‖xc t‖ ≤ g.r₀ / 2 → ∀ k ≤ n,
      (∀ i : Fin 2, Analysis.cnorm k (fun y ↦ (ReducedSystem.vSt g η xc ψ t y) i) ≤
        ENNReal.ofReal (C * |deriv ψ t|)) ∧
      Analysis.cnorm k (fun y ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) y) ≤
        ENNReal.ofReal (C * |deriv ψ t|) := by
  have hR := g.R₀_pos
  obtain ⟨b, hb, hB⟩ := backgroundRowsRing_above_s_pot_2_aux_families g η hη n
      (g.R₀ + 1) (by linarith)
  refine ⟨b, hb, fun xc ψ t hxc k hk ↦ ?_⟩
  have hc1 : |(xc t) 1| ≤ ‖xc t‖ := by have := PiLp.norm_apply_le (xc t) 1; simpa using this
  have hρ : g.rc xc t ∈ Icc (g.r₀ / 2) (3 * g.r₀ / 2) := by
    have := abs_le.mp hc1
    change g.r₀ + (xc t) 1 ∈ Icc (g.r₀ / 2) (3 * g.r₀ / 2)
    constructor <;> linarith
  obtain ⟨hB0, hB1, hB2⟩ := hB _ hρ
  have hH := ReducedSystem.contDiff_steerH η hη g.R₀ hR
  have hz := backgroundRowsRing_above_s_pot_2_aux_steerH_pd_zero η hη g.R₀ hR
  have hpdΨ : ∀ x : R2, ∀ i : Fin 2,
      pd i (ReducedSystem.PsiSt g η xc ψ t) (xc t + x) =
        -(deriv ψ t) * g.rc xc t * pd i (ReducedSystem.steerH η g.R₀) x := by
    intro x i
    have hHd : HasFDerivAt (ReducedSystem.steerH η g.R₀)
        (fderiv ℝ (ReducedSystem.steerH η g.R₀) x) x :=
      ((hH.differentiable (by simp)) x).hasFDerivAt
    have hHd' : HasFDerivAt (ReducedSystem.steerH η g.R₀) (fderiv ℝ (ReducedSystem.steerH η g.R₀) x)
        (xc t + x - xc t) := by
      rw [add_sub_cancel_left]; exact hHd
    have h1 := hHd'.comp (xc t + x) ((hasFDerivAt_id (xc t + x)).sub_const (xc t))
    have h2 : HasFDerivAt (ReducedSystem.PsiSt g η xc ψ t) ((-(deriv ψ t) * g.rc xc t) •
        ((fderiv ℝ (ReducedSystem.steerH η g.R₀) x).comp (ContinuousLinearMap.id ℝ R2))) (xc
          t + x) :=
      h1.const_mul (-(deriv ψ t) * g.rc xc t)
    rw [pd, h2.fderiv]
    simp [pd]
  have hcomp : ∀ y, (ReducedSystem.vSt g η xc ψ t y) 0 =
      (g.rad y)⁻¹ * pd 1 (ReducedSystem.PsiSt g η xc ψ t) y ∧
      (ReducedSystem.vSt g η xc ψ t y) 1 =
        -((g.rad y)⁻¹ * pd 0 (ReducedSystem.PsiSt g η xc ψ t) y) := fun y ↦ by
    simp [ReducedSystem.vSt, Ring3D.streamVel, perpGrad, e]
  have hrad : ∀ x : R2, g.rad (xc t + x) = g.rc xc t + x 1 := fun x ↦ by
    change g.r₀ + (xc t + x) 1 = (g.r₀ + (xc t) 1) + x 1
    simp only [PiLp.add_apply]; ring
  set F0 : R2 → ℝ := fun x ↦
      deriv ψ t * (g.rc xc t / (g.rc xc t + x 1) *
        (-(pd 1 (ReducedSystem.steerH η g.R₀) x))) with hF0
  set F1 : R2 → ℝ := fun x ↦
      deriv ψ t * (g.rc xc t / (g.rc xc t + x 1) * pd 0 (ReducedSystem.steerH η g.R₀) x) with hF1
  have hv0 : (fun x ↦ (ReducedSystem.vSt g η xc ψ t (xc t + x)) 0) = F0 := by grind
  have hv1 : (fun x ↦ (ReducedSystem.vSt g η xc ψ t (xc t + x)) 1) = F1 := by grind
  have hF0z : ∀ x : R2, g.R₀ < ‖x‖ → F0 x = 0 := fun x hx ↦ by simp [hF0, hz x hx 1]
  have hF1z : ∀ x : R2, g.R₀ < ‖x‖ → F1 x = 0 := fun x hx ↦ by simp [hF1, hz x hx 0]
  have hvs := (ReducedSystem.vSt_localized_divFree g η hη xc ψ t hxc).1.1
  have hdiff : ∀ i : Fin 2, Differentiable ℝ (fun y ↦ (ReducedSystem.vSt g η xc ψ t y) i) := fun i ↦
    (contDiff_euclidean.mp hvs i).differentiable (by simp)
  set G : R2 → ℝ := fun x ↦ ∂[0] F1 x - ∂[1] F0 x with hG
  have hom : (fun x ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) (xc t + x)) = G := by
    funext x
    change pd 0 (fun y ↦ (ReducedSystem.vSt g η xc ψ t y) 1) (xc t + x) -
        pd 1 (fun y ↦ (ReducedSystem.vSt g η xc ψ t y) 0) (xc t + x) = _
    rw [backgroundRowsRing_above_s_pot_2_aux_pd_shift _ _ _ ((hdiff 1) _) 0,
        backgroundRowsRing_above_s_pot_2_aux_pd_shift _ _ _ ((hdiff 0) _) 1, hv1, hv0]
    rfl
  have hGz : ∀ x : R2, g.R₀ < ‖x‖ → G x = 0 := fun x hx ↦ by
    simp only [hG, backgroundRowsRing_above_s_pot_2_aux_pd_vanish F1 g.R₀ 0 hF1z x hx,
        backgroundRowsRing_above_s_pot_2_aux_pd_vanish F0 g.R₀ 1 hF0z x hx, sub_zero]
  have hGeq : G = fun x ↦ deriv ψ t *
      (∂[0] (fun x' ↦ g.rc xc t / (g.rc xc t + x' 1) * pd 0 (ReducedSystem.steerH η g.R₀) x') x
        - ∂[1] (fun x' ↦ g.rc xc t / (g.rc xc t + x' 1) *
          (-(pd 1 (ReducedSystem.steerH η g.R₀) x'))) x) := by
    funext x
    have e0 := congrFun (Analysis.iterPartial_const_mul (deriv ψ t)
      (fun x' ↦ g.rc xc t / (g.rc xc t + x' 1) * pd 0 (ReducedSystem.steerH η g.R₀) x') [0]) x
    have e1 := congrFun (Analysis.iterPartial_const_mul (deriv ψ t)
      (fun x' ↦ g.rc xc t / (g.rc xc t + x' 1) * (-(pd 1 (ReducedSystem.steerH η g.R₀) x'))) [1]) x
    simp only [iteratedPartialDeriv_word] at e0 e1
    change ∂[0] F1 x - ∂[1] F0 x = _
    rw [hF1, hF0, e0, e1]
    ring
  have hback : ∀ (Φ : R2 → ℝ) (_ : ∀ x : R2, g.R₀ < ‖x‖ → Φ x = 0),
      Analysis.cnorm k (fun y ↦ Φ (-xc t + y)) ≤
        Analysis.cnormOn (Metric.ball (0 : R2) (g.R₀ + 1)) n Φ := by
    intro Φ hΦz
    calc Analysis.cnorm k (fun y ↦ Φ (-xc t + y))
        = Analysis.cnormOn univ k (fun y ↦ Φ (-xc t + y)) := (Analysis.cnormOn_univ _ _).symm
      _ ≤ Analysis.cnorm k Φ :=
        (Layer.cnormOn_comp_const_add_le (S := univ)
          (T := univ) (-xc t) (fun _ _ ↦ trivial) k Φ).trans_eq
          (Analysis.cnormOn_univ _ _)
      _ ≤ Analysis.cnormOn (Metric.ball (0 : R2) (g.R₀ + 1)) k Φ :=
        backgroundRowsRing_above_s_pot_2_aux_cnorm_of_vanish Φ g.R₀ k hΦz
      _ ≤ Analysis.cnormOn (Metric.ball (0 : R2) (g.R₀ + 1)) n Φ :=
        BoussinesqBlowup.Evolution.cnormOn_mono_order hk Φ
  have hshift : ∀ (Φ : R2 → ℝ) (f : R2 → ℝ), (fun x ↦ f (xc t + x)) = Φ → f = fun y ↦
      Φ (-xc t + y) := by
    intro Φ f h
    funext y
    rw [← h]
    simp
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [hshift F0 (fun y ↦ (ReducedSystem.vSt g η xc ψ t y) 0) hv0]
    refine (hback F0 hF0z).trans ?_
    rw [hF0, mul_comm]
    exact Evolution.cnormOn_const_mul_le _ hB0
  · rw [hshift F1 (fun y ↦ (ReducedSystem.vSt g η xc ψ t y) 1) hv1]
    refine (hback F1 hF1z).trans ?_
    rw [hF1, mul_comm]
    exact Evolution.cnormOn_const_mul_le _ hB1
  · rw [hshift G (fun y ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) y) hom]
    refine (hback G hGz).trans ?_
    rw [hGeq, mul_comm]
    exact Evolution.cnormOn_const_mul_le _ hB2

/-- A smooth source supported in the core, translated by `x_c` with `‖x_c‖ ≤ R₀/2`, is supported in
the ball of radius `3R₀/2` with the same `C^j` norms. -/
private theorem backgroundRowsRing_above_s_cyl_5_aux_translate_src (g : RingGeom)
    (ζ : R2 → ℝ) (xc : R2)
    (hζ : ContDiff ℝ ∞ ζ)
    (hsupp : tsupport ζ ⊆ Metric.closedBall (0 : R2) g.R₀) (hxc : ‖xc‖ ≤ g.R₀ / 2) :
    IsSmoothSupportedIn (Metric.closedBall (0 : R2) (3 * g.R₀ / 2)) (fun y ↦ ζ (y - xc)) ∧
    ∀ j, Analysis.cnormOn univ j (fun y ↦ ζ (y - xc)) ≤ Analysis.cnorm j ζ := by
  have hsub : tsupport (fun y ↦ ζ (y - xc)) ⊆ Metric.closedBall (0 : R2) (3 * g.R₀ / 2) := by
    have hcl : IsClosed {y : R2 | y - xc ∈ tsupport ζ} :=
      (isClosed_tsupport ζ).preimage (continuous_id.sub continuous_const)
    have hs : Function.support (fun y ↦ ζ (y - xc)) ⊆ {y : R2 | y - xc ∈ tsupport ζ} :=
      fun y hy ↦ subset_tsupport _ hy
    refine (closure_minimal hs hcl).trans ?_
    intro y hy
    have h1 : ‖y - xc‖ ≤ g.R₀ := by simpa using hsupp hy
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖y‖ = ‖(y - xc) + xc‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - xc‖ + ‖xc‖ := norm_add_le _ _
      _ ≤ g.R₀ + g.R₀ / 2 := add_le_add h1 hxc
      _ = 3 * g.R₀ / 2 := by ring
  refine ⟨⟨hζ.comp (contDiff_id.sub contDiff_const), ?_, hsub⟩, fun j ↦ ?_⟩
  · exact (isCompact_closedBall (0 : R2) (3 * g.R₀ / 2)).of_isClosed_subset
        (isClosed_tsupport _) hsub
  · have hfun : (fun y : R2 ↦ ζ (y - xc)) = fun y ↦ ζ (-xc + y) := by cas
    rw [hfun]
    unfold Analysis.cnorm
    unfold Analysis.cnormOn
    refine iSup_mono fun w ↦ iSup_mono fun _ ↦ ?_
    refine iSup_le fun x ↦ iSup_le fun _ ↦ ?_
    rw [Layer.iteratedPartialDeriv_comp_const_add]
    exact le_iSup (fun y ↦ (‖iteratedPartialDeriv w ζ y‖₊ : ℝ≥0∞)) (-xc + x)

/-- `C^j` bound for the velocity law: the velocity of a source supported in the core, read around a
centre, has `C^j` norm at most `C` times the `C^j` norm of the source. -/
private theorem backgroundRowsRing_above_s_cyl_5_aux_Kcnorm (g : RingGeom) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : R2 → ℝ) (u : R2 → R2) (xc : R2), ContDiff ℝ ∞ ζ →
      tsupport ζ ⊆ Metric.closedBall (0 : R2) g.R₀ → ‖xc‖ ≤ g.R₀ / 2 →
      (∀ y ∈ g.halfPlane, u (y - xc) = K (fun y' ↦ ζ (y' - xc)) y) →
      ∀ (i : Fin 2) (b : ℝ), 0 ≤ b → Analysis.cnorm j ζ ≤ ENNReal.ofReal b →
        Analysis.cnormOn {x : R2 | xc + x ∈ g.halfPlane} j (fun x ↦ u x i) ≤
          ENNReal.ofReal (C * b) := by
  have hR : 3 * g.R₀ / 2 < g.r₀ := by linarith [g.R₀_le, g.R₀_pos, g.r₀_pos]
  obtain ⟨C, hC⟩ := hK.cbound (3 * g.R₀ / 2) hR j
  refine ⟨C, C.val_nonneg, ?_⟩
  intro ζ u xc hζ hsupp hxc hu i b _ hζb
  obtain ⟨hsrc, hcn⟩ := backgroundRowsRing_above_s_cyl_5_aux_translate_src g ζ xc hζ hsupp hxc
  have hopen : IsOpen {x : R2 | xc + x ∈ g.halfPlane} := by
    have ho : IsOpen (g.halfPlane) := by
      change IsOpen {x : R2 | -g.r₀ < x 1}
      exact isOpen_lt continuous_const (continuous_apply 1 |>.comp (PiLp.continuous_ofLp 2 _))
    exact ho.preimage (continuous_const.add continuous_id)
  have heq : EqOn (fun x ↦ u x i) (fun x ↦ K (fun y' ↦ ζ (y' - xc)) (xc + x) i)
      {x : R2 | xc + x ∈ g.halfPlane} := by
    intro x hx
    have := hu (xc + x) hx
    simp only [add_sub_cancel_left] at this
    simp only [this]
  rw [BoussinesqBlowup.Evolution.cnormOn_congr hopen heq j]
  have h1 := Layer.cnormOn_comp_const_add_le (S := {x : R2 | xc + x ∈ g.halfPlane})
      (T := g.halfPlane) xc (fun x hx ↦ hx) j (fun y ↦ K (fun y' ↦ ζ (y' - xc)) y i)
  refine h1.trans ?_
  have h2 := hC _ hsrc i
  have h3 : BoussinesqBlowup.cnorm j (fun y ↦ ζ (y - xc)) ≤ Analysis.cnorm j ζ := by
    unfold BoussinesqBlowup.cnorm
    exact hcn j
  calc Analysis.cnormOn g.halfPlane j (fun y ↦ K (fun y' ↦ ζ (y' - xc)) y i)
      ≤ C * BoussinesqBlowup.cnorm j (fun y ↦ ζ (y - xc)) := h2
    _ ≤ C * Analysis.cnorm j ζ := by gcongr
    _ ≤ C * ENNReal.ofReal b := by gcongr
    _ = ENNReal.ofReal (C * b) := by norm_num

set_option maxHeartbeats 1000000 in
-- 289508 heartbeats: 45 `linarith`, 14 `simp`, 14 `positivity`; 746-line proof, 11-line statement
/-- The background rows above a threshold: there is a gauge exponent `Cr ≥ E₀`, at least 1 and above
the phase lemma floor, and a frequency `N₂` such that the background gauge rows and the Taylor rows
hold for every row threshold above `N₂`. -/
theorem backgroundRowsRing_above (g : RingGeom) (κc : ℝ) (hκ : 0 < κc)
    (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η)
    (b : RingBaseParams g) (E₀ : ℝ → ℝ) :
    ∃ Cr : ℝ → ℝ, (∀ β, E₀ β ≤ Cr β) ∧ (∀ β, 1 ≤ Cr β) ∧
      (∀ β, 0 < β → β ≤ 1 / 80 → CgLowerR (fun β ↦ 4 / β + 20) β ≤ Cr β) ∧
      ∃ N₂ : ℝ → ℝ, ∀ Nrow : ℝ → ℝ, (∀ β, N₂ β ≤ Nrow β) →
        BackgroundGaugeRowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr Nrow ∧
          TaylorRowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr
            (fun β ↦ 4 / β + 20) Nrow := by
  classical
  set Cg : ℝ → ℝ := fun β ↦ max (max (max (E₀ β) 1) (4 / β + 22)) (CgLowerR (fun β ↦ 4 / β + 20) β)
  have hCgE : ∀ β, E₀ β ≤ Cg β :=
    fun β ↦ ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hCg1 : ∀ β, 1 ≤ Cg β :=
    fun β ↦ ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hCg22 : ∀ β, 4 / β + 22 ≤ Cg β := fun β ↦ (le_max_right _ _).trans (le_max_left _ _)
  have hCg4 : ∀ β, 4 / β + 20 ≤ Cg β := fun β ↦ by linarith [hCg22 β]
  have hCgL : ∀ β, 0 < β → β ≤ 1 / 80 → CgLowerR (fun β ↦ 4 / β + 20) β ≤ Cg β :=
    fun β _ _ ↦ le_max_right _ _
  suffices key : ∀ β : ℝ, ∃ Nβ : ℝ, ∀ Nrow : ℝ → ℝ, Nβ ≤ Nrow β →
      ∀ (T' : TowerData g κc Pr) (Cn : ℝ → ℝ) (kS m : ℕ) (t' : ℝ), (T'.pl.P m).β = β →
      T'.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cg Cn Nrow b kS m t' →
      ((∀ u ∈ Icc (T'.pl.tIn m) t',
        ∀ k ≤ (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) * (2 * (T'.pl.P m).M + 2),
        (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩
          Layer.halfPlaneN g ((T'.nbg m t').xc u)) k
            (fun x ↦ (T'.nbg m t').U u x i) ≤
              ENNReal.ofReal ((Real.log (T'.pl.N m) ^ Cg (T'.pl.P m).β) ^ (k + 1))) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((T'.nbg m t').Th u) ≤
          ENNReal.ofReal ((Real.log (T'.pl.N m) ^ Cg (T'.pl.P m).β) ^ (k + 1)) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg m t').xc u)) k
          ((T'.nbg m t').Om u) ≤
          ENNReal.ofReal ((Real.log (T'.pl.N m) ^ Cg (T'.pl.P m).β) ^ (k + 1))) ∧
      (∀ Kc : Layer.S4Const, Kc.P = Real.log (T'.pl.N m) ^ Cg (T'.pl.P m).β →
        Layer.S4GlobalHypRing (T'.nbg m t') (T'.pl.P m) Kc) ∧
      (g.r₀ ≤ Real.log (T'.pl.N m) ^ Cg (T'.pl.P m).β ∧
        g.r₀⁻¹ ≤ Real.log (T'.pl.N m) ^ Cg (T'.pl.P m).β ∧
        ∀ u ∈ Icc (T'.pl.tIn m) t', |(T'.nbg m t').mu u| ≤
          Real.log (T'.pl.N m) ^ Cg (T'.pl.P m).β)) ∧
      (∀ u ∈ Icc (T'.pl.tIn m) t',
        ∀ k ≤ (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) * (2 * (T'.pl.P m).M + 2),
        (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩
          Layer.halfPlaneN g ((T'.nbg m t').xc u)) k
            (fun x ↦ (T'.nbg m t').U u x i) ≤
              ENNReal.ofReal ((Real.log (T'.pl.N m) ^ (4 / (T'.pl.P m).β + 20)) ^ (k + 1))) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((T'.nbg m t').Th u) ≤
          ENNReal.ofReal ((Real.log (T'.pl.N m) ^ (4 / (T'.pl.P m).β + 20)) ^ (k + 1)) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg m t').xc u)) k
          ((T'.nbg m t').Om u) ≤
          ENNReal.ofReal ((Real.log (T'.pl.N m) ^ (4 / (T'.pl.P m).β + 20)) ^ (k + 1))) by
    choose Nf hNf using key
    refine ⟨Cg, hCgE, hCg1, hCgL, Nf, fun Nrow hN ↦
        ⟨fun T' Cn kS m t' hA ↦ ?_, fun T' Cn kS m t' hA ↦ ?_⟩⟩
    · exact (hNf _ Nrow (hN _) T' Cn kS m t' rfl hA).1
    · exact (hNf _ Nrow (hN _) T' Cn kS m t' rfl hA).2
  intro β
  set Kx : ℕ := Nat.floor (1 / (8 * β)) - 10 + 2 + (Nat.ceil (1 / β ^ 2) + 1) *
      (2 * Nat.ceil (1 / β ^ 2) + 2) with hKxdef
  set Hn : ℕ := Nat.ceil (1 / (80 * β)) + 1 with hHndef
  set S : ℕ := Nat.ceil (∑ h ∈ Finset.range Hn, ∑ k ∈ Finset.range (Kx + 1),
    |CszRingOf g K hK Pr (2 ^ h * β) (Cg (2 ^ h * β)) χ₀ hχ k|) + 1 with hSdef
  obtain ⟨Cb, hCb0, hbase⟩ :=
    backgroundRowsRing_above_s_unq_3_aux_base0 g Pr.f Pr.hf b.ell0 b.ell0_pos b.ell0_le Kx
  obtain ⟨CΓ, hCΓ0, hGam⟩ := backgroundRowsRing_above_s_unq_3_aux_GamBarS g b Kx
  obtain ⟨CH, hCH0, hsteer⟩ := backgroundRowsRing_above_s_pot_2_aux_steer_cnorm_global g η hη Kx
  set CH' : ℝ := 3 * CH with hCH'def
  have hCH'0 : 0 ≤ CH' := by rw [hCH'def]; positivity
  choose CKf hCKf0 hCKf using fun j ↦ backgroundRowsRing_above_s_cyl_5_aux_Kcnorm g K hK j
  set CK : ℝ := ∑ j ∈ Finset.range (Kx + 1), CKf j
  have hCK0 : 0 ≤ CK := Finset.sum_nonneg fun j _ ↦ hCKf0 j
  have hCKle : ∀ j ≤ Kx, CKf j ≤ CK := fun j hj ↦
    Finset.single_le_sum (f := CKf) (fun i _ ↦ hCKf0 i) (Finset.mem_range.2 (by omega))
  set Dβ : ℝ := (1 / (2 * β)) ^ (4 / β) with hDdef
  set κ' : ℝ := max 1 (Real.sqrt κc)
  obtain ⟨L₁, hL₁⟩ := TowerEstimates.backgroundRows_above_aux_log_absorb
      (12 * S * κ' * Dβ ^ (Kx + 1)) (4 / β)
    ((4 / β) * Real.log (1 / (2 * β))) S
  set Cb' : ℝ := 3 * Cb + CΓ with hCb'def
  set L₀ : ℝ := max (max (max (max 2 L₁) (3 * Cb' + 1)) (3 * CH' + 1)) (3 * CK) with hL₀def
  refine ⟨Real.exp L₀, ?_⟩
  intro Nrow hNrow T' Cn kS m t' hβ hA
  obtain ⟨hm, hB, hNm, hβ0, hβ1, htIn, htmono,
      ⟨hL2, hN0L, hA0L, hσL, hG0L, hr0L, hr0iL, hOm⟩, hψ, hst, hold,
    hUK, hsch, hmk, hkin, _, _, _, _, _, hpos, hposN, _, _⟩ := hA
  set L : ℝ := Real.log (T'.pl.N m)
  have hβ0' : 0 < β := hβ ▸ hβ0
  have hβ1' : β ≤ 1 / 80 := hβ ▸ hβ1
  have hNm' : Real.exp L₀ ≤ T'.pl.N m := by
    have := hNrow; rw [← hβ] at this; exact this.trans hNm
  have hL₀L : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hNm'
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hL₁L : L₁ ≤ L := le_trans (by simp [hL₀def]) hL₀L
  have hCbL : 3 * Cb' + 1 ≤ L := le_trans (by simp [hL₀def]) hL₀L
  have hCHL : 3 * CH' + 1 ≤ L := le_trans (by simp [hL₀def]) hL₀L
  have hCKL : 3 * CK ≤ L := le_trans (by simp [hL₀def]) hL₀L
  have hCbb : Cb ≤ Cb' := by rw [hCb'def]; linarith
  have hxc : ∀ u ∈ Icc 0 t', ‖T'.xc u‖ ≤ g.R₀ / 4 := fun u hu ↦ hpos u hu
  have hR := g.R₀_pos
  have hr := g.r₀_pos
  have hRr := g.R₀_le
  have hxcn : ∀ u ∈ Icc (T'.pl.tIn m) t', (T'.nbg m t').xc u = T'.node m u := by
    intro u hu
    change T'.node m (max (min u t') (T'.pl.tIn m)) + (u - max (min u t') (T'.pl.tIn m)) •
      derivWithin (T'.node m) (Icc (T'.pl.tIn m) t') (max (min u t') (T'.pl.tIn m)) = T'.node m u
    rw [min_eq_left hu.2, max_eq_left hu.1, sub_self, zero_smul, add_zero]
  have hHP : ∀ u ∈ Icc (T'.pl.tIn m) t', ∀ x, x ∈ Layer.halfPlaneN g ((T'.nbg m t').xc u) →
      T'.node m u + x ∈ g.halfPlane := by
    intro u hu x hx
    rw [hxcn u hu] at hx
    have h1 : 0 < g.r₀ + (T'.node m u + x) 1 := hx
    change -g.r₀ < (T'.node m u + x) 1
    linarith
  have hVopen : ∀ u, IsOpen {x : R2 | T'.node m u + x ∈ g.halfPlane} := by
    intro u
    have hc : Continuous fun x : R2 ↦ (T'.node m u + x) 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp (continuous_const.add continuous_id)
    exact isOpen_lt continuous_const hc
  have hnRs : ∀ u ∈ Icc (T'.pl.tIn m) t', ‖T'.nodeRel m u‖ ≤ g.R₀ / 2 := by
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) t' := ⟨htIn.trans hu.1, hu.2⟩
    have e : T'.nodeRel m u = T'.node m u - T'.xc u := rfl
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [hpos u hu', hposN u hu]
  have hnode : ∀ u ∈ Icc (T'.pl.tIn m) t', ‖T'.node m u‖ ≤ g.R₀ / 2 := by
    intro u hu
    linarith [hposN u hu]
  have hnodeHP : ∀ u ∈ Icc (T'.pl.tIn m) t', ∀ z : R2, ‖z‖ < g.R₀ →
      T'.node m u + z ∈ g.halfPlane := by
    intro u hu z hz
    have h1 : |(T'.node m u + z) 1| ≤ ‖T'.node m u + z‖ := abs_apply_le_norm _ 1
    have h2 : ‖T'.node m u + z‖ ≤ ‖T'.node m u‖ + ‖z‖ := norm_add_le _ _
    have := abs_le.mp h1
    change -g.r₀ < (T'.node m u + z) 1
    linarith [hnode u hu]
  have hdw : ∀ u ∈ Icc (T'.pl.tIn m) t',
      ‖derivWithin (T'.node m) (Icc (T'.pl.tIn m) t') u‖ ≤ ‖T'.Vlt m u (T'.nodeRel m u)‖ := by
    intro u hu
    have hd := hkin.nodes m hmk u hu (htIn.trans hu.1)
    rcases eq_or_lt_of_le (hu.1.trans hu.2) with heq | hlt
    · have hs : Icc (T'.pl.tIn m) t' = {u} := by cas
      have hnot : ¬AccPt u (𝓟 ({u} : Set ℝ)) := by
        rw [accPt_iff_nhds]; push Not; exact ⟨Set.univ, Filter.univ_mem, fun y hy ↦ hy.2⟩
      rw [hs, derivWithin_zero_of_not_accPt hnot, norm_zero]; exact norm_nonneg _
    · rw [hd.derivWithin (uniqueDiffOn_Icc hlt u hu)]
  have hKx : (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) * (2 * (T'.pl.P m).M + 2) = Kx := by
    rw [hKxdef, Layer.LayerParams.m0, Layer.LayerParams.M, hβ]
  have hS1 : 1 ≤ S := by rw [hSdef]; omega
  have hPpow : ∀ (E : ℝ) (k : ℕ), (L ^ E) ^ (k + 1) = L ^ (E * ((k : ℝ) + 1)) := by
    intro E k; rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; push_cast; ring_nf
  have hPge : L ≤ L ^ Cg (T'.pl.P m).β := by
    rw [hβ]; conv_lhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (hCg1 β)
  obtain ⟨hmL, _⟩ := TowerEstimates.backgroundRows_above_aux_chain T'.pl.N m hm
    (fun i hi him ↦ ⟨(hsch i hi him).1, (hsch i hi him).2.2.2.1⟩) hL2
  set ℓ : ℝ := (4 / β) * Real.log L + (4 / β) * Real.log (1 / (2 * β)) with hℓdef
  set Yθ : ℕ → ℝ := fun k ↦ S * ℓ ^ S * (L / (2 * β)) ^ (4 * (k : ℝ) / β)
  set Yω : ℕ → ℝ := fun k ↦ S * ℓ ^ S * Real.sqrt κc * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β)
  have hB1 : 1 ≤ L / (2 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hℓ0 : 0 ≤ ℓ := by
    have h4 : ℓ = (4 / β) * Real.log (L / (2 * β)) := by
      rw [hℓdef, Real.log_div hL0.ne' (by positivity), one_div, Real.log_inv]; ring
    rw [h4]; exact mul_nonneg (by positivity) (Real.log_nonneg hB1)
  have habs : |12 * (S : ℝ) * κ' * Dβ ^ (Kx + 1)| * ℓ ^ S ≤ L := hL₁ L hL₁L
  have hYθ0 : ∀ k, 0 ≤ Yθ k := fun k ↦ by positivity
  have hYω0 : ∀ k, 0 ≤ Yω k := fun k ↦ by positivity
  have holder : ∀ i, 1 ≤ i → i < m → ∀ u ∈ Icc (T'.pl.tIn m) t', ∀ k ≤ Kx,
      ∀ w : List (Fin 2), w.length ≤ k →
      ∀ x, |iteratedPartialDeriv w (T'.pl.θL i u) x| ≤ Yθ k ∧
      |iteratedPartialDeriv w (T'.pl.omL i u) x| ≤ Yω k := by
    have hSge : (∑ h ∈ Finset.range Hn, ∑ k ∈ Finset.range (Kx + 1),
        |CszRingOf g K hK Pr (2 ^ h * β) (Cg (2 ^ h * β)) χ₀ hχ k|) ≤ (S : ℝ) := by
      rw [hSdef]; push_cast
      exact le_trans (Nat.le_ceil _) (by linarith)
    exact backgroundRowsRing_above_s_unq_3_aux_holder hκ (fun β' k ↦
        CszRingOf g K hK Pr β' (Cg β') χ₀ hχ k)
      T' m t' β L Kx Hn S hβ hβ0' hβ1' hL2 hS1 hHndef hSge
      (fun i hi him u hu ↦ ⟨(hold i hi him u hu).1, fun k hk ↦
        (hold i hi him u hu).2.2.2.2.2 k (hKx ▸ hk)⟩)
      (fun i hi him ↦ ⟨(hsch i hi him).1, (hsch i hi him).2.2.1, (hsch i hi him).2.2.2.2.1,
        (hsch i hi him).2.2.2.2.2.1, (hsch i hi him).2.2.2.2.2.2⟩)
  have hN0pos : 0 < T'.pl.base.N0 := T'.pl.base.N0_pos
  have hA0 : 1 ≤ T'.pl.base.A0 := T'.pl.base.A0_ge
  have hN01 : 1 ≤ T'.pl.base.N0 := by
    have h1 := hB.N0_ge
    rw [hB.normalisation] at h1
    have : (300 : ℝ) ≤ Real.sqrt 1e5 := by cega
    linarith
  have hΘ : |T'.pl.base.Theta0| ≤ L := by
    rw [Tower.BaseParams.Theta0, abs_neg, abs_of_pos (div_pos (by linarith) hN0pos)]
    calc T'.pl.base.A0 / T'.pl.base.N0 ≤ T'.pl.base.A0 := div_le_self (by linarith) hN01
      _ ≤ L := hA0L
  have hxi : ∀ u, ‖T'.pl.xiN 0 u‖ = 1 := fun u ↦ by
    simp [Tower.TowerData.xiN,
        BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2]
  have hN0abs : |T'.pl.base.N0| ≤ L := by rw [abs_of_pos hN0pos]; exact hN0L
  have hOmu : ∀ u ∈ Icc (T'.pl.tIn m) t', |T'.pl.Om0 u / T'.pl.base.N0 ^ 2| ≤ 3.3 * L := by
    intro u hu
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < T'.pl.base.N0 ^ 2)]
    have hN2 : 1 ≤ T'.pl.base.N0 ^ 2 := one_le_pow₀ hN01
    calc |T'.pl.Om0 u| / T'.pl.base.N0 ^ 2 ≤ |T'.pl.Om0 u| := div_le_self (abs_nonneg _) hN2
      _ ≤ 3.3 * Real.sqrt (κc * T'.pl.base.A0) := hOm u hu
      _ ≤ 3.3 * L := by linarith
  have hΨeq : ∀ u, (fun y : R2 ↦ T'.pl.Om0 u / T'.pl.base.N0 ^ 2 * g.r₀ *
      Real.cos (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 u) (y - T'.xc u) + T'.basePhaseOff u)) *
        Pr.f (b.ell0⁻¹ • y)) =
      fun y : R2 ↦ T'.pl.Om0 u / T'.pl.base.N0 ^ 2 * g.r₀ *
        Real.cos (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 u) (y - T'.node m u) +
          (inner ℝ (T'.pl.xiN 0 u) (T'.nodeRel m u) + T'.basePhaseOff u))) *
            Pr.f (b.ell0⁻¹ • y) := by
    intro u; funext y
    have e : y - T'.xc u = (y - T'.node m u) + T'.nodeRel m u := by
      simp only [TowerData.nodeRel]; abel
    rw [e, inner_add_right, add_assoc]
  have he1 : ∀ u (z : R2), T'.node m u + z - T'.xc u = T'.nodeRel m u + z := fun u z ↦ by
    simp only [TowerData.nodeRel]; abel
  have he2 : ∀ u (z : R2), T'.xc u + (T'.nodeRel m u + z) = T'.node m u + z := fun u z ↦ by
    simp only [TowerData.nodeRel]; abel
  have hbaseU := fun u (hu : u ∈ Icc (T'.pl.tIn m) t') ↦
    hbase (T'.node m u) (T'.pl.xiN 0 u) T'.pl.base.N0 T'.pl.base.Theta0 (T'.pl.Om0 u)
      (inner ℝ (T'.pl.xiN 0 u) (T'.nodeRel m u) + T'.basePhaseOff u) L (hxi u) hL1
      hN0abs hΘ (hOmu u hu)
  have hθ0fun : ∀ u ∈ Icc (T'.pl.tIn m) t', (fun x ↦ T'.pl.θL 0 u (T'.nodeRel m u + x)) =
      fun x ↦ T'.pl.base.Theta0 * Real.sin (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 u) x +
        (inner ℝ (T'.pl.xiN 0 u) (T'.nodeRel m u) + T'.basePhaseOff u))) * Pr.f (b.ell0⁻¹ •
          (T'.node m u + x)) := by
    intro u hu
    funext x
    have h1 := (hB.layer0 u (htIn.trans hu.1)).1 (T'.node m u + x)
    dsimp only at h1
    rw [he1] at h1
    rw [h1, inner_add_right, add_assoc, add_left_comm]
  have hThfun : ∀ u ∈ Icc (T'.pl.tIn m) t', (T'.nbg m t').Th u = fun x ↦
      b.GamBar (T'.node m u + x) + ∑ i ∈ Finset.range m, T'.pl.θL i u (T'.nodeRel m u + x) := by
    intro u hu
    funext x
    change T'.GamFlat m (min u t') (T'.nodeRel m (max (min u t') (T'.pl.tIn m)) + x) = _
    rw [min_eq_left hu.2, max_eq_left hu.1]
    simp only [TowerData.GamFlat, TowerData.GamBarS]
    rw [hB.GamBar_eq, he2]
  have hω0fun : ∀ u ∈ Icc (T'.pl.tIn m) t', (fun z ↦ T'.pl.omL 0 u (T'.nodeRel m u + z)) =
      fun z ↦ -(g.rad (T'.node m u + z))⁻¹ * opL g (fun y : R2 ↦
        T'.pl.Om0 u / T'.pl.base.N0 ^ 2 * g.r₀ *
        Real.cos (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 u) (y - T'.node m u) +
          (inner ℝ (T'.pl.xiN 0 u) (T'.nodeRel m u) + T'.basePhaseOff u))) * Pr.f (b.ell0⁻¹ •
            y)) (T'.node m u + z) := by
    intro u hu
    funext z
    have h1 := (hB.layer0 u (htIn.trans hu.1)).2.2 (T'.node m u + z)
    dsimp only at h1
    rw [he1, hΨeq u] at h1
    exact h1
  have hOmfun : ∀ u ∈ Icc (T'.pl.tIn m) t', (T'.nbg m t').Om u = fun z ↦
      T'.omSt u (T'.node m u + z) + ∑ i ∈ Finset.range m, T'.pl.omL i u (T'.nodeRel m u + z) := by
    intro u hu
    funext z
    change T'.Wlt m (min u t') (T'.nodeRel m (max (min u t') (T'.pl.tIn m)) + z) = _
    rw [min_eq_left hu.2, max_eq_left hu.1]
    simp only [TowerData.Wlt, TowerData.omStS]
    rw [he2]
  have htotal := fun (c a E : ℝ) (k : ℕ) (hc : 0 ≤ c) (ha : |a| ≤ L) (hk : k ≤ Kx)
      (hcL : 3 * c + 1 ≤ L) (hE : 4 / β + 20 ≤ E) ↦
    TowerEstimates.backgroundRows_above_aux_total β L c Cb' ℓ Dβ κ' (Real.sqrt κc) a E S Kx k m
      hβ0' hβ1' hL2 hc (by positivity) hℓ0 hDdef (le_max_left _ _) (Real.sqrt_nonneg _)
      (le_max_right _ _) ha hS1 hk hmL hcL hCbL habs hE
  have hCb3 : ∀ n : ℕ, 3 * (Cb * L ^ n) ≤ Cb' * L ^ n := fun n ↦ by
    rw [hCb'def]; linarith [mul_nonneg hCΓ0 (pow_nonneg hL0.le n)]
  have heraTh : ∀ E : ℝ, 4 / β + 20 ≤ E → ∀ u ∈ Icc (T'.pl.tIn m) t',
      ContDiff ℝ (⊤ : ℕ∞) ((T'.nbg m t').Th u) ∧
      ∀ k ≤ Kx, ∀ w : List (Fin 2), w.length ≤ k → ∀ x,
        |iteratedPartialDeriv w ((T'.nbg m t').Th u) x| ≤ L ^ (E * ((k : ℝ) + 1)) := by
    intro E hE4 u hu
    obtain ⟨⟨hθ0s, -, hθ0b⟩, -, -⟩ := hbaseU u hu
    obtain ⟨hΓs, -, hΓb⟩ := hGam (T'.node m u)
    have hθs : ∀ i ∈ Finset.range m,
        ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ T'.pl.θL i u (T'.nodeRel m u + x)) := by
      intro i hi; rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · rw [hθ0fun u hu]; exact hθ0s
      · exact ((hold i hip hi u hu).2.2.2.2.1).comp (contDiff_const.add contDiff_id)
    have hSs : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ i ∈ Finset.range m,
        T'.pl.θL i u (T'.nodeRel m u + x)) :=
      ContDiff.sum hθs
    have hThs : ContDiff ℝ (⊤ : ℕ∞) ((T'.nbg m t').Th u) := by
      rw [hThfun u hu]; exact hΓs.add hSs
    refine ⟨hThs, fun k hk w hw x ↦ ?_⟩
    have htot := (htotal 0 0 E k le_rfl (by rw [abs_zero]; exact hL0.le) hk (by linarith) hE4).1
    rw [hThfun u hu, Analysis.iterPartial_add (contDiff_infty.1 hΓs w.length)
        (contDiff_infty.1 hSs w.length) w le_rfl]
    dsimp only
    rw [Analysis.iterPartial_finset_sum _ _ hθs w]
    have h1 : |iteratedPartialDeriv w (fun x ↦ b.GamBar (T'.node m u + x)) x| ≤ CΓ :=
      hΓb w (hw.trans hk |>.trans le_rfl) x
    have h0 : |iteratedPartialDeriv w (fun x ↦ T'.pl.θL 0 u (T'.nodeRel m u + x)) x| ≤
        Cb * L ^ (k + 1) := by
      rw [hθ0fun u hu]; exact hθ0b k hk w hw x
    have h2 := TowerEstimates.backgroundRows_above_aux_sum_split m hm
      (fun i ↦ iteratedPartialDeriv w (fun x ↦ T'.pl.θL i u (T'.nodeRel m u + x)) x)
        (Cb * L ^ (k + 1)) (Yθ k) h0
      (fun i hi him ↦ by
        rw [Layer.iteratedPartialDeriv_comp_const_add]
        exact (holder i hi him u hu k hk w hw _).1) (hYθ0 k)
    have h3 : CΓ + Cb * L ^ (k + 1) ≤ Cb' * L ^ (k + 1) := by
      rw [hCb'def]
      linarith [le_mul_of_one_le_right hCΓ0 (one_le_pow₀ hL1 : 1 ≤ L ^ (k + 1)),
        mul_nonneg hCb0 (pow_nonneg hL0.le (k + 1))]
    calc _ ≤ |iteratedPartialDeriv w (fun x ↦ b.GamBar (T'.node m u + x)) x| +
          |∑ i ∈ Finset.range m, iteratedPartialDeriv w (fun x ↦ T'.pl.θL i u (T'.nodeRel m u + x))
            x| := abs_add_le _ _
      _ ≤ CΓ + (Cb * L ^ (k + 1) + (m : ℝ) * Yθ k) := add_le_add h1 h2
      _ ≤ L ^ (E * ((k : ℝ) + 1)) := by linarith
  have heraOm : ∀ E : ℝ, 4 / β + 20 ≤ E → ∀ u ∈ Icc (T'.pl.tIn m) t',
      ∀ k ≤ Kx, ∀ w : List (Fin 2), w.length ≤ k → ∀ x, T'.node m u + x ∈ g.halfPlane →
        |iteratedPartialDeriv w ((T'.nbg m t').Om u) x| ≤ L ^ (E * ((k : ℝ) + 1)) := by
    intro E hE4 u hu k hk w hw x _
    have hu' : u ∈ Icc (0 : ℝ) t' := ⟨htIn.trans hu.1, hu.2⟩
    obtain ⟨-, -, ⟨hω0s, -, hω0b⟩⟩ := hbaseU u hu
    have hxcu : ‖T'.xc u‖ ≤ g.r₀ / 2 := by have := hxc u hu'; linarith
    obtain ⟨-, hom_eq, -⟩ := hst.2 u hu'
    have hωSb := (hsteer T'.xc T'.pl.ψ u hxcu k hk).2
    have hωSs : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ T'.omSt u (T'.node m u + x)) := by
      rw [hom_eq]
      have hvs := (ReducedSystem.vSt_localized_divFree g η hst.1 T'.xc T'.pl.ψ u hxcu).1.1
      have hci : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦
          (ReducedSystem.vSt g η T'.xc T'.pl.ψ u y) i) := fun i ↦
        contDiff_euclidean.mp hvs i
      have hω : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ vorPhi (ReducedSystem.vSt g η T'.xc T'.pl.ψ u) y) := by
        change ContDiff ℝ (⊤ : ℕ∞) (fun y ↦
            pd 0 (fun z ↦ (ReducedSystem.vSt g η T'.xc T'.pl.ψ u z) 1) y -
          pd 1 (fun z ↦ (ReducedSystem.vSt g η T'.xc T'.pl.ψ u z) 0) y)
        exact (contDiff_top_partialDeriv (i := 0) (hci 1)).sub
            (contDiff_top_partialDeriv (i := 1) (hci 0))
      exact hω.comp (contDiff_const.add contDiff_id)
    have hFs : ∀ i ∈ Finset.range m,
        ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ T'.pl.omL i u (T'.nodeRel m u + z)) := by
      intro i hi; rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · rw [hω0fun u hu]; exact hω0s
      · exact ((hold i hip hi u hu).2.2.2.1).comp (contDiff_const.add contDiff_id)
    have hSs : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ∑ i ∈ Finset.range m,
        T'.pl.omL i u (T'.nodeRel m u + z)) :=
      ContDiff.sum hFs
    rw [hOmfun u hu, Analysis.iterPartial_add (contDiff_infty.1 hωSs w.length)
        (contDiff_infty.1 hSs w.length) w le_rfl]
    dsimp only
    rw [Analysis.iterPartial_finset_sum _ _ hFs w]
    have ha : |deriv T'.pl.ψ u| ≤ L := hψ u hu
    have h1 : |iteratedPartialDeriv w (fun z ↦ T'.omSt u (T'.node m u + z)) x| ≤
        |deriv T'.pl.ψ u| * CH' := by
      rw [hom_eq, Layer.iteratedPartialDeriv_comp_const_add]
      refine (Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) hωSb w hw _).trans ?_
      rw [hCH'def]
      have := mul_nonneg hCH0 (abs_nonneg (deriv T'.pl.ψ u))
      linarith
    have h0 : |iteratedPartialDeriv w (fun z ↦ T'.pl.omL 0 u (T'.nodeRel m u + z)) x| ≤
        Cb' * L ^ (k + 3) := by
      rw [hω0fun u hu]
      exact (hω0b k hk w hw x).trans (mul_le_mul_of_nonneg_right hCbb (by positivity))
    have h2 := TowerEstimates.backgroundRows_above_aux_sum_split m hm (fun i ↦
        iteratedPartialDeriv w (fun z ↦ T'.pl.omL i u (T'.nodeRel m u + z)) x)
        (Cb' * L ^ (k + 3)) (Yω k)
      h0 (fun i hi him ↦ by
        rw [Layer.iteratedPartialDeriv_comp_const_add]
        exact (holder i hi him u hu k hk w hw _).2) (hYω0 k)
    have htot := (htotal CH' (deriv T'.pl.ψ u) E k hCH'0 ha hk hCHL hE4).2.1
    have hY : Yω k = S * ℓ ^ S * Real.sqrt κc * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β) := rfl
    calc _ ≤ |iteratedPartialDeriv w (fun z ↦ T'.omSt u (T'.node m u + z)) x| +
          |∑ i ∈ Finset.range m,
            iteratedPartialDeriv w (fun z ↦ T'.pl.omL i u (T'.nodeRel m u + z)) x| :=
          abs_add_le _ _
      _ ≤ |deriv T'.pl.ψ u| * CH' + (Cb' * L ^ (k + 3) + (m : ℝ) * Yω k) := add_le_add h1 h2
      _ ≤ L ^ (E * ((k : ℝ) + 1)) := by rw [hY]; linarith [htot]
  have hYωmono : ∀ k, Yω 0 ≤ Yω k := fun k ↦ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hB1 (div_le_div_of_nonneg_right
      (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hβ0'.le)) (by positivity)
  have hball32 : Metric.closedBall (0 : R2) (3 * g.R₀ / 2) ⊆ g.halfPlane := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have h1 : |y 1| ≤ ‖y‖ := abs_apply_le_norm y 1
    have := abs_le.mp h1
    change -g.r₀ < y 1
    linarith
  have heraU : ∀ E : ℝ, 4 / β + 20 ≤ E → ∀ u ∈ Icc (T'.pl.tIn m) t',
      ‖T'.Vlt m u (T'.nodeRel m u)‖ ≤ L ^ E ∧
      ∀ j : Fin 2, ∀ k ≤ Kx, ∀ w : List (Fin 2), w.length ≤ k → ∀ x, T'.node m u + x ∈ g.halfPlane →
        |iteratedPartialDeriv w (fun z ↦ (T'.nbg m t').U u z j) x| ≤ L ^ (E * ((k : ℝ) + 1)) := by
    intro E hE4 u hu
    have hu0 : 0 ≤ u := htIn.trans hu.1
    have hut : u ≤ t' := hu.2
    have hu' : u ∈ Icc (0 : ℝ) t' := ⟨hu0, hut⟩
    have hxcu2 : ‖T'.xc u‖ ≤ g.R₀ / 2 := by linarith [hxc u hu']
    have hxcu : ‖T'.xc u‖ ≤ g.r₀ / 2 := by linarith [hxc u hu']
    obtain ⟨-, hv0, -⟩ := hbaseU u hu
    set Ψ0 : R2 → ℝ := fun y : R2 ↦ T'.pl.Om0 u / T'.pl.base.N0 ^ 2 * g.r₀ *
        Real.cos (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 u) (y - T'.node m u) +
          (inner ℝ (T'.pl.xiN 0 u) (T'.nodeRel m u) + T'.basePhaseOff u))) * Pr.f (b.ell0⁻¹ • y)
    obtain ⟨hv_eq, -, -⟩ := hst.2 u hu'
    have hvs := (ReducedSystem.vSt_localized_divFree g η hst.1 T'.xc T'.pl.ψ u hxcu).1.1
    have hci : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦
        (ReducedSystem.vSt g η T'.xc T'.pl.ψ u y) i) := fun i ↦
      contDiff_euclidean.mp hvs i
    set Gst : Fin 2 → R2 → ℝ :=
      fun j' z ↦ (ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node m u + z)) j'
    set G : Fin 2 → ℕ → R2 → ℝ :=
      fun j' i ↦ if i = 0 then (fun z ↦ (vOfPsi g Ψ0 (T'.node m u + z)) j')
      else fun z ↦ (T'.pl.uL i u (T'.nodeRel m u + z)) j' with hGdef
    have hG0 : ∀ j', G j' 0 = fun z ↦ (vOfPsi g Ψ0 (T'.node m u + z)) j' := fun j' ↦ by simp [hGdef]
    have hGi : ∀ j' i, 1 ≤ i → G j' i = fun z ↦ (T'.pl.uL i u (T'.nodeRel m u + z)) j' :=
      fun j' i hi ↦ by
      simp [hGdef, Nat.one_le_iff_ne_zero.mp hi]
    have hu0eq : ∀ (z : R2) (j' : Fin 2), (T'.pl.uL 0 u (T'.nodeRel m u + z)) j' =
        (vOfPsi g Ψ0 (T'.node m u + z)) j' := by
      intro z j'
      have h1 := (hB.layer0 u hu0).2.1 (T'.node m u + z)
      dsimp only at h1
      rw [he1, hΨeq u] at h1
      rw [h1]
    have hVeq : ∀ (z : R2) (j' : Fin 2),
        (T'.Vlt m u (T'.nodeRel m u + z)) j' = Gst j' z + ∑ i ∈ Finset.range m, G j' i z := by
      intro z j'
      simp only [TowerData.Vlt, TowerData.vStS]
      rw [PiLp.add_apply, BoussinesqBlowup.Evolution.Tower.tower_layers_reg_aux_sumApply, hv_eq,
        he2]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · rw [hG0]; exact hu0eq z j'
      · rw [hGi j' i hip]
    have hVo := hVopen u
    have hGst_s : ∀ j', ContDiff ℝ (⊤ : ℕ∞) (Gst j') :=
      fun j' ↦ (hci j').comp (contDiff_const.add contDiff_id)
    have hG0_s : ∀ j', ContDiff ℝ (⊤ : ℕ∞) (G j' 0) := fun j' ↦ by rw [hG0]; exact (hv0 j').1
    have holdK : ∀ i, 1 ≤ i → i < m →
        (∀ y ∈ g.halfPlane, T'.pl.uL i u (y - T'.xc u) =
          K (fun y' ↦ T'.pl.omL i u (y' - T'.xc u)) y) ∧
        ContDiff ℝ ∞ (T'.pl.omL i u) ∧ tsupport (T'.pl.omL i u) ⊆
          Metric.closedBall (0 : R2) g.R₀ := by
      intro i hi him
      refine ⟨fun y hy ↦ hUK.1 i (by omega) u hu' ((htmono i him).trans hu.1) y hy,
        (hold i hi him u hu).2.2.2.1, (hold i hi him u hu).2.2.1⟩
    have hGi_on : ∀ j' i, 1 ≤ i → i < m → ContDiffOn ℝ (⊤ : ℕ∞) (G j' i)
        {z : R2 | T'.node m u + z ∈ g.halfPlane} := by
      intro j' i hi him
      obtain ⟨hid, hζs, hζsupp⟩ := holdK i hi him
      obtain ⟨hsrc, -⟩ := backgroundRowsRing_above_s_cyl_5_aux_translate_src g (T'.pl.omL i u)
          (T'.xc u) hζs hζsupp hxcu2
      have hadm : Ring3D.AdmSrc g.r₀ (fun y ↦ T'.pl.omL i u (y - T'.xc u)) :=
        ⟨hsrc.1, hsrc.2.1, hsrc.2.2.trans hball32⟩
      have hKs := hK.smooth _ hadm
      have hKsj : ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦
          K (fun y' ↦ T'.pl.omL i u (y' - T'.xc u)) y j') g.halfPlane :=
        contDiffOn_euclidean.mp hKs j'
      have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦
          K (fun y' ↦ T'.pl.omL i u (y' - T'.xc u)) (T'.node m u + z) j')
          {z : R2 | T'.node m u + z ∈ g.halfPlane} :=
        hKsj.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz ↦ hz
      rw [hGi j' i hi]
      refine hcomp.congr fun z hz ↦ ?_
      show (T'.pl.uL i u (T'.nodeRel m u + z)) j' = _
      rw [← he1, hid _ hz]
    have hSum_on : ∀ j', ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ ∑ i ∈ Finset.range m, G j' i z)
        {z : R2 | T'.node m u + z ∈ g.halfPlane} := by
      intro j'
      refine ContDiffOn.sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · exact (hG0_s j').contDiffOn
      · exact hGi_on j' i hip hi
    have hGst_b : ∀ j', ∀ k' ≤ Kx, ∀ w' : List (Fin 2), w'.length ≤ k' → ∀ z,
        |iteratedPartialDeriv w' (Gst j') z| ≤ CH * |deriv T'.pl.ψ u| := by
      intro j' k' hk' w' hw' z
      have hb := (hsteer T'.xc T'.pl.ψ u hxcu k' hk').1 j'
      change |iteratedPartialDeriv w' (fun z ↦
          (ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node m u + z)) j') z| ≤ _
      rw [Layer.iteratedPartialDeriv_comp_const_add (fun y ↦
          (ReducedSystem.vSt g η T'.xc T'.pl.ψ u y) j')]
      exact Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) hb w' hw' _
    have hG0_b : ∀ j', ∀ k' ≤ Kx, ∀ w' : List (Fin 2), w'.length ≤ k' → ∀ z,
        |iteratedPartialDeriv w' (G j' 0) z| ≤ Cb * L ^ (k' + 3) := by
      intro j' k' hk' w' hw' z; rw [hG0]; exact (hv0 j').2.2 k' hk' w' hw' z
    have hGi_b : ∀ j' i, 1 ≤ i → i < m → ∀ k' ≤ Kx, ∀ w' : List (Fin 2), w'.length ≤ k' →
        ∀ z, T'.node m u + z ∈ g.halfPlane → |iteratedPartialDeriv w' (G j' i) z| ≤ CK * Yω k' := by
      intro j' i hi him k' hk' w' hw' z hz
      obtain ⟨hid, hζs, hζsupp⟩ := holdK i hi him
      have hζcn : Analysis.cnorm k' (T'.pl.omL i u) ≤ ENNReal.ofReal (Yω k') :=
        Analysis.cnorm_le_of_forall_le fun w hw y ↦ (holder i hi him u hu k' hk' w hw y).2
      have hKc := hCKf k' (T'.pl.omL i u) (fun x ↦ T'.pl.uL i u x) (T'.xc u) hζs hζsupp
          hxcu2 hid j' (Yω k')
        (hYω0 k') hζcn
      have hmem : T'.nodeRel m u + z ∈ {x : R2 | T'.xc u + x ∈ g.halfPlane} := by
        change T'.xc u + (T'.nodeRel m u + z) ∈ g.halfPlane
        rw [he2]; exact hz
      rw [hGi j' i hi, Layer.iteratedPartialDeriv_comp_const_add (fun x ↦ (T'.pl.uL i u x) j')]
      refine (Analysis.abs_iteratedPartialDeriv_le_of_cnormOn
          (mul_nonneg (hCKf0 k') (hYω0 k')) hKc w' hw' _ hmem).trans ?_
      exact mul_le_mul_of_nonneg_right (hCKle k' hk') (hYω0 k')
    have hsumG : ∀ j', ∀ k' ≤ Kx, ∀ w' : List (Fin 2), w'.length ≤ k' →
        ∀ z, T'.node m u + z ∈ g.halfPlane →
        |iteratedPartialDeriv w' (Gst j') z + ∑ i ∈ Finset.range m,
            iteratedPartialDeriv w' (G j' i) z| ≤
          CH * |deriv T'.pl.ψ u| + (Cb * L ^ (k' + 3) + (m : ℝ) * (CK * Yω k')) := by
      intro j' k' hk' w' hw' z hz
      have h2 := TowerEstimates.backgroundRows_above_aux_sum_split m hm (fun i ↦
          iteratedPartialDeriv w' (G j' i) z)
        (Cb * L ^ (k' + 3)) (CK * Yω k') (hG0_b j' k' hk' w' hw' z)
        (fun i hi him ↦ hGi_b j' i hi him k' hk' w' hw' z hz) (by positivity)
      exact (abs_add_le _ _).trans (add_le_add (hGst_b j' k' hk' w' hw' z) h2)
    have h0V : T'.node m u + 0 ∈ g.halfPlane := hnodeHP u hu 0 (by rw [norm_zero]; exact hR)
    have hc : ∀ j', |(T'.Vlt m u (T'.nodeRel m u)) j'| ≤
        CH * |deriv T'.pl.ψ u| + (Cb * L ^ (0 + 3) + (m : ℝ) * (CK * Yω 0)) := by
      intro j'
      have := hsumG j' 0 (Nat.zero_le _) [] le_rfl 0 h0V
      have e : T'.nodeRel m u = T'.nodeRel m u + 0 := (add_zero _).symm
      rw [e, hVeq 0 j']
      simpa [iteratedPartialDeriv_word] using this
    have hVb : ‖derivWithin (T'.node m) (Icc (T'.pl.tIn m) t') u‖ ≤
        2 * (CH * |deriv T'.pl.ψ u| + (Cb * L ^ (0 + 3) + (m : ℝ) * (CK * Yω 0))) := by
      refine (hdw u hu).trans ?_
      refine (BoussinesqBlowup.norm_le_abs_add_abs _).trans ?_
      linarith [hc 0, hc 1]
    have ha : |deriv T'.pl.ψ u| ≤ L := hψ u hu
    have hVE : ‖T'.Vlt m u (T'.nodeRel m u)‖ ≤ L ^ E := by
      have htot0 := (htotal CH' (deriv T'.pl.ψ u) E 0 hCH'0 ha (Nat.zero_le _) hCHL hE4).2.2
      have hY0 : Yω 0 = S * ℓ ^ S * Real.sqrt κc * (L / (2 * β)) ^
          (4 * (((0 : ℕ) : ℝ) + 1) / β) := rfl
      have h2K : (m : ℝ) * (2 * CK * Yω 0) ≤ (m : ℝ) * (2 * (L + 1) * Yω 0) := by
        have : 2 * CK ≤ 2 * (L + 1) := by linarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (hYω0 0))
            (Nat.cast_nonneg m)
      have hCHa : 2 * (CH * |deriv T'.pl.ψ u|) ≤ |deriv T'.pl.ψ u| * CH' := by
        rw [hCH'def]; have := mul_nonneg hCH0 (abs_nonneg (deriv T'.pl.ψ u)); linarith
      have hCbb' : 2 * (Cb * L ^ (0 + 3)) ≤ Cb' * L ^ (0 + 3) := by
        linarith [hCb3 (0 + 3), mul_nonneg hCb0 (pow_nonneg hL0.le (0 + 3))]
      have e0 : L ^ (E * (((0 : ℕ) : ℝ) + 1)) = L ^ E := by push_cast; ring_nf
      have hsum : |(T'.Vlt m u (T'.nodeRel m u)) 0| + |(T'.Vlt m u (T'.nodeRel m u)) 1| ≤
          |deriv T'.pl.ψ u| * CH' + Cb' * L ^ (0 + 3) + (m : ℝ) * (2 * (L + 1) * Yω 0) := by
        linarith [hc 0, hc 1, hCHa, hCbb', h2K]
      rw [hY0] at hsum
      rw [← e0]
      exact (BoussinesqBlowup.norm_le_abs_add_abs _).trans (hsum.trans htot0)
    refine ⟨hVE, fun j k hk w hw x hxV ↦ ?_⟩
    have hUfun : (fun z ↦ (T'.nbg m t').U u z j) =
        fun z ↦ (Gst j z + ∑ i ∈ Finset.range m, G j i z) +
          (fun _ : R2 ↦ -((derivWithin (T'.node m) (Icc (T'.pl.tIn m) t') u) j)) z := by
      funext z
      change (T'.Vlt m (min u t') (T'.nodeRel m (max (min u t') (T'.pl.tIn m)) + z) -
        derivWithin (T'.node m) (Icc (T'.pl.tIn m) t') (max (min u t') (T'.pl.tIn m))) j = _
      rw [min_eq_left hut, max_eq_left hu.1, PiLp.sub_apply, hVeq]
      ring
    have hAdd1 := Layer.corrector_residual_small_N_s_rd_1_aux_iter_add hVo
      (((hGst_s j).contDiffOn).add (hSum_on j))
      (contDiff_const (c := -((derivWithin (T'.node m) (Icc (T'.pl.tIn m) t') u) j))).contDiffOn w
        x hxV
    have hAdd2 := Layer.corrector_residual_small_N_s_rd_1_aux_iter_add hVo (hGst_s j).contDiffOn
        (hSum_on j) w x hxV
    have hF : ∀ i ∈ Finset.range m, ContDiffOn ℝ (⊤ : ℕ∞) (G j i)
        {z : R2 | T'.node m u + z ∈ g.halfPlane} := by
      intro i hi; rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · exact (hG0_s j).contDiffOn
      · exact hGi_on j i hip hi
    have hAdd3 := backgroundRowsRing_above_s_unq_3_aux_sum_on hVo (G j) (Finset.range m) hF w x hxV
    rw [hUfun, hAdd1, hAdd2, hAdd3]
    have t1 := hsumG j k hk w hw x hxV
    have t2 : |iteratedPartialDeriv w (fun _ : R2 ↦
        -((derivWithin (T'.node m) (Icc (T'.pl.tIn m) t') u) j)) x| ≤
        2 * (CH * |deriv T'.pl.ψ u| + (Cb * L ^ (k + 3) + (m : ℝ) * (CK * Yω k))) := by
      refine (Kit.integral_iteratedDerivWithin_comm_aux_const _ w x).trans ?_
      rw [abs_neg]
      refine ((abs_apply_le_norm _ j).trans hVb).trans ?_
      have u1 : L ^ (0 + 3) ≤ L ^ (k + 3) := pow_le_pow_right₀ hL1 (by omega)
      have u2 : Yω 0 ≤ Yω k := hYωmono k
      have hm0' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have v1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u2 hCK0) hm0'
      have v2 := mul_le_mul_of_nonneg_left u1 hCb0
      linarith
    have htot := (htotal CH' (deriv T'.pl.ψ u) E k hCH'0 ha hk hCHL hE4).2.2
    have hY : Yω k = S * ℓ ^ S * Real.sqrt κc * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β) := rfl
    have h3K : (m : ℝ) * (3 * CK * Yω k) ≤ (m : ℝ) * (2 * (L + 1) * Yω k) := by
      have : 3 * CK ≤ 2 * (L + 1) := by linarith
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (hYω0 k)) (Nat.cast_nonneg m)
    calc _ ≤ |iteratedPartialDeriv w (Gst j) x + ∑ i ∈ Finset.range m,
          iteratedPartialDeriv w (G j i) x| +
          |iteratedPartialDeriv w (fun _ : R2 ↦
              -((derivWithin (T'.node m) (Icc (T'.pl.tIn m) t') u) j)) x| := abs_add_le _ _
      _ ≤ 3 * (CH * |deriv T'.pl.ψ u| + (Cb * L ^ (k + 3) + (m : ℝ) * (CK * Yω k))) := by
        linarith [t1, t2]
      _ = |deriv T'.pl.ψ u| * CH' + Cb * 3 * L ^ (k + 3) + (m : ℝ) * (3 * CK * Yω k) := by
        rw [hCH'def]; ring
      _ ≤ |deriv T'.pl.ψ u| * CH' + Cb' * L ^ (k + 3) + (m : ℝ) * (2 * (L + 1) * Yω k) := by
          linarith [h3K, hCb3 (k + 3)]
      _ ≤ L ^ (E * ((k : ℝ) + 1)) := by rw [hY] at *; exact htot
  have hThC : ∀ E : ℝ, 4 / β + 20 ≤ E → ∀ u ∈ Icc (T'.pl.tIn m) t',
      ∀ k ≤ (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) * (2 * (T'.pl.P m).M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((T'.nbg m t').Th u) ≤
        ENNReal.ofReal ((L ^ E) ^ (k + 1)) := by
    intro E hE u hu k hk
    rw [hPpow E k]
    calc Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((T'.nbg m t').Th u)
        ≤ Analysis.cnormOn Set.univ k ((T'.nbg m t').Th u) :=
          Analysis.cnormOn_mono_set (Set.subset_univ _) k _
      _ = Analysis.cnorm k ((T'.nbg m t').Th u) := Analysis.cnormOn_univ k _
      _ ≤ ENNReal.ofReal (L ^ (E * ((k : ℝ) + 1))) :=
          Analysis.cnorm_le_of_forall_le fun w hw x ↦ (heraTh E hE u hu).2 k (hKx ▸ hk) w hw x
  have hOmC : ∀ E : ℝ, 4 / β + 20 ≤ E → ∀ u ∈ Icc (T'.pl.tIn m) t',
      ∀ k ≤ (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) * (2 * (T'.pl.P m).M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg m t').xc u)) k
        ((T'.nbg m t').Om u) ≤
        ENNReal.ofReal ((L ^ E) ^ (k + 1)) := by
    intro E hE u hu k hk
    rw [hPpow E k]
    exact BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw x hx ↦
      heraOm E hE u hu k (hKx ▸ hk) w hw x (hHP u hu x hx.2)
  have hUC : ∀ E : ℝ, 4 / β + 20 ≤ E → ∀ u ∈ Icc (T'.pl.tIn m) t',
      ∀ k ≤ (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) * (2 * (T'.pl.P m).M + 2), ∀ i : Fin 2,
      Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg m t').xc u)) k
        (fun x ↦ (T'.nbg m t').U u x i) ≤ ENNReal.ofReal ((L ^ E) ^ (k + 1)) := by
    intro E hE u hu k hk i
    rw [hPpow E k]
    exact BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw x hx ↦
      (heraU E hE u hu).2 i k (hKx ▸ hk) w hw x (hHP u hu x hx.2)
  have hHP34 : ∀ u ∈ Icc (T'.pl.tIn m) t', ∀ x, x ∈ Ring3D.halfPlane (3 * g.r₀ / 4) →
      T'.node m u + x ∈ g.halfPlane := by
    intro u hu x hx
    have h1 : |(T'.node m u) 1| ≤ ‖T'.node m u‖ := abs_apply_le_norm _ 1
    have := abs_le.mp h1
    have hx' : -(3 * g.r₀ / 4) < x 1 := hx
    change -g.r₀ < (T'.node m u + x) 1
    rw [PiLp.add_apply]
    linarith [hnode u hu]
  have hmu : ∀ u ∈ Icc (T'.pl.tIn m) t', |(T'.nbg m t').mu u| ≤ L ^ Cg (T'.pl.P m).β := by
    intro u hu
    rw [hβ]
    have hu0 : 0 ≤ u := htIn.trans hu.1
    have hd := hkin.nodes m hmk u ⟨hu.1, hu.2⟩ hu0
    have hV := (heraU (4 / β + 20) le_rfl u hu).1
    have hnv : ‖nodeVel (T'.nbg m t').xc u‖ ≤ L ^ (4 / β + 20) := by
      rcases eq_or_lt_of_le (hu.1.trans hu.2) with heq | hlt
      · have hcl : ∀ t : ℝ, max (min t t') (T'.pl.tIn m) = t' := fun t ↦ by cas
        have hs : Icc (T'.pl.tIn m) t' = {t'} := by rw [heq, Set.Icc_self]
        have hnot : ¬AccPt t' (𝓟 ({t'} : Set ℝ)) := by
          rw [accPt_iff_nhds]; push Not; exact ⟨Set.univ, Filter.univ_mem, fun y hy ↦ hy.2⟩
        have hxcc : (T'.nbg m t').xc = fun _ ↦ T'.node m t' := by
          funext t
          change T'.node m (max (min t t') (T'.pl.tIn m)) + (t - max (min t t') (T'.pl.tIn m)) •
            derivWithin (T'.node m) (Icc (T'.pl.tIn m) t') (max (min t t') (T'.pl.tIn m)) =
              T'.node m t'
          rw [hcl t, hs, derivWithin_zero_of_not_accPt hnot, smul_zero, add_zero]
        have : nodeVel (T'.nbg m t').xc u = 0 := by
          unfold nodeVel; rw [hxcc, derivWithin_fun_const]
        rw [this, norm_zero]; exact Real.rpow_nonneg hL0.le _
      · have hd' : HasDerivWithinAt (T'.nbg m t').xc (T'.Vlt m u (T'.nodeRel m u))
            (Icc (T'.pl.tIn m) t') u :=
          hd.congr (fun t ht ↦ hxcn t ht) (hxcn u hu)
        exact (backgroundRowsRing_above_s_unq_3_aux_nodeVel_le _ hlt htIn hu hd').trans hV
    have hrc : 7 * g.r₀ / 8 ≤ g.rc (T'.nbg m t').xc u := by
      change 7 * g.r₀ / 8 ≤ g.rad ((T'.nbg m t').xc u)
      rw [hxcn u hu]
      have h1 : |(T'.node m u) 1| ≤ ‖T'.node m u‖ := abs_apply_le_norm _ 1
      have := abs_le.mp h1
      change 7 * g.r₀ / 8 ≤ g.r₀ + (T'.node m u) 1
      linarith [hnode u hu]
    have hrcpos : 0 < g.rc (T'.nbg m t').xc u := by linarith
    have h1 : |(nodeVel (T'.nbg m t').xc u) 1| ≤ L ^ (4 / β + 20) :=
      (abs_apply_le_norm _ 1).trans hnv
    change |(nodeVel (T'.nbg m t').xc u) 1 / g.rc (T'.nbg m t').xc u| ≤ _
    rw [abs_div, abs_of_pos hrcpos, div_le_iff₀ hrcpos]
    have hP0 : 0 ≤ L ^ (4 / β + 20) := Real.rpow_nonneg hL0.le _
    have hexp : L ^ (4 / β + 22) = L ^ (4 / β + 20) * (L * L) := by
      have : L ^ (4 / β + 22) = L ^ (4 / β + 20) * L ^ (2 : ℝ) := by
        rw [← Real.rpow_add hL0]; ring_nf
      rw [this, Real.rpow_two, pow_two]
    have hmono : L ^ (4 / β + 22) ≤ L ^ Cg β := Real.rpow_le_rpow_of_exponent_le hL1 (hCg22 β)
    have hLr : 1 ≤ L * g.r₀ := by
      have := mul_le_mul_of_nonneg_right hr0iL hr.le
      rwa [inv_mul_cancel₀ hr.ne'] at this
    have hfac : 1 ≤ L * (L * g.r₀) * (7 / 8) := by
      have : 2 * 1 ≤ L * (L * g.r₀) := mul_le_mul hL2 hLr zero_le_one hL0.le
      linarith
    refine h1.trans ?_
    calc L ^ (4 / β + 20) = L ^ (4 / β + 20) * 1 := (mul_one _).symm
      _ ≤ L ^ (4 / β + 20) * (L * (L * g.r₀) * (7 / 8)) := mul_le_mul_of_nonneg_left hfac hP0
      _ = L ^ (4 / β + 22) * (7 * g.r₀ / 8) := by rw [hexp]; ring
      _ ≤ L ^ Cg β * g.rc (T'.nbg m t').xc u :=
          mul_le_mul hmono hrc (by positivity) (Real.rpow_nonneg hL0.le _)
  refine ⟨⟨fun u hu k hk ↦ ⟨hUC _ (hβ ▸ hCg4 β) u hu k hk, hThC _ (hβ ▸ hCg4 β) u hu k hk,
      hOmC _ (hβ ▸ hCg4 β) u hu k hk⟩, ?_, ⟨hr0L.trans hPge, hr0iL.trans hPge, hmu⟩⟩,
    fun u hu k hk ↦ ⟨hUC _ (by rw [hβ]) u hu k hk, hThC _ (by rw [hβ]) u hu k hk,
      hOmC _ (by rw [hβ]) u hu k hk⟩⟩
  · intro Kc hKP
    have hKpow : ∀ k : ℕ, Kc.P ^ (k + 1) = L ^ (Cg β * ((k : ℝ) + 1)) := fun k ↦ by
      rw [hKP, hPpow, hβ]
    have hsuppTh : ∀ u ∈ Icc (T'.pl.tIn m) t', tsupport ((T'.nbg m t').Th u) ⊆
        Metric.closedBall (0 : R2) (2 * g.R₀) := by
      intro u hu
      obtain ⟨⟨-, hθ0supp, -⟩, -, -⟩ := hbaseU u hu
      obtain ⟨-, hΓsupp, -⟩ := hGam (T'.node m u)
      rw [hThfun u hu]
      have hn := hnode u hu
      have hnr := hnRs u hu
      refine TowerEstimates.backgroundRows_above_aux_tsupp_add _ _ _ Metric.isClosed_closedBall
        (hΓsupp.trans (Metric.closedBall_subset_closedBall (by linarith))) ?_
      refine Layer.tsupport_finset_sum_subset _ _ _ fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · rw [hθ0fun u hu]; exact hθ0supp.trans (Metric.closedBall_subset_closedBall (by linarith))
      · exact (backgroundRowsRing_above_s_unq_3_aux_tsupp_translate _ _ _
            (hold i hip hi u hu).2.1).trans
          (Metric.closedBall_subset_closedBall (by linarith))
    have hsuppOm : ∀ u ∈ Icc (T'.pl.tIn m) t', tsupport ((T'.nbg m t').Om u) ⊆
        Metric.closedBall (0 : R2) (2 * g.R₀) := by
      intro u hu
      have hu' : u ∈ Icc (0 : ℝ) t' := ⟨htIn.trans hu.1, hu.2⟩
      obtain ⟨-, -, ⟨-, hω0supp, -⟩⟩ := hbaseU u hu
      obtain ⟨-, -, hom_supp⟩ := hst.2 u hu'
      rw [hOmfun u hu]
      have hn := hnode u hu
      have hnr := hnRs u hu
      have hxcu := hxc u hu'
      have hst0 : tsupport (T'.omSt u) ⊆ Metric.closedBall (0 : R2) (g.R₀ + ‖T'.xc u‖) := by
        refine hom_supp.trans fun y hy ↦ ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        calc ‖y‖ = ‖(y - T'.xc u) + T'.xc u‖ := by rw [sub_add_cancel]
          _ ≤ ‖y - T'.xc u‖ + ‖T'.xc u‖ := norm_add_le _ _
          _ ≤ g.R₀ + ‖T'.xc u‖ := by linarith
      refine TowerEstimates.backgroundRows_above_aux_tsupp_add _ _ _ Metric.isClosed_closedBall
        ((backgroundRowsRing_above_s_unq_3_aux_tsupp_translate _ _ _ hst0).trans
          (Metric.closedBall_subset_closedBall (by linarith))) ?_
      refine Layer.tsupport_finset_sum_subset _ _ _ fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · rw [hω0fun u hu]; exact hω0supp.trans (Metric.closedBall_subset_closedBall (by linarith))
      · exact (backgroundRowsRing_above_s_unq_3_aux_tsupp_translate _ _ _
            (hold i hip hi u hu).2.2.1).trans
          (Metric.closedBall_subset_closedBall (by linarith))
    refine ⟨hsuppTh, hsuppOm, fun u hu k hk ↦ ?_, fun u hu k hk ↦ ?_, fun u hu i k hk ↦ ?_⟩
    · rw [hKpow k]
      calc Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k ((T'.nbg m t').Th u)
          ≤ Analysis.cnormOn Set.univ k ((T'.nbg m t').Th u) :=
            Analysis.cnormOn_mono_set (Set.subset_univ _) k _
        _ = Analysis.cnorm k ((T'.nbg m t').Th u) := Analysis.cnormOn_univ k _
        _ ≤ ENNReal.ofReal (L ^ (Cg β * ((k : ℝ) + 1))) :=
            Analysis.cnorm_le_of_forall_le fun w hw x ↦
              (heraTh (Cg β) (hCg4 β) u hu).2 k (hKx ▸ hk) w hw x
    · rw [hKpow k]
      exact BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw x hx ↦
        heraOm (Cg β) (hCg4 β) u hu k (hKx ▸ hk) w hw x (hHP34 u hu x hx)
    · rw [hKpow k]
      exact BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw x hx ↦
        (heraU (Cg β) (hCg4 β) u hu).2 i k (hKx ▸ hk) w hw x (hHP34 u hu x hx)

/-- With the amplitude bound and `10/ψ₀ ≤ P`, `κ_c ≤ (log N)²`, the next rate of a recipe of layer
`m` is at most `6 N^(β/2) P`. -/
theorem sigmaNext_le_of_ampBound_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (Cr : ℝ → ℝ) (m : ℕ) (s : ℝ) (hm : 1 ≤ m)
    (hβ0 : 0 < (T.pl.P m).β) (hβ1 : (T.pl.P m).β ≤ 1 / 80)
    (hthr : ∀ β, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β) (hN : Real.exp 2 ≤ T.pl.N m)
    (hψ : 10 / (T.pl.P m).psi0 ≤ T.gaugeL Cr m) (hκ : κc ≤ Real.log (T.pl.N m) ^ 2) :
    ∀ R' : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s), T.IsKinOnRing m s R' →
    Layer.AmpBound (T.pl.P m) R' →
      (∀ u ∈ Icc (T.pl.tIn m) s, ‖T.pl.xiN m u‖ ≤ 6.5 / (T.pl.P m).psi0) →
      ∀ u ∈ Icc (T.pl.tIn m) s,
        Layer.sigmaNext κc Pr (T.pl.P m) R' (T.pl.N (m - 1)) u ≤
          6 * (T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cr m) := by
  intro R' hKin hA hstretch u hu
  have hm0 : m ≠ 0 := by omega
  have hNm : T.pl.N m = (T.pl.P m).N := by
    change (if m = 0 then T.pl.base.N0 else (T.pl.P m).N) = _; rw [ite_eq_right hm0]
  have hNpos : 0 < (T.pl.P m).N := (T.pl.P m).N_pos
  have hL2 : 2 ≤ Real.log (T.pl.N m) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hN
  have hL1 : 1 ≤ Real.log (T.pl.N m) := by linarith
  have hNm1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (2 : ℝ); linarith) hN
  have hG : T.gaugeL Cr m = Real.log (T.pl.N m) ^ Cr (T.pl.P m).β := by
    change Real.log (T.pl.P m).N ^ Cr (T.pl.P m).β = _; rw [hNm]
  have hCr : 3 ≤ Cr (T.pl.P m).β := by
    have h := hthr _ hβ0 hβ1
    have : 640 ≤ 8 / (T.pl.P m).β := by
      rw [le_div_iff₀ hβ0]; nlinarith
    linarith
  have hG3 : 4 * Real.log (T.pl.N m) ≤ T.gaugeL Cr m := by
    rw [hG]
    calc 4 * Real.log (T.pl.N m) ≤ Real.log (T.pl.N m) * Real.log (T.pl.N m) *
          Real.log (T.pl.N m) := by nlinarith
      _ = Real.log (T.pl.N m) ^ (3 : ℝ) := by cas
      _ ≤ Real.log (T.pl.N m) ^ Cr (T.pl.P m).β := Real.rpow_le_rpow_of_exponent_le hL1 hCr
  have hθp : 0 < (T.pl.P m).thetaPark := (T.pl.P m).thetaPark_pos
  have hseed : 0 < (T.pl.P m).thetaSeed := (T.pl.P m).thetaSeed_pos
  have hu' : u ∈ Icc (T.nbg m s).tIn (T.nbg m s).τ := hu
  obtain ⟨hg0, hg⟩ := hA u hu'
  have hg64 : Layer.NodeRecipeKin.growth R' u * (T.pl.P m).thetaSeed ≤
      36 * (T.pl.P m).thetaPark := by
    linarith
  obtain ⟨hw0, hw1⟩ := Layer.ramp_mem_Icc Pr (T.nbg m s).toBackground (T.pl.N (m - 1)) u
  have hΘ : |Layer.NodeRecipeKin.Theta R' (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
      (T.pl.P m).thetaSeed u| ≤
      36 * (T.pl.P m).thetaPark := by
    change |Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)) u * (T.pl.P m).thetaSeed *
        Layer.NodeRecipeKin.growth R' u| ≤ _
    have : 0 ≤ Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)) u := hw0
    rw [abs_of_nonneg (by positivity)]
    calc Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)) u * (T.pl.P m).thetaSeed *
          Layer.NodeRecipeKin.growth R' u
        ≤ 1 * ((T.pl.P m).thetaSeed * Layer.NodeRecipeKin.growth R' u) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hw1 (by positivity)
      _ ≤ 36 * (T.pl.P m).thetaPark := by rw [one_mul, mul_comm]; exact hg64
  have hξ : ‖R'.xiN u‖ ≤ 6.5 / (T.pl.P m).psi0 := by rw [← hKin.xiN_eq u hu]; exact hstretch u hu
  have hA' : Layer.NodeRecipeKin.Agrad R' (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
      (T.pl.P m).thetaSeed u ≤
      36 * (T.pl.P m).thetaPark * ((T.pl.P m).N * (6.5 / (T.pl.P m).psi0)) := by
    change |Layer.NodeRecipeKin.Theta R' _ _ u| * ‖(T.pl.P m).N • R'.xiN u‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hNpos.le]
    exact mul_le_mul hΘ (mul_le_mul_of_nonneg_left hξ hNpos.le) (by positivity) (by positivity)
  have hθN : (T.pl.P m).thetaPark * (T.pl.P m).N = (T.pl.P m).N ^ (T.pl.P m).β := by
    unfold Layer.LayerParams.thetaPark; rw [← Real.rpow_add_one hNpos.ne']; congr 1; ring
  have hψ' : 6.5 / (T.pl.P m).psi0 ≤ 0.65 * T.gaugeL Cr m := by
    calc
      6.5 / (T.pl.P m).psi0 = 0.65 * (10 / (T.pl.P m).psi0) := by ring
      _ ≤ 0.65 * T.gaugeL Cr m := mul_le_mul_of_nonneg_left hψ (by norm_num)
  have hAbd : Layer.NodeRecipeKin.Agrad R' (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
      (T.pl.P m).thetaSeed u ≤
      36 * (T.pl.P m).N ^ (T.pl.P m).β * (0.65 * T.gaugeL Cr m) := by
    calc Layer.NodeRecipeKin.Agrad R' (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed u
        ≤ 36 * (T.pl.P m).thetaPark * ((T.pl.P m).N * (6.5 / (T.pl.P m).psi0)) := hA'
      _ = 36 * ((T.pl.P m).thetaPark * (T.pl.P m).N) * (6.5 / (T.pl.P m).psi0) := by ring
      _ = 36 * (T.pl.P m).N ^ (T.pl.P m).β * (6.5 / (T.pl.P m).psi0) := by rw [hθN]
      _ ≤ 36 * (T.pl.P m).N ^ (T.pl.P m).β * (0.65 * T.gaugeL Cr m) := by
          exact mul_le_mul_of_nonneg_left hψ' (by positivity)
  have hA0 : 0 ≤ Layer.NodeRecipeKin.Agrad R' (T.pl.P m).N
      (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
      (T.pl.P m).thetaSeed u := by
    unfold Layer.NodeRecipeKin.Agrad; positivity
  have hκA : κc * Layer.NodeRecipeKin.Agrad R' (T.pl.P m).N
      (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
      (T.pl.P m).thetaSeed u ≤
      (6 * (T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cr m)) ^ 2 := by
    rcases le_or_gt κc 0 with hk | _
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hk hA0) (by positivity)
    have h1 : κc * Layer.NodeRecipeKin.Agrad R' (T.pl.P m).N
        (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1))) (T.pl.P m).thetaSeed u ≤
        Real.log (T.pl.N m) ^ 2 * (36 * (T.pl.P m).N ^ (T.pl.P m).β * (0.65 * T.gaugeL Cr m)) :=
      mul_le_mul hκ hAbd hA0 (by positivity)
    have h2 : (6 * (T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cr m)) ^ 2 =
        36 * T.pl.N m ^ (T.pl.P m).β * T.gaugeL Cr m ^ 2 := by
      have e2 : (T.pl.N m ^ ((T.pl.P m).β / 2)) ^ 2 = T.pl.N m ^ (T.pl.P m).β := by cas
      rw [mul_pow, mul_pow, e2]; ring
    rw [h2, hNm]
    have hG0 : 0 ≤ T.gaugeL Cr m := by linarith
    have hG3' : Real.log (T.pl.N m) ^ 2 * 2 ≤ T.gaugeL Cr m := by
      rw [hG]
      calc Real.log (T.pl.N m) ^ 2 * 2 ≤
            Real.log (T.pl.N m) ^ 2 * Real.log (T.pl.N m) := mul_le_mul_of_nonneg_left
            hL2 (sq_nonneg _)
        _ = Real.log (T.pl.N m) ^ (3 : ℝ) := by cas
        _ ≤ Real.log (T.pl.N m) ^ Cr (T.pl.P m).β := Real.rpow_le_rpow_of_exponent_le hL1 hCr
    have h3 : Real.log (T.pl.N m) ^ 2 * (0.65 * T.gaugeL Cr m) ≤ T.gaugeL Cr m ^ 2 := by
      nlinarith [hG3', hG0, sq_nonneg (Real.log (T.pl.N m))]
    calc κc * Layer.NodeRecipeKin.Agrad R' (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed u
        ≤ Real.log (T.pl.N m) ^ 2 *
          (36 * (T.pl.P m).N ^ (T.pl.P m).β * (0.65 * T.gaugeL Cr m)) := h1
      _ = 36 * (T.pl.P m).N ^ (T.pl.P m).β *
          (Real.log (T.pl.N m) ^ 2 * (0.65 * T.gaugeL Cr m)) := by ring
      _ ≤ 36 * (T.pl.P m).N ^ (T.pl.P m).β * T.gaugeL Cr m ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
  unfold Layer.sigmaNext
  calc Real.sqrt (κc * Layer.NodeRecipeKin.Agrad R' (T.pl.P m).N
      (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1))) (T.pl.P m).thetaSeed u)
      ≤ Real.sqrt ((6 * (T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cr m)) ^ 2) :=
        Real.sqrt_le_sqrt hκA
    _ = 6 * (T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cr m) := Real.sqrt_sq (by
        have : 0 ≤ T.gaugeL Cr m := by linarith
        have : 0 ≤ T.pl.N m ^ ((T.pl.P m).β / 2) := Real.rpow_nonneg (by linarith) _
        positivity)

end Tower
end EulerBlowup.Ring
