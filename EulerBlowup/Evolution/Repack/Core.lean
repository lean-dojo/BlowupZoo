/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.HistoryDict
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave
import EulerBlowup.Evolution.PDE.BackgroundRows.Propagators
import EulerBlowup.Evolution.StageLaws.RecipeSmooth
import EulerBlowup.TowerData.CentreWeight

import EulerBlowup.Evolution.Repack.Kinematics
import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore.Repack
import CAS.CEGA
public import EulerBlowup.Evolution.StageLaws.InitialRun

/-!
# Repacking a solved step into the tower data

A solution of the tower equation on a short step after the end of a partial run repacks into tower
data that extend the run (`local_step_repack_core`). The stirrer, the stream function and the split
of the background are read back from the solution.
-/

public section

-- `local_step_repack_core` and the lemmas of its proof run past the default limit of 1,500 lines.
set_option linter.style.longFile 1800

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer
open BoussinesqBlowup.Evolution.Tower
    (PhaseData PhaseBox pNorm dPu dPC dHold slowOf svOf PsiProf dPsiS dPsiC)

/-- The stream profile `-(a η(|x|) |x|² / 2)` is smooth and vanishes outside the core disc. -/
private theorem local_step_repack_core_aux_psiT {g : RingGeom} (F : Frame g) (a : ℝ) :
    ContDiff ℝ ∞ (fun x : R2 ↦ -(a * F.rbase.η ‖x‖ * ‖x‖ ^ 2 / 2)) ∧
      ∀ x : R2, g.R₀ ≤ ‖x‖ → -(a * F.rbase.η ‖x‖ * ‖x‖ ^ 2 / 2) = 0 := by
  refine ⟨(((contDiff_const.mul (lawW_reg_aux_eta_smooth F)).mul (contDiff_norm_sq ℝ)).div_const
      _).neg, fun x hx ↦ ?_⟩
  rw [F.rbase.η_zero _ hx]; ring

/-- The planar curl commutes with translation. -/
private theorem local_step_repack_core_aux_curl_shift (v : R2 → R2) (c y : R2) :
    curl2 (fun z ↦ v (z - c)) y = curl2 v (y - c) := by
  unfold curl2
  rw [congrFun (Layer.pd_comp_sub_const (fun z ↦ v z 1) c _) y,
      congrFun (Layer.pd_comp_sub_const (fun z ↦ v z 0) c _) y]

/-- Fields that agree on an open set have the same curl there. -/
private theorem local_step_repack_core_aux_curl_congr {u v : R2 → R2} {U : Set R2} (hU : IsOpen U)
    (h : EqOn u v U) :
    ∀ y ∈ U, curl2 u y = curl2 v y := by
  intro y hy
  have hev : ∀ j : Fin 2, (fun z ↦ u z j) =ᶠ[𝓝 y] fun z ↦ v z j := fun j ↦
    Filter.eventuallyEq_of_mem (hU.mem_nhds hy) fun z hz ↦ by simp only [h hz]
  unfold curl2 pd; rw [(hev 1).fderiv_eq, (hev 0).fderiv_eq]

/-- A function vanishing farther than `R` from `c` has topological support in `closedBall c R`. -/
private theorem tsupport_subset_closedBall_of_eq_zero {f : R2 → ℝ} {c : R2} {R : ℝ}
    (h : ∀ y, R < ‖y - c‖ → f y = 0) : tsupport f ⊆ closedBall c R :=
  closure_minimal (Function.support_subset_iff'.2 fun y hy ↦ h y (by simpa [dist_eq_norm] using hy))
    isClosed_closedBall

/-- The disc of radius `2 R₀` around the core centre lies in the half-plane. -/
private theorem mem_halfPlane_of_norm_le {g : RingGeom} {y : R2} (hy : ‖y‖ ≤ 2 * g.R₀) :
    y ∈ g.halfPlane :=
  (show -g.r₀ < -(3 * g.r₀ / 4) by linarith [g.r₀_pos]).trans
    (g.closedBall_two_R₀_subset (mem_closedBall_zero_iff.2 hy))

/-- A smooth function supported in the core disc around an admissible node is admissible. -/
private theorem admSrc_of_tsupport_subset_closedBall {g : RingGeom} {f : R2 → ℝ} {c : R2}
    (hc : g.NodeOK c) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall c g.R₀) :
    Ring3D.AdmSrc g.r₀ f := by
  refine ⟨hf, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport f) hs,
    fun y hy ↦ mem_halfPlane_of_norm_le ?_⟩
  have h := hs hy
  rw [mem_closedBall, dist_eq_norm] at h
  have hc' : ‖c‖ ≤ g.R₀ / 2 := hc
  linarith [norm_le_insert' y c, g.R₀_pos]

/-- The steering velocity is the stream velocity of the admissible `-(υ r_c η |y - x_c|² / 2)`. -/
private theorem local_step_repack_core_aux_stream {g : RingGeom} (F : Frame g)
    (Z : ℝ → E F) (υ : ℝ → ℝ)
    (s : ℝ) (hxc : g.NodeOK (xcOf F Z s)) :
    let Ψ : R2 → ℝ := fun y ↦ -(υ s * g.rad (xcOf F Z s) * F.rbase.η ‖y -
      xcOf F Z s‖ * ‖y - xcOf F Z s‖ ^ 2 / 2)
    (∀ y, vStAt F Z υ s y = Ring3D.streamVel g.r₀ Ψ y) ∧ ContDiff ℝ ∞ Ψ ∧
      (∀ y, g.R₀ < ‖y - xcOf F Z s‖ → Ψ y = 0) ∧ tsupport Ψ ⊆ closedBall (xcOf F Z s) g.R₀ ∧
      Ring3D.AdmSrc g.r₀ Ψ ∧ closedBall (xcOf F Z s) g.R₀ ⊆ g.halfPlane ∧
      (∀ y, y ∉ g.halfPlane → g.R₀ < ‖y - xcOf F Z s‖) := by
  intro Ψ
  obtain ⟨hT, hT0⟩ := local_step_repack_core_aux_psiT F (υ s * g.rad (xcOf F Z s))
  have hΨs : ContDiff ℝ ∞ Ψ := hT.comp (contDiff_id.sub contDiff_const)
  have hzero : ∀ y, g.R₀ < ‖y - xcOf F Z s‖ → Ψ y = 0 := fun y hy ↦ hT0 _ hy.le
  have hsupp := tsupport_subset_closedBall_of_eq_zero hzero
  have hxc' : ‖xcOf F Z s‖ ≤ g.R₀ / 2 := hxc
  have hball : closedBall (xcOf F Z s) g.R₀ ⊆ g.halfPlane := fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm] at hy
    exact mem_halfPlane_of_norm_le (by linarith [norm_le_insert' y (xcOf F Z s), g.R₀_pos])
  refine ⟨fun y ↦ ?_, hΨs, hzero, hsupp, admSrc_of_tsupport_subset_closedBall hxc hΨs hsupp, hball,
    fun y hy ↦ not_le.1 fun h ↦ hy (hball (by rwa [mem_closedBall, dist_eq_norm]))⟩
  have hr : g.rad (xcOf F Z s) + (y - xcOf F Z s) 1 = Ring3D.rr g.r₀ y := by
    change g.r₀ + (xcOf F Z s) 1 + (y - xcOf F Z s) 1 = g.r₀ + y 1
    rw [PiLp.sub_apply]; ring
  have hpg : perpGrad (fun x : R2 ↦ -(υ s * g.rad (xcOf F Z s) * F.rbase.η ‖x‖ * ‖x‖ ^ 2 / 2))
      (y - xcOf F Z s) = perpGrad Ψ y := by
    unfold perpGrad
    rw [congrFun (Layer.pd_comp_sub_const (fun x : R2 ↦
        -(υ s * g.rad (xcOf F Z s) * F.rbase.η ‖x‖ * ‖x‖ ^ 2 / 2)) _ _) _,
      congrFun (Layer.pd_comp_sub_const (fun x : R2 ↦
        -(υ s * g.rad (xcOf F Z s) * F.rbase.η ‖x‖ * ‖x‖ ^ 2 / 2)) _ _) _]
  unfold vStAt vSt Ring3D.streamVel
  rw [hr, hpg, neg_smul]

/-- On the half-plane the steering velocity is the velocity law applied to its vorticity. -/
private theorem local_step_repack_core_aux_steerK {g : RingGeom} (F : Frame g)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Z : ℝ → E F)
    (υ : ℝ → ℝ) (s : ℝ) (hxc : g.NodeOK (xcOf F Z s)) :
    ∀ y ∈ g.halfPlane, vStAt F Z υ s y = Kop (omStAt F Z υ s) y := by
  obtain ⟨hv, hΨs, hzero, -, hadm, -, hout⟩ := local_step_repack_core_aux_stream F Z υ s hxc
  set Ψ : R2 → ℝ := fun y ↦
      -(υ s * g.rad (xcOf F Z s) * F.rbase.η ‖y - xcOf F Z s‖ * ‖y - xcOf F Z s‖ ^ 2 / 2)
  set f₀ : R2 → ℝ := fun y ↦ -((Ring3D.rr g.r₀ y)⁻¹ * Ring3D.Lop g.r₀ Ψ y) with hf₀
  have hH : IsOpen g.halfPlane := Ring3D.s_cyl_4_aux_ce_open g.r₀
  have hE : IsOpen {y : R2 | g.R₀ < ‖y - xcOf F Z s‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hpd : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i Ψ) := fun i ↦ PDE.contDiff_top_partialDeriv hΨs
  have hpd0 : ∀ i : Fin 2, ∀ y ∈ {y : R2 | g.R₀ < ‖y - xcOf F Z s‖}, pd i Ψ y = 0 := fun i ↦
    pd_eq_zero_of_eqOn_zero hE hzero i
  have hpd00 : ∀ i j : Fin 2, ∀ y ∈ {y : R2 | g.R₀ < ‖y - xcOf F Z s‖}, pd i (pd j Ψ) y = 0 :=
    fun i j ↦ pd_eq_zero_of_eqOn_zero hE (hpd0 j) i
  have hrr : ContDiffOn ℝ ∞ (fun y : R2 ↦ (Ring3D.rr g.r₀ y)⁻¹) g.halfPlane :=
    (contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).contDiffOn.inv
      fun y (hy : -g.r₀ < y 1) ↦ (show (0 : ℝ) < g.r₀ + y 1 by linarith).ne'
  have hLH : ContDiffOn ℝ ∞ (Ring3D.Lop g.r₀ Ψ) g.halfPlane := by
    change ContDiffOn ℝ ∞ (fun x ↦
        pd 1 (pd 1 Ψ) x - (Ring3D.rr g.r₀ x)⁻¹ * pd 1 Ψ x + pd 0 (pd 0 Ψ) x) g.halfPlane
    exact (((PDE.contDiff_top_partialDeriv (hpd 1)).contDiffOn.sub (hrr.mul (hpd 1).contDiffOn)).add
      (PDE.contDiff_top_partialDeriv (hpd 0)).contDiffOn)
  have hf0E : ∀ y ∈ {y : R2 | g.R₀ < ‖y - xcOf F Z s‖}, f₀ y = 0 := fun y hy ↦ by
    simp only [hf₀, Ring3D.Lop, hpd00 1 1 y hy, hpd00 0 0 y hy, hpd0 1 y hy, mul_zero,
        sub_zero, add_zero, neg_zero]
  have hf0s : ContDiff ℝ ∞ f₀ := contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hy : y ∈ g.halfPlane
    · exact ((hrr.mul hLH).neg y hy).contDiffAt (hH.mem_nhds hy)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hE.mem_nhds (hout y hy)) hf0E)
  have hf0adm : Ring3D.AdmSrc g.r₀ f₀ :=
    admSrc_of_tsupport_subset_closedBall hxc hf0s (tsupport_subset_closedBall_of_eq_zero hf0E)
  have hstreamE : ∀ z ∈ {y : R2 | g.R₀ < ‖y - xcOf F Z s‖}, Ring3D.streamVel g.r₀ Ψ z =
      (fun _ ↦ (0 : R2)) z := fun z hz ↦ by
    simp [Ring3D.streamVel, perpGrad, hpd0 1 z hz, hpd0 0 z hz]
  have hom : omStAt F Z υ s = f₀ := funext fun y ↦ by
    change curl2 (vSt F (υ s) (g.rad (xcOf F Z s))) (y - xcOf F Z s) = f₀ y
    rw [← local_step_repack_core_aux_curl_shift, show (fun z ↦
      vSt F (υ s) (g.rad (xcOf F Z s)) (z - xcOf F Z s)) = Ring3D.streamVel g.r₀ Ψ from funext hv]
    by_cases hy : y ∈ g.halfPlane
    · rw [← local_step_repack_core_aux_curl_congr hH (fun z hz ↦ hK.rep Ψ hadm z hz) y hy]
      exact hK.curl_eq f₀ hf0adm y hy
    · rw [local_step_repack_core_aux_curl_congr hE hstreamE y (hout y hy), hf0E y (hout y hy)]
      simp [curl2, pd]
  intro y hy
  rw [hom, hv y]
  exact (hK.rep Ψ hadm y hy).symm

/-- The steering fields are the ring stirrer and its vorticity, supported in the core disc. -/
private theorem local_step_repack_core_aux_steerAlong {g : RingGeom} (F : Frame g) (ηc : ℝ → ℝ)
    (hη : ∀ r : ℝ, 0 ≤ r → F.rbase.η r = ηc (r / g.R₀))
    (Z : ℝ → E F) (υ : ℝ → ℝ) (s : ℝ) (hxc : g.NodeOK (xcOf F Z s)) (xcf : ℝ → R2) (ψf : ℝ → ℝ)
    (hx : xcf s = xcOf F Z s) (hψ : deriv ψf s = υ s) :
    (vStAt F Z υ s = ReducedSystem.vSt g ηc xcf ψf s) ∧
    (omStAt F Z υ s = vorPhi (ReducedSystem.vSt g ηc xcf ψf s)) ∧
      tsupport (omStAt F Z υ s) ⊆ closedBall (xcf s) g.R₀ := by
  obtain ⟨hv, -, hzero, -, -, -, -⟩ := local_step_repack_core_aux_stream F Z υ s hxc
  have h1 : vStAt F Z υ s = ReducedSystem.vSt g ηc xcf ψf s := by
    funext y; rw [hv y]
    change _ = Ring3D.streamVel g.r₀ (ReducedSystem.PsiSt g ηc xcf ψf s) y
    congr 1; funext y
    change _ = -(deriv ψf s) * g.rad (xcf s) * (ηc (‖y - xcf s‖ / g.R₀) * ‖y - xcf s‖ ^ 2 / 2)
    rw [hψ, hx, ← hη _ (norm_nonneg _)]; ring
  have h2 : omStAt F Z υ s = vorPhi (ReducedSystem.vSt g ηc xcf ψf s) := by
    rw [← h1]; funext y
    exact (local_step_repack_core_aux_curl_shift (vSt F (υ s) (g.rad (xcOf F Z s)))
      (xcOf F Z s) y).symm
  refine ⟨h1, h2, ?_⟩
  have hE : IsOpen {y : R2 | g.R₀ < ‖y - xcOf F Z s‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hstreamE : ∀ z ∈ {y : R2 | g.R₀ < ‖y - xcOf F Z s‖}, vStAt F Z υ s z =
      (fun _ ↦ (0 : R2)) z := fun z hz ↦ by
    simp [hv z, Ring3D.streamVel, perpGrad, pd_eq_zero_of_eqOn_zero hE hzero _ z hz]
  rw [hx]
  refine tsupport_subset_closedBall_of_eq_zero fun y hy ↦ ?_
  change curl2 (vSt F (υ s) (g.rad (xcOf F Z s))) (y - xcOf F Z s) = 0
  rw [← local_step_repack_core_aux_curl_shift,
    show (fun z ↦ vSt F (υ s) (g.rad (xcOf F Z s)) (z - xcOf F Z s)) = vStAt F Z υ s from rfl,
    local_step_repack_core_aux_curl_congr hE hstreamE y hy]
  simp [curl2, pd]

/-- Derivatives within a set of the first rows of a state path, component by component. -/
private theorem local_step_repack_core_aux_compR {g : RingGeom} (F : Frame g)
    (f : ℝ → E F) (f' : E F)
    (s : Set ℝ) (t : ℝ)
    (h : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun r ↦ (f r).1) f'.1 s t ∧ HasDerivWithinAt (fun r ↦ (f r).2.1) f'.2.1 s t ∧
    HasDerivWithinAt (fun r ↦ (f r).2.2.1) f'.2.2.1 s t ∧
    HasDerivWithinAt (fun r ↦ (f r).2.2.2.1) f'.2.2.2.1 s t ∧
    (∀ j : Fin (F.k + 2), HasDerivWithinAt (fun r ↦ (f r).2.2.2.2.1 j) (f'.2.2.2.2.1 j) s t) := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t h
  have h2 := (ContinuousLinearMap.snd ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t h
  have h21 := (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t h2
  have h22 := (ContinuousLinearMap.snd ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t h2
  have h221 := (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t h22
  have h222 := (ContinuousLinearMap.snd ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t h22
  have h2221 := (ContinuousLinearMap.fst ℝ R2 _).hasFDerivAt.comp_hasDerivWithinAt t h222
  have h2222 := (ContinuousLinearMap.snd ℝ R2 _).hasFDerivAt.comp_hasDerivWithinAt t h222
  have h22221 :=
    (ContinuousLinearMap.fst ℝ (Fin (F.k + 2) → R2) _).hasFDerivAt.comp_hasDerivWithinAt t h2222
  exact ⟨h1, h21, h221, h2221, fun j ↦ (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (F.k + 2) ↦ R2) j).hasFDerivAt.comp_hasDerivWithinAt t h22221⟩

/-- A primitive of `w` on `[0, t₀]` with derivative `w` on `[t₀, t₁]` is one on `[0, t₁]`. -/
private theorem eq_integral_of_hasDerivWithinAt {q w : ℝ → ℝ} {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀)
    (h0 : ∀ s ∈ Icc 0 t₀, q s = ∫ τ in (0 : ℝ)..s, w τ) (hint : IntervalIntegrable w volume 0 t₀)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hq : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt q (w t) (Icc t₀ t₁) t) :
    ∀ s ∈ Icc 0 t₁, q s = ∫ τ in (0 : ℝ)..s, w τ := by
  intro s hs
  by_cases hle : s ≤ t₀
  · exact h0 s ⟨hs.1, hle⟩
  have hts : t₀ ≤ s := (not_le.1 hle).le
  have hsub : Icc t₀ s ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hs.2
  rw [← intervalIntegral.integral_add_adjacent_intervals hint
    ((hw.mono hsub).intervalIntegrable_of_Icc hts), ← h0 t₀ ⟨ht₀, le_rfl⟩,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hts
      (fun t ht ↦ (hq t (hsub ht)).continuousWithinAt.mono hsub)
      (fun t ht ↦ (hq t (hsub (Ioo_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hs.2))))
      ((hw.mono hsub).intervalIntegrable_of_Icc hts)]
  ring

/-- The full gradient at a node is the layer gradient plus the rate times the steering gradient. -/
private theorem local_step_repack_core_aux_Dsplit {g : RingGeom} (F : Frame g)
    (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (f : ℝ → E F) (υ : ℝ → ℝ) (t : ℝ)
    (hsl : ∀ n, n ≤ F.k + 1 →
      ∀ q : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ (bg F Kop Pr κc ops f υ n).U t x q)
      (Metric.ball 0 (g.r₀ / 2)))
    (hNt : g.NodeOK (xcOf F f t) ∧ ∀ j : Fin (F.k + 2), g.NodeOK (nodeOf F f j t)) :
    ∀ i : Fin (F.k + 1), Dfull F Kop Pr κc ops f υ t i =
      nodeGrads F Kop Pr κc ops f υ t i +
        υ t • vStGrad F (g.rad (xcOf F f t)) (nodeN F f (i.val + 1) t - xcOf F f t) := by
  set N : ℕ → R2 := fun n ↦ nodeN F f n t
  set cst : ℕ → R2 := fun n ↦ nodeVelOf F f υ n (fieldsUpTo F Kop Pr κc ops f υ n) t
  have hNok : ∀ n, ‖N n‖ ≤ g.R₀ / 2 := fun n ↦ by
    change g.NodeOK (nodeN F f n t)
    unfold nodeN
    split_ifs with h
    · exact hNt.2 ⟨n, h⟩
    · exact hNt.2 ⟨0, by omega⟩
  have hNin : ∀ a c : ℕ, N a - N c ∈ Metric.ball (0 : R2) (g.r₀ / 2) := fun a c ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [norm_sub_le (N a) (N c), hNok a, hNok c, g.R₀_le, g.r₀_pos]
  have hU : ∀ n, n ≤ F.k + 1 → ∀ x ∈ Metric.ball (0 : R2) (g.r₀ / 2),
      DifferentiableAt ℝ (fun x ↦ (bg F Kop Pr κc ops f υ n).U t x) x := fun n hn x hx ↦
    ((contDiffOn_euclidean.2 (hsl n hn)).differentiableOn (by simp) x hx).differentiableAt
      (Metric.isOpen_ball.mem_nhds hx)
  have hUeq : ∀ n x, (bg F Kop Pr κc ops f υ n).U t x = vStAt F f υ t (N n + x) +
      ∑ i : Fin n, (fieldOf F Kop Pr κc ops f υ i.val).v t (N n + x - N i.val) - cst n :=
    fun n x ↦ Cof_deriv_along_aux_U F Kop Pr κc ops f υ n t x
  have hvSt : ∀ a : ℕ, DifferentiableAt ℝ (vStAt F f υ t) (N a) := by
    intro a
    have heq : vStAt F f υ t = fun y ↦ (bg F Kop Pr κc ops f υ 0).U t (y - N 0) + cst 0 := by cas
    rw [heq]
    exact ((hU 0 (by omega) _ (hNin a 0)).comp (N a) (differentiableAt_id.sub_const _)).add_const _
  have hv : ∀ a m : ℕ, m < F.k + 1 →
      DifferentiableAt ℝ ((fieldOf F Kop Pr κc ops f υ m).v t) (N a - N m) := by
    intro a m hm
    have heq : (fieldOf F Kop Pr κc ops f υ m).v t = fun y ↦
        (bg F Kop Pr κc ops f υ (m + 1)).U t (y - (N (m + 1) - N m)) -
          (bg F Kop Pr κc ops f υ m).U t y + (cst (m + 1) - cst m) := by
      funext y
      rw [hUeq, hUeq, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last,
        show N (m + 1) + (y - (N (m + 1) - N m)) = N m + y by abel, add_sub_cancel_left]
      abel
    rw [heq]
    refine (((hU (m + 1) (by omega) (N a - N m - (N (m + 1) - N m)) ?_).comp (N a - N m)
      (differentiableAt_id.sub_const _)).sub (hU m (by omega) _ (hNin a m))).add_const _
    rw [show N a - N m - (N (m + 1) - N m) = N a - N (m + 1) by abel]
    exact hNin a (m + 1)
  intro i
  have hsum : HasFDerivAt (fun x ↦ vStAt F f υ t (N (i.val + 1) + x) +
      ∑ m : Fin (i.val + 1), (fieldOf F Kop Pr κc ops f υ m.val).v t (N (i.val + 1) + x - N m.val)
        - cst (i.val + 1))
      (fderiv ℝ (vStAt F f υ t) (N (i.val + 1)) +
        ∑ m : Fin (i.val + 1), fderiv ℝ ((fieldOf F Kop Pr κc ops f υ m.val).v t)
          (N (i.val + 1) - N m.val)) 0 := by
    refine (HasFDerivAt.add ?_ (HasFDerivAt.fun_sum fun m _ ↦ ?_)).sub_const _
    · have h : HasFDerivAt (vStAt F f υ t) (fderiv ℝ (vStAt F f υ t) (N (i.val + 1) + 0))
          (N (i.val + 1) + 0) := by
        rw [add_zero]; exact (hvSt _).hasFDerivAt
      simpa [Function.comp_def] using
        h.comp (0 : R2) ((hasFDerivAt_id (0 : R2)).const_add (N (i.val + 1)))
    · have h : HasFDerivAt ((fieldOf F Kop Pr κc ops f υ m.val).v t)
          (fderiv ℝ ((fieldOf F Kop Pr κc ops f υ m.val).v t) (N (i.val + 1) + 0 - N m.val))
            (N (i.val + 1) + 0 - N m.val) := by
        rw [add_zero]; exact (hv _ m.val (by omega)).hasFDerivAt
      simpa [Function.comp_def] using h.comp (0 : R2)
        (((hasFDerivAt_id (0 : R2)).const_add (N (i.val + 1))).sub_const (N m.val))
  unfold Dfull
  rw [show (bg F Kop Pr κc ops f υ (i.val + 1)).U t = _ from funext fun x ↦ hUeq _ x, hsum.fderiv,
    Cof_deriv_along_aux_vStAt F f υ t (N (i.val + 1)) (hvSt _), add_comm]
  rfl

/-- Derivatives within a set of the layer rows of a state path, component by component. -/
private theorem local_step_repack_core_aux_compL {g : RingGeom} (F : Frame g)
    (f : ℝ → E F) (f' : E F)
    (s : Set ℝ) (t : ℝ)
    (h : HasDerivWithinAt f f' s t) (i : Fin (F.k + 1)) :
    HasDerivWithinAt (fun r ↦ ((f r).2.2.2.2.2 i).1) (f'.2.2.2.2.2 i).1 s t ∧
    HasDerivWithinAt (fun r ↦ ((f r).2.2.2.2.2 i).2.1) (f'.2.2.2.2.2 i).2.1 s t ∧
    HasDerivWithinAt (fun r ↦ ((f r).2.2.2.2.2 i).2.2) (f'.2.2.2.2.2 i).2.2 s t := by
  have h2 := (ContinuousLinearMap.snd ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t h
  have h22 := (ContinuousLinearMap.snd ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t h2
  have h222 := (ContinuousLinearMap.snd ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t h22
  have h2222 := (ContinuousLinearMap.snd ℝ R2 _).hasFDerivAt.comp_hasDerivWithinAt t h222
  have h22222 :=
    (ContinuousLinearMap.snd ℝ (Fin (F.k + 2) → R2) _).hasFDerivAt.comp_hasDerivWithinAt t h2222
  have hi := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun j : Fin (F.k + 1) ↦ Analysis.Poly (F.P (j.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2))
      i).hasFDerivAt.comp_hasDerivWithinAt t h22222
  have hi1 := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivWithinAt t hi
  have hi2 := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivWithinAt t hi
  have hi21 := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivWithinAt t hi2
  have hi22 := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivWithinAt t hi2
  exact ⟨hi1, hi21, hi22⟩

/-- The layer rows of the history of the repacked tower are the layer rows of the solution. -/
private theorem local_step_repack_core_aux_histRead {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T T' T'' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (H : ℝ) (t₀ δ' : ℝ) (f : ℝ → E (frameOf T b k pn H))
    (htT : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m)
    (hT0 : ∀ m, m ≤ k + 1 → 0 ≤ T.pl.tIn m) (hTle : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ t₀)
    (hist : ∀ s ∈ Icc 0 t₀, f s = historyOf T T' b k pn H s)
    (hkc : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₀, ∀ t' ∈ Icc (T'.pl.tIn m) t₀,
      IsUnit (T'.pl.Phi m s (T'.pl.tIn m)) ∧
      T'.pl.Phi m t' s = (T'.pl.Phi m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Phi m s (T'.pl.tIn m))) ∧
      IsUnit (T'.pl.Rhat m s (T'.pl.tIn m)) ∧
      T'.pl.Rhat m t' s = (T'.pl.Rhat m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Rhat m s (T'.pl.tIn m))))
    (hX_le : ∀ m t, t ≤ t₀ → T''.pl.X m t = T'.pl.X m t)
    (hX_f : ∀ (i : Fin (k + 1)), ∀ t ∈ Ioc t₀ (t₀ + δ'), ∀ x,
      T''.pl.X (i.val + 1) t x = Analysis.Poly.eval (XtOf (frameOf T b k pn H) f i t) x)
    (hPhi_le : ∀ m t s, t ≤ t₀ → s ≤ t₀ → T''.pl.Phi m t s = T'.pl.Phi m t s ∧
      T''.pl.Rhat m t s = T'.pl.Rhat m t s)
    (hPhi_f : ∀ (i : Fin (k + 1)) (t s : ℝ), ¬ (t ≤ t₀ ∧ s ≤ t₀) →
      T''.pl.Phi (i.val + 1) t s =
        (YOf (frameOf T b k pn H) f i (max t (T.pl.tIn (i.val + 1)))).comp
          (Ring.inverse (YOf (frameOf T b k pn H) f i (max s (T.pl.tIn (i.val + 1))))) ∧
      T''.pl.Rhat (i.val + 1) t s =
        (YROf (frameOf T b k pn H) f i (max t (T.pl.tIn (i.val + 1)))).comp
          (Ring.inverse (YROf (frameOf T b k pn H) f i (max s (T.pl.tIn (i.val + 1)))))) :
    ∀ (i : Fin (k + 1)), ∀ s ∈ Icc 0 (t₀ + δ'),
      ((historyOf T T'' b k pn H s).2.2.2.2.2 i) = ((f s).2.2.2.2.2 i) := by
  intro i s hs
  have hm : i.val + 1 ≤ k + 1 := by omega
  have htIn' : T'.pl.tIn (i.val + 1) = T.pl.tIn (i.val + 1) := htT _ (by omega)
  by_cases hle : s ≤ t₀
  · have hmx : max s (T.pl.tIn (i.val + 1)) ≤ t₀ := max_le hle (hTle _ hm)
    simp only [hist s ⟨hs.1, hle⟩, historyOf, hX_le _ _ hmx, (hPhi_le _ _ _ hmx (hTle _ hm)).1,
      (hPhi_le _ _ _ hmx (hTle _ hm)).2]
  have hlt : t₀ < s := not_le.1 hle
  have hmx : max s (T.pl.tIn (i.val + 1)) = s := max_eq_left ((hTle _ hm).trans hlt.le)
  have hkc' := hkc (i.val + 1) (by omega) hm (T'.pl.tIn (i.val + 1)) ⟨le_rfl, htIn' ▸ hTle _ hm⟩
    (T'.pl.tIn (i.val + 1)) ⟨le_rfl, htIn' ▸ hTle _ hm⟩
  have hid : ∀ A : R2 →L[ℝ] R2, IsUnit A → A.comp (Ring.inverse A) = ContinuousLinearMap.id ℝ R2 :=
    fun A hA ↦ by rw [← ContinuousLinearMap.mul_def, Ring.mul_inverse_cancel _ hA]; rfl
  have hinv : Ring.inverse (ContinuousLinearMap.id ℝ R2) = ContinuousLinearMap.id ℝ R2 := by
    rw [← ContinuousLinearMap.one_def, Ring.inverse_one]
  have hread := hist _ ⟨hT0 _ hm, hTle _ hm⟩
  have hY0 : YOf (frameOf T b k pn H) f i (T.pl.tIn (i.val + 1)) = ContinuousLinearMap.id ℝ R2 := by
    change ((f (T.pl.tIn (i.val + 1))).2.2.2.2.2 i).2.1 = _
    rw [hread]
    change T'.pl.Phi (i.val + 1) (max (T.pl.tIn (i.val + 1)) (T.pl.tIn (i.val + 1)))
        (T.pl.tIn (i.val + 1)) = _
    rw [max_self, ← htIn', hkc'.2.1, hid _ hkc'.1]
  have hYR0 :
      YROf (frameOf T b k pn H) f i (T.pl.tIn (i.val + 1)) = ContinuousLinearMap.id ℝ R2 := by
    change ((f (T.pl.tIn (i.val + 1))).2.2.2.2.2 i).2.2 = _
    rw [hread]
    change T'.pl.Rhat (i.val + 1) (max (T.pl.tIn (i.val + 1)) (T.pl.tIn (i.val + 1)))
        (T.pl.tIn (i.val + 1)) = _
    rw [max_self, ← htIn', hkc'.2.2.2, hid _ hkc'.2.2.1]
  obtain ⟨hP, hR⟩ := hPhi_f i (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) (by grind)
  simp only [hmx, max_self, hY0, hYR0, hinv, ContinuousLinearMap.comp_id] at hP hR
  simp only [historyOf, hmx, hP, hR,
    show T''.pl.X (i.val + 1) s = _ from funext fun x ↦ hX_f i s ⟨hlt, hs.2⟩ x]
  exact Prod.ext (Analysis.D3_1_jet_eval _ _) rfl

/-- A function agreeing with continuous maps on `[a, c]` and `[c, d]` is continuous on `[a, d]`. -/
private theorem continuousOn_Icc_of_agreeing_pieces {φ₁ φ₂ ψ₀ : ℝ → R2} {a c d : ℝ} (hac : a ≤ c)
    (hcd : c ≤ d) (h1 : ContinuousOn φ₁ (Icc a c)) (h2 : ContinuousOn φ₂ (Icc c d))
    (e1 : ∀ s ∈ Icc a c, ψ₀ s = φ₁ s) (e2 : ∀ s ∈ Icc c d, ψ₀ s = φ₂ s) :
    ContinuousOn ψ₀ (Icc a d) := by
  rw [← Icc_union_Icc_eq_Icc hac hcd]
  exact (h1.congr e1).union_of_isClosed (h2.congr e2) isClosed_Icc isClosed_Icc

/-- Derivatives and node velocities of a path glued from `p₀`, a row `r` and its tangent line. -/
private theorem hasDerivWithinAt_glued_path {p p₀ r W V : ℝ → R2} {a t₀ t₁ : ℝ} (ha : 0 ≤ a)
    (hat : a ≤ t₀) (h01 : t₀ < t₁) (hle : ∀ t ≤ t₀, p t = p₀ t)
    (hon : ∀ t ∈ Icc t₀ t₁, p t = r t) (haff : ∀ t, t₁ < t → p t = r t₁ + (t - t₁) • V t₁)
    (hold : ∀ t ∈ Icc a t₀, HasDerivWithinAt p₀ (W t) (Icc a t₀) t)
    (hrow : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt r (V t) (Icc t₀ t₁) t) (hW : W t₀ = V t₀) :
    (∀ t ∈ Icc a t₁, HasDerivWithinAt p (if t ≤ t₀ then W t else V t) (Icc a t₁) t) ∧
      HasDerivAt p (V t₁) t₁ ∧ (∀ t ∈ Icc t₀ t₁, a < t → nodeVel p t = V t) ∧
      ∀ t < t₀, nodeVel p t = nodeVel p₀ t := by
  have hrow' : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt p (V t) (Icc t₀ t₁) t := fun t ht ↦
    (hrow t ht).congr (fun s hs ↦ hon s hs) (hon t ht)
  have hIcc := Evolution.Tower.glue_hasDerivWithinAt_Icc p₀ p p W V hat h01.le hold hrow'
    (hle t₀ le_rfl).symm hW hle fun _ _ ↦ rfl
  have hur : ∀ t, t₁ ≤ t → p t = r t₁ + (t - t₁) • V t₁ := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | h
    · rw [sub_self, zero_smul, add_zero, hon t₁ ⟨h01.le, le_rfl⟩]
    · exact haff t h
  have hlin : HasDerivAt (fun s ↦ r t₁ + (s - t₁) • V t₁) (V t₁) t₁ := by
    simpa using (((hasDerivAt_id t₁).sub_const t₁).smul_const (V t₁)).const_add (r t₁)
  have hτ : HasDerivAt p (V t₁) t₁ := Evolution.Tower.glue_hasDerivAt p _ p t₁ _
    ((hrow' t₁ ⟨h01.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE h01))
    hlin.hasDerivWithinAt (hur t₁ le_rfl) (fun _ _ ↦ rfl) hur
  refine ⟨hIcc, hτ, fun t ht hat' ↦ ?_, fun t ht ↦ ?_⟩
  · have hI : HasDerivWithinAt p (V t) (Ici 0) t := by
      rcases ht.2.eq_or_lt with rfl | h
      · exact hτ.hasDerivWithinAt
      have h2 : HasDerivWithinAt p (if t ≤ t₀ then W t else V t) (Ici 0) t :=
        (hIcc t ⟨hat'.le, ht.2⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hat' h))
      rcases ht.1.eq_or_lt with rfl | h'
      · rwa [ite_eq_left le_rfl, hW] at h2
      · rwa [ite_eq_right (not_le.2 h')] at h2
    exact hI.derivWithin (uniqueDiffOn_Ici 0 t (ha.trans hat'.le))
  · exact Filter.EventuallyEq.derivWithin_eq (mem_nhdsWithin_of_mem_nhds
      ((eventually_lt_nhds ht).mono fun s hs ↦ hle s hs.le)) (hle t ht.le)

/-- A function with the base profile factor `f (ℓ₀⁻¹ • y)` vanishes off `closedBall 0 (R₀ / 4)`. -/
private theorem tsupport_mul_profile_subset {g : RingGeom} (Pr : Profiles)
    (b : Tower.RingBaseParams g) (h : R2 → ℝ) :
    tsupport (fun y ↦ h y * Pr.f (b.ell0⁻¹ • y)) ⊆ closedBall 0 (g.R₀ / 4) := by
  refine tsupport_mul_subset_right.trans (closure_minimal (fun y hy ↦ ?_) isClosed_closedBall)
  have hb := Pr.hf.smooth.support_subset (subset_closure hy)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 b.ell0_pos),
    inv_mul_lt_iff₀ b.ell0_pos, mul_one] at hb
  rw [mem_closedBall, dist_zero_right]
  linarith [b.ell0_le]

/-- A source near `0` moved to a node `c` is admissible, with `KN Kop c w` smooth around `c`. -/
private theorem admSrc_shift_and_contDiffOn_KN {g : RingGeom} {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop) {c : R2} {w : R2 → ℝ} (hc : g.NodeOK c)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ closedBall 0 (g.R₀ / 2)) :
    Ring3D.AdmSrc g.r₀ (fun y ↦ w (y - c)) ∧
      ContDiffOn ℝ ∞ (KN Kop c w) (Layer.halfPlaneN g c) := by
  have hadm : Ring3D.AdmSrc g.r₀ (fun y ↦ w (y - c)) := by
    refine admSrc_of_tsupport_subset_closedBall hc (hw.comp (contDiff_id.sub contDiff_const))
      fun y hy ↦ ?_
    have hb := hs (tsupport_comp_subset_preimage w (f := fun y ↦ y - c)
      (continuous_id.sub continuous_const) hy)
    rw [mem_closedBall, dist_zero_right] at hb
    rw [mem_closedBall, dist_eq_norm]
    linarith [g.R₀_pos]
  refine ⟨hadm, (hK.smooth _ hadm).comp (contDiff_const.add contDiff_id).contDiffOn
    fun x (hx : 0 < g.r₀ + (c + x) 1) ↦ ?_⟩
  change -g.r₀ < (c + x) 1
  linarith

/-- Evaluating a jet that depends smoothly on time is jointly smooth in time and space. -/
private theorem contDiffOn_eval_jet {l : ℕ} {X : ℝ → Analysis.Poly l} {s : Set ℝ}
    (hX : ContDiffOn ℝ ∞ X s) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Analysis.Poly.eval (X z.1) z.2) {z | z.1 ∈ s} := by
  have hXt : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ X z.1) {z | z.1 ∈ s} :=
    hX.comp contDiffOn_fst fun _ hz ↦ hz
  have hc : ∀ i : Fin 2, ∀ n : ℕ, ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ z.2 i ^ n) := fun i n ↦
    ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd).pow n
  unfold Analysis.Poly.eval
  exact ContDiffOn.sum fun ij _ ↦ ((((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Analysis.Idx l ↦ ℝ) ij).contDiff.comp_contDiffOn hXt).mul
    (hc 0 _).contDiffOn).mul (hc 1 _).contDiffOn).div_const _

/-- A layer whose phase is the evaluation of a jet `G` has the linear part of `G` as wave vector. -/
private theorem xiN_eq_linVec {κc : ℝ} {Pr : Profiles} (T : BoussinesqBlowup.Tower.TowerData κc Pr)
    {m M : ℕ} (hm : m ≠ 0) (hM : 1 ≤ M) {t : ℝ} {G : Analysis.Poly M}
    (h : T.X m t = Analysis.Poly.eval G) : T.xiN m t = Analysis.Poly.linVec G := by
  rw [← Analysis.D3_1_jet_eval M G, Evolution.Tower.historyOf_reads_aux_linVec_jet hM, ← h]
  simp [BoussinesqBlowup.Tower.TowerData.xiN, hm]

/-- Along an admissible node path, `r_c` is positive, `r_c' = μ r_c` and `μ` is continuous. -/
private theorem rc_mu_of_hasDerivAt {g : RingGeom} {B : Layer.NodeBackground g} {V : ℝ → R2}
    {I : Set ℝ} (hd : ∀ t ∈ I, HasDerivAt B.xc (V t) t) (hv : ∀ t ∈ I, nodeVel B.xc t = V t)
    (hok : ∀ t ∈ I, g.NodeOK (B.xc t)) (hV : ContinuousOn V I) :
    (∀ t ∈ I, 0 < B.rc t) ∧ (∀ t ∈ I, HasDerivWithinAt B.rc (B.mu t * B.rc t) I t) ∧
      ContinuousOn B.mu I := by
  have hpos : ∀ t ∈ I, 0 < B.rc t := fun t ht ↦ by
    change 0 < g.rad (B.xc t)
    linarith [(tower_layers_reg_aux_rad_bounds (hok t ht)).1, g.r₀_pos]
  have hp : Continuous fun y : R2 ↦ y 1 := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hd1 : ∀ t ∈ I, HasDerivAt (fun s ↦ g.r₀ + B.xc s 1) (V t 1) t := fun t ht ↦
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hd t ht)).const_add _
  refine ⟨hpos, fun t ht ↦ (hd1 t ht).hasDerivWithinAt.congr_deriv ?_, ?_⟩
  · change (V t) 1 = (nodeVel B.xc t) 1 / g.rad (B.xc t) * g.rad (B.xc t)
    rw [div_mul_cancel₀ _ (show g.rad (B.xc t) ≠ 0 from (hpos t ht).ne'), hv t ht]
  · refine (((hp.comp_continuousOn hV).div ((continuous_const.add hp).comp_continuousOn
      fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ (hpos t ht).ne').congr
      fun t ht ↦ ?_)
    change (nodeVel B.xc t) 1 / g.rad (B.xc t) = _
    rw [hv t ht]
    rfl

/-- Under `BaseOKRing`, the base vorticity layer seen from the centre is an admissible source. -/
private theorem admSrc_omL_zero {g : RingGeom} {κc : ℝ} {Pr : Profiles} {Cg : ℝ → ℝ}
    {b : Tower.RingBaseParams g} {T : Tower.TowerData g κc Pr} (hB : T.BaseOKRing Cg b) {t : ℝ}
    (ht : 0 ≤ t) : Ring3D.AdmSrc g.r₀ (fun y ↦ T.pl.omL 0 t (y - T.xc t)) := by
  obtain ⟨-, -, hom0⟩ := hB.layer0 t ht
  obtain ⟨Cw, -, hstream⟩ := Tower.backgroundRowsRing_above_s_unq_3_aux_stream g 0
  obtain ⟨-, ⟨hsm, hsup⟩, -⟩ := hstream (fun y ↦ T.pl.Om0 t / T.pl.base.N0 ^ 2 * g.r₀ *
      Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t) (y - T.xc t) + T.basePhaseOff t)) *
        Pr.f (b.ell0⁻¹ • y))
    ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul
      ((contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).add contDiff_const)))).mul
      (Pr.hf.smooth.smooth.comp (contDiff_const_smul _)))
    ((tsupport_mul_profile_subset Pr b _).trans
      (closedBall_subset_closedBall (by linarith [g.R₀_pos])))
  rw [show (fun y ↦ T.pl.omL 0 t (y - T.xc t)) = _ from funext hom0]
  exact admSrc_of_tsupport_subset_closedBall (c := 0)
    (show ‖(0 : R2)‖ ≤ g.R₀ / 2 by rw [norm_zero]; linarith [g.R₀_pos]) hsm
    (hsup.trans (closedBall_subset_closedBall (by linarith [g.R₀_pos])))

/-- The fields of layer `i + 1` are the recipe fields, with the velocity law at the node. -/
private theorem fieldOf_succ {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ) (ops : RingRecipeOps g Pr κc) (f : ℝ → E F) (υ : ℝ → ℝ)
    (i : Fin (F.k + 1)) (s : ℝ) :
    (fieldOf F Kop Pr κc ops f υ (i.val + 1)).Gam s =
      ops.Gam (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) (F.Nof i.val) s ∧
    (fieldOf F Kop Pr κc ops f υ (i.val + 1)).om s =
      ops.om (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) (F.Nof i.val) s ∧
    (fieldOf F Kop Pr κc ops f υ (i.val + 1)).v s = KN Kop (nodeN F f (i.val + 1) s)
      (ops.om (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i)
        (F.Nof i.val) s) := by
  unfold fieldOf layerLF
  rw [ite_eq_right (Nat.succ_ne_zero _), dite_eq_left (by omega)]
  simp only [Nat.add_sub_cancel]
  exact ⟨rfl, rfl, rfl⟩

/-- A node inserted at an admissible centre gives its node background the tower's `nu m`. -/
private theorem nbg_nu_eq {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}
    {T : Tower.TowerData g κc Pr} {m : ℕ} {τ : ℝ} (hm : m ≠ 0) (hGB : T.GamBar = b.GamBar)
    (hins : T.node m (T.pl.tIn m) = T.xc (T.pl.tIn m)) (hok : g.NodeOK (T.xc (T.pl.tIn m)))
    (hτ : T.pl.tIn m ≤ τ) : (T.nbg m τ).toBackground.nu κc (T.pl.P m).N = T.pl.nu m := by
  have hThEq : (T.nbg m τ).toBackground.Th (T.pl.tIn m) =
      fun x ↦ T.GamBar (T.xc (T.pl.tIn m) + x) + T.pl.Thlt m (T.pl.tIn m) x := by
    funext x
    simp only [Tower.TowerData.nbg, min_eq_left hτ, max_self, Tower.TowerData.GamFlat,
      Tower.TowerData.GamBarS, Tower.TowerData.Thlt, Tower.TowerData.nodeRel, hins, sub_self,
      zero_add]
  have hflat : HasFDerivAt (fun x ↦ T.GamBar (T.xc (T.pl.tIn m) + x)) (0 : R2 →L[ℝ] ℝ) 0 := by
    rw [hGB]
    have h := (b.GamBar_hasFDerivAt_zero (T.xc (T.pl.tIn m) + 0) (by rw [add_zero]; exact hok)).comp
      (0 : R2) ((hasFDerivAt_id (0 : R2)).const_add (T.xc (T.pl.tIn m)))
    rw [ContinuousLinearMap.zero_comp] at h
    exact h
  have hG : ∀ j : Fin 2,
      pd j ((T.nbg m τ).Th (T.nbg m τ).tIn) 0 = pd j (T.pl.Thlt m (T.pl.tIn m)) 0 := fun j ↦ by
      simp only [pd]
      rw [show (T.nbg m τ).tIn = T.pl.tIn m from rfl, hThEq,
        Tower.fderiv_add_of_hasFDerivAt_zero hflat]
  simp only [Layer.Background.nu, Tower.TowerData.nu, Layer.Background.Aflat,
    Tower.TowerData.Aflat4, Tower.TowerData.N, hm, ite_false, Tower.TowerData.Glt,
    Layer.Background.G, hG, Tower.TowerData.bg, min_self]

set_option maxHeartbeats 1000000 in
-- 257880 heartbeats: 145 `omega`, 37 `simp`, 11 `linarith`; 957-line proof, 100-line statement
/-- Repacking: a solution `f` of the tower system on a step after the end of a partial run gives
tower data `T''` that extend the run and whose phase data, wave vectors and growth read back the
solution. -/
theorem local_step_repack_core {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ δ' : ℝ)
    (ht₀ : T.pl.t k ≤ t₀)
    (hδ : 0 < δ') (hδr : t₀ + δ' ≤ Γ.box.Tera)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₀) (hB' : T'.BaseOKRing Cg b)
    (hSF : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ) (hms1 : T'.pl.manStart 1 ≤ t₀)
    (φ : SteeringLaw (frameOf T b k pn Γ.box.Tera))
    (Lφ Mφ : ℝ) (hφ : LawReg (frameOf T b k pn Γ.box.Tera) φ Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ Lφ Mφ)
    (hcompat : rateHist T' t₀ =
      rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₀)
    (f : ℝ → E (frameOf T b k pn Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T T' b k pn Γ.box.Tera)
      (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hode : ∀ t ∈ Icc t₀ (t₀ + δ'), HasDerivWithinAt f
      (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
        (Tower.TowerData.cwt T')
        t₀ (rateHist T') t f) (Icc t₀ (t₀ + δ')) t)
    (hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')))
    (hclamp : ∀ t ∈ Icc t₀ (t₀ + δ'),
      (∀ i : Fin (k + 1), ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) f
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          φ t₀ (rateHist T') f) t i‖ < Γ.RJ) ∧ 1 / 2 < sigW (frameOf T b k pn Γ.box.Tera) (f t))
    (hslice : ∀ n, n ≤ k + 1 → ∀ t ∈ Icc t₀ (t₀ + δ'), ∀ q : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            φ t₀ (rateHist T') f) n).U t x q) (Metric.ball 0 (g.r₀ / 2)))
    (hfree : ∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ → T'.node j t = T'.xc t)
    (ms : ℝ) (hmsA : ms ≤ t₀ ∨ T'.pl.manStart (k + 1) ≤ t₀ → ms = T'.pl.manStart (k + 1))
    (hmsle : ∀ m, 1 ≤ m → m ≤ k → T'.pl.manStart m ≤ t₀)
    (hcw : (ms = T'.pl.manStart (k + 1) ∧ ms ≤ t₀) ∨
      ((∀ t ∈ Icc 0 (t₀ + δ'), Tower.TowerData.chiK T' k t = 0) ∧ t₀ + δ' ≤ ms))
    (hcwOK : CentreWeightOK (Tower.TowerData.cwt T')) :
    ∃ T'' : Tower.TowerData g κc Pr,
      T''.pl.P (k + 1) = pn ∧ (∀ m, m ≤ k → T''.pl.P m = T'.pl.P m) ∧ T''.pl.P = T'.pl.P ∧
      T''.pl.base = T'.pl.base ∧
      (∀ m, m ≤ k → T''.pl.t m = T'.pl.t m) ∧ t₀ + δ' ≤ T''.pl.t (k + 1) ∧
      T''.pl.manStart (k + 1) = ms ∧ (∀ m, m ≤ k → T''.pl.manStart m = T'.pl.manStart m) ∧
      T''.pl.Dsel = T'.pl.Dsel ∧
      T.AgreesUpTo T'' k ∧ T''.BaseOKRing Cg b ∧ RunsAgreeUpTo T'' T' k t₀ ∧
      (∀ s ∈ Icc 0 (t₀ + δ'), historyOf T T'' b k pn Γ.box.Tera s = f s) ∧
      RingRepack (frameOf T b k pn Γ.box.Tera) T' T'' f
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          φ t₀ (rateHist T') f) t₀ (t₀ + δ') ∧
      (∀ t, t ≤ t₀ → T''.pl.ψ t = T'.pl.ψ t) ∧ (∀ t ∈ Icc 0 (t₀ + δ'), T''.pl.ψ t = (f t).1) ∧
      ContDiffOn ℝ ∞ T''.pl.ψ (Icc 0 (t₀ + δ')) ∧
      (∀ t ∈ Icc t₀ (t₀ + δ'), HasDerivAt T''.pl.ψ
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
          t₀ (rateHist T') f t) t) ∧
      deriv T''.pl.ψ t₀ = deriv T'.pl.ψ t₀ ∧
      (DifferentiableAt ℝ T''.pl.ψ (t₀ + δ') ∧ DifferentiableAt ℝ T''.pl.ψ (T.pl.t k) ∧
        deriv T''.pl.ψ (T.pl.t k) = -(T''.StrueR k (T.pl.t k))) ∧
      (∀ t ∈ Icc (T.pl.t k) (t₀ + δ'),
        T''.pl.xiN (k + 1) t = childXi (frameOf T b k pn Γ.box.Tera) (f t) ∧
        T''.pl.xiN k t = parentXi (frameOf T b k pn Γ.box.Tera) (f t) ∧
        (1 ≤ k → T''.pl.growth k t = growthOf (frameOf T b k pn Γ.box.Tera) (f t)) ∧
        T''.pl.childC k t = T''.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f t)) ∧
      (∀ t ∈ Icc (T.pl.t k) t₀, T''.StrueR k t = T'.StrueR k t) ∧
      (∀ t ∈ Icc t₀ (t₀ + δ'), T''.StrueR k t =
        -(inner ℝ (parentXi (frameOf T b k pn Γ.box.Tera) (f t))
          (Dhat0 (frameOf T b k pn Γ.box.Tera)
            (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
              (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
                φ t₀ (rateHist T') f) t) (perp (parentXi (frameOf T b k pn Γ.box.Tera) (f t)))) +
            rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ t₀
              (rateHist T') f t *
              (inner ℝ (parentXi (frameOf T b k pn Γ.box.Tera) (f t))
                (steerS0 (frameOf T b k pn Γ.box.Tera) (f t)
                  (perp (parentXi (frameOf T b k pn Γ.box.Tera) (f t)))) +
                ‖parentXi (frameOf T b k pn Γ.box.Tera) (f t)‖ ^ 2)) /
          ‖parentXi (frameOf T b k pn Γ.box.Tera) (f t)‖ ^ 2) ∧
      (∀ m, 1 ≤ m → m ≤ k + 1 →
        ContinuousOn (fun q : ℝ × ℝ ↦ T''.pl.Phi m q.1 q.2)
          (Icc (T''.pl.tIn m) (t₀ + δ') ×ˢ Icc (T''.pl.tIn m) (t₀ + δ')) ∧
        ContinuousOn (fun q : ℝ × ℝ ↦ T''.pl.Rhat m q.1 q.2)
          (Icc (T''.pl.tIn m) (t₀ + δ') ×ˢ Icc (T''.pl.tIn m) (t₀ + δ')) ∧
        (∀ s ∈ Icc (T''.pl.tIn m) (t₀ + δ'), ∀ t' ∈ Icc (T''.pl.tIn m) (t₀ + δ'),
          IsUnit (T''.pl.Phi m s (T''.pl.tIn m)) ∧
          T''.pl.Phi m t' s = (T''.pl.Phi m t' (T''.pl.tIn m)).comp
            (Ring.inverse (T''.pl.Phi m s (T''.pl.tIn m))) ∧
          IsUnit (T''.pl.Rhat m s (T''.pl.tIn m)) ∧
          T''.pl.Rhat m t' s = (T''.pl.Rhat m t' (T''.pl.tIn m)).comp
            (Ring.inverse (T''.pl.Rhat m s (T''.pl.tIn m))))) ∧
      (∀ m, 1 ≤ m → m ≤ k + 1 →
        (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b).realised T'' m (t₀ + δ')) ∧
        (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b).steering T'' (t₀ + δ') ∧
      T''.NodeKinematics k (t₀ + δ') ∧ T''.UsesKOn Kop k (t₀ + δ') ∧
      (T'.RunRegular k t₀ → PathClass (frameOf T b k pn Γ.box.Tera) ⊤ f (t₀ + δ') →
        ContDiffOn ℝ ∞ (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          φ t₀ (rateHist T') f) (Icc 0 (t₀ + δ')) →
        T''.RunRegular k (t₀ + δ')) ∧
      (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ + δ' → T''.node j t = T''.xc t) ∧
      (∀ m, m ≤ k + 1 → ∀ t ∈ Icc 0 (t₀ + δ'), Tower.TowerData.cwt T'' m t =
        Tower.TowerData.cwt T' m t) := by
  classical
  -- `hclamp` is not needed by this proof; the statement keeps it for its callers.
  have _ := hclamp
  obtain ⟨hagr, -, -, -, -, -, -, -, -, -, -, -, hCinf', hends', hkc', -, hsteer', hreal', hnode',
    hK'⟩ := hrun
  let F := frameOf T b k pn Γ.box.Tera
  let ops := recipeOps g Pr κc χ₀ hχ
  set υ := rateOf F Kop Pr κc ops φ t₀ (rateHist T') f
  have hτ : t₀ < t₀ + δ' := by linarith
  have hFk : F.k = k := rfl
  have hFbase : F.base = T'.pl.base := hagr.pl.base.symm
  have hFrb : F.rbase = b := rfl
  have hFP' : ∀ m, m ≤ k → F.P m = T'.pl.P m := fun m hm ↦
    (ite_eq_left hm).trans (hagr.pl.params m hm).1.symm
  have ht' : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m := fun m hm ↦ (hagr.pl.times m hm).1
  have htIn' : ∀ m, m ≤ k + 1 → T'.pl.tIn m = T.pl.tIn m := fun m hm ↦ ht' (m - 1) (by omega)
  have hFtIn : ∀ m, m ≤ k + 1 → F.tIn m = T.pl.tIn m := fun m hm ↦
    congrArg T.pl.tIn (min_eq_left hm)
  have hFO : FrameOK F κc Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ := hSF.frameOK
  have hHO : HistOK F Kop Pr κc ops (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₀ Γ.R :=
    hSF.histOK
  have hL : 0 < T'.pl.base.firstFreeLength / Real.sqrt (κc * T'.pl.base.A0) :=
    div_pos T'.pl.base.firstFreeLength_pos (Real.sqrt_pos.2 (by rw [hB'.normalisation]; norm_num))
  have hLσ : T'.pl.base.firstFreeLength / Real.sqrt (κc * T'.pl.base.A0) ≤ t₀ :=
    hB'.manStart1 ▸ hms1
  have ht00 : 0 < t₀ := hL.trans_le hLσ
  have hist : ∀ s ∈ Icc 0 t₀, f s = historyOf T T' b k pn Γ.box.Tera s := hadm.hist
  have hreadψ : ∀ s ∈ Icc 0 t₀, (f s).1 = T'.pl.ψ s := fun s hs ↦ by rw [hist s hs]; rfl
  have hreadΩ : ∀ s ∈ Icc 0 t₀, (f s).2.1 = T'.pl.Om0 s := fun s hs ↦ by rw [hist s hs]; rfl
  have hreadc : ∀ s ∈ Icc 0 t₀, (f s).2.2.1 = T'.basePhaseOff s := fun s hs ↦ by rw [hist s hs]; rfl
  have hreadx : ∀ s ∈ Icc 0 t₀, xcOf F f s = T'.xc s := fun s hs ↦ by
    change (f s).2.2.2.1 = _; rw [hist s hs]; rfl
  have hreadn : ∀ (j : Fin (k + 2)), ∀ s ∈ Icc 0 t₀, nodeOf F f j s =
      T'.node j.val (max s (T.pl.tIn j.val)) :=
    fun j s hs ↦ by change (f s).2.2.2.2.1 j = _; rw [hist s hs]; rfl
  have hmemh : ∀ s ∈ Icc 0 t₀, historyOf T T' b k pn Γ.box.Tera s ∈ Region F Γ.R Γ.γ Γ.c Γ.r₀ :=
    fun s hs ↦ hSF.mem s hs (mem_closedBall_self hSF.r_pos.le)
  have hmemf : ∀ s ∈ Icc 0 (t₀ + δ'), f s ∈ Region F Γ.R Γ.γ Γ.c Γ.r₀ := fun s hs ↦ by
    by_cases hle : s ≤ t₀
    · rw [hist s ⟨hs.1, hle⟩]; exact hmemh s ⟨hs.1, hle⟩
    · exact hadm.mem s ⟨(not_le.1 hle).le, hs.2⟩
  have hxcOK : ∀ s ∈ Icc 0 (t₀ + δ'), g.NodeOK (xcOf F f s) := fun s hs ↦ (hmemf s hs).2.2.2.1
  have hnOK : ∀ s ∈ Icc 0 (t₀ + δ'), ∀ j : Fin (k + 2), g.NodeOK (nodeOf F f j s) := fun s hs ↦
    (hmemf s hs).2.2.2.2.1
  have hNN : ∀ (j : Fin (k + 2)) s, nodeN F f j s = nodeOf F f j s := fun j s ↦
    dite_eq_left j.isLt
  obtain ⟨hυc, hυh, hυfix⟩ := rate_spec F Kop Pr κc ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFO Lφ Mφ φ
    hφ t₀ (t₀ + δ') (historyOf T T' b k pn Γ.box.Tera) f (rateHist T') ht00.le hτ.le hδr hSF.cont
    hmemh hHO hcompat hadm
  have hrow := fun t (ht : t ∈ Icc t₀ (t₀ + δ')) ↦
    local_step_repack_core_aux_compR F f _ _ t (hode t ht)
  set ψ'' : ℝ → ℝ := fun t ↦ if t ≤ t₀ then T'.pl.ψ t else
      if t ≤ t₀ + δ' then (f t).1 else (f (t₀ + δ')).1 + υ (t₀ + δ') * (t - (t₀ + δ')) with hψ''
  have hψle : ∀ t ≤ t₀, ψ'' t = T'.pl.ψ t := fun t ht ↦ ite_eq_left ht
  have hψf : ∀ t ∈ Icc 0 (t₀ + δ'), ψ'' t = (f t).1 := fun t ht ↦ by
    by_cases hle : t ≤ t₀
    · rw [hψle t hle, hreadψ t ⟨ht.1, hle⟩]
    · simp only [hψ'', ite_eq_right hle, ite_eq_left ht.2]
  obtain ⟨hψrate, hψdle⟩ :=
    BoussinesqBlowup.Evolution.Tower.hasDerivAt_of_glued_angle ht00 hτ hψle hψf (fun t ht ↦ by
      simp only [hψ'', ite_eq_right (show ¬t ≤ t₀ by linarith)]
      split_ifs with h
      · obtain rfl := le_antisymm h ht; ring
      · rfl) hψC (fun t ht ↦ (hrow t ht).1.congr_deriv (hυfix t ht).symm) hends'.2.1
  have hψC'' : ContDiffOn ℝ ∞ ψ'' (Icc 0 (t₀ + δ')) := hψC.congr hψf
  have hψdυ : ∀ t ∈ Icc 0 (t₀ + δ'), deriv ψ'' t = υ t := fun t ht ↦ by
    by_cases hle : t ≤ t₀
    · rw [hψdle t hle]; exact (hυh t ⟨ht.1, hle⟩).symm
    · exact (hψrate t ⟨(not_le.1 hle).le, ht.2⟩).deriv
  obtain ⟨Vc, hVc⟩ : ∃ Vc : ℝ → R2, ∀ t, Vc t = UltAtW F (Tower.TowerData.cwt T') f υ (k + 2)
      (fieldsUpTo F Kop Pr κc ops f υ (k + 2)) t (xcOf F f t) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Vn, hVn⟩ : ∃ Vn : Fin (k + 2) → ℝ → R2, ∀ j t,
      Vn j t = nodeVelOf F f υ j.val (fieldsUpTo F Kop Pr κc ops f υ j.val) t := ⟨_, fun _ _ ↦ rfl⟩
  set xc'' : ℝ → R2 := fun t ↦
      if t ≤ t₀ then T'.xc t else if t ≤ t₀ + δ' then xcOf F f t
      else xcOf F f (t₀ + δ') + (t - (t₀ + δ')) • Vc (t₀ + δ')
  set node'' : ℕ → ℝ → R2 := fun j t ↦
      if t ≤ t₀ then T'.node j t else if hj : j < k + 2 then
        (if t ≤ t₀ + δ' then nodeOf F f ⟨j, hj⟩ t
        else nodeOf F f ⟨j, hj⟩ (t₀ + δ') + (t - (t₀ + δ')) • Vn ⟨j, hj⟩ (t₀ + δ'))
      else xc'' t
  set vSt'' : ℝ → R2 → R2 := fun t ↦
      if t ≤ t₀ then T'.vSt t else vStAt F f υ (min t (t₀ + δ'))
  set omSt'' : ℝ → R2 → ℝ := fun t ↦
      if t ≤ t₀ then T'.omSt t else omStAt F f υ (min t (t₀ + δ'))
  set Om0'' : ℝ → ℝ := fun t ↦
      κc * T'.pl.base.A0 * ∫ s in (0 : ℝ)..t, Real.sin (ψ'' s) with hOm0''
  set c0'' : ℝ → ℝ := fun t ↦
      ∫ s in (0 : ℝ)..t, inner ℝ (frameE2 (ψ'' s)) (nodeVel xc'' s) with hc0''
  set X0'' : ℝ → R2 → ℝ := fun t y ↦
      inner ℝ (frameE2 (ψ'' t)) (y - xc'' t) + c0'' t with hX0''
  set Psi0'' : ℝ → R2 → ℝ := fun t y ↦
    Om0'' t / T'.pl.base.N0 ^ 2 * g.r₀ * Real.cos (T'.pl.base.N0 * X0'' t y) *
      Pr.f (b.ell0⁻¹ • y) with hPsi0''
  set th0 : ℝ → R2 → ℝ := fun t x ↦
      T'.pl.base.Theta0 * Real.sin (T'.pl.base.N0 * X0'' t (x + xc'' t)) *
        Pr.f (b.ell0⁻¹ • (x + xc'' t)) with hth0
  set u0 : ℝ → R2 → R2 := fun t x ↦ vOfPsi g (Psi0'' t) (x + xc'' t) with hu0
  set om0 : ℝ → R2 → ℝ := fun t x ↦
      -(g.rad (x + xc'' t))⁻¹ * opL g (Psi0'' t) (x + xc'' t) with hom0
  set th'' : ℕ → ℝ → R2 → ℝ := fun m t x ↦
      if t ≤ t₀ then T'.pl.θL m t x else if m = 0 then th0 t x
      else (fieldOf F Kop Pr κc ops f υ m).Gam t (x - (nodeN F f m t - xcOf F f t)) with hth''
  set om'' : ℕ → ℝ → R2 → ℝ := fun m t x ↦
      if t ≤ t₀ then T'.pl.omL m t x else if m = 0 then om0 t x
      else (fieldOf F Kop Pr κc ops f υ m).om t (x - (nodeN F f m t - xcOf F f t)) with hom''
  set u'' : ℕ → ℝ → R2 → R2 := fun m t x ↦
      if t ≤ t₀ then T'.pl.uL m t x else if m = 0 then u0 t x
      else (fieldOf F Kop Pr κc ops f υ m).v t (x - (nodeN F f m t - xcOf F f t)) with hu''
  set X'' : ℕ → ℝ → R2 → ℝ := fun m t x ↦ if t ≤ t₀ then T'.pl.X m t x else
      if hm : m - 1 < k + 1 then Analysis.Poly.eval (XtOf F f ⟨m - 1, hm⟩ t) x else
        T'.pl.X m t x
  set Phi'' : ℕ → ℝ → ℝ → (R2 →L[ℝ] R2) := fun m t s ↦
      if t ≤ t₀ ∧ s ≤ t₀ then T'.pl.Phi m t s else if hm : m - 1 < k + 1 then
        (YOf F f ⟨m - 1, hm⟩ (max t (T.pl.tIn m))).comp
          (Ring.inverse (YOf F f ⟨m - 1, hm⟩ (max s (T.pl.tIn m)))) else 1
  set Rhat'' : ℕ → ℝ → ℝ → (R2 →L[ℝ] R2) := fun m t s ↦
      if t ≤ t₀ ∧ s ≤ t₀ then T'.pl.Rhat m t s else if hm : m - 1 < k + 1 then
        (YROf F f ⟨m - 1, hm⟩ (max t (T.pl.tIn m))).comp
          (Ring.inverse (YROf F f ⟨m - 1, hm⟩ (max s (T.pl.tIn m)))) else 1
  let pl'' : BoussinesqBlowup.Tower.TowerData κc Pr :=
    { base := T'.pl.base, P := T'.pl.P, t := Function.update T'.pl.t (k + 1) (t₀ + δ' + 1),
      manStart := Function.update T'.pl.manStart (k + 1) ms, ψ := ψ'', Dsel := T'.pl.Dsel,
      θL := th'', omL := om'', uL := u'', X := X'', Phi := Phi'', Rhat := Rhat'' }
  let T'' : Tower.TowerData g κc Pr := ⟨pl'', T'.GamBar, vSt'', omSt'', xc'', node''⟩
  have hP1'' : T''.pl.P (k + 1) = pn := hSF.pn_eq
  have ht'' : ∀ m, m ≤ k → T''.pl.t m = T'.pl.t m := fun m hm ↦
    Function.update_of_ne (by omega) _ _
  have htk1'' : T''.pl.t (k + 1) = t₀ + δ' + 1 := Function.update_self _ _ _
  have htIn'' : ∀ m, m ≤ k + 1 → T''.pl.tIn m = T.pl.tIn m := fun m hm ↦
    (ht'' (m - 1) (by omega)).trans (htIn' m hm)
  have hms'' : ∀ m, m ≤ k → T''.pl.manStart m = T'.pl.manStart m := fun m hm ↦
    Function.update_of_ne (by omega) _ _
  have hms1'' : T''.pl.manStart (k + 1) = ms := Function.update_self _ _ _
  have hxcle : ∀ t ≤ t₀, T''.xc t = T'.xc t := fun t ht ↦ ite_eq_left ht
  have hxcf : ∀ t ∈ Icc 0 (t₀ + δ'), T''.xc t = xcOf F f t := fun t ht ↦ by
    by_cases hle : t ≤ t₀
    · exact (ite_eq_left hle).trans (hreadx t ⟨ht.1, hle⟩).symm
    · exact (ite_eq_right hle).trans (ite_eq_left ht.2)
  have hnodele : ∀ j, ∀ t ≤ t₀, T''.node j t = T'.node j t := fun j t ht ↦ ite_eq_left ht
  have hnodef : ∀ (j : Fin (k + 2)), ∀ t ∈ Icc 0 (t₀ + δ'), T.pl.tIn j.val ≤ t →
      T''.node j.val t = nodeOf F f j t := by
    intro j t ht htin
    by_cases hle : t ≤ t₀
    · rw [hreadn j t ⟨ht.1, hle⟩, max_eq_left htin]; exact ite_eq_left hle
    · exact (ite_eq_right hle).trans ((dite_eq_left j.isLt).trans (ite_eq_left ht.2))
  have hvStle : ∀ t ≤ t₀, T''.vSt t = T'.vSt t ∧ T''.omSt t = T'.omSt t := fun t ht ↦
    ⟨ite_eq_left ht, ite_eq_left ht⟩
  have hT0 : ∀ m, m ≤ k + 1 → 0 ≤ T.pl.tIn m := fun m hm ↦ hFtIn m hm ▸ (hFO.tIn_mem m hm).1
  have hTmono : ∀ j n, j ≤ n → n ≤ k + 1 → T.pl.tIn j ≤ T.pl.tIn n := fun j n hjn hn ↦ by
    simpa only [hFtIn j (hjn.trans hn), hFtIn n hn] using hFO.tIn_mono j n hjn
  have hTle : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ T.pl.t k := fun m hm ↦
    (hTmono m (k + 1) hm le_rfl).trans_eq (congrArg T.pl.t (Nat.add_sub_cancel k 1))
  have hTle0 : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ t₀ := fun m hm ↦ (hTle m hm).trans ht₀
  have hfr : ∀ m, 1 ≤ m → m ≤ k + 1 → F.frame m = T'.pl.frameAt m := by
    intro m _ hm
    change T.pl.frameAt (min m (k + 1)) = T'.pl.frameAt m
    rw [min_eq_left hm]
    unfold Tower.TowerData.frameAt
    rw [htIn' m hm]
    split_ifs
    · rw [sub_self, sub_self]
    · rw [(hagr.pl.fields (m - 1) (by omega) (T.pl.tIn m) (hTle m hm)).2.2.2]
  have hFPall : ∀ m, 1 ≤ m → m ≤ k + 1 → F.P m = T'.pl.P m := by
    intro m hm1 hm
    rcases Nat.lt_or_ge k m with h | h
    · obtain rfl : m = k + 1 := by omega
      exact (ite_eq_right (by omega)).trans hSF.pn_eq.symm
    · exact hFP' m h
  have hin27 := fun m (hm : m ≤ k + 1) ↦
    runRealised_of_realisedAtRing_aux_inputs Pr Cg b T' hB' k t₀ hnode' m hm t₀ le_rfl
      fun s (hs : s ∈ Icc (T'.pl.tIn m) t₀) ↦ by
        rw [htIn' m hm] at hs
        have h := hnOK s ⟨(hT0 m hm).trans hs.1, hs.2.trans hτ.le⟩ ⟨m, by omega⟩
        rwa [hreadn _ s ⟨(hT0 m hm).trans hs.1, hs.2⟩, max_eq_left hs.1] at h
  have hvStυ : ∀ s ∈ Icc 0 t₀, T'.vSt s = vStAt F f υ s ∧ T'.omSt s = omStAt F f υ s := by
    intro s hs
    obtain ⟨h1, h2, -⟩ := local_step_repack_core_aux_steerAlong F ηc hηb f υ s
      (hxcOK s ⟨hs.1, hs.2.trans hτ.le⟩) T'.xc T'.pl.ψ (hreadx s hs).symm (hυh s hs).symm
    obtain ⟨hv, hom, -⟩ := hsteer'.2 s hs
    exact ⟨hv.trans h1.symm, hom.trans h2.symm⟩
  have hx0 : ∀ s ∈ Icc 0 t₀, nodeOf F f (⟨0, by omega⟩ : Fin (k + 2)) s = T'.node 0 s :=
    fun s hs ↦ by
    rw [hreadn _ s hs, show T.pl.tIn 0 = 0 from
      (hagr.pl.times 0 (Nat.zero_le _)).1.symm.trans hB'.t_zero, max_eq_left hs.1]
  have hHF := history_fields F Kop Pr ops T' b t₀ f υ (k + 1) le_rfl hFbase hFrb hB'.GamBar_eq
    hFPall (fun m hm ↦ (hFtIn m hm).trans (htIn' m hm).symm) hfr
    (by rw [hFtIn 1 (by omega)]; exact hT0 1 (by omega)) hFO.tIn_mono (fun m hm ↦ hHO.tIn_le m hm)
    (fun j hj s hs ↦ by rw [show F.tIn j.val = _ from hFtIn j.val (by omega)]; exact hreadn j s hs)
    (fun i hi s hs ↦ by rw [hist s hs, hFtIn (i.val + 1) (by omega)]; rfl)
    (fun i hi s hs ↦ by rw [hist s hs, hFtIn (i.val + 1) (by omega)]; rfl)
    (fun i hi s hs ↦ by rw [hist s hs, hFtIn (i.val + 1) (by omega)]; rfl)
    (fun s hs y ↦ ⟨congrFun (hvStυ s hs).1 y, congrFun (hvStυ s hs).2 y⟩)
    (fun s hs ↦ baseLF_eq_base F Kop Pr ops T' b Cg hB' f υ hFbase hFrb s hs.1 (hreadψ s hs)
      (hreadΩ s hs) (hreadc s hs) (hreadx s hs) (hx0 s hs))
    (fun m hm1 hmL ↦ (runRealised_of_realisedAtRing Kop Pr χ₀ hχ T' m t₀ Γ.box.Tera
      (by rw [htIn' m hmL]; exact hTle0 m hmL) (hτ.le.trans hδr)
      (fun s hs ↦ hnode'.nodes m hmL s hs (by rw [htIn' m hmL] at hs; exact (hT0 m hmL).trans hs.1))
      (hin27 m hmL).1 (by rw [htIn' m hmL]; exact hT0 m hmL) (hin27 m hmL).2.1 (hin27 m hmL).2.2
      (hreal' m hm1 hmL)).1)
    (fun m hm1 hmk s hs t' ht' ↦ (hkc' m hm1 hmk).2.2 s hs t' ht')
  have hFld : ∀ m, m ≤ k + 1 → ∀ s ∈ Icc (T.pl.tIn m) t₀,
      ((fieldOf F Kop Pr κc ops f υ m).Gam s = fun x ↦ T'.pl.θL m s (x + T'.nodeRel m s)) ∧
      ((fieldOf F Kop Pr κc ops f υ m).om s = fun x ↦ T'.pl.omL m s (x + T'.nodeRel m s)) ∧
      ((fieldOf F Kop Pr κc ops f υ m).v s = fun x ↦ T'.pl.uL m s (x + T'.nodeRel m s)) := by
    rintro (_ | n) hm s hs
    · have hs0 : s ∈ Icc 0 t₀ := ⟨(hT0 0 (by omega)).trans hs.1, hs.2⟩
      exact baseLF_eq_base F Kop Pr ops T' b Cg hB' f υ hFbase hFrb s hs0.1 (hreadψ s hs0)
        (hreadΩ s hs0) (hreadc s hs0) (hreadx s hs0) (hx0 s hs0)
    · exact (hHF n (by omega)).2 s ⟨by rw [hFtIn (n + 1) (by omega)]; exact hs.1, hs.2⟩
  have hnodeN : ∀ m, m ≤ k + 1 → ∀ s ∈ Icc (T.pl.tIn m) t₀, nodeN F f m s = T'.node m s := by
    intro m hm s hs
    rw [hNN ⟨m, by omega⟩, hreadn ⟨m, by omega⟩ s ⟨(hT0 m hm).trans hs.1, hs.2⟩, max_eq_left hs.1]
  have hVc0 : Vc t₀ = ∑ m ∈ Finset.range (k + 2),
      (if T'.pl.tIn m ≤ t₀ then T'.cwt m t₀ • T'.pl.uL m t₀ 0 else 0) := by
    rw [hVc, UltAtW, vStAt_centre, zero_add, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val ≤ k + 1 := by omega
    rw [ite_eq_left (by rw [htIn' i hi]; exact hTle0 i hi), fieldsUpTo_apply,
      (hFld i hi t₀ ⟨hTle0 i hi, le_rfl⟩).2.2, hnodeN i hi t₀ ⟨hTle0 i hi, le_rfl⟩,
      hreadx t₀ ⟨ht00.le, le_rfl⟩]
    simp only [Tower.TowerData.nodeRel, sub_add_sub_cancel', sub_self]
  have hVn_le : ∀ j : Fin (k + 2), ∀ s ∈ Icc (T.pl.tIn j) t₀,
      Vn j s = T'.Vlt j.val s (T'.nodeRel j.val s) := by
    intro j s hs
    have hj : j.val ≤ k + 1 := by omega
    rw [hVn, nodeVelOf, UltAt, Tower.TowerData.Vlt, Tower.TowerData.vStS, hnodeN j hj s hs,
      show T'.xc s + T'.nodeRel j s = T'.node j s by simp [Tower.TowerData.nodeRel],
      (hvStυ s ⟨(hT0 j hj).trans hs.1, hs.2⟩).1, Finset.sum_range]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hi : i.val ≤ k + 1 := by omega
    have his : s ∈ Icc (T.pl.tIn i) t₀ := ⟨(hTmono i j i.isLt.le hj).trans hs.1, hs.2⟩
    rw [fieldsUpTo_apply, (hFld i hi s his).2.2, hnodeN i hi s his]
    simp only [Tower.TowerData.nodeRel, sub_add_sub_cancel]
  have hVn0 : ∀ j : Fin (k + 2), Vn j t₀ = T'.Vlt j.val t₀ (T'.nodeRel j.val t₀) := fun j ↦
    hVn_le j t₀ ⟨hTle0 j (by omega), le_rfl⟩
  obtain ⟨hxcIcc, hxcτ, hxcVel, hxcVel_le⟩ := hasDerivWithinAt_glued_path le_rfl ht00.le hτ hxcle
    (fun t ht ↦ hxcf t ⟨ht00.le.trans ht.1, ht.2⟩)
    (fun t ht ↦ (ite_eq_right (by linarith)).trans (ite_eq_right (not_le.2 ht)))
    (fun t ht ↦ hnode'.centre t ht)
    (fun t ht ↦ (hrow t ht).2.2.2.1.congr_deriv (hVc t).symm) hVc0.symm
  have hnd := fun j : Fin (k + 2) ↦ hasDerivWithinAt_glued_path (p := T''.node j)
    (by rw [htIn' j (by omega)]; exact hT0 j (by omega))
    (by rw [htIn' j (by omega)]; exact hTle0 j (by omega)) hτ (hnodele j)
    (fun t ht ↦ hnodef j t ⟨ht00.le.trans ht.1, ht.2⟩ ((hTle0 j (by omega)).trans ht.1))
    (fun t ht ↦ (ite_eq_right (by linarith)).trans ((dite_eq_left j.isLt).trans
      (ite_eq_right (not_le.2 ht))))
    (fun t ht ↦ hnode'.nodes j (by omega) t ht
      ((by rw [htIn' j (by omega)]; exact hT0 j (by omega) : (0 : ℝ) ≤ T'.pl.tIn j).trans ht.1))
    (fun t ht ↦ ((hrow t ht).2.2.2.2 j).congr_deriv (hVn j t).symm) (hVn0 j).symm
  have hxcDot_le : ∀ s ≤ t₀, T''.xcDot s = T'.xcDot s := fun s hs ↦ by
    rcases hs.eq_or_lt with h | h
    · rw [h, Tower.TowerData.xcDot, hxcVel t₀ ⟨le_rfl, hτ.le⟩ ht00, hVc0]
      exact (hnode'.centre_at.derivWithin (uniqueDiffOn_Ici 0 t₀ ht00.le)).symm
    · exact hxcVel_le s h
  have hlay_le : ∀ m, ∀ t ≤ t₀, T''.pl.θL m t = T'.pl.θL m t ∧ T''.pl.omL m t = T'.pl.omL m t ∧
      T''.pl.uL m t = T'.pl.uL m t ∧ T''.pl.X m t = T'.pl.X m t := fun m t ht ↦
    ⟨funext fun _ ↦ ite_eq_left ht, funext fun _ ↦ ite_eq_left ht, funext fun _ ↦ ite_eq_left ht,
      funext fun _ ↦ ite_eq_left ht⟩
  have hPhi_le : ∀ m t s, t ≤ t₀ → s ≤ t₀ → T''.pl.Phi m t s = T'.pl.Phi m t s ∧
      T''.pl.Rhat m t s = T'.pl.Rhat m t s := fun m t s ht hs ↦
    ⟨ite_eq_left ⟨ht, hs⟩, ite_eq_left ⟨ht, hs⟩⟩
  have hagree : T.AgreesUpTo T'' k := by
    refine ⟨⟨hagr.pl.base, fun m hm ↦ hagr.pl.params m hm, fun m hm ↦
        ⟨(ht'' m hm).trans (hagr.pl.times m hm).1, (hms'' m hm).trans (hagr.pl.times m hm).2⟩,
      fun t ht ↦ (hψle t (ht.trans ht₀)).trans (hagr.pl.control t ht), ?_, fun m hm t ht ↦ ?_,
      fun m hm s hs t ht ↦ ?_⟩, hagr.gamBar, fun t ht ↦ ?_,
      fun t ht ↦ (hxcle t (ht.trans ht₀)).trans (hagr.site t ht), ?_,
      fun m hm t ht ↦ (hnodele m t (ht.trans ht₀)).trans (hagr.nodes m hm t ht), fun m hm hlt' ↦ ?_,
      (hnodele (k + 1) _ ht₀).trans hagr.node_succ⟩
    · change deriv ψ'' (T.pl.t k) = deriv T.pl.ψ (T.pl.t k)
      rw [hψdle _ ht₀]; exact hagr.pl.control_deriv
    · obtain ⟨h1, h2, h3, h4⟩ := hagr.pl.fields m hm t ht
      obtain ⟨e1, e2, e3, e4⟩ := hlay_le m t (ht.trans ht₀)
      exact ⟨e1.trans h1, e2.trans h2, e3.trans h3, e4.trans h4⟩
    · obtain ⟨e1, e2⟩ := hPhi_le m t s (ht.trans ht₀) (hs.trans ht₀)
      exact ⟨e1.trans (hagr.pl.kin m hm s hs t ht).1, e2.trans (hagr.pl.kin m hm s hs t ht).2⟩
    · exact ⟨(hvStle t (ht.trans ht₀)).1.trans (hagr.steer t ht).1,
        (hvStle t (ht.trans ht₀)).2.trans (hagr.steer t ht).2⟩
    · exact (hxcDot_le _ ht₀).trans hagr.site_deriv
    · rw [← hagr.nodes_deriv m hm hlt']
      rcases ht₀.eq_or_lt with h | h
      · have hlt0 : T'.pl.tIn m < t₀ := by rw [htIn' m (by omega), ← h]; exact hlt'
        rw [h, ((hnd ⟨m, by omega⟩).2.2.1 t₀ ⟨le_rfl, hτ.le⟩ hlt0), hVn0 ⟨m, by omega⟩]
        exact ((hnode'.nodes_at m (by omega) hlt0).derivWithin (uniqueDiffOn_Ici 0 t₀ ht00.le)).symm
      · exact (hnd ⟨m, by omega⟩).2.2.2 _ h
  have hΩ : ∀ s ∈ Icc 0 (t₀ + δ'), (f s).2.1 = Om0'' s := by
    have h0 : ∀ s ∈ Icc 0 t₀,
        (f s).2.1 = κc * T'.pl.base.A0 * ∫ τ in (0 : ℝ)..s, Real.sin (ψ'' τ) := fun s hs ↦
      (hreadΩ s hs).trans (congrArg (κc * T'.pl.base.A0 * ·)
        (intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le hs.1] at hτ; simp only [hψle τ (hτ.2.trans hs.2)]))
    intro s hs
    rw [hOm0'']
    by_cases hle : s ≤ t₀
    · exact h0 s ⟨hs.1, hle⟩
    exact Evolution.Tower.Om0_of_ode ψ'' (fun r ↦ (f r).2.1) _ t₀ (t₀ + δ') ht00.le
      hψC''.continuousOn (h0 t₀ ⟨ht00.le, le_rfl⟩) (fun t ht ↦ (hrow t ht).2.1.congr_deriv (by
        rw [hψf t ⟨ht00.le.trans ht.1, ht.2⟩, ← hFbase]; rfl)) s ⟨(not_le.1 hle).le, hs.2⟩
  obtain ⟨Mυ, hMυ⟩ := isCompact_Icc.exists_bound_of_continuousOn hυc
  obtain ⟨Rb, -, hLR⟩ := tower_layers_reg F Kop Pr κc ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFO Mυ
  have hLRi := hLR t₀ (t₀ + δ') (historyOf T T' b k pn Γ.box.Tera) f (rateHist T') υ ht00.le hτ.le
    hδr hSF.cont hmemh hHO hadm hυc hυh (fun s hs ↦ by rw [← Real.norm_eq_abs]; exact hMυ s hs)
  have hVcC : ContinuousOn Vc (Icc t₀ (t₀ + δ')) :=
    (hLRi.2.2.1 T'.cwt hcwOK).1.congr fun t _ ↦ hVc t
  have hfrE2 : Continuous fun ψ : ℝ ↦ frameE2 ψ := by unfold frameE2; fun_prop
  have hc0 : ∀ s ∈ Icc 0 (t₀ + δ'), (f s).2.2.1 = c0'' s := by
    have hwle : ∀ s ≤ t₀, inner ℝ (frameE2 (ψ'' s)) (nodeVel xc'' s) =
        inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s) := fun s hs ↦ by
      rw [hψle s hs, show nodeVel xc'' s = _ from hxcDot_le s hs]; rfl
    rw [hc0'']
    refine eq_integral_of_hasDerivWithinAt ht00.le (fun s hs ↦ (hreadc s hs).trans
      (intervalIntegral.integral_congr fun u hu ↦ ?_)) ?_ ?_ fun t ht ↦ ?_
    · rw [uIcc_of_le hs.1] at hu; exact (hwle u (hu.2.trans hs.2)).symm
    · exact ContinuousOn.intervalIntegrable_of_Icc ht00.le
        (((hfrE2.comp_continuousOn hCinf'.continuousOn).inner hnode'.centre_cont).congr
          fun s hs ↦ hwle s hs.2)
    · exact ((hfrE2.comp_continuousOn (hψC''.continuousOn.mono (Icc_subset_Icc_left ht00.le))).inner
        hVcC).congr fun s hs ↦ by
          rw [show nodeVel xc'' s = _ from hxcVel s hs (ht00.trans_le hs.1)]; rfl
    · rw [show nodeVel xc'' t = _ from hxcVel t ht (ht00.trans_le ht.1)]
      exact (hrow t ht).2.2.1.congr_deriv (by rw [hψf t ⟨ht00.le.trans ht.1, ht.2⟩, hVc]; rfl)
  have hfld : ∀ j, j ≤ k + 1 → ∀ s ∈ Icc 0 (t₀ + δ'), T.pl.tIn j ≤ s → ∀ y,
      T''.pl.θL j s y = (fieldOf F Kop Pr κc ops f υ j).Gam s (y - (nodeN F f j s - xcOf F f s)) ∧
      T''.pl.omL j s y = (fieldOf F Kop Pr κc ops f υ j).om s (y - (nodeN F f j s - xcOf F f s)) ∧
      T''.pl.uL j s y = (fieldOf F Kop Pr κc ops f υ j).v s (y - (nodeN F f j s - xcOf F f s)) := by
    intro j hj s hs hsj y
    change th'' j s y = _ ∧ om'' j s y = _ ∧ u'' j s y = _
    by_cases hle : s ≤ t₀
    · obtain ⟨h1, h2, h3⟩ := hFld j hj s ⟨hsj, hle⟩
      have harg : y - (nodeN F f j s - xcOf F f s) + T'.nodeRel j s = y := by
        rw [hnodeN j hj s ⟨hsj, hle⟩, hreadx s ⟨hs.1, hle⟩]; unfold Tower.TowerData.nodeRel; abel
      simp only [hth'', hom'', hu'', ite_eq_left hle, h1, h2, h3, harg, and_self]
    rcases j with _ | j
    · have hxs : xc'' s = xcOf F f s := hxcf s hs
      have harg : nodeOf F f ⟨0, by omega⟩ s + (y - (nodeN F f 0 s - xcOf F f s)) = y + xc'' s := by
        rw [hxs]; change _ + (y - (nodeOf F f ⟨0, by omega⟩ s - _)) = _; abel
      have hPsi : Psi0'' s = fun z ↦ F.rbase.Psi0 F.base Pr.f (Om0Of F f s)
          (fun z ↦ inner ℝ (frameE2 (ψOf F f s)) (z - xcOf F f s) + cOf F f s) z := by
        funext z
        simp only [hPsi0'', hX0'', ← hΩ s hs, ← hc0 s hs, hψf s hs, hxs, hFbase]
        rfl
      simp only [hth'', hom'', hu'', ite_eq_right hle, ite_true, hth0, hom0, hu0, hX0'',
        add_sub_cancel_right, hPsi]
      simp only [fieldOf, layerLF, ite_true, baseLF, harg, and_true]
      rw [hψf s hs, ← hc0 s hs, hxs, hFbase, add_sub_cancel_right]
      rfl
    · simp only [hth'', hom'', hu'', ite_eq_right hle, Nat.succ_ne_zero, ite_false, and_self]
  have hxiN_le : ∀ m, ∀ s ≤ t₀, T''.pl.xiN m s = T'.pl.xiN m s := fun m s hs ↦ by
    unfold Tower.TowerData.xiN; rw [(hlay_le m s hs).2.2.2, show T''.pl.ψ s = _ from hψle s hs]
  have hAgr_le : ∀ j, j ≤ k → ∀ s ≤ t₀, T''.pl.Agrad j s = T'.pl.Agrad j s := fun j hj s hs ↦ by
    simp only [Tower.TowerData.Agrad, Tower.TowerData.Theta, Tower.TowerData.xi,
      Tower.TowerData.ramp, Tower.TowerData.growth, Tower.TowerData.N, hxiN_le j s hs,
      htIn'' j (by omega), ← htIn' j (by omega),
      (hPhi_le j s _ hs (htIn' j (by omega) ▸ hTle0 j (by omega))).2]
    rfl
  have hcwt : ∀ m, m ≤ k + 1 → ∀ t ∈ Icc 0 (t₀ + δ'), T''.cwt m t = T'.cwt m t := by
    intro m hm t ht
    by_cases hm0 : m = 0
    · unfold Tower.TowerData.cwt; rw [ite_eq_left hm0, ite_eq_left hm0]
    rcases Nat.lt_or_ge m (k + 1) with hlt | hge
    · unfold Tower.TowerData.cwt Tower.TowerData.chiK Tower.TowerData.slow Tower.TowerData.psi0
      rw [ite_eq_right hm0, ite_eq_right hm0, show m - 1 + 1 = m by omega, hms'' m (by omega),
        hAgr_le (m - 1) (by omega) _ (hmsle m (by omega) (by omega))]
    have hmk : m = k + 1 := by omega
    subst hmk
    change T''.chiK (k + 1 - 1) t = T'.chiK (k + 1 - 1) t
    rw [Nat.add_sub_cancel]
    rcases hcw with ⟨hms, hmst⟩ | ⟨hχ0, hτms⟩
    · unfold Tower.TowerData.chiK Tower.TowerData.slow Tower.TowerData.psi0
      rw [hms1''.trans hms, hAgr_le k le_rfl _ (hms ▸ hmst)]
    rw [hχ0 t ht]
    apply Tower.TowerData.chiK_eq_zero_of_slow_le
    unfold Tower.TowerData.slow
    rw [hms1'']
    have h1 : 0 ≤ T''.pl.psi0 (k + 1) * Real.sqrt (κc * T''.pl.Agrad k ms) :=
      mul_nonneg (hSF.boxOK.psi.le.trans hSF.psi_box.1) (Real.sqrt_nonneg _)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h1 (show t - ms ≤ 0 by linarith [ht.2])]
  have hvSt_all : ∀ s ∈ Icc 0 (t₀ + δ'),
      T''.vSt s = vStAt F f υ s ∧ T''.omSt s = omStAt F f υ s := fun s hs ↦ by
    by_cases hle : s ≤ t₀
    · exact ⟨(hvStle s hle).1.trans (hvStυ s ⟨hs.1, hle⟩).1,
        (hvStle s hle).2.trans (hvStυ s ⟨hs.1, hle⟩).2⟩
    · exact ⟨(ite_eq_right hle).trans (congrArg _ (min_eq_left hs.2)),
        (ite_eq_right hle).trans (congrArg _ (min_eq_left hs.2))⟩
  have hVlt_era : ∀ j : Fin (k + 2), ∀ s ∈ Icc 0 (t₀ + δ'), T.pl.tIn j ≤ s → ∀ x,
      T''.Vlt j s (T''.nodeRel j s + x) =
        UltAt F f υ j (fieldsUpTo F Kop Pr κc ops f υ j) s (nodeN F f j s + x) ∧
      T''.GamFlat j s (T''.nodeRel j s + x) = F.rbase.GamBar (nodeN F f j s + x) +
        ∑ i : Fin j,
          (fieldsUpTo F Kop Pr κc ops f υ j i).Gam s (nodeN F f j s + x - nodeN F f i s) ∧
      T''.Wlt j s (T''.nodeRel j s + x) = omStAt F f υ s (nodeN F f j s + x) +
        ∑ i : Fin j,
          (fieldsUpTo F Kop Pr κc ops f υ j i).om s (nodeN F f j s + x - nodeN F f i s) := by
    intro j s hs hsj x
    have hrel : T''.xc s + (T''.nodeRel j s + x) = nodeN F f j s + x := by
      rw [Tower.TowerData.nodeRel, hnodef j s hs hsj, ← hNN]; abel
    have hf := fun i : Fin j ↦ hfld i (by omega) s hs ((hTmono i j i.isLt.le (by omega)).trans hsj)
      (T''.nodeRel j s + x)
    have harg : ∀ i : Fin j, T''.nodeRel j s + x - (nodeN F f i s - xcOf F f s) =
        nodeN F f j s + x - nodeN F f i s := fun i ↦ by rw [← hxcf s hs, ← hrel]; abel
    refine ⟨?_, ?_, ?_⟩
    · simp only [Tower.TowerData.Vlt, Tower.TowerData.vStS, hrel, (hvSt_all s hs).1, UltAt,
        Finset.sum_range]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [(hf i).2.2, harg, fieldsUpTo_apply]
    · simp only [Tower.TowerData.GamFlat, Tower.TowerData.GamBarS, hrel, Finset.sum_range]
      congr 1
      · exact congrFun hB'.GamBar_eq _
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [(hf i).1, harg, fieldsUpTo_apply]
    · simp only [Tower.TowerData.Wlt, Tower.TowerData.omStS, hrel, (hvSt_all s hs).2,
        Finset.sum_range]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [(hf i).2.1, harg, fieldsUpTo_apply]
  have hVn_era : ∀ j : Fin (k + 2), ∀ s ∈ Icc 0 (t₀ + δ'), T.pl.tIn j ≤ s →
      T''.Vlt j s (T''.nodeRel j s) = Vn j s := fun j s hs hsj ↦ by
    rw [hVn, nodeVelOf]; simpa only [add_zero] using (hVlt_era j s hs hsj 0).1
  have hVnE : ∀ j : Fin (k + 2), ContinuousOn (Vn j) (Icc (T.pl.tIn j) (t₀ + δ')) := fun j ↦
    continuousOn_Icc_of_agreeing_pieces (hTle0 j (by omega)) hτ.le
      (htIn' j (by omega) ▸ hnode'.nodes_cont j (by omega))
      ((hLRi.2.1 j (by omega)).1.congr fun t _ ↦ hVn j t) (fun s hs ↦ hVn_le j s hs)
      fun _ _ ↦ rfl
  have hndEra : ∀ j : Fin (k + 2), ∀ s ∈ Icc (T.pl.tIn j) (t₀ + δ'),
      HasDerivWithinAt (T''.node j) (Vn j s) (Icc (T.pl.tIn j) (t₀ + δ')) s := fun j s hs ↦ by
    have h := (hnd j).1 s (by rwa [htIn' j (by omega)])
    rw [htIn' j (by omega)] at h
    refine h.congr_deriv ?_
    split_ifs with hle
    exacts [(hVn_le j s ⟨hs.1, hle⟩).symm, rfl]
  have hVal : ∀ t ∈ Icc 0 (t₀ + δ'), t₀ < t → (∑ m ∈ Finset.range (k + 2),
      if T''.pl.tIn m ≤ t then T''.cwt m t • T''.pl.uL m t 0 else 0) = Vc t := by
    intro t ht hgt
    rw [hVc, UltAtW, vStAt_centre, zero_add, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val ≤ k + 1 := by omega
    rw [ite_eq_left ((htIn'' i hi).trans_le ((hTle0 i hi).trans hgt.le)), fieldsUpTo_apply,
      hcwt i hi t ht, (hfld i hi t ht ((hTle0 i hi).trans hgt.le) 0).2.2, zero_sub, neg_sub]
  have hNK'' : T''.NodeKinematics k (t₀ + δ') := by
    refine ⟨fun t ht ↦ (hxcIcc t ht).congr_deriv ?_, fun j hj t ht _ ↦ ?_, fun j hj1 hj _ ↦ ?_,
      continuousOn_Icc_of_agreeing_pieces ht00.le hτ.le hnode'.centre_cont hVcC
        (fun s hs ↦ hxcDot_le s hs.2) fun s hs ↦ hxcVel s hs (ht00.trans_le hs.1),
      fun j hj ↦ ?_, fun j hj ↦ ?_,
      hxcτ.hasDerivWithinAt.congr_deriv (hVal _ ⟨ht00.le.trans hτ.le, le_rfl⟩ hτ).symm,
      fun j hj _ ↦ (hnd ⟨j, by omega⟩).2.1.hasDerivWithinAt.congr_deriv
        (hVn_era ⟨j, by omega⟩ _ ⟨ht00.le.trans hτ.le, le_rfl⟩ ((hTle0 j hj).trans hτ.le)).symm⟩
    · split_ifs with hle
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m ≤ k + 1 := by have := Finset.mem_range.1 hm; omega
        rw [htIn'' m hmk, ← htIn' m hmk, hcwt m hmk t ⟨ht.1, ht.2⟩, (hlay_le m t hle).2.2.1]
      · exact (hVal t ht (not_le.1 hle)).symm
    · rw [htIn'' j hj] at ht ⊢
      exact (hndEra ⟨j, by omega⟩ t ht).congr_deriv
        (hVn_era ⟨j, by omega⟩ t ⟨(hT0 j hj).trans ht.1, ht.2⟩ ht.1).symm
    · rw [htIn'' j hj, hnodele j _ (hTle0 j hj), hxcle _ (hTle0 j hj), ← htIn' j hj]
      exact hnode'.insert j hj1 hj (htIn' j hj ▸ hTle0 j hj)
    · rw [htIn'' j hj]
      exact (hVnE ⟨j, by omega⟩).congr fun s hs ↦
        hVn_era ⟨j, by omega⟩ s ⟨(hT0 j hj).trans hs.1, hs.2⟩ hs.1
    · rw [htIn'' j hj]
      have hU := uniqueDiffOn_Icc ((hTle0 j hj).trans_lt hτ)
      exact (contDiffOn_one_iff_derivWithin hU).2
        ⟨fun t ht ↦ (hndEra ⟨j, by omega⟩ t ht).differentiableWithinAt,
          (hVnE ⟨j, by omega⟩).congr fun t ht ↦ (hndEra ⟨j, by omega⟩ t ht).derivWithin (hU t ht)⟩
  have hsteer'' : T''.SteerAlongRun ηc (t₀ + δ') := ⟨hsteer'.1, fun t ht ↦ by
    obtain ⟨h1, h2, h3⟩ := local_step_repack_core_aux_steerAlong F ηc hηb f υ t (hxcOK t ht) T''.xc
      T''.pl.ψ (hxcf t ht) (hψdυ t ht)
    rw [(hvSt_all t ht).1, (hvSt_all t ht).2]
    exact ⟨h1, h2, h3⟩⟩
  have hRR : RingRepack F T' T'' f υ t₀ (t₀ + δ') :=
    ⟨rfl, fun t ht ↦ ⟨hxcle t ht, (hvStle t ht).1, (hvStle t ht).2, fun j ↦ hnodele j t ht⟩,
      fun t ht ↦ ⟨hxcf t ht, fun j hj ↦ hnodef j t ht ((hFtIn j (by omega)).symm.trans_le hj)⟩,
      fun t ht y ↦ ⟨congrFun (hvSt_all t ⟨ht00.le.trans ht.1, ht.2⟩).1 y,
        congrFun (hvSt_all t ⟨ht00.le.trans ht.1, ht.2⟩).2 y⟩⟩
  have hRA : RunsAgreeUpTo T'' T' k t₀ :=
    ⟨⟨hψle, fun m _ t ht x ↦ ⟨congrFun (hlay_le m t ht.2).1 x, congrFun (hlay_le m t ht.2).2.1 x,
        congrFun (hlay_le m t ht.2).2.2.1 x⟩,
      fun m _ _ t ht ↦ ⟨fun x ↦ congrFun (hlay_le m t ht.2).2.2.2 x,
        fun s hs ↦ hPhi_le m t s ht.2 hs.2⟩, fun h ↦ hms1''.trans (hmsA (hms1'' ▸ h))⟩, rfl,
      fun t ht ↦ ⟨hxcle t ht, (hvStle t ht).1, (hvStle t ht).2, fun j _ _ ↦ hnodele j t ht⟩⟩
  have hPsi_adm : ∀ t, Ring3D.AdmSrc g.r₀ (Psi0'' t) := fun t ↦ by
    simp only [hPsi0'', hX0'']
    exact admSrc_of_tsupport_subset_closedBall (c := 0)
      (show ‖(0 : R2)‖ ≤ g.R₀ / 2 by rw [norm_zero]; linarith [g.R₀_pos])
      ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul
        ((contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).add contDiff_const)))).mul
        (Pr.hf.smooth.smooth.comp (contDiff_const_smul _)))
      ((tsupport_mul_profile_subset Pr b _).trans
        (closedBall_subset_closedBall (by linarith [g.R₀_pos])))
  have hK'' : T''.UsesKOn Kop k (t₀ + δ') := by
    refine ⟨fun m hm t ht htin y hy ↦ ?_, fun t ht y hy ↦ ?_⟩
    · by_cases hle : t ≤ t₀
      · rw [(hlay_le m t hle).2.2.1, (hlay_le m t hle).2.1, hxcle t hle]
        exact hK'.1 m hm t ⟨ht.1, hle⟩ (by rwa [htIn'' m hm, ← htIn' m hm] at htin) y hy
      rcases m with _ | m
      · change u'' 0 t (y - xc'' t) = Kop (fun y' ↦ om'' 0 t (y' - xc'' t)) y
        simp only [hu'', hom'', ite_eq_right hle, ite_true, hu0, hom0, sub_add_cancel, neg_mul]
        exact (hK.rep (Psi0'' t) (hPsi_adm t) y hy).symm
      rw [htIn'' _ hm] at htin
      have hf := hfld _ hm t ht htin
      simp only [fun y ↦ (hf y).2.2, fun y ↦ (hf y).2.1, hxcf t ht, sub_sub_sub_cancel_right,
        (fieldOf_succ F Kop Pr κc ops f υ ⟨m, by omega⟩ t).2.1,
        (fieldOf_succ F Kop Pr κc ops f υ ⟨m, by omega⟩ t).2.2, KN, Fin.val_mk,
        add_sub_cancel]
    · rw [(hvSt_all t ht).1, (hvSt_all t ht).2]
      exact local_step_repack_core_aux_steerK F Kop hK f υ t (hxcOK t ht) y hy
  have hms1eq : T''.pl.manStart 1 = T'.pl.manStart 1 := by
    rcases Nat.lt_or_ge 0 k with hk | hk
    · exact hms'' 1 hk
    have h : k + 1 = 1 := by omega
    rw [← h, hms1'']
    exact hmsA (Or.inr (by rw [h]; exact hms1))
  have hbpo : ∀ u, T''.basePhaseOff u = c0'' u := fun _ ↦ rfl
  have hOm0T : ∀ u, T''.pl.Om0 u = Om0'' u := fun _ ↦ rfl
  have hB'' : T''.BaseOKRing Cg b := by
    refine { hB' with
      t_zero := (ht'' 0 (Nat.zero_le _)).trans hB'.t_zero
      rest := ⟨(hψle 0 ht00.le).trans hB'.rest.1, ?_⟩
      free_window := fun t ht ↦ (hψle t (ht.2.trans hLσ)).trans (hB'.free_window t ht)
      xc_zero := (hxcle 0 ht00.le).trans hB'.xc_zero
      node_zero := (hnodele 0 0 ht00.le).trans hB'.node_zero
      gam0_init := fun x ↦ (congrFun (hlay_le 0 0 ht00.le).1 x).trans (hB'.gam0_init x)
      om0_init := fun x ↦ (congrFun (hlay_le 0 0 ht00.le).2.1 x).trans (hB'.om0_init x)
      v0_init := fun x ↦ (congrFun (hlay_le 0 0 ht00.le).2.2.1 x).trans (hB'.v0_init x)
      layer0 := fun t ht ↦ ?_
      manStart1 := hms1eq.trans hB'.manStart1
      free_growth := fun t ht ↦ ?_ }
    · refine (Filter.EventuallyEq.derivWithin_eq (f := fun _ ↦ (0 : ℝ)) ?_
        ((hψle 0 ht00.le).trans hB'.rest.1)).trans (by simp)
      filter_upwards [inter_mem_nhdsWithin (Icc 0 (T''.pl.t 1)) (Iio_mem_nhds hL)] with y hy
      exact (hψle y (hy.2.le.trans hLσ)).trans (hB'.free_window y ⟨hy.1.1, hy.2.le⟩)
    · by_cases hle : t ≤ t₀
      · simp only [hxcle t hle, hxiN_le 0 t hle, (hlay_le 0 t hle).1, (hlay_le 0 t hle).2.1,
          (hlay_le 0 t hle).2.2.1, (hbpo t).trans ((hc0 t ⟨ht, hle.trans hτ.le⟩).symm.trans
            (hreadc t ⟨ht, hle⟩)), (hOm0T t).trans ((hΩ t ⟨ht, hle.trans hτ.le⟩).symm.trans
            (hreadΩ t ⟨ht, hle⟩))]
        exact hB'.layer0 t ht
      have h1 : T''.pl.θL 0 t = th0 t := funext fun _ ↦ (ite_eq_right hle).trans (ite_eq_left rfl)
      have h2 : T''.pl.uL 0 t = u0 t := funext fun _ ↦ (ite_eq_right hle).trans (ite_eq_left rfl)
      have h3 : T''.pl.omL 0 t = om0 t := funext fun _ ↦ (ite_eq_right hle).trans (ite_eq_left rfl)
      simp only [h1, h2, h3, show T''.xc t = xc'' t from rfl, hth0, hu0, hom0, hPsi0'', hX0'',
        sub_add_cancel, ← hbpo, ← hOm0T, show T''.pl.xiN 0 t = frameE2 (ψ'' t) from rfl,
        show T''.pl.base = T'.pl.base from rfl]
      exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial⟩
    · rw [hms1eq] at ht
      simp only [Tower.TowerData.growth, Tower.TowerData.whatD, htIn'' 1 (by omega),
        ← htIn' 1 (by omega),
        (hPhi_le 1 t _ (ht.2.trans hms1) (htIn' 1 (by omega) ▸ hTle0 1 (by omega))).2]
      exact hB'.free_growth t ht
  have hX_f : ∀ (i : Fin (k + 1)), ∀ t ∈ Ioc t₀ (t₀ + δ'), ∀ x,
      T''.pl.X (i.val + 1) t x = Analysis.Poly.eval (XtOf F f i t) x := fun i t ht x ↦
    (ite_eq_right (not_le.2 ht.1)).trans (dite_eq_left (by omega))
  have hPhi_f : ∀ (i : Fin (k + 1)) (t s : ℝ), ¬ (t ≤ t₀ ∧ s ≤ t₀) →
      T''.pl.Phi (i.val + 1) t s = (YOf F f i (max t (T.pl.tIn (i.val + 1)))).comp
        (Ring.inverse (YOf F f i (max s (T.pl.tIn (i.val + 1))))) ∧
      T''.pl.Rhat (i.val + 1) t s = (YROf F f i (max t (T.pl.tIn (i.val + 1)))).comp
        (Ring.inverse (YROf F f i (max s (T.pl.tIn (i.val + 1))))) := fun i t s hts ↦
    ⟨(ite_eq_right hts).trans (dite_eq_left (by omega)),
      (ite_eq_right hts).trans (dite_eq_left (by omega))⟩
  have h13 := local_step_repack_core_aux_kinClauses T T' T'' b k pn Γ t₀ δ' hδ f ht'' ht' hT0
    hTle0 hist hadm.cont hmemf (fun m hm1 hm ↦ (hkc' m hm1 hm).2.2) hPhi_le hPhi_f
  have hslots := local_step_repack_core_aux_histRead T T' T'' b k pn Γ.box.Tera t₀ δ' f ht' hT0
    hTle0 hist (fun m hm1 hm ↦ (hkc' m hm1 hm).2.2) (fun m t ht ↦ (hlay_le m t ht).2.2.2) hX_f
    hPhi_le hPhi_f
  have hhist : ∀ s ∈ Icc 0 (t₀ + δ'), historyOf T T'' b k pn Γ.box.Tera s = f s := by
    intro s hs
    refine Prod.ext (hψf s hs) (Prod.ext ((hOm0T s).trans (hΩ s hs).symm)
      (Prod.ext ((hbpo s).trans (hc0 s hs).symm) (Prod.ext (hxcf s hs)
        (Prod.ext (funext fun (j : Fin (k + 2)) ↦ ?_) (funext fun i ↦ hslots i s hs)))))
    change T''.node j (max s (T.pl.tIn j)) = nodeOf F f j s
    rcases le_total (T.pl.tIn j) s with hsj | hsj
    · rw [max_eq_left hsj]; exact hnodef j s hs hsj
    · rw [max_eq_right hsj, hnodele j _ (hTle0 j (by omega)), ← max_eq_right hsj]
      exact (hreadn j s ⟨hs.1, hsj.trans (hTle0 j (by omega))⟩).symm
  have hgeom : ∀ t ∈ Icc (T.pl.t k) (t₀ + δ'),
      T''.pl.xiN (k + 1) t = childXi F (f t) ∧ T''.pl.xiN k t = parentXi F (f t) ∧
      (1 ≤ k → T''.pl.growth k t = growthOf F (f t)) ∧
      T''.pl.childC k t = T''.pl.psi0 (k + 1) * Cof F 1 (f t) := by
    intro t ht
    have hh := hhist t ⟨hSF.tk_nonneg.trans ht.1, ht.2⟩
    obtain ⟨h1, h2, -, h4⟩ := historyOf_reads T T'' b k pn Γ.box.Tera t
      (by change T.pl.t (k + 1 - 1) ≤ t; rw [Nat.add_sub_cancel]; exact ht.1)
      ((hTle k (by omega)).trans ht.1)
    rw [hh] at h1 h2 h4
    refine ⟨h1.symm, h2.symm, fun hk ↦ ?_, by rw [← h4]; unfold Cof; ring⟩
    rw [← hh]
    unfold Tower.TowerData.growth growthOf
    rw [dite_eq_right (show ¬F.k = 0 by change ¬k = 0; omega)]
    change _ = T''.pl.Rhat (k - 1 + 1) (max t (T.pl.tIn (k - 1 + 1))) (T.pl.tIn (k - 1 + 1)) (e 0) 0
    rw [Nat.sub_add_cancel hk, max_eq_left ((hTle k (by omega)).trans ht.1), htIn'' k (by omega)]
  have hnbg : ∀ j : Fin (k + 2), ∀ s ∈ Icc (T.pl.tIn j) (t₀ + δ'),
      (T''.nbg j (t₀ + δ')).xc s = T''.node j s ∧ HasDerivAt (T''.nbg j (t₀ + δ')).xc (Vn j s) s ∧
      nodeVel (T''.nbg j (t₀ + δ')).xc s = Vn j s := by
    intro j s hs
    have hj : j.val ≤ k + 1 := by omega
    have hd := Tower.TowerData.nbg_mu_eq_aux_clampExt (T''.node j) (Vn j) (T''.pl.tIn j) (t₀ + δ')
      (by rw [htIn'' j hj]; exact (hTle0 j hj).trans_lt hτ)
      (fun u hu ↦ by rw [htIn'' j hj] at hu ⊢; exact hndEra j u hu) s (by rwa [htIn'' j hj])
    refine ⟨?_, hd, hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s ((hT0 j hj).trans hs.1))⟩
    simp only [Tower.TowerData.nbg, htIn'' j hj, min_eq_left hs.2, max_eq_left hs.1, sub_self,
      zero_smul, add_zero]
  have hfrT'' : ∀ m, m ≤ k + 1 → T''.pl.frameAt m = T'.pl.frameAt m := fun m hm ↦ by
    have h := htIn' m hm ▸ hTle0 m hm
    unfold Tower.TowerData.frameAt
    rw [htIn'' m hm, ← htIn' m hm, (hlay_le (m - 1) _ h).2.2.2,
      show T''.pl.ψ (T'.pl.tIn m) = _ from hψle _ h]
  have hBgf : ∀ (i : Fin (k + 1)), ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
      Evolution.BgAgree (bg F Kop Pr κc ops f υ (i.val + 1)).toBackground
        (T''.nbg (i.val + 1) (t₀ + δ')).toBackground t ∧
      ∀ s ∈ Icc (T.pl.tIn (i.val + 1)) t,
        (bg F Kop Pr κc ops f υ (i.val + 1)).xc s = (T''.nbg (i.val + 1) (t₀ + δ')).xc s ∧
        (bg F Kop Pr κc ops f υ (i.val + 1)).xcdot s =
          (BgR.ofNode (T''.nbg (i.val + 1) (t₀ + δ'))).xcdot s := by
    intro i t ht
    have hm : i.val + 1 ≤ k + 1 := by omega
    have hera : ∀ s ∈ Icc (T.pl.tIn (i.val + 1)) t,
        s ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ') ∧ s ∈ Icc 0 (t₀ + δ') := fun s hs ↦
      ⟨⟨hs.1, hs.2.trans ht.2⟩, (hT0 _ hm).trans hs.1, hs.2.trans ht.2⟩
    refine ⟨⟨(hFtIn _ hm).trans (htIn'' _ hm).symm, (hfr _ (by omega) hm).trans (hfrT'' _ hm).symm,
      rfl, fun s hs ↦ ?_⟩, fun s hs ↦ ?_⟩
    · obtain ⟨hsE, hs0⟩ := hera s (hFtIn _ hm ▸ hs)
      have hV := fun x ↦ hVlt_era ⟨i.val + 1, by omega⟩ s hs0 hsE.1 x
      have hd := (hndEra ⟨i.val + 1, by omega⟩ s hsE).derivWithin
        (uniqueDiffOn_Icc ((hTle0 _ hm).trans_lt hτ) s hsE)
      refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_, funext fun x ↦ ?_⟩ <;>
        simp only [bg, bgFrom, Tower.TowerData.nbg, htIn'' _ hm, min_eq_left hsE.2,
          max_eq_left hsE.1]
      · exact (hV x).2.1.symm
      · rw [(hV x).1, hd, hVn]
      · exact (hV x).2.2.symm
    · obtain ⟨hsE, hs0⟩ := hera s hs
      obtain ⟨hx, -, hv⟩ := hnbg ⟨i.val + 1, by omega⟩ s hsE
      exact ⟨((hnodef ⟨i.val + 1, by omega⟩ s hs0 hsE.1).trans (hNN _ s).symm ▸ hx).symm,
        (hv.trans (hVn _ s)).symm⟩
  have hnodeRel_le : ∀ j, ∀ t ≤ t₀, T''.nodeRel j t = T'.nodeRel j t := fun j t ht ↦ by
    rw [Tower.TowerData.nodeRel, hnodele j t ht, hxcle t ht]; rfl
  have hbeneath_le : ∀ j, ∀ t ≤ t₀, T''.Vlt j t = T'.Vlt j t ∧ T''.GamFlat j t = T'.GamFlat j t ∧
      T''.Wlt j t = T'.Wlt j t := fun j t ht ↦ by
    refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_, funext fun x ↦ ?_⟩ <;>
      simp only [Tower.TowerData.Vlt, Tower.TowerData.vStS, Tower.TowerData.GamFlat,
        Tower.TowerData.GamBarS, Tower.TowerData.Wlt, Tower.TowerData.omStS, hxcle t ht,
        (hvStle t ht).1, (hvStle t ht).2, fun m ↦ (hlay_le m t ht).1, fun m ↦ (hlay_le m t ht).2.1,
        fun m ↦ (hlay_le m t ht).2.2.1, show T''.GamBar = T'.GamBar from rfl]
  have hnbg_le : ∀ (i : Fin (k + 1)), ∀ s ∈ Icc (T.pl.tIn (i.val + 1)) t₀,
      (T'.nbg (i.val + 1) t₀).Th s = (T''.nbg (i.val + 1) (t₀ + δ')).Th s ∧
      (T'.nbg (i.val + 1) t₀).xc s = (T''.nbg (i.val + 1) (t₀ + δ')).xc s ∧
      (T'.nbg (i.val + 1) t₀).Om s = (T''.nbg (i.val + 1) (t₀ + δ')).Om s := by
    intro i s hs
    have hm : i.val + 1 ≤ k + 1 := by omega
    simp only [Tower.TowerData.nbg, htIn'' _ hm, htIn' _ hm, min_eq_left hs.2,
      min_eq_left (hs.2.trans hτ.le), max_eq_left hs.1, sub_self, zero_smul, add_zero,
      (hbeneath_le (i.val + 1) s hs.2).2.1, (hbeneath_le (i.val + 1) s hs.2).2.2,
      hnodeRel_le (i.val + 1) s hs.2, hnodele (i.val + 1) s hs.2, and_self]
  have hBgOldR : ∀ (i : Fin (k + 1)), T.pl.tIn (i.val + 1) < t₀ →
      Layer.BgAgreeRing (T'.nbg (i.val + 1) t₀) (T''.nbg (i.val + 1) (t₀ + δ')) t₀ := by
    intro i hlt
    have hm : i.val + 1 ≤ k + 1 := by omega
    refine ⟨(htIn' _ hm).trans (htIn'' _ hm).symm, (hfrT'' _ hm).symm, rfl, fun s hs ↦ ?_⟩
    rw [show (T'.nbg (i.val + 1) t₀).tIn = T.pl.tIn (i.val + 1) from htIn' _ hm] at hs
    have hsE : s ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ') := ⟨hs.1, hs.2.trans hτ.le⟩
    obtain ⟨hTh, hxc, hOm⟩ := hnbg_le i s hs
    have hd : ∀ u ∈ Icc (T'.pl.tIn (i.val + 1)) t₀, HasDerivWithinAt (T'.node (i.val + 1))
        (T'.Vlt (i.val + 1) u (T'.nodeRel (i.val + 1) u)) (Icc (T'.pl.tIn (i.val + 1)) t₀) u :=
      fun u hu ↦ hnode'.nodes _ hm u hu ((htIn' _ hm ▸ hT0 _ hm).trans hu.1)
    have hv := hVn_le ⟨i.val + 1, by omega⟩ s hs
    have hs' : s ∈ Icc (T'.pl.tIn (i.val + 1)) t₀ := htIn' _ hm ▸ hs
    refine ⟨hTh, funext fun x ↦ ?_, hOm, hxc, ?_⟩
    · simp only [Tower.TowerData.nbg, htIn'' _ hm, min_eq_left hs.2, min_eq_left hsE.2,
        max_eq_left hs.1, max_eq_left hs'.1, (hbeneath_le (i.val + 1) s hs.2).1,
        hnodeRel_le (i.val + 1) s hs.2]
      rw [(hd s hs').derivWithin (uniqueDiffOn_Icc (htIn' _ hm ▸ hlt) s hs'),
        (hndEra ⟨i.val + 1, by omega⟩ s hsE).derivWithin
          (uniqueDiffOn_Icc ((hTle0 _ hm).trans_lt hτ) s hsE), hv]
    · rw [show nodeVel (T'.nbg (i.val + 1) t₀).xc s = _ from
        (Tower.TowerData.nbg_mu_eq_aux_clampExt _ _ (T'.pl.tIn (i.val + 1)) t₀ (htIn' _ hm ▸ hlt)
          hd s hs').hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s ((hT0 _ hm).trans hs.1)),
        (hnbg ⟨i.val + 1, by omega⟩ s hsE).2.2, hv]
  have hxnbg : ∀ (i : Fin (k + 1)), ∀ s ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
      (T''.nbg (i.val + 1) (t₀ + δ')).xc s = nodeN F f (i.val + 1) s ∧
      g.NodeOK (nodeN F f (i.val + 1) s) := fun i s hs ↦ by
    have hs0 : s ∈ Icc 0 (t₀ + δ') := ⟨(hT0 _ (by omega)).trans hs.1, hs.2⟩
    rw [(hnbg ⟨i.val + 1, by omega⟩ s hs).1, hnodef ⟨i.val + 1, by omega⟩ s hs0 hs.1,
      hNN ⟨i.val + 1, by omega⟩ s]
    exact ⟨rfl, hnOK s hs0 _⟩
  have hrc := fun i : Fin (k + 1) ↦ rc_mu_of_hasDerivAt (B := T''.nbg (i.val + 1) (t₀ + δ'))
    (fun t ht ↦ (hnbg ⟨i.val + 1, by omega⟩ t ht).2.1)
    (fun t ht ↦ (hnbg ⟨i.val + 1, by omega⟩ t ht).2.2)
    (fun t ht ↦ (hxnbg i t ht).1 ▸ (hxnbg i t ht).2) (hVnE ⟨i.val + 1, by omega⟩)
  have hcf : ∀ (i : Fin (k + 1)), ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
      conjFactor F f (i.val + 1) t = (T''.nbg (i.val + 1) (t₀ + δ')).rc t /
        (T''.nbg (i.val + 1) (t₀ + δ')).rc (T.pl.tIn (i.val + 1)) := fun i t ht ↦ by
    have hx : ∀ s ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
        nodeN F f (i.val + 1) s = (T''.nbg (i.val + 1) (t₀ + δ')).xc s := fun s hs ↦
      ((hNN ⟨i.val + 1, by omega⟩ s).trans (hnodef ⟨i.val + 1, by omega⟩ s
        ⟨(hT0 _ (by omega)).trans hs.1, hs.2⟩ hs.1).symm).trans
        (hnbg ⟨i.val + 1, by omega⟩ s hs).1.symm
    rw [conjFactor, hFtIn _ (by omega), hx t ht, hx _ ⟨le_rfl, (hTle0 _ (by omega)).trans hτ.le⟩]
    rfl
  have hW := fun (i : Fin (k + 1)) ↦
    local_step_repack_core_aux_witness Kop hK χ₀ hχ
      (by nlinarith [hB'.normalisation, T'.pl.base.A0_ge]) T T' T'' b k pn Γ t₀ δ' hδ f υ i
      (htIn'' _ (by omega)) (htIn' _ (by omega)) (hT0 _ (by omega)) (hTle0 _ (by omega))
      (hreal' (i.val + 1) (by omega) (by omega)) (hFPall _ (by omega) (by omega)).symm hist
      (fun t ht ↦ (hlay_le (i.val + 1) t ht).2.2.2) (hX_f i) (h13.2.1 i) (hPhi_le (i.val + 1))
      (h13.2.2 i) (fun t ht ↦ (local_step_repack_core_aux_compL F f _ _ t (hode t ht) i).1)
      (fun t ht ↦ (local_step_repack_core_aux_compL F f _ _ t (hode t ht) i).2.1)
      (fun t ht ↦ (local_step_repack_core_aux_compL F f _ _ t (hode t ht) i).2.2)
      (hBgf i) (hBgOldR i) ⟨(hfrT'' _ (by omega)).symm, rfl⟩
      (fun s hs ↦ ⟨(hnbg_le i s hs).1, (hnbg_le i s hs).2.1⟩) (hrc i).2.1 (hrc i).2.2 (hrc i).1
      (hcf i)
  have hN'' : ∀ (i : Fin (k + 1)), T''.pl.N (i.val + 1 - 1) = F.Nof i.val := fun i ↦ by
    rw [Nat.add_sub_cancel]
    unfold Tower.TowerData.N Frame.Nof
    split_ifs
    · exact hFbase.symm ▸ rfl
    · exact congrArg LayerParams.N (hFP' i (by omega)).symm
  have hlay : ∀ (i : Fin (k + 1)), ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
      ContDiff ℝ ∞ (ops.Gam (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i)
        (F.Nof i.val) t) ∧
      ContDiff ℝ ∞ (ops.om (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i)
        (F.Nof i.val) t) ∧
      tsupport (ops.om (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i)
        (F.Nof i.val) t) ⊆ closedBall 0 (g.R₀ / 2) := by
    intro i t ht
    have htE : t ∈ Icc (bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.tIn (t₀ + δ') := by
      change t ∈ Icc (F.tIn (i.val + 1)) _; rwa [hFtIn _ (by omega)]
    obtain ⟨hGf, hOf, hsupp⟩ := ops.pkg (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1))
      (kinOf F f i) (F.Nof i.val) (t₀ + δ') Rb (γL F Γ.r₀ i ^ 2) Γ.c (Γ.r₀ i) (hLRi.1 i)
    have hrad : γL F Γ.r₀ i ^ 2 * (F.P (i.val + 1)).ell ≤ g.R₀ / 2 := by
      have hℓ : 0 < (F.P (i.val + 1)).ell := (F.P (i.val + 1)).ell_pos
      have hr := hFO.radii i
      unfold γL
      rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div, mul_div_mul_right _ _ hℓ.ne']
      linarith [hFO.r₀_le i, g.R₀_pos]
    exact ⟨contDiffOn_univ.1 (hGf.smooth t htE), contDiffOn_univ.1 (hOf.smooth t htE),
      (hsupp t htE).2.trans (union_subset (closedBall_subset_closedBall hrad) subset_rfl)⟩
  have h16 : ∀ m, 1 ≤ m → m ≤ k + 1 → T''.RealisedAtRing Kop χ₀ m (t₀ + δ') := by
    intro m hm1 hm
    obtain ⟨i, rfl⟩ : ∃ i : Fin (k + 1), m = i.val + 1 := ⟨⟨m - 1, by omega⟩, by simp; omega⟩
    obtain ⟨R, hXa, hPRa, hexa, -, -, hc⟩ := hW i
    have hPi : T''.pl.P (i.val + 1) = F.P (i.val + 1) := (hFPall _ (by omega) hm).symm
    have hera : ∀ t ∈ Icc (T''.pl.tIn (i.val + 1)) (t₀ + δ'),
        t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ') ∧ t ∈ Icc 0 (t₀ + δ') := fun t ht ↦ by
      rw [htIn'' _ hm] at ht; exact ⟨ht, (hT0 _ hm).trans ht.1, ht.2⟩
    have hxiR : ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'), T''.pl.xiN (i.val + 1) t = R.xiN t :=
      fun t ht ↦ xiN_eq_linVec T''.pl (Nat.succ_ne_zero _) (Evolution.reg_solOp_size_aux_M _)
        (funext fun x ↦ (hXa t ht x).symm)
    have hinE : T''.pl.tIn (i.val + 1) ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ') := by
      rw [htIn'' _ hm]; exact ⟨le_rfl, (hTle0 _ hm).trans hτ.le⟩
    have hgw : ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'),
        T''.pl.growth (i.val + 1) t = R.growth t ∧ T''.pl.whatD (i.val + 1) t = R.whatDc t :=
      fun t ht ↦ by
        obtain ⟨hgr, hwd⟩ := Layer.Rtil_design R t
        rw [← hgr, ← hwd, Tower.TowerData.growth, Tower.TowerData.whatD, ← (hPRa _ hinE _ ht).2]
        exact ⟨rfl, rfl⟩
    have hramp : ∀ t, T''.pl.ramp (i.val + 1) t =
        Layer.ramp Pr (T''.nbg (i.val + 1) (t₀ + δ')) (F.Nof i.val) t := fun t ↦ by
      rw [Tower.TowerData.ramp, hN'' i]; rfl
    have hNi : T''.pl.N (i.val + 1) = (F.P (i.val + 1)).N := by
      rw [Tower.TowerData.N, ite_eq_right (Nat.succ_ne_zero _), hPi]
    refine initial_partialRun_aux_kin Kop χ₀ T'' (i.val + 1) (t₀ + δ') (F.P (i.val + 1))
      (T''.nbg (i.val + 1) (t₀ + δ')) (F.Nof i.val) hPi rfl (hN'' i) R
      (fun t ht x ↦ hXa t (hera t ht).1 x)
      (fun s hs t ht ↦ (hPRa s (hera s hs).1 t (hera t ht).1).1)
      (fun s hs t ht ↦ (hPRa s (hera s hs).1 t (hera t ht).1).2)
      (fun t ht ↦ hxiR t (hera t ht).1) (fun t ht ↦ hexa t (hera t ht).1) (fun t ht x ↦ ?_) ?_ ?_
      fun t ht ↦ ?_
    · obtain ⟨hsE, hs0⟩ := hera t ht
      obtain ⟨hG, hO, hV⟩ := hc t hsE (F.Nof i.val)
      obtain ⟨g1, g2, g3⟩ := fieldOf_succ F Kop Pr κc ops f υ i t
      have hrel : x - (nodeN F f (i.val + 1) t - xcOf F f t) = x - T''.nodeRel (i.val + 1) t := by
        rw [Tower.TowerData.nodeRel, ← hxcf t hs0, hnodef ⟨i.val + 1, by omega⟩ t hs0 hsE.1,
          hNN ⟨i.val + 1, by omega⟩ t]
      obtain ⟨f1, f2, f3⟩ := hfld (i.val + 1) hm t hs0 hsE.1 x
      rw [f1, f2, f3, g1, g2, g3, hrel, hG, hO, hV, (hxnbg i t hsE).1]
      exact ⟨rfl, rfl, rfl⟩
    · intro hle
      rcases Nat.lt_or_ge i.val k with hik | hik
      swap
      · rw [show i.val + 1 = k + 1 by omega, htk1''] at hle; linarith
      have hmem : T''.pl.t (i.val + 1) ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ') := by
        rw [ht'' _ hik, ht' _ hik]
        exact ⟨hTmono (i.val + 1) (i.val + 2) (by omega) (by omega),
          (hTle (i.val + 2) (by omega)).trans (ht₀.trans hτ.le)⟩
      simp only [Layer.sigmaNext, Tower.TowerData.sigmaFlat, Tower.TowerData.Aflat,
        Layer.NodeRecipeKin.Agrad, Tower.TowerData.Agrad, Layer.NodeRecipeKin.Theta,
        Tower.TowerData.Theta, Layer.NodeRecipeKin.xi, Tower.TowerData.xi, Nat.succ_ne_zero,
        ite_false, (hgw _ hmem).1, hxiR _ hmem, hPi, hNi, hramp, Tower.TowerData.sgnAmp,
        neg_one_mul, abs_neg]
    · intro _ t ht
      obtain ⟨hsE, -⟩ := hera t ht
      have htin0 : T''.pl.tIn (i.val + 1) ≤ t₀ := by rw [htIn'' _ hm]; exact hTle0 _ hm
      have h0 : T''.pl.tIn (i.val + 1) ∈ Icc 0 (t₀ + δ') := ⟨(hT0 _ hm).trans hinE.1, hinE.2⟩
      have hins : T''.node (i.val + 1) (T''.pl.tIn (i.val + 1)) =
          T''.xc (T''.pl.tIn (i.val + 1)) := by
        rw [hnodele _ _ htin0, hxcle _ htin0, htIn'' _ hm, ← htIn' _ hm]
        exact hnode'.insert (i.val + 1) (by omega) hm (by rw [htIn' _ hm]; exact hTle0 _ hm)
      have hnu := nbg_nu_eq (T := T'') (τ := t₀ + δ') (Nat.succ_ne_zero _) hB'.GamBar_eq hins
        (by rw [hxcf _ h0]; exact hxcOK _ h0) (htin0.trans hτ.le)
      rw [hPi] at hnu
      simp only [Tower.TowerData.Omega, Layer.NodeRecipeKin.Omega, Nat.succ_ne_zero, ite_false,
        (hgw t hsE).2, ← hnu, hPi, hramp, Layer.NodeRecipeKin.whatDc]
      ring
    · obtain ⟨hsE, -⟩ := hera t ht
      obtain ⟨hG, hO, hV⟩ := hc t hsE (F.Nof i.val)
      obtain ⟨h1, h2, h3⟩ := hlay i t hsE
      rw [hG, hO, hV, (hxnbg i t hsE).1]
      exact ⟨h1, h2, (admSrc_shift_and_contDiffOn_KN hK (hxnbg i t hsE).2 h2 h3).2⟩
  have hStrueNew : ∀ t ∈ Icc t₀ (t₀ + δ'), T''.StrueR k t =
      -(inner ℝ (parentXi F (f t)) (Dhat0 F (nodeGrads F Kop Pr κc ops f υ t)
        (perp (parentXi F (f t)))) + υ t * (inner ℝ (parentXi F (f t))
          (steerS0 F (f t) (perp (parentXi F (f t)))) + ‖parentXi F (f t)‖ ^ 2)) /
      ‖parentXi F (f t)‖ ^ 2 := by
    intro t ht
    have ht0 : t ∈ Icc 0 (t₀ + δ') := ⟨ht00.le.trans ht.1, ht.2⟩
    have hn := (hgeom t ⟨ht₀.trans ht.1, ht.2⟩).2.1
    have hψd : deriv T''.pl.ψ t = υ t := hψdυ t ht0
    unfold Tower.TowerData.StrueR
    by_cases hk0 : k = 0
    · have hD0 : Dhat0 F (nodeGrads F Kop Pr κc ops f υ t) = 0 := by
        unfold Dhat0; rw [dite_eq_left (show F.k = 0 from hk0)]
      have hS0 : steerS0 F (f t) = Jop := by
        unfold steerS0; rw [dite_eq_left (show F.k = 0 from hk0)]
      have hJ : ∀ v : R2, Jop v = perp v := fun v ↦ by
        ext i
        fin_cases i <;> simp [Jop, perp, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [ite_eq_left hk0, BoussinesqBlowup.Tower.base_drive_Strue_zero, hD0, hS0, hJ,
        BoussinesqBlowup.Layer.perp_perp, inner_neg_right, real_inner_self_eq_norm_sq]
      simp
    set ik : Fin (k + 1) := ⟨k - 1, by omega⟩
    have hikv : ik.val + 1 = k := by change k - 1 + 1 = k; omega
    have hVeq : T''.Vlt k t = fun x ↦ (bg F Kop Pr κc ops f υ k).U t (x - T''.nodeRel k t) +
        nodeVelOf F f υ k (fieldsUpTo F Kop Pr κc ops f υ k) t := by
      funext x
      have h := (hVlt_era ⟨k, by omega⟩ t ht0 ((hTle k (by omega)).trans
        (ht₀.trans ht.1)) (x - T''.nodeRel k t)).1
      rw [add_sub_cancel] at h
      rw [h]
      exact (sub_add_cancel _ _).symm
    have hfd : fderiv ℝ (T''.Vlt k t) (T''.nodeRel k t) = Dfull F Kop Pr κc ops f υ t ik := by
      rw [hVeq]; unfold Dfull
      rw [fderiv_add_const, fderiv_comp_sub, sub_self, hikv]
    have hsplit := local_step_repack_core_aux_Dsplit F Kop Pr κc ops f υ t
      (fun n hn q ↦ hslice n hn t ht q) ⟨hxcOK t ht0, hnOK t ht0⟩ ik
    have hD0 : Dhat0 F (nodeGrads F Kop Pr κc ops f υ t) = nodeGrads F Kop Pr κc ops f υ t ik := by
      unfold Dhat0; rw [dite_eq_right (show ¬F.k = 0 from hk0)]; rfl
    have hS0 : steerS0 F (f t) =
        vStGrad F (g.rad (xcOf F f t)) (nodeN F f (ik.val + 1) t - xcOf F f t) := by
      unfold steerS0
      rw [dite_eq_right (show ¬F.k = 0 from hk0), hikv, hNN ⟨k, by omega⟩]
      rfl
    rw [ite_eq_right hk0, hfd, hsplit, hn, hψd, hD0, hS0, BoussinesqBlowup.Layer.perp_perp]
    simp only [add_apply, smul_apply, smul_neg, sub_neg_eq_add, inner_add_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hStrueOld : ∀ t ∈ Icc (T.pl.t k) t₀, T''.StrueR k t = T'.StrueR k t := by
    intro t ht
    have hψD : deriv T''.pl.ψ t = deriv T'.pl.ψ t := hψdle t ht.2
    unfold Tower.TowerData.StrueR
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0, ite_eq_left hk0, BoussinesqBlowup.Tower.base_drive_Strue_zero,
        BoussinesqBlowup.Tower.base_drive_Strue_zero]
    · rw [ite_eq_right hk0, ite_eq_right hk0, (hbeneath_le k t ht.2).1, hnodeRel_le k t ht.2,
        hxiN_le k t ht.2, hψD]
  have hends'' : DifferentiableAt ℝ T''.pl.ψ (t₀ + δ') ∧ DifferentiableAt ℝ T''.pl.ψ (T.pl.t k) ∧
      deriv T''.pl.ψ (T.pl.t k) = -(T''.StrueR k (T.pl.t k)) := by
    refine ⟨(hψrate _ ⟨hτ.le, le_rfl⟩).differentiableAt, ?_, ?_⟩
    · rcases ht₀.eq_or_lt with heq | hlt
      · rw [heq]; exact (hψrate _ ⟨le_rfl, hτ.le⟩).differentiableAt
      · exact (hends'.1.hasDerivAt.congr_of_eventuallyEq
          ((eventually_lt_nhds hlt).mono fun s hs ↦ hψle s hs.le)).differentiableAt
    · rw [show deriv T''.pl.ψ (T.pl.t k) = _ from hψdle _ ht₀, hends'.2.2,
        hStrueOld _ ⟨le_rfl, ht₀⟩]
  have hfreeOut : ∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ + δ' → T''.node j t = T''.xc t := by
    intro j hj t htk _
    by_cases hle : t ≤ t₀
    · rw [hnodele j t hle, hxcle t hle]; exact hfree j hj t htk hle
    · exact (ite_eq_right hle).trans (dite_eq_right (by omega))
  have hRunReg : T'.RunRegular k t₀ → PathClass F ⊤ f (t₀ + δ') →
      ContDiffOn ℝ ∞ υ (Icc 0 (t₀ + δ')) → T''.RunRegular k (t₀ + δ') := by
    intro hreg hpc hυs
    obtain ⟨hJ, hJv, hJo⟩ := tower_fields_jointSmooth F Kop Pr κc ops hK (recipeOpsN Pr κc χ₀ hχ)
      Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFO t₀ (t₀ + δ') (historyOf T T' b k pn Γ.box.Tera) f
      (rateHist T') υ ht00.le hτ hδr (fun m hm ↦ by rw [hFtIn m hm]; exact (hTle0 m hm).trans_lt hτ)
      hSF.cont hmemh hHO hadm hpc hυs hυh
    have hera : ∀ m, m ≤ k + 1 → ∀ t ∈ Icc (T''.pl.tIn m) (t₀ + δ'),
        t ∈ Icc 0 (t₀ + δ') ∧ T.pl.tIn m ≤ t ∧ t ∈ Icc (F.tIn m) (t₀ + δ') := fun m hm t ht ↦ by
      rw [htIn'' m hm] at ht
      exact ⟨⟨(hT0 m hm).trans ht.1, ht.2⟩, ht.1, by rw [hFtIn m hm]; exact ht⟩
    have hXev : ∀ (i : Fin (k + 1)), ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) (t₀ + δ'), ∀ x,
        T''.pl.X (i.val + 1) t x = Analysis.Poly.eval (XtOf F f i t) x := fun i t ht x ↦ by
      obtain ⟨R, hXa, -, -, hkinA, -⟩ := hW i
      rw [← hXa t ht x, show XtOf F f i t = R.kd.Xt t from hkinA.1 t ht]
      rfl
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_,
      (hJv.mono fun z hz ↦ ⟨And.left hz, mem_univ _⟩).congr
        fun z hz ↦ congrFun (hvSt_all z.1 hz.1).1 z.2,
      hJo.congr fun z hz ↦ congrFun (hvSt_all z.1 hz.1).2 z.2, hreg.gamBar,
      hpc.xc.congr fun t ht ↦ hxcf t ht, fun t ht ↦ (hxcf t ht).symm ▸ hxcOK t ht,
      fun m hm ↦ ?_, fun m hm t ht ↦ ?_, fun m hm1 hm ↦ ?_,
      fun j hj ↦ (htIn'' j hj).symm ▸ hT0 j hj,
      fun i j hij hj ↦ (htIn'' i (hij.trans hj)).symm ▸ (htIn'' j hj).symm ▸ hTmono i j hij hj,
      by rw [ht'' k le_rfl, ht' k le_rfl, htk1'']; linarith, fun m hm t ht ↦ ?_,
      fun t ht ↦ ?_, fun m hm1 hm ↦ ?_⟩
    · refine ((hJ m hm).2.2.mono fun z hz ↦ ?_).congr fun z hz ↦
        (hfld m hm z.1 (hera m hm z.1 hz.1).1 (hera m hm z.1 hz.1).2.1 z.2).2.2
      exact ⟨(hera m hm z.1 hz.1).2.2, hxcf z.1 (hera m hm z.1 hz.1).1 ▸ hz.2⟩
    · exact ((hJ m hm).2.1.mono fun z hz ↦ ⟨(hera m hm z.1 (And.left hz)).2.2, mem_univ _⟩).congr
        fun z hz ↦ (hfld m hm z.1 (hera m hm z.1 hz.1).1 (hera m hm z.1 hz.1).2.1 z.2).2.1
    · exact ((hJ m hm).1.mono fun z hz ↦ ⟨(hera m hm z.1 (And.left hz)).2.2, mem_univ _⟩).congr
        fun z hz ↦ (hfld m hm z.1 (hera m hm z.1 hz.1).1 (hera m hm z.1 hz.1).2.1 z.2).1
    · refine ((hpc.node ⟨m, by omega⟩).mono fun t ht ↦ (hera m hm t ht).2.2).congr fun t ht ↦ ?_
      exact hnodef ⟨m, by omega⟩ t (hera m hm t ht).1 (hera m hm t ht).2.1
    · rw [hnodef ⟨m, by omega⟩ t (hera m hm t ht).1 (hera m hm t ht).2.1]
      exact hnOK t (hera m hm t ht).1 _
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (k + 1), m = i.val + 1 :=
        ⟨⟨m - 1, by omega⟩, (Nat.sub_add_cancel hm1).symm⟩
      have hxige : ∀ s ∈ Icc t₀ (t₀ + δ'), T''.pl.xi (i.val + 1) s =
          T''.pl.N (i.val + 1) • Analysis.Poly.linVec (XtOf F f i s) := fun s hs ↦ by
        rw [Tower.TowerData.xi, xiN_eq_linVec T''.pl (Nat.succ_ne_zero _)
          (Evolution.reg_solOp_size_aux_M _)
          (funext fun x ↦ hXev i s ⟨(hTle0 _ hm).trans hs.1, hs.2⟩ x)]
      rw [htIn'' _ hm]
      refine continuousOn_Icc_of_agreeing_pieces
        (φ₂ := fun s ↦ T''.pl.N (i.val + 1) • Analysis.Poly.linVec (XtOf F f i s)) (hTle0 _ hm)
        hτ.le
        (htIn' _ hm ▸ hreg.xi _ hm1 hm)
        ((continuousOn_const (c := T''.pl.N (i.val + 1))).smul
          ((Evolution.reg_uFrPres_pkg_aux_linVec_cont _).comp_continuousOn
          ((hpc.Xt i).continuousOn.mono fun s (hs : s ∈ Icc t₀ (t₀ + δ')) ↦
            ⟨by rw [hFtIn _ hm]; exact (hTle0 _ hm).trans hs.1, hs.2⟩)))
        (fun s hs ↦ ?_) hxige
      simp only [Tower.TowerData.xi, Tower.TowerData.xiN, ite_eq_right (Nat.succ_ne_zero _),
        (hlay_le (i.val + 1) s hs.2).2.2.2]
      rfl
    · obtain ⟨ht0, htin, -⟩ := hera m hm t ht
      rcases m with _ | m
      · exact admSrc_omL_zero hB'' ht0.1
      · have hf := fun y ↦ (hfld (m + 1) hm t ht0 htin y).2.1
        simp only [hf, hxcf t ht0, sub_sub_sub_cancel_right,
          (fieldOf_succ F Kop Pr κc ops f υ ⟨m, by omega⟩ t).2.1]
        obtain ⟨-, h2, h3⟩ := hlay ⟨m, by omega⟩ t ⟨htin, ht.2⟩
        exact (admSrc_shift_and_contDiffOn_KN hK (hxnbg ⟨m, by omega⟩ t ⟨htin, ht.2⟩).2 h2 h3).1
    · obtain ⟨-, -, hsup⟩ := hsteer''.2 t ht
      rw [(hvSt_all t ht).2] at hsup ⊢
      have h1 : ContDiffOn ℝ ∞ ((fun z : ℝ × R2 ↦ omStAt F f υ z.1 z.2) ∘
          fun y : R2 ↦ ((t, y) : ℝ × R2)) univ :=
        hJo.comp (contDiffOn_const.prodMk contDiffOn_id) fun y _ ↦ ⟨ht, mem_univ _⟩
      exact admSrc_of_tsupport_subset_closedBall (hxcOK t ht) (contDiffOn_univ.1 h1)
        (hxcf t ht ▸ hsup)
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (k + 1), m = i.val + 1 :=
        ⟨⟨m - 1, by omega⟩, (Nat.sub_add_cancel hm1).symm⟩
      rw [htIn'' _ hm]
      exact ((contDiffOn_eval_jet ((hFtIn _ hm) ▸ hpc.Xt i)).of_le
        (WithTop.coe_le_coe.2 le_top)).congr fun z hz ↦ hXev i z.1 hz z.2
  exact ⟨T'', hP1'', fun _ _ ↦ rfl, rfl, rfl, ht'', by rw [htk1'']; linarith, hms1'', hms'', rfl,
    hagree, hB'', hRA, hhist, hRR, hψle, hψf, hψC'', hψrate, hψdle t₀ le_rfl, hends'', hgeom,
    hStrueOld, hStrueNew, h13.1, h16, hsteer'', hNK'', hK'', hRunReg, hfreeOut, hcwt⟩

end Evolution
end Ring
end EulerBlowup
