/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.MemberRuns.HistoryFields
import Mathlib.Analysis.Calculus.Deriv.Prod

public import EulerBlowup.Evolution.MemberRuns.PreCrossing.History

/-!
# The rows of the tower system along a run

Along a partial run the recorded data solve the rows of the tower system one by one: the centre
moves with the weighted layer velocities (`run_solvesStagePre_aux_xcDot`), node `j` moves with the
flow `Vlt j` of the older layers after its birth (`run_solvesStagePre_aux_node`), and the phase
jet, the Jacobian and the conjugated amplitude propagator of each layer solve their equations
(`run_solvesStagePre_aux_XY`, `run_solvesStagePre_aux_Rtil`). `run_solvesStagePre_aux_strain`
writes the true strain of the parent wave vector through the node gradients and the rate of ψ, and
`run_solvesStagePre_aux_winId` and `run_solvesStagePre_aux_openLaw` identify that rate with the
window law and the open-loop law. `run_solvesStagePre_aux_ode` and `run_solvesStagePre_aux_odeL`
turn a steering rate on an interval into a solution of the tower system there.
-/

public section

noncomputable section
open Real Set Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution
open BoussinesqBlowup.Layer
open BoussinesqBlowup.Evolution.Tower (PhaseData PhaseBox slowOf svOf)

/-- The centre velocity is the sum of the weighted layer velocities at the centre. -/
theorem run_solvesStagePre_aux_xcDot {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : Tower.TowerData g κc Pr) (k : ℕ)
    (t₁ t : ℝ) (hNK : T'.NodeKinematics k t₁) (ht : t ∈ Ioo 0 t₁) :
    T'.xcDot t = ∑ m ∈ Finset.range (k + 2),
      (if T'.pl.tIn m ≤ t then T'.cwt m t • T'.pl.uL m t 0 else 0) := by
  unfold Tower.TowerData.xcDot nodeVel
  exact ((hNK.centre t ⟨ht.1.le, ht.2.le⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))).derivWithin
      (uniqueDiffOn_Ici 0 t ht.1.le)

/-- The base phase offset has derivative `⟨e₂(ψ), ẋ_c⟩`. -/
theorem run_solvesStagePre_aux_c0 {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : Tower.TowerData g κc Pr) (k : ℕ)
    (t₁ t : ℝ) (hNK : T'.NodeKinematics k t₁) (hψc : ContinuousOn T'.pl.ψ (Icc 0 t₁))
    (ht : t ∈ Ioo 0 t₁) :
    HasDerivAt T'.basePhaseOff (inner ℝ (frameE2 (T'.pl.ψ t)) (T'.xcDot t)) t := by
  have hf : (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) = fun s ↦
      inner ℝ (frameE2 (T'.pl.ψ s)) (T'.xcDot s) := by
    rfl
  have hcont : ContinuousOn (fun s ↦ inner ℝ (frameE2 (T'.pl.ψ s)) (T'.xcDot s)) (Icc 0 t₁) :=
    ((BoussinesqBlowup.Evolution.Tower.lawU_smooth_aux_frameE2.continuous.comp_continuousOn
      hψc).inner
      hNK.centre_cont)
  have hint : IntervalIntegrable (fun s ↦ inner ℝ (frameE2 (T'.pl.ψ s)) (T'.xcDot s))
      MeasureTheory.volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1.le (hcont.mono (Icc_subset_Icc_right ht.2.le))
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ inner ℝ (frameE2 (T'.pl.ψ s)) (T'.xcDot s)) (𝓝 t)
      MeasureTheory.volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hcont.mono Ioo_subset_Icc_self) t ht
  have hat : ContinuousAt (fun s ↦ inner ℝ (frameE2 (T'.pl.ψ s)) (T'.xcDot s)) t :=
    (hcont t ⟨ht.1.le, ht.2.le⟩).continuousAt (Icc_mem_nhds ht.1 ht.2)
  unfold Tower.TowerData.basePhaseOff
  rw [hf]
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hat

/-- After its birth, node `j` moves with the flow `Vlt j` of the older layers. -/
theorem run_solvesStagePre_aux_node {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData g κc Pr) (k : ℕ)
    (t₁ t : ℝ) (hNK : T'.NodeKinematics k t₁) (j : ℕ) (hj : j ≤ k + 1)
    (htIn : T.pl.tIn j = T'.pl.tIn j)
    (h0 : 0 ≤ T'.pl.tIn j) (ht : t ∈ Ioo (T'.pl.tIn j) t₁) :
    HasDerivAt (fun s ↦ T'.node j (max s (T.pl.tIn j))) (T'.Vlt j t (T'.nodeRel j t)) t := by
  have h := (hNK.nodes j hj t ⟨ht.1.le, ht.2.le⟩ (h0.trans ht.1.le)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht.1] with s hs
  rw [htIn, max_eq_left (le_of_lt hs)]

/-- Casting a jet along an equality of degrees. -/
theorem run_solvesStagePre_aux_castJet {M M' : ℕ} (h : M = M') (f : R2 → ℝ) :
    Analysis.jet M' f = h ▸ Analysis.jet M f := by grind

/-- The phase jet and the Jacobian of a layer solve their equations with the background velocity of
the layer. -/
theorem run_solvesStagePre_aux_XY {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (χ₀ : R2 → ℝ) (T T' : Tower.TowerData g κc Pr)
    (Z : ℝ → E F) (υ : ℝ → ℝ)
    (t₁ : ℝ) (i : Fin (F.k + 1))
    (hM : (T'.pl.P (i.val + 1)).M = (F.P (i.val + 1)).M)
    (htIn : T.pl.tIn (i.val + 1) = T'.pl.tIn (i.val + 1))
    (hXt : ∀ s, XtOf F Z i s =
      Analysis.jet (F.P (i.val + 1)).M (T'.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1)))))
    (hY : ∀ s, YOf F Z i s = T'.pl.Phi (i.val + 1) (max s (T.pl.tIn (i.val + 1)))
      (T.pl.tIn (i.val + 1)))
    (hreal : T'.RealisedAtRing Kop χ₀ (i.val + 1) t₁)
    (hU : ∀ s ∈ Icc (T'.pl.tIn (i.val + 1)) t₁, (T'.nbg (i.val + 1) t₁).U s =
      (bg F Kop Pr κc ops Z υ (i.val + 1)).U s)
    (t : ℝ) (ht : t ∈ Ioo (T'.pl.tIn (i.val + 1)) t₁) :
    HasDerivAt (fun s ↦ XtOf F Z i s)
      (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
        (bg F Kop Pr κc ops Z υ (i.val + 1)).U t (XtOf F Z i t)) t ∧
    HasDerivAt (fun s ↦ YOf F Z i s)
      ((fderiv ℝ ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) 0).comp (YOf F Z i t)) t := by
  obtain ⟨R, hKin, -⟩ := hreal
  have hnhds : Icc (T'.pl.tIn (i.val + 1)) t₁ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hnear : ∀ᶠ s in 𝓝 t, s ∈ Ioo (T'.pl.tIn (i.val + 1)) t₁ := Ioo_mem_nhds ht.1 ht.2
  have htI : t ∈ Icc (T'.pl.tIn (i.val + 1)) t₁ := ⟨ht.1.le, ht.2.le⟩
  have htin : T'.pl.tIn (i.val + 1) ∈ Icc (T'.pl.tIn (i.val + 1)) t₁ :=
    ⟨le_rfl, ht.1.le.trans ht.2.le⟩
  have hXeq : ∀ s ∈ Icc (T'.pl.tIn (i.val + 1)) t₁, XtOf F Z i s = hM ▸ R.Xt s := fun s hs ↦ by
    rw [hXt s, htIn, max_eq_left hs.1]
    have hev : T'.pl.X (i.val + 1) s = Analysis.Poly.eval (R.Xt s) :=
      funext fun x ↦ (hKin.X_eq s hs x).symm
    rw [hev, run_solvesStagePre_aux_castJet hM, Analysis.D3_1_jet_eval]
  have h1 :=
    ((BoussinesqBlowup.Evolution.Tower.run_solvesStage_aux_castSolves hM _ _ R.Xt R.phase.solves) t
        htI).hasDerivAt hnhds
  refine ⟨?_, ?_⟩
  · rw [hXeq t htI]
    have hval : Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
        (T'.nbg (i.val + 1) t₁).U t
        (hM ▸ R.Xt t) =
        Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
          (bg F Kop Pr κc ops Z υ (i.val + 1)).U t (hM ▸ R.Xt t) :=
      BoussinesqBlowup.Evolution.Tower.local_step_repack_core_aux_truncField _ _ _ _ t _ (hU t htI)
    rw [← hval]
    exact h1.congr_of_eventuallyEq (hnear.mono fun s hs ↦ hXeq s ⟨hs.1.le, hs.2.le⟩)
  · have h2 := (R.flow.eqn (T'.pl.tIn (i.val + 1)) htin t htI).hasDerivAt hnhds
    have hYeq : ∀ s ∈ Icc (T'.pl.tIn (i.val + 1)) t₁, YOf F Z i s =
        R.Phi s (T'.pl.tIn (i.val + 1)) := fun s hs ↦ by
      rw [hY s, htIn, max_eq_left hs.1, hKin.Phi_eq _ htin s hs]
    rw [hYeq t htI]
    have hval : ((T'.nbg (i.val + 1) t₁).D t).comp (R.Phi t (T'.pl.tIn (i.val + 1))) =
        (fderiv ℝ ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) 0).comp
          (R.Phi t (T'.pl.tIn (i.val + 1))) := by
      unfold Layer.Background.D; rw [hU t htI]
    rw [← hval]
    exact h2.congr_of_eventuallyEq (hnear.mono fun s hs ↦ hYeq s ⟨hs.1.le, hs.2.le⟩)

/-- A point allowed as a node is at positive distance from the axis. -/
theorem run_solvesStagePre_aux_radPos (g : RingGeom) (x : R2) (hx : g.NodeOK x) : 0 < g.rad x := by
  have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
  have h2 := g.R₀_le
  have h3 := g.r₀_pos
  unfold RingGeom.NodeOK at hx
  change 0 < g.r₀ + x 1
  have := neg_abs_le (x 1)
  linarith

/-- The clamp does nothing to an operator of norm below `RJ`. -/
theorem run_solvesStagePre_aux_clampOp {RJ : ℝ} (A : R2 →L[ℝ] R2) (hA : ‖A‖ < RJ) :
    clampOp RJ A = A := by
  have hRJ : 0 < RJ := (norm_nonneg _).trans_lt hA
  unfold clampOp
  rw [max_eq_right hA.le, div_self hRJ.ne', one_smul]

/-- Solving the implicit steering equation for the rate `v` in terms of the node gradient `Dh` and
the steering gradient `S`. -/
theorem run_solvesStagePre_aux_solve (n : R2) (hn : n ≠ 0) (Dh S : R2 →L[ℝ] R2) (v e₀ e₁ : ℝ)
    (hv : v = inner ℝ n ((Dh + v • S) (perp n) - v • perp (perp n)) / ‖n‖ ^ 2 + e₀ + v * e₁) :
    v * (-inner ℝ n (S (perp n)) / ‖n‖ ^ 2 - e₁) = inner ℝ n (Dh (perp n)) / ‖n‖ ^ 2 + e₀ := by
  have hn2 : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hn)
  have hnn : inner ℝ n n = ‖n‖ ^ 2 := real_inner_self_eq_norm_sq n
  rw [Layer.perp_perp, add_apply, smul_apply, smul_neg, sub_neg_eq_add,
    inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hnn] at hv
  field_simp at hv
  field_simp
  linear_combination hv

/-- The steering velocity is differentiable off the axis. -/
theorem run_solvesStagePre_aux_diffSt {g : RingGeom} (F : Frame g) (Z : ℝ → E F) (υ : ℝ → ℝ)
    (t : ℝ) (y : R2)
    (hy : 0 < g.rad y) : DifferentiableAt ℝ (vStAt F Z υ t) y := by
  have heq : vStAt F Z υ t = fun y ↦ υ t • vSt F 1 (g.rad (xcOf F Z t)) (y - xcOf F Z t) :=
    funext fun y ↦ Cof_deriv_along_aux_vSt_smul F _ _ _
  have hmem : (g.rad (xcOf F Z t), y - xcOf F Z t) ∈ {p : ℝ × R2 | 0 < p.1 + p.2 1} := by
    change 0 < g.rad (xcOf F Z t) + (y - xcOf F Z t) 1
    have : g.rad (xcOf F Z t) + (y - xcOf F Z t) 1 = g.rad y := by
      simp only [RingGeom.rad, Ring3D.rr, PiLp.sub_apply]; ring
    rw [this]; exact hy
  have hopen : IsOpen {p : ℝ × R2 | 0 < p.1 + p.2 1} :=
    isOpen_lt continuous_const
      (continuous_fst.add ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd))
  have hd : DifferentiableAt ℝ (fun p : ℝ × R2 ↦ vSt F 1 p.1 p.2)
      (g.rad (xcOf F Z t), y - xcOf F Z t) :=
    ((lawW_reg_aux_vSt_smooth F).differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hmem)
  have hi : DifferentiableAt ℝ (fun y : R2 ↦ ((g.rad (xcOf F Z t), y - xcOf F Z t) : ℝ × R2)) y :=
    (differentiableAt_const _).prodMk (differentiableAt_id.sub_const _)
  have hc := DifferentiableAt.comp y hd hi
  rw [heq]
  exact hc.const_smul (υ t)

/-- A realised layer velocity is differentiable at points off the axis. -/
theorem run_solvesStagePre_aux_diffRealAt {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2) (χ₀ : R2 → ℝ)
    (T' : Tower.TowerData g κc Pr) (m : ℕ) (t₁ t : ℝ) (hreal : T'.RealisedAtRing Kop χ₀ m t₁)
    (ht : t ∈ Icc (T'.pl.tIn m) t₁) (y : R2) (hy : 0 < g.rad (y + T'.xc t)) :
    DifferentiableAt ℝ (T'.pl.uL m t) y := by
  obtain ⟨R, -, -, -, hv, -, -, hsm⟩ := hreal
  have hvs := (hsm t ht).2.2
  have hxcn : (T'.nbg m t₁).xc t = T'.node m t := by
    change T'.node m (max (min t t₁) (T'.pl.tIn m)) +
        (t - max (min t t₁) (T'.pl.tIn m)) •
          derivWithin (T'.node m) (Icc (T'.pl.tIn m) t₁) (max (min t t₁) (T'.pl.tIn m)) =
            T'.node m t
    rw [min_eq_left ht.2, max_eq_left ht.1, sub_self, zero_smul, add_zero]
  have hmem : y - T'.nodeRel m t ∈ Layer.halfPlaneN g ((T'.nbg m t₁).xc t) := by
    change 0 < g.rad ((T'.nbg m t₁).xc t + (y - T'.nodeRel m t))
    rw [hxcn]; unfold Tower.TowerData.nodeRel
    rw [show T'.node m t + (y - (T'.node m t - T'.xc t)) = y + T'.xc t by abel]
    exact hy
  have hopen : IsOpen (Layer.halfPlaneN g ((T'.nbg m t₁).xc t)) := by
    change IsOpen {x : R2 | 0 < g.rad ((T'.nbg m t₁).xc t + x)}
    exact isOpen_lt continuous_const
      (continuous_const.add ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        (continuous_const.add continuous_id)))
  have hd : DifferentiableAt ℝ (Layer.vLayer Kop Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ t)
      (y - T'.nodeRel m t) :=
    (hvs.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hmem)
  have hfun : T'.pl.uL m t = fun x ↦
      Layer.vLayer Kop Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ t (x - T'.nodeRel m t) :=
    funext fun x ↦ hv t ht x
  rw [hfun]
  exact hd.comp y ((differentiableAt_id).sub_const _)

/-- The base layer velocity is differentiable at points off the axis. -/
theorem run_solvesStagePre_aux_diffBaseAt {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (Cg : ℝ → ℝ) (hB : T'.BaseOKRing Cg b) (t : ℝ)
    (ht : 0 ≤ t) (y : R2)
    (hy : 0 < g.rad (y + T'.xc t)) : DifferentiableAt ℝ (T'.pl.uL 0 t) y := by
  obtain ⟨-, hu, -⟩ := hB.layer0 t ht
  set X0 : R2 → ℝ := fun y ↦ inner ℝ (T'.pl.xiN 0 t) (y - T'.xc t) + T'.basePhaseOff t
  set F0 : R2 → ℝ := fun y ↦ Pr.f (b.ell0⁻¹ • y)
  set Ψ0 : R2 → ℝ := fun y ↦
      T'.pl.Om0 t / T'.pl.base.N0 ^ 2 * g.r₀ * Real.cos (T'.pl.base.N0 * X0 y) * F0 y
  have hfun : T'.pl.uL 0 t = fun x ↦ vOfPsi g Ψ0 (x + T'.xc t) := by
    funext x
    have := hu (x + T'.xc t)
    rw [add_sub_cancel_right] at this
    exact this
  have hX0s : ContDiff ℝ ∞ X0 :=
    (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).add contDiff_const
  have hF0s : ContDiff ℝ ∞ F0 := Pr.hf.smooth.smooth.comp (contDiff_id.const_smul b.ell0⁻¹)
  have hΨs : ContDiff ℝ ∞ Ψ0 :=
    ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hX0s))).mul hF0s)
  have hpd : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y ↦ pd i Ψ0 y) := fun i ↦ by
    unfold pd
    exact (hΨs.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
  have hpg : ContDiff ℝ ∞ (perpGrad Ψ0) := by
    change ContDiff ℝ ∞ (fun y ↦ -(pd 1 Ψ0 y) • e 0 + (pd 0 Ψ0 y) • e 1)
    exact ((hpd 1).neg.smul contDiff_const).add ((hpd 0).smul contDiff_const)
  have hrad : DifferentiableAt ℝ (fun y : R2 ↦ (g.rad y)⁻¹) (y + T'.xc t) := by
    have h1 : DifferentiableAt ℝ (fun y : R2 ↦ g.rad y) (y + T'.xc t) := by
      have hp : DifferentiableAt ℝ (fun y : R2 ↦ y 1) (y + T'.xc t) :=
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).differentiableAt
      change DifferentiableAt ℝ (fun y : R2 ↦ g.r₀ + y 1) (y + T'.xc t)
      exact (differentiableAt_const _).add hp
    exact h1.inv hy.ne'
  have hv : DifferentiableAt ℝ (vOfPsi g Ψ0) (y + T'.xc t) := by
    change DifferentiableAt ℝ (fun y ↦ -((Ring3D.rr g.r₀ y)⁻¹) • perpGrad Ψ0 y) (y + T'.xc t)
    exact hrad.neg.smul ((hpg.differentiable (by simp)) _)
  rw [hfun]
  have hv' : DifferentiableAt ℝ (vOfPsi g Ψ0) ((fun x : R2 ↦ x + T'.xc t) y) := hv
  have hcmp := DifferentiableAt.comp y hv' ((differentiableAt_id).add_const (T'.xc t))
  exact hcmp

/-- The velocity gradient `D` of the node background is the sum of the gradients of the older layer
velocities plus the rate times the steering gradient. -/
theorem run_solvesStagePre_aux_D {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (T' : Tower.TowerData g κc Pr) (Z : ℝ → E F) (υ : ℝ → ℝ)
    (m : ℕ) (t : ℝ)
    (htIn : T'.pl.tIn m ≤ t)
    (hvel : ∀ y, UltAt F Z υ m (fieldsUpTo F Kop Pr κc ops Z υ m) t y = T'.Vlt m t (y - T'.xc t))
    (hnd : nodeN F Z m t = T'.node m t)
    (hdv : DifferentiableAt ℝ (vStAt F Z υ t) (T'.node m t))
    (hdf : ∀ i : Fin m, DifferentiableAt ℝ ((fieldOf F Kop Pr κc ops Z υ i.val).v t)
      (T'.node m t - nodeN F Z i.val t)) :
    (T'.nbg m t).D t = (∑ i : Fin m,
      fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i.val).v t) (nodeN F Z m t - nodeN F Z i.val t)) +
      υ t • vStGrad F (g.rad (xcOf F Z t)) (nodeN F Z m t - xcOf F Z t) := by
  have hU : (T'.nbg m t).U t = fun x ↦ T'.Vlt m t (T'.nodeRel m t + x) -
      derivWithin (T'.node m) (Icc (T'.pl.tIn m) t) t := by
    funext x
    change T'.Vlt m (min t t) (T'.nodeRel m (max (min t t) (T'.pl.tIn m)) + x) -
        derivWithin (T'.node m) (Icc (T'.pl.tIn m) t) (max (min t t) (T'.pl.tIn m)) = _
    simp only [min_self, max_eq_left htIn]
  have hVlt : T'.Vlt m t = fun w ↦
      UltAt F Z υ m (fieldsUpTo F Kop Pr κc ops Z υ m) t (w + T'.xc t) := by
    cas
  have hsum : HasFDerivAt (UltAt F Z υ m (fieldsUpTo F Kop Pr κc ops Z υ m) t)
      (υ t • vStGrad F (g.rad (xcOf F Z t)) (T'.node m t - xcOf F Z t) +
        ∑ i : Fin m, fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i.val).v t)
          (T'.node m t - nodeN F Z i.val t)) (T'.node m t) := by
    have h1 : HasFDerivAt (vStAt F Z υ t)
        (υ t • vStGrad F (g.rad (xcOf F Z t)) (T'.node m t - xcOf F Z t)) (T'.node m t) := by
      rw [← Cof_deriv_along_aux_vStAt F Z υ t _ hdv]; exact hdv.hasFDerivAt
    have h2 : ∀ i : Fin m, HasFDerivAt (fun y ↦
        (fieldsUpTo F Kop Pr κc ops Z υ m i).v t (y - nodeN F Z i.val t))
        (fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i.val).v t) (T'.node m t - nodeN F Z i.val t))
          (T'.node m t) := by
      intro i
      rw [fieldsUpTo_apply]
      have hsub : HasFDerivAt (fun y : R2 ↦ y - nodeN F Z i.val t) (ContinuousLinearMap.id ℝ R2)
          (T'.node m t) :=
        hasFDerivAt_sub_const _
      have h := (hdf i).hasFDerivAt.comp (T'.node m t) hsub
      refine h.congr_fderiv ?_
      rw [ContinuousLinearMap.comp_id]
    have h := h1.add (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ h2 i)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp only [UltAt, Pi.add_apply, Finset.sum_apply])
  change fderiv ℝ ((T'.nbg m t).U t) 0 = _
  rw [hU, fderiv_sub_const, fderiv_comp_add_left, add_zero, hVlt, fderiv_comp_add_right]
  unfold Tower.TowerData.nodeRel
  rw [sub_add_cancel, hsum.fderiv, hnd, add_comm]

/-- The gradient of `Vlt m` at the node in the same form. -/
theorem run_solvesStagePre_aux_DVlt {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (T' : Tower.TowerData g κc Pr) (Z : ℝ → E F) (υ : ℝ → ℝ)
    (m : ℕ) (t : ℝ)
    (htIn : T'.pl.tIn m ≤ t)
    (hvel : ∀ y, UltAt F Z υ m (fieldsUpTo F Kop Pr κc ops Z υ m) t y = T'.Vlt m t (y - T'.xc t))
    (hnd : nodeN F Z m t = T'.node m t)
    (hdv : DifferentiableAt ℝ (vStAt F Z υ t) (T'.node m t))
    (hdf : ∀ i : Fin m, DifferentiableAt ℝ ((fieldOf F Kop Pr κc ops Z υ i.val).v t)
      (T'.node m t - nodeN F Z i.val t)) :
    fderiv ℝ (T'.Vlt m t) (T'.nodeRel m t) =
      (∑ i : Fin m, fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i.val).v t)
        (nodeN F Z m t - nodeN F Z i.val t)) +
      υ t • vStGrad F (g.rad (xcOf F Z t)) (nodeN F Z m t - xcOf F Z t) := by
  rw [← run_solvesStagePre_aux_D F Kop Pr κc ops T' Z υ m t htIn hvel hnd hdv hdf]
  change _ = fderiv ℝ ((T'.nbg m t).U t) 0
  have hU : (T'.nbg m t).U t = fun x ↦ T'.Vlt m t (T'.nodeRel m t + x) -
      derivWithin (T'.node m) (Icc (T'.pl.tIn m) t) t := by
    funext x
    change T'.Vlt m (min t t) (T'.nodeRel m (max (min t t) (T'.pl.tIn m)) + x) -
        derivWithin (T'.node m) (Icc (T'.pl.tIn m) t) (max (min t t) (T'.pl.tIn m)) = _
    simp only [min_self, max_eq_left htIn]
  rw [hU, fderiv_sub_const, fderiv_comp_add_left, add_zero]

/-- The rotated gradient of the stirrer profile `H` is differentiable at 0. -/
theorem run_solvesStagePre_aux_perpGrad (Pr : Profiles) :
    HasFDerivAt (perpGrad Pr.H) (fderiv ℝ (perpGrad Pr.H) 0) 0 := by
  have hpd : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ pd i Pr.H x) := fun i ↦ by
    unfold pd
    exact (Pr.hH.smooth.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
  have hV : ContDiff ℝ ∞ (perpGrad Pr.H) := by
    change ContDiff ℝ ∞ (fun x ↦ -(pd 1 Pr.H x) • e 0 + (pd 0 Pr.H x) • e 1)
    exact ((hpd 1).neg.smul contDiff_const).add ((hpd 0).smul contDiff_const)
  exact ((hV.differentiable (by simp)).differentiableAt).hasFDerivAt

/-- During the era of layer `m`, the drift rate of its node background is `v_r / r` at the node and
`exp (imu)` is the ratio of distances to the axis. -/
theorem run_solvesStagePre_aux_imu {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : Tower.TowerData g κc Pr) (m : ℕ) (t₁ : ℝ)
    (hnode : ∀ u ∈ Icc (T'.pl.tIn m) t₁,
      HasDerivWithinAt (T'.node m) (T'.Vlt m u (T'.nodeRel m u)) (Icc (T'.pl.tIn m) t₁) u)
    (hvcont : ContinuousOn (fun u ↦ T'.Vlt m u (T'.nodeRel m u)) (Icc (T'.pl.tIn m) t₁))
    (hrad : ∀ u ∈ Icc (T'.pl.tIn m) t₁, 0 < g.rad (T'.node m u)) (htIn0 : 0 ≤ T'.pl.tIn m) :
    (∀ u ∈ Ioo (T'.pl.tIn m) t₁, (T'.nbg m t₁).mu u =
      (T'.Vlt m u (T'.nodeRel m u)) 1 / g.rad (T'.node m u)) ∧
    (∀ t ∈ Ioo (T'.pl.tIn m) t₁,
      Real.exp ((T'.nbg m t₁).imu t) = g.rad (T'.node m t) / g.rad (T'.node m (T'.pl.tIn m)) ∧
      HasDerivAt (T'.nbg m t₁).imu ((T'.nbg m t₁).mu t) t) := by
  set Fr : ℝ → ℝ := fun u ↦ (T'.Vlt m u (T'.nodeRel m u)) 1 / g.rad (T'.node m u)
  have hnd : ∀ u ∈ Ioo (T'.pl.tIn m) t₁, HasDerivAt (T'.node m) (T'.Vlt m u (T'.nodeRel m u)) u :=
    fun u hu ↦
    (hnode u ⟨hu.1.le, hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have hmu : ∀ u ∈ Ioo (T'.pl.tIn m) t₁, (T'.nbg m t₁).mu u = Fr u := by
    intro u hu
    have hxc : (T'.nbg m t₁).xc =ᶠ[𝓝 u] T'.node m := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu'
      change T'.node m (max (min u' t₁) (T'.pl.tIn m)) +
          (u' - max (min u' t₁) (T'.pl.tIn m)) •
            derivWithin (T'.node m) (Icc (T'.pl.tIn m) t₁) (max (min u' t₁) (T'.pl.tIn m)) =
              T'.node m u'
      rw [min_eq_left hu'.2.le, max_eq_left hu'.1.le, sub_self, zero_smul, add_zero]
    have hxcu : (T'.nbg m t₁).xc u = T'.node m u := hxc.self_of_nhds
    have hdw : derivWithin (T'.nbg m t₁).xc (Ici 0) u = T'.Vlt m u (T'.nodeRel m u) := by
      rw [(hxc.filter_mono nhdsWithin_le_nhds).derivWithin_eq hxcu]
      exact (hnd u hu).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 u (htIn0.trans hu.1.le))
    change (derivWithin (T'.nbg m t₁).xc (Ici 0) u) 1 / g.rad ((T'.nbg m t₁).xc u) = Fr u
    rw [hdw, hxcu]
  set φ : ℝ → ℝ := fun u ↦ Real.log (g.rad (T'.node m u))
  have hφ' : ∀ u ∈ Ioo (T'.pl.tIn m) t₁, HasDerivAt φ (Fr u) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun u ↦ g.rad (T'.node m u)) ((T'.Vlt m u (T'.nodeRel m u)) 1) u := by
      change HasDerivAt (fun u ↦ g.r₀ + (T'.node m u) 1) _ u
      exact (((EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt u (hnd u hu))).const_add
          g.r₀
    exact h1.log (hrad u ⟨hu.1.le, hu.2.le⟩).ne'
  have hnodec : ContinuousOn (T'.node m) (Icc (T'.pl.tIn m) t₁) :=
    fun u hu ↦ (hnode u hu).continuousWithinAt
  have hradc : ContinuousOn (fun u ↦ g.rad (T'.node m u)) (Icc (T'.pl.tIn m) t₁) := by
    change ContinuousOn (fun u ↦ g.r₀ + (T'.node m u) 1) _
    exact continuousOn_const.add
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hnodec)
  have hφc : ContinuousOn φ (Icc (T'.pl.tIn m) t₁) := hradc.log fun u hu ↦ (hrad u hu).ne'
  have hFrc : ContinuousOn Fr (Icc (T'.pl.tIn m) t₁) :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hvcont).div hradc fun u hu ↦
      (hrad u hu).ne'
  have hid : ∀ t ∈ Ioo (T'.pl.tIn m) t₁, (T'.nbg m t₁).imu t = φ t - φ (T'.pl.tIn m) := by
    intro t ht
    have hint : IntervalIntegrable Fr MeasureTheory.volume (T'.pl.tIn m) t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1.le (hFrc.mono (Icc_subset_Icc_right ht.2.le))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
      (hφc.mono (Icc_subset_Icc_right ht.2.le)) (fun u hu ↦ hφ' u ⟨hu.1, hu.2.trans ht.2⟩) hint
    change (∫ s in (T'.nbg m t₁).tIn..t, (T'.nbg m t₁).mu s) = φ t - φ (T'.pl.tIn m)
    rw [← hftc]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
    have hu' : u ∈ Ioc (T'.pl.tIn m) t := by
      change u ∈ Set.uIoc (T'.pl.tIn m) t at hu
      rwa [uIoc_of_le ht.1.le] at hu
    exact hmu u ⟨hu'.1, hu'.2.trans_lt ht.2⟩
  refine ⟨hmu, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [hid t ht, Real.exp_sub, Real.exp_log (hrad t ⟨ht.1.le, ht.2.le⟩),
      Real.exp_log (hrad _ ⟨le_rfl, ht.1.le.trans ht.2.le⟩)]
  · have h1 : HasDerivAt (fun u ↦ φ u - φ (T'.pl.tIn m)) (Fr t) t := (hφ' t ht).sub_const _
    rw [hmu t ht]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact hid u hu

/-- Conjugating the ring amplitude generator by `diag(1, c⁻¹)` scales its two rates by `c` and `c⁻¹`
and removes the drift. -/
theorem run_solvesStagePre_aux_conjAlg (σa σb μ c : ℝ) (hc : c ≠ 0) :
    (-(μ * c⁻¹)) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1) +
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        c⁻¹ • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1)).comp
          (Layer.ampGenRing σa σb μ) =
    (Layer.ampGenRing (σa * c) (σb * c⁻¹) 0).comp
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        c⁻¹ • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1)) := by
  ext v i
  fin_cases i <;>
    simp [Layer.ampGenRing, Layer.ampGen, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, e] <;>
    field_simp; ring

/-- The conjugated amplitude propagator of a node recipe solves the linear equation with the
conjugated generator. -/
theorem run_solvesStagePre_aux_Rtil {g : RingGeom} {κ : ℝ} {M : ℕ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (t c : ℝ) (htin : B.tIn ∈ Icc B.tIn B.τ)
    (ht : t ∈ Ioo B.tIn B.τ)
    (himu : HasDerivAt B.imu (B.mu t) t) (hc : Real.exp (B.imu t) = c) :
    HasDerivAt (fun s ↦ R.Rtil s B.tIn)
      ((Layer.ampGenRing (B.sigma κ * R.ad t * c) (B.sigma κ * R.bd t * c⁻¹) 0).comp
        (R.Rtil t B.tIn)) t := by
  have hc0 : c ≠ 0 := by rw [← hc]; exact (Real.exp_pos _).ne'
  set P0 : R2 →L[ℝ] R2 := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) with hP0
  set Q1 : R2 →L[ℝ] R2 := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1) with hQ1
  set Dp : R2 →L[ℝ] R2 := P0 + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight
      (Real.exp (B.imu B.tIn) • e 1)
  have hRt : ∀ s, R.Rtil s B.tIn =
      (P0 + Real.exp (-B.imu s) • Q1).comp ((R.Rhat s B.tIn).comp Dp) := fun s ↦ by
    change ((EuclideanSpace.proj (0 : Fin 2)).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2)).smulRight (Real.exp (-B.imu s) • e 1)).comp
          ((R.Rhat s B.tIn).comp _) = _
    rw [Layer.Rtil_prop_aux_E1]
  have htI : t ∈ Icc B.tIn B.τ := ⟨ht.1.le, ht.2.le⟩
  have hN : HasDerivAt (fun s ↦ (R.Rhat s B.tIn).comp Dp)
      (((Layer.ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t)).comp
        (R.Rhat t B.tIn)).comp Dp) t := by
    have h := (R.prop.eqn B.tIn htin t htI).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact h.clm_comp (hasDerivAt_const t Dp) |>.congr_deriv (by simp)
  have hD : HasDerivAt (fun s ↦ P0 + Real.exp (-B.imu s) • Q1)
      ((-(B.mu t) * Real.exp (-B.imu t)) • Q1) t := by
    have h1 : HasDerivAt (fun s ↦ Real.exp (-B.imu s)) (Real.exp (-B.imu t) * -(B.mu t)) t :=
      himu.neg.exp
    have h2 := (h1.smul_const Q1).const_add P0
    exact h2.congr_deriv (by ring_nf)
  have hprod := hD.clm_comp hN
  have heq : (fun s ↦ (P0 + Real.exp (-B.imu s) • Q1).comp ((R.Rhat s B.tIn).comp Dp)) = fun s ↦
      R.Rtil s B.tIn :=
    funext fun s ↦ (hRt s).symm
  rw [heq] at hprod
  refine hprod.congr_deriv ?_
  have hexp : Real.exp (-B.imu t) = c⁻¹ := by rw [Real.exp_neg, hc]
  rw [hRt t, hexp]
  have halg := run_solvesStagePre_aux_conjAlg (B.sigma κ * R.ad t)
      (B.sigma κ * R.bd t) (B.mu t) c hc0
  rw [show (-(B.mu t) * c⁻¹) = -(B.mu t * c⁻¹) by ring]
  calc ((-(B.mu t * c⁻¹)) • Q1).comp ((R.Rhat t B.tIn).comp Dp) +
        (P0 + c⁻¹ • Q1).comp
          (((Layer.ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t)).comp
          (R.Rhat t B.tIn)).comp Dp)
      = ((-(B.mu t * c⁻¹)) • Q1 + (P0 + c⁻¹ • Q1).comp
          (Layer.ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t))).comp
            ((R.Rhat t B.tIn).comp Dp) := by
        rfl
    _ = ((Layer.ampGenRing (B.sigma κ * R.ad t * c) (B.sigma κ * R.bd t * c⁻¹) 0).comp
        (P0 + c⁻¹ • Q1)).comp
          ((R.Rhat t B.tIn).comp Dp) := by rw [hP0, hQ1, halg]
    _ = (Layer.ampGenRing (B.sigma κ * R.ad t * c) (B.sigma κ * R.bd t * c⁻¹) 0).comp
          ((P0 + c⁻¹ • Q1).comp ((R.Rhat t B.tIn).comp Dp)) := by
            rw [ContinuousLinearMap.comp_assoc]

/-- The true strain `StrueR k` of the parent wave vector in terms of the node gradients and the rate
of ψ. -/
private theorem run_solvesStagePre_aux_strain {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (ηc : ℝ → ℝ) (Cg : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hΓ : StepFactsCore Kop χ₀ hχ T T' b k pn c t₁ Γ)
    (t : ℝ) (ht : t ∈ Icc (T.pl.t k) t₁) :
    -(T'.StrueR k t) = inner ℝ (T'.pl.xiN k t)
      ((Dhat0 (frameOf T b k pn Γ.box.Tera)
        (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) +
        deriv T'.pl.ψ t • steerS0 (frameOf T b k pn Γ.box.Tera)
        ((historyOf T T' b k pn Γ.box.Tera) t)) (perp (T'.pl.xiN k t)) -
        deriv T'.pl.ψ t • perp (perp (T'.pl.xiN k t))) / ‖T'.pl.xiN k t‖ ^ 2 := by
  have htk : T.pl.t k ≤ t₁ := ht.1.trans ht.2
  obtain ⟨hbase0, hvSt, hlay⟩ :=
    run_solvesStagePre_aux_hist Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c t₁ Γ hrun hB hΓ htk
  obtain ⟨hA, -, -, htk₁, -, -, -, -, -, -, -, -, _, -, -, -, -, hreal, hNK, -⟩ := hrun
  have hAp := hA.pl
  have ht₁T : t₁ ≤ Γ.box.Tera := by linarith [hΓ.room, hΓ.r_pos]
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInTT : ∀ j, j ≤ k + 1 → T.pl.tIn j = T'.pl.tIn j := fun j hj ↦ by
    change T.pl.t (j - 1) = T'.pl.t (j - 1); exact ((hAp.times (j - 1) (by omega)).1).symm
  have hmono := hΓ.frameOK.tIn_mono
  have htInle : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    have := hmono m (k + 1) hm; rw [hFtIn m hm, hFtIn (k + 1) le_rfl] at this; exact this
  have htIn0 : ∀ m, m ≤ k + 1 → 0 ≤ T.pl.tIn m := fun m hm ↦ by
    rw [← hFtIn m hm]; exact (hΓ.frameOK.tIn_mem m hm).1
  have ht0 : 0 ≤ t := (hΓ.tk_nonneg).trans ht.1
  have hreads := fun s ↦ historyOf_reads_fields Pr T T' b k pn Γ.box.Tera s
  have hxc : ∀ s ∈ Icc 0 t₁,
      xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) s = T'.xc s :=
    fun s _ ↦ (hreads s).2.2.2.1
  have hnodes : ∀ m, m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₁,
      HasDerivWithinAt (T'.node m) (T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₁) s :=
        fun m hm s hs ↦
    hNK.nodes m hm s hs ((htIn0 m hm).trans (by rw [htInTT m hm]; exact hs.1))
  have hnodeN : ∀ j, j ≤ k + 1 →
      ∀ u, nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) j u =
      T'.node j (max u (T.pl.tIn j)) := fun j hj u ↦ by
    unfold nodeN
    rw [dite_eq_left (show j < (frameOf T b k pn Γ.box.Tera).k + 2 by change j < k + 2; omega)]
    exact (hreads u).2.2.2.2.1 ⟨j, by show j < k + 2; omega⟩
  have hradN : ∀ j, j ≤ k + 1 → ∀ u ∈ Icc 0 t₁, 0 < g.rad (T'.node j (max u (T.pl.tIn j))) :=
    fun j hj u hu ↦ by
    have hm := hΓ.mem u hu (mem_closedBall_self hΓ.r_pos.le)
    have := hm.2.2.2.2.1 ⟨j, by change j < k + 2; omega⟩
    exact run_solvesStagePre_aux_radPos g _ this
  have hfield : ∀ n, n ≤ k + 2 → ∀ i, i < n →
      ∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn i) t₁, 0 ≤ s →
      (fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera)
        (rateHist T') i).v s = fun x ↦ T'.pl.uL i s (x + T'.nodeRel i s) := by
    intro n hn i hi s hs hs0
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; exact (hbase0 s ⟨hs0, hs.2⟩).2.2
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact ((hlay i' (by omega)).2 s hs).2.2
  have hvel : ∀ n, n ≤ k + 2 → ∀ s ∈ Icc 0 t₁, (∀ i, i < n → T.pl.tIn i ≤ s) → ∀ y,
      UltAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') n
        (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') n) s y = T'.Vlt n s (y - T'.xc s) := fun n hn s hs hins y ↦
    run_solvesStagePre_aux_velL (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) T'
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₁ hvSt
      (fun j s _ ↦ by
        have hj2 : j.val < k + 2 := j.isLt
        change T'.node j.val (max s (T.pl.tIn j.val)) =
            T'.node j.val (max s ((frameOf T b k pn Γ.box.Tera).tIn j.val))
        rw [hFtIn j.val (by omega)])
      n hn (hfield n hn) s hs (fun i hi ↦ by rw [hFtIn i (by omega)]; exact hins i hi) y
  have hinsAll : ∀ i, i < k + 2 → T.pl.tIn i ≤ t := fun i hi ↦ (htInle i (by omega)).trans ht.1
  have hdiffAt : ∀ m, m ≤ k + 1 → ∀ i, i < m → DifferentiableAt ℝ
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera)
        (rateHist T') i).v t) (T'.node m t - nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k
          pn Γ.box.Tera) i t) := by
    intro m hm i hi
    rw [hfield (k + 2) le_rfl i (by omega) t
        ⟨by rw [hFtIn i (by omega)]; exact hinsAll i (by omega), ht.2⟩ ht0,
      hnodeN i (by omega), max_eq_left (hinsAll i (by omega))]
    have hpt : 0 < g.rad (T'.node m t - T'.node i t + T'.nodeRel i t + T'.xc t) := by
      unfold Tower.TowerData.nodeRel
      rw [show T'.node m t - T'.node i t + (T'.node i t - T'.xc t) + T'.xc t = T'.node m t by abel]
      have := hradN m hm t ⟨ht0, ht.2⟩; rwa [max_eq_left (hinsAll m (by omega))] at this
    have hd : DifferentiableAt ℝ (T'.pl.uL i t) (T'.node m t - T'.node i t + T'.nodeRel i t) := by
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; exact run_solvesStagePre_aux_diffBaseAt T' b Cg hB t ht0 _ hpt
      · exact run_solvesStagePre_aux_diffRealAt Kop χ₀ T' i t₁ t (hreal i hpos (by omega))
          ⟨by rw [← htInTT i (by omega)]; exact hinsAll i (by omega), ht.2⟩ _ hpt
    have hc := DifferentiableAt.comp (T'.node m t - T'.node i t) hd
        ((differentiableAt_id).add_const (T'.nodeRel i t))
    exact hc
  have hD : ∀ m, 1 ≤ m → m ≤ k + 1 → (T'.nbg m t).D t =
      (∑ i : Fin m,
        fderiv ℝ ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') i.val).v t)
          (nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) m t -
            nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) i.val t)) +
      rateHist T' t • vStGrad (frameOf T b k pn Γ.box.Tera)
        (g.rad (xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) t))
        (nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) m t -
          xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) t) := by
    intro m _ hm
    have hndm : nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) m t =
        T'.node m t := by
      rw [hnodeN m hm, max_eq_left (hinsAll m (by omega))]
    refine run_solvesStagePre_aux_D (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) T'
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') m t
        (by rw [← htInTT m hm]; exact hinsAll m (by omega))
      (hvel m (by omega) t ⟨ht0, ht.2⟩ (fun i hi ↦ hinsAll i (by omega))) hndm ?_
      (fun i ↦ hdiffAt m hm i.val i.isLt)
    have := hradN m hm t ⟨ht0, ht.2⟩
    rw [max_eq_left (hinsAll m (by omega))] at this
    exact run_solvesStagePre_aux_diffSt (frameOf T b k pn Γ.box.Tera)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t _ this
  have hnN : ∀ j (hj : j ≤ k + 1),
      nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) j t =
      ((historyOf T T' b k pn Γ.box.Tera) t).2.2.2.2.1 ⟨j, by change j < k + 2; omega⟩ :=
    fun j hj ↦ by
    unfold nodeN
    rw [dite_eq_left (show j < (frameOf T b k pn Γ.box.Tera).k + 2 by change j < k + 2; omega)]
    rfl
  by_cases hk : k = 0
  · subst hk
    have hD₀J : Dhat0 (frameOf T b 0 pn Γ.box.Tera)
        (nodeGrads (frameOf T b 0 pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b 0 pn Γ.box.Tera) (rateHist T') t) +
        deriv T'.pl.ψ t • steerS0 (frameOf T b 0 pn Γ.box.Tera)
          (historyOf T T' b 0 pn Γ.box.Tera t) = deriv T'.pl.ψ t • Jop := by
      cas
    rw [hD₀J]
    unfold Tower.TowerData.StrueR
    rw [ite_eq_left rfl]
    have hDlt : T'.pl.Dlt 0 t = deriv T'.pl.ψ t • fderiv ℝ (perpGrad Pr.H) 0 := by
      change fderiv ℝ ((T'.pl.bg 0 t).U t) 0 = _
      have hU : (T'.pl.bg 0 t).U t = deriv T'.pl.ψ t • perpGrad Pr.H := by
        funext x
        rw [Pi.smul_apply]
        change T'.pl.Ult 0 (min t t) x = _
        unfold Tower.TowerData.Ult Tower.TowerData.uSt
        rw [min_self, Finset.sum_range_zero, add_zero]
      rw [hU]
      exact ((run_solvesStagePre_aux_perpGrad Pr).const_smul (deriv T'.pl.ψ t)).fderiv
    unfold Tower.TowerData.Strue
    rw [hDlt, smul_apply, smul_apply,
        (BoussinesqBlowup.Evolution.Tower.steeringProfile_core_jets Pr).2.1,
      Cof_deriv_along_aux_Jop_apply]
    ring
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    unfold Tower.TowerData.StrueR
    rw [ite_eq_right hk]
    have hG : fderiv ℝ (T'.Vlt k t) (T'.nodeRel k t) =
        Dhat0 (frameOf T b k pn Γ.box.Tera)
        (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) +
        deriv T'.pl.ψ t • steerS0 (frameOf T b k pn Γ.box.Tera)
        ((historyOf T T' b k pn Γ.box.Tera) t) := by
      have hndk : nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) k t =
          T'.node k t := by rw [hnodeN k (by omega), max_eq_left (hinsAll k (by omega))]
      have hrk : 0 < g.rad (T'.node k t) := by
        have := hradN k (by omega) t ⟨ht0, ht.2⟩; rwa [max_eq_left (hinsAll k (by omega))] at this
      rw [run_solvesStagePre_aux_DVlt (frameOf T b k pn Γ.box.Tera) Kop Pr κc
          (recipeOps g Pr κc χ₀ hχ) T' (historyOf T T' b k pn Γ.box.Tera) (rateHist T') k t
        (by rw [← htInTT k (by omega)]; exact hinsAll k (by omega))
        (hvel k (by omega) t ⟨ht0, ht.2⟩ (fun i hi ↦ hinsAll i (by omega))) hndk
        (run_solvesStagePre_aux_diffSt (frameOf T b k pn Γ.box.Tera)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t _ hrk) (fun i ↦
          hdiffAt k (by omega) i.val i.isLt)]
      unfold Dhat0 steerS0
      rw [dite_eq_right (show ¬ (frameOf T b k pn Γ.box.Tera).k = 0 from hk),
          dite_eq_right (show ¬ (frameOf T b k pn Γ.box.Tera).k = 0 from hk)]
      congr 1
      · unfold nodeGrads
        rw [Fin.sum_univ_eq_sum_range (fun m ↦
            fderiv ℝ ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (historyOf T T' b k pn Γ.box.Tera) (rateHist T') m).v t)
          (nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) k t -
            nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) m t)) k]
        change _ = ∑ m : Fin (k - 1 + 1),
            fderiv ℝ ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (historyOf T T' b k pn Γ.box.Tera) (rateHist T') m.val).v t)
          (nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (k - 1 + 1) t -
            nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) m.val t)
        rw [Fin.sum_univ_eq_sum_range (fun m ↦
            fderiv ℝ ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (historyOf T T' b k pn Γ.box.Tera) (rateHist T') m).v t)
          (nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (k - 1 + 1) t -
            nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) m t)) (k - 1 +
            1), Nat.sub_add_cancel hk1]
      · show rateHist T' t • _ = deriv T'.pl.ψ t • _
        rw [hnN k (by omega)]
        rfl
    rw [hG]
    ring

/-- If ψ' satisfies the strain equation with errors `e₀`, `e₁` and the denominator stays above
`1/2`, ψ' is the window law value `aW / (sigW - e₁)` plus the error. -/
theorem run_solvesStagePre_aux_lawSolve {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (ηc : ℝ → ℝ) (Cg : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hΓ : StepFactsCore Kop χ₀ hχ T T' b k pn c t₁ Γ)
    (t : ℝ) (ht : t ∈ Icc (T.pl.t k) t₁)
    (hJ : ∀ i : Fin (k + 1), ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t i‖ < Γ.RJ)
    (e₀ e₁ : ℝ) (hden : 1 / 2 <
      sigW (frameOf T b k pn Γ.box.Tera) ((historyOf T T' b k pn Γ.box.Tera) t) - e₁)
    (hψ : deriv T'.pl.ψ t = -(T'.StrueR k t) + e₀ + deriv T'.pl.ψ t * e₁) :
    deriv T'.pl.ψ t = (aW (frameOf T b k pn Γ.box.Tera) Γ.RJ ((historyOf T T' b k pn Γ.box.Tera) t)
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) + e₀) /
      denClamp (sigW (frameOf T b k pn Γ.box.Tera)
        ((historyOf T T' b k pn Γ.box.Tera) t) - e₁) := by
  have hstrain := run_solvesStagePre_aux_strain Kop hK χ₀ hχ ηc Cg T T' b hηb k pn c t₁ Γ
      hrun hB hΓ t ht
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInle : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    have := hΓ.frameOK.tIn_mono m (k + 1) hm
    rw [hFtIn m hm, hFtIn (k + 1) le_rfl] at this
    exact this
  obtain ⟨-, hpar, hlevr, -⟩ :=
    historyOf_reads T T' b k pn Γ.box.Tera t ((htInle (k + 1) le_rfl).trans ht.1)
    ((htInle k (by omega)).trans ht.1)
  have hlev' := hΓ.level t ⟨ht.1, ht.2⟩ _ (mem_closedBall_self hΓ.r_pos.le)
  have hn : T'.pl.xiN k t ≠ 0 := by
    intro h0
    have : level (frameOf T b k pn Γ.box.Tera) ((historyOf T T' b k pn Γ.box.Tera) t) = 0 := by
      rw [hlevr, h0, inner_zero_right]
    exact (hΓ.boxOK.lev.trans hlev').ne' this
  rw [hstrain] at hψ
  have hsol := run_solvesStagePre_aux_solve (T'.pl.xiN k t) hn
      (Dhat0 (frameOf T b k pn Γ.box.Tera)
        (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t))
      (steerS0 (frameOf T b k pn Γ.box.Tera) ((historyOf T T' b k pn Γ.box.Tera) t))
      (deriv T'.pl.ψ t) e₀ e₁ hψ
  have hRJ : 0 < Γ.RJ := (norm_nonneg _).trans_lt (hJ ⟨0, by omega⟩)
  have hclamp :
      clampOp Γ.RJ (Dhat0 (frameOf T b k pn Γ.box.Tera)
        (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t)) =
      Dhat0 (frameOf T b k pn Γ.box.Tera)
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) := by
    refine run_solvesStagePre_aux_clampOp _ ?_
    unfold Dhat0
    split_ifs with h0
    · rw [norm_zero]; exact hRJ
    · exact hJ _
  have haW : aW (frameOf T b k pn Γ.box.Tera) Γ.RJ ((historyOf T T' b k pn Γ.box.Tera) t)
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) =
      inner ℝ (T'.pl.xiN k t) (Dhat0 (frameOf T b k pn Γ.box.Tera)
        (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) (perp (T'.pl.xiN k t))) /
      ‖T'.pl.xiN k t‖ ^ 2 := by
    unfold aW; rw [hclamp, hpar]
  have hsig : sigW (frameOf T b k pn Γ.box.Tera) ((historyOf T T' b k pn Γ.box.Tera) t) =
      -inner ℝ (T'.pl.xiN k t) (steerS0 (frameOf T b k pn Γ.box.Tera)
        ((historyOf T T' b k pn Γ.box.Tera) t) (perp (T'.pl.xiN k t))) / ‖T'.pl.xiN k t‖ ^ 2 := by
    unfold sigW; rw [hpar]
  unfold denClamp
  rw [max_eq_left hden.le, haW]
  rw [hsig] at hden ⊢
  have hpos : (0 : ℝ) < -inner ℝ (T'.pl.xiN k t)
      (steerS0 (frameOf T b k pn Γ.box.Tera) ((historyOf T T' b k pn Γ.box.Tera) t)
      (perp (T'.pl.xiN k t))) / ‖T'.pl.xiN k t‖ ^ 2 - e₁ := by linarith
  exact (eq_div_iff hpos.ne').2 hsol

/-- On the window, the rate of ψ is the window law `lawW` applied to the history. -/
theorem run_solvesStagePre_aux_winId {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hΓ : StepFactsCore Kop χ₀ hχ T T' b k pn c t₁ Γ)
    (hJ : ∀ t ∈ Icc (T.pl.t k) t₁, ∀ i : Fin (k + 1),
      ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t i‖ < Γ.RJ)
    (t : ℝ) (ht : t ∈ Icc (T.pl.t k) t₁) (e₀ : ℝ) (hψ : deriv T'.pl.ψ t = -(T'.StrueR k t) + e₀) :
    deriv T'.pl.ψ t = (aW (frameOf T b k pn Γ.box.Tera) Γ.RJ ((historyOf T T' b k pn Γ.box.Tera) t)
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) + e₀) /
      denClamp (sigW (frameOf T b k pn Γ.box.Tera) ((historyOf T T' b k pn Γ.box.Tera) t)) := by
  have hsig : 3 / 4 < sigW (frameOf T b k pn Γ.box.Tera) ((historyOf T T' b k pn Γ.box.Tera) t) :=
    hΓ.sigW_ok t ⟨ht.1, ht.2⟩ _ (mem_closedBall_self hΓ.r_pos.le)
  have h := run_solvesStagePre_aux_lawSolve Kop hK χ₀ hχ ηc Cg T T' b hηb k pn c t₁ Γ hrun hB hΓ t
      ht (hJ t ⟨ht.1, ht.2⟩)
    e₀ 0 (by linarith) (by rw [mul_zero, add_zero]; exact hψ)
  rwa [sub_zero] at h

/-- During the open loop ψ' is minus the true strain plus the flat manoeuvre step. -/
theorem run_solvesStagePre_aux_openLaw {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hman : T'.pl.manStart (k + 1) ≤ t₁ →
      ∃ ψref pe C : ℝ → ℝ, ∃ SD : ℝ, ψref (T'.pl.manStart (k + 1)) =
        T'.pl.ψ (T'.pl.manStart (k + 1)) ∧
        (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁,
          HasDerivWithinAt ψref (-(T'.StrueR k t')) (Icc (T'.pl.manStart (k + 1)) t₁) t') ∧
        Tower.flatScheme.IsExcursion (T'.pl.psi0 (k + 1)) c.D pe C SD ∧
        (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁, C (T'.pl.slow k t') = T'.pl.childC k t' ∧
          T'.pl.ψ t' = ψref t' + pe (T'.pl.slow k t')))
    (htkm : T.pl.t k < T'.pl.manStart (k + 1)) (hϖ : 0 < T'.pl.varpiS k)
    (tEnd : ℝ) (hms : T'.pl.manStart (k + 1) ≤ tEnd) (hte : tEnd ≤ t₁)
    (hnc : ∀ s ∈ Ico 0 (T'.pl.slow k tEnd),
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s)) < 1)
    (t : ℝ) (ht : t ∈ Ioo (T'.pl.manStart (k + 1)) tEnd) :
    HasDerivAt T'.pl.ψ (-(T'.StrueR k t) + T'.pl.varpiS k * T'.pl.psi0 (k + 1) *
      deriv flatStep (T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)))) t := by
  have ht' : t ∈ Ioo (T.pl.t k) t₁ := ⟨htkm.trans ht.1, ht.2.trans_le hte⟩
  obtain ⟨ψref, pe, C, SD, -, hψref, hexc, hCψ⟩ := hman (hms.trans hte)
  obtain ⟨sv', σv', hpos, _, heq, -, hpe, -⟩ := hexc
  have hslow : ∀ t', T'.pl.slow k t' = T'.pl.varpiS k * (t' - T'.pl.manStart (k + 1)) := fun _ ↦ rfl
  have hofs : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := fun s ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hsv : T'.pl.slow k tEnd ≤ sv' := by
    by_contra hcon
    push Not at hcon
    have hofle : T'.pl.ofSlow k sv' ∈ Icc (T'.pl.manStart (k + 1)) t₁ := by
      unfold Tower.TowerData.ofSlow
      refine ⟨le_add_of_nonneg_right (div_nonneg hpos.le hϖ.le), ?_⟩
      have : sv' / T'.pl.varpiS k < tEnd - T'.pl.manStart (k + 1) := by
        rw [div_lt_iff₀ hϖ, mul_comm]; rw [hslow] at hcon; exact hcon
      linarith
    have hC := (hCψ _ hofle).1
    rw [hofs] at hC
    have := hnc sv' ⟨hpos.le, hcon⟩
    rw [← hC, heq] at this
    exact lt_irrefl _ this
  have hnear : ∀ᶠ t' in 𝓝 t, t' ∈ Ioo (T'.pl.manStart (k + 1)) tEnd := Ioo_mem_nhds ht.1 ht.2
  have heqf :
      (fun t' ↦ ψref t' + T'.pl.psi0 (k + 1) *
        flatStep (T'.pl.varpiS k * (t' - T'.pl.manStart (k + 1)))) =ᶠ[𝓝 t]
      T'.pl.ψ := by
    refine hnear.mono fun t' ht'' ↦ ?_
    have hmem' : t' ∈ Icc (T'.pl.manStart (k + 1)) t₁ := ⟨ht''.1.le, ht''.2.le.trans hte⟩
    have hs0 : 0 ≤ T'.pl.slow k t' := by rw [hslow]; exact mul_nonneg hϖ.le (sub_nonneg.2 ht''.1.le)
    have hssv : T'.pl.slow k t' ≤ sv' := by
      refine le_trans ?_ hsv
      rw [hslow, hslow]; exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht''.2.le _) hϖ.le
    rw [(hCψ t' hmem').2, hpe _ hs0]
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_left hssv]
    rfl
  have h1 : HasDerivAt ψref (-(T'.StrueR k t)) t :=
    (hψref t ⟨ht.1.le, ht'.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht'.2)
  have h2 : HasDerivAt (fun t' ↦
      T'.pl.psi0 (k + 1) * flatStep (T'.pl.varpiS k * (t' - T'.pl.manStart (k + 1))))
      (T'.pl.psi0 (k + 1) *
        (deriv flatStep (T'.pl.varpiS k * (t - T'.pl.manStart (k + 1))) * T'.pl.varpiS k)) t := by
    have hf : HasDerivAt flatStep (deriv flatStep (T'.pl.varpiS k * (t - T'.pl.manStart (k + 1))))
        (T'.pl.varpiS k * (t - T'.pl.manStart (k + 1))) :=
      ((ReducedSystem.flatStep_contDiff.differentiable (by simp)) _).hasDerivAt
    have hg : HasDerivAt (fun t' ↦ T'.pl.varpiS k * (t' - T'.pl.manStart (k + 1)))
        (T'.pl.varpiS k) t := by
      cas
    exact (hf.comp t hg).const_mul _
  have h := (h1.add h2).congr_of_eventuallyEq heqf.symm
  refine h.congr_deriv ?_
  ring

/-- If ψ' is the rate of a steering law `φ` on an interval, the history solves the tower system with
`φ` there. -/
theorem run_solvesStagePre_aux_ode {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hΓ : StepFactsCore Kop χ₀ hχ T T' b k pn c t₁ Γ)
    (φ : SteeringLaw (frameOf T b k pn Γ.box.Tera)) (t : ℝ) (ht : t ∈ Ioo (T.pl.t k) t₁)
    (hψ : HasDerivAt T'.pl.ψ (rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) φ
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) t) :
    HasDerivAt (historyOf T T' b k pn Γ.box.Tera)
      (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
        (Tower.TowerData.cwt T') t
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T')) t := by
  have htk : T.pl.t k ≤ t₁ := (ht.1.trans ht.2).le
  obtain ⟨hbase0, hvSt, hlay⟩ :=
    run_solvesStagePre_aux_hist Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c t₁ Γ hrun hB hΓ htk
  have hcoef := run_solvesStagePre_aux_coef Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c t₁ Γ hrun hB hΓ htk
  obtain ⟨hA, -, -, _, -, -, -, -, -, -, -, -, hψs, -, _, -, -, hreal, hNK, -⟩ := hrun
  have hAp := hA.pl
  have ht₁T : t₁ ≤ Γ.box.Tera := by linarith [hΓ.room, hΓ.r_pos]
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInTT : ∀ j, j ≤ k + 1 → T.pl.tIn j = T'.pl.tIn j := fun j hj ↦ by
    change T.pl.t (j - 1) = T'.pl.t (j - 1); exact ((hAp.times (j - 1) (by omega)).1).symm
  have hmono := hΓ.frameOK.tIn_mono
  have htInle : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    have := hmono m (k + 1) hm; rw [hFtIn m hm, hFtIn (k + 1) le_rfl] at this; exact this
  have htIn0 : ∀ m, m ≤ k + 1 → 0 ≤ T.pl.tIn m := fun m hm ↦ by
    rw [← hFtIn m hm]; exact (hΓ.frameOK.tIn_mem m hm).1
  have ht0 : 0 < t := (hΓ.tk_nonneg).trans_lt ht.1
  have ht01 : t ∈ Ioo 0 t₁ := ⟨ht0, ht.2⟩
  have hψc : ContinuousOn T'.pl.ψ (Icc 0 t₁) := hψs.continuousOn
  have hreads := fun s ↦ historyOf_reads_fields Pr T T' b k pn Γ.box.Tera s
  have hxc : ∀ s ∈ Icc 0 t₁,
      xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) s = T'.xc s :=
    fun s _ ↦ (hreads s).2.2.2.1
  have hnodes : ∀ m, m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₁,
      HasDerivWithinAt (T'.node m) (T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₁) s :=
        fun m hm s hs ↦
    hNK.nodes m hm s hs ((htIn0 m hm).trans (by rw [htInTT m hm]; exact hs.1))
  have hnodeN : ∀ j, j ≤ k + 1 →
      ∀ u, nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) j u =
      T'.node j (max u (T.pl.tIn j)) := fun j hj u ↦ by
    unfold nodeN
    rw [dite_eq_left (show j < (frameOf T b k pn Γ.box.Tera).k + 2 by change j < k + 2; omega)]
    exact (hreads u).2.2.2.2.1 ⟨j, by show j < k + 2; omega⟩
  have hradN : ∀ j, j ≤ k + 1 → ∀ u ∈ Icc 0 t₁, 0 < g.rad (T'.node j (max u (T.pl.tIn j))) :=
    fun j hj u hu ↦ by
    have hm := hΓ.mem u hu (mem_closedBall_self hΓ.r_pos.le)
    have := hm.2.2.2.2.1 ⟨j, by change j < k + 2; omega⟩
    exact run_solvesStagePre_aux_radPos g _ this
  have hκ27 : 0 < κc := by
    rw [hB.kapC_eq]; change 0 < kappa0 g b.Gbar0; unfold kappa0
    exact div_pos (mul_pos two_pos b.Gbar0_pos) (pow_pos g.r₀_pos 3)
  have hfield : ∀ n, n ≤ k + 2 → ∀ i, i < n →
      ∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn i) t₁, 0 ≤ s →
      (fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera)
        (rateHist T') i).v s = fun x ↦ T'.pl.uL i s (x + T'.nodeRel i s) := by
    intro n hn i hi s hs hs0
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; exact (hbase0 s ⟨hs0, hs.2⟩).2.2
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact ((hlay i' (by omega)).2 s hs).2.2
  have hvel : ∀ n, n ≤ k + 2 → ∀ s ∈ Icc 0 t₁, (∀ i, i < n → T.pl.tIn i ≤ s) → ∀ y,
      UltAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') n
        (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') n) s y = T'.Vlt n s (y - T'.xc s) := fun n hn s hs hins y ↦
    run_solvesStagePre_aux_velL (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) T'
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₁ hvSt
      (fun j s _ ↦ by
        have hj2 : j.val < k + 2 := j.isLt
        change T'.node j.val (max s (T.pl.tIn j.val)) =
            T'.node j.val (max s ((frameOf T b k pn Γ.box.Tera).tIn j.val))
        rw [hFtIn j.val (by omega)])
      n hn (hfield n hn) s hs (fun i hi ↦ by rw [hFtIn i (by omega)]; exact hins i hi) y
  have hinsAll : ∀ i, i < k + 2 → T.pl.tIn i ≤ t := fun i hi ↦ (htInle i (by omega)).trans ht.1.le
  have hsum : UltAtW (frameOf T b k pn Γ.box.Tera) (Tower.TowerData.cwt T')
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') ((frameOf T b k pn Γ.box.Tera).k + 2)
      (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') ((frameOf T b k pn Γ.box.Tera).k + 2)) t
        (xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) t) =
      ∑ m ∈ Finset.range (k + 2), (if T'.pl.tIn m ≤ t then T'.cwt m t • T'.pl.uL m t 0 else 0) := by
    unfold UltAtW
    rw [vStAt_centre, zero_add, show (frameOf T b k pn Γ.box.Tera).k + 2 = k + 2 from rfl,
      Finset.sum_range (fun m ↦ if T'.pl.tIn m ≤ t then T'.cwt m t • T'.pl.uL m t 0 else 0)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val < k + 2 := i.isLt
    rw [ite_eq_left (by rw [← htInTT i.val (by omega)]; exact hinsAll i.val hi), fieldsUpTo_apply,
      hfield (k + 2) le_rfl i.val hi t
        ⟨by rw [hFtIn i.val (by omega)]; exact hinsAll i.val hi, ht.2.le⟩ ht0.le,
      hnodeN i.val (by omega), max_eq_left (hinsAll i.val hi), hxc t ⟨ht0.le, ht.2.le⟩]
    change T'.cwt i.val t • T'.pl.uL i.val t (T'.xc t - T'.node i.val t + T'.nodeRel i.val t) = _
    unfold Tower.TowerData.nodeRel
    rw [show T'.xc t - T'.node i.val t + (T'.node i.val t - T'.xc t) = 0 by abel]
  have hOm : HasDerivAt (fun s ↦ (historyOf T T' b k pn Γ.box.Tera s).2.1)
      (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
        (Tower.TowerData.cwt T')
        t (historyOf T T' b k pn Γ.box.Tera) (rateHist T')).2.1 t := by
    change HasDerivAt T'.pl.Om0 (κc * (frameOf T b k pn Γ.box.Tera).base.A0 *
        Real.sin (T'.pl.ψ t)) t
    rw [show (frameOf T b k pn Γ.box.Tera).base = T'.pl.base from hAp.base.symm]
    exact BoussinesqBlowup.Evolution.Tower.run_solvesStage_aux_Om0 T'.pl t₁ t hψc ht01
  have hxcDot : T'.xcDot t = UltAtW (frameOf T b k pn Γ.box.Tera) (Tower.TowerData.cwt T')
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T')
      ((frameOf T b k pn Γ.box.Tera).k + 2)
      (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera)
        (rateHist T') ((frameOf T b k pn Γ.box.Tera).k + 2)) t
        (xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) t) := by
    rw [hsum]; exact run_solvesStagePre_aux_xcDot T' k t₁ t hNK ht01
  have hc0 : HasDerivAt (fun s ↦ (historyOf T T' b k pn Γ.box.Tera s).2.2.1)
      (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
        (Tower.TowerData.cwt T')
        t (historyOf T T' b k pn Γ.box.Tera) (rateHist T')).2.2.1 t := by
    change HasDerivAt T'.basePhaseOff (inner ℝ (frameE2 (T'.pl.ψ t)) _) t
    rw [← hxcDot]
    exact run_solvesStagePre_aux_c0 T' k t₁ t hNK hψc ht01
  have hx : HasDerivAt (fun s ↦ (historyOf T T' b k pn Γ.box.Tera s).2.2.2.1)
      (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
        (Tower.TowerData.cwt T')
        t (historyOf T T' b k pn Γ.box.Tera) (rateHist T')).2.2.2.1 t := by
    change HasDerivAt T'.xc _ t
    rw [show (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
        (Tower.TowerData.cwt T') t (historyOf T T' b k pn Γ.box.Tera)
      (rateHist T')).2.2.2.1 = _ from hsum]
    exact (hNK.centre t ⟨ht0.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht0 ht.2)
  have hnod : ∀ j : Fin ((frameOf T b k pn Γ.box.Tera).k + 2),
      HasDerivAt (fun s ↦ (historyOf T T' b k pn Γ.box.Tera s).2.2.2.2.1 j)
        ((G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
          (Tower.TowerData.cwt T') t (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T')).2.2.2.2.1 j) t := by
    intro j
    have hj2 : j.val < k + 2 := j.isLt
    have hj : j.val ≤ k + 1 := by omega
    have htj : T'.pl.tIn j.val < t := by
      rw [← htInTT j.val hj]; exact (htInle j.val hj).trans_lt ht.1
    have h := run_solvesStagePre_aux_node T T' k t₁ t hNK j.val hj (htInTT j.val hj)
      (by rw [← htInTT j.val hj]; exact htIn0 j.val hj) ⟨htj, ht.2⟩
    refine h.congr_deriv ?_
    change T'.Vlt j.val t (T'.nodeRel j.val t) =
      UltAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') j.val _ t
        (nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) j.val t)
    rw [hvel j.val (by omega) t ⟨ht0.le, ht.2.le⟩ (fun i hi ↦ hinsAll i (by omega)),
        hnodeN j.val hj,
      max_eq_left (hinsAll j.val (by omega))]
    rfl
  have hP' : ∀ m, 1 ≤ m → m ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).P m = T'.pl.P m :=
    fun m _ hm ↦ by
    change (if m ≤ k then T.pl.P m else pn) = T'.pl.P m
    by_cases hmk : m ≤ k
    · rw [ite_eq_left hmk]; exact ((hAp.params m hmk).1).symm
    · rw [ite_eq_right hmk, show m = k + 1 by omega]; exact hΓ.pn_eq.symm
  have hlayer : ∀ i : Fin ((frameOf T b k pn Γ.box.Tera).k + 1),
      HasDerivAt (fun s ↦ (historyOf T T' b k pn Γ.box.Tera s).2.2.2.2.2 i)
        ((G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
          (Tower.TowerData.cwt T') t (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T')).2.2.2.2.2 i) t := by
    intro i
    have hik : i.val < k + 1 := i.isLt
    have him : i.val + 1 ≤ k + 1 := by omega
    have htIn : T.pl.tIn (i.val + 1) = T'.pl.tIn (i.val + 1) := htInTT _ him
    have hM : (T'.pl.P (i.val + 1)).M = ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M :=
      congrArg LayerParams.M (hP' _ (by omega) him).symm
    have htt : T'.pl.tIn (i.val + 1) < t := by rw [← htIn]; exact (htInle _ him).trans_lt ht.1
    have htI : t ∈ Icc (T'.pl.tIn (i.val + 1)) t₁ := ⟨htt.le, ht.2.le⟩
    have htin : T'.pl.tIn (i.val + 1) ∈ Icc (T'.pl.tIn (i.val + 1)) t₁ :=
      ⟨le_rfl, htt.le.trans ht.2.le⟩
    have hera : T'.pl.tIn (i.val + 1) < t₁ := htt.trans ht.2
    have hreal' : T'.RealisedAtRing Kop χ₀ (i.val + 1) t₁ := hreal (i.val + 1) (by omega) him
    have hbr := runRealised_of_realisedAtRing Kop Pr χ₀ hχ T' (i.val + 1) t₁ Γ.box.Tera hera.le ht₁T
      (hnodes _ him) hκ27 (by rw [← htInTT _ him]; exact htIn0 _ him)
      (fun s hs ↦ by
        have h := hradN _ him s ⟨(htIn0 _ him).trans (by rw [htInTT _ him]; exact hs.1), hs.2⟩
        rwa [max_eq_left (show T.pl.tIn (i.val + 1) ≤ s by rw [htInTT _ him]; exact hs.1)] at h)
      (hNK.nodes_cont _ him) hreal'
    have hsF : ∀ s, s ∈ Icc (T'.pl.tIn (i.val + 1)) t₁ →
        s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)) t₁ :=
      fun s hs ↦ by rw [hFtIn _ him, htIn]; exact hs
    have hU : ∀ s ∈ Icc (T'.pl.tIn (i.val + 1)) t₁, (T'.nbg (i.val + 1) t₁).U s =
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') (i.val + 1)).U s := fun s hs ↦ by cas
    obtain ⟨hX, hY⟩ := run_solvesStagePre_aux_XY (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) χ₀ T T'
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₁ i hM htIn (fun s ↦ rfl) (fun s ↦ rfl)
        hreal' hU t ⟨htt, ht.2⟩
    obtain ⟨R, hKin, -⟩ := hreal'
    have himu := run_solvesStagePre_aux_imu T' (i.val + 1) t₁ (hnodes _ him) (hNK.nodes_cont _ him)
      (fun u hu ↦ by
        have := hradN (i.val + 1) him u ⟨(htIn0 _ him).trans (by rw [htIn]; exact hu.1), hu.2⟩
        rwa [htIn, max_eq_left hu.1] at this)
      (by rw [← htIn]; exact htIn0 _ him)
    obtain ⟨hexp, himu'⟩ := himu.2 t ⟨htt, ht.2⟩
    have hconj : conjFactor (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera)
        (i.val + 1) t =
        g.rad (T'.node (i.val + 1) t) / g.rad (T'.node (i.val + 1) (T'.pl.tIn (i.val + 1))) := by
      unfold conjFactor
      rw [hnodeN _ him, hnodeN _ him, hFtIn _ him, max_self,
          max_eq_left ((htInle _ him).trans ht.1.le), htIn]
    have hRt := run_solvesStagePre_aux_Rtil R t _ htin ⟨htt, ht.2⟩ himu' (hexp.trans hconj.symm)
    have hYReq : ∀ s ∈ Ioo (T'.pl.tIn (i.val + 1)) t₁,
        ((historyOf T T' b k pn Γ.box.Tera s).2.2.2.2.2 i).2.2 = R.Rtil s (T'.pl.tIn (i.val + 1)) :=
          fun s hs ↦ by
      change T'.pl.Rhat (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) = _
      rw [htIn, max_eq_left hs.1.le, hKin.Rtil_eq _ htin s ⟨hs.1.le, hs.2.le⟩]
    have hsig : (T'.nbg (i.val + 1) t₁).sigma κc =
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') (i.val + 1)).toBackground.sigma κc := by
      unfold Layer.Background.sigma Layer.Background.Aflat Layer.Background.G
      have h1 : (T'.nbg (i.val + 1) t₁).tIn = T'.pl.tIn (i.val + 1) := rfl
      have h2 :
          (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') (i.val + 1)).toBackground.tIn = T'.pl.tIn (i.val + 1) := by
        change (frameOf T b k pn Γ.box.Tera).tIn (i.val + 1) = _; rw [hFtIn _ him, htIn]
      rw [h1, h2, (hbr.2 _ htin).2.1, ((hlay i.val him).1 _ (hsF _ htin)).2.1]
    have hcf := hcoef i.val him R hKin t (hsF t htI)
    have hYR : HasDerivAt (fun s ↦ ((historyOf T T' b k pn Γ.box.Tera s).2.2.2.2.2 i).2.2)
        (((G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
          (Tower.TowerData.cwt T') t (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T')).2.2.2.2.2 i).2.2) t := by
      have h := hRt.congr_of_eventuallyEq (f₁ := fun s ↦
          ((historyOf T T' b k pn Γ.box.Tera s).2.2.2.2.2 i).2.2)
        (Filter.eventually_of_mem (Ioo_mem_nhds htt ht.2) fun s hs ↦ hYReq s hs)
      refine h.congr_deriv ?_
      change (Layer.ampGenRing _ _ 0).comp (R.Rtil t (T'.pl.tIn (i.val + 1))) =
        (Layer.ampGenRing _ _ 0).comp
          (YROf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) i t)
      rw [show YROf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) i t =
          R.Rtil t (T'.pl.tIn (i.val + 1))
        from hYReq t ⟨htt, ht.2⟩, hsig, ← hcf.1, ← hcf.2]
    exact hX.prodMk (hY.prodMk hYR)
  have hψ' : HasDerivAt (fun s ↦ (historyOf T T' b k pn Γ.box.Tera s).1)
      (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
        (Tower.TowerData.cwt T')
        t (historyOf T T' b k pn Γ.box.Tera) (rateHist T')).1 t :=
    hψ
  exact hψ'.prodMk (hOm.prodMk
      (hc0.prodMk (hx.prodMk ((hasDerivAt_pi.2 hnod).prodMk (hasDerivAt_pi.2 hlayer)))))

/-- The same for the first `L` layers: the nodes and the layer data of the history solve their rows
of the tower system. -/
theorem run_solvesStagePre_aux_odeL {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (Γ : StepConsts k) (t₁ tlow : ℝ) (L : ℕ) (hL : L ≤ k + 1)
    (hF : FrameOK (frameOf T b k pn Γ.box.Tera) κc Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀)
    (ht₁T : t₁ ≤ Γ.box.Tera) (htlow0 : 0 ≤ tlow) (htlow : tlow < t₁)
    (hins : ∀ m, m ≤ L → T.pl.tIn m ≤ tlow) (ht00 : T.pl.tIn 0 = 0)
    (htInTT : ∀ j, j ≤ L → T.pl.tIn j = T'.pl.tIn j)
    (hbase : T.pl.base = T'.pl.base)
    (hP : ∀ m, 1 ≤ m → m ≤ L → (frameOf T b k pn Γ.box.Tera).P m = T'.pl.P m)
    (hfr : ∀ m, 1 ≤ m → m ≤ L → T.pl.frameAt m = T'.pl.frameAt m)
    (hB : T'.BaseOKRing Cg b) (hsteer : T'.SteerAlongRun ηc t₁)
    (hreal : ∀ m, 1 ≤ m → m ≤ L → T'.RealisedAtRing Kop χ₀ m t₁)
    (hcocy : ∀ m, 1 ≤ m → m ≤ L → ∀ s ∈ Icc (T'.pl.tIn m) t₁, ∀ t' ∈ Icc (T'.pl.tIn m) t₁,
      IsUnit (T'.pl.Phi m s (T'.pl.tIn m)) ∧
      T'.pl.Phi m t' s = (T'.pl.Phi m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Phi m s (T'.pl.tIn m))) ∧
      IsUnit (T'.pl.Rhat m s (T'.pl.tIn m)) ∧
      T'.pl.Rhat m t' s = (T'.pl.Rhat m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Rhat m s (T'.pl.tIn m))))
    (hnodes : ∀ m, m ≤ L → ∀ s ∈ Icc (T'.pl.tIn m) t₁,
      HasDerivWithinAt (T'.node m) (T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₁) s)
    (hnc : ∀ m, m ≤ L → ContinuousOn (fun u ↦ T'.Vlt m u (T'.nodeRel m u)) (Icc (T'.pl.tIn m) t₁))
    (hcentre : ∀ t' ∈ Icc 0 t₁, HasDerivWithinAt T'.xc
      (∑ m ∈ Finset.range (L + 1), (if T'.pl.tIn m ≤ t' then T'.cwt m t' • T'.pl.uL m t' 0 else 0))
        (Icc 0 t₁) t')
    (hcc : ContinuousOn T'.xcDot (Icc 0 t₁)) (hψc : ContinuousOn T'.pl.ψ (Icc 0 t₁))
    (hokn : ∀ j, j ≤ L → ∀ u ∈ Icc 0 t₁, g.NodeOK (T'.node j (max u (T.pl.tIn j))))
    (φ : SteeringLaw (frameOf T b k pn Γ.box.Tera)) (t : ℝ) (ht : t ∈ Ioo tlow t₁) :
    HasDerivAt (fun s ↦ ((historyOf T T' b k pn Γ.box.Tera) s).2.1)
      (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
        (Tower.TowerData.cwt T')
        t (historyOf T T' b k pn Γ.box.Tera) (rateHist T')).2.1 t ∧
    HasDerivAt (fun s ↦ ((historyOf T T' b k pn Γ.box.Tera) s).2.2.1)
      (inner ℝ (frameE2 (ψOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) t))
        (UltAtW (frameOf T b k pn Γ.box.Tera) (Tower.TowerData.cwt T')
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (L + 1)
          (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (L + 1)) t
          (xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) t))) t ∧
    HasDerivAt (fun s ↦ ((historyOf T T' b k pn Γ.box.Tera) s).2.2.2.1)
      (UltAtW (frameOf T b k pn Γ.box.Tera) (Tower.TowerData.cwt T')
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (L + 1)
        (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (L + 1)) t
        (xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) t)) t ∧
    (∀ j : Fin ((frameOf T b k pn Γ.box.Tera).k + 2), j.val ≤ L →
      HasDerivAt (fun s ↦ ((historyOf T T' b k pn Γ.box.Tera) s).2.2.2.2.1 j)
        ((G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
          (Tower.TowerData.cwt T') t (historyOf T T' b k pn Γ.box.Tera) (rateHist T')).2.2.2.2.1 j)
        t) ∧
    (∀ i : Fin ((frameOf T b k pn Γ.box.Tera).k + 1), i.val + 1 ≤ L →
      HasDerivAt (fun s ↦ ((historyOf T T' b k pn Γ.box.Tera) s).2.2.2.2.2 i)
        ((G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
          (Tower.TowerData.cwt T') t (historyOf T T' b k pn Γ.box.Tera) (rateHist T')).2.2.2.2.2 i)
        t) := by
  obtain ⟨hbase0, hvSt, hlay, hcoef⟩ :=
    run_solvesStagePre_aux_histL Cg Kop χ₀ hχ ηc T T' b hηb k pn Γ t₁ tlow L hL hF ht₁T htlow
    hins ht00 htInTT hbase hP hfr hB hsteer hreal hcocy hnodes hnc hokn
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htIn0 : ∀ m, m ≤ k + 1 → 0 ≤ T.pl.tIn m := fun m hm ↦ by
    rw [← hFtIn m hm]; exact (hF.tIn_mem m (by change m ≤ k + 1; omega)).1
  have ht0 : 0 < t := htlow0.trans_lt ht.1
  have ht01 : t ∈ Ioo 0 t₁ := ⟨ht0, ht.2⟩
  have hreads := fun s ↦ historyOf_reads_fields Pr T T' b k pn Γ.box.Tera s
  have hxc : ∀ s ∈ Icc 0 t₁, xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera)
      s = T'.xc s := fun s _ ↦ (hreads s).2.2.2.1
  have hinsAll : ∀ i, i < L + 1 → T.pl.tIn i ≤ t := fun i hi ↦ (hins i (by omega)).trans ht.1.le
  have hnodeN : ∀ j, j ≤ k + 1 →
      ∀ u, nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) j u =
      T'.node j (max u (T.pl.tIn j)) := fun j hj u ↦ by
    unfold nodeN
    rw [dite_eq_left (show j < (frameOf T b k pn Γ.box.Tera).k + 2 by change j < k + 2; omega)]
    exact (hreads u).2.2.2.2.1 ⟨j, by show j < k + 2; omega⟩
  have hradN : ∀ j, j ≤ L → ∀ u ∈ Icc 0 t₁, 0 < g.rad (T'.node j (max u (T.pl.tIn j))) :=
    fun j hj u hu ↦
    run_solvesStagePre_aux_radPos g _ (hokn j hj u hu)
  have hκ27 : 0 < κc := by
    rw [hB.kapC_eq]; change 0 < kappa0 g b.Gbar0; unfold kappa0
    exact div_pos (mul_pos two_pos b.Gbar0_pos) (pow_pos g.r₀_pos 3)
  have hfield : ∀ n, n ≤ L + 1 → ∀ i, i < n →
      ∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn i) t₁, 0 ≤ s →
      (fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') i).v s = fun x ↦
        T'.pl.uL i s (x + T'.nodeRel i s) := by
    intro n hn i hi s hs hs0
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; exact (hbase0 s ⟨hs0, hs.2⟩).2.2
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact ((hlay i' (by omega)).2 s hs).2.2
  have hvel : ∀ n, n ≤ L + 1 → ∀ s ∈ Icc 0 t₁, (∀ i, i < n → T.pl.tIn i ≤ s) → ∀ y,
      UltAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') n
        (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') n) s y = T'.Vlt n s (y - T'.xc s) :=
        fun n hn s hs hins' y ↦
    run_solvesStagePre_aux_velL (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) T'
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₁ hvSt
      (fun j s _ ↦ by
        have hj2 : j.val < k + 2 := j.isLt
        change T'.node j.val (max s (T.pl.tIn j.val)) =
            T'.node j.val (max s ((frameOf T b k pn Γ.box.Tera).tIn j.val))
        rw [hFtIn j.val (by omega)])
      n (by change n ≤ k + 2; omega) (hfield n hn) s hs (fun i hi ↦ by
        rw [hFtIn i (by omega)]; exact hins' i hi) y
  have hsum : UltAtW (frameOf T b k pn Γ.box.Tera) (Tower.TowerData.cwt T')
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (L + 1)
      (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (L + 1)) t
      (xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) t) =
      ∑ m ∈ Finset.range (L + 1), (if T'.pl.tIn m ≤ t then T'.cwt m t • T'.pl.uL m t 0 else 0) := by
    unfold UltAtW
    rw [vStAt_centre, zero_add,
        Finset.sum_range (fun m ↦ if T'.pl.tIn m ≤ t then T'.cwt m t • T'.pl.uL m t 0 else 0)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val < L + 1 := i.isLt
    rw [ite_eq_left (by rw [← htInTT i.val (by omega)]; exact hinsAll i.val hi), fieldsUpTo_apply,
      hfield (L + 1) le_rfl i.val hi t
        ⟨by rw [hFtIn i.val (by omega)]; exact hinsAll i.val hi, ht.2.le⟩ ht0.le,
      hnodeN i.val (by omega), max_eq_left (hinsAll i.val hi), hxc t ⟨ht0.le, ht.2.le⟩]
    change T'.cwt i.val t • T'.pl.uL i.val t (T'.xc t - T'.node i.val t + T'.nodeRel i.val t) = _
    unfold Tower.TowerData.nodeRel
    rw [show T'.xc t - T'.node i.val t + (T'.node i.val t - T'.xc t) = 0 by abel]
  refine ⟨?_, ?_, ?_, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · change HasDerivAt T'.pl.Om0 (κc * (frameOf T b k pn Γ.box.Tera).base.A0 *
        Real.sin (T'.pl.ψ t)) t
    rw [show (frameOf T b k pn Γ.box.Tera).base = T'.pl.base from hbase]
    exact BoussinesqBlowup.Evolution.Tower.run_solvesStage_aux_Om0 T'.pl t₁ t hψc ht01
  · have hxcDot : T'.xcDot t = UltAtW (frameOf T b k pn Γ.box.Tera) (Tower.TowerData.cwt T')
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (L + 1)
        (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (L + 1)) t
        (xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) t) := by
      rw [hsum]
      unfold Tower.TowerData.xcDot nodeVel
      exact ((hcentre t ⟨ht0.le, ht.2.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht0 ht.2))).derivWithin
          (uniqueDiffOn_Ici 0 t ht0.le)
    change HasDerivAt T'.basePhaseOff (inner ℝ (frameE2 (T'.pl.ψ t)) _) t
    rw [← hxcDot]
    have hf : (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) = fun s ↦
        inner ℝ (frameE2 (T'.pl.ψ s)) (T'.xcDot s) := by
      rfl
    have hcont : ContinuousOn (fun s ↦ inner ℝ (frameE2 (T'.pl.ψ s)) (T'.xcDot s)) (Icc 0 t₁) :=
      ((BoussinesqBlowup.Evolution.Tower.lawU_smooth_aux_frameE2.continuous.comp_continuousOn
        hψc).inner hcc)
    have hint : IntervalIntegrable (fun s ↦ inner ℝ (frameE2 (T'.pl.ψ s)) (T'.xcDot s))
        MeasureTheory.volume 0 t :=
      ContinuousOn.intervalIntegrable_of_Icc ht01.1.le (hcont.mono (Icc_subset_Icc_right ht01.2.le))
    have hmeas : StronglyMeasurableAtFilter (fun s ↦ inner ℝ (frameE2 (T'.pl.ψ s)) (T'.xcDot s))
        (𝓝 t) MeasureTheory.volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hcont.mono Ioo_subset_Icc_self) t ht01
    have hat : ContinuousAt (fun s ↦ inner ℝ (frameE2 (T'.pl.ψ s)) (T'.xcDot s)) t :=
      (hcont t ⟨ht01.1.le, ht01.2.le⟩).continuousAt (Icc_mem_nhds ht01.1 ht01.2)
    unfold Tower.TowerData.basePhaseOff
    rw [hf]
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hat
  · change HasDerivAt T'.xc _ t
    rw [hsum]
    exact (hcentre t ⟨ht0.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht0 ht.2)
  · have hj2 : j.val < k + 2 := j.isLt
    have htj : T'.pl.tIn j.val < t := by rw [← htInTT j.val hj]; exact (hins j.val hj).trans_lt ht.1
    have h0 : HasDerivAt (fun s ↦ T'.node j.val (max s (T.pl.tIn j.val)))
        (T'.Vlt j.val t (T'.nodeRel j.val t)) t := by
      have h := (hnodes j.val hj t ⟨htj.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds htj ht.2)
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds htj] with s hs
      rw [htInTT j.val hj, max_eq_left (le_of_lt hs)]
    refine h0.congr_deriv ?_
    change T'.Vlt j.val t (T'.nodeRel j.val t) =
      UltAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') j.val _ t
        (nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) j.val t)
    rw [hvel j.val (by omega) t ⟨ht0.le, ht.2.le⟩ (fun i hi ↦ hinsAll i (by omega)),
        hnodeN j.val (by omega),
      max_eq_left (hinsAll j.val (by omega))]
    rfl
  · have hik : i.val < k + 1 := i.isLt
    have him : i.val + 1 ≤ L := hi
    have htIn : T.pl.tIn (i.val + 1) = T'.pl.tIn (i.val + 1) := htInTT _ him
    have hM : (T'.pl.P (i.val + 1)).M = ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M :=
      congrArg LayerParams.M (hP _ (by omega) him).symm
    have htt : T'.pl.tIn (i.val + 1) < t := by rw [← htIn]; exact (hins _ him).trans_lt ht.1
    have htI : t ∈ Icc (T'.pl.tIn (i.val + 1)) t₁ := ⟨htt.le, ht.2.le⟩
    have htin : T'.pl.tIn (i.val + 1) ∈ Icc (T'.pl.tIn (i.val + 1)) t₁ :=
      ⟨le_rfl, htt.le.trans ht.2.le⟩
    have hera : T'.pl.tIn (i.val + 1) < t₁ := htt.trans ht.2
    have hreal' : T'.RealisedAtRing Kop χ₀ (i.val + 1) t₁ := hreal (i.val + 1) (by omega) him
    have hbr := runRealised_of_realisedAtRing Kop Pr χ₀ hχ T' (i.val + 1) t₁ Γ.box.Tera hera.le ht₁T
      (hnodes _ him) hκ27 (by rw [← htIn]; exact htIn0 (i.val + 1) (by omega))
      (fun s hs ↦ by
        have h :=
          hradN _ him s ⟨(htIn0 (i.val + 1) (by omega)).trans (by rw [htIn]; exact hs.1), hs.2⟩
        rwa [max_eq_left (show T.pl.tIn (i.val + 1) ≤ s by rw [htIn]; exact hs.1)] at h)
      (hnc _ him) hreal'
    have hsF : ∀ s, s ∈ Icc (T'.pl.tIn (i.val + 1)) t₁ →
        s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)) t₁ :=
      fun s hs ↦ by rw [hFtIn _ (by omega), htIn]; exact hs
    have hU : ∀ s ∈ Icc (T'.pl.tIn (i.val + 1)) t₁, (T'.nbg (i.val + 1) t₁).U s =
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') (i.val + 1)).U s := fun s hs ↦ by cas
    obtain ⟨hX, hY⟩ := run_solvesStagePre_aux_XY (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) χ₀ T T'
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₁ i hM htIn (fun s ↦ rfl) (fun s ↦ rfl)
        hreal' hU t ⟨htt, ht.2⟩
    obtain ⟨R, hKin, -⟩ := hreal'
    have himu := run_solvesStagePre_aux_imu T' (i.val + 1) t₁ (hnodes _ him) (hnc _ him)
      (fun u hu ↦ by
        have :=
          hradN (i.val + 1) him u ⟨(htIn0 (i.val + 1) (by omega)).trans
              (by rw [htIn]; exact hu.1), hu.2⟩
        rwa [htIn, max_eq_left hu.1] at this)
      (by rw [← htIn]; exact htIn0 (i.val + 1) (by omega))
    obtain ⟨hexp, himu'⟩ := himu.2 t ⟨htt, ht.2⟩
    have hconj : conjFactor (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera)
        (i.val + 1) t =
        g.rad (T'.node (i.val + 1) t) / g.rad (T'.node (i.val + 1) (T'.pl.tIn (i.val + 1))) := by
      unfold conjFactor
      rw [hnodeN _ (by omega), hnodeN _ (by omega), hFtIn _ (by omega), max_self,
          max_eq_left ((hins _ him).trans ht.1.le), htIn]
    have hRt := run_solvesStagePre_aux_Rtil R t _ htin ⟨htt, ht.2⟩ himu' (hexp.trans hconj.symm)
    have hYReq : ∀ s ∈ Ioo (T'.pl.tIn (i.val + 1)) t₁,
        ((historyOf T T' b k pn Γ.box.Tera s).2.2.2.2.2 i).2.2 = R.Rtil s (T'.pl.tIn (i.val + 1)) :=
          fun s hs ↦ by
      change T'.pl.Rhat (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) = _
      rw [htIn, max_eq_left hs.1.le, hKin.Rtil_eq _ htin s ⟨hs.1.le, hs.2.le⟩]
    have hsig : (T'.nbg (i.val + 1) t₁).sigma κc =
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') (i.val + 1)).toBackground.sigma κc := by
      unfold Layer.Background.sigma Layer.Background.Aflat Layer.Background.G
      have h1 : (T'.nbg (i.val + 1) t₁).tIn = T'.pl.tIn (i.val + 1) := rfl
      have h2 :
          (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') (i.val + 1)).toBackground.tIn = T'.pl.tIn (i.val + 1) := by
        change (frameOf T b k pn Γ.box.Tera).tIn (i.val + 1) = _; rw [hFtIn _ (by omega), htIn]
      rw [h1, h2, (hbr.2 _ htin).2.1, ((hlay i.val him).1 _ (hsF _ htin)).2.1]
    have hcf := hcoef i.val him R hKin t (hsF t htI)
    have hYR : HasDerivAt (fun s ↦ ((historyOf T T' b k pn Γ.box.Tera s).2.2.2.2.2 i).2.2)
        (((G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
          (Tower.TowerData.cwt T') t (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T')).2.2.2.2.2 i).2.2) t := by
      have h := hRt.congr_of_eventuallyEq (f₁ := fun s ↦
          ((historyOf T T' b k pn Γ.box.Tera s).2.2.2.2.2 i).2.2)
        (Filter.eventually_of_mem (Ioo_mem_nhds htt ht.2) fun s hs ↦ hYReq s hs)
      refine h.congr_deriv ?_
      change (Layer.ampGenRing _ _ 0).comp (R.Rtil t (T'.pl.tIn (i.val + 1))) =
        (Layer.ampGenRing _ _ 0).comp
          (YROf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) i t)
      rw [show YROf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) i t =
          R.Rtil t (T'.pl.tIn (i.val + 1))
        from hYReq t ⟨htt, ht.2⟩, hsig, ← hcf.1, ← hcf.2]
    exact hX.prodMk (hY.prodMk hYR)

end Evolution
end Ring
end EulerBlowup
