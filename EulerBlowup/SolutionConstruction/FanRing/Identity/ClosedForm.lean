/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.TangentCone.Prod
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStepSlow.Riccati
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.SolutionConstruction.FanRing.FanBounds
import CAS.CEGA
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness
import EulerBlowup.StageStep.NextStage.StateNext.Child

/-!
# The fan identity

We define the node correction `Mgrad` of the velocity gradient with its layer and steering parts
`MgradLayers` and `Msteer`, the effective buoyancy `kappaEff` and the buoyancy error `EOm`. The
node gradient and the steering matrix of the tower are in closed form (`Mgrad_node_eq_ring`,
`Msteer_eq_ring`), and the conjugation factor is an exponential of the integrated stretching
(`conjFactor_eq_exp_imu_fan`). This gives the fan identity for the true steering rate `StrueR`
(`fan_ident_ring`). Along the manoeuvre the transverse component of the child wave vector obeys an
ODE and the child coefficient a Riccati equation (`fan_step_slow_ring_s_unq_4_aux_pq_ode`,
`fan_step_slow_ring_s_unq_4_aux_riccati`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {K : (R2 → ℝ) → R2 → R2}
    {b : Tower.RingBaseParams g}

/-- The difference between the velocity gradient of the first `l` planar layers at node `l` and at
the centre. -/
@[expose] def MgradLayers (T : Tower.TowerData g κc Pr) (l : ℕ) (u : ℝ) : R2 →L[ℝ] R2 :=
  fderiv ℝ (fun x ↦ ∑ i ∈ Finset.range l, T.pl.uL i u x) (T.nodeRel l u) -
    fderiv ℝ (fun x ↦ ∑ i ∈ Finset.range l, T.pl.uL i u x) 0

/-- The difference between the steering velocity gradient at node `l` and at the centre. -/
@[expose] def Msteer (T : Tower.TowerData g κc Pr) (l : ℕ) (u : ℝ) : R2 →L[ℝ] R2 :=
  fderiv ℝ (T.vStS u) (T.nodeRel l u) - fderiv ℝ (T.vStS u) 0

/-- The node correction of the velocity gradient: `MgradLayers + Msteer`. -/
@[expose] def Mgrad (T : Tower.TowerData g κc Pr) (l : ℕ) (u : ℝ) : R2 →L[ℝ] R2 :=
  MgradLayers T l u + Msteer T l u

/-- The difference between the swirl gradient of the node background of layer `l` and the planar
gradient `Glt`. -/
@[expose] def MgradG (T : Tower.TowerData g κc Pr) (l : ℕ) (u : ℝ) : R2 :=
  (T.nbg l u).toBackground.G u - T.pl.Glt l u

/-- The effective buoyancy at node `l`, `κ_C exp(-imu)`, corrected by the conjugation factor. -/
@[expose] def kappaEff (T : Tower.TowerData g κc Pr) (l : ℕ) (u : ℝ) : ℝ :=
  (T.nbg l u).kappaC u * Real.exp (-((T.nbg l u).imu u))

/-- The buoyancy error `(κ_eff - κc) A_grad sin τ_tilt` of layer `l`. -/
@[expose] def EOm (T : Tower.TowerData g κc Pr) (l : ℕ) (u : ℝ) : ℝ :=
  (kappaEff T l u - κc) * T.pl.Agrad l u * Real.sin (T.pl.tauTilt l u)

/-- Along a regular partial run, the conjugation factor of layer `m` is `exp (imu)` of its node
background. -/
private theorem conjFactor_eq_exp_imu_fan_s_cyl_7_aux_run (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (k : ℕ) (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext t₁ : ℝ)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (m : ℕ) (hm : m ≤ k + 1) (τ : ℝ) (hτ : τ ∈ Icc (T'.pl.tIn m) t₁) :
    ∀ s ∈ Icc (T'.pl.tIn m) τ, T'.conjFactor m s = Real.exp ((T'.nbg m τ).imu s) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hkin, -⟩ := hrun
  have htIn0 : 0 ≤ T'.pl.tIn m := hreg.tIn_nonneg m hm
  have hrad : ∀ u ∈ Icc (T'.pl.tIn m) τ, 0 < g.rad (T'.node m u) := fun u hu ↦
    conjFactor_eq_exp_imu_s_cyl_7_aux_rad_pos g _ (hreg.nodesOK m hm u ⟨hu.1, hu.2.trans hτ.2⟩)
  rcases eq_or_lt_of_le hτ.1 with heq | hlt
  · intro s hs
    have hs0 : s = T'.pl.tIn m := le_antisymm (heq ▸ hs.2) hs.1
    subst hs0
    change g.rad (T'.node m (T'.pl.tIn m)) / g.rad (T'.node m (T'.pl.tIn m)) =
      Real.exp (∫ u in (T'.pl.tIn m)..(T'.pl.tIn m), (T'.nbg m τ).mu u)
    rw [div_self (hrad _ ⟨le_rfl, hτ.1⟩).ne', intervalIntegral.integral_same, Real.exp_zero]
  have hsub : Icc (T'.pl.tIn m) τ ⊆ Icc (T'.pl.tIn m) t₁ := Icc_subset_Icc le_rfl hτ.2
  exact conjFactor_eq_exp_imu_s_cyl_7_aux_core T' m τ htIn0 hlt
    (fun u hu ↦ (hkin.nodes m hm u (hsub hu) (htIn0.trans hu.1)).mono hsub)
    ((hkin.nodes_cont m hm).mono hsub) hrad

/-- Along the ring tower, the conjugation factor of layer `m` is `exp (imu)` of its node background,
the integrated drift of the node's distance to the axis. -/
theorem conjFactor_eq_exp_imu_fan (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (m : ℕ) (s τ : ℝ) (hs : T.pl.tIn m ≤ s) (hsτ : s ≤ τ) (hτ : τ < T.pl.Tstar) :
    T.conjFactor m s = Real.exp ((T.nbg m τ).imu s) := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, τ < T.pl.t k₀ := by
    by_contra h
    push Not at h
    exact (not_le.mpr hτ) (ciSup_le h)
  set k' : ℕ := max k₀ m + 1
  have hk'1 : 1 ≤ k' := by omega
  have hSR := (hT.state k' hk'1).1
  have hmono : T.pl.t k₀ ≤ T.pl.t k' :=
    hSR.t_mono.monotoneOn (show k₀ ≤ k' by omega) (show k' ≤ k' from le_rfl) (by omega)
  obtain ⟨c, t₁, ht₁, hrun, hreg⟩ := hT.self k' hk'1
  have hm : m ≤ k' - 1 + 1 := by omega
  exact conjFactor_eq_exp_imu_fan_s_cyl_7_aux_run K hK χ₀ hχ η T T (k' - 1) c _ _ _ _
      hrun hreg m hm τ
    ⟨hs.trans hsτ, by linarith⟩ s ⟨hs, hsτ⟩

/-- The unit-rate steering velocity seen from the centre. -/
@[expose] def vStUnit (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (u : ℝ) (x : R2) : R2 :=
  ReducedSystem.vSt g η T.xc (fun s ↦ s) u (T.xc u + x)

/-- The steering gradient at node `k` minus the quarter turn `Jop`, the deviation from rigid
rotation. -/
@[expose] def steerG (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (k : ℕ) (u : ℝ) : R2 →L[ℝ] R2 :=
  fderiv ℝ (vStUnit η T u) (T.nodeRel k u) - (Jop : R2 →L[ℝ] R2)

/-- `Mgrad` is the sum of its layer and steering parts. -/
theorem Mgrad_split_ring (T : Tower.TowerData g κc Pr) (k : ℕ) (u : ℝ) :
    Mgrad T k u = MgradLayers T k u + Msteer T k u := by rfl

/-- The gradient of the flow of the older layers at node `l` is the planar gradient `Dlt` plus the
node correction `Mgrad`. -/
private theorem Mgrad_node_eq_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ u ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar → ‖T.xc u‖ ≤ g.r₀ / 2 → ∀ l, l ≤ k + 1 →
      (∀ i, i < l → DifferentiableAt ℝ (T.pl.uL i u) (T.nodeRel l u)) →
      DifferentiableAt ℝ (T.vStS u) (T.nodeRel l u) →
      fderiv ℝ (T.Vlt l u) (T.nodeRel l u) = T.pl.Dlt l u + Mgrad T l u := by
  intro u hu huT hxcu l hl hdiffN hdiffS
  have hmonoT : Monotone T.pl.t := fun a b' hab ↦
    (hT.state (max b' 1 + 1) (by omega)).1.t_mono.monotoneOn (by simp; omega) (by simp; omega) hab
  have hu0 : 0 < u := by
    have : 0 ≤ T.pl.t k := by rw [← (hT.state 1 le_rfl).1.t_zero]; exact hmonoT (Nat.zero_le _)
    linarith [hu.1]
  have ht_le : ∀ i, i ≤ k → T.pl.t i ≤ u := fun i hi ↦ (hmonoT hi).trans hu.1.le
  obtain ⟨hD, hrun⟩ := hT.run k hk
  have hst : T.SteerAlongRun η (T.pl.t (k + 1)) := hrun.steering
  obtain ⟨hcut, hst'⟩ := hst
  obtain ⟨hv, -, -⟩ := hst' u ⟨hu0.le, hu.2.le⟩
  set c := deriv T.pl.ψ u
  have hJJ : ReducedSystem.Jclm = (Jop : R2 →L[ℝ] R2) := by
    ext x i
    fin_cases i <;> simp [ReducedSystem.Jclm, Jop, e, EuclideanSpace.inner_single_left]
  have hvS0 : HasFDerivAt (T.vStS u) (c • (Jop : R2 →L[ℝ] R2)) 0 := by
    obtain ⟨-, -, hF, -⟩ := ReducedSystem.vSt_eq_rotation_near_node g η hcut T.xc T.pl.ψ u hxcu
    have e1 : T.vStS u = fun x ↦ ReducedSystem.vSt g η T.xc T.pl.ψ u (T.xc u + x) := by
      funext x; simp only [Tower.TowerData.vStS, hv]
    rw [e1, ← hJJ]
    have hF0 : HasFDerivAt (ReducedSystem.vSt g η T.xc T.pl.ψ u) (c • ReducedSystem.Jclm)
        ((fun x : R2 ↦ T.xc u + x) 0) := by
      change HasFDerivAt _ _ (T.xc u + 0); rw [add_zero]; exact hF
    have hsh : HasFDerivAt (fun x : R2 ↦ T.xc u + x) (ContinuousLinearMap.id ℝ R2) 0 :=
      (hasFDerivAt_id (0 : R2)).const_add (T.xc u)
    have := hF0.comp (0 : R2) hsh
    simpa [Function.comp_def] using this
  have hpSt : fderiv ℝ (T.pl.uSt u) 0 = c • Jop :=
    TowerEstimates.TowerData.steering_site_gradient T.pl u
  have hdpSt : DifferentiableAt ℝ (T.pl.uSt u) 0 := by
    have hev : T.pl.uSt u =ᶠ[nhds 0] ⇑(c • (Jop : R2 →L[ℝ] R2)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
      rw [smul_apply, Tower.TowerData.uSt,
        TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
    exact (c • (Jop : R2 →L[ℝ] R2)).differentiableAt.congr_of_eventuallyEq hev
  obtain ⟨Cε, -, hjets⟩ := hT.jets
  have hdu0 : ∀ i ∈ Finset.range l, DifferentiableAt ℝ (T.pl.uL i u) 0 := fun i hi ↦
    (hjets i u (ht_le i (by have := Finset.mem_range.1 hi; omega)) huT).diffu
  have hduN : ∀ i ∈ Finset.range l, DifferentiableAt ℝ (T.pl.uL i u) (T.nodeRel l u) := fun i hi ↦
    hdiffN i (Finset.mem_range.1 hi)
  have hU : (T.pl.bg l u).U u = fun x ↦ T.pl.uSt u x + ∑ i ∈ Finset.range l, T.pl.uL i u x := by
    funext x; simp [Tower.TowerData.bg, Tower.TowerData.Ult]
  have hD : T.pl.Dlt l u = c • Jop + ∑ i ∈ Finset.range l, fderiv ℝ (T.pl.uL i u) 0 := by
    rw [Tower.TowerData.Dlt, Background.D, hU, fderiv_fun_add hdpSt (DifferentiableAt.fun_sum hdu0),
        fderiv_fun_sum hdu0, hpSt]
  have hV : T.Vlt l u = fun x ↦ T.vStS u x + ∑ i ∈ Finset.range l, T.pl.uL i u x := by rfl
  have hVN : fderiv ℝ (T.Vlt l u) (T.nodeRel l u) =
      fderiv ℝ (T.vStS u) (T.nodeRel l u) + ∑ i ∈ Finset.range l,
        fderiv ℝ (T.pl.uL i u) (T.nodeRel l u) := by
    rw [hV, fderiv_fun_add hdiffS (DifferentiableAt.fun_sum hduN), fderiv_fun_sum hduN]
  have hL0 : fderiv ℝ (fun x ↦ ∑ i ∈ Finset.range l, T.pl.uL i u x) 0 = ∑ i ∈ Finset.range l,
      fderiv ℝ (T.pl.uL i u) 0 :=
    fderiv_fun_sum hdu0
  have hLN : fderiv ℝ (fun x ↦ ∑ i ∈ Finset.range l, T.pl.uL i u x) (T.nodeRel l u) =
      ∑ i ∈ Finset.range l, fderiv ℝ (T.pl.uL i u) (T.nodeRel l u) := fderiv_fun_sum hduN
  rw [hVN, hD, Mgrad, MgradLayers, Msteer, hL0, hLN, hvS0.fderiv]
  abel

/-- The steering part of the node correction is `ψ' steerG`. -/
theorem Msteer_eq_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (u : ℝ) (hu0 : 0 < u) (hu : u < T.pl.Tstar) (hxcu : ‖T.xc u‖ ≤ g.r₀ / 2) :
    Msteer T k u = (derivWithin T.pl.ψ (Ici 0) u) • steerG η T k u := by
  obtain ⟨n, _, hnlt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT u ⟨hu0.le, hu⟩
  obtain ⟨hD, hrun⟩ := hT.run (max n 1) (by omega)
  have hst : T.SteerAlongRun η (T.pl.t (max n 1 + 1)) := hrun.steering
  obtain ⟨hcut, hst'⟩ := hst
  have hmono : T.pl.t (n + 1) ≤ T.pl.t (max n 1 + 1) :=
    (hT.state (max n 1 + 1) (by omega)).1.t_mono.monotoneOn (by simp) (by simp) (by omega)
  obtain ⟨hv, -, -⟩ := hst' u ⟨hu0.le, hnlt.le.trans hmono⟩
  have hψ : derivWithin T.pl.ψ (Ici 0) u = deriv T.pl.ψ u :=
    derivWithin_of_mem_nhds (Ici_mem_nhds hu0)
  set c := deriv T.pl.ψ u with hc
  have hpd : ∀ (a : ℝ) (P : R2 → ℝ) (i : Fin 2) (y : R2), pd i (fun z ↦ a * P z) y =
      a * pd i P y := by
    intro a P i y
    have e1 : (fun z ↦ a * P z) = a • P := by funext z; simp [smul_eq_mul]
    rw [pd, pd, e1, fderiv_const_smul_field]
    simp
  have hid : deriv (fun s : ℝ ↦ s) u = 1 := by norm_num
  have hlin : ∀ y, ReducedSystem.vSt g η T.xc T.pl.ψ u y =
      c • ReducedSystem.vSt g η T.xc (fun s ↦ s) u y := by
    intro y
    simp only [ReducedSystem.vSt, vOfPsi, Ring3D.streamVel, perpGrad]
    have eΨ : ReducedSystem.PsiSt g η T.xc T.pl.ψ u = fun z ↦
        c * ReducedSystem.PsiSt g η T.xc (fun s ↦ s) u z := by
      funext z; simp only [ReducedSystem.PsiSt, hid, ← hc]; ring
    rw [eΨ, hpd, hpd]
    simp only [smul_add, smul_smul, neg_smul, smul_neg, neg_mul, neg_neg]
    module
  have hS : T.vStS u = c • vStUnit η T u := by
    funext x
    simp only [Tower.TowerData.vStS, vStUnit, Pi.smul_apply, hv]
    exact hlin _
  have hJJ : ReducedSystem.Jclm = (Jop : R2 →L[ℝ] R2) := by
    ext x i
    fin_cases i <;> simp [ReducedSystem.Jclm, Jop, e, EuclideanSpace.inner_single_left]
  have hJ : fderiv ℝ (vStUnit η T u) 0 = (Jop : R2 →L[ℝ] R2) := by
    obtain ⟨-, -, hF, -⟩ := ReducedSystem.vSt_eq_rotation_near_node g η hcut T.xc (fun s ↦ s) u hxcu
    rw [hid, one_smul] at hF
    have e1 : vStUnit η T u = fun x ↦ ReducedSystem.vSt g η T.xc (fun s ↦ s) u (T.xc u + x) := rfl
    rw [e1, fderiv_comp_add_left, add_zero, hF.fderiv, hJJ]
  change fderiv ℝ (T.vStS u) (T.nodeRel k u) - fderiv ℝ (T.vStS u) 0 =
    (derivWithin T.pl.ψ (Ici 0) u) •
      (fderiv ℝ (vStUnit η T u) (T.nodeRel k u) - (Jop : R2 →L[ℝ] R2))
  rw [hS, fderiv_const_smul_field, Pi.smul_apply, Pi.smul_apply, hJ, hψ, smul_sub]

/-- The swirl gradient and value at 0 of a well-formed node background are continuous in time. -/
private theorem fan_ident_ring_aux_ThCont {g' : RingGeom} (B : Layer.NodeBackground g')
    (hB : B.WellFormed) :
    ContinuousOn (fun t ↦ fderiv ℝ (B.Th t) 0) (Icc B.tIn B.τ) ∧
    ContinuousOn (fun t ↦ B.Th t 0) (Icc B.tIn B.τ) := by
  have hHo : IsOpen (Ring3D.halfPlane (3 * g'.r₀ / 4)) := by
    unfold Ring3D.halfPlane; exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
  have h0 : (0 : R2) ∈ Ring3D.halfPlane (3 * g'.r₀ / 4) := by
    change -(3 * g'.r₀ / 4) < (0 : R2) 1
    have hr := g'.r₀_pos
    simp only [PiLp.zero_apply]
    linarith
  have hsub : Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g'.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ Layer.halfPlaneN g' (B.xc z.1)} := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨ht, ?_⟩
    have hn : ‖B.xc t‖ ≤ g'.R₀ / 2 := hB.node_ok t ht
    have hR := g'.R₀_le
    have hr := g'.r₀_pos
    have h1 : |(B.xc t) 1| ≤ ‖B.xc t‖ := by
      have h := PiLp.norm_apply_le (B.xc t) 1
      rwa [Real.norm_eq_abs] at h
    have hx' : -(3 * g'.r₀ / 4) < x 1 := hx
    change 0 < Ring3D.rr g'.r₀ (B.xc t + x)
    unfold Ring3D.rr
    rw [PiLp.add_apply]
    have h2 := neg_abs_le ((B.xc t) 1)
    linarith
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g'.r₀ / 4)) :=
    (uniqueDiffOn_Icc hB.tIn_lt).prod hHo.uniqueDiffOn
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g'.r₀ / 4)) := hB.smoothTh.mono hsub
  have hc :
      ContinuousOn (fderivWithin ℝ (fun z : ℝ × R2 ↦ B.Th z.1 z.2)
        (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g'.r₀ / 4)))
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g'.r₀ / 4)) :=
    ((contDiffOn_infty_iff_fderivWithin hU).1 hF).2.continuousOn
  have heq : ∀ t ∈ Icc B.tIn B.τ,
      HasFDerivAt (B.Th t) ((fderivWithin ℝ (fun z : ℝ × R2 ↦ B.Th z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g'.r₀ / 4)) (t, 0)).comp (ContinuousLinearMap.inr
        ℝ ℝ R2)) 0 := by
    intro t ht
    have hd : DifferentiableWithinAt ℝ (fun z : ℝ × R2 ↦ B.Th z.1 z.2)
        (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g'.r₀ / 4)) (t, 0) :=
      (hF.differentiableOn (by simp)) (t, 0) ⟨ht, h0⟩
    have h := hd.hasFDerivWithinAt.comp (0 : R2)
      ((hasFDerivAt_prodMk_right t (0 : R2)).hasFDerivWithinAt
        (s := Ring3D.halfPlane (3 * g'.r₀ / 4)))
      (fun y hy ↦ ⟨ht, hy⟩)
    exact h.hasFDerivAt (hHo.mem_nhds h0)
  refine ⟨?_, ?_⟩
  · refine ContinuousOn.congr ?_ (fun t ht ↦ (heq t ht).fderiv)
    exact (hc.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht ↦ ⟨ht, h0⟩)).clm_comp
        continuousOn_const
  · exact hF.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht ↦ ⟨ht, h0⟩)

/-- The dressing coefficients of a node recipe with exact site coefficients are continuous. -/
private theorem fan_ident_ring_aux_coefCont {g' : RingGeom} {κ : ℝ} {p : LayerParams}
    (B : Layer.NodeBackground g') (hB : B.WellFormed)
    (R : Layer.NodeRecipeKin κ p.M B) (hex : Layer.ExactSiteCoeffs p R) (hκ : 0 < κ)
    (hne : ∀ t ∈ Icc B.tIn B.τ, R.xiN t ≠ 0) (hA : 0 < B.toBackground.Aflat) :
    ContinuousOn R.ad (Icc B.tIn B.τ) ∧ ContinuousOn R.bd (Icc B.tIn B.τ) := by
  obtain ⟨hGc, hTh0⟩ := fan_ident_ring_aux_ThCont B hB
  have hXt : ContinuousOn R.Xt (Icc B.tIn B.τ) :=
    fun t ht ↦ (R.phase.solves t ht).continuousWithinAt
  have hxiN : ContinuousOn R.xiN (Icc B.tIn B.τ) :=
    (Evolution.reg_uFrPres_pkg_aux_linVec_cont _).comp_continuousOn hXt
  have hpd : ∀ j : Fin 2, ContinuousOn (fun t ↦ pd j (B.Th t) 0) (Icc B.tIn B.τ) := fun j ↦
    (hGc.clm_apply continuousOn_const)
  have hG : ContinuousOn (fun t ↦ B.toBackground.G t) (Icc B.tIn B.τ) := by
    change ContinuousOn (fun t ↦ (pd 0 (B.Th t) 0) • e 0 + (pd 1 (B.Th t) 0) • e 1) _
    exact ((hpd 0).smul continuousOn_const).add ((hpd 1).smul continuousOn_const)
  have hxc : ContinuousOn B.xc (Icc B.tIn B.τ) := hB.smoothxc.continuousOn
  have hrc : ContinuousOn B.rc (Icc B.tIn B.τ) := by
    change ContinuousOn (fun t ↦ g'.r₀ + (B.xc t) 1) _
    exact continuousOn_const.add ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hxc)
  have hrcpos : ∀ t ∈ Icc B.tIn B.τ, 0 < B.rc t := by
    intro t ht
    have hn : ‖B.xc t‖ ≤ g'.R₀ / 2 := hB.node_ok t ht
    have h1 : |(B.xc t) 1| ≤ ‖B.xc t‖ := by
      have h := PiLp.norm_apply_le (B.xc t) 1; rwa [Real.norm_eq_abs] at h
    have := abs_le.mp (h1.trans hn); have := g'.R₀_le; have := g'.r₀_pos
    change 0 < g'.r₀ + (B.xc t) 1; linarith
  constructor
  · refine ContinuousOn.congr (f := fun t ↦ R.a0 t) ?_ (fun t ht ↦ (hex t ht).1)
    change ContinuousOn (fun t ↦
        -(inner ℝ (perp (Layer.xiN R.Xt t)) (B.toBackground.G t)) /
        (‖Layer.xiN R.Xt t‖ ^ 2 * B.toBackground.Aflat)) _
    have hperp : ContinuousOn (fun t ↦ perp (R.xiN t)) (Icc B.tIn B.τ) := by
      change ContinuousOn (fun t ↦ (-(R.xiN t 1)) • e 0 + (R.xiN t 0) • e 1) _
      exact ((((PiLp.continuous_apply 2 _ 1).comp_continuousOn hxiN).neg.smul
          continuousOn_const)).add
        (((PiLp.continuous_apply 2 _ 0).comp_continuousOn hxiN).smul continuousOn_const)
    refine ((hperp.inner hG).neg).div ((hxiN.norm.pow 2).mul continuousOn_const) (fun t ht ↦ ?_)
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hne t ht))) hA.ne'
  · have hb : ∀ t ∈ Icc B.tIn B.τ, R.bd t = B.kappaC t * R.b0 t / κ := fun t ht ↦ by
      have h := (hex t ht).2
      change R.b t = _
      rw [eq_div_iff hκ.ne', mul_comm]; exact h
    refine ContinuousOn.congr (f := fun t ↦ B.kappaC t * R.b0 t / κ) ?_ hb
    have hk : ContinuousOn B.kappaC (Icc B.tIn B.τ) := by
      change ContinuousOn (fun t ↦ 2 * B.GamC t / B.rc t ^ 3) _
      exact (continuousOn_const.mul hTh0).div (hrc.pow 3) (fun t ht ↦
          pow_ne_zero 3 (hrcpos t ht).ne')
    exact (hk.mul ((PiLp.continuous_apply 2 _ 0).comp_continuousOn hxiN)).div_const κ

/-- The ring velocity of a smooth stream function is differentiable off the axis. -/
private theorem fan_ident_ring_aux_vOfPsi_diff (g' : RingGeom) {Ψ : R2 → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (y : R2)
    (hy : 0 < g'.rad y) :
    DifferentiableAt ℝ (vOfPsi g' Ψ) y := by
  have hpg : DifferentiableAt ℝ (perpGrad Ψ) y :=
    ((contDiff_perpGrad hΨ).differentiable (by simp)).differentiableAt
  have hrr : DifferentiableAt ℝ (fun x : R2 ↦ (Ring3D.rr g'.r₀ x)⁻¹) y := by
    have h1 : DifferentiableAt ℝ (fun x : R2 ↦ Ring3D.rr g'.r₀ x) y := by
      change DifferentiableAt ℝ (fun x : R2 ↦ g'.r₀ + x 1) y
      exact (differentiableAt_const _).add
          ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).differentiableAt)
    exact h1.inv (ne_of_gt hy)
  change DifferentiableAt ℝ (fun x ↦ -((Ring3D.rr g'.r₀ x)⁻¹) • perpGrad Ψ x) y
  exact hrr.neg.smul hpg

/-- The fan identity on the ring: the true strain `StrueR k` is minus the strain of the parent's
unit wave vector by `Dlt + Mgrad - ψ' Jop`, with `Dlt` written through the site gradients of the
older layers. -/
theorem fan_ident_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ u ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar →
      (∀ l, 1 ≤ l → l ≤ k + 1 → T.pl.xiN l u ≠ 0 ∧
        HasDerivAt (T.pl.xiN l)
          (-(ContinuousLinearMap.adjoint (T.pl.Dlt l u + Mgrad T l u) (T.pl.xiN l u))) u) ∧
      (∀ l, 1 ≤ l → l ≤ k → HasDerivAt (T.pl.Omega l)
        (κc * T.pl.Agrad l u * Real.sin (T.pl.tauTilt l u) + EOm T l u) u) ∧
      (∀ l, 1 ≤ l → l ≤ k →
        HasDerivAt (T.pl.tauTilt l)
          (-inner ℝ (unitVec (T.pl.xiN l u))
            ((T.pl.Dlt l u + Mgrad T l u) (perp (unitVec (T.pl.xiN l u))))) u) ∧
      (∀ l, 1 ≤ l → l ≤ k → HasDerivAt (fun x ↦ Real.log (T.pl.Agrad l x))
        (T.conjFactor l u * (T.pl.aGen l u * T.pl.Aflat4 l * T.pl.Omega l u /
          (T.pl.N l * T.pl.Theta l u))
          - T.conjFactor l u * inner ℝ (perp (T.pl.xiN l u)) (MgradG T l u) * T.pl.Omega l u
              / (T.pl.N l * ‖T.pl.xiN l u‖ ^ 2 * T.pl.Theta l u)
          - inner ℝ (unitVec (T.pl.xiN l u))
            ((T.pl.Dlt l u + Mgrad T l u) (unitVec (T.pl.xiN l u)))) u) ∧
      (∀ l, l ≤ k + 1 → ∀ v w : R2, inner ℝ v ((T.pl.Dlt l u) w) =
        deriv T.pl.ψ u * inner ℝ v (Jop w) + ∑ l' ∈ Finset.range l,
          inner ℝ v ((Reg.siteD T.pl l' u) w)) ∧
      T.StrueR k u = -inner ℝ (unitVec (T.pl.xiN k u))
        ((T.pl.Dlt k u + Mgrad T k u - deriv T.pl.ψ u • (Jop : R2 →L[ℝ] R2))
          (perp (unitVec (T.pl.xiN k u)))) := by
  intro u hu huT
  have hκ := hT.kpos
  have hk1 : 1 ≤ k + 1 := by omega
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmonoT := hSF.t_strictMono.monotone
  have hI : u ∈ T.pl.I k := ⟨hu.1.le, hu.2.le⟩
  have hIk1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, hmonoT (by omega)⟩
  have ht_le : ∀ i, i ≤ k → T.pl.t i ≤ u := fun i hi ↦ (hmonoT hi).trans hu.1.le
  have htIn_lt : ∀ l, l ≤ k + 1 → T.pl.tIn l < u := fun l hl ↦ by
    change T.pl.t (l - 1) < u; exact (hmonoT (show l - 1 ≤ k by omega)).trans_lt hu.1
  obtain ⟨Cε, -, hjets⟩ := hT.jets
  have hred : T.StateRed Cg k := (hT.state k hk).1
  have hsplit : ∀ l, l ≤ k + 1 → ∀ v w : R2, inner ℝ v ((T.pl.Dlt l u) w) =
      deriv T.pl.ψ u * inner ℝ v (Jop w) + ∑ l' ∈ Finset.range l,
        inner ℝ v ((Reg.siteD T.pl l' u) w) := by
    intro l hl v w
    have hev : T.pl.uSt u =ᶠ[nhds 0] ⇑((deriv T.pl.ψ u) • Jop) := by
      filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
      rw [smul_apply, Tower.TowerData.uSt,
        TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
    have hdSt : DifferentiableAt ℝ (T.pl.uSt u) 0 :=
      ((deriv T.pl.ψ u) • Jop).differentiableAt.congr_of_eventuallyEq hev
    have hfSt : fderiv ℝ (T.pl.uSt u) 0 = (deriv T.pl.ψ u) • Jop :=
      TowerEstimates.TowerData.steering_site_gradient T.pl u
    have hdu : ∀ i' ∈ Finset.range l, DifferentiableAt ℝ (T.pl.uL i' u) 0 := fun i' hi' ↦
      (hjets i' u (ht_le i' (by have := Finset.mem_range.1 hi'; omega)) huT).diffu
    have hU : (T.pl.bg l u).U u = fun x ↦ T.pl.uSt u x + ∑ i' ∈ Finset.range l, T.pl.uL i' u x := by
      funext x; simp [Tower.TowerData.bg, Tower.TowerData.Ult]
    have hD : T.pl.Dlt l u = fderiv ℝ (T.pl.uSt u) 0 + ∑ i' ∈ Finset.range l,
        fderiv ℝ (T.pl.uL i' u) 0 := by
      rw [Tower.TowerData.Dlt, Background.D, hU,
          fderiv_fun_add hdSt (DifferentiableAt.fun_sum hdu), fderiv_fun_sum hdu]
    rw [hD, hfSt]
    simp only [add_apply, smul_apply, sum_apply, inner_add_right,
      inner_smul_right, inner_sum]
    rfl
  have hpk : ∀ l, 1 ≤ l → l ≤ k + 1 →
      ∃ R : Layer.NodeRecipeKin κc (T.pl.P l).M (T.nbg l (T.pl.t (k + 1))),
      T.IsKinOnRing l (T.pl.t (k + 1)) R ∧ Layer.AmpBound (T.pl.P l) R ∧
      (T.nbg l (T.pl.t (k + 1))).WellFormed ∧
      1 ≤ (T.nbg l (T.pl.t (k + 1))).Aflat := by
    intro l hl1 hl
    obtain ⟨-, -, hPDE, -, -⟩ := hT.older (k + 1) hk1 (T.pl.t (k + 1)) hIk1 l hl1 hl
    obtain ⟨R, hKin, hAmp, Kc, hRH, -, -⟩ := hPDE
    exact ⟨R, hKin, hAmp, hRH.wf, hRH.gauge.Aflat.1⟩
  have hu0 : 0 ≤ u := le_trans (by rw [← hSF.t_zero]; exact hmonoT (Nat.zero_le _)) hu.1.le
  have hsite : ‖T.xc u‖ ≤ g.r₀ / 2 := by
    have hsm : ContDiffOn ℝ 1 T.xc (Icc 0 u) :=
      (hΘ.xc.mono (fun s hs ↦ ⟨And.left hs, lt_of_le_of_lt (And.right hs) huT⟩)).of_le (by norm_num)
    have h1 := (Tower.site_within_dTot T u hu0 hT.base.xc_zero hsm).1
    have h2 := hT.dtot k u hI
    have h3 := hΘ.core0
    have h4 := b.ell0_le; have h5 := g.R₀_le; have h6 := g.r₀_pos
    linarith
  obtain ⟨hcD, hrunK⟩ := hT.run k hk
  have hradOK : ∀ y : R2, g.NodeOK y → 0 < g.rad y := by
    intro y hy
    have h1 : |y 1| ≤ ‖y‖ := by
      have h := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at h
    have h2 : ‖y‖ ≤ g.R₀ / 2 := hy
    have := abs_le.mp (h1.trans h2); have := g.R₀_le; have := g.r₀_pos
    change 0 < g.r₀ + y 1; linarith
  have hnodeOK : ∀ l, 1 ≤ l → l ≤ k + 1 → g.NodeOK (T.node l u) := by
    intro l hl1 hl
    obtain ⟨R, _, -, hwf, -⟩ := hpk l hl1 hl
    have h := hwf.node_ok u ⟨(htIn_lt l hl).le, hu.2.le⟩
    have hx : (T.nbg l (T.pl.t (k + 1))).xc u = T.node l u := by
      change T.node l (max (min u (T.pl.t (k + 1))) (T.pl.tIn l)) +
          (u - max (min u (T.pl.t (k + 1))) (T.pl.tIn l)) • _ = _
      rw [min_eq_left hu.2.le, max_eq_left (htIn_lt l hl).le, sub_self, zero_smul, add_zero]
    rwa [hx] at h
  have hdiffU : ∀ l, 1 ≤ l → l ≤ k + 1 → ∀ i, i < l →
      DifferentiableAt ℝ (T.pl.uL i u) (T.nodeRel l u) := by
    intro l hl1 hl i hil
    have hrad : 0 < g.rad (T.node l u) := hradOK _ (hnodeOK l hl1 hl)
    have hpt : T.nodeRel l u + T.xc u = T.node l u := by unfold Tower.TowerData.nodeRel; abel
    rcases Nat.eq_zero_or_pos i with h0 | hipos
    · subst h0
      obtain ⟨-, hv, -⟩ := hT.base.layer0 u hu0
      have hF : ContDiff ℝ ∞ (fun y : R2 ↦ Pr.f (b.ell0⁻¹ • y)) :=
        Pr.hf.smooth.smooth.comp (contDiff_const_smul _)
      have hX : ContDiff ℝ ∞ (fun y : R2 ↦
          inner ℝ (T.pl.xiN 0 u) (y - T.xc u) + T.basePhaseOff u) :=
        (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).add contDiff_const
      have hΨ : ContDiff ℝ ∞ (fun y : R2 ↦ T.pl.Om0 u / T.pl.base.N0 ^ 2 * g.r₀ *
          Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 u) (y - T.xc u) + T.basePhaseOff u)) *
            Pr.f (b.ell0⁻¹ • y)) :=
        (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hX))).mul hF
      have h1 : DifferentiableAt ℝ (vOfPsi g (fun y : R2 ↦ T.pl.Om0 u / T.pl.base.N0 ^ 2 * g.r₀ *
          Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 u) (y - T.xc u) + T.basePhaseOff u)) *
            Pr.f (b.ell0⁻¹ • y)))
          ((fun x : R2 ↦ x + T.xc u) (T.nodeRel l u)) :=
        fan_ident_ring_aux_vOfPsi_diff g hΨ _
          (by change 0 < g.rad (T.nodeRel l u + T.xc u); rw [hpt]; exact hrad)
      refine (h1.comp (T.nodeRel l u) (differentiableAt_id.add_const _)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ ?_)
      have h := hv (x + T.xc u); rw [add_sub_cancel_right] at h; exact h
    · have hik : i ≤ k + 1 := by omega
      obtain ⟨R, _, -, -, huI, -, -, hsm⟩ := hrunK.kin_realised i hipos hik
      have huera : u ∈ Icc (T.pl.tIn i) (T.pl.t (k + 1)) := ⟨(htIn_lt i hik).le, hu.2.le⟩
      obtain ⟨-, -, hV⟩ := hsm u huera
      have hxc : (T.nbg i (T.pl.t (k + 1))).xc u = T.node i u := by
        change T.node i (max (min u (T.pl.t (k + 1))) (T.pl.tIn i)) +
            (u - max (min u (T.pl.t (k + 1))) (T.pl.tIn i)) • _ = _
        rw [min_eq_left hu.2.le, max_eq_left (htIn_lt i hik).le, sub_self, zero_smul, add_zero]
      rw [hxc] at hV
      have hmem : T.nodeRel l u - T.nodeRel i u ∈ Layer.halfPlaneN g (T.node i u) := by
        change 0 < g.rad (T.node i u + (T.nodeRel l u - T.nodeRel i u))
        have : T.node i u + (T.nodeRel l u - T.nodeRel i u) = T.node l u := by
          unfold Tower.TowerData.nodeRel; abel
        rw [this]; exact hrad
      have hopen : IsOpen (Layer.halfPlaneN g (T.node i u)) := by
        have hc : Continuous (fun x : R2 ↦ g.radN (T.node i u) x) := by
          change Continuous (fun x : R2 ↦ g.r₀ + (T.node i u + x) 1)
          exact continuous_const.add
              ((PiLp.continuous_apply 2 _ 1).comp (continuous_const.add continuous_id))
        exact isOpen_lt continuous_const hc
      have hd : DifferentiableAt ℝ (Layer.vLayer K Pr (T.pl.P i) R (T.pl.N (i - 1)) χ₀ u)
          (T.nodeRel l u - T.nodeRel i u) :=
        (hV.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hmem)
      have heq : T.pl.uL i u = fun x ↦
          Layer.vLayer K Pr (T.pl.P i) R (T.pl.N (i - 1)) χ₀ u (x - T.nodeRel i u) :=
        funext fun x ↦ huI u huera x
      rw [heq]
      have hd' : DifferentiableAt ℝ (Layer.vLayer K Pr (T.pl.P i) R (T.pl.N (i - 1)) χ₀ u)
          ((fun x : R2 ↦ x - T.nodeRel i u) (T.nodeRel l u)) := hd
      exact hd'.comp (T.nodeRel l u) (differentiableAt_id.sub_const _)
  have hdiffSt : ∀ l, 1 ≤ l → l ≤ k + 1 → DifferentiableAt ℝ (T.vStS u) (T.nodeRel l u) := by
    intro l hl1 hl
    have hrad : 0 < g.rad (T.node l u) := hradOK _ (hnodeOK l hl1 hl)
    obtain ⟨hcut, hst⟩ := hrunK.steering
    obtain ⟨hv, -, -⟩ := hst u ⟨hu0, hu.2.le⟩
    have hH := ReducedSystem.contDiff_steerH η hcut g.R₀ g.R₀_pos
    have hΨ : ContDiff ℝ ∞ (ReducedSystem.PsiSt g η T.xc T.pl.ψ u) := by
      change ContDiff ℝ ∞ (fun y ↦
          -(deriv T.pl.ψ u) * g.rc T.xc u * ReducedSystem.steerH η g.R₀ (y - T.xc u))
      exact contDiff_const.mul (hH.comp (contDiff_id.sub contDiff_const))
    have hpt : T.xc u + T.nodeRel l u = T.node l u := by unfold Tower.TowerData.nodeRel; abel
    have h1 : DifferentiableAt ℝ (vOfPsi g (ReducedSystem.PsiSt g η T.xc T.pl.ψ u))
        ((fun x : R2 ↦ T.xc u + x) (T.nodeRel l u)) :=
      fan_ident_ring_aux_vOfPsi_diff g hΨ _
        (by change 0 < g.rad (T.xc u + T.nodeRel l u); rw [hpt]; exact hrad)
    refine (h1.comp (T.nodeRel l u)
        ((differentiableAt_const _).add differentiableAt_id)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)
    change T.vSt u (T.xc u + x) = _; rw [hv]; rfl
  have hMnode : ∀ l, 1 ≤ l → l ≤ k + 1 → fderiv ℝ (T.Vlt l u) (T.nodeRel l u) =
      T.pl.Dlt l u + Mgrad T l u :=
    fun l hl1 hl ↦ Mgrad_node_eq_ring NStar Cr Cg K hK χ₀ hχ η T hT k hk u hu huT hsite l hl
      (hdiffU l hl1 hl) (hdiffSt l hl1 hl)
  have hDnode : ∀ l, 1 ≤ l → l ≤ k + 1 → (T.nbg l u).D u = T.pl.Dlt l u + Mgrad T l u := by
    intro l hl1 hl
    have hcl : max (min u u) (T.pl.tIn l) = u := by rw [min_self, max_eq_left (htIn_lt l hl).le]
    rw [← hMnode l hl1 hl]
    change fderiv ℝ (fun x ↦ T.Vlt l (min u u) (T.nodeRel l (max (min u u) (T.pl.tIn l)) + x) -
        derivWithin (T.node l) (Icc (T.pl.tIn l) u) (max (min u u) (T.pl.tIn l))) 0 = _
    rw [hcl, min_self, fderiv_sub_const, fderiv_comp_add_left, add_zero]
  have hTT : ∀ l, 1 ≤ l → l ≤ k + 1 → T.pl.xiN l u ≠ 0 ∧
      HasDerivAt (T.pl.xiN l)
        (-(ContinuousLinearMap.adjoint (T.pl.Dlt l u + Mgrad T l u) (T.pl.xiN l u))) u := by
    intro l hl1 hl
    obtain ⟨R, hKin, -, hwf, -⟩ := hpk l hl1 hl
    obtain ⟨htr, -, hne⟩ := K1_xiN_transport_ring T l (T.pl.t (k + 1)) R hKin hwf
    have huI : u ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)) := ⟨(htIn_lt l hl).le, hu.2.le⟩
    refine ⟨hne u huI, ?_⟩
    rw [← hDnode l hl1 hl]
    exact (htr u huI).hasDerivAt (Icc_mem_nhds (htIn_lt l hl) hu.2)
  have hxk0 : T.pl.xiN k u ≠ 0 := (hTT k hk (by omega)).1
  have hS : T.StrueR k u = -inner ℝ (unitVec (T.pl.xiN k u))
      ((T.pl.Dlt k u + Mgrad T k u - deriv T.pl.ψ u • (Jop : R2 →L[ℝ] R2))
        (perp (unitVec (T.pl.xiN k u)))) := by
    have hn : ‖T.pl.xiN k u‖ ≠ 0 := norm_ne_zero_iff.2 hxk0
    have hk0 : k ≠ 0 := by omega
    have hfd : T.pl.Dlt k u + Mgrad T k u = fderiv ℝ (T.Vlt k u) (T.nodeRel k u) :=
      (hMnode k hk (by omega)).symm
    unfold Tower.TowerData.StrueR unitVec
    rw [ite_eq_right hk0, hfd, one_div, Tower.frame2D_facts_aux_perp_smul, map_smul,
        inner_smul_left,
        inner_smul_right,
      sub_apply, smul_apply, TowerEstimates.classM_rates_J_aux,
        BoussinesqBlowup.Layer.perp_perp]
    simp only [conj_trivial, smul_neg, sub_neg_eq_add]
    field_simp
  have hψsmall : ∀ m, 1 ≤ m → m ≤ k + 1 → 0 < T.pl.psi0 m ∧ T.pl.psi0 m ≤ 0.0069 := fun m hm1 hm ↦
    ⟨((schedule_sizes_ring _ T Cg (k + 1) (hT.state (k + 1) hk1)).1 m hm1 hm).1,
     ((schedule_sizes_ring _ T Cg (k + 1) (hT.state (k + 1) hk1)).1 m hm1 hm).2.1⟩
  have hτk : |T.pl.tauTilt k u| < Real.pi / 2 := by
    have hred1 : T.StateRed Cg (k + 1) := (hT.state (k + 1) hk1).1
    obtain ⟨hwin, hman⟩ := hred1.lever_tilt k le_rfl u ⟨hu.1.le, hu.2.le⟩
    have hψ := hψsmall (k + 1) (by omega) le_rfl
    rcases le_or_gt u (T.pl.manStart (k + 1)) with hum | hum
    · rw [hwin hum, abs_zero]; positivity
    · linarith [hman hum.le, Real.pi_gt_three, hψ.2]
  have hτlt : ∀ l, 1 ≤ l → l ≤ k → T.pl.tauTilt l u < Real.pi := by
    intro l hl1 hl
    rcases lt_or_eq_of_le hl with hlt | heq
    · have hab := (hT.older k hk u hI l hl1 hl).2.1 (by omega)
      have h := (hab.tilt u ⟨ht_le (l + 1) (by omega), le_rfl⟩).2
      have hψ := (hψsmall (l + 1) (by omega) (by omega)).2
      nlinarith [Real.pi_gt_three, (hψsmall (l + 1) (by omega) (by omega)).1]
    · rw [heq]; linarith [(abs_lt.1 hτk).2, Real.pi_pos]
  have hE1 : ∀ l, 1 ≤ l → l ≤ k →
      HasDerivAt (T.pl.tauTilt l)
        (-inner ℝ (unitVec (T.pl.xiN l u))
          ((T.pl.Dlt l u + Mgrad T l u) (perp (unitVec (T.pl.xiN l u))))) u := by
    intro l hl1 hl
    obtain ⟨hne, hd⟩ := hTT l hl1 (by omega)
    have hslit : T.pl.zc l u * (starRingEnd ℂ) Complex.I ∈ Complex.slitPlane :=
      SolutionConstruction.fan_ident_aux_slit (T.pl.xiN l u) hne (hτlt l hl1 hl)
    exact hasDerivWithinAt_univ.1
      (Tower.lever_tilt_eq_excursion_aux_rate T.pl l
        (hd.hasDerivWithinAt (s := Set.univ)) hslit)
  have hN : ∀ m, 0 < T.pl.N m := fun m ↦ by
    unfold Tower.TowerData.N; split_ifs
    · exact T.pl.base.N0_pos
    · exact Real.exp_pos _
  have hGB : T.GamBar = b.GamBar := hT.base.GamBar_eq
  have hred1 : T.StateRed Cg (k + 1) := (hT.state (k + 1) hk1).1
  have hR1 : ∀ l, 1 ≤ l → l ≤ k →
      HasDerivAt (T.pl.Omega l)
      (κc * T.pl.Agrad l u * Real.sin (T.pl.tauTilt l u) + EOm T l u) u := by
    intro l hl1 hl
    obtain ⟨R, hKin, hAmp, hwf, hAf1⟩ := hpk l hl1 (by omega)
    have htin0 : 0 ≤ T.pl.tIn l := by
      change 0 ≤ T.pl.t (l - 1); rw [← hSF.t_zero]; exact hmonoT (Nat.zero_le _)
    have htinu : T.pl.tIn l < u := htIn_lt l (by omega)
    have htinT : T.pl.tIn l < T.pl.Tstar := htinu.trans huT
    have htinτ : T.pl.tIn l ≤ T.pl.t (k + 1) := htinu.le.trans hu.2.le
    have huera : u ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)) := ⟨htinu.le, hu.2.le⟩
    have hins : T.node l (T.pl.tIn l) = T.xc (T.pl.tIn l) := hred1.node_ins l hl1 (by omega)
    have hcoreIn := hcore (T.pl.tIn l) htin0 htinT
    have hdiffθ : ∀ i < l, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn l)) 0 := fun i hi ↦
      (hjets i (T.pl.tIn l)
        (by change T.pl.t i ≤ T.pl.t (l - 1); exact hmonoT (by omega)) htinT).diffθ
    obtain ⟨hAf4, hsig, hnu⟩ :=
      K0e_nbg_Aflat T l (T.pl.t (k + 1)) htinτ hcoreIn.fderiv hcoreIn.differentiableAt hdiffθ hins
    have hA4 : 0 < T.pl.Aflat4 l := by rw [← hAf4]; linarith
    have hμ := K2_amp_ode_ring_aux_mu_cont T l (T.pl.t (k + 1)) hwf
    obtain ⟨-, -, hneK⟩ := K1_xiN_transport_ring T l (T.pl.t (k + 1)) R hKin hwf
    have hxiNR : ∀ t' ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)), R.xiN t' ≠ 0 := fun t' ht' ↦ by
      rw [← hKin.xiN_eq t' ht']; exact hneK t' ht'
    obtain ⟨hca, hcb⟩ := fan_ident_ring_aux_coefCont (T.nbg l (T.pl.t (k + 1))) hwf R hKin.exact hκ
        hxiNR (by linarith)
    obtain ⟨-, -, hacc, hbcc⟩ := K2_amp_ode_ring T l hl1 (T.pl.t (k + 1)) R hKin hwf ⟨hca, hcb⟩
    have hgen : ContinuousOn (fun v ↦
        (T.nbg l (T.pl.t (k + 1))).sigma κc • Layer.ampGen (R.ac v) (R.bc v))
        (Icc (T.pl.tIn l) (T.pl.t (k + 1))) := by
      have h1 : ContinuousOn (fun v ↦ R.ac v • Layer.ampGen 1 0 + R.bc v • Layer.ampGen 0 1)
          (Icc (T.pl.tIn l) (T.pl.t (k + 1))) :=
        (hacc.smul continuousOn_const).add (hbcc.smul continuousOn_const)
      have he : (fun v ↦ (T.nbg l (T.pl.t (k + 1))).sigma κc • Layer.ampGen (R.ac v) (R.bc v)) =
          fun v ↦ (T.nbg l (T.pl.t (k + 1))).sigma κc •
            (R.ac v • Layer.ampGen 1 0 + R.bc v • Layer.ampGen 0 1) := by
        funext v; rw [ampGen_eq_smul_add_smul (R.ac v) (R.bc v)]
      rw [he]; exact h1.const_smul ((T.nbg l (T.pl.t (k + 1))).sigma κc)
    have hxi : ∀ t' ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)), T.pl.xi l t' ≠ 0 := fun t' ht' ↦ by
      unfold Tower.TowerData.xi; exact smul_ne_zero (hN l).ne' (hneK t' ht')
    have hcoreN : ∀ t' ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)),
        HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.node l t') := by
      intro t' ht'
      have hok : g.NodeOK (T.node l t') := by
        have h := hwf.node_ok t' ht'
        have hx : (T.nbg l (T.pl.t (k + 1))).xc t' = T.node l t' := by
          change T.node l (max (min t' (T.pl.t (k + 1))) (T.pl.tIn l)) +
              (t' - max (min t' (T.pl.t (k + 1))) (T.pl.tIn l)) • _ = _
          rw [min_eq_left ht'.2, max_eq_left ht'.1, sub_self, zero_smul, add_zero]
        rwa [hx] at h
      rw [hGB]; exact b.GamBar_hasFDerivAt_zero _ hok
    have hode := reduced_exact_ring T l hl1 hκ hA4 (T.pl.t (k + 1)) R hKin hμ (hN (l - 1))
        hxi hcoreN hins
    have hramp : T.pl.tIn l + (T.pl.N (l - 1))⁻¹ ≤ T.pl.t l := hred.ramp_end l hl1 hl
    have htlu : T.pl.t l < u := (hmonoT hl).trans_lt hu.1
    have hΩ := (hode u ⟨by linarith, hu.2⟩).2
    refine hΩ.congr_deriv ?_
    have hxiNeq : T.pl.xiN l u = R.xiN u := hKin.xiN_eq u huera
    have hb0 : R.b0 u = (T.pl.xiN l u) 0 := by rw [hxiNeq]; rfl
    have hbval : R.b u = (T.nbg l (T.pl.t (k + 1))).kappaC u * (T.pl.xiN l u) 0 / κc := by
      have h := (hKin.exact u huera).2
      rw [eq_div_iff hκ.ne', mul_comm, ← hb0]; exact h
    have hb : R.bc u = (T.nbg l (T.pl.t (k + 1))).kappaC u * (T.pl.xiN l u) 0 / κc *
        Real.exp (-((T.nbg l (T.pl.t (k + 1))).imu u)) := by
      change R.bd u * _ = _; rw [show R.bd u = R.b u from rfl, hbval]
    have hroot : Real.sqrt (κc / T.pl.Aflat4 l) * Real.sqrt (κc * T.pl.Aflat4 l) = κc := by
      rw [← Real.sqrt_mul (div_nonneg hκ.le hA4.le),
          show κc / T.pl.Aflat4 l * (κc * T.pl.Aflat4 l) = κc * κc by field_simp,
        Real.sqrt_mul_self hκ.le]
    have hnuσ : (T.nbg l (T.pl.t (k + 1))).nu κc (T.pl.N l) * (T.nbg l (T.pl.t (k + 1))).sigma κc =
        T.pl.N l * κc := by
      rw [hnu, hsig, mul_assoc, hroot]
    have hkap : (T.nbg l (T.pl.t (k + 1))).kappaC u = (T.nbg l u).kappaC u := by
      simp only [Layer.NodeBackground.kappaC, Layer.NodeBackground.GamC, Layer.NodeBackground.rc,
          RingGeom.rc, Tower.TowerData.nbg,
        min_eq_left hu.2.le, min_self, max_eq_left htinu.le, sub_self, zero_smul, add_zero]
    have himu : Real.exp (-((T.nbg l (T.pl.t (k + 1))).imu u)) =
        Real.exp (-((T.nbg l u).imu u)) := by
      have h1 := conjFactor_eq_exp_imu_fan NStar Cr Cg K hK χ₀ hχ η T hT l u (T.pl.t (k + 1))
          htinu.le hu.2.le (hSF.t_lt _)
      have h2 := conjFactor_eq_exp_imu_fan NStar Cr Cg K hK χ₀ hχ η T hT l u u htinu.le le_rfl huT
      rw [Real.exp_neg, Real.exp_neg, ← h1, ← h2]
    have hsin : Real.sin (T.pl.tauTilt l u) = -(T.pl.xiN l u 0) / ‖T.pl.xiN l u‖ :=
      SolutionConstruction.fan_ident_aux_sin _
    have hnn : ‖T.pl.xiN l u‖ ≠ 0 := norm_ne_zero_iff.2 (hneK u huera)
    have hw1 : T.pl.ramp l u = 1 := by
      unfold Tower.TowerData.ramp
      exact (Layer.ramp_flat Pr (T.pl.bg l (T.pl.t (k + 1))) (T.pl.N (l - 1)) (hN (l - 1)) u).2
          (show T.pl.tIn l + (T.pl.N (l - 1))⁻¹ ≤ u by linarith)
    have hg0 : 0 ≤ T.pl.growth l u := by
      rw [(K0h_growth_eq T l _ R hKin u huera).1]; exact (hAmp u huera).1
    have hΘle : T.pl.Theta l u ≤ 0 := by
      have hθs : 0 < (T.pl.P l).thetaSeed := Real.rpow_pos_of_pos (Real.exp_pos _) _
      have : T.pl.Theta l u = -((T.pl.P l).thetaSeed * T.pl.growth l u) := by
        unfold Tower.TowerData.Theta Tower.TowerData.sgnAmp; rw [ite_eq_right (by omega), hw1]; ring
      rw [this]; nlinarith [mul_nonneg hθs.le hg0]
    have hA : T.pl.Agrad l u = -T.pl.Theta l u * (T.pl.N l * ‖T.pl.xiN l u‖) := by
      unfold Tower.TowerData.Agrad Tower.TowerData.xi
      rw [abs_of_nonpos hΘle, norm_smul, Real.norm_eq_abs, abs_of_pos (hN l)]
    unfold EOm kappaEff
    rw [hA, hsin, mul_assoc ((T.nbg l (T.pl.t (k + 1))).nu κc (T.pl.N l)),
        ← mul_assoc ((T.nbg l (T.pl.t (k + 1))).nu κc (T.pl.N l)),
      hnuσ, hb, hkap, himu]
    field_simp
    ring
  have hR2 : ∀ l, 1 ≤ l → l ≤ k → HasDerivAt (fun x ↦ Real.log (T.pl.Agrad l x))
      (T.conjFactor l u * (T.pl.aGen l u * T.pl.Aflat4 l * T.pl.Omega l u /
        (T.pl.N l * T.pl.Theta l u))
        - T.conjFactor l u * inner ℝ (perp (T.pl.xiN l u)) (MgradG T l u) * T.pl.Omega l u
            / (T.pl.N l * ‖T.pl.xiN l u‖ ^ 2 * T.pl.Theta l u)
        - inner ℝ (unitVec (T.pl.xiN l u))
          ((T.pl.Dlt l u + Mgrad T l u) (unitVec (T.pl.xiN l u)))) u := by
    intro l hl1 hl
    obtain ⟨R, hKin, _, hwf, hAf1⟩ := hpk l hl1 (by omega)
    obtain ⟨hne, hd⟩ := hTT l hl1 (by omega)
    have htin0 : 0 ≤ T.pl.tIn l := by
      change 0 ≤ T.pl.t (l - 1); rw [← hSF.t_zero]; exact hmonoT (Nat.zero_le _)
    have htinu : T.pl.tIn l < u := htIn_lt l (by omega)
    have htinT : T.pl.tIn l < T.pl.Tstar := htinu.trans huT
    have htinτ : T.pl.tIn l ≤ T.pl.t (k + 1) := htinu.le.trans hu.2.le
    have huera : u ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)) := ⟨htinu.le, hu.2.le⟩
    have hins : T.node l (T.pl.tIn l) = T.xc (T.pl.tIn l) := hred1.node_ins l hl1 (by omega)
    have hcoreIn := hcore (T.pl.tIn l) htin0 htinT
    have hdiffθ : ∀ i < l, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn l)) 0 := fun i hi ↦
      (hjets i (T.pl.tIn l)
        (by change T.pl.t i ≤ T.pl.t (l - 1); exact hmonoT (by omega)) htinT).diffθ
    obtain ⟨hAf4, hsig, hnu⟩ :=
      K0e_nbg_Aflat T l (T.pl.t (k + 1)) htinτ hcoreIn.fderiv hcoreIn.differentiableAt hdiffθ hins
    have hA4 : 0 < T.pl.Aflat4 l := by rw [← hAf4]; linarith
    have hμ := K2_amp_ode_ring_aux_mu_cont T l (T.pl.t (k + 1)) hwf
    obtain ⟨-, -, hneK⟩ := K1_xiN_transport_ring T l (T.pl.t (k + 1)) R hKin hwf
    have hxiNR : ∀ t' ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)), R.xiN t' ≠ 0 := fun t' ht' ↦ by
      rw [← hKin.xiN_eq t' ht']; exact hneK t' ht'
    obtain ⟨hca, hcb⟩ := fan_ident_ring_aux_coefCont (T.nbg l (T.pl.t (k + 1))) hwf R hKin.exact hκ
        hxiNR (by linarith)
    obtain ⟨-, -, hacc, hbcc⟩ := K2_amp_ode_ring T l hl1 (T.pl.t (k + 1)) R hKin hwf ⟨hca, hcb⟩
    have hgen : ContinuousOn (fun v ↦
        (T.nbg l (T.pl.t (k + 1))).sigma κc • Layer.ampGen (R.ac v) (R.bc v))
        (Icc (T.pl.tIn l) (T.pl.t (k + 1))) := by
      have h1 : ContinuousOn (fun v ↦ R.ac v • Layer.ampGen 1 0 + R.bc v • Layer.ampGen 0 1)
          (Icc (T.pl.tIn l) (T.pl.t (k + 1))) :=
        (hacc.smul continuousOn_const).add (hbcc.smul continuousOn_const)
      have he : (fun v ↦ (T.nbg l (T.pl.t (k + 1))).sigma κc • Layer.ampGen (R.ac v) (R.bc v)) =
          fun v ↦ (T.nbg l (T.pl.t (k + 1))).sigma κc •
            (R.ac v • Layer.ampGen 1 0 + R.bc v • Layer.ampGen 0 1) := by
        funext v; rw [ampGen_eq_smul_add_smul (R.ac v) (R.bc v)]
      rw [he]; exact h1.const_smul ((T.nbg l (T.pl.t (k + 1))).sigma κc)
    have hxi : ∀ t' ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)), T.pl.xi l t' ≠ 0 := fun t' ht' ↦ by
      unfold Tower.TowerData.xi; exact smul_ne_zero (hN l).ne' (hneK t' ht')
    have hcoreN : ∀ t' ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)),
        HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.node l t') := by
      intro t' ht'
      have hok : g.NodeOK (T.node l t') := by
        have h := hwf.node_ok t' ht'
        have hx : (T.nbg l (T.pl.t (k + 1))).xc t' = T.node l t' := by
          change T.node l (max (min t' (T.pl.t (k + 1))) (T.pl.tIn l)) +
              (t' - max (min t' (T.pl.t (k + 1))) (T.pl.tIn l)) • _ = _
          rw [min_eq_left ht'.2, max_eq_left ht'.1, sub_self, zero_smul, add_zero]
        rwa [hx] at h
      rw [hGB]; exact b.GamBar_hasFDerivAt_zero _ hok
    have hode := reduced_exact_ring T l hl1 hκ hA4 (T.pl.t (k + 1)) R hKin hμ (hN (l - 1))
        hxi hcoreN hins
    have hramp : T.pl.tIn l + (T.pl.N (l - 1))⁻¹ ≤ T.pl.t l := hred.ramp_end l hl1 hl
    have htlu : T.pl.t l < u := (hmonoT hl).trans_lt hu.1
    have hΘd := (hode u ⟨by linarith, hu.2⟩).1
    have hA : T.pl.Aflat l / 2 ≤ T.pl.Agrad l u :=
      ((hT.older k hk u hI l hl1 hl).1.L.A_window u
        ⟨(htIn_lt l (by omega)).le, le_rfl⟩ (ht_le l hl)).1
    have hΘ0 : T.pl.Theta l u ≠ 0 := by
      intro h0
      have hp := hSF.A_pos l
      unfold Tower.TowerData.Agrad at hA; rw [h0, abs_zero, zero_mul] at hA; linarith
    have h := TowerEstimates.TowerData.logAgrad_hasDeriv T.pl l
        (hd.hasDerivWithinAt (s := Set.univ))
        hΘd.hasDerivWithinAt hne hΘ0 (hN l)
    refine (hasDerivWithinAt_univ.1 h).congr_deriv ?_
    have hu1 : unitVec (T.pl.xi l u) = unitVec (T.pl.xiN l u) :=
      TowerEstimates.TowerData.logAgrad_hasDeriv_aux_unitVec_smul _ (hN l) _
    rw [hu1]
    congr 1
    have hxiNeq : T.pl.xiN l u = R.xiN u := hKin.xiN_eq u huera
    have ha : R.ac u = R.a0 u * Real.exp ((T.nbg l (T.pl.t (k + 1))).imu u) := by
      change R.ad u * _ = _; rw [show R.ad u = R.a u from rfl, (hKin.exact u huera).1]
    have hG : (T.nbg l (T.pl.t (k + 1))).toBackground.G u = T.pl.Glt l u + MgradG T l u := by
      unfold MgradG; rw [add_sub_cancel]; exact (K0c_nbg_clamp T l (T.pl.t (k + 1)) u hu.2.le).2
    have ha0 : R.a0 u = -(inner ℝ (perp (T.pl.xiN l u)) (T.pl.Glt l u + MgradG T l u)) /
        (‖T.pl.xiN l u‖ ^ 2 * T.pl.Aflat4 l) := by
      change -(inner ℝ (perp (Layer.xiN R.Xt u)) ((T.nbg l (T.pl.t (k + 1))).toBackground.G u)) /
          (‖Layer.xiN R.Xt u‖ ^ 2 * (T.nbg l (T.pl.t (k + 1))).toBackground.Aflat) = _
      rw [hG, hAf4, show Layer.xiN R.Xt u = T.pl.xiN l u from hxiNeq.symm]
    have hcf : Real.exp ((T.nbg l (T.pl.t (k + 1))).imu u) = T.conjFactor l u :=
      (conjFactor_eq_exp_imu_fan NStar Cr Cg K hK χ₀ hχ η T hT l u (T.pl.t (k + 1)) htinu.le
        hu.2.le (hSF.t_lt _)).symm
    have hσν : (T.nbg l (T.pl.t (k + 1))).sigma κc / (T.nbg l (T.pl.t (k + 1))).nu κc (T.pl.N l) =
        T.pl.Aflat4 l / T.pl.N l := by
      rw [hsig, hnu]
      have hs1 : 0 < Real.sqrt (κc / T.pl.Aflat4 l) := Real.sqrt_pos.2 (div_pos hκ hA4)
      rw [div_eq_div_iff (mul_ne_zero (hN l).ne' hs1.ne') (hN l).ne']
      have : Real.sqrt (κc * T.pl.Aflat4 l) = T.pl.Aflat4 l * Real.sqrt (κc / T.pl.Aflat4 l) := by
        rw [← Real.sqrt_sq hA4.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA4.le]
        congr 1; field_simp
      rw [this]; ring
    have hnn : ‖T.pl.xiN l u‖ ≠ 0 := norm_ne_zero_iff.2 hne
    have haGen : T.pl.aGen l u * T.pl.Aflat4 l = -(inner ℝ (perp (T.pl.xiN l u)) (T.pl.Glt l u)) /
        ‖T.pl.xiN l u‖ ^ 2 := by
      unfold Tower.TowerData.aGen; field_simp
    rw [show (T.nbg l (T.pl.t (k + 1))).sigma κc * R.ac u / (T.nbg l (T.pl.t (k + 1))).nu
        κc (T.pl.N l) =
        (T.nbg l (T.pl.t (k + 1))).sigma κc / (T.nbg l (T.pl.t (k + 1))).nu κc (T.pl.N l) *
          R.ac u by ring, hσν, ha, ha0, hcf, haGen,
      inner_add_right]
    field_simp
    ring
  exact ⟨hTT, hR1, hE1, hR2, hsplit, hS⟩

/-- The wave vector and the planar gradient of layer `m` are smooth and the wave vector is
nonzero. -/
theorem fan_step_slow_ring_s_unq_4_aux_xiNfacts (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (m k₁ : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k₁) (t' : ℝ) (ht' : t' ∈ T.pl.I k₁) :
    ContDiffOn ℝ ∞ (T.pl.xiN m) (Icc (T.pl.tIn m) t') ∧
    ContDiffOn ℝ ∞ (T.pl.Dlt m) (Icc (T.pl.tIn m) t') ∧
      ∀ u ∈ Icc (T.pl.tIn m) t', T.pl.xiN m u ≠ 0 := by
  obtain ⟨-, hst, hxi, -, -, -⟩ :=
    fanBridge_kin_facts NStar Cr Cg K hK χ₀ hχ η T hT hcore m k₁ hm hmk t' ht'
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have hD :=
    (fanBridge_bg_coeff_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ thr4 Kc hKc hNring hΘ.cg
        hΘ.cutR m k₁ hmk t' ht').1
  have hDeq : ∀ u ∈ Icc (T.pl.tIn m) t', (T.pl.bg m t').D u = T.pl.Dlt m u := by
    intro u hu; simp only [TowerData.Dlt, Background.D, TowerData.bg, min_self, min_eq_left hu.2]
  refine ⟨hxi, hD.congr fun u hu ↦ (hDeq u hu).symm, fun u hu h0 ↦ ?_⟩
  have h := hst u hu
  rw [h0, norm_zero] at h
  exact absurd h (not_le.2 (Real.rpow_pos_of_pos (by norm_num) _))

/-- The site velocity gradient of each layer is smooth in time. -/
theorem fan_step_slow_ring_s_unq_4_aux_siteD_smooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (k l' : ℕ) (hl'k : l' ≤ k) (a₂ : ℝ) (ha₂k : T.pl.t l' ≤ a₂) :
    ContDiffOn ℝ ∞ (Reg.siteD T.pl l') (Icc a₂ (T.pl.t (k + 1))) := by
  exact (fanBridge_site_readers NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode k).2.1 l' hl'k a₂ ha₂k

/-- Bounds on the time derivatives of the strain and Lipschitz terms of the slow step. -/
theorem fan_step_slow_ring_s_unq_4_aux_SDL_abs (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (a : ℕ) (hfan : FanBoundsR T a)
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i)
    (hstrue' : ∃ C : ℝ, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin (a + 1) (T.pl.Strue k) (Ici 0) t'| ≤ C)
    (hETL : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
          b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ MgradLayers T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (a + 1)
          (fun s ↦ inner ℝ (e i₁) ((MgradLayers T l s) (e j₁))) (Icc a' b')) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k, 1 ≤ k → ∀ b', T.pl.manStart (k + 1) < b' → b' < T.pl.t (k + 1) →
      ∀ i ≤ a + 1, ∀ x ∈ Icc (T.pl.manStart (k + 1)) b',
        |iteratedDerivWithin i (fun t ↦
            (∑ l' ∈ Finset.range k, inner ℝ (unitVec (T.pl.xiN k t))
              ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
          inner ℝ (unitVec (T.pl.xiN k t)) ((MgradLayers T k t) (perp (unitVec (T.pl.xiN k t)))))
            (Icc (T.pl.manStart (k + 1)) b') x| ≤ A := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨-, -, hpos, -, hW1, -, hcur_eq, -, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨C₁, hC₁⟩ := hfan.strue
  obtain ⟨C₂, hC₂⟩ := hstrue'
  obtain ⟨Cτ, hCτ⟩ := htilt'
  obtain ⟨CL, hCL0, hL⟩ := hETL
  have hΞ : ∀ j, ∃ Ξ : ℝ, 0 ≤ Ξ ∧ ∀ n : ℕ, T.pl.psi0 (n + 1) * T.pl.varpiS n ^ j ≤ Ξ := fun j ↦ by
    obtain ⟨Ξ, hΞ⟩ := SolutionConstruction.Xi_bound NStar T.pl hT.toCore j
    exact ⟨max Ξ 0, le_max_right _ _, fun n ↦ (hΞ n).trans (le_max_left _ _)⟩
  choose Ξf hΞf0 hΞf using hΞ
  set Ξmax : ℝ := ∑ j ∈ Finset.range (a + 3), Ξf j
  have hΞle : ∀ j, j ≤ a + 2 → Ξf j ≤ Ξmax := fun j hj ↦
    Finset.single_le_sum (f := Ξf) (fun i _ ↦ hΞf0 i) (Finset.mem_range.2 (by omega))
  have hΞmax0 : 0 ≤ Ξmax := Finset.sum_nonneg fun i _ ↦ hΞf0 i
  set M : ℝ := |Cτ| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  set cF : ℝ := 4 * 4 ^ (a + 1) * (1 : ℝ) ^ 2 *
      ((M + 1) ^ 2 * (2 ^ (a + 1) * (1 : ℝ) * (M ^ 2 + 1) + 1) ^ (a + 1)) ^ 2
  have hcF0 : 0 ≤ cF := by positivity
  refine ⟨|C₁| + |C₂| + cF * CL * Ξmax, by positivity, ?_⟩
  intro k hk b' hmsb hbt i hi x hx
  set ms := T.pl.manStart (k + 1)
  obtain ⟨hDsel, hrun⟩ := hT.run k hk
  have htkms : T.pl.t k < ms := hrun.tD_gt.1
  have htk1 : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have htIn : T.pl.tIn k ≤ T.pl.t k := by
    change T.pl.t (k - 1) ≤ T.pl.t k; exact hSF.t_strictMono.monotone (Nat.sub_le k 1)
  have hJ : ∀ y ∈ Icc ms b', y ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) ∧ y < T.pl.Tstar ∧
      y ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) ∧ 0 ≤ y :=
    fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith [hy.2],
      ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      by linarith [hy.1, hSF.t_strictMono.monotone (Nat.zero_le k), hSF.t_zero]⟩
  have hUJ := uniqueDiffOn_Icc hmsb
  obtain ⟨hψk, hϖk, -⟩ := hpos k
  have hψ1 : T.pl.psi0 (k + 1) ≤ 1 :=
    (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT k).trans (by norm_num)
  obtain ⟨a₀, ha₀, hsm, hSsm⟩ := hfan.smooth k hk
  have key : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Icc a₀ (T.pl.t (k + 1))) → ∀ m : ℕ, ∀ y ∈ Icc ms b',
      iteratedDerivWithin m f (Icc ms b') y = iteratedDerivWithin m f (Ici 0) y := by
    intro f hf m y hy
    have hnh : Icc a₀ (T.pl.t (k + 1)) ∈ 𝓝 y :=
      Icc_mem_nhds (by linarith [hy.1]) (by linarith [hy.2])
    have hcda : ContDiffAt ℝ (m : ℕ∞) f y := ((hf.contDiffAt hnh).of_le (by exact_mod_cast le_top))
    rw [iteratedDerivWithin_eq_iteratedDeriv hUJ hcda hy,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcda
        (Set.mem_Ici.2 (hJ y hy).2.2.2)]
  have hτsm : ContDiffOn ℝ ∞ (T.pl.tauTilt k) (Icc a₀ (T.pl.t (k + 1))) := (hsm k le_rfl).1
  have hτC : ContDiffOn ℝ ∞ (T.pl.tauTilt k) (Icc ms b') :=
    hτsm.mono (Icc_subset_Icc (by linarith) hbt.le)
  have hSC : ContDiffOn ℝ ∞ (T.pl.Strue k) (Icc ms b') :=
    hSsm.mono (Icc_subset_Icc (by linarith) hbt.le)
  have hne : ∀ y ∈ Icc ms b', T.pl.xiN k y ≠ 0 := fun y hy ↦
    (fan_step_slow_ring_s_unq_4_aux_xiNfacts NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k k hk le_rfl
      (T.pl.t (k + 1))
      ⟨(hSF.t_strictMono (Nat.lt_succ_self k)).le, le_rfl⟩).2.2 y ⟨htIn.trans (hJ y hy).1.1.le,
        (hJ y hy).1.2.le⟩
  have hframe : ∀ s ∈ Icc ms b', unitVec (T.pl.xiN k s) = (-Real.sin (T.pl.tauTilt k s)) • e 0 +
      Real.cos (T.pl.tauTilt k s) • e 1 :=
    fun s hs ↦ (fan_frame T.pl k k s (hne s hs) (hne s hs) 0).1
  have hframeP : ∀ s ∈ Icc ms b', perp (unitVec (T.pl.xiN k s)) =
      (-Real.cos (T.pl.tauTilt k s)) • e 0 + (-Real.sin (T.pl.tauTilt k s)) • e 1 := by
    intro s hs; rw [hframe s hs]; exact (fan_step_slow_aux_pq_frame 0 (T.pl.tauTilt k s)).2.2
  set G : ℕ → ℝ → ℝ := fun l' u ↦
      inner ℝ (unitVec (T.pl.xiN k u))
      ((Reg.siteD T.pl l' u) (perp (unitVec (T.pl.xiN k u)))) with hG
  have hEqS : ∀ u ∈ Icc ms b', ∑ l' ∈ Finset.range k, G l' u = -T.pl.Strue k u := by
    intro u hu
    obtain ⟨-, -, -, -, hD, -⟩ :=
      fan_ident_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk u (hJ u hu).1 (hJ u hu).2.1
    have hxk0 : T.pl.xiN k u ≠ 0 := hne u hu
    have hS : T.pl.Strue k u = -inner ℝ (unitVec (T.pl.xiN k u))
        ((T.pl.Dlt k u - deriv T.pl.ψ u • (Jop : R2 →L[ℝ] R2))
          (perp (unitVec (T.pl.xiN k u)))) := by
      have hn : ‖T.pl.xiN k u‖ ≠ 0 := norm_ne_zero_iff.2 hxk0
      unfold Tower.TowerData.Strue unitVec
      rw [one_div, Tower.frame2D_facts_aux_perp_smul, map_smul, inner_smul_left, inner_smul_right,
        sub_apply, smul_apply, TowerEstimates.classM_rates_J_aux]
      simp only [conj_trivial]
      field_simp
    simp only [hG]
    rw [hS, sub_apply, smul_apply, inner_sub_right, inner_smul_right,
      hD k (by omega), fan_kit_aux_Jframe _ hxk0]
    ring
  obtain ⟨hLC, hLe⟩ := hL k hk k le_rfl ms b' htkms hmsb hbt k hk (by omega)
      (fun h ↦ absurd h (by omega))
  have hUeq : ∀ m, T.pl.Ufan k k m = T.pl.varpiS k ^ m := fun m ↦ by
    have h := hcur_eq k k m le_rfl
    rw [Finset.Icc_self, Finset.sum_singleton] at h
    exact mul_left_cancel₀ hψk.ne' h
  have hLe' : ∀ i₁ j₁ : Fin 2,
      Kit.Weight.Bdd (CL * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun m ↦ T.pl.varpiS k ^ m) (a + 1)
      (fun s ↦ inner ℝ (e i₁) ((MgradLayers T k s) (e j₁))) (Icc ms b') := fun i₁ j₁ ↦ by
    have h := hLe i₁ j₁
    rw [Nat.min_self] at h
    exact h.weight_mono (by positivity) (fun m _ ↦ (hUeq m).le)
  have hϖ0 : (1 : ℝ) ≤ T.pl.varpiS k ^ 0 := by rw [pow_zero]
  have hϖpos : ∀ m, 0 < T.pl.varpiS k ^ m := fun m ↦ pow_pos hϖk m
  have hτM : Kit.Weight.Bdd M (fun m ↦ T.pl.varpiS k ^ m) (a + 1) (T.pl.tauTilt k) (Icc ms b') := by
    intro m hm y hy
    rw [key _ hτsm m y hy]
    have h := hCτ m hm k hk k le_rfl y (hJ y hy).2.2.1
    rw [Finset.Icc_self, Finset.sum_singleton] at h
    calc _ ≤ Cτ * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ m) := h
      _ ≤ |Cτ| * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ m) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hψk.le (hϖpos m).le)
      _ ≤ |Cτ| * (1 * T.pl.varpiS k ^ m) := by gcongr
      _ = M * T.pl.varpiS k ^ m := by rw [hM, one_mul]
  have hentC : ∀ i₁ j₁ : Fin 2,
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i₁) ((MgradLayers T k s) (e j₁))) (Icc ms b') :=
    fun i₁ j₁ ↦ contDiffOn_const.inner ℝ (hLC.clm_apply contDiffOn_const)
  obtain ⟨-, b_up, -, -⟩ :=
    SolutionConstruction.fan_step_slow_aux_frameE (E := fun s ↦ MgradLayers T k s) hmsb
      (hW1 k) hϖ0 hM0
        hτC hentC hτM hLe'
  have hpair : Kit.Weight.Bdd (cF * (CL * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun m ↦ T.pl.varpiS k ^ m) (a + 1)
      (fun s ↦ inner ℝ (unitVec (T.pl.xiN k s))
        ((MgradLayers T k s) (perp (unitVec (T.pl.xiN k s))))) (Icc ms b') :=
    SolutionConstruction.fan_step_slow_aux_bdd_congr b_up fun y hy ↦ by
      rw [hframeP y hy, hframe y hy]
  have huC : ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.pl.xiN k s)) (Icc ms b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦
        ((-Real.sin (T.pl.tauTilt k s)) • e 0 + Real.cos (T.pl.tauTilt k s) • e 1 : R2))
        (Icc ms b') :=
      (((Real.contDiff_sin.comp_contDiffOn hτC).neg.smul contDiffOn_const).add
        ((Real.contDiff_cos.comp_contDiffOn hτC).smul contDiffOn_const))
    exact h.congr hframe
  have hpC : ContDiffOn ℝ ∞ (fun s ↦ perp (unitVec (T.pl.xiN k s))) (Icc ms b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦
        ((-Real.cos (T.pl.tauTilt k s)) • e 0 + (-Real.sin (T.pl.tauTilt k s)) • e 1 : R2))
        (Icc ms b') :=
      (((Real.contDiff_cos.comp_contDiffOn hτC).neg.smul contDiffOn_const).add
        ((Real.contDiff_sin.comp_contDiffOn hτC).neg.smul contDiffOn_const))
    exact h.congr hframeP
  have hpairC : ContDiffOn ℝ ∞ (fun s ↦
      inner ℝ (unitVec (T.pl.xiN k s)) ((MgradLayers T k s) (perp (unitVec (T.pl.xiN k s)))))
      (Icc ms b') := huC.inner ℝ (hLC.clm_apply hpC)
  have hEq :
      EqOn (fun t ↦ (∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
        inner ℝ (unitVec (T.pl.xiN k t)) ((MgradLayers T k t) (perp (unitVec (T.pl.xiN k t)))))
      (fun t ↦ -T.pl.Strue k t +
        inner ℝ (unitVec (T.pl.xiN k t)) ((MgradLayers T k t) (perp (unitVec (T.pl.xiN k t)))))
      (Icc ms b') := fun u hu ↦ by
    change (∑ l' ∈ Finset.range k, G l' u) + _ = _
    rw [hEqS u hu]
  rw [iteratedDerivWithin_congr hEq hx]
  have hScda : ContDiffWithinAt ℝ (i : ℕ∞) (fun z ↦ -T.pl.Strue k z) (Icc ms b') x :=
    (hSC.neg.of_le (by exact_mod_cast le_top)) x hx
  have hPcda : ContDiffWithinAt ℝ (i : ℕ∞)
      (fun s ↦ inner ℝ (unitVec (T.pl.xiN k s))
        ((MgradLayers T k s) (perp (unitVec (T.pl.xiN k s))))) (Icc ms b') x :=
    (hpairC.of_le (by exact_mod_cast le_top)) x hx
  rw [iteratedDerivWithin_fun_add hx hUJ hScda hPcda, iteratedDerivWithin_fun_neg]
  have hSb : |iteratedDerivWithin i (T.pl.Strue k) (Icc ms b') x| ≤ |C₁| + |C₂| := by
    rw [key _ hSsm i x hx]
    rcases Nat.lt_or_ge i (a + 1) with hlt | hge
    · have h := hC₁ i (by omega) k hk x (hJ x hx).2.2.1 (hJ x hx).2.1
      linarith [h.trans (le_abs_self C₁), abs_nonneg C₂]
    · have hia : i = a + 1 := le_antisymm hi hge
      subst hia
      have h := hC₂ k hk x (hJ x hx).2.2.1
      linarith [h.trans (le_abs_self C₂), abs_nonneg C₁]
  have hPb : |iteratedDerivWithin i (fun s ↦
      inner ℝ (unitVec (T.pl.xiN k s)) ((MgradLayers T k s) (perp (unitVec (T.pl.xiN k s)))))
      (Icc ms b') x| ≤ cF * CL * Ξmax := by
    have h := hpair i hi x hx
    have hx1 : T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (i + 1) ≤ Ξmax :=
      (hΞf (i + 1) k).trans (hΞle (i + 1) (by omega))
    calc _ ≤ cF * (CL * T.pl.psi0 (k + 1) * T.pl.varpiS k) * T.pl.varpiS k ^ i := h
      _ = cF * CL * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (i + 1)) := by rw [pow_succ]; ring
      _ ≤ cF * CL * Ξmax := mul_le_mul_of_nonneg_left hx1 (mul_nonneg hcF0 hCL0)
  calc |-iteratedDerivWithin i (T.pl.Strue k) (Icc ms b') x +
        iteratedDerivWithin i (fun s ↦
          inner ℝ (unitVec (T.pl.xiN k s)) ((MgradLayers T k s) (perp (unitVec (T.pl.xiN k s)))))
          (Icc ms b') x|
      ≤ |-iteratedDerivWithin i (T.pl.Strue k) (Icc ms b') x| +
        |iteratedDerivWithin i (fun s ↦
            inner ℝ (unitVec (T.pl.xiN k s)) ((MgradLayers T k s) (perp (unitVec (T.pl.xiN k s)))))
            (Icc ms b') x| :=
        abs_add_le _ _
    _ ≤ (|C₁| + |C₂|) + cF * CL * Ξmax := by rw [abs_neg]; exact add_le_add hSb hPb

/-- The ODE of the transverse component `⟨ξ_(k+1), ξ_k^⊥⟩` along the manoeuvre. -/
private theorem fan_step_slow_ring_s_unq_4_aux_pq_ode (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (k : ℕ) (hk : 1 ≤ k) (a' b' : ℝ) (ha' : T.pl.t k < a') (hb' : b' < T.pl.t (k + 1)) :
    ∀ t ∈ Icc a' b',
      HasDerivWithinAt (fun t ↦
        T.pl.psi0 (k + 1) * inner ℝ (T.pl.xiN (k + 1) t) (unitVec (T.pl.xiN k t)))
        (-(((∑ l' ∈ Finset.range k,
          inner ℝ (unitVec (T.pl.xiN k t)) (Reg.siteD T.pl l' t (unitVec (T.pl.xiN k t))) +
          inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T k t) (unitVec (T.pl.xiN k t))))) +
              inner ℝ (unitVec (T.pl.xiN k t))
                ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                  Layer.shearCLM (T.pl.xi k t) + (Mgrad T (k + 1) t - Mgrad T k t))
                  (unitVec (T.pl.xiN k t)))) *
            (T.pl.psi0 (k + 1) * inner ℝ (T.pl.xiN (k + 1) t) (unitVec (T.pl.xiN k t))) -
          T.pl.psi0 (k + 1) *
            (((∑ l' ∈ Finset.range k,
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              (Reg.siteD T.pl l' t (unitVec (T.pl.xiN k t))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t))) ((Mgrad T k t) (unitVec (T.pl.xiN k t))))) +
              T.conjFactor k t * T.pl.Omega k t +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
                ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                  Layer.shearCLM (T.pl.xi k t) + (Mgrad T (k + 1) t - Mgrad T k t))
                  (unitVec (T.pl.xiN k t))) +
              ((∑ l' ∈ Finset.range k, inner ℝ (unitVec (T.pl.xiN k t))
                (Reg.siteD T.pl l' t (perp (unitVec (T.pl.xiN k t)))) +
                inner ℝ (unitVec (T.pl.xiN k t))
                ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t))))))) *
            inner ℝ (T.pl.xiN (k + 1) t) (perp (unitVec (T.pl.xiN k t))))
        (Icc a' b') t ∧
      HasDerivWithinAt (fun t ↦ inner ℝ (T.pl.xiN (k + 1) t) (perp (unitVec (T.pl.xiN k t))))
        (-(inner ℝ (unitVec (T.pl.xiN k t))
              ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                Layer.shearCLM (T.pl.xi k t) + (Mgrad T (k + 1) t - Mgrad T k t))
                (perp (unitVec (T.pl.xiN k t)))) / T.pl.psi0 (k + 1)) *
            (T.pl.psi0 (k + 1) * inner ℝ (T.pl.xiN (k + 1) t) (unitVec (T.pl.xiN k t))) -
          (((∑ l' ∈ Finset.range k,
            inner ℝ (perp (unitVec (T.pl.xiN k t)))
            (Reg.siteD T.pl l' t (perp (unitVec (T.pl.xiN k t)))) +
            inner ℝ (perp (unitVec (T.pl.xiN k t)))
            ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t)))))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
                ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                  Layer.shearCLM (T.pl.xi k t) + (Mgrad T (k + 1) t - Mgrad T k t))
                  (perp (unitVec (T.pl.xiN k t))))) *
            inner ℝ (T.pl.xiN (k + 1) t) (perp (unitVec (T.pl.xiN k t))))
        (Icc a' b') t := by
  intro t ht
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hψ : T.pl.psi0 (k + 1) ≠ 0 :=
    ((SolutionConstruction.fan_sched NStar T.pl hT.toCore).pos k).1.ne'
  have hstage : ∀ s ∈ Icc a' b', s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) ∧ s < T.pl.Tstar := fun s hs ↦
    ⟨⟨ha'.trans_le hs.1, hs.2.trans_lt hb'⟩, (hs.2.trans_lt hb').trans (hSF.t_lt _)⟩
  obtain ⟨hIoo, htT⟩ := hstage t ht
  obtain ⟨h1, -, h3, -, h5, -⟩ :=
    fan_ident_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk t hIoo htT
  obtain ⟨hne, hξ⟩ := h1 (k + 1) (by omega) le_rfl
  obtain ⟨hne0, -⟩ := h1 k hk (by omega)
  have hτ := h3 k hk le_rfl
  set ψ₀ := T.pl.psi0 (k + 1)
  set ξ := T.pl.xiN (k + 1) t
  set u : R2 := unitVec (T.pl.xiN k t)
  set A : R2 →L[ℝ] R2 := T.pl.Dlt (k + 1) t + Mgrad T (k + 1) t with hAdef
  set B : R2 →L[ℝ] R2 := T.pl.Dlt k t + Mgrad T k t with hBdef
  set Bs : R2 →L[ℝ] R2 := (∑ l' ∈ Finset.range k, Reg.siteD T.pl l' t) + Mgrad T k t with hBsdef
  set E : R2 →L[ℝ] R2 := Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
      Layer.shearCLM (T.pl.xi k t) +
    (Mgrad T (k + 1) t - Mgrad T k t) with hEdef
  set dψ := deriv T.pl.ψ t
  set τd := -inner ℝ u (B (perp u))
  set p := ψ₀ * inner ℝ ξ u with hpdef
  set q := inner ℝ ξ (perp u) with hqdef
  have hu : ‖u‖ = 1 := Tower.frame2D_facts_aux_unit_norm _ hne0
  set c := T.pl.N k * ‖T.pl.xiN k t‖
  have hNk := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k
  have hc : c ≠ 0 := mul_ne_zero hNk.ne' (norm_ne_zero_iff.2 hne0)
  have hxi : T.pl.xi k t = c • u := by
    change T.pl.N k • T.pl.xiN k t = (T.pl.N k * ‖T.pl.xiN k t‖) • unitVec (T.pl.xiN k t)
    rw [mul_smul, unitVec, smul_smul (‖T.pl.xiN k t‖),
        mul_one_div_cancel (norm_ne_zero_iff.2 hne0), one_smul]
  have hBs_apply : ∀ w : R2, Bs w = ∑ l' ∈ Finset.range k, Reg.siteD T.pl l' t w + Mgrad T k t w :=
    fun w ↦ by
    cas
  have hDk : ∀ v w : R2, inner ℝ v (T.pl.Dlt k t w) = dψ * inner ℝ v (Jop w) +
      ∑ l' ∈ Finset.range k, inner ℝ v (Reg.siteD T.pl l' t w) :=
    fun v w ↦ h5 k (by omega) v w
  have hDk1 : ∀ v w : R2, inner ℝ v (T.pl.Dlt (k + 1) t w) =
      dψ * inner ℝ v (Jop w) + (∑ l' ∈ Finset.range k, inner ℝ v (Reg.siteD T.pl l' t w) +
        inner ℝ v (Reg.siteD T.pl k t w)) :=
    fun v w ↦ by rw [h5 (k + 1) le_rfl v w, Finset.sum_range_succ]
  have hB : B = dψ • Jop + Bs := by
    refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℝ fun v ↦ ?_
    rw [hBdef, add_apply, inner_add_right, hDk, add_apply, smul_apply,
      inner_add_right, real_inner_smul_right, hBs_apply, inner_add_right, inner_sum]
    ring
  have hA :
      A = dψ • Jop + (Bs + ((T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (c • u) + E)) := by
    refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℝ fun v ↦ ?_
    rw [hAdef, add_apply, inner_add_right, hDk1, ← hxi]
    simp only [add_apply, smul_apply, sub_apply, inner_add_right,
      inner_sub_right, real_inner_smul_right, hBs_apply, inner_sum, hEdef]
    ring
  have hξexp : ξ = (p / ψ₀) • u + q • perp u := by
    rw [hpdef, mul_div_cancel_left₀ _ hψ]; exact fan_step_slow_aux_pq_expand u ξ hu
  obtain ⟨hc1, hc2⟩ := fan_step_slow_aux_cancel u ξ hu c hc A B Bs E dψ
      (T.conjFactor k t * T.pl.Omega k t) p q ψ₀ τd hψ hA hB hξexp rfl
  have hframe : ∀ s ∈ Icc a' b', unitVec (T.pl.xiN k s) =
      (-Real.sin (T.pl.tauTilt k s)) • e 0 + Real.cos (T.pl.tauTilt k s) • e 1 := by
    intro s hs
    obtain ⟨hIoo', htT'⟩ := hstage s hs
    obtain ⟨h1', -⟩ := fan_ident_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk s hIoo' htT'
    have hne0' := (h1' k hk (by omega)).1
    exact (fan_frame T.pl k k s hne0' hne0' (0 : R2 →L[ℝ] R2)).1
  obtain ⟨hP, hQ⟩ := fan_step_slow_aux_pq_deriv (ξ := T.pl.xiN (k + 1))
      (τ := T.pl.tauTilt k) ψ₀ hξ hτ
  have hPeq : EqOn (fun t ↦
      T.pl.psi0 (k + 1) * inner ℝ (T.pl.xiN (k + 1) t) (unitVec (T.pl.xiN k t)))
      (fun t ↦ ψ₀ * (-Real.sin (T.pl.tauTilt k t) * inner ℝ (T.pl.xiN (k + 1) t) (e 0) +
        Real.cos (T.pl.tauTilt k t) * inner ℝ (T.pl.xiN (k + 1) t) (e 1))) (Icc a' b') := by
    intro s hs
    change T.pl.psi0 (k + 1) * inner ℝ (T.pl.xiN (k + 1) s) (unitVec (T.pl.xiN k s)) = _
    rw [hframe s hs, (fan_step_slow_aux_pq_frame _ _).1]
  have hQeq : EqOn (fun t ↦ inner ℝ (T.pl.xiN (k + 1) t) (perp (unitVec (T.pl.xiN k t))))
      (fun t ↦ -Real.cos (T.pl.tauTilt k t) * inner ℝ (T.pl.xiN (k + 1) t) (e 0) -
        Real.sin (T.pl.tauTilt k t) * inner ℝ (T.pl.xiN (k + 1) t) (e 1)) (Icc a' b') := by
    intro s hs
    change inner ℝ (T.pl.xiN (k + 1) s) (perp (unitVec (T.pl.xiN k s))) = _
    rw [hframe s hs, (fan_step_slow_aux_pq_frame _ _).2.1]
  have hu_eq : u = (-Real.sin (T.pl.tauTilt k t)) • e 0 + Real.cos (T.pl.tauTilt k t) • e 1 :=
    hframe t ht
  have hAu : Real.sin (T.pl.tauTilt k t) * inner ℝ ξ (A (e 0)) - Real.cos (T.pl.tauTilt k t) *
      inner ℝ ξ (A (e 1)) =
      -inner ℝ ξ (A u) := by
    rw [hu_eq, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]; ring
  have hAup : Real.cos (T.pl.tauTilt k t) * inner ℝ ξ (A (e 0)) + Real.sin (T.pl.tauTilt k t) *
      inner ℝ ξ (A (e 1)) =
      -inner ℝ ξ (A (perp u)) := by
    rw [hu_eq, (fan_step_slow_aux_pq_frame ξ _).2.2, map_add, map_smul, map_smul, inner_add_right,
        real_inner_smul_right,
      real_inner_smul_right]; ring
  have hq_eq : -Real.cos (T.pl.tauTilt k t) * inner ℝ ξ (e 0) - Real.sin (T.pl.tauTilt k t) *
      inner ℝ ξ (e 1) = q := by
    rw [hqdef, hu_eq, (fan_step_slow_aux_pq_frame ξ _).2.1]
  have hp_eq : -Real.sin (T.pl.tauTilt k t) * inner ℝ ξ (e 0) + Real.cos (T.pl.tauTilt k t) *
      inner ℝ ξ (e 1) = p / ψ₀ := by
    rw [hpdef, mul_div_cancel_left₀ _ hψ, hu_eq, (fan_step_slow_aux_pq_frame ξ _).1]
  have hb : ∀ v w : R2, inner ℝ v (Bs w) = ∑ l' ∈ Finset.range k,
      inner ℝ v (Reg.siteD T.pl l' t w) + inner ℝ v (Mgrad T k t w) :=
    fun v w ↦ by rw [hBs_apply, inner_add_right, inner_sum]
  constructor
  · refine (hP.hasDerivWithinAt.congr hPeq (hPeq ht)).congr_deriv ?_
    have e1 : ψ₀ * (Real.sin (T.pl.tauTilt k t) * inner ℝ ξ (A (e 0)) -
        Real.cos (T.pl.tauTilt k t) * inner ℝ ξ (A (e 1))) +
        ψ₀ * τd * (-Real.cos (T.pl.tauTilt k t) * inner ℝ ξ (e 0) -
          Real.sin (T.pl.tauTilt k t) * inner ℝ ξ (e 1)) =
        ψ₀ * (-inner ℝ ξ (A u) + τd * q) := by rw [hAu, hq_eq]; ring
    rw [e1, hc1, hb, hb, hb]
    ring
  · refine (hQ.hasDerivWithinAt.congr hQeq (hQeq ht)).congr_deriv ?_
    have e1 : Real.cos (T.pl.tauTilt k t) * inner ℝ ξ (A (e 0)) + Real.sin (T.pl.tauTilt k t) *
        inner ℝ ξ (A (e 1)) -
        τd * (-Real.sin (T.pl.tauTilt k t) * inner ℝ ξ (e 0) +
          Real.cos (T.pl.tauTilt k t) * inner ℝ ξ (e 1)) =
        -inner ℝ ξ (A (perp u)) - τd * p / ψ₀ := by rw [hAup, hp_eq]; ring
    rw [e1, hc2, hb]
    field_simp

/-- The Riccati equation of the child coefficient along the manoeuvre, with the amplitude ratio
`khat`. -/
theorem fan_step_slow_ring_s_unq_4_aux_riccati (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (k : ℕ) (hk : 1 ≤ k) (a' b' : ℝ) (ha' : T.pl.t k < a') (hb' : b' < T.pl.t (k + 1))
    (hms : T.pl.manStart (k + 1) ≤ a') :
    ∀ t ∈ Icc a' b',
      inner ℝ (T.pl.xiN (k + 1) t) (perp (unitVec (T.pl.xiN k t))) < 0 ∧ |T.pl.childC k t| ≤ 7 ∧
      HasDerivWithinAt (T.pl.childC k)
        (T.pl.psi0 (k + 1) *
            (((∑ l' ∈ Finset.range k,
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              (Reg.siteD T.pl l' t (unitVec (T.pl.xiN k t))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t))) ((Mgrad T k t) (unitVec (T.pl.xiN k t))))) +
              T.conjFactor k t * T.pl.Omega k t +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
                ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                  Layer.shearCLM (T.pl.xi k t) + (Mgrad T (k + 1) t - Mgrad T k t))
                  (unitVec (T.pl.xiN k t))) +
              ((∑ l' ∈ Finset.range k, inner ℝ (unitVec (T.pl.xiN k t))
                (Reg.siteD T.pl l' t (perp (unitVec (T.pl.xiN k t)))) +
                inner ℝ (unitVec (T.pl.xiN k t))
                ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t))))))) -
          ((((∑ l' ∈ Finset.range k,
            inner ℝ (unitVec (T.pl.xiN k t)) (Reg.siteD T.pl l' t (unitVec (T.pl.xiN k t))) +
            inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T k t) (unitVec (T.pl.xiN k t))))) +
              inner ℝ (unitVec (T.pl.xiN k t))
                ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                  Layer.shearCLM (T.pl.xi k t) + (Mgrad T (k + 1) t - Mgrad T k t))
                  (unitVec (T.pl.xiN k t)))) -
            (((∑ l' ∈ Finset.range k,
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              (Reg.siteD T.pl l' t (perp (unitVec (T.pl.xiN k t)))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t)))))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
                ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                  Layer.shearCLM (T.pl.xi k t) + (Mgrad T (k + 1) t - Mgrad T k t))
                  (perp (unitVec (T.pl.xiN k t)))))) *
            T.pl.childC k t -
          (inner ℝ (unitVec (T.pl.xiN k t))
              ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                Layer.shearCLM (T.pl.xi k t) + (Mgrad T (k + 1) t - Mgrad T k t))
                (perp (unitVec (T.pl.xiN k t)))) / T.pl.psi0 (k + 1)) *
            T.pl.childC k t ^ 2)
        (Icc a' b') t ∧
      HasDerivWithinAt (fun t ↦ T.pl.khat k t / T.pl.khat k (T.pl.manStart (k + 1)))
        (((inner ℝ (unitVec (T.pl.xiN k t))
              ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                Layer.shearCLM (T.pl.xi k t) + (Mgrad T (k + 1) t - Mgrad T k t))
                (perp (unitVec (T.pl.xiN k t)))) / T.pl.psi0 (k + 1)) *
              T.pl.childC k t -
            (((∑ l' ∈ Finset.range k,
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              (Reg.siteD T.pl l' t (perp (unitVec (T.pl.xiN k t)))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t)))))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
                ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                  Layer.shearCLM (T.pl.xi k t) + (Mgrad T (k + 1) t - Mgrad T k t))
                  (perp (unitVec (T.pl.xiN k t)))))) *
          (T.pl.khat k t / T.pl.khat k (T.pl.manStart (k + 1))))
        (Icc a' b') t := by
  intro t ht
  have hψ : T.pl.psi0 (k + 1) ≠ 0 :=
    ((SolutionConstruction.fan_sched NStar T.pl hT.toCore).pos k).1.ne'
  have hI : t ∈ T.pl.I k := ⟨(ha'.trans_le ht.1).le, (ht.2.trans_lt hb').le⟩
  have hD := hT.drive k t hI
  obtain ⟨-, -, -, hlev, hcap, -, hfl, -, -⟩ := hD
  have hmst : T.pl.manStart (k + 1) ≤ t := hms.trans ht.1
  have hne0 : T.pl.xiN k t ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hlev; exact lt_irrefl _ hlev
  have hkq : ∀ s, T.pl.khat k s = -inner ℝ (T.pl.xiN (k + 1) s) (perp (unitVec (T.pl.xiN k s))) :=
    fan_step_slow_aux_alg_khat T.pl k
  have hq : inner ℝ (T.pl.xiN (k + 1) t) (perp (unitVec (T.pl.xiN k t))) < 0 := by
    have h : 0 < T.pl.khat k t := by
      unfold TowerData.khat; rw [inner_smul_right]; exact mul_pos
          (inv_pos.2 (norm_pos_iff.2 hne0)) hlev
    rw [hkq] at h; linarith
  have hC7 : |T.pl.childC k t| ≤ 7 :=
    abs_le.2 ⟨by linarith [(hfl t ⟨hI.1, le_rfl⟩).2 hmst], hcap hmst⟩
  have hqne : inner ℝ (T.pl.xiN (k + 1) t) (perp (unitVec (T.pl.xiN k t))) ≠ 0 := hq.ne
  obtain ⟨hp, hq'⟩ := fan_step_slow_ring_s_unq_4_aux_pq_ode NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k
      hk a' b' ha' hb' t ht
  refine ⟨hq, hC7, ?_, ?_⟩
  · have hCfun : T.pl.childC k = fun s ↦
        -(T.pl.psi0 (k + 1) * inner ℝ (T.pl.xiN (k + 1) s) (unitVec (T.pl.xiN k s))) /
        inner ℝ (T.pl.xiN (k + 1) s) (perp (unitVec (T.pl.xiN k s))) :=
          funext (fan_step_slow_aux_alg_childC T.pl k)
    rw [hCfun]
    refine ((hp.neg).div hq' hq.ne).congr_deriv ?_
    simp only [Pi.neg_apply]
    (field_simp; ring)
  · by_cases hkm : T.pl.khat k (T.pl.manStart (k + 1)) = 0
    · have hρ0 : (fun s ↦ T.pl.khat k s / T.pl.khat k (T.pl.manStart (k + 1))) =
          fun _ ↦ (0 : ℝ) := by
        funext s; rw [hkm, div_zero]
      rw [hρ0, hkm, div_zero, mul_zero]
      exact hasDerivWithinAt_const _ _ _
    · have hρfun : (fun s ↦ T.pl.khat k s / T.pl.khat k (T.pl.manStart (k + 1))) =
          fun s ↦ (-1 / T.pl.khat k (T.pl.manStart (k + 1))) * inner ℝ (T.pl.xiN (k + 1) s)
            (perp (unitVec (T.pl.xiN k s))) := by
        cas
      rw [hρfun, fan_step_slow_aux_alg_childC T.pl k t, hkq t]
      refine (hq'.const_mul _).congr_deriv ?_
      field_simp

end SolutionConstruction
end Ring
end EulerBlowup
