/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.ParamConvolution
import EulerBlowup.Evolution.PDE.BackgroundRows.Propagators
import EulerBlowup.Layer.Stage.LayerForce

public import EulerBlowup.Tower.BaseRun.Prefix.Tower

/-!
# The prefix tower

Above a frequency threshold the prefix layer has the joint smoothness facts `PrefixJointFacts`
(`prefixJointFacts_ring`), so the prefix tower with centre at the origin is a regular run up to the
start of the manoeuvre (`base_exists_cell_prefixRegular`). On a base run the rate of the node
background of layer 1 is `√(κ_c A₀)` (`base_exists_cell_sigma`). The definitions of the prefix, its
kinematics and `prefixSmoothFacts_ring` are in `EulerBlowup.Tower.BaseRun.Prefix.Tower`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- Scalars of a tower with the base conditions: `ψ₀(1) = 0.45/√2 · (10⁵)^(-1/3)`,
`ϖ₀ = ψ₀(1) √10⁵`, the steering of layer 1, the manoeuvre start `L1free/√10⁵`, and `t_in(1) = 0`. -/
theorem base_drive_ring_s_cyl_5_aux_scalars {g : RingGeom} {Pr : Profiles} {Cg : ℝ → ℝ}
    {b : RingBaseParams g}
    (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b) :
    T'.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ∧
    T'.pl.varpiS 0 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1e5 ∧
    T'.pl.psi0Sched 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ∧
    (T'.pl.P 1).steer = 0.45 / Real.sqrt 2 ∧
    T'.pl.manStart 1 = T'.pl.base.firstFreeLength / Real.sqrt 1e5 ∧ T'.pl.tIn 1 = 0 := by
  have hκA : b.kapC * T'.pl.base.A0 = 1e5 := hB'.normalisation
  have hψ : T'.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 Layer.LayerParams.psi0; rw [hB'.steer1, hB'.units1, hκA]
  refine ⟨hψ, ?_, ?_, hB'.steer1, ?_, ?_⟩
  · unfold Tower.TowerData.varpiS; rw [hψ, chain_drive_man_budget_aux_Agrad0, hκA]
  · unfold Tower.TowerData.psi0Sched Tower.TowerData.steerSched Tower.Schedule.steerR
        Tower.TowerData.frakA
        Tower.TowerData.Aflat
    rw [ite_eq_left (by norm_num), chain_drive_man_budget_aux_Agrad0, hκA]
  · rw [hB'.manStart1, hκA]
  · change T'.pl.t 0 = 0; exact hB'.t_zero

/-- The axisymmetric velocity of the zero stream function vanishes. -/
theorem base_growingFacts_along_ring_s_pot_7_aux_vOfPsi_zero (g : RingGeom) (y : R2) :
    vOfPsi g (fun _ ↦ (0 : ℝ)) y = 0 := by
  change Ring3D.streamVel g.r₀ (fun _ ↦ (0 : ℝ)) y = 0
  unfold Ring3D.streamVel perpGrad pd
  simp

/-- The initial base layer `Gam0` is smooth. -/
private theorem base_exists_cell_prefixRegular_s_pot_0_aux_Gam0_smooth {g : RingGeom}
    (Pr : Profiles)
    (b : RingBaseParams g)
    (p : Tower.BaseParams) : ContDiff ℝ ∞ (b.Gam0 p Pr.f) := by
  have h1 : ContDiff ℝ ∞ (fun y : R2 ↦ y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have : b.Gam0 p Pr.f = fun y ↦ p.Theta0 * Real.sin (p.N0 * y 1) * Pr.f (b.ell0⁻¹ • y) := rfl
  rw [this]
  exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul h1))).mul
    (Pr.hf.smooth.smooth.comp (contDiff_const_smul _))

/-- Regularity cell of the base run: with the joint smoothness facts, the prefix tower with centre
at the origin is a regular run up to the manoeuvre start. -/
theorem base_exists_cell_prefixRegular (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (χ₀ : R2 → ℝ) (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5)
    (Λ₁ : ℝ)
    (hJ : PrefixJointFacts Kop Pr χ₀ b p Λ₁ hnorm) :
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ (fun _ ↦ 0)).RunRegular 0
      ((basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ (fun _ ↦ 0)).pl.manStart 1) := by
  set T : TowerData g b.kapC Pr :=
    basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ (fun _ ↦ 0)
  have hκA : 0 < b.kapC * p.A0 := by rw [hnorm]; norm_num
  have hσ : 0 < Real.sqrt (b.kapC * p.A0) := Real.sqrt_pos.2 hκA
  have hτ : 0 < p.firstFreeLength / Real.sqrt (b.kapC * p.A0) := div_pos p.firstFreeLength_pos hσ
  have hms : T.pl.manStart 1 = p.firstFreeLength / Real.sqrt (b.kapC * p.A0) := rfl
  have ht0 : T.pl.t 0 = 0 := by simp [T, basePrefixTower]
  have ht1 : T.pl.t 1 = p.firstFreeLength / Real.sqrt (b.kapC * p.A0) + 1 := by
    simp [T, basePrefixTower]
  have htIn : ∀ i, i ≤ 1 → T.pl.tIn i = 0 := by
    intro i hi
    interval_cases i <;> simp [T, basePrefixTower, Tower.TowerData.tIn]
  have hxc : ∀ t, T.xc t = 0 := fun _ ↦ rfl
  have hnode : ∀ m t, T.node m t = 0 := fun _ _ ↦ rfl
  have hvSt : ∀ t y, T.vSt t y = 0 := fun _ _ ↦ rfl
  have homSt : ∀ t, T.omSt t = fun _ ↦ 0 := fun _ ↦ rfl
  have hGam : T.GamBar = b.GamBar := rfl
  have huL0 : ∀ t x, T.pl.uL 0 t x = 0 := fun t x ↦ by simp [T, basePrefixTower]
  have homL0 : ∀ t x, T.pl.omL 0 t x = 0 := fun t x ↦ by simp [T, basePrefixTower]
  have hθL0 : ∀ t x, T.pl.θL 0 t x = b.Gam0 p Pr.f x := fun t x ↦ by
    simp [T, basePrefixTower, RingBaseParams.Gam0]
  have huL1 : ∀ t x, T.pl.uL 1 t x = Layer.vLayer Kop Pr (prefixP1 b p Λ₁ hnorm)
      (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) p.N0 χ₀ t x :=
        fun t x ↦ by
    simp [T, basePrefixTower]
  have homL1 : ∀ t x, T.pl.omL 1 t x = Layer.omegaLayerR Pr (prefixP1 b p Λ₁ hnorm)
      (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) p.N0 χ₀ t x :=
        fun t x ↦ by
    simp [T, basePrefixTower]
  have hθL1 : ∀ t x, T.pl.θL 1 t x = Layer.gamLayer Pr (prefixP1 b p Λ₁ hnorm)
      (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) p.N0 t x :=
        fun t x ↦ by
    simp [T, basePrefixTower]
  obtain ⟨hJθ, hJω, hJv, hJadm⟩ := hJ
  have hX1 : ∀ t x, T.pl.X 1 t x = x 0 := fun _ _ ↦ rfl
  have hxi1 : ∀ t, T.pl.xi 1 t = T.pl.N 1 • (e 0 : R2) := fun t ↦ by
    change T.pl.N 1 • T.pl.xiN 1 t = _
    rw [base_prefix_data_ring_aux_xiN1 T.pl t (hX1 t)]
  obtain ⟨-, -, hGsm, -, -, -⟩ := backgroundRowsRing_above_s_unq_3_aux_GamBar g b 0
  have hG0 := base_exists_cell_prefixRegular_s_pot_0_aux_Gam0_smooth Pr b p
  have hAdm0 := Layer.admSrc_const_zero g.r₀
  have hR₀ := g.R₀_pos
  exact
    { uL := by
        intro m hm
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
        · exact contDiffOn_const.congr (fun z _ ↦ huL0 z.1 z.2)
        · have hset :
              {z : ℝ × R2 | z.1 ∈ Icc (T.pl.tIn 1) (T.pl.manStart 1) ∧
                z.2 ∈ Layer.halfPlaneN g (T.xc z.1)} =
              Icc 0 (p.firstFreeLength / Real.sqrt (b.kapC * p.A0)) ×ˢ
                Layer.halfPlaneN g 0 := by rfl
          rw [hset]
          exact hJv.congr (fun z _ ↦ huL1 z.1 z.2)
      omL := by
        intro m hm
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
        · exact contDiffOn_const.congr (fun z _ ↦ homL0 z.1 z.2)
        · rw [htIn 1 le_rfl, hms]
          exact hJω.congr (fun z _ ↦ homL1 z.1 z.2)
      thL := by
        intro m hm
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
        · exact (hG0.comp contDiff_snd).contDiffOn.congr (fun z _ ↦ hθL0 z.1 z.2)
        · rw [htIn 1 le_rfl, hms]
          exact hJθ.congr (fun z _ ↦ hθL1 z.1 z.2)
      vSt := contDiffOn_const.congr (fun z _ ↦ hvSt z.1 z.2)
      omSt := contDiffOn_const.congr (fun z _ ↦ by rw [homSt z.1])
      gamBar := by rw [hGam]; exact hGsm
      site := contDiffOn_const.congr (fun t _ ↦ hxc t)
      siteOK := fun u _ ↦ by rw [hxc, norm_zero]; linarith
      nodes := fun m _ ↦ contDiffOn_const.congr (fun t _ ↦ hnode m t)
      nodesOK := fun m _ u _ ↦ by rw [hnode, norm_zero]; linarith
      xi := by
        intro m hm1 hm2
        obtain rfl : m = 1 := le_antisymm hm2 hm1
        exact continuousOn_const.congr (fun t _ ↦ hxi1 t)
      tIn_nonneg := fun i hi ↦ by rw [htIn i hi]
      tIn_mono := fun i j hij hj ↦ by rw [htIn i (hij.trans hj), htIn j hj]
      t_next := by linarith
      adm := by
        intro m hm t ht
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
        · have : (fun y : R2 ↦ T.pl.omL 0 t (y - T.xc t)) = fun _ ↦
              (0 : ℝ) := funext fun y ↦ homL0 _ _
          rw [this]; exact hAdm0
        · have hfun : (fun y : R2 ↦ T.pl.omL 1 t (y - T.xc t)) =
              Layer.omegaLayerR Pr (prefixP1 b p Λ₁ hnorm)
              (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) p.N0 χ₀ t :=
            funext fun y ↦ by rw [hxc, sub_zero, homL1]
          rw [hfun]
          rw [htIn 1 le_rfl, hms] at ht
          exact hJadm t ht
      admSt := fun t _ ↦ by rw [homSt]; exact hAdm0
      X2 := by
        intro m hm1 hm2
        obtain rfl : m = 1 := le_antisymm hm2 hm1
        have : (fun z : ℝ × R2 ↦ T.pl.X 1 z.1 z.2) = fun z ↦ z.2 0 := rfl
        rw [this]
        exact ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp
            contDiff_snd).contDiffOn }

/-- With the base conditions the flat amplitude of layer 1 is `A₀`. -/
private theorem base_exists_cell_sigma_aux_Aflat4 {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b) : T'.pl.Aflat4 1 = T'.pl.base.A0 := by
  have ht0 : T'.pl.t 0 = 0 := hB'.t_zero
  have htIn : T'.pl.tIn 1 = 0 := ht0
  have hθ0 : T'.pl.θL 0 (T'.pl.tIn 1) = fun x ↦ b.Gam0 T'.pl.base Pr.f x := by
    rw [htIn]; funext x; exact hB'.gam0_init x
  have hnear := base_prefix_data_ring_aux_Gam0_near Pr b T'.pl.base
  have hTh : (T'.pl.bg 1 (T'.pl.tIn 1)).Th (T'.pl.tIn 1) = fun x ↦ b.Gam0 T'.pl.base Pr.f x := by
    funext x
    change T'.pl.Thlt 1 (min (T'.pl.tIn 1) (T'.pl.tIn 1)) x = _
    unfold Tower.TowerData.Thlt
    rw [Finset.sum_range_one, min_self, hθ0]
  unfold Tower.TowerData.Aflat4 Tower.TowerData.Glt Layer.Background.G
  rw [hTh, base_prefix_data_ring_aux_pd_core T'.pl.base _ 0 hnear 0,
      base_prefix_data_ring_aux_pd_core T'.pl.base _ 0 hnear 1]
  have hΘN : T'.pl.base.Theta0 * T'.pl.base.N0 = -T'.pl.base.A0 := by
    have := T'.pl.base.N0_pos; unfold Tower.BaseParams.Theta0; field_simp
  have : ((T'.pl.base.Theta0 * T'.pl.base.N0 * (e 0 : R2) 1) • (e 0 : R2) +
      (T'.pl.base.Theta0 * T'.pl.base.N0 * (e 1 : R2) 1) • (e 1 : R2)) =
        (-T'.pl.base.A0) • e 1 := by
    rw [hΘN]; ext i; fin_cases i <;> simp [e]
  rw [this, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (lt_of_lt_of_le one_pos T'.pl.base.A0_ge)]
  simp [e, PiLp.norm_single]

/-- On a base run the rate of the node background of layer 1 is `√(κ_c A₀)`. -/
theorem base_exists_cell_sigma (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (T₀ : TowerData g b.kapC Pr) (μδ ρ κδ Kφ : ℝ) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      ∀ s ∈ Icc 0 t₁, (T'.nbg 1 s).sigma b.kapC = Real.sqrt (b.kapC * T'.pl.base.A0) := by
  intro T' c t₁ hF s hs
  have hrun := hF.pre.run
  have hB' := hF.pre.baseOK
  have ht0 : T'.pl.t 0 = 0 := hB'.t_zero
  have htIn : T'.pl.tIn 1 = 0 := ht0
  have ht₁ : 0 ≤ t₁ := hs.1.trans hs.2
  have hkin : T'.NodeKinematics 0 t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hins : T'.node 1 (T'.pl.tIn 1) = T'.xc (T'.pl.tIn 1) :=
    hkin.insert 1 le_rfl le_rfl (by rw [htIn]; exact ht₁)
  have hxc0 : T'.xc (T'.pl.tIn 1) = 0 := by rw [htIn]; exact hB'.xc_zero
  have hR := g.R₀_pos
  have hGnear : T'.GamBar =ᶠ[𝓝 (0 : R2)] fun _ ↦ b.Gbar0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : R2) (by positivity : 0 < g.R₀ / 2)] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [hB'.GamBar_eq]
    change b.Gbar0 * b.η ‖x‖ = b.Gbar0
    rw [b.η_one _ hx.le, mul_one]
  have hcoreF : fderiv ℝ T'.GamBar (T'.xc (T'.pl.tIn 1)) = 0 := by
    rw [hxc0, hGnear.fderiv_eq]; exact fderiv_const_apply _
  have hGam : DifferentiableAt ℝ T'.GamBar (T'.xc (T'.pl.tIn 1)) := by
    rw [hxc0]; exact (hGnear.differentiableAt_iff).2 (differentiableAt_const _)
  have hθ0 : T'.pl.θL 0 (T'.pl.tIn 1) = fun x ↦ b.Gam0 T'.pl.base Pr.f x := by
    rw [htIn]; funext x; exact hB'.gam0_init x
  have hnear := base_prefix_data_ring_aux_Gam0_near Pr b T'.pl.base
  have hdiff : ∀ i < 1, DifferentiableAt ℝ (T'.pl.θL i (T'.pl.tIn 1)) 0 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [hθ0]
    refine (hnear.differentiableAt_iff).2 ?_
    have h1 : DifferentiableAt ℝ (fun x : R2 ↦ x 1) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).differentiableAt
    exact ((h1.const_mul _).sin.const_mul _).const_add _
  have hK0e := K0e_nbg_Aflat T' 1 s (by rw [htIn]; exact hs.1) hcoreF hGam hdiff hins
  rw [hK0e.2.1, base_exists_cell_sigma_aux_Aflat4 Cg b T' hB']

/-- The velocity law applied to a jointly smooth family of sources supported in `R₀/2` is jointly
smooth on the half-plane. -/
private theorem prefixJointFacts_ring_s_pr_2_aux_KN0 {g : RingGeom} (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (a b : ℝ) (hab : a < b)
    (f : ℝ → R2 → ℝ) (hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ univ))
    (hfs : ∀ t ∈ Icc a b, tsupport (f t) ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ KN Kop 0 (f z.1) z.2) (Icc a b ×ˢ Layer.halfPlaneN g 0) := by
  have hR : g.R₀ / 2 < g.r₀ := by linarith [g.R₀_le, g.r₀_pos, g.R₀_pos]
  have hOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 (z.2 - 0)) (Icc a b ×ˢ univ) := by
    simp only [sub_zero]; exact hf
  have hOs : ∀ t ∈ Icc a b, tsupport (fun y ↦ f t (y - 0)) ⊆
      Metric.closedBall (0 : R2) (g.R₀ / 2) := by
    intro t ht; simp only [sub_zero]; exact hfs t ht
  have hKf := Layer.pjw_s_pot_6_aux2_K_closed_era g.r₀ Kop hK a b (g.R₀ / 2) hab hR
      (fun t y ↦ f t (y - 0)) hOm hOs
  have hnode : g.NodeOK 0 := by
    change ‖(0 : R2)‖ ≤ g.R₀ / 2; rw [norm_zero]; linarith [g.R₀_pos]
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (z.1, (0 : R2) + z.2))
      (Icc a b ×ˢ Layer.halfPlaneN g 0) :=
    (contDiffOn_fst.prodMk (contDiffOn_const.add contDiffOn_snd))
  have hmaps : MapsTo (fun z : ℝ × R2 ↦ (z.1, (0 : R2) + z.2)) (Icc a b ×ˢ Layer.halfPlaneN g 0)
      (Icc a b ×ˢ Ring3D.halfPlane g.r₀) :=
    fun z hz ↦ ⟨hz.1, ((Layer.FgParts_reg_ring_aux_hp g 0 hnode).2.2.2.2 z.2).mp hz.2⟩
  exact hKf.comp h2 hmaps

/-- The integral of a family with uniformly bounded support, `t ↦ ∫ F t`, is smooth. -/
private theorem prefixJointFacts_ring_s_pr_2_aux_corr (a b ρ : ℝ) (hab : a < b) (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ))
    (hsupp : ∀ t ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → F t x = 0) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ y, F t y) (Icc a b) := by
  have hker := Kit.paramKernel_contDiffOn (P := ℝ) (E := ℝ) (Icc a b) (convex_Icc a b) isClosed_Icc
    (uniqueDiffOn_Icc hab) (fun _ ↦ (1 : ℝ)) (locallyIntegrable_const 1) F ρ hF hsupp
  have hι : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ((t, (0 : R2)) : ℝ × R2)) (Icc a b) :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have h := hker.comp hι (fun t ht ↦ ⟨ht, mem_univ _⟩)
  refine h.congr (fun t _ ↦ ?_)
  change ∫ y, F t y = ∫ y, (1 : ℝ) • F t (0 - y)
  simp only [one_smul, zero_sub]
  exact (integral_neg_eq_self (fun y ↦ F t y) volume).symm

/-- Under the recipe hypotheses with phase `x₀`, the swirl layer and the vorticity pieces are
jointly smooth. -/
private theorem prefixJointFacts_ring_s_pr_2_aux_pieces (Pr : Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : Layer.RecipeHyp p R K Nprev Cg)
    (hX : ∀ t x, R.X t x = x 0) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.gamLayer Pr p R Nprev z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.omegaPiecesR Pr p R Nprev z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := by
  have hXj : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ R.X z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) := by
    have h0 : ContDiff ℝ ∞ (fun v : R2 ↦ v 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
    exact (h0.comp contDiff_snd).contDiffOn.congr fun z _ ↦ hX z.1 z.2
  have hph : ∀ (l : ℕ) (q : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.Pres2.phase R.X p.N l q z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) := by
    intro l q
    unfold Layer.Pres2.phase
    exact (contDiffOn_const.mul hXj).add contDiffOn_const
  have hreal : ∀ j, 1 ≤ j →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        Layer.Pres2.realTh R.X p.N (Layer.piece Pr p R Nprev j) z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        Layer.Pres2.realOm R.X p.N (Layer.piece Pr p R Nprev j) z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) := by
    intro j hj
    have hco := Layer.piece_jointSmooth_ring Pr p.β Cg p rfl R K Nprev hH j hj
    constructor
    · unfold Layer.Pres2.realTh
      refine ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦ ?_
      exact (hco l q).1.mul (Real.contDiff_sin.comp_contDiffOn (hph l q))
    · unfold Layer.Pres2.realOm
      refine ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦ ?_
      exact (hco l q).2.1.mul (Real.contDiff_cos.comp_contDiffOn (hph l q))
  constructor
  · unfold Layer.gamLayer Layer.gamUpTo
    exact ContDiffOn.sum fun j _ ↦ (hreal (j + 1) (Nat.le_add_left 1 j)).1
  · unfold Layer.omegaPiecesR Layer.omUpTo
    exact ContDiffOn.sum fun j _ ↦ (hreal (j + 1) (Nat.le_add_left 1 j)).2

/-- The vorticity layer is jointly smooth and supported in `R₀/2` when its pieces vanish outside
`R₀/2`. -/
private theorem prefixJointFacts_ring_s_pr_2_aux_omega (Pr : Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (Nprev : ℝ) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (hab : B.tIn < B.τ)
    (hOmP : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.omegaPiecesR Pr p R Nprev z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ))
    (hvan0 : ∀ t ∈ Icc B.tIn B.τ, ∀ y ∉ Metric.closedBall (0 : R2) (g.R₀ / 2),
      Layer.omegaPiecesR Pr p R Nprev t y = 0) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.omegaLayerR Pr p R Nprev χ₀ z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) ∧
    ∀ t ∈ Icc B.tIn B.τ, tsupport (Layer.omegaLayerR Pr p R Nprev χ₀ t) ⊆
      Metric.closedBall (0 : R2) (g.R₀ / 2) := by
  have hcorr : ContDiffOn ℝ ∞ (Layer.corrCoeffR (Layer.omegaPiecesR Pr p R Nprev))
      (Icc B.tIn B.τ) := by
    change ContDiffOn ℝ ∞ (fun t ↦ -(∫ x, Layer.omegaPiecesR Pr p R Nprev t x)) (Icc B.tIn B.τ)
    exact (prefixJointFacts_ring_s_pr_2_aux_corr B.tIn B.τ (g.R₀ / 2) hab
        (Layer.omegaPiecesR Pr p R Nprev) hOmP hvan0).neg
  constructor
  · unfold Layer.omegaLayerR Layer.omegaCorrected
    have hc : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        Layer.corrCoeffR (Layer.omegaPiecesR Pr p R Nprev) z.1)
        (Icc B.tIn B.τ ×ˢ univ) :=
      hcorr.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1
    have hχz : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χ₀ z.2) (Icc B.tIn B.τ ×ˢ univ) :=
      hχ.smooth.comp_contDiffOn contDiffOn_snd
    exact hOmP.add (hc.mul hχz)
  · intro t ht
    have hω0 : ∀ y ∉ Metric.closedBall (0 : R2) (g.R₀ / 2),
        Layer.omegaLayerR Pr p R Nprev χ₀ t y = 0 := by
      intro y hy
      have h1 := hvan0 t ht y hy
      have h2 : χ₀ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
          hy (Metric.ball_subset_closedBall (hχ.supp h))
      change Layer.omegaPiecesR Pr p R Nprev t y +
          Layer.corrCoeffR (Layer.omegaPiecesR Pr p R Nprev) t * χ₀ y = 0
      rw [h1, h2, mul_zero, add_zero]
    exact closure_minimal (fun y hy ↦ by_contra fun h ↦ hy (hω0 y h)) Metric.isClosed_closedBall

/-- Under the recipe hypotheses with phase `x₀` and point at the origin, the swirl, vorticity and
velocity layers are jointly smooth and the vorticity is an admissible source. -/
private theorem prefixJointFacts_ring_s_pr_2_aux_generic (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (p : Layer.LayerParams) {κ : ℝ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : Layer.RecipeHyp p R K Nprev Cg)
    (hX : ∀ t x, R.X t x = x 0) (hxc : ∀ t, B.xc t = 0) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.gamLayer Pr p R Nprev z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.omegaLayerR Pr p R Nprev χ₀ z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.vLayer Kop Pr p R Nprev χ₀ z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Layer.halfPlaneN g 0) ∧
    ∀ t ∈ Icc B.tIn B.τ, Ring3D.AdmSrc g.r₀ (Layer.omegaLayerR Pr p R Nprev χ₀ t) := by
  have hab : B.tIn < B.τ := hH.wf.tIn_lt
  obtain ⟨hGam, hOmP⟩ := prefixJointFacts_ring_s_pr_2_aux_pieces Pr p R K Nprev Cg hH hX
  have hvan0 : ∀ t ∈ Icc B.tIn B.τ, ∀ y ∉ Metric.closedBall (0 : R2) (g.R₀ / 2),
      Layer.omegaPiecesR Pr p R Nprev t y = 0 :=
    fun t ht ↦ (Layer.layer_contDiff_eq_zero_off g Pr p R K Nprev Cg hH t ht).2.2
  obtain ⟨hOm, hsuppOm⟩ := prefixJointFacts_ring_s_pr_2_aux_omega Pr p R Nprev χ₀ hχ hab hOmP hvan0
  have hKN := prefixJointFacts_ring_s_pr_2_aux_KN0 Kop hK B.tIn B.τ hab
      (Layer.omegaLayerR Pr p R Nprev χ₀) hOm hsuppOm
  have hV : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.vLayer Kop Pr p R Nprev χ₀ z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Layer.halfPlaneN g 0) := by
    have e : (fun z : ℝ × R2 ↦ Layer.vLayer Kop Pr p R Nprev χ₀ z.1 z.2) =
        fun z : ℝ × R2 ↦ KN Kop (B.xc z.1) (Layer.omegaLayerR Pr p R Nprev χ₀ z.1) z.2 := rfl
    rw [e]; simp only [hxc]; exact hKN
  have hadm : ∀ t ∈ Icc B.tIn B.τ, Ring3D.AdmSrc g.r₀ (Layer.omegaLayerR Pr p R Nprev χ₀ t) := by
    intro t ht
    have hts := hsuppOm t ht
    have hω : ContDiff ℝ ∞ (Layer.omegaLayerR Pr p R Nprev χ₀ t) :=
      (prefixSmoothFacts_ring_s_tr_3_aux_generic g Pr Kop hK χ₀ hχ p R K
        Nprev Cg hH t ht (hxc t)).2.1
    refine ⟨hω, HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : R2) (g.R₀ / 2))
      (subset_tsupport _ |>.trans hts), hts.trans fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have h1 : |y 1| ≤ ‖y‖ := by have h := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at h
    change -g.r₀ < y 1
    have := neg_abs_le (y 1); linarith [g.R₀_le, g.r₀_pos]
  exact ⟨hGam, hOm, hV, hadm⟩

/-- Above a frequency threshold, the prefix layer has the joint smoothness facts
`PrefixJointFacts`. -/
theorem prefixJointFacts_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (b : RingBaseParams g) :
    ∃ Njt : ℝ, ∀ (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5),
      Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 →
      ∀ Λ₁ : ℝ, Njt ≤ (prefixP1 b p Λ₁ hnorm).N → PrefixJointFacts Kop Pr χ₀ b p Λ₁ hnorm := by
  refine ⟨max (Real.exp (Real.exp 1))
      (((10 / (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)))) /
        Layer.ell0Ring g (10 / (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)))) 1) ^ (40 :
          ℕ)), fun p hnorm hN0 Λ₁ hN ↦ ?_⟩
  have hN0' : 1 ≤ p.N0 := by
    have h : Real.sqrt (1e5 : ℝ) / 2 ≤ p.N0 := by rw [← hnorm]; exact hN0
    have h4 : (2 : ℝ) ≤ Real.sqrt 1e5 := by cega
    linarith
  obtain ⟨hNe, hNℓ⟩ := prefixSmoothFacts_ring_s_tr_3_aux_threshold g b p hnorm Λ₁ hN
  obtain ⟨K, Cg, -, -, -, -, -, hH⟩ :=
    prefixSmoothFacts_ring_s_tr_3_aux_recipeHypPkg g Pr b p hnorm hN0' Λ₁ hNe hNℓ
  obtain ⟨hX, -⟩ := base_prefix_data_ring_aux_kinfacts Pr b p (prefixP1 b p Λ₁ hnorm)
    (prefixP1_M_pos b p Λ₁ hnorm) (prefixBg Pr b p) rfl rfl rfl rfl
    (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) rfl rfl rfl rfl
  exact prefixJointFacts_ring_s_pr_2_aux_generic g Pr Kop hK χ₀ hχ _ _ K _ Cg hH hX fun _ ↦ rfl

end EulerBlowup.Ring.Tower
