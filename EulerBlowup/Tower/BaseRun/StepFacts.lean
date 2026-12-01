/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.StageStep.NextStage.RecipeRow.RecipeHyps
import EulerBlowup.Tower.BaseRun.Prefix

public import EulerBlowup.Tower.BaseRun.StepFacts.StepConstants

/-!
# Jet cells of the base run

Along every base run with the steering, shear and node bounds there is `K_X` bounding the phase
jets of every recipe of layer 1 (`base_exists_cell_KX`), and the higher jets of the node background
velocity of layer 1 are bounded (`base_exists_cell_bgUjets1`). The kinematic bounds and
`denEps_exists` are in `EulerBlowup.Tower.BaseRun.StepFacts.Kinematics`, and the step facts
`base_stepFacts_ring` are in `EulerBlowup.Tower.BaseRun.StepFacts.StepConstants`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- Jet cell of the base run: there is `K_X` bounding the phase jets of every recipe of layer 1
along every base run with the steering, shear and stretch bounds. -/
theorem base_exists_cell_KX (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀)) (N₀ A₀ : ℝ) :
    ∃ KX : ℝ, ∀ (p : Tower.BaseParams), p.N0 = N₀ → p.A0 = A₀ → b.kapC * p.A0 = 1e5 →
    Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 → 3e4 ≤ p.N0 * g.r₀ →
    2 ≤ p.firstFreeLength → ∀ (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ),
      T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ →
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → c.D ≤ rbD2 → T'.RunRegular 0 t₁ →
      t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (ρ : ℝ), (0 ≤ ρ ∧ 4 * ρ ≤ g.R₀) → (4 * ρ ≤ b.ell0) →
      (∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ ∧ T'.dTot 0 u ≤ ρ ∧ ‖T'.node 1 u‖ ≤ ρ ∧ ‖T'.nodeRel 1 u‖ ≤ ρ ∧
        |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ) →
      (∀ s ∈ Ioc 0 t₁, (∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ 1 ∧ |(T'.nbg 1 s).imu u| ≤ 1 * s) ∧
        ContinuousOn (T'.nbg 1 s).mu (Icc 0 s)) →
      (∀ s ∈ Icc 0 t₁, (DifferentiableAt ℝ T'.pl.ψ s ∧ |deriv T'.pl.ψ s| ≤ 1) ∧
        |T'.pl.Om0 s| ≤ 33 / 10 * Real.sqrt (b.kapC * T'.pl.base.A0) ∧
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN 1 s‖ ∧ ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1)) →
      ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R → ∀ u ∈ Icc 0 s, ‖R.Xt u‖ ≤ KX := by
  set Mb : ℕ := (Evolution.Tower.pNorm (1 / 80)).M with hMb
  obtain ⟨σb, hσb⟩ : ∃ x : ℝ, x = Real.sqrt 1e5 := ⟨_, rfl⟩
  obtain ⟨ψb, hψb⟩ : ∃ x : ℝ, x = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := ⟨_, rfl⟩
  have hψbpos : 0 < ψb := by rw [hψb]; positivity
  have hσbpos : 0 < σb := by rw [hσb]; exact Real.sqrt_pos.2 (by norm_num)
  obtain ⟨Tman, hTmandef⟩ : ∃ x : ℝ, x = 4 / (ψb * σb) := ⟨_, rfl⟩
  have hTman0 : 0 ≤ Tman := by rw [hTmandef]; positivity
  set ρv : ℝ := min (b.ell0 / 4) (g.R₀ / 4) with hρv
  have hρv0 : 0 ≤ ρv := by
    rw [hρv]; exact le_min (by linarith [b.ell0_pos]) (by linarith [g.R₀_pos])
  have hρvR : 4 * ρv ≤ g.R₀ := by rw [hρv]; linarith [min_le_right (b.ell0 / 4) (g.R₀ / 4)]
  have hcore : ∀ y : R2, ‖y‖ ≤ 2 * ρv → Pr.f (b.ell0⁻¹ • y) = 1 := by
    intro y hy
    refine Pr.hf.eq_one _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 b.ell0_pos)]
    rw [inv_mul_le_iff₀ b.ell0_pos]
    linarith [min_le_left (b.ell0 / 4) (g.R₀ / 4)]
  obtain ⟨KJ, hKJ0, hKJ⟩ :=
    base_velocity_siteJets_ring Pr Cg b N₀ A₀ Kop hK χ₀ hχ η Mb ρv hρv0 hρvR hcore
  obtain ⟨KX, γΦ, KD, CR, _, -, -, -, hkinK⟩ :=
    base_stepFacts_aux_kin_ring Pr Cg b N₀ A₀ Kop hK χ₀ hχ η hη hηb Mb KJ Tman hKJ0 hTman0
      (g.R₀ / 4) (by linarith)
  refine ⟨KX, ?_⟩
  intro p hpN hpA _ _ _ _ T₀ Λ₁ hT₀ T' c t₁ hrun hB' _ hreg hhor hag ρ hρ hρℓ hconf hμ
      hdrv s hs R hR u hu
  obtain ⟨γR, -, -, hkinall⟩ := hkinK 1 zero_le_one le_rfl p hpN hpA
  have hB₀ : T₀.BaseOKRing Cg b := hT₀.baseOK
  have hbp : T₀.pl.base = p := hT₀.base
  have hA : T₀.AgreesUpTo T' 0 := hrun.1
  have hbase' : T'.pl.base = p := hA.pl.base.trans hbp
  obtain ⟨-, hϖT, -, -, -, htIn'⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hβ' : (T'.pl.P 1).β = 1 / 80 := hB'.beta1
  have hM : (T'.pl.P 1).M = Mb := by
    rw [hMb]; unfold LayerParams.M Evolution.Tower.pNorm;
        rw [dite_eq_left ⟨by norm_num, le_rfl⟩, hβ']
  have hs0 : 0 < s := hs.1
  have hst : s ≤ t₁ := hs.2
  have hTmanϖ : 4 / T'.pl.varpiS 0 = Tman := by rw [hTmandef, hϖT, hψb, hσb]
  have hmsEq : T'.pl.manStart 1 = T₀.pl.manStart 1 := by
    rw [hB'.manStart1, hB₀.manStart1, hbase', hbp]
  have hsT : s ≤ T₀.pl.manStart 1 + Tman := by rw [← hmsEq, ← hTmanϖ]; exact hst.trans hhor
  have hregS : T'.RunRegular 0 s := hreg.mono hst
  have ht00 : T₀.pl.t 0 = 0 := hB₀.t_zero
  have hβ01 : (T₀.pl.P 1).β = 1 / 80 := hB₀.beta1
  have hrun0' : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c
      (T₀.pl.P 1).β (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev t₁ := by rw [hβ01]; exact hrun
  have hdiffs : DifferentiableAt ℝ T'.pl.ψ s := (hdrv s ⟨hs0.le, hst⟩).1.1
  have hrunS := Tower.isPartialRun_restrict Kop hK χ₀ hχ η T₀ T' b 0 c t₁ s hrun0'
    (Set.subsingleton_of_forall_eq 0 (fun i hi ↦ Nat.le_zero.mp hi) |>.monotoneOn _)
      (by change 0 ≤ T₀.pl.t 0; rw [ht00])
    ⟨by change T₀.pl.t 0 ≤ s; rw [ht00]; exact hs0.le, hst⟩ hdiffs
  rw [hβ01] at hrunS
  have hagS : Evolution.RunsAgreeUpTo T₀ T' 0 (min s (T₀.pl.manStart 1)) :=
    base_nodes_ring_aux_agree_mono T₀ T' 0 hag (min_le_min_right _ hst)
  have hms₀ : T₀.pl.manStart 1 = p.firstFreeLength / Real.sqrt (b.kapC * p.A0) := by
    rw [hB₀.manStart1, hbp]
  have hfrz := prefix_frozen_transport g Pr Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ T' s hagS
  have hholdm : ∀ t' ∈ Icc 0 (min s (T₀.pl.manStart 1)), (∀ x, T'.pl.X 1 t' x = x 0) ∧
      (∀ s' ∈ Icc 0 (min s (T₀.pl.manStart 1)), T'.pl.Phi 1 t' s' = ContinuousLinearMap.id ℝ R2) :=
    fun t' ht' ↦ ⟨(hfrz t' ht').1, (hfrz t' ht').2.1⟩
  have hholdRm : ∀ u' ∈ Icc 0 (min s (T₀.pl.manStart 1)), ∀ s' ∈ Icc 0 (min s (T₀.pl.manStart 1)),
      T'.pl.Rhat 1 u' s' = Tower.hypRot (Real.sqrt (b.kapC * p.A0) * (u' - s')) :=
    fun u' hu' s' hs' ↦ (hfrz u' hu').2.2 s' hs'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hψsmS, -, -, -, -, -, hNKS, -⟩ := id hrunS
  obtain ⟨hc00, hcOff⟩ := base_stepFacts_ring_s_pot_4_aux_basePhaseOff T' s hψsmS.continuousOn
      hNKS.centre_cont
  have hbN0 : T'.pl.base.N0 = N₀ := by rw [hbase']; exact hpN
  have hbA0 : T'.pl.base.A0 = A₀ := by rw [hbase']; exact hpA
  obtain ⟨hjets, hG, hAfl⟩ :=
    hKJ T₀ T' c (1 / 80) s hrunS hB' hbN0 hbA0 htIn' hregS T'.basePhaseOff hc00 hcOff
    (fun t' ht' y ↦ (hB'.layer0 t' ht').1 y)
  have hρv' : ρ ≤ ρv := by rw [hρv]; exact le_min (by linarith [hρℓ]) (by linarith [hρ.2])
  have hρ4 : ρ ≤ g.R₀ / 4 := by linarith [hρ.2]
  have hjets' : ∀ t ∈ Icc 0 s, DifferentiableAt ℝ T'.pl.ψ t → (T'.nbg 1 s).U t 0 = 0 ∧
      ∀ (q : Fin 2) (a b' : ℕ), a + b' ≤ Mb → ContDiff ℝ ∞ (fun x ↦ (T'.nbg 1 s).U t x q) ∧
        |Analysis.mixedPartial a b' (fun x ↦ (T'.nbg 1 s).U t x q) 0| ≤
            KJ * (|deriv T'.pl.ψ t| + |T'.pl.Om0 t|) :=
    fun t ht hd ↦ hjets t ht (((hconf t ⟨ht.1, ht.2.trans hst⟩).1).trans hρv')
      (((hconf t ⟨ht.1, ht.2.trans hst⟩).2.2.1).trans hρv') hd
  have hA0b : 1 ≤ p.A0 := p.A0_ge
  have hG' : ∀ t ∈ Icc 0 s, ‖(T'.nbg 1 s).G t‖ ≤ p.A0 := fun t ht ↦ by
    rw [hpA]; exact hG t ht (((hconf t ⟨ht.1, ht.2.trans hst⟩).2.2.1).trans hρv')
  have hAf : 1 ≤ (T'.nbg 1 s).Aflat ∧ (T'.nbg 1 s).Aflat ≤ p.A0 := by
    rw [hAfl, ← hpA]; exact ⟨hA0b, le_rfl⟩
  have hnodek : ∀ t' ∈ Icc 0 s, ‖T'.node 1 t'‖ ≤ g.R₀ / 4 ∧ ‖T'.nodeRel 1 t'‖ ≤
      g.R₀ / 4 := fun t' ht' ↦
    ⟨((hconf t' ⟨ht'.1, ht'.2.trans hst⟩).2.2.1).trans hρ4,
      ((hconf t' ⟨ht'.1, ht'.2.trans hst⟩).2.2.2.1).trans hρ4⟩
  obtain ⟨hμs, hμc⟩ := hμ s hs
  have hdrvS : ∀ s' ∈ Icc 0 s, (DifferentiableAt ℝ T'.pl.ψ s' ∧ |deriv T'.pl.ψ s'| ≤ 1) ∧
      |T'.pl.Om0 s'| ≤ 33 / 10 * Real.sqrt (b.kapC * T'.pl.base.A0) ∧
      ((2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN 1 s'‖ ∧ ‖T'.pl.xiN 1 s'‖ ≤ 8 / T'.pl.psi0 1) :=
    fun s' hs' ↦ hdrv s' ⟨hs'.1, hs'.2.trans hst⟩
  obtain ⟨Rw, hRw, -, hkin⟩ :=
    hkinall T₀ T' c s hB' hbase' hM hs0 hsT hrunS hregS hagS hms₀ hholdm hholdRm hjets' hG' hAf
    hnodek hμs hμc hdrvS
  have huI : u ∈ Icc (T'.pl.tIn 1) s := by rw [htIn']; exact hu
  have hXw : ‖Rw.Xt u‖ ≤ KX := (hkin u huI).1
  have hXeq : Analysis.Poly.eval (R.Xt u) = Analysis.Poly.eval (Rw.Xt u) :=
    funext fun x ↦ (hR.X_eq u huI x).trans (hRw.X_eq u huI x).symm
  have hj : R.Xt u = Rw.Xt u := by
    rw [← Analysis.D3_1_jet_eval _ (R.Xt u), ← Analysis.D3_1_jet_eval _ (Rw.Xt u), hXeq]
  rw [hj]; exact hXw

/-- Background velocity jet cell: the higher jets (order 2 to `M`) of the node background velocity
of layer 1 are at most `P_bg` along base runs with the run facts. -/
theorem base_exists_cell_bgUjets1 (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (N₀ A₀ : ℝ) :
    ∃ Pbg : ℝ, 1 ≤ Pbg ∧ ∀ (p : Tower.BaseParams), p.N0 = N₀ → p.A0 = A₀ → b.kapC * p.A0 = 1e5 →
    Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 →
    3e4 ≤ p.N0 * g.r₀ → 2 ≤ p.firstFreeLength → ∀ (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ),
      T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ →
    ∀ (μδ ρ κδ Kφ : ℝ),
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      ∀ u ∈ Ioc (T'.pl.tIn 1) t₁, ∀ t ∈ Icc (T'.pl.tIn 1) u,
        (∀ i : ℕ, 2 ≤ i → i ≤ (T'.pl.P 1).M → Layer.hnormV i ((T'.nbg 1 u).U t) ≤ Pbg) ∧
        (∀ (m : Fin 2) (p q : ℕ), 2 ≤ p + q → p + q ≤ (T'.pl.P 1).M →
          |Analysis.vjet ((T'.nbg 1 u).U t) m p q| ≤ Pbg) := by
  classical
  set Mb : ℕ := (Evolution.Tower.pNorm (1 / 80)).M with hMb
  set ρv : ℝ := min (b.ell0 / 4) (g.R₀ / 4) with hρv
  have hρv0 : 0 ≤ ρv := by
    rw [hρv]; exact le_min (by linarith [b.ell0_pos]) (by linarith [g.R₀_pos])
  have hρvR : 4 * ρv ≤ g.R₀ := by rw [hρv]; linarith [min_le_right (b.ell0 / 4) (g.R₀ / 4)]
  have hcore : ∀ y : R2, ‖y‖ ≤ 2 * ρv → Pr.f (b.ell0⁻¹ • y) = 1 := by
    intro y hy
    refine Pr.hf.eq_one _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 b.ell0_pos)]
    rw [inv_mul_le_iff₀ b.ell0_pos]
    linarith [min_le_left (b.ell0 / 4) (g.R₀ / 4)]
  obtain ⟨KJ, hKJ0, hKJ⟩ :=
    base_velocity_siteJets_ring Pr Cg b N₀ A₀ Kop hK χ₀ hχ η Mb ρv hρv0 hρvR hcore
  set σ : ℝ := 1 + 33 / 10 * Real.sqrt 1e5 with hσ
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  set Pbg : ℝ := ((Mb : ℝ) + 1) * (KJ * σ) + 1 with hPbg
  have hKJσ : 0 ≤ KJ * σ := mul_nonneg hKJ0 hσ0
  have hP1 : 1 ≤ Pbg := by rw [hPbg]; nlinarith
  refine ⟨Pbg, hP1, ?_⟩
  intro p hN0 hA0 hnorm _ _ _ T₀ Λ₁ hT₀ μδ ρ κδ Kφ T' c t₁ hfacts u hu t ht
  have hB' := hfacts.pre.baseOK
  have hB₀ := hT₀.baseOK
  have hrun := hfacts.pre.run
  have hA := hrun.1
  have ht00 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have htIn : T'.pl.tIn 1 = 0 := by change T'.pl.t 0 = 0; exact hB'.t_zero
  have htIn0 : T₀.pl.tIn 1 = 0 := ht00
  have hbase : T'.pl.base = p := by rw [hA.pl.base, hT₀.base]
  have hN0' : T'.pl.base.N0 = N₀ := by rw [hbase, hN0]
  have hA0' : T'.pl.base.A0 = A₀ := by rw [hbase, hA0]
  have hβ' : (T'.pl.P 1).β = 1 / 80 := hB'.beta1
  have hM : (T'.pl.P 1).M = Mb := by
    rw [hMb]; unfold LayerParams.M Evolution.Tower.pNorm;
        rw [dite_eq_left ⟨by norm_num, le_rfl⟩, hβ']
  rw [htIn] at hu ht
  have hu0 : u ∈ Icc 0 t₁ := ⟨hu.1.le, hu.2⟩
  have hdiffu : DifferentiableAt ℝ T'.pl.ψ u := (hfacts.dpsi_le u hu0).1
  have hβ : (T₀.pl.P 1).β = 1 / 80 := hB₀.beta1
  have hrun' : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c
      (T₀.pl.P 1).β (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ := by
    grind
  have hru := Tower.isPartialRun_restrict Kop hK χ₀ hχ η T₀ T' b 0 c t₁ u hrun'
    (Set.subsingleton_of_forall_eq 0 (fun i hi ↦ Nat.le_zero.mp hi) |>.monotoneOn _) (by rw [htIn0])
    ⟨by rw [ht00]; exact hu.1.le, hu.2⟩ hdiffu
  have hregu : T'.RunRegular 0 u := hfacts.pre.regular.mono hu.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hψs, -, -, -, -, -, -, -⟩ := id hru
  have hψc : ContinuousOn T'.pl.ψ (Icc 0 u) := hψs.continuousOn
  have hxcc : ContinuousOn T'.xcDot (Icc 0 u) :=
    hfacts.pre.xcDot_cont.mono (Icc_subset_Icc_right hu.2)
  obtain ⟨hc0, hcder⟩ := base_stepFacts_ring_s_pot_4_aux_basePhaseOff T' u hψc hxcc
  obtain ⟨hU, -, -⟩ := hKJ T₀ T' c _ u hru hB' hN0' hA0' htIn hregu T'.basePhaseOff hc0 hcder
    (fun t' ht' y ↦ (hB'.layer0 t' ht').1 y)
  have ht0 : t ∈ Icc 0 t₁ := ⟨ht.1, ht.2.trans hu.2⟩
  obtain ⟨-, hxcρ, -, hn1ρ, -, -⟩ := hfacts.pre.conf t ht0
  have hρv' : ρ ≤ ρv := by
    rw [hρv]
    have h := hfacts.pre.core
    exact le_min (h.trans (min_le_left _ _))
        (by linarith [h.trans (min_le_left _ _), b.ell0_le, b.ell0_pos])
  have hdifft : DifferentiableAt ℝ T'.pl.ψ t := (hfacts.dpsi_le t ht0).1
  obtain ⟨-, hjets⟩ := hU t ⟨ht.1, ht.2⟩ (hxcρ.trans hρv') (hn1ρ.trans hρv') hdifft
  have hdψ : |deriv T'.pl.ψ t| ≤ 1 := (hfacts.dpsi_le t ht0).2
  have hOm : |T'.pl.Om0 t| ≤ 33 / 10 * Real.sqrt 1e5 := by
    have h := hfacts.om0_le t ht0
    rwa [hbase, hnorm] at h
  have hfac : |deriv T'.pl.ψ t| + |T'.pl.Om0 t| ≤ σ := by rw [hσ]; exact add_le_add hdψ hOm
  have hvj : ∀ (m : Fin 2) (p' q' : ℕ), p' + q' ≤ (T'.pl.P 1).M →
      |Analysis.vjet ((T'.nbg 1 u).U t) m p' q'| ≤ KJ * σ := by
    intro m p' q' hpq
    rw [hM] at hpq
    have h := (hjets m p' q' hpq).2
    exact h.trans (mul_le_mul_of_nonneg_left hfac hKJ0)
  have hMb1 : ∀ i : ℕ, i ≤ (T'.pl.P 1).M → ((i : ℝ) + 1) * (KJ * σ) ≤ Pbg := by
    intro i hi
    rw [hM] at hi
    have : (i : ℝ) ≤ Mb := by exact_mod_cast hi
    rw [hPbg]; nlinarith
  refine ⟨fun i _ hi ↦ ?_, fun m p' q' _ hpq ↦ (hvj m p' q' hpq).trans ?_⟩
  · exact (pdeR_row4_interval_form_s_asm_4_aux_hnormV_of_vjet i _ (KJ * σ) hKJσ
      (fun m p' q' hpq ↦ hvj m p' q' (hpq.trans hi))).trans (hMb1 i hi)
  · have := hMb1 0 (Nat.zero_le _); simp at this; linarith

end EulerBlowup.Ring.Tower
