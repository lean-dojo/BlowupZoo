/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsWired.Estimates
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsGen
public import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsNodeRel
public import EulerBlowup.SolutionConstruction.FanRing.ErrVBase.SiteRows

/-!
# Site rows from node rows

If the node rows of every layer are bounded, the sites of the ring tower have the rows
`SiteRowsRing` with one constant for all stages (`siteRows_of_nodeRows_ring`).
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

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- `ν |Theta| N^(-3β/2) ≤ Cθσ σ_flat` for each layer on later stages. -/
private theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_nuThetaSigma (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u)) :
    ∃ Cθσ : ℝ, 0 ≤ Cθσ ∧ ∀ k, 1 ≤ k → ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ T.pl.I k,
      T.pl.nu m * |T.pl.Theta m u| * T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) ≤
        Cθσ * T.pl.sigmaFlat m := by
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  refine ⟨8 * Real.sqrt 2 * Cs, by positivity, fun k hk m hm hmk u hu ↦ ?_⟩
  obtain ⟨hA0, -, -, -, hνΘ, -, -, -⟩ :=
    fanBridge_dict NStar Cr Cg K hK χ₀ hχ η T hT hCrle hcore k hk m hm hmk u hu
  have hNm0 : 0 < T.pl.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m
  have hX0 : 0 ≤ T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) := Real.rpow_nonneg hNm0.le _
  have hs := hsize m hm
  have hψle1 : T.pl.psi0 (m + 1) ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (m + 1) (hT.state (m + 1) (by omega))).1 (m + 1)
        (by omega) le_rfl
    linarith [h.2.1]
  have hψ0 : 0 < T.pl.psi0 (m + 1) := (hFS.pos m).1
  have hψ2 : T.pl.psi0 (m + 1) ^ 2 ≤ 1 := by nlinarith
  have hsqA : 0 ≤ Real.sqrt (T.pl.Aflat m) := Real.sqrt_nonneg _
  have hNA : T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) * T.pl.Aflat m ≤
      Cs * Real.sqrt (T.pl.Aflat m) := by
    calc T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) * T.pl.Aflat m
        = (T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) * Real.sqrt (T.pl.Aflat m)) *
          Real.sqrt (T.pl.Aflat m) := by
          grind
      _ ≤ (Cs * T.pl.psi0 (m + 1) ^ 2) * Real.sqrt (T.pl.Aflat m) :=
        mul_le_mul_of_nonneg_right hs hsqA
      _ ≤ (Cs * 1) * Real.sqrt (T.pl.Aflat m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ2 (by linarith)) hsqA
      _ = Cs * Real.sqrt (T.pl.Aflat m) := by rw [mul_one]
  have hσ : Real.sqrt κc * Real.sqrt (T.pl.Aflat m) = T.pl.sigmaFlat m := by
    unfold TowerData.sigmaFlat; rw [Real.sqrt_mul hκ.le]
  calc T.pl.nu m * |T.pl.Theta m u| * T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β))
      ≤ (8 * Real.sqrt 2 * Real.sqrt κc * T.pl.Aflat m) * T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) :=
        mul_le_mul_of_nonneg_right hνΘ hX0
    _ = 8 * Real.sqrt 2 * Real.sqrt κc *
        (T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) * T.pl.Aflat m) := by ring
    _ ≤ 8 * Real.sqrt 2 * Real.sqrt κc * (Cs * Real.sqrt (T.pl.Aflat m)) :=
      mul_le_mul_of_nonneg_left hNA (by positivity)
    _ = 8 * Real.sqrt 2 * Cs * (Real.sqrt κc * Real.sqrt (T.pl.Aflat m)) := by ring
    _ = 8 * Real.sqrt 2 * Cs * T.pl.sigmaFlat m := by rw [hσ]

/-- The gauge dominates `κc`, `Aflat4` and `sqrt (κc Aflat4)`, and `Aflat4 ≥ 1`. -/
private theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_hkg (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hAf : ∀ m, 1 ≤ m → ∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, (T.nbg m t').Aflat = T.pl.Aflat4 m)
    (l : ℕ) (hl : 1 ≤ l) :
    κc ≤ T.gaugeL Cg l ∧ 1 ≤ T.pl.Aflat4 l ∧ T.pl.Aflat4 l ≤ T.gaugeL Cg l ∧
    Real.sqrt (κc * T.pl.Aflat4 l) ≤ T.gaugeL Cg l := by
  have hmono := (staircase_facts_ring NStar Cr Cg T hT).t_strictMono.monotone
  have hI : T.pl.t l ∈ T.pl.I l := ⟨le_rfl, hmono (Nat.le_succ _)⟩
  obtain ⟨-, -, ⟨R, -, -, Kc, hH, -⟩, -⟩ := hT.older l hl (T.pl.t l) hI l hl le_rfl
  obtain ⟨_, hgCr, hg1⟩ := timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀ hχ
      η T hT hNreg hCrle hCg l hl
  have hkap : κc ≤ (T.pl.P l).gauge (Cr (T.pl.P l).β) := hH.gauge.kappa.2.1
  have hA := hH.gauge.Aflat
  have hid : (T.nbg l (T.pl.t l)).Aflat = T.pl.Aflat4 l := hAf l hl l le_rfl (T.pl.t l) hI
  rw [show (T.nbg l (T.pl.t l)).toBackground.Aflat = (T.nbg l (T.pl.t l)).Aflat from rfl, hid] at hA
  have hG0 : 0 ≤ T.gaugeL Cg l := by linarith
  refine ⟨hkap.trans hgCr, hA.1, hA.2.trans hgCr, ?_⟩
  calc Real.sqrt (κc * T.pl.Aflat4 l) ≤ Real.sqrt (T.gaugeL Cg l * T.gaugeL Cg l) :=
        Real.sqrt_le_sqrt (mul_le_mul (hkap.trans hgCr) (hA.2.trans hgCr) (by linarith [hA.1]) hG0)
    _ = T.gaugeL Cg l := Real.sqrt_mul_self hG0

/-- The node rows give the site rows of the velocity and swirl gradient errors and the cross
strain. -/
private theorem siteRows_of_nodeRows_ring_s_tr_5_aux_knot (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n : ℕ) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n) (hfan : FanBoundsR T n)
    (hconjOm : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun m ↦ T.pl.Ufan lam k m) n (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun m ↦ T.pl.Ufan lam k m) n
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b'))
    (hsteer : ∀ j' ≤ n, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤ ENNReal.ofReal C ∧
      ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal C)
    (hbase : ∀ j' ≤ n + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal C)
    (hctrl : ∀ j' ≤ n + 1, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ ψbar)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hxcRows : ∀ j' ≤ n + 1, ∃ X : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X)
    (hbg : ∃ Kb : ℝ, 1 ≤ Kb ∧ ∀ m : ℕ, 1 ≤ m →
          ∃ L : ℝ, SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
      L ≤ Kb * envU Cg T n m ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
            (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R → Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
          T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L)
    (hNdispR : ∀ β : ℝ, 0 < β → NthrDispRing g K hK Pr Cr Cg χ₀ hχ β ≤ NStar β)
    (hgen : T.pl.GenRows n)
    (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hnodeRel : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1)))
    (hnodeRelCrude : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n → ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ C) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k →
      ∀ i ≤ n + 1, ∀ l, 1 ≤ l → l ≤ k → n ≤ (T.pl.P l).m0 →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar → T.pl.manStart (l + 1) ≤ t' →
            ‖iteratedDerivWithin i (fun s ↦
              SolutionConstruction.Reg.siteD T.pl l s - (T.conjFactor l s * T.pl.Omega l s) •
              Layer.shearCLM (T.pl.xi l s)) (Ici 0) t'‖ ≤
              C * (T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) * (T.pl.nu l * |T.pl.Theta l t'|)) *
                T.pl.Ufan l k i) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k →
      ∀ i ≤ n + 1, ∀ l, 1 ≤ l → l ≤ k → n ≤ (T.pl.P l).m0 →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar → T.pl.manStart (l + 1) ≤ t' →
            |iteratedDerivWithin i
                (fun s ↦ inner ℝ (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)
                  ((SolutionConstruction.Reg.siteD T.pl l s)
                    (perp (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)))) (Ici 0) t'| ≤
              C * (T.pl.N l ^ (-((3 / 2 + 2) * (T.pl.P l).β)) * (T.pl.nu l * |T.pl.Theta l t'|)) *
                T.pl.Ufan l k i) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k →
      ∀ i ≤ n + 1, ∀ l, 1 ≤ l → l ≤ k → n ≤ (T.pl.P l).m0 →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar → T.pl.manStart (l + 1) ≤ t' →
            ‖iteratedDerivWithin i (fun s ↦
                SolutionConstruction.Reg.siteG T.pl l s -
                  T.pl.Theta l s • T.pl.xi l s) (Ici 0) t'‖ ≤
              C * (T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) * T.pl.Agrad l t') * T.pl.Ufan l k i) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k →
      ∀ l, l ≤ k + 1 → ∀ u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar → T.pl.tIn l ≤ u →
          ‖T.nodeRel l u‖ ≤ C * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
                T.gaugeL Cg (max l 1)) ∧
          ∀ a, 1 ≤ a → a ≤ n + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ u) →
            ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
              C *
                (if l ≤
                  k then T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 +
                          17 / 8 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1)
                    else T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-(7 / 4 : ℝ)) *
                          T.gaugeL Cg (max l 1)) *
                T.pl.Ufan l (max l k) (a - 1)) := by
  have hNreg := hΘ.nreg
  have hCrle := hΘ.crle
  have hCg := hΘ.cg
  obtain ⟨hTstar', hstair'⟩ :=
    siteRows_of_nodeRows_ring_s_pot_1_aux_stage NStar Cr Cg K hK χ₀ hχ η T hT
  have htmono : Monotone T.pl.t := (strictMono_nat_of_lt_succ hstair').monotone
  have ht0 : T.pl.t 0 = 0 := hT.base.t_zero
  have htk0 : ∀ k, 0 ≤ T.pl.t k := fun k ↦ by rw [← ht0]; exact htmono (Nat.zero_le _)
  have hFC := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hϖ1 : ∀ l, 1 ≤ T.pl.varpiS l := fun l ↦
    (siteRows_of_nodeRows_ring_s_cyl_1_aux_varpi0 T hT.base).trans (hFC.2.1 0 l (Nat.zero_le _))
  have hsites2 := hsites
  obtain ⟨Kc, hKc1, hsitesm⟩ := hsites2
  set Lyr : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m then Classical.choose (hsitesm m hm) else 0 with hLyrdef
  set Ls : ℕ → ℝ := fun m ↦
      if hm : 1 ≤ m then Classical.choose (Classical.choose_spec (hsitesm m hm)) else 0 with hLsdef
  set Ls' : ℕ → ℝ := fun m ↦
      if hm : 1 ≤
      m then
      Classical.choose (Classical.choose_spec
        (Classical.choose_spec (hsitesm m hm))) else 0 with hLs'def
  set Lv : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m then
    Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (hsitesm m hm)))) else 0 with hLvdef
  set Lv' : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m then
    Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsitesm m hm))))) else
        0 with hLv'def
  have hLyr : ∀ m (_ : 1 ≤ m), 0 ≤ Lyr m ∧ Lyr m ≤ Kc * envU Cg T n m ∧
      LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n m (Lyr m) (Ls m) (Ls' m) (Lv m) (Lv' m) := by
    intro m hm
    have hspec :=
      Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsitesm m hm)))))
    obtain ⟨hrate, -, -, -, -, hL, -, -, -, -, hrows⟩ := hspec
    have hL0 : 0 ≤ Classical.choose (hsitesm m hm) := by
      refine le_trans ?_ hrate
      unfold SolutionConstruction.Reg.rate TowerData.gaugeJ
      have hNe := (Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg m hm).1
      have hlog : 0 ≤ Real.log (T.pl.N m) :=
        Real.log_nonneg ((Real.one_lt_exp_iff.2 one_pos).le.trans hNe)
      exact add_nonneg (Real.rpow_nonneg hlog _) (Real.sqrt_nonneg _)
    simp only [hLyrdef, hLsdef, hLs'def, hLvdef, hLv'def, dite_eq_left hm]
    exact ⟨hL0, hL, hrows⟩
  have hbase2 := hbase
  choose CbF hCbF0 hCbF using hbase2
  set Cb : ℕ → ℕ → ℝ := fun p kk ↦
      if hp : p ≤ n then CbF p (hp.trans (Nat.le_succ n)) kk else 0 with hCbdef
  have hCb0 : ∀ p kk, 0 ≤ Cb p kk := fun p kk ↦ by
    simp only [hCbdef]; split_ifs with hp; exacts [hCbF0 _ _ _, le_rfl]
  have hCb : ∀ p ≤ n, ∀ kk : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm kk (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (Cb p kk) := by
    intro p hp kk t ht; simp only [hCbdef, dite_eq_left hp];
        exact (hCbF p (hp.trans (Nat.le_succ n)) kk t ht).1
  have hxcRows2 := hxcRows
  choose Xr hXr using hxcRows2
  set Np : ℝ := ∑ j' ∈ Finset.range (n + 2), (if h : j' ≤ n + 1 then |Xr j' h| else 0)
  have hNp0 : 0 ≤ Np := Finset.sum_nonneg fun j' _ ↦ by split_ifs <;> simp
  have hxcr : ∀ k, 1 ≤ k → ∀ q, 1 ≤ q → q ≤ n → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin q T.xc (Icc (T.pl.t k) (T.pl.t (k + 1))) s‖ ≤ Np := by
    intro k _ q _ hqn s hs
    have hsm : ContDiffOn ℝ ∞ T.xc (Ici 0 ∩ Iio (T.pl.t (k + 2))) := (hxc (k + 1)).mono fun u hu ↦
        ⟨hu.1, hu.2.le⟩
    rw [timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra T.xc (htk0 k) (hstair' k)
        (hstair' (k + 1)) hsm q s hs]
    have h1 := hXr q (by omega) s ⟨(htk0 k).trans hs.1, lt_of_le_of_lt hs.2 (hTstar' k)⟩
    refine h1.trans ((le_abs_self _).trans ?_)
    have hmem : q ∈ Finset.range (n + 2) := Finset.mem_range.2 (by omega)
    refine (Finset.single_le_sum (f := fun j' ↦ if h : j' ≤ n + 1 then |Xr j' h| else 0)
        (fun j' _ ↦ by split_ifs <;> simp) hmem).trans' ?_
    simp only [dite_eq_left (show q ≤ n + 1 by omega)]; exact le_rfl
  have hAf : ∀ l, 1 ≤ l → ∀ k, l ≤ k → (T.nbg l (T.pl.t (k + 1))).Aflat = T.pl.Aflat4 l :=
    fun l hl k hlk ↦
    (siteRows_of_nodeRows_ring_s_pot_12_aux_hAf NStar Cr Cg K hK χ₀ hχ η T hT hΘ.core l hl k hlk
      (T.pl.t (k + 1)) ⟨(hstair' k).le, le_rfl⟩).1
  have hAfI : ∀ m, 1 ≤ m → ∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, (T.nbg m t').Aflat = T.pl.Aflat4 m :=
    fun m hm k₁ hk₁ t' ht' ↦
    (siteRows_of_nodeRows_ring_s_pot_12_aux_hAf NStar Cr Cg K hK χ₀ hχ η T hT
      hΘ.core m hm k₁ hk₁ t' ht').1
  have hkg := siteRows_of_nodeRows_ring_s_cyl_6_auxv_hkg NStar Cr Cg K hK χ₀ hχ η T hT
      hNreg hCrle hCg hAfI
  have hN1 : ∀ i, 1 ≤ i → 1 ≤ T.pl.N i := fun i hi ↦
    le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith)
      (Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg i hi).1
  have hbg2 := hbg
  obtain ⟨Kb, hKb1, hbg'⟩ := hbg2
  choose Lf0 hLf0 using hbg'
  set Lf : ℕ → ℝ := fun m ↦ if h : 1 ≤ m then Lf0 m h else 0 with hLfdef
  have hLf : ∀ m, 1 ≤ m → SolutionConstruction.Reg.rate T.pl Cg m ≤ Lf m ∧
      Lf m ≤ Kb * envU Cg T n m ∧
      ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
        T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
        Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n (Lf m) := by
    intro m hm; simp only [hLfdef, dite_eq_left hm]; exact hLf0 m hm
  obtain ⟨C0n, hC0n0, hR0'⟩ :=
    siteRows_of_nodeRows_ring_s_tr_5_aux_nodeRelW NStar Cr Cg K hK χ₀ hχ η T hT hΘ n hsites hfan
        hconjOm hsteer hbase hctrl hxc hxcRows Kn hKn hnodeRel hnodeRelCrude 0 (by omega) 0 le_rfl
        (fun h ↦ absurd h (by omega))
  have hR0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k →
      ∀ l, l ≤ k → ∀ u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar → T.pl.tIn l ≤ u →
          ‖T.nodeRel l u‖ ≤ C * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
            T.gaugeL Cg (max l 1)) ∧
          ∀ a, 1 ≤ a → a ≤ n + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ u) →
            ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
              C * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 + 17 / 8 * T.betaL (max l 1)) *
                T.gaugeL Cg (max l 1)) *
                T.pl.Ufan l (max l k) (a - 1) := by
    refine ⟨C0n, hC0n0, fun k hk l hl u hu huT htl ↦
        ⟨(hR0' k hk l (by omega) u hu huT htl).1, fun a ha1 han hg ↦ ?_⟩⟩
    have h := (hR0' k hk l (by omega) u hu huT htl).2 a ha1 han hg
    simp only [ite_eq_left hl] at h
    exact h
  obtain ⟨Nn, hNn0, hNrows⟩ :=
    siteRows_of_nodeRows_ring_s_tr_5_aux_nodeRelRows_uniformV2u NStar Cr Cg K hK χ₀ hχ η T hT hNreg
        hCrle hCg n Kn hKn
    (fun m hm j' h1 h2 h3 t ht htin ↦ by
      simpa only [Snd, SndGrow, Rnd, RndGrow] using hnodeRel m hm j' h1 h2 h3 t ht htin)
          hnodeRelCrude
  obtain ⟨Crθ, hCrθ0, hLPR⟩ :=
    siteRows_of_nodeRows_ring_s_asm_5_aux_layerPartialRowsTh NStar Cr Cg K hK χ₀ hχ η T hT hΘ
        hCrle hΘ.core n
  have hCfR0 : ∀ i m', 0 ≤ CfR Cr K hK χ₀ hχ T i m' := fun i m' ↦ by
    unfold CfR
    exact ((Classical.choose_spec
        (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P i).β (max (Cr (T.pl.P i).β) 0)
          (le_max_right _ _) χ₀ hχ)).choose_spec.1 m').1
  set Eθ : ℕ → ℕ → ℕ → ℝ := fun i p kk ↦ if i = 0 then Cb p kk else
    Crθ kk * (∑ p' ∈ Finset.range (p + 1), ∑ q ∈ Finset.range (p + 1),
      CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
        (p' + (kk + q)) * Lyr i ^ p' *
        (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ)) * (1 + Nn) ^ p with hEθdef
  have hθP0 : ∀ i, 0 ≤ (T.pl.P i).thetaPark := fun i ↦ by
    unfold LayerParams.thetaPark; exact Real.rpow_nonneg (by unfold LayerParams.N; positivity) _
  have hterm0 : ∀ i, 1 ≤ i → ∀ p' kk', 0 ≤ CfR Cr K hK χ₀ hχ T i (p' + kk') * Real.log (T.pl.N i) ^
      CfR Cr K hK χ₀ hχ T i (p' + kk') * Lyr i ^ p' *
      (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + kk' : ℕ) : ℝ) := by
    intro i hi p' kk'
    have hN := hN1 i hi
    have := hCfR0 i (p' + kk'); have := (hLyr i hi).1; have := hθP0 i
    have : 0 ≤ Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i (p' + kk') :=
      Real.rpow_nonneg (Real.log_nonneg hN) _
    have : 0 ≤ T.pl.N i ^ ((p' + kk' : ℕ) : ℝ) := Real.rpow_nonneg (by linarith) _
    positivity
  have hEθ0 : ∀ i p kk, 0 ≤ Eθ i p kk := by
    intro i p kk
    simp only [hEθdef]; split_ifs with hi
    · exact hCb0 p kk
    · exact mul_nonneg (mul_nonneg (hCrθ0 kk) (Finset.sum_nonneg fun p' _ ↦
          Finset.sum_nonneg fun q _ ↦ hterm0 i (Nat.one_le_iff_ne_zero.2 hi) p' _))
        (pow_nonneg (by linarith) _)
  have hθrows : ∀ k, 1 ≤ k →
      ∀ i ≤ k, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL i z.1 z.2)
      (Icc (T.pl.t k) (T.pl.t (k + 1)) ×ˢ (univ : Set R2)) ∧
      ∀ c' : Fin 2, ∀ p ≤ n, ∀ (kk : ℕ), ∀ t ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
        Analysis.cnormOn (Metric.ball (0 : R2) (8 * (g.r₀ / 16))) kk
            (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (T.pl.θL i s) x)
              (Icc (T.pl.t k) (T.pl.t (k + 1))) t) ≤
          ENNReal.ofReal (Eθ i p (kk + 1)) := by
    intro k hk i hik
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · obtain ⟨hsm, hrow⟩ := siteRows_of_nodeRows_ring_s_asm_5_aux_basePartialRowsTh NStar Cr Cg K hK
          χ₀ hχ η T hT n Cb hCb0 hCb k hk
      exact ⟨hsm, fun c' p hp kk t ht ↦ by simp only [hEθdef, ite_true]; exact hrow c' p hp kk t ht⟩
    · obtain ⟨hsm, hrow⟩ := hLPR i hi1 (Lyr i) (Ls i) (Ls' i) (Lv i) (Lv' i) (hLyr i hi1).1
          (hLyr i hi1).2.2 Nn hNn0 (fun j' h1 h2 t' ht' hlt ↦
            hNrows i hi1 j' h1 h2 t' ht' hlt.le) k hk hik
      exact ⟨hsm, fun c' p hp kk t ht ↦ by
        simp only [hEθdef, ite_eq_right (show i ≠ 0 by omega)]; exact hrow c' p hp kk t ht⟩
  set Chθ : ℝ := (∑ kk ∈ Finset.range (n + 3), Crθ kk) * (1 + Nn) ^ n *
      (((n : ℝ) + 1) ^ 2) with hChθ
  have hChθ0 : 0 ≤ Chθ := by
    have : 0 ≤ ∑ kk ∈ Finset.range (n + 3), Crθ kk := Finset.sum_nonneg fun kk _ ↦
        hCrθ0 kk; positivity
  set Fθ : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.range (3 * n + 5),
      CfR Cr K hK χ₀ hχ T i j * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j with hFθdef
  have hFθ0 : ∀ i, 1 ≤ i → 0 ≤ Fθ i := fun i hi ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hCfR0 i j) (Real.rpow_nonneg (Real.log_nonneg (hN1 i hi)) _)
  have hEle : ∀ i, 1 ≤ i → ∀ p ≤ n, ∀ kk ≤ n + 2, Eθ i p kk ≤
      Chθ * Fθ i * (1 + Lyr i) ^ n * (T.pl.P i).thetaPark * T.pl.N i ^ (((3 * n + 3 : ℕ)) : ℝ) := by
    intro i hi p hp kk hkk
    simp only [hEθdef, ite_eq_right (show i ≠ 0 by omega)]
    have hN := hN1 i hi
    have hL0 := (hLyr i hi).1
    have hL1 : 1 ≤ 1 + Lyr i := by linarith
    have hY : 0 ≤ Fθ i * (1 + Lyr i) ^ n * (T.pl.P i).thetaPark * T.pl.N i ^
        (((3 * n + 3 : ℕ)) : ℝ) := by
      have := hFθ0 i hi; have := hθP0 i; positivity
    have hterm : ∀ p' ∈ Finset.range (p + 1), ∀ q ∈ Finset.range (p + 1),
        CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
          (p' + (kk + q)) * Lyr i ^ p' *
          (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ) ≤
        Fθ i * (1 + Lyr i) ^ n * (T.pl.P i).thetaPark * T.pl.N i ^ (((3 * n + 3 : ℕ)) : ℝ) := by
      intro p' hp' q hq
      have hp'' := Finset.mem_range.1 hp'; have hq' := Finset.mem_range.1 hq
      have h1 : CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
          (p' + (kk + q)) ≤ Fθ i := by
        rw [hFθdef]
        exact Finset.single_le_sum (f := fun j ↦
            CfR Cr K hK χ₀ hχ T i j * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j)
          (fun j _ ↦ mul_nonneg (hCfR0 i j) (Real.rpow_nonneg (Real.log_nonneg hN) _))
            (Finset.mem_range.2 (by omega))
      have h2 : Lyr i ^ p' ≤ (1 + Lyr i) ^ n :=
        (pow_le_pow_left₀ hL0 (by linarith) p').trans (pow_le_pow_right₀ hL1 (by omega))
      have h3 : T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ) ≤ T.pl.N i ^ (((3 * n + 3 : ℕ)) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN
          (by exact_mod_cast (by omega : p' + (kk + q) ≤ 3 * n + 3))
      have := hFθ0 i hi; have := hθP0 i
      calc CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
            (p' + (kk + q)) * Lyr i ^ p' *
            (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ)
          = (CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) * Real.log (T.pl.N i) ^
            CfR Cr K hK χ₀ hχ T i (p' + (kk + q))) * Lyr i ^ p' *
            (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ) := by ring
        _ ≤ Fθ i * (1 + Lyr i) ^ n * (T.pl.P i).thetaPark * T.pl.N i ^ (((3 * n + 3 : ℕ)) : ℝ) := by
            gcongr
    have hsum : ∑ p' ∈ Finset.range (p + 1), ∑ q ∈ Finset.range (p + 1),
        CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
          (p' + (kk + q)) * Lyr i ^ p' *
          (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ) ≤
        ((n : ℝ) + 1) ^ 2 * (Fθ i * (1 + Lyr i) ^ n * (T.pl.P i).thetaPark * T.pl.N i ^
          (((3 * n + 3 : ℕ)) : ℝ)) := by
      refine (Finset.sum_le_sum fun p' hp' ↦
          Finset.sum_le_sum fun q hq ↦ hterm p' hp' q hq).trans ?_
      rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
      have hp1 : ((p + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : p + 1 ≤ n + 1)
      calc ((p + 1 : ℕ) : ℝ) * (((p + 1 : ℕ) : ℝ) *
          (Fθ i * (1 + Lyr i) ^ n * (T.pl.P i).thetaPark * T.pl.N i ^ (((3 * n + 3 : ℕ)) : ℝ)))
          ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) *
            (Fθ i * (1 + Lyr i) ^ n * (T.pl.P i).thetaPark * T.pl.N i ^
              (((3 * n + 3 : ℕ)) : ℝ))) := by gcongr
        _ = _ := by ring
    have hCr : Crθ kk ≤ ∑ kk' ∈ Finset.range (n + 3), Crθ kk' :=
      Finset.single_le_sum (f := Crθ) (fun kk' _ ↦ hCrθ0 kk') (Finset.mem_range.2 (by omega))
    have hpow : (1 + Nn) ^ p ≤ (1 + Nn) ^ n := pow_le_pow_right₀ (by linarith) hp
    have hS0 : 0 ≤ ∑ kk' ∈ Finset.range (n + 3), Crθ kk' := Finset.sum_nonneg fun kk' _ ↦ hCrθ0 kk'
    calc Crθ kk * (∑ p' ∈ Finset.range (p + 1), ∑ q ∈ Finset.range (p + 1),
          CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
            (p' + (kk + q)) * Lyr i ^ p' *
            (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ)) * (1 + Nn) ^ p
        ≤ (∑ kk' ∈ Finset.range (n + 3), Crθ kk') *
          (((n : ℝ) + 1) ^ 2 * (Fθ i * (1 + Lyr i) ^ n * (T.pl.P i).thetaPark * T.pl.N i ^
            (((3 * n + 3 : ℕ)) : ℝ))) * (1 + Nn) ^ n := by
          gcongr
          exact Finset.sum_nonneg fun p' _ ↦ Finset.sum_nonneg fun q _ ↦ hterm0 i hi p' _
      _ = Chθ * Fθ i * (1 + Lyr i) ^ n * (T.pl.P i).thetaPark * T.pl.N i ^
          (((3 * n + 3 : ℕ)) : ℝ) := by rw [hChθ]; ring
  have hEbase : ∀ p ≤ n, ∀ kk ≤ n + 2, Eθ 0 p kk ≤ Cb p kk := fun p _ kk _ ↦ by
    simp only [hEθdef, ite_true]; exact le_rfl
  obtain ⟨Jc, hJc, hCf⟩ := exists_cfR_mul_log_rpow_le_N_rpow_one_fifth NStar Cr Cg K hK χ₀ hχ η
      hNreg hΘ.regR T hT hCrle (3 * n + 4)
  have hFsum := siteRows_of_nodeRows_ring_s_cyl_6_auxv_FsumBound Cr K hK χ₀ hχ T n Jc hCf
  obtain ⟨Lg, bbar, Kg, hKg, hLg0, hb0, hgenW, hLs⟩ :=
    siteRows_of_nodeRows_ring_s_asm_5_aux_genW_Ls_discharged NStar Cr Cg K hK χ₀ hχ η T hT hΘ
    hCrle hΘ.core n Kc Lyr (fun i hi ↦ (hLyr i hi).1) Eθ hEθ0 hθrows Chθ hChθ0 Fθ hEle
    ((3 * (n : ℝ) + 5) * Jc) (by positivity) (fun l hl i hi hil ↦ by
      simpa [hFθdef] using hFsum l hl i hi hil) Cb hCb0 hEbase Np hNp0 hxcr hϖ1 hR0 hT.kpos hgen
    (siteRows_of_nodeRows_ring_s_unq_2_aux_aGenSmooth NStar Cr Cg T hT hΘ) Lf
    (fun l hl k hlk R K₄ hK hH hA hG hP ↦
      (hLf l hl).2.2 k hlk (T.pl.t (k + 1)) ⟨(hstair' k).le, le_rfl⟩ R K₄ hK hH hA hG hP)
    hAf (fun l hl ↦ (hkg l hl).2.1) hKc1 (fun i hi ↦ (hLyr i hi).2.1) Kb (by linarith)
      (fun l hl ↦ (hLf l hl).2.1) hN1
    (fun l hl ↦ (hkg l hl).2.2.2) (fun l _ ↦ Snd_scale4_ring_aux_hE4 Cg n _)
  obtain ⟨⟨CD, hCD0, hSD⟩, ⟨CX, hCX0, hSX⟩, ⟨CGt, hCGt0, hSG⟩⟩ :=
    siteRows_of_nodeRows_ring_s_pot_1_aux_wired NStar Cr Cg K hK χ₀ hχ η T hT hΘ n
    hNdispR hR0 Kb hKb1 Lf hLf Lg bbar Kg hKg hLg0 hb0 hgenW hLs
  obtain ⟨Cθσ, hCθσ0, hθσ⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_nuThetaSigma NStar Cr Cg K hK χ₀ hχ η T hT hCrle hΘ.core
  have hconj : ∀ m, 1 ≤ m → ∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, ∀ s ∈ Icc (T.pl.tIn m) t',
      T.conjFactor m s = Real.exp ((T.nbg m t').imu s) :=
    fun m _ k₁ _ t' ht' s hs ↦
      conjFactor_eq_exp_imu_fan NStar Cr Cg K hK χ₀ hχ η T hT m s t' hs.1 hs.2
      (lt_of_le_of_lt ht'.2 (hTstar' k₁))
  have hDsm : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (fun s ↦
      SolutionConstruction.Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
        Layer.shearCLM (T.pl.xi k s))
      (Icc (T.pl.tIn k) (T.pl.t (k + 1))) := fun k hk ↦
    (siteRows_of_nodeRows_ring_s_pot_12_aux_hDsm NStar Cr Cg K hK χ₀ hχ η T hT hΘ hconj k hk
      k le_rfl (T.pl.t (k + 1)) ⟨(hstair' k).le, le_rfl⟩).1
  have hms : ∀ k, 1 ≤ k → T.pl.t k < T.pl.manStart (k + 1) ∧ T.pl.manStart (k + 1) <
      T.pl.t (k + 1) := by
    intro k hk
    have hmm := (hT.state (k + 1) (by omega)).1.man_mem (k + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hmm
    exact ⟨hmm.1, hmm.2⟩
  have htInk : ∀ k, 1 ≤ k → T.pl.tIn k ≤ T.pl.t k := fun k hk ↦ by
    change T.pl.t (k - 1) ≤ T.pl.t k; exact htmono (by omega)
  have hEnt : ∀ k, 1 ≤ k → ∀ c c' : Fin 2, ∃ ℓ : (R2 →L[ℝ] R2) →L[ℝ] ℝ,
      (∀ A : R2 →L[ℝ] R2, ℓ A = (A (e c')) c) ∧ (∀ A : R2 →L[ℝ] R2, |ℓ A| ≤ ‖A‖) :=
    fun k _ c c' ↦ siteRows_of_nodeRows_ring_s_pot_1_aux_entry c c'
  have hsub : ∀ k, 1 ≤ k → ∀ {a b' : ℝ}, T.pl.manStart (k + 1) < a → a < b' → b' < T.pl.t (k + 1) →
      ∀ m, ∀ s ∈ Icc a b',
      iteratedDerivWithin m (fun s ↦ SolutionConstruction.Reg.siteD T.pl k s -
        (T.conjFactor k s * T.pl.Omega k s) •
        Layer.shearCLM (T.pl.xi k s)) (Icc a b') s =
      iteratedDerivWithin m (fun s ↦ SolutionConstruction.Reg.siteD T.pl k s -
        (T.conjFactor k s * T.pl.Omega k s) •
        Layer.shearCLM (T.pl.xi k s)) (Ici 0) s := by
    intro k hk a b' ha hab hb m s hs
    have h1 := timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (fun s ↦
        SolutionConstruction.Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
          Layer.shearCLM (T.pl.xi k s))
      ((htInk k hk).trans ((hms k hk).1.le.trans ha.le)) hab hb
        ((hDsm k hk).mono fun u hu ↦ ⟨hu.1, hu.2.le⟩) m s hs
    rw [h1]
    exact siteRows_of_nodeRows_ring_s_pot_1_aux_IciCongr _
        (by change 0 ≤ T.pl.t (k - 1); exact htk0 _)
      (lt_of_le_of_lt (htInk k hk) ((hms k hk).1.trans (ha.trans_le hs.1))) m
  have hstruct : ∀ k, 1 ≤ k → n ≤ (T.pl.P k).m0 → ∀ {a b' : ℝ}, T.pl.manStart (k + 1) < a → a < b' →
      b' < T.pl.t (k + 1) → b' < T.pl.Tstar →
      ∀ c c' : Fin 2, Kit.Weight.Bdd (CD * Cθσ * T.pl.sigmaFlat k) (T.pl.Ufan k k) n
        (fun s ↦ (SolutionConstruction.Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
          Layer.shearCLM (T.pl.xi k s)) (e c') c) (Icc a b') := by
    intro k hk hm0 a b' ha hab hb hbT c c' m hm s hs
    obtain ⟨ℓ, hℓ, hℓn⟩ := hEnt k hk c c'
    have hsI : s ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) :=
      ⟨((hms k hk).1.trans (ha.trans_le hs.1)).le, lt_of_le_of_lt hs.2 hb⟩
    have hsT : s < T.pl.Tstar := lt_of_le_of_lt hs.2 hbT
    have hrow := hSD k hk m (by omega) k hk le_rfl hm0 s hsI hsT (ha.le.trans hs.1)
    have hDab : ContDiffOn ℝ ∞ (fun s ↦
        SolutionConstruction.Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
          Layer.shearCLM (T.pl.xi k s))
        (Icc a b') :=
      (hDsm k hk).mono (Icc_subset_Icc ((htInk k hk).trans ((hms k hk).1.le.trans ha.le)) hb.le)
    have e1 :
        (fun s ↦ (SolutionConstruction.Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
          Layer.shearCLM (T.pl.xi k s)) (e c') c) =
        fun s ↦ ℓ (SolutionConstruction.Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
          Layer.shearCLM (T.pl.xi k s)) := by funext s; rw [hℓ]
    rw [e1, Kit.iteratedDerivWithin_comp_left_Icc ℓ hab hDab m hs, hsub k hk ha hab hb m s hs]
    refine (hℓn _).trans (hrow.trans ?_)
    have hθ := hθσ k hk k hk le_rfl s ⟨hsI.1, hsI.2.le⟩
    have hU0 : 0 ≤ T.pl.Ufan k k m :=
      ((SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_pos k k m le_rfl).le
    have : CD * (T.pl.N k ^ (-(3 / 2 * (T.pl.P k).β)) * (T.pl.nu k * |T.pl.Theta k s|)) ≤
        CD * Cθσ * T.pl.sigmaFlat k := by
      rw [mul_assoc CD]; refine mul_le_mul_of_nonneg_left ?_ hCD0; linarith [hθ]
    exact mul_le_mul_of_nonneg_right this hU0
  obtain ⟨l₀, hl₀⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).exceptional n
  have hexcK : ∀ k, ∃ M : ℝ, 0 ≤ M ∧
      (1 ≤ k → ∀ c c' : Fin 2, ∀ m ≤ n, ∀ s ∈ Ico (T.pl.manStart (k + 1)) (T.pl.t (k + 1)),
      |iteratedDerivWithin m (fun s ↦
          (SolutionConstruction.Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
            Layer.shearCLM (T.pl.xi k s)) (e c') c)
        (Icc (T.pl.tIn k) (T.pl.t (k + 1))) s| ≤ M) := by
    intro k
    by_cases hk : 1 ≤ k
    · have hab := lt_of_le_of_lt (htInk k hk) (hstair' k)
      have hb : ∀ c c' : Fin 2, ∀ m : ℕ, ∃ C : ℝ, ∀ s ∈ Icc (T.pl.tIn k) (T.pl.t (k + 1)),
          ‖iteratedDerivWithin m (fun s ↦
            (SolutionConstruction.Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
              Layer.shearCLM (T.pl.xi k s)) (e c') c)
            (Icc (T.pl.tIn k) (T.pl.t (k + 1))) s‖ ≤ C := by
        intro c c' m
        obtain ⟨ℓ, hℓ, -⟩ := hEnt k hk c c'
        have hsmE : ContDiffOn ℝ ∞ (fun s ↦
            (SolutionConstruction.Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
              Layer.shearCLM (T.pl.xi k s)) (e c') c)
            (Icc (T.pl.tIn k) (T.pl.t (k + 1))) := by fun_prop
        exact (isCompact_Icc.exists_bound_of_continuousOn
            (hsmE.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top)
              (uniqueDiffOn_Icc hab)))
      choose Cf hCf using hb
      refine ⟨∑ m ∈ Finset.range (n + 1), ∑ c : Fin 2, ∑ c' : Fin 2, |Cf c c' m|,
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
      intro _ c c' m hm s hs
      have hsI : s ∈ Icc (T.pl.tIn k) (T.pl.t (k + 1)) :=
        ⟨(htInk k hk).trans ((hms k hk).1.le.trans hs.1), hs.2.le⟩
      have h1 := hCf c c' m s hsI
      rw [Real.norm_eq_abs] at h1
      refine h1.trans ((le_abs_self _).trans ?_)
      have h2 : |Cf c c' m| ≤ ∑ c'' : Fin 2, |Cf c c'' m| :=
        Finset.single_le_sum (f := fun c'' ↦ |Cf c c'' m|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ c')
      have h3 : ∑ c'' : Fin 2, |Cf c c'' m| ≤ ∑ c₁ : Fin 2, ∑ c'' : Fin 2, |Cf c₁ c'' m| :=
        Finset.single_le_sum (f := fun c₁ ↦ ∑ c'' : Fin 2, |Cf c₁ c'' m|) (fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)
      exact (h2.trans h3).trans
          (Finset.single_le_sum (f := fun m' ↦ ∑ c₁ : Fin 2, ∑ c'' : Fin 2, |Cf c₁ c'' m'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.2 (by omega)))
    · exact ⟨0, le_rfl, fun h ↦ absurd h hk⟩
  choose Mk hMk0 hMk using hexcK
  have hσpos : ∀ i, 0 < T.pl.sigmaFlat i := fun i ↦ (hFC.2.2.1 i).2.2
  set Cexc : ℝ := ∑ k ∈ Finset.range l₀, Mk k / T.pl.sigmaFlat k
  have hCexc0 : 0 ≤ Cexc := Finset.sum_nonneg fun k _ ↦ div_nonneg (hMk0 k) (hσpos k).le
  set Cself : ℝ := CD * Cθσ + Cexc with hCselfdef
  have hCself : 0 ≤ Cself := add_nonneg (mul_nonneg hCD0 hCθσ0) hCexc0
  have hU1 : ∀ k m, 1 ≤ T.pl.Ufan k k m := fun k m ↦
    le_trans (one_le_pow₀ (hϖ1 k))
      ((SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_own k k m le_rfl)
  have hselfD : ∀ k, 1 ≤ k → ∀ {a b' : ℝ}, T.pl.manStart (k + 1) < a → a < b' →
      b' < T.pl.t (k + 1) → b' < T.pl.Tstar → ∀ c c' : Fin 2,
      Kit.Weight.Bdd (Cself * T.pl.sigmaFlat k) (T.pl.Ufan k k) n
        (fun s ↦ (SolutionConstruction.Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
          Layer.shearCLM (T.pl.xi k s)) (e c') c) (Icc a b') := by
    intro k hk a b' ha hab hb hbT c c'
    have hσk := hσpos k
    by_cases hm0 : n ≤ (T.pl.P k).m0
    · intro m hm s hs
      refine (hstruct k hk hm0 ha hab hb hbT c c' m hm s hs).trans ?_
      have hU0 : 0 ≤ T.pl.Ufan k k m := zero_le_one.trans (hU1 k m)
      have : CD * Cθσ * T.pl.sigmaFlat k ≤ Cself * T.pl.sigmaFlat k :=
        mul_le_mul_of_nonneg_right (by rw [hCselfdef]; linarith) hσk.le
      exact mul_le_mul_of_nonneg_right this hU0
    · have hkl₀ : k < l₀ := by
        by_contra h; push Not at h
        exact hm0 (by have := hl₀ k h; change n ≤ Tower.m0β (T.pl.P k).β; exact this)
      intro m hm s hs
      obtain ⟨ℓ, hℓ, -⟩ := hEnt k hk c c'
      have hDab : ContDiffOn ℝ ∞ (fun s ↦
          (SolutionConstruction.Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
            Layer.shearCLM (T.pl.xi k s)) (e c') c)
          (Icc (T.pl.tIn k) (T.pl.t (k + 1))) := by fun_prop
      rw [iteratedDerivWithin_Icc_subset hab
          ((htInk k hk).trans ((hms k hk).1.le.trans ha.le)) hb.le hDab hs]
      have h1 := hMk k hk c c' m hm s ⟨ha.le.trans hs.1, lt_of_le_of_lt hs.2 hb⟩
      refine h1.trans ?_
      have h2 : Mk k ≤ Cexc * T.pl.sigmaFlat k := by
        have : Mk k / T.pl.sigmaFlat k ≤ Cexc :=
          Finset.single_le_sum (f := fun k' ↦ Mk k' / T.pl.sigmaFlat k') (fun k' _ ↦
            div_nonneg (hMk0 k') (hσpos k').le) (Finset.mem_range.2 hkl₀)
        calc Mk k = Mk k / T.pl.sigmaFlat k * T.pl.sigmaFlat k := by field_simp
          _ ≤ Cexc * T.pl.sigmaFlat k := mul_le_mul_of_nonneg_right this hσk.le
      have h3 : Cexc * T.pl.sigmaFlat k ≤ Cself * T.pl.sigmaFlat k :=
        mul_le_mul_of_nonneg_right (by rw [hCselfdef]; linarith [mul_nonneg hCD0 hCθσ0]) hσk.le
      calc Mk k ≤ Cself * T.pl.sigmaFlat k := h2.trans h3
        _ = Cself * T.pl.sigmaFlat k * 1 := (mul_one _).symm
        _ ≤ Cself * T.pl.sigmaFlat k * T.pl.Ufan k k m :=
          mul_le_mul_of_nonneg_left (hU1 k m) (mul_nonneg hCself hσk.le)
  obtain ⟨C1n, hC1n0, hR1⟩ :=
    siteRows_of_nodeRows_ring_s_tr_5_aux_nodeRelW NStar Cr Cg K hK χ₀ hχ η T hT hΘ n hsites hfan
        hconjOm hsteer hbase hctrl hxc hxcRows Kn hKn hnodeRel hnodeRelCrude
    1 le_rfl Cself hCself (fun _ ↦ hselfD)
  exact ⟨⟨CD, hCD0, hSD⟩, ⟨CX, hCX0, hSX⟩, ⟨CGt, hCGt0, hSG⟩,
      ⟨C1n, hC1n0, fun k hk l hl ↦ hR1 k hk l (by omega)⟩⟩

/-- Size and rows of the node offsets. -/
private theorem siteRows_of_nodeRows_ring_s_asm_2_aux_nodeRel (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n : ℕ) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n) (hfan : FanBoundsR T n)
    (hconjOm : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun m ↦ T.pl.Ufan lam k m) n (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun m ↦ T.pl.Ufan lam k m) n
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b'))
    (hsteer : ∀ j' ≤ n, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤ ENNReal.ofReal C ∧
      ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal C)
    (hbase : ∀ j' ≤ n + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal C)
    (hctrl : ∀ j' ≤ n + 1, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ ψbar)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hxcRows : ∀ j' ≤ n + 1, ∃ X : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X)
    (hbg : ∃ Kb : ℝ, 1 ≤ Kb ∧ ∀ m : ℕ, 1 ≤ m →
          ∃ L : ℝ, SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
      L ≤ Kb * envU Cg T n m ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
            (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R → Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
          T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L)
    (hNdispR : ∀ β : ℝ, 0 < β → NthrDispRing g K hK Pr Cr Cg χ₀ hχ β ≤ NStar β)
    (hgen : T.pl.GenRows n)
    (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hnodeRel : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1)))
    (hnodeRelCrude : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n → ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k →
      ∀ l, l ≤ k + 1 → ∀ u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar → T.pl.tIn l ≤ u →
        ‖T.nodeRel l u‖ ≤ C * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
          T.gaugeL Cg (max l 1)) ∧
        (l ≤ k → ∀ a, 1 ≤ a → a ≤ n + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ u) →
          ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
            C * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 + 17 / 8 * T.betaL (max l 1)) *
              T.gaugeL Cg (max l 1)) *
              T.pl.Ufan l (max l k) (a - 1)) ∧
        (l = k + 1 → T.pl.manStart (k + 1) ≤ u → ∀ a, 1 ≤ a → a ≤ n + 1 →
          ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
            C * (T.pl.sigmaFlat (k + 1) * T.pl.N (k + 1) ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg (k + 1)) *
              T.pl.Ufan (k + 1) (k + 1) (a - 1)) := by
  obtain ⟨C, hC0, h⟩ :=
    (siteRows_of_nodeRows_ring_s_tr_5_aux_knot NStar Cr Cg K hK χ₀ hχ η T hT hΘ n hsites hfan
        hconjOm hsteer hbase hctrl hxc hxcRows hbg hNdispR hgen Kn hKn hnodeRel hnodeRelCrude).2.2.2
  refine ⟨C, hC0, fun k hk l hl u hu huT htl ↦
      ⟨(h k hk l hl u hu huT htl).1, fun hlk a ha1 han hg ↦ ?_, fun hlk hms a ha1 han ↦ ?_⟩⟩
  · have h2 := (h k hk l hl u hu huT htl).2 a ha1 han hg
    simp only [ite_eq_left hlk] at h2
    exact h2
  · have h2 := (h k hk l hl u hu huT htl).2 a ha1 han (fun _ ↦ hms)
    subst hlk
    simp only [ite_eq_right (show ¬ (k + 1 ≤ k) by omega), max_eq_left (Nat.le_succ k),
        show max (k + 1) 1 = k + 1 from max_eq_left (by omega)] at h2
    exact h2

/-- The site rows are monotone in the constant. -/
private theorem siteRows_of_nodeRows_ring_s_asm_2_aux_mono {Cg : ℝ → ℝ}
    {T : Tower.TowerData g κc Pr}
    {C₁ C₂ C₃ C₄ C : ℝ} {k n : ℕ}
    (h₁ : C₁ ≤ C) (h₂ : C₂ ≤ C) (h₃ : C₃ ≤ C) (h₄ : C₄ ≤ C)
    (hCg : ∀ l, 1 ≤ l → 0 ≤ T.gaugeL Cg l) (hN : ∀ l, 0 < T.pl.N l)
    (hU : ∀ l a, l ≤ k → 0 ≤ T.pl.Ufan l k a) (hU' : ∀ l a, l ≤ k + 1 → 0 ≤ T.pl.Ufan l (max l k) a)
    (hU'' : ∀ a, 0 ≤ T.pl.Ufan (k + 1) (k + 1) a)
    (hG : ∀ i ≤ n + 1, ∀ l, 1 ≤ l → l ≤ k → n ≤ (T.pl.P l).m0 →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar → T.pl.manStart (l + 1) ≤ t' →
            ‖iteratedDerivWithin i (fun s ↦
              SolutionConstruction.Reg.siteG T.pl l s - T.pl.Theta l s • T.pl.xi l s) (Ici 0) t'‖ ≤
              C₁ * (T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) * T.pl.Agrad l t') * T.pl.Ufan l k i)
    (hD : ∀ i ≤ n + 1, ∀ l, 1 ≤ l → l ≤ k → n ≤ (T.pl.P l).m0 →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar → T.pl.manStart (l + 1) ≤ t' →
            ‖iteratedDerivWithin i (fun s ↦
              SolutionConstruction.Reg.siteD T.pl l s - (T.conjFactor l s * T.pl.Omega l s) •
              Layer.shearCLM (T.pl.xi l s)) (Ici 0) t'‖ ≤
              C₂ * (T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) * (T.pl.nu l * |T.pl.Theta l t'|)) *
                T.pl.Ufan l k i)
    (hX : ∀ i ≤ n + 1, ∀ l, 1 ≤ l → l ≤ k → n ≤ (T.pl.P l).m0 →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar → T.pl.manStart (l + 1) ≤ t' →
            |iteratedDerivWithin i
                (fun s ↦ inner ℝ (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)
                  ((SolutionConstruction.Reg.siteD T.pl l s)
                    (perp (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)))) (Ici 0) t'| ≤
              C₃ * (T.pl.N l ^ (-((3 / 2 + 2) * (T.pl.P l).β)) * (T.pl.nu l * |T.pl.Theta l t'|)) *
                T.pl.Ufan l k i)
    (hR : ∀ l, l ≤ k + 1 → ∀ u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar → T.pl.tIn l ≤ u →
          ‖T.nodeRel l u‖ ≤ C₄ * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
                T.gaugeL Cg (max l 1)) ∧
          (l ≤ k → ∀ a, 1 ≤ a → a ≤ n + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ u) →
            ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
              C₄ * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^
                (-2 + 17 / 8 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1)) *
                T.pl.Ufan l (max l k) (a - 1)) ∧
          (l = k + 1 → T.pl.manStart (k + 1) ≤ u → ∀ a, 1 ≤ a → a ≤ n + 1 →
            ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
              C₄ * (T.pl.sigmaFlat (k + 1) * T.pl.N (k + 1) ^
                (-(7 / 4 : ℝ)) * T.gaugeL Cg (k + 1)) *
                T.pl.Ufan (k + 1) (k + 1) (a - 1))) :
    SiteRowsRing Cg T C k n := by
  have hNr : ∀ l (r : ℝ), 0 ≤ T.pl.N l ^ r := fun l r ↦ Real.rpow_nonneg (hN l).le r
  have hA : ∀ l t, 0 ≤ T.pl.Agrad l t := fun l t ↦ by unfold Tower.TowerData.Agrad; positivity
  have hν : ∀ l, 0 ≤ T.pl.nu l := fun l ↦ by
    unfold Tower.TowerData.nu; exact mul_nonneg (hN l).le (Real.sqrt_nonneg _)
  have hσ : ∀ l, 0 ≤ T.pl.sigmaFlat l := fun l ↦ Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi l hl hlk hm t' ht' hT' hms
    exact (hG i hi l hl hlk hm t' ht' hT' hms).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₁ (mul_nonneg (hNr _ _) (hA _ _))) (hU _ _ (by omega)))
  · intro i hi l hl hlk hm t' ht' hT' hms
    exact (hD i hi l hl hlk hm t' ht' hT' hms).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₂ (mul_nonneg (hNr _ _) (mul_nonneg (hν _) (abs_nonneg _))))
        (hU _ _ (by omega)))
  · intro i hi l hl hlk hm t' ht' hT' hms
    exact (hX i hi l hl hlk hm t' ht' hT' hms).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₃ (mul_nonneg (hNr _ _) (mul_nonneg (hν _) (abs_nonneg _))))
        (hU _ _ (by omega)))
  · intro l hlk u hu huT htIn
    obtain ⟨h0, h1, h2⟩ := hR l hlk u hu huT htIn
    refine ⟨h0.trans (mul_le_mul_of_nonneg_right h₄
        (mul_nonneg (hNr _ _) (hCg _ (le_max_right _ _)))), ?_, ?_⟩
    · intro hlk' a ha1 han hms
      exact (h1 hlk' a ha1 han hms).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h₄
            (mul_nonneg (mul_nonneg (hσ _) (hNr _ _)) (hCg _ (le_max_right _ _)))) (hU' _ _ hlk))
    · intro hl hms a ha1 han
      exact (h2 hl hms a ha1 han).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h₄
            (mul_nonneg (mul_nonneg (hσ _) (hNr _ _)) (hCg _ (by omega)))) (hU'' _))

/-- If the node rows of every layer are bounded, the sites of the ring tower have the rows
`SiteRowsRing` with one constant for all stages. -/
theorem siteRows_of_nodeRows_ring (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n : ℕ) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n) (hfan : FanBoundsR T n)
    (hconjOm : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun m ↦ T.pl.Ufan lam k m) n (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun m ↦ T.pl.Ufan lam k m) n
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b'))
    (Ψ X : ℕ → ℝ)
    (hsteer : ∀ j' ≤ n, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤
        ENNReal.ofReal (EsteerKinR g b η Ψ X j' k) ∧
      ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (EsteerKinR g b η Ψ X j' k))
    (hbase : ∀ j' ≤ n + 1, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k) ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k) ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k))
    (hctrl : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ Ψ j')
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hxcRows : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X j')
    (hbg : ∃ Kb : ℝ, 1 ≤ Kb ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ L : ℝ, SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
      L ≤ Kb * envU Cg T n m ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
            (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R → Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
          T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L)
    (hNdispR : ∀ β : ℝ, 0 < β → NthrDispRing g K hK Pr Cr Cg χ₀ hχ β ≤ NStar β)
    (hgen : T.pl.GenRows n)
    (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hnodeRel : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1)))
    (hnodeRelCrude : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n → ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k n := by
  have hsteer' : ∀ j' ≤ n, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤ ENNReal.ofReal C ∧
      ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal C := by
    intro j' hj' k
    refine ⟨max 0 (EsteerKinR g b η Ψ X j' k), le_max_left _ _, fun t ht ↦ ?_⟩
    have hle : ENNReal.ofReal (EsteerKinR g b η Ψ X j' k) ≤
        ENNReal.ofReal (max 0 (EsteerKinR g b η Ψ X j' k)) :=
      ENNReal.ofReal_le_ofReal (le_max_right _ _)
    exact ⟨((hsteer j' hj' k t ht).1).trans hle, fun i ↦ ((hsteer j' hj' k t ht).2 i).trans hle⟩
  have hbase' : ∀ j' ≤ n + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal C := by
    intro j' hj' k
    refine ⟨max 0 (CbaseRT Pr g b κc T Ψ X j' k), le_max_left _ _, fun t ht ↦ ?_⟩
    have hle : ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k) ≤
        ENNReal.ofReal (max 0 (CbaseRT Pr g b κc T Ψ X j' k)) :=
      ENNReal.ofReal_le_ofReal (le_max_right _ _)
    obtain ⟨h1, h2, h3⟩ := hbase j' hj' k t ht
    exact ⟨h1.trans hle, h2.trans hle, fun i ↦ (h3 i).trans hle⟩
  have hctrl' : ∀ j' ≤ n + 1, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ ψbar :=
    fun j' hj' ↦ ⟨Ψ j', fun t ht ↦ hctrl j' hj' t ht⟩
  have hxcRows' : ∀ j' ≤ n + 1, ∃ X' : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X' :=
    fun j' hj' ↦ ⟨X j', fun t ht ↦ hxcRows j' hj' t ht⟩
  obtain ⟨⟨C₂, hC₂, h₂⟩, ⟨C₃, hC₃, h₃⟩, ⟨C₁, hC₁, h₁⟩, -⟩ :=
    siteRows_of_nodeRows_ring_s_tr_5_aux_knot NStar Cr Cg K hK χ₀ hχ η T hT hΘ n hsites hfan hconjOm
      hsteer' hbase' hctrl' hxc hxcRows' hbg hNdispR hgen Kn hKn hnodeRel hnodeRelCrude
  obtain ⟨C₄, hC₄, h₄⟩ := siteRows_of_nodeRows_ring_s_asm_2_aux_nodeRel NStar Cr Cg K hK χ₀ hχ η T
      hT hΘ n hsites hfan hconjOm hsteer' hbase' hctrl' hxc hxcRows' hbg hNdispR hgen Kn hKn
      hnodeRel hnodeRelCrude
  have hCg : ∀ l, 1 ≤ l → 0 ≤ T.gaugeL Cg l := fun l hl ↦
    (Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hΘ.cg l hl).2.2.2
  have hNpos : ∀ l, 0 < T.pl.N l := fun l ↦ by
    unfold Tower.TowerData.N; split_ifs
    · exact T.pl.base.N0_pos
    · exact Real.exp_pos _
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  set C : ℝ := C₁ + C₂ + C₃ + C₄ with hC
  refine ⟨C, by positivity, fun k hk ↦ ?_⟩
  exact siteRows_of_nodeRows_ring_s_asm_2_aux_mono (by rw [hC]; linarith) (by rw [hC]; linarith)
      (by rw [hC]; linarith) (by rw [hC]; linarith)
    hCg hNpos (fun l a hlk ↦ (hFS.U_pos l k a hlk).le) (fun l a hlk ↦ by
      rcases Nat.lt_or_ge k l with hkl | hkl
      · have hl : l = k + 1 := by omega
        subst hl
        rw [max_eq_left (Nat.le_succ k)]
        exact (hFS.U_pos (k + 1) (k + 1) a le_rfl).le
      · rw [max_eq_right hkl]; exact (hFS.U_pos l k a hkl).le)
    (fun a ↦ (hFS.U_pos (k + 1) (k + 1) a le_rfl).le)
    (h₁ k hk) (h₂ k hk) (h₃ k hk) (h₄ k hk)

end SolutionConstruction
end Ring
end EulerBlowup
