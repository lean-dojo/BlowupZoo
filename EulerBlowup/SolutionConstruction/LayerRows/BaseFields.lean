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
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.TimeRegLayer.LayerRows
import EulerBlowup.Layer.TimeRates.BraceParts
import EulerBlowup.Layer.TimeRates.MovingNode
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

public import EulerBlowup.SolutionConstruction.LayerRows.BaseFields.BaseRows
public import EulerBlowup.Layer.TimeRates.ShearDecomp

/-!
# The site fields of a layer

We identify the site, velocity and value fields of a layer and give their crude time rows, for
`timeReg_layer_ring`: rows of the node gradient errors and of the cross strain
(`timeReg_layer_ring_s_pot_12_aux_sites`), crude rows of the swirl gradient, the velocity gradient
and the velocity read along a path, and the time rows of the swirl, vorticity and velocity of a
layer at its node (`timeReg_layer_ring_s_pot_12_aux_fieldsNode`). The time rows of the base layer
are in `EulerBlowup.SolutionConstruction.LayerRows.BaseFields.BaseRows`.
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
open PDE
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- The recipe rotation rate is smooth on the era. -/
theorem timeReg_layer_ring_s_pot_12_aux_omegaSmooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (m : ℕ) (hm : 1 ≤ m) (k₁ : ℕ) (hk₁ : m ≤ k₁) (t' : ℝ) (ht' : t' ∈ T.pl.I k₁)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (hKin : T.IsKinOnRing m t' R) :
    ContDiffOn ℝ ∞ (fun s ↦ R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1)))
      (T.pl.P m).thetaSeed s)
      (Icc (T.pl.tIn m) t') := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨hera, -, -, hRhat, -, -⟩ :=
    fanBridge_kin_facts NStar Cr Cg K hK χ₀ hχ η T hT hcore m k₁ hm hk₁ t' ht'
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have hk1 : 1 ≤ k₁ := hm.trans hk₁
  have hred : T.StateRed Cg k₁ := (hT.state k₁ hk1).1
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← hsf.t_zero]; exact hmono (Nat.zero_le _)
  have htInT : T.pl.tIn m < T.pl.Tstar :=
    lt_of_le_of_lt (show T.pl.t (m - 1) ≤ T.pl.t k₁ from hmono (by omega)) (hsf.t_lt k₁)
  have hc0 := hcore (T.pl.tIn m) htIn0 htInT
  have hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0 := by
    intro i hi
    obtain ⟨Cε, -, hjets⟩ := hT.jets
    exact (hjets i (T.pl.tIn m) (show T.pl.t i ≤ T.pl.t (m - 1) from hmono (by omega)) htInT).diffθ
  have hins : T.node m (T.pl.tIn m) = T.xc (T.pl.tIn m) := hred.node_ins m hm (by omega)
  obtain ⟨hAf, -, -⟩ := Tower.K0e_nbg_Aflat T m t' (hera.le) hc0.fderiv
      hc0.differentiableAt hdiff hins
  have hN : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  have hnu : (T.nbg m t').nu κc (T.pl.P m).N = T.pl.nu m := by
    unfold Layer.Background.nu Tower.TowerData.nu
    rw [hN]
    show (T.pl.P m).N * Real.sqrt (κc / (T.nbg m t').Aflat) =
        (T.pl.P m).N * Real.sqrt (κc / T.pl.Aflat4 m)
    rw [hAf]
  have hOm : ∀ s ∈ Icc (T.pl.tIn m) t',
      R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1))) (T.pl.P m).thetaSeed s =
        Tower.TowerData.sgnAmp * Real.exp ((T.nbg m t').imu s) * T.pl.Omega m s := by
    intro s hs
    unfold Tower.TowerData.Omega Layer.NodeRecipeKin.Omega
    rw [ite_eq_right hm0, (K0h_growth_eq T m t' R hKin s hs).2, ← hnu]
    unfold Layer.NodeRecipeKin.whatDc
    have hramp : Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1)) s = T.pl.ramp m s := rfl
    rw [hramp]
    have he : Real.exp ((T.nbg m t').imu s) * Real.exp (-(T.nbg m t').imu s) = 1 := by cas
    simp only [Tower.TowerData.sgnAmp]
    linear_combination (-(T.nbg m t').nu κc (T.pl.P m).N *
        (T.pl.ramp m s * (T.pl.P m).thetaSeed * R.whatD s)) * he
  have hRcol : ContDiffOn ℝ ∞ (fun s ↦ T.pl.Rhat m s (T.pl.tIn m) (e 0)) (Icc (T.pl.tIn m) t') :=
    (hRhat.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦
      ⟨hs, left_mem_Icc.2 hera.le⟩)).clm_apply contDiffOn_const
  have hwhat : ContDiffOn ℝ ∞ (T.pl.whatD m) (Icc (T.pl.tIn m) t') :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hRcol).congr
      (fun s _ ↦ rfl)
  have hramp : ContDiffOn ℝ ∞ (T.pl.ramp m) (Icc (T.pl.tIn m) t') := by
    have h : ContDiff ℝ ∞ (fun s ↦ Pr.wb (T.pl.N (m - 1) * (s - T.pl.tIn m))) :=
      Pr.hw.smooth.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)))
    exact h.contDiffOn.congr (fun s _ ↦ rfl)
  have hOmega : ContDiffOn ℝ ∞ (T.pl.Omega m) (Icc (T.pl.tIn m) t') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦
        Tower.TowerData.sgnAmp * (T.pl.nu m *
          (T.pl.ramp m s * (T.pl.P m).thetaSeed * T.pl.whatD m s)))
        (Icc (T.pl.tIn m) t') :=
          contDiffOn_const.mul (contDiffOn_const.mul ((hramp.mul contDiffOn_const).mul hwhat))
    exact h.congr (fun s _ ↦ by unfold Tower.TowerData.Omega; rw [ite_eq_right hm0])
  obtain ⟨-, -, ⟨R', -, -, K₄, hH, -⟩, -, -⟩ := hT.older k₁ hk1 t' ht' m hm hk₁
  have hmu : ContDiffOn ℝ ∞ (T.nbg m t').mu (Icc (T.pl.tIn m) t') := hH.coefSmooth.2.2
  have himu : ContDiffOn ℝ ∞ (T.nbg m t').imu (Icc (T.pl.tIn m) t') :=
    (nbg_kappaC_close_ring_aux_primitive (T.nbg m t').mu _ _ hera hmu).congr (fun s _ ↦ rfl)
  exact ((contDiffOn_const.mul himu.exp).mul hOmega).congr hOm

/-- Rows of the node velocity gradient error and the cross strain of layer `m`. -/
theorem timeReg_layer_ring_s_pot_12_aux_sites (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNssR : ∀ (β : ℝ), 0 < β → ∀ (h0 : 0 ≤ Cr β),
      Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) β (Cr β) h0 ≤
        NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n m : ℕ) (hm : 1 ≤ m) (L : ℝ)
    (hBG : ∀ k₁ : ℕ, m ≤ k₁ →
      ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
      T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
      Layer.AmpBound (T.pl.P m) R →
      Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
      Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L)
    (hL1 : 1 ≤ L)
    (hconj : ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, ∀ s ∈ Icc (T.pl.tIn m) t', T.conjFactor m s =
      Real.exp ((T.nbg m t').imu s))
    (hsmD : ∀ k₁ : ℕ, m ≤ k₁ →
      ∀ t' ∈ T.pl.I k₁, ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')),
      T.IsKinOnRing m t' R →
      ContDiffOn ℝ ∞ (fun s ↦ R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m t') (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed s)
        (Icc (T.pl.tIn m) t'))
    (bbar : ℝ) (hbbar0 : 0 ≤ bbar)
    (hbbar : ∀ k₁ : ℕ, m ≤ k₁ →
      ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
      T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
      Layer.AmpBound (T.pl.P m) R →
      Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
      T.pl.manStart (m + 1) < t' →
      ∀ a ≤ n, ∀ s ∈ Icc (T.pl.manStart (m + 1)) t',
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
          (Icc (T.pl.manStart (m + 1)) t')
          s‖ ≤ bbar * L ^ a)
    (Ls : ℝ) (hrateLs : L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) ≤ Ls)
    (hncap : n ≤ (T.pl.P m).m0) :
    ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.manStart (m + 1) ≤ t →
      ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (T.pl.uL m s) (T.nodeRel m s) -
          (T.conjFactor m s * T.pl.Omega m s) • Layer.shearCLM (T.pl.xi m s)) (Ici 0) t‖ ≤
        Ls ^ j' * (T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) * (T.pl.nu m * |T.pl.Theta m t|)) ∧
      |iteratedDerivWithin j' (fun s ↦ inner ℝ (‖T.pl.xi m s‖⁻¹ • T.pl.xi m s)
          ((fderiv ℝ (T.pl.uL m s) (T.nodeRel m s)) (perp (‖T.pl.xi m s‖⁻¹ • T.pl.xi m s))))
            (Ici 0) t| ≤
        Ls ^ j' * (T.pl.N m ^ (-(29 / 8 * (T.pl.P m).β)) * (T.pl.nu m * |T.pl.Theta m t|)) := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hNm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hthr : NStar (T.pl.P m).β ≤ (T.pl.P m).N := by rw [← hNm]; exact hT.thresholds m hm
  have hκ : 0 < κc := hT.kpos
  have hred : ∀ k, 1 ≤ k → T.StateRed Cg k := fun k hk ↦ (hT.state k hk).1
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  have hsm : StrictMono T.pl.t := hsf.t_strictMono
  have hmono : Monotone T.pl.t := hsm.monotone
  have ht0 : T.pl.t 0 = 0 := hsf.t_zero
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← ht0]; exact hmono (Nat.zero_le _)
  have horizon : ∀ t ∈ Ico 0 T.pl.Tstar, ∃ k' : ℕ, 1 ≤ k' ∧ m ≤ k' ∧ t < T.pl.t (k' + 1) ∧
      T.pl.t (k' + 1) ∈ T.pl.I (k' + 1) := by
    intro t ht
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.pl.t k₀ := by
      by_contra hno
      push Not at hno
      have : T.pl.Tstar ≤ t := le_of_tendsto' hsf.t_tendsto hno
      exact absurd ht.2 (not_lt.2 this)
    refine ⟨max k₀ m, le_trans hm (le_max_right _ _), le_max_right _ _,
        lt_of_lt_of_le hk₀ (hmono (by omega)), ?_⟩
    exact ⟨le_rfl, hmono (by omega)⟩
  have hNss : Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ)
      (T.pl.P m).β (Cr (T.pl.P m).β)
      (hΘ.cr0 _ hβ).le ≤ (T.pl.P m).N := (hNssR _ hβ (hΘ.cr0 _ hβ).le).trans hthr
  have hNrate : Layer.NthrRatesRing g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β)
      (hΘ.cr0 _ hβ).le χ₀ hχ ≤
      (T.pl.P m).N :=
    (hΘ.rateR _ hβ).trans hthr
  have hNjs :
      Classical.choose (Layer.layer_jointSmooth_ring g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ)
      ≤ (T.pl.P m).N := le_trans (by unfold Layer.NthrRatesRing; exact le_max_right _ _) hNrate
  intro j' hj' t ht hman
  have htin : T.pl.tIn m < t := by
    have h1 := ((hred (m + 1) (by omega)).man_mem (m + 1) (by omega) le_rfl).1
    have h2 : T.pl.tIn m ≤ T.pl.t m := by
      change T.pl.t (m - 1) ≤ T.pl.t m; exact hmono (Nat.sub_le m 1)
    simp only [Nat.add_sub_cancel] at h1
    linarith
  obtain ⟨k', hk'1, hmk', htlt, hI⟩ := horizon t ht
  set τ : ℝ := T.pl.t (k' + 1)
  have htInT : T.pl.tIn m < T.pl.Tstar := htin.trans ht.2
  have hc0 := hΘ.core (T.pl.tIn m) htIn0 htInT
  have hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0 := by
    intro i hi
    obtain ⟨Cε, -, hjets⟩ := hT.jets
    exact (hjets i (T.pl.tIn m) (show T.pl.t i ≤ T.pl.t (m - 1) from hmono (by omega)) htInT).diffθ
  have hins : T.node m (T.pl.tIn m) = T.xc (T.pl.tIn m) := (hred k' hk'1).node_ins m hm (by omega)
  obtain ⟨hAf, hσ, -⟩ := Tower.K0e_nbg_Aflat T m τ (htin.le.trans htlt.le) hc0.fderiv
      hc0.differentiableAt hdiff hins
  obtain ⟨R, hKin, hAmp, ⟨K₄, hH, hGl⟩, -, -, -, -, hnu, -, hid⟩ :=
    timeReg_layer_ring_s_pot_12_aux_siteIdent NStar Cr Cg K hK χ₀ hχ η T hT m hm (k' + 1)
      (by omega) τ hI hAf
  obtain ⟨K₅, hH5, hGl5, hNP, hBT, hNL, hwin, htm, _, hTheta, -⟩ :=
    timeReg_layer_ring_s_pot_12_aux_siteIdent2 NStar Cr Cg K hK χ₀ hχ η T hT n m hm τ L
      (hBG (k' + 1) (by omega) τ hI) R hKin K₄ hH hAmp hGl
  have htIn₁ : T.pl.tIn m < T.pl.manStart (m + 1) :=
    lt_of_le_of_lt (show T.pl.t (m - 1) ≤ T.pl.t m from hmono (Nat.sub_le m 1)) htm
  have ht₁τ : T.pl.manStart (m + 1) < (T.nbg m τ).τ := lt_of_le_of_lt hman htlt
  have htmem : t ∈ Icc (T.pl.manStart (m + 1)) τ := ⟨hman, htlt.le⟩
  have hampR := hbbar (k' + 1) (by omega) τ hI R K₅ hKin hH5 hAmp hGl5 hNP ht₁τ
  have hrow :=
    Layer.nthrSSRing_spec g K Pr χ₀
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) (T.pl.P m).β
    (Cr (T.pl.P m).β) (hΘ.cr0 _ hβ).le (T.pl.P m) rfl hNss R K₅ (T.pl.N (m - 1)) hH5 hAmp n
      L hBT hncap hNL
    (T.pl.manStart (m + 1)) bbar hwin ht₁τ hampR j' hj' t htmem
  set gD : ℝ → (R2 →L[ℝ] R2) :=
    fun s ↦ fderiv ℝ (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s) 0 +
    R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ) (T.pl.N (m - 1))) (T.pl.P m).thetaSeed s •
      Layer.shearCLM (R.xi (T.pl.P m).N s)
    with hgD
  set gX : ℝ → ℝ := fun s ↦ inner ℝ (‖R.xi (T.pl.P m).N s‖⁻¹ • R.xi (T.pl.P m).N s)
    ((fderiv ℝ (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s) 0)
      (perp (‖R.xi (T.pl.P m).N s‖⁻¹ • R.xi (T.pl.P m).N s)))
  have hfd : ∀ s ∈ Icc (T.pl.tIn m) τ,
      fderiv ℝ (T.pl.uL m s) (T.nodeRel m s) =
        fderiv ℝ (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s) 0 := by
    intro s hs
    have hfun : T.pl.uL m s = fun x ↦
        Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s (x - T.nodeRel m s) :=
      funext ((hid s hs).1)
    rw [hfun, fderiv_comp_sub, sub_self]
  have hEqD : EqOn (fun s ↦ fderiv ℝ (T.pl.uL m s) (T.nodeRel m s) -
      (T.conjFactor m s * T.pl.Omega m s) • Layer.shearCLM (T.pl.xi m s)) gD (Icc
        (T.pl.tIn m) τ) := by
    intro s hs
    obtain ⟨-, -, -, -, -, -, -, hxi, -, hcj⟩ := hid s hs
    obtain ⟨hcO, -⟩ := hcj (hconj (k' + 1) (by omega) τ hI s hs)
    change fderiv ℝ (T.pl.uL m s) (T.nodeRel m s) - (T.conjFactor m s * T.pl.Omega m s) •
        Layer.shearCLM (T.pl.xi m s) = gD s
    rw [hfd s hs, hcO, ← hxi, hgD]
    ext v
    simp [sub_neg_eq_add, neg_smul]
  have hEqX : EqOn (fun s ↦ inner ℝ (‖T.pl.xi m s‖⁻¹ • T.pl.xi m s)
      ((fderiv ℝ (T.pl.uL m s) (T.nodeRel m s)) (perp (‖T.pl.xi m s‖⁻¹ • T.pl.xi m s)))) gX (Icc
        (T.pl.tIn m) τ) := by
    intro s hs
    obtain ⟨-, -, -, -, -, -, -, hxi, -, -⟩ := hid s hs
    change inner ℝ (‖T.pl.xi m s‖⁻¹ • T.pl.xi m s)
      ((fderiv ℝ (T.pl.uL m s) (T.nodeRel m s)) (perp (‖T.pl.xi m s‖⁻¹ • T.pl.xi m s))) = gX s
    rw [hfd s hs, ← hxi]
  have hera : T.pl.tIn m < τ := htin.trans htlt
  obtain ⟨-, -, hVs, -⟩ :=
    Classical.choose_spec (Layer.layer_jointSmooth_ring g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β)
    χ₀ hχ) (T.pl.P m) rfl hNjs R K₅ (T.pl.N (m - 1)) hH5 hAmp
  have h0hp : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    change -(3 * g.r₀ / 4) < (0 : R2) 1
    have : 0 < g.r₀ := g.r₀_pos
    simp; linarith
  have hUs : ContDiffOn ℝ ∞ (fun s ↦
      fderiv ℝ (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s) 0) (Icc (T.pl.tIn m) τ) :=
    timeReg_layer_ring_s_pot_12_aux_fderivSlice hera (Ring3D.s_cyl_4_aux_ce_open _) h0hp
      (fun s x ↦ Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s x) hVs
  obtain ⟨Cx, Cb', _, -, hkin⟩ :=
    Layer.nthrRatesRing_kin g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) (hΘ.cr0 _ hβ).le χ₀ hχ
  obtain ⟨hξF, -, -⟩ := hkin (T.pl.P m) rfl hNrate R K₅ (T.pl.N (m - 1)) hH5 hAmp n L hBT
  have hξs : ContDiffOn ℝ ∞ (fun s ↦ R.xiN s) (Icc (T.pl.tIn m) τ) := hξF.1
  have hxiS : ContDiffOn ℝ ∞ (fun s ↦ R.xi (T.pl.P m).N s) (Icc (T.pl.tIn m) τ) := by
    change ContDiffOn ℝ ∞ (fun s ↦ (T.pl.P m).N • R.xiN s) (Icc (T.pl.tIn m) τ)
    exact (contDiffOn_const (c := (T.pl.P m).N)).smul hξs
  have hxine : ∀ s ∈ Icc (T.pl.tIn m) τ, R.xi (T.pl.P m).N s ≠ 0 :=
    Layer.structuredShearTimeRows_ring_s_asm_3_aux_xi_ne R K₅ hH5
  obtain ⟨hshear, hunit, hperp⟩ :=
    timeReg_layer_aux_smooth_shear (fun s ↦ R.xi (T.pl.P m).N s) hxiS hxine
  have hOmS := hsmD (k' + 1) (by omega) τ hI R hKin
  have hgDs : ContDiffOn ℝ ∞ gD (Icc (T.pl.tIn m) τ) := hUs.add (hOmS.smul hshear)
  have hgXs : ContDiffOn ℝ ∞ gX (Icc (T.pl.tIn m) τ) := hunit.inner ℝ (hUs.clm_apply (hperp hunit))
  have hTD := timeReg_layer_aux_transfer_sub _ gD (T.pl.tIn m) (T.pl.manStart (m + 1)) τ t htIn0
      htIn₁ htmem htlt hEqD hgDs j'
  have hTX := timeReg_layer_aux_transfer_sub _ gX (T.pl.tIn m) (T.pl.manStart (m + 1)) τ t htIn0
      htIn₁ htmem htlt hEqX hgXs j'
  have hrate_pow : (L + bbar * (T.nbg m τ).sigma κc) ^ j' ≤ Ls ^ j' := by
    rw [hσ]
    exact pow_le_pow_left₀ (by positivity) hrateLs j'
  have hGT : R.growth t * (T.pl.P m).thetaSeed = |T.pl.Theta m t| := (hTheta t htmem).symm
  have hNpos : 0 < (T.pl.P m).N := Real.exp_pos _
  have hX0 : 0 ≤ T.pl.nu m * |T.pl.Theta m t| := by
    rw [hnu]
    refine mul_nonneg ?_ (abs_nonneg _)
    change 0 ≤ (T.pl.P m).N * Real.sqrt _
    exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  refine ⟨?_, ?_⟩
  · rw [hTD]
    refine hrow.1.trans ?_
    rw [← hnu, hGT, hNm]
    calc (L + bbar * (T.nbg m τ).sigma κc) ^ j' * (T.pl.P m).N ^ (-(13 / 8 * (T.pl.P m).β)) *
          (T.pl.nu m * |T.pl.Theta m t|)
        ≤ Ls ^ j' * (T.pl.P m).N ^ (-(13 / 8 * (T.pl.P m).β)) * (T.pl.nu m * |T.pl.Theta m t|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hrate_pow (Real.rpow_nonneg hNpos.le _)) hX0
      _ = Ls ^ j' * ((T.pl.P m).N ^ (-(13 / 8 * (T.pl.P m).β)) *
          (T.pl.nu m * |T.pl.Theta m t|)) := by ring
  · rw [hTX]
    refine hrow.2.trans ?_
    rw [← hnu, hGT, hNm]
    calc (L + bbar * (T.nbg m τ).sigma κc) ^ j' * (T.pl.P m).N ^ (-(29 / 8 * (T.pl.P m).β)) *
          (T.pl.nu m * |T.pl.Theta m t|)
        ≤ Ls ^ j' * (T.pl.P m).N ^ (-(29 / 8 * (T.pl.P m).β)) * (T.pl.nu m * |T.pl.Theta m t|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hrate_pow (Real.rpow_nonneg hNpos.le _)) hX0
      _ = Ls ^ j' * ((T.pl.P m).N ^ (-(29 / 8 * (T.pl.P m).β)) *
          (T.pl.nu m * |T.pl.Theta m t|)) := by ring

/-- Rows of the node swirl gradient error of layer `m`. -/
theorem timeReg_layer_ring_s_pot_12_aux_sitesG (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n m : ℕ) (hm : 1 ≤ m) (L : ℝ)
    (hBG : ∀ k₁ : ℕ, m ≤ k₁ →
      ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
      T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
      Layer.AmpBound (T.pl.P m) R →
      Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
      Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L)
    (hL1 : 1 ≤ L)
    (bbar : ℝ) (hbbar0 : 0 ≤ bbar)
    (hbbar : ∀ k₁ : ℕ, m ≤ k₁ →
      ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
      T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
      Layer.AmpBound (T.pl.P m) R →
      Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
      T.pl.manStart (m + 1) < t' →
      ∀ a ≤ n, ∀ s ∈ Icc (T.pl.manStart (m + 1)) t',
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
          (Icc (T.pl.manStart (m + 1)) t')
          s‖ ≤ bbar * L ^ a)
    (Ls : ℝ) (hrateLs : L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) ≤ Ls)
    (hncap : n ≤ (T.pl.P m).m0) :
    ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.manStart (m + 1) ≤ t →
      ‖iteratedDerivWithin j' (fun s ↦ nodeG T m s - T.pl.Theta m s • T.pl.xi m s) (Ici 0) t‖ ≤
        Ls ^ j' * (T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) * T.pl.Agrad m t) := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hNm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hthr : NStar (T.pl.P m).β ≤ (T.pl.P m).N := by rw [← hNm]; exact hT.thresholds m hm
  have hκ : 0 < κc := hT.kpos
  have hred : ∀ k, 1 ≤ k → T.StateRed Cg k := fun k hk ↦ (hT.state k hk).1
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  have hsm : StrictMono T.pl.t := hsf.t_strictMono
  have hmono : Monotone T.pl.t := hsm.monotone
  have ht0 : T.pl.t 0 = 0 := hsf.t_zero
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← ht0]; exact hmono (Nat.zero_le _)
  have horizon : ∀ t ∈ Ico 0 T.pl.Tstar, ∃ k' : ℕ, 1 ≤ k' ∧ m ≤ k' ∧ t < T.pl.t (k' + 1) ∧
      T.pl.t (k' + 1) ∈ T.pl.I (k' + 1) := by
    intro t ht
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.pl.t k₀ := by
      by_contra hno
      push Not at hno
      have : T.pl.Tstar ≤ t := le_of_tendsto' hsf.t_tendsto hno
      exact absurd ht.2 (not_lt.2 this)
    refine ⟨max k₀ m, le_trans hm (le_max_right _ _), le_max_right _ _,
        lt_of_lt_of_le hk₀ (hmono (by omega)), ?_⟩
    exact ⟨le_rfl, hmono (by omega)⟩
  have hNrate : Layer.NthrRatesRing g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β)
      (hΘ.cr0 _ hβ).le χ₀ hχ ≤
      (T.pl.P m).N :=
    (hΘ.rateR _ hβ).trans hthr
  obtain ⟨Cf, Ccr, -, hRates⟩ :=
    Layer.nthrRatesRing_spec g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) (hΘ.cr0 _ hβ).le χ₀ hχ
  intro j' hj' t ht hman
  have htin : T.pl.tIn m < t := by
    have h1 := ((hred (m + 1) (by omega)).man_mem (m + 1) (by omega) le_rfl).1
    have h2 : T.pl.tIn m ≤ T.pl.t m := by
      change T.pl.t (m - 1) ≤ T.pl.t m; exact hmono (Nat.sub_le m 1)
    simp only [Nat.add_sub_cancel] at h1
    linarith
  obtain ⟨k', hk'1, hmk', htlt, hI⟩ := horizon t ht
  set τ : ℝ := T.pl.t (k' + 1)
  have htInT : T.pl.tIn m < T.pl.Tstar := htin.trans ht.2
  have hc0 := hΘ.core (T.pl.tIn m) htIn0 htInT
  have hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0 := by
    intro i hi
    obtain ⟨Cε, -, hjets⟩ := hT.jets
    exact (hjets i (T.pl.tIn m) (show T.pl.t i ≤ T.pl.t (m - 1) from hmono (by omega)) htInT).diffθ
  have hins : T.node m (T.pl.tIn m) = T.xc (T.pl.tIn m) := (hred k' hk'1).node_ins m hm (by omega)
  obtain ⟨hAf, hσ, -⟩ := Tower.K0e_nbg_Aflat T m τ (htin.le.trans htlt.le) hc0.fderiv
      hc0.differentiableAt hdiff hins
  obtain ⟨R, hKin, hAmp, ⟨K₄, hH, hGl⟩, -, -, -, -, _, -, hid⟩ :=
    timeReg_layer_ring_s_pot_12_aux_siteIdent NStar Cr Cg K hK χ₀ hχ η T hT m hm (k' + 1)
      (by omega) τ hI hAf
  obtain ⟨K₅, hH5, hGl5, hNP, hBT, hNL, hwin, htm, _, _, hAgrad⟩ :=
    timeReg_layer_ring_s_pot_12_aux_siteIdent2 NStar Cr Cg K hK χ₀ hχ η T hT n m hm τ L
      (hBG (k' + 1) (by omega) τ hI) R hKin K₄ hH hAmp hGl
  have htIn₁ : T.pl.tIn m < T.pl.manStart (m + 1) :=
    lt_of_le_of_lt (show T.pl.t (m - 1) ≤ T.pl.t m from hmono (Nat.sub_le m 1)) htm
  have ht₁τ : T.pl.manStart (m + 1) < (T.nbg m τ).τ := lt_of_le_of_lt hman htlt
  have htmem : t ∈ Icc (T.pl.manStart (m + 1)) τ := ⟨hman, htlt.le⟩
  have hera : T.pl.tIn m < τ := htin.trans htlt
  have hampR := hbbar (k' + 1) (by omega) τ hI R K₅ hKin hH5 hAmp hGl5 hNP ht₁τ
  have hrow := (hRates (T.pl.P m) rfl hNrate R K₅ (T.pl.N (m - 1)) hH5 hAmp n L hBT hNL).2.2 hncap
    (T.pl.manStart (m + 1)) bbar hwin ht₁τ hampR j' hj' t htmem
  set gG : ℝ → R2 := fun s ↦ Layer.siteGrad (Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) s) +
    R.Theta (Layer.ramp Pr (T.nbg m τ) (T.pl.N (m - 1))) (T.pl.P m).thetaSeed s •
      R.xi (T.pl.P m).N s with hgG
  have hpd : ∀ s ∈ Icc (T.pl.tIn m) τ, ∀ c : Fin 2,
      pd c (T.pl.θL m s) (T.nodeRel m s) =
        pd c (Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) s) 0 := by
    intro s hs c
    have hfun : T.pl.θL m s = fun x ↦
        Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) s (x - T.nodeRel m s) :=
      funext ((hid s hs).2.1)
    unfold pd
    rw [hfun, fderiv_comp_sub, sub_self]
  have hEqG : EqOn (fun s ↦ nodeG T m s - T.pl.Theta m s • T.pl.xi m s) gG
      (Icc (T.pl.tIn m) τ) := by
    intro s hs
    obtain ⟨-, -, -, -, -, -, -, -, hΘξ, -⟩ := hid s hs
    change nodeG T m s - T.pl.Theta m s • T.pl.xi m s = gG s
    rw [hgG]
    simp only [nodeG, Layer.siteGrad, hpd s hs, hΘξ, sub_neg_eq_add]
  obtain ⟨-, _, hξs, hRhat, -, -⟩ :=
    fanBridge_kin_facts NStar Cr Cg K hK χ₀ hχ η T hT hΘ.core m (k' + 1) hm (by omega) τ hI
  have hNjs :
      Classical.choose (Layer.layer_jointSmooth_ring g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ)
      ≤ (T.pl.P m).N := le_trans (by unfold Layer.NthrRatesRing; exact le_max_right _ _) hNrate
  obtain ⟨hΓs, -, -, -⟩ :=
    Classical.choose_spec (Layer.layer_jointSmooth_ring g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β)
    χ₀ hχ) (T.pl.P m) rfl hNjs R K₅ (T.pl.N (m - 1)) hH5 hAmp
  have hsg : ContDiffOn ℝ ∞ (fun s ↦
      Layer.siteGrad (Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) s))
      (Icc (T.pl.tIn m) τ) := by
    have h0 := timeReg_layer_ampRows_ring_s_pot_12_aux_pdSlice hera isOpen_univ (mem_univ (0 : R2))
      (fun s x ↦ Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) s x) hΓs 0
    have h1 := timeReg_layer_ampRows_ring_s_pot_12_aux_pdSlice hera isOpen_univ (mem_univ (0 : R2))
      (fun s x ↦ Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) s x) hΓs 1
    exact ((h0.smul (contDiffOn_const (c := (e 0 : R2)))).add
        (h1.smul (contDiffOn_const (c := (e 1 : R2))))).congr
      (fun s _ ↦ rfl)
  have hRcol : ContDiffOn ℝ ∞ (fun s ↦ T.pl.Rhat m s (T.pl.tIn m) (e 0)) (Icc (T.pl.tIn m) τ) :=
    (hRhat.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦
      ⟨hs, left_mem_Icc.2 hera.le⟩)).clm_apply contDiffOn_const
  have hgrowthT : ContDiffOn ℝ ∞ (T.pl.growth m) (Icc (T.pl.tIn m) τ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hRcol).congr
      (fun s _ ↦ rfl)
  have hgrowth : ContDiffOn ℝ ∞ R.growth (Icc (T.pl.tIn m) τ) :=
    hgrowthT.congr (fun s hs ↦ ((K0h_growth_eq T m τ R hKin s hs).1).symm)
  have hramp : ContDiffOn ℝ ∞ (fun s ↦ Layer.ramp Pr (T.nbg m τ) (T.pl.N (m - 1)) s)
      (Icc (T.pl.tIn m) τ) := by
    have h : ContDiff ℝ ∞ (fun s ↦ Pr.wb (T.pl.N (m - 1) * (s - T.pl.tIn m))) :=
      Pr.hw.smooth.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)))
    exact h.contDiffOn.congr (fun s _ ↦ rfl)
  have hTh : ContDiffOn ℝ ∞ (fun s ↦
      R.Theta (Layer.ramp Pr (T.nbg m τ) (T.pl.N (m - 1))) (T.pl.P m).thetaSeed s)
      (Icc (T.pl.tIn m) τ) := by
    have h := (hramp.mul (contDiffOn_const (c := (T.pl.P m).thetaSeed))).mul hgrowth
    exact h.congr (fun s _ ↦ by unfold Layer.NodeRecipeKin.Theta; ring)
  have hξS : ContDiffOn ℝ ∞ (fun s ↦ R.xi (T.pl.P m).N s) (Icc (T.pl.tIn m) τ) := by
    have h1 : ContDiffOn ℝ ∞ (T.pl.xi m) (Icc (T.pl.tIn m) τ) :=
      hξs.const_smul (T.pl.N m)
    exact h1.congr (fun s hs ↦ (hid s hs).2.2.2.2.2.2.2.1)
  have hgGs : ContDiffOn ℝ ∞ gG (Icc (T.pl.tIn m) τ) := hsg.add (hTh.smul hξS)
  have hTG := timeReg_layer_aux_transfer_sub _ gG (T.pl.tIn m) (T.pl.manStart (m + 1)) τ t htIn0
      htIn₁ htmem htlt hEqG hgGs j'
  have hrate_pow : (L + bbar * (T.nbg m τ).sigma κc) ^ j' ≤ Ls ^ j' := by
    rw [hσ]
    exact pow_le_pow_left₀ (by positivity) hrateLs j'
  have hNpos : 0 < (T.pl.P m).N := Real.exp_pos _
  have hA : R.growth t * (T.pl.P m).thetaSeed * ‖R.xi (T.pl.P m).N t‖ = T.pl.Agrad m t :=
    (hAgrad t htmem).symm
  have hX0 : 0 ≤ T.pl.Agrad m t := by unfold Tower.TowerData.Agrad; positivity
  rw [hTG]
  refine hrow.trans ?_
  rw [hA, hNm]
  calc (L + bbar * (T.nbg m τ).sigma κc) ^ j' * (T.pl.P m).N ^
        (-(13 / 8 * (T.pl.P m).β)) * T.pl.Agrad m t
      ≤ Ls ^ j' * (T.pl.P m).N ^ (-(13 / 8 * (T.pl.P m).β)) * T.pl.Agrad m t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hrate_pow (Real.rpow_nonneg hNpos.le _)) hX0
    _ = Ls ^ j' * ((T.pl.P m).N ^ (-(13 / 8 * (T.pl.P m).β)) * T.pl.Agrad m t) := by ring

/-- Crude rows of `Ψ(s, ρ(s))` along a path `ρ`. -/
private theorem timeReg_layer_ring_s_cyl_8_aux_mpCrude (N : ℕ) : ∃ Cc : ℝ, 0 ≤ Cc ∧
    ∀ {a b : ℝ}, a < b → ∀ (Ψ : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (Icc a b ×ˢ univ) →
    ∀ (ρ : ℝ → R2), ContDiffOn ℝ ∞ ρ (Icc a b) →
    ∀ (M Y : ℝ), 0 ≤ M → 0 ≤ Y →
      (∀ p ≤ N, ∀ k ≤ N, ∀ s ∈ Icc a b,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun σ ↦ Ψ σ x) (Icc a b) s) ≤
          ENNReal.ofReal M) →
      (∀ l, 1 ≤ l → l ≤ N → ∀ s ∈ Icc a b, ‖iteratedDerivWithin l ρ (Icc a b) s‖ ≤ Y) →
      ContDiffOn ℝ ∞ (fun s ↦ Ψ s (ρ s)) (Icc a b) ∧
      ∀ j ≤ N, ∀ s ∈ Icc a b, |iteratedDerivWithin j (fun σ ↦ Ψ σ (ρ σ)) (Icc a b) s| ≤
        Cc * M * (1 + Y) ^ j := by
  obtain ⟨Cc, hCc, h⟩ := Layer.timeRows_movingPoint_ring N
  refine ⟨Cc, hCc, ?_⟩
  intro a b hab Ψ hΨ ρ hρ M Y hM hY hrows hpath
  have hrows' : ∀ n ≤ N, ∀ w : List (Fin 2), n + w.length ≤ N → ∀ s ∈ Icc a b, ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun σ ↦ Ψ σ x) (Icc a b) s) y| ≤
          M * (1 : ℝ) ^ n * (1 : ℝ) ^ w.length := by
    intro n hn w hw s hs y
    rw [one_pow, one_pow, mul_one, mul_one]
    exact Analysis.abs_iterPartial_le_of_cnorm_le hM
        (hrows n hn w.length (by omega) s hs) w le_rfl y
  have hpath' : ∀ n, 1 ≤ n → n ≤ N → ∀ s ∈ Icc a b, ‖iteratedDerivWithin n ρ (Icc a b) s‖ ≤
      Y * (1 : ℝ) ^ n :=
    fun n hn hnN s hs ↦ by rw [one_pow, mul_one]; exact hpath n hn hnN s hs
  obtain ⟨hsm, hb⟩ := h hab Ψ hΨ ρ hρ M 1 1 Y hM zero_le_one le_rfl hY hrows' hpath'
  refine ⟨hsm, fun j hj s hs ↦ (hb j hj s hs).trans (le_of_eq ?_)⟩
  ring

/-- A `C^(k+1)` bound on `g` bounds its partials in `C^k`. -/
private theorem timeReg_layer_ring_s_cyl_8_aux_cnormPd {k : ℕ} {g : R2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : Analysis.cnorm (k + 1) g ≤ ENNReal.ofReal M) (c : Fin 2) : Analysis.cnorm k (pd c g) ≤
      ENNReal.ofReal M := by
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  have hpd : pd c g = iteratedPartialDeriv [c] g := rfl
  rw [hpd, show iteratedPartialDeriv w (iteratedPartialDeriv [c] g) =
      iteratedPartialDeriv (w ++ [c]) g from
    (Analysis.iterPartial_append w [c] g).symm]
  exact Analysis.abs_iterPartial_le_of_cnorm_le hM h (w ++ [c]) (by simp; omega) x

/-- The same for time derivatives of a family. -/
private theorem timeReg_layer_ring_s_cyl_8_aux_pdRows {a b : ℝ} (hab : a < b) (Γ : ℝ → R2 → ℝ)
    (hΓ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Γ z.1 z.2) (Icc a b ×ˢ univ)) (c : Fin 2) {p k : ℕ}
    {M : ℝ} (hM : 0 ≤ M)
    {s : ℝ} (hs : s ∈ Icc a b)
    (h : Analysis.cnorm (k + 1) (fun x ↦ iteratedDerivWithin p (fun σ ↦ Γ σ x) (Icc a b) s) ≤
      ENNReal.ofReal M) :
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun σ ↦ pd c (Γ σ) x) (Icc a b) s) ≤
      ENNReal.ofReal M := by
  have hcomm : (fun x ↦ iteratedDerivWithin p (fun σ ↦ pd c (Γ σ) x) (Icc a b) s) =
      pd c (fun x ↦ iteratedDerivWithin p (fun σ ↦ Γ σ x) (Icc a b) s) := by
    funext x
    exact (Layer.timeRows_recip_aux_comm hab c p Γ hΓ s hs x).symm
  rw [hcomm]
  exact timeReg_layer_ring_s_cyl_8_aux_cnormPd hM h c

/-- Rows of the swirl gradient read along a path. -/
private theorem timeReg_layer_ring_s_cyl_8_aux_thetaMP (N : ℕ) : ∃ Cθ : ℝ, 0 ≤ Cθ ∧
    ∀ {a b : ℝ}, a < b → ∀ (Γ : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Γ z.1 z.2) (Icc a b ×ˢ univ) →
    ∀ (ρ : ℝ → R2), ContDiffOn ℝ ∞ ρ (Icc a b) →
    ∀ (M Y : ℝ), 0 ≤ M → 0 ≤ Y →
      (∀ p ≤ N, ∀ k ≤ N + 1, ∀ s ∈ Icc a b,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun σ ↦ Γ σ x) (Icc a b) s) ≤
          ENNReal.ofReal M) →
      (∀ l, 1 ≤ l → l ≤ N → ∀ s ∈ Icc a b, ‖iteratedDerivWithin l ρ (Icc a b) s‖ ≤ Y) →
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ pd c (Γ s) (ρ s)) (Icc a b) ∧
        ∀ j ≤ N, ∀ s ∈ Icc a b, |iteratedDerivWithin j (fun σ ↦ pd c (Γ σ) (ρ σ)) (Icc a b) s| ≤
          Cθ * M * (1 + Y) ^ j := by
  obtain ⟨Cc, hCc, h⟩ := timeReg_layer_ring_s_cyl_8_aux_mpCrude N
  refine ⟨Cc, hCc, ?_⟩
  intro a b hab Γ hΓ ρ hρ M Y hM hY hrows hpath c
  have hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd c (Γ z.1) z.2) (Icc a b ×ˢ univ) :=
    Layer.timeRows_recip_aux_pd Γ hΓ c
  exact h hab (fun s x ↦ pd c (Γ s) x) hΨ ρ hρ M Y hM hY
    (fun p hp k hk s hs ↦ timeReg_layer_ring_s_cyl_8_aux_pdRows hab Γ hΓ c hM hs
      (hrows p hp (k + 1) (by omega) s hs)) hpath

/-- A field on the half plane times a bump that is one near the node: smooth everywhere, with
comparable rows. -/
private theorem timeReg_layer_ring_aux_cutoffRows (g : RingGeom) (N : ℕ) :
    ∃ (χf : R2 → ℝ) (Kχ : ℝ), 0 ≤ Kχ ∧
    (∀ x : R2, ‖x‖ < g.r₀ / 2 → χf x = 1) ∧
    ∀ {a b : ℝ}, a < b → ∀ (vi : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vi z.1 z.2) (Icc a b ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) →
    ∀ (M : ℝ), 0 ≤ M →
      (∀ p ≤ N, ∀ k ≤ N + 1, ∀ s ∈ Icc a b,
        Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k (fun x ↦
          iteratedDerivWithin p (fun σ ↦ vi σ x) (Icc a b) s) ≤
          ENNReal.ofReal M) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χf z.2 * vi z.1 z.2) (Icc a b ×ˢ univ) ∧
      ∀ p ≤ N, ∀ k ≤ N + 1, ∀ s ∈ Icc a b,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun σ ↦ χf x * vi σ x) (Icc a b) s) ≤
          ENNReal.ofReal (2 ^ (N + 1) * Kχ * M) := by
  have hr := g.r₀_pos
  let χ : ContDiffBump (0 : R2) := ⟨g.r₀ / 2, 5 * g.r₀ / 8, by positivity, by linarith⟩
  set χf : R2 → ℝ := fun x ↦ χ x
  have hχs : ContDiff ℝ ∞ χf := χ.contDiff
  have hχc : HasCompactSupport χf := χ.hasCompactSupport
  have hχ1 : ∀ x : R2, ‖x‖ < g.r₀ / 2 → χf x = 1 := fun x hx ↦
    χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx.le)
  have hχ0 : ∀ x : R2, 5 * g.r₀ / 8 ≤ ‖x‖ → χf x = 0 := fun x hx ↦
    χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
  have hχsupp : tsupport χf = Metric.closedBall (0 : R2) (5 * g.r₀ / 8) := χ.tsupport_eq
  have hfin : ∀ k, Analysis.cnorm k χf ≠ ⊤ :=
    fun k ↦ (Analysis.cnorm_lt_top (hχs.of_le (by exact_mod_cast le_top)) hχc).ne
  set Kχ : ℝ := ∑ k ∈ Finset.range (N + 2), Analysis.cn k χf with hKχ
  have hKχ0 : 0 ≤ Kχ := Finset.sum_nonneg fun k _ ↦ Analysis.cn_nonneg k χf
  have hχjet : ∀ v : List (Fin 2), v.length ≤ N + 1 → ∀ x, |iteratedPartialDeriv v χf x| ≤ Kχ := by
    intro v hv x
    refine (Analysis.abs_iterPartial_le_cn (hfin v.length) v le_rfl x).trans ?_
    rw [hKχ]
    exact Finset.single_le_sum (f := fun k ↦ Analysis.cn k χf) (fun k _ ↦ Analysis.cn_nonneg k χf)
      (Finset.mem_range.2 (by omega))
  refine ⟨χf, Kχ, hKχ0, hχ1, ?_⟩
  intro a b hab vi hvi M hM hrows
  set U : Set R2 := Metric.ball (0 : R2) (11 * g.r₀ / 16) with hU
  have hUo : IsOpen U := Metric.isOpen_ball
  have hx1 : ∀ x : R2, |x 1| ≤ ‖x‖ := fun x ↦ by have := PiLp.norm_apply_le x 1; simpa using this
  have hUH : U ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro x hx
    rw [hU, Metric.mem_ball, dist_zero_right] at hx
    have := (abs_le.1 ((hx1 x).trans hx.le)).1
    change -(3 * g.r₀ / 4) < x 1
    linarith
  have hsuppU : tsupport χf ⊆ U := by
    rw [hχsupp, hU]; exact Metric.closedBall_subset_ball (by linarith)
  have hviU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vi z.1 z.2) (Icc a b ×ˢ U) :=
    hvi.mono (Set.prod_mono le_rfl hUH)
  have hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χf z.2 * vi z.1 z.2) (Icc a b ×ˢ univ) :=
    Layer.time_rates_site_crude_ring_aux_cut χf hχs hsuppU vi hviU
  have hHp : ∀ p, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      iteratedDerivWithin p (fun σ ↦ vi σ z.2) (Icc a b) z.1) (Icc a b ×ˢ U) :=
    fun p ↦ Layer.time_rates_force_good_brace_ring_s_for_3_aux_dtsjU a b hab hUo
      (fun z : ℝ × R2 ↦ vi z.1 z.2) hviU p
  have hHpx : ∀ p, ∀ s ∈ Icc a b,
      ContDiffOn ℝ ∞ (fun x ↦ iteratedDerivWithin p (fun σ ↦ vi σ x) (Icc a b) s) U := by
    intro p s hs
    exact (hHp p).comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx ↦ ⟨hs, hx⟩)
  have hcomm : ∀ p, ∀ s ∈ Icc a b,
      (fun x ↦ iteratedDerivWithin p (fun σ ↦ χf x * vi σ x) (Icc a b) s) =
      fun x ↦ χf x * iteratedDerivWithin p (fun σ ↦ vi σ x) (Icc a b) s := by norm_num
  have hrowsΨ : ∀ p ≤ N, ∀ k ≤ N + 1, ∀ s ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun σ ↦ χf x * vi σ x) (Icc a b) s) ≤
        ENNReal.ofReal (2 ^ (N + 1) * Kχ * M) := by
    intro p hp k hk s hs
    rw [hcomm p s hs]
    refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
    by_cases hxU : x ∈ U
    · have hL := Evolution.abs_iterPartial_mul_le_graded hUo (lam := 1) w χf
        (fun y ↦ iteratedDerivWithin p (fun σ ↦ vi σ y) (Icc a b) s) Kχ M
          (hχs.contDiffOn) (hHpx p s hs)
        (fun v hv y _ ↦ by rw [one_pow, mul_one]; exact hχjet v (hv.trans (hw.trans hk)) y)
        (fun v hv y hy ↦ by
          rw [one_pow, mul_one]
          exact Evolution.abs_iterPartial_le_of_cnormOn hM (hrows p hp (N + 1) le_rfl s hs) v
              (hv.trans (hw.trans hk)) y (hUH hy))
        x hxU
      rw [one_pow, mul_one] at hL
      refine hL.trans ?_
      have h2 : (2 : ℝ) ^ w.length ≤ 2 ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (hw.trans hk)
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hKχ0 hM)
      nlinarith
    · have hxn : x ∉ tsupport χf := fun h ↦ hxU (hsuppU h)
      have hev0 : χf =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hxn
      have hev : (fun y ↦ χf y * iteratedDerivWithin p (fun σ ↦ vi σ y) (Icc a b) s) =ᶠ[𝓝 x] fun _ ↦
          (0 : ℝ) :=
        hev0.mono fun y hy ↦ by simp [hy]
      have h0 := (Filter.EventuallyEq.iteratedPartialDeriv hev w).eq_of_nhds
      rw [h0, Analysis.iterPartial_zero]
      simp only [abs_zero]
      positivity
  exact ⟨hΨ, hrowsΨ⟩

/-- Rows of the velocity gradient read along a path. -/
private theorem timeReg_layer_ring_s_unq_2_aux_velMP (g : RingGeom) (N : ℕ) : ∃ Cv : ℝ, 0 ≤ Cv ∧
    ∀ {a b : ℝ}, a < b → ∀ (vi : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vi z.1 z.2) (Icc a b ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) →
    ∀ (ρ : ℝ → R2), ContDiffOn ℝ ∞ ρ (Icc a b) → (∀ s ∈ Icc a b, ‖ρ s‖ < g.r₀ / 2) →
    ∀ (M Y : ℝ), 0 ≤ M → 0 ≤ Y →
      (∀ p ≤ N, ∀ k ≤ N + 1, ∀ s ∈ Icc a b,
        Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k (fun x ↦
          iteratedDerivWithin p (fun σ ↦ vi σ x) (Icc a b) s) ≤
          ENNReal.ofReal M) →
      (∀ l, 1 ≤ l → l ≤ N → ∀ s ∈ Icc a b, ‖iteratedDerivWithin l ρ (Icc a b) s‖ ≤ Y) →
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ pd c (vi s) (ρ s)) (Icc a b) ∧
        ∀ j ≤ N, ∀ s ∈ Icc a b, |iteratedDerivWithin j (fun σ ↦ pd c (vi σ) (ρ σ)) (Icc a b) s| ≤
          Cv * M * (1 + Y) ^ j := by
  obtain ⟨Cθ, hCθ, hθ⟩ := timeReg_layer_ring_s_cyl_8_aux_thetaMP N
  obtain ⟨χf, Kχ, hKχ0, hχ1, hcut⟩ := timeReg_layer_ring_aux_cutoffRows g N
  refine ⟨Cθ * (2 ^ (N + 1) * Kχ), by positivity, ?_⟩
  intro a b hab vi hvi ρ hρ hρn M Y hM hY hrows hpath c
  obtain ⟨hΨ, hrowsΨ⟩ := hcut hab vi hvi M hM hrows
  obtain ⟨hsmΨ, hbΨ⟩ := hθ hab (fun σ x ↦ χf x * vi σ x) hΨ ρ hρ (2 ^ (N + 1) * Kχ * M) Y
      (by positivity) hY hrowsΨ hpath c
  have hid : ∀ σ ∈ Icc a b, pd c (fun x ↦ χf x * vi σ x) (ρ σ) = pd c (vi σ) (ρ σ) := by
    intro σ hσ
    have hev : (fun x ↦ χf x * vi σ x) =ᶠ[𝓝 (ρ σ)] vi σ := by
      have hB : Metric.ball (0 : R2) (g.r₀ / 2) ∈ 𝓝 (ρ σ) :=
        Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hρn σ hσ)
      filter_upwards [hB] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [hχ1 x hx, one_mul]
    unfold pd
    rw [hev.fderiv_eq]
  have heqOn : EqOn (fun σ ↦ pd c (fun x ↦ χf x * vi σ x) (ρ σ)) (fun σ ↦ pd c (vi σ) (ρ σ))
      (Icc a b) := hid
  refine ⟨hsmΨ.congr fun σ hσ ↦ (hid σ hσ).symm, fun j hj s hs ↦ ?_⟩
  rw [← iteratedDerivWithin_congr heqOn hs]
  calc |iteratedDerivWithin j (fun σ ↦ pd c (fun x ↦ χf x * vi σ x) (ρ σ)) (Icc a b) s|
      ≤ Cθ * (2 ^ (N + 1) * Kχ * M) * (1 + Y) ^ j := hbΨ j hj s hs
    _ = Cθ * (2 ^ (N + 1) * Kχ) * M * (1 + Y) ^ j := by ring

/-- Crude bounds on the time derivatives of the node and site gradients of layer `m`. -/
theorem timeReg_layer_ring_s_cyl_8_aux_siteCrude (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n m : ℕ) (hm : 1 ≤ m) (L : ℝ)
    (hBG : ∀ k₁ : ℕ, m ≤ k₁ →
      ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
      T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
      Layer.AmpBound (T.pl.P m) R →
      Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
      Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L)
    (hnRelC : ∀ k₁ : ℕ, m ≤ k₁ →
      ∀ t' ∈ T.pl.I k₁, ContDiffOn ℝ ∞ (T.nodeRel m) (Icc (T.pl.tIn m) t'))
    (hnRelRows : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, ∀ l, 1 ≤ l → l ≤ n + 1 →
      ∀ s ∈ Icc (T.pl.tIn m) t', ‖iteratedDerivWithin l (T.nodeRel m) (Icc (T.pl.tIn m) t') s‖ ≤ Y)
    (hnRelSmall : ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, ∀ s ∈ Icc (T.pl.tIn m) t',
      ‖T.nodeRel m s‖ < g.r₀ / 2) :
    ∀ j' ≤ n + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
      ‖iteratedDerivWithin j' (nodeG T m) (Ici 0) t‖ ≤ C ∧
      ‖iteratedDerivWithin j' (nodeD T m) (Ici 0) t‖ ≤ C ∧
      ‖iteratedDerivWithin j' (SolutionConstruction.Reg.siteG T.pl m) (Ici 0) t‖ ≤ C ∧
      ‖iteratedDerivWithin j' (SolutionConstruction.Reg.siteD T.pl m) (Ici 0) t‖ ≤ C := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hNm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hthr : NStar (T.pl.P m).β ≤ (T.pl.P m).N := by rw [← hNm]; exact hT.thresholds m hm
  have hκ : 0 < κc := hT.kpos
  have hred : ∀ k, 1 ≤ k → T.StateRed Cg k := fun k hk ↦ (hT.state k hk).1
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  have hsm : StrictMono T.pl.t := hsf.t_strictMono
  have hmono : Monotone T.pl.t := hsm.monotone
  have ht0 : T.pl.t 0 = 0 := hsf.t_zero
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← ht0]; exact hmono (Nat.zero_le _)
  have horizon : ∀ t ∈ Ico 0 T.pl.Tstar, ∃ k' : ℕ, 1 ≤ k' ∧ m ≤ k' ∧ t < T.pl.t (k' + 1) ∧
      T.pl.t (k' + 1) ∈ T.pl.I (k' + 1) := by
    intro t ht
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.pl.t k₀ := by
      by_contra hno
      push Not at hno
      have : T.pl.Tstar ≤ t := le_of_tendsto' hsf.t_tendsto hno
      exact absurd ht.2 (not_lt.2 this)
    refine ⟨max k₀ m, le_trans hm (le_max_right _ _), le_max_right _ _,
        lt_of_lt_of_le hk₀ (hmono (by omega)), ?_⟩
    exact ⟨le_rfl, hmono (by omega)⟩
  have hNrate : Layer.NthrRatesRing g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β)
      (hΘ.cr0 _ hβ).le χ₀ hχ ≤
      (T.pl.P m).N :=
    (hΘ.rateR _ hβ).trans hthr
  have hNjs :
      Classical.choose (Layer.layer_jointSmooth_ring g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ)
      ≤ (T.pl.P m).N := le_trans (by unfold Layer.NthrRatesRing; exact le_max_right _ _) hNrate
  obtain ⟨Cf, Ccr, hC0, hspec⟩ :=
    Layer.nthrRatesRing_spec g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) (hΘ.cr0 _ hβ).le χ₀ hχ
  have hjs :=
    Classical.choose_spec (Layer.layer_jointSmooth_ring g K hK Pr (T.pl.P m).β
        (Cr (T.pl.P m).β) χ₀ hχ)
  obtain ⟨Y, hY0, hY⟩ := hnRelRows
  obtain ⟨Cθ, hCθ0, hθMP⟩ := timeReg_layer_ring_s_cyl_8_aux_thetaMP (n + 1)
  obtain ⟨Cv, hCv0, hvMP⟩ := timeReg_layer_ring_s_unq_2_aux_velMP g (n + 1)
  set Nm : ℝ := (T.pl.P m).N with hNmdef
  set lg : ℝ := Real.log Nm with hlg
  set θP : ℝ := (T.pl.P m).thetaPark with hθP
  set ν : ℝ := T.pl.nu m with hν
  have hNpos : 0 < Nm := by rw [hNmdef]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hθP0 : 0 ≤ θP := by
    rw [hθP]; unfold Layer.LayerParams.thetaPark; exact Real.rpow_nonneg hNpos.le _
  have hν0 : 0 ≤ ν := by
    rw [hν]; unfold Tower.TowerData.nu; rw [hNm]; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  intro j' hj'
  set MΓ : ℝ := ∑ p ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 3),
    Cf (p + k) * lg ^ Cf (p + k) * L ^ p * θP * Nm ^ ((p + k : ℕ) : ℝ)
  set Mv : ℝ := ∑ p ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 3),
    Cf (p + k) * lg ^ Cf (p + k) * L ^ p * ν * θP * Nm ^ ((p + k : ℕ) : ℝ)
  set CG : ℝ := Ccr j' * lg ^ Ccr j' * L ^ j' * θP * Nm ^ ((j' + 1 : ℕ) : ℝ)
  set CD : ℝ := Ccr j' * lg ^ Ccr j' * L ^ j' * ν * θP * Nm ^ ((j' + 1 : ℕ) : ℝ)
  refine ⟨CG + CD + 2 * (Cθ * MΓ * (1 + Y) ^ j') + 4 * (Cv * Mv * (1 + Y) ^ j'), fun t ht htin ↦ ?_⟩
  obtain ⟨k', hk'1, hmk', htlt, hI⟩ := horizon t ht
  set τ : ℝ := T.pl.t (k' + 1)
  have htInT : T.pl.tIn m < T.pl.Tstar := htin.trans ht.2
  have hc0 := hΘ.core (T.pl.tIn m) htIn0 htInT
  have hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0 := by
    intro i hi
    obtain ⟨Cε, -, hjets⟩ := hT.jets
    exact (hjets i (T.pl.tIn m) (show T.pl.t i ≤ T.pl.t (m - 1) from hmono (by omega)) htInT).diffθ
  have hins : T.node m (T.pl.tIn m) = T.xc (T.pl.tIn m) := (hred k' hk'1).node_ins m hm (by omega)
  obtain ⟨hAf, -, -⟩ := Tower.K0e_nbg_Aflat T m τ (htin.le.trans htlt.le) hc0.fderiv
      hc0.differentiableAt hdiff hins
  obtain ⟨R, hKin, hAmp, ⟨K₄, hH, hGl⟩, -, htIn, hτB, _, hnuB, -, hid⟩ :=
    timeReg_layer_ring_s_pot_12_aux_siteIdent NStar Cr Cg K hK χ₀ hχ η T hT m hm (k' + 1)
      (by omega) τ hI hAf
  obtain ⟨K₅, hH5, _, _, hBT, hNL, -, -, -, -, -⟩ :=
    timeReg_layer_ring_s_pot_12_aux_siteIdent2 NStar Cr Cg K hK χ₀ hχ η T hT n m hm τ L
      (hBG (k' + 1) (by omega) τ hI) R hKin K₄ hH hAmp hGl
  have hNe : Real.exp 1 ≤ Nm := hH5.gauge.N_ge
  have hL1 : 1 ≤ L := hH5.gauge.Nprev.1.trans hNL
  have hlg0 : 0 ≤ lg := by
    rw [hlg]
    exact Real.log_nonneg (le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe)
  have hMΓ0 : 0 ≤ MΓ := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun k _ ↦ by
    have := (hC0 (p + k)).1; positivity
  have hMv0 : 0 ≤ Mv := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun k _ ↦ by
    have := (hC0 (p + k)).1; positivity
  have hCG0 : 0 ≤ CG := by have := (hC0 j').2; positivity
  have hCD0 : 0 ≤ CD := by have := (hC0 j').2; positivity
  have hSG0 : 0 ≤ 2 * (Cθ * MΓ * (1 + Y) ^ j') := by positivity
  have hSD0 : 0 ≤ 4 * (Cv * Mv * (1 + Y) ^ j') := by positivity
  have hera : T.pl.tIn m < τ := htin.trans htlt
  have htera : t ∈ Ioo (T.pl.tIn m) τ := ⟨htin, htlt⟩
  obtain ⟨hfields, hcrude, -⟩ :=
    hspec (T.pl.P m) rfl hNrate R K₅ (T.pl.N (m - 1)) hH5 hAmp n L hBT hNL
  obtain ⟨hΓs, -, hvs, -⟩ := hjs (T.pl.P m) rfl hNjs R K₅ (T.pl.N (m - 1)) hH5 hAmp
  rw [htIn, hτB] at hfields hcrude hΓs hvs
  generalize hΓdef : Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) = Γ at hfields hcrude hΓs hid
  generalize hvdef : Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ =
      v at hfields hcrude hvs hid
  have hρC : ContDiffOn ℝ ∞ (fun s ↦ -T.nodeRel m s) (Icc (T.pl.tIn m) τ) :=
    (hnRelC (k' + 1) (by omega) τ hI).neg
  have hρrows : ∀ l, 1 ≤ l → l ≤ n + 1 → ∀ s ∈ Icc (T.pl.tIn m) τ,
      ‖iteratedDerivWithin l (fun s ↦ -T.nodeRel m s) (Icc (T.pl.tIn m) τ) s‖ ≤ Y := by
    intro l hl1 hl s hs
    rw [show (fun s ↦ -T.nodeRel m s) = -T.nodeRel m from rfl, iteratedDerivWithin_neg, norm_neg]
    exact hY (k' + 1) (by omega) τ hI l hl1 hl s hs
  have h1 : ‖iteratedDerivWithin j' (nodeG T m) (Ici 0) t‖ ≤ CG := by
    have heq : EqOn (nodeG T m) (fun s ↦ Layer.siteGrad (Γ s)) (Icc (T.pl.tIn m) τ) := by
      intro s hs
      have hθ := (hid s hs).2.1
      change (pd 0 (T.pl.θL m s) (T.nodeRel m s)) • e 0 +
          (pd 1 (T.pl.θL m s) (T.nodeRel m s)) • e 1 =
        (pd 0 (Γ s) 0) • e 0 + (pd 1 (Γ s) 0) • e 1
      have hfun : T.pl.θL m s = fun x ↦ Γ s (x - T.nodeRel m s) := funext fun x ↦ hθ x
      have hpd : ∀ c, pd c (T.pl.θL m s) (T.nodeRel m s) = pd c (Γ s) 0 := fun c ↦ by
        unfold pd; rw [hfun, fderiv_comp_sub, sub_self]
      rw [hpd 0, hpd 1]
    rw [SolutionConstruction.timeReg_layer_aux_transfer_open _ _ _ _ t htIn0 htera heq j']
    exact (hcrude j' hj' t ⟨htin.le, htlt.le⟩).1
  have h2 : ‖iteratedDerivWithin j' (nodeD T m) (Ici 0) t‖ ≤ CD := by
    have heq : EqOn (nodeD T m) (fun s ↦ fderiv ℝ (v s) 0) (Icc (T.pl.tIn m) τ) := by
      intro s hs
      have hu := (hid s hs).1
      change fderiv ℝ (T.pl.uL m s) (T.nodeRel m s) = fderiv ℝ (v s) 0
      have hfun : T.pl.uL m s = fun x ↦ v s (x - T.nodeRel m s) := funext fun x ↦ hu x
      rw [hfun, fderiv_comp_sub, sub_self]
    rw [SolutionConstruction.timeReg_layer_aux_transfer_open _ _ _ _ t htIn0 htera heq j']
    have h := (hcrude j' hj' t ⟨htin.le, htlt.le⟩).2
    rw [← hnuB] at h
    exact h
  have hΓrows : ∀ p ≤ n + 1, ∀ k ≤ n + 1 + 1, ∀ s ∈ Icc (T.pl.tIn m) τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun σ ↦ Γ σ x) (Icc (T.pl.tIn m) τ) s) ≤
        ENNReal.ofReal MΓ := by
    intro p hp k hk s hs
    refine ((hfields p hp k s hs).1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmem : p ∈ Finset.range (n + 2) := Finset.mem_range.2 (by omega)
    have hmem' : k ∈ Finset.range (n + 3) := Finset.mem_range.2 (by omega)
    have hnn : ∀ p' ∈ Finset.range (n + 2), 0 ≤ ∑ k' ∈ Finset.range (n + 3),
        Cf (p' + k') * lg ^ Cf (p' + k') * L ^ p' * θP * Nm ^ ((p' + k' : ℕ) : ℝ) :=
      fun p' _ ↦ Finset.sum_nonneg fun k' _ ↦ by have := (hC0 (p' + k')).1; positivity
    refine le_trans ?_ (Finset.single_le_sum hnn hmem)
    exact Finset.single_le_sum (f := fun k' ↦
        Cf (p + k') * lg ^ Cf (p + k') * L ^ p * θP * Nm ^ ((p + k' : ℕ) : ℝ))
      (fun k' _ ↦ by have := (hC0 (p + k')).1; positivity) hmem'
  have h3 : ‖iteratedDerivWithin j' (SolutionConstruction.Reg.siteG T.pl m) (Ici 0) t‖ ≤
      2 * (Cθ * MΓ * (1 + Y) ^ j') := by
    obtain ⟨hsmG, hbG⟩ :
        (∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ pd c (Γ s) (-T.nodeRel m s)) (Icc (T.pl.tIn m) τ)) ∧
        ∀ c : Fin 2, ∀ j ≤ n + 1, ∀ s ∈ Icc (T.pl.tIn m) τ,
          |iteratedDerivWithin j (fun σ ↦ pd c (Γ σ) (-T.nodeRel m σ)) (Icc (T.pl.tIn m) τ) s| ≤
              Cθ * MΓ * (1 + Y) ^ j :=
      ⟨fun c ↦ (hθMP hera Γ hΓs _ hρC MΓ Y hMΓ0 hY0 hΓrows hρrows c).1,
       fun c ↦ (hθMP hera Γ hΓs _ hρC MΓ Y hMΓ0 hY0 hΓrows hρrows c).2⟩
    have heq : EqOn (SolutionConstruction.Reg.siteG T.pl m) (fun s ↦
        (pd 0 (Γ s) (-T.nodeRel m s)) • e 0 + (pd 1 (Γ s) (-T.nodeRel m s)) • e 1)
        (Icc (T.pl.tIn m) τ) := fun s hs ↦ (hid s hs).2.2.2.1
    rw [SolutionConstruction.timeReg_layer_aux_transfer_open _ _ _ _ t htIn0 htera heq j']
    have hU : UniqueDiffOn ℝ (Icc (T.pl.tIn m) τ) := uniqueDiffOn_Icc hera
    have htI : t ∈ Icc (T.pl.tIn m) τ := ⟨htin.le, htlt.le⟩
    have hd0 := ((hsmG 0).contDiffWithinAt htI).of_le (show ((j' : ℕ∞) : WithTop ℕ∞) ≤
        ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)
    have hd1 := ((hsmG 1).contDiffWithinAt htI).of_le (show ((j' : ℕ∞) : WithTop ℕ∞) ≤
        ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)
    rw [iteratedDerivWithin_fun_add htI hU (hd0.smul_const _) (hd1.smul_const _),
      iteratedDerivWithin_smul_const htI hU hd0, iteratedDerivWithin_smul_const htI hU hd1]
    have he0 : ‖(e 0 : R2)‖ = 1 := by simp [e]
    have he1 : ‖(e 1 : R2)‖ = 1 := by simp [e]
    calc ‖iteratedDerivWithin j' (fun s ↦ pd 0 (Γ s) (-T.nodeRel m s)) (Icc (T.pl.tIn m) τ)
          t • (e 0 : R2) +
          iteratedDerivWithin j' (fun s ↦ pd 1 (Γ s) (-T.nodeRel m s)) (Icc (T.pl.tIn m) τ)
            t • (e 1 : R2)‖
        ≤ ‖iteratedDerivWithin j' (fun s ↦ pd 0 (Γ s) (-T.nodeRel m s)) (Icc (T.pl.tIn m) τ)
          t • (e 0 : R2)‖ +
          ‖iteratedDerivWithin j' (fun s ↦ pd 1 (Γ s) (-T.nodeRel m s)) (Icc (T.pl.tIn m) τ) t •
            (e 1 : R2)‖ := norm_add_le _ _
      _ ≤ Cθ * MΓ * (1 + Y) ^ j' + Cθ * MΓ * (1 + Y) ^ j' := by
          rw [norm_smul, norm_smul, he0, he1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (hbG 0 j' hj' t htI) (hbG 1 j' hj' t htI)
      _ = 2 * (Cθ * MΓ * (1 + Y) ^ j') := by ring
  have h4 : ‖iteratedDerivWithin j' (SolutionConstruction.Reg.siteD T.pl m) (Ici 0) t‖ ≤
      4 * (Cv * Mv * (1 + Y) ^ j') := by
    have hvrows : ∀ i : Fin 2, ∀ p ≤ n + 1, ∀ k ≤ n + 1 + 1, ∀ s ∈ Icc (T.pl.tIn m) τ,
        Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k
          (fun x ↦ iteratedDerivWithin p (fun σ ↦ v σ x i) (Icc (T.pl.tIn m) τ) s) ≤
            ENNReal.ofReal Mv := by
      intro i p hp k hk s hs
      have h := (hfields p hp k s hs).2.2 i
      rw [← hnuB] at h
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have hmem : p ∈ Finset.range (n + 2) := Finset.mem_range.2 (by omega)
      have hmem' : k ∈ Finset.range (n + 3) := Finset.mem_range.2 (by omega)
      have hnn : ∀ p' ∈ Finset.range (n + 2), 0 ≤ ∑ k' ∈ Finset.range (n + 3),
          Cf (p' + k') * lg ^ Cf (p' + k') * L ^ p' * ν * θP * Nm ^ ((p' + k' : ℕ) : ℝ) :=
        fun p' _ ↦ Finset.sum_nonneg fun k' _ ↦ by have := (hC0 (p' + k')).1; positivity
      refine le_trans ?_ (Finset.single_le_sum hnn hmem)
      exact Finset.single_le_sum (f := fun k' ↦
          Cf (p + k') * lg ^ Cf (p + k') * L ^ p * ν * θP * Nm ^ ((p + k' : ℕ) : ℝ))
        (fun k' _ ↦ by have := (hC0 (p + k')).1; positivity) hmem'
    have hρin : ∀ s ∈ Icc (T.pl.tIn m) τ, ‖-T.nodeRel m s‖ < g.r₀ / 2 := fun s hs ↦ by
      rw [norm_neg]; exact hnRelSmall (k' + 1) (by omega) τ hI s hs
    have hV := fun i : Fin 2 ↦
        hvMP hera (fun σ x ↦ v σ x i) (hvs i) _ hρC hρin Mv Y hMv0 hY0 (hvrows i) hρrows
    have heq : EqOn (SolutionConstruction.Reg.siteD T.pl m) (fun s ↦
        fderiv ℝ (v s) (-T.nodeRel m s))
        (Icc (T.pl.tIn m) τ) :=
      fun s hs ↦ (hid s hs).2.2.1
    rw [SolutionConstruction.timeReg_layer_aux_transfer_open _ _ _ _ t htIn0 htera heq j']
    have hU : UniqueDiffOn ℝ (Icc (T.pl.tIn m) τ) := uniqueDiffOn_Icc hera
    have htI : t ∈ Icc (T.pl.tIn m) τ := ⟨htin.le, htlt.le⟩
    have hentry : ∀ (c i : Fin 2) (s : ℝ), s ∈ Icc (T.pl.tIn m) τ →
        (fderiv ℝ (v s) (-T.nodeRel m s)) (e c) i = pd c (fun x ↦ v s x i) (-T.nodeRel m s) := by
      intro c i s hs
      have hH : -T.nodeRel m s ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
        have h1 : |(-T.nodeRel m s) 1| ≤ ‖-T.nodeRel m s‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 1
        have h2 := hρin s hs
        change -(3 * g.r₀ / 4) < (-T.nodeRel m s) 1
        have := abs_le.1 (h1.trans h2.le); linarith [g.r₀_pos]
      have hdi : ∀ i', DifferentiableAt ℝ (fun x ↦ v s x i') (-T.nodeRel m s) := fun i' ↦ by
        have hsl : ContDiffOn ℝ ∞ (fun x ↦ v s x i') (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
          (hvs i').comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx ↦ ⟨hs, hx⟩
        exact (hsl.differentiableOn (by simp) _ hH).differentiableAt
            ((isOpen_lt continuous_const (by fun_prop : Continuous fun x : R2 ↦ x 1)).mem_nhds hH)
      have hd : DifferentiableAt ℝ (v s) (-T.nodeRel m s) := differentiableAt_euclidean.2 hdi
      have hcomp : fderiv ℝ (fun x ↦ v s x i) (-T.nodeRel m s) =
          (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).comp (fderiv ℝ (v s) (-T.nodeRel m s)) :=
        ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt.comp
          (-T.nodeRel m s) hd.hasFDerivAt).fderiv
      change (fderiv ℝ (v s) (-T.nodeRel m s)) (e c) i =
          fderiv ℝ (fun x ↦ v s x i) (-T.nodeRel m s) (e c)
      rw [hcomp]; rfl
    have hcurve : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (v s) (-T.nodeRel m s))
        (Icc (T.pl.tIn m) τ) := by
      rw [contDiffOn_clm_apply]
      intro y
      rw [contDiffOn_euclidean]
      intro i
      have hlin : ContDiffOn ℝ ∞ (fun s ↦ y 0 * pd 0 (fun x ↦ v s x i) (-T.nodeRel m s) +
          y 1 * pd 1 (fun x ↦ v s x i) (-T.nodeRel m s))
          (Icc (T.pl.tIn m) τ) :=
            (contDiffOn_const.mul (hV i 0).1).add (contDiffOn_const.mul (hV i 1).1)
      refine hlin.congr fun s hs ↦ ?_
      have hy : y = y 0 • e 0 + y 1 • e 1 := eq_smul_e_add_smul_e y
      change (fderiv ℝ (v s) (-T.nodeRel m s) y) i = _
      conv_lhs => rw [hy]
      rw [map_add, map_smul, map_smul, ← hentry 0 i s hs, ← hentry 1 i s hs]
      simp [smul_eq_mul]
    have hent : ∀ c i : Fin 2,
        |(iteratedDerivWithin j' (fun s ↦ fderiv ℝ (v s) (-T.nodeRel m s)) (Icc (T.pl.tIn m) τ) t)
        (e c) i|
        ≤ Cv * Mv * (1 + Y) ^ j' := by
      intro c i
      have hcomm :=
        Layer.timeRows_Xt_aux_clm
          ((EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ R2 (e c)))
        ((hcurve.contDiffWithinAt htI).of_le (show ((j' : ℕ∞) : WithTop ℕ∞) ≤
          ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)) hU htI
      have hfun :
          (fun y ↦ ((EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ R2 (e c)))
            (fderiv ℝ (v y) (-T.nodeRel m y))) =
          fun y ↦ (fderiv ℝ (v y) (-T.nodeRel m y)) (e c) i := rfl
      rw [hfun] at hcomm
      have hval :
          (iteratedDerivWithin j' (fun s ↦ fderiv ℝ (v s) (-T.nodeRel m s)) (Icc (T.pl.tIn m) τ) t)
          (e c) i =
          iteratedDerivWithin j' (fun y ↦ (fderiv ℝ (v y) (-T.nodeRel m y)) (e c) i)
            (Icc (T.pl.tIn m) τ) t := hcomm.symm
      rw [hval, iteratedDerivWithin_congr (fun s hs ↦ hentry c i s hs) htI]
      exact (hV i c).2 j' hj' t htI
    have hA0 : 0 ≤ Cv * Mv * (1 + Y) ^ j' := by positivity
    exact Layer.time_rates_site_crude_ring_aux_opnorm _ _ hA0 hent
  exact ⟨h1.trans (by linarith), h2.trans (by linarith), h3.trans (by linarith),
      h4.trans (by linarith)⟩

/-- Rows of the velocity read along a path. -/
private theorem timeReg_layer_ring_s_cyl_8_aux_valMP (g : RingGeom) (N : ℕ) : ∃ Cv : ℝ, 0 ≤ Cv ∧
    ∀ {a b : ℝ}, a < b → ∀ (vi : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vi z.1 z.2) (Icc a b ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) →
    ∀ (ρ : ℝ → R2), ContDiffOn ℝ ∞ ρ (Icc a b) → (∀ s ∈ Icc a b, ‖ρ s‖ < g.r₀ / 2) →
    ∀ (M Y : ℝ), 0 ≤ M → 0 ≤ Y →
      (∀ p ≤ N, ∀ k ≤ N + 1, ∀ s ∈ Icc a b,
        Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k (fun x ↦
          iteratedDerivWithin p (fun σ ↦ vi σ x) (Icc a b) s) ≤
          ENNReal.ofReal M) →
      (∀ l, 1 ≤ l → l ≤ N → ∀ s ∈ Icc a b, ‖iteratedDerivWithin l ρ (Icc a b) s‖ ≤ Y) →
      ContDiffOn ℝ ∞ (fun s ↦ vi s (ρ s)) (Icc a b) ∧
        ∀ j ≤ N, ∀ s ∈ Icc a b, |iteratedDerivWithin j (fun σ ↦ vi σ (ρ σ)) (Icc a b) s| ≤
          Cv * M * (1 + Y) ^ j := by
  obtain ⟨Cθ, hCθ, hθ⟩ := timeReg_layer_ring_s_cyl_8_aux_mpCrude N
  obtain ⟨χf, Kχ, hKχ0, hχ1, hcut⟩ := timeReg_layer_ring_aux_cutoffRows g N
  refine ⟨Cθ * (2 ^ (N + 1) * Kχ), by positivity, ?_⟩
  intro a b hab vi hvi ρ hρ hρn M Y hM hY hrows hpath
  obtain ⟨hΨ, hrowsΨ⟩ := hcut hab vi hvi M hM hrows
  obtain ⟨hsmΨ, hbΨ⟩ := hθ hab (fun σ x ↦ χf x * vi σ x) hΨ ρ hρ (2 ^ (N + 1) * Kχ * M) Y
      (by positivity) hY
    (fun p hp k hk s hs ↦ hrowsΨ p hp k (by omega) s hs) hpath
  have hid : ∀ σ ∈ Icc a b, χf (ρ σ) * vi σ (ρ σ) = vi σ (ρ σ) := fun σ hσ ↦ by
    rw [hχ1 _ (hρn σ hσ), one_mul]
  have heqOn : EqOn (fun σ ↦ χf (ρ σ) * vi σ (ρ σ)) (fun σ ↦ vi σ (ρ σ)) (Icc a b) := hid
  refine ⟨hsmΨ.congr fun σ hσ ↦ (hid σ hσ).symm, fun j hj s hs ↦ ?_⟩
  rw [← iteratedDerivWithin_congr heqOn hs]
  calc |iteratedDerivWithin j (fun σ ↦ χf (ρ σ) * vi σ (ρ σ)) (Icc a b) s|
      ≤ Cθ * (2 ^ (N + 1) * Kχ * M) * (1 + Y) ^ j := hbΨ j hj s hs
    _ = Cθ * (2 ^ (N + 1) * Kχ) * M * (1 + Y) ^ j := by ring

/-- Rows `(A + B)^j L` of `c u` from rows `A^i` of `c` and `B^i L` of `u`. -/
private theorem timeReg_layer_ring_s_cyl_8_aux_smulRowsEra {a τ A B L : ℝ} (ha : 0 ≤ a)
    (hτ : a < τ) (hA : 0 ≤ A)
    (c : ℝ → ℝ) (u : ℝ → R2) (hc : ContDiffOn ℝ ∞ c (Icc a τ))
    (hu : ContDiffOn ℝ ∞ u (Icc a τ)) (n : ℕ)
    (hcr : ∀ i ≤ n, ∀ x ∈ Ioo a τ, |iteratedDerivWithin i c (Ici 0) x| ≤ A ^ i)
    (hur : ∀ i ≤ n, ∀ x ∈ Ioo a τ, ‖iteratedDerivWithin i u (Ici 0) x‖ ≤ B ^ i * L) :
    ∀ j ≤ n, ∀ x ∈ Ioo a τ, ‖iteratedDerivWithin j (fun s ↦ c s • u s) (Ici 0) x‖ ≤
      (A + B) ^ j * L := by
  intro j hj x hx
  have hxI : x ∈ Icc a τ := ⟨hx.1.le, hx.2.le⟩
  have hU : UniqueDiffOn ℝ (Icc a τ) := uniqueDiffOn_Icc hτ
  have hev : Icc a τ =ᶠ[𝓝 x] Ici 0 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    apply propext
    exact ⟨fun h ↦ (ha.trans h.1 : (0 : ℝ) ≤ y), fun _ ↦ ⟨hy.1.le, hy.2.le⟩⟩
  have hset : ∀ (φ : ℝ → R2) i, iteratedFDerivWithin ℝ i φ (Ici 0) x =
      iteratedFDerivWithin ℝ i φ (Icc a τ) x :=
    fun φ i ↦ (iteratedFDerivWithin_congr_set hev i).symm
  have hsetR : ∀ (φ : ℝ → ℝ) i, iteratedFDerivWithin ℝ i φ (Ici 0) x =
      iteratedFDerivWithin ℝ i φ (Icc a τ) x :=
    fun φ i ↦ (iteratedFDerivWithin_congr_set hev i).symm
  rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, hset]
  have hjN : ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hLz := norm_iteratedFDerivWithin_smul_le (f := c) (g := u) hc hu hU hxI hjN
  refine hLz.trans ?_
  have hterm : ∀ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i c (Icc a τ) x‖ *
      ‖iteratedFDerivWithin ℝ (j - i) u (Icc a τ) x‖ ≤
        (j.choose i : ℝ) * (A ^ i * (B ^ (j - i) * L)) := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 : ‖iteratedFDerivWithin ℝ i c (Icc a τ) x‖ ≤ A ^ i := by
      rw [← hsetR, norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs];
          exact hcr i (hij.trans hj) x hx
    have h2 : ‖iteratedFDerivWithin ℝ (j - i) u (Icc a τ) x‖ ≤ B ^ (j - i) * L := by
      rw [← hset, norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]; exact hur (j - i)
          ((Nat.sub_le j i).trans hj) x hx
    have := mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hA _)
    calc (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i c (Icc a τ) x‖ * ‖iteratedFDerivWithin ℝ
          (j - i) u (Icc a τ) x‖
        = (j.choose i : ℝ) * (‖iteratedFDerivWithin ℝ i c (Icc a τ) x‖ * ‖iteratedFDerivWithin ℝ
          (j - i) u (Icc a τ) x‖) := by ring
      _ ≤ (j.choose i : ℝ) * (A ^ i * (B ^ (j - i) * L)) :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [add_pow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Crude bounds on the time derivatives of the weighted velocity of layer `m` at the centre. -/
theorem timeReg_layer_ring_s_cyl_8_aux_velCrude (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n m : ℕ) (hm : 1 ≤ m) (L : ℝ)
    (hBG : ∀ k₁ : ℕ, m ≤ k₁ →
      ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
      T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
      Layer.AmpBound (T.pl.P m) R →
      Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
      Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L)
    (hnRelC : ∀ k₁ : ℕ, m ≤ k₁ →
      ∀ t' ∈ T.pl.I k₁, ContDiffOn ℝ ∞ (T.nodeRel m) (Icc (T.pl.tIn m) t'))
    (hnRelRows : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, ∀ l, 1 ≤ l → l ≤ n + 1 →
      ∀ s ∈ Icc (T.pl.tIn m) t', ‖iteratedDerivWithin l (T.nodeRel m) (Icc (T.pl.tIn m) t') s‖ ≤ Y)
    (hnRelSmall : ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, ∀ s ∈ Icc (T.pl.tIn m) t',
      ‖T.nodeRel m s‖ < g.r₀ / 2) :
    ∀ j' ≤ n + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
      ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤ C := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hNm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hthr : NStar (T.pl.P m).β ≤ (T.pl.P m).N := by rw [← hNm]; exact hT.thresholds m hm
  have hκ : 0 < κc := hT.kpos
  have hred : ∀ k, 1 ≤ k → T.StateRed Cg k := fun k hk ↦ (hT.state k hk).1
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  have hsm : StrictMono T.pl.t := hsf.t_strictMono
  have hmono : Monotone T.pl.t := hsm.monotone
  have ht0 : T.pl.t 0 = 0 := hsf.t_zero
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← ht0]; exact hmono (Nat.zero_le _)
  have horizon : ∀ t ∈ Ico 0 T.pl.Tstar, ∃ k' : ℕ, 1 ≤ k' ∧ m ≤ k' ∧ t < T.pl.t (k' + 1) ∧
      T.pl.t (k' + 1) ∈ T.pl.I (k' + 1) := by
    intro t ht
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.pl.t k₀ := by
      by_contra hno
      push Not at hno
      have : T.pl.Tstar ≤ t := le_of_tendsto' hsf.t_tendsto hno
      exact absurd ht.2 (not_lt.2 this)
    refine ⟨max k₀ m, le_trans hm (le_max_right _ _), le_max_right _ _,
        lt_of_lt_of_le hk₀ (hmono (by omega)), ?_⟩
    exact ⟨le_rfl, hmono (by omega)⟩
  have hNrate : Layer.NthrRatesRing g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β)
      (hΘ.cr0 _ hβ).le χ₀ hχ ≤
      (T.pl.P m).N :=
    (hΘ.rateR _ hβ).trans hthr
  have hNjs :
      Classical.choose (Layer.layer_jointSmooth_ring g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ)
      ≤ (T.pl.P m).N := le_trans (by unfold Layer.NthrRatesRing; exact le_max_right _ _) hNrate
  obtain ⟨Cf, Ccr, hC0, hspec⟩ :=
    Layer.nthrRatesRing_spec g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) (hΘ.cr0 _ hβ).le χ₀ hχ
  have hjs :=
    Classical.choose_spec (Layer.layer_jointSmooth_ring g K hK Pr (T.pl.P m).β
        (Cr (T.pl.P m).β) χ₀ hχ)
  obtain ⟨Y, hY0, hY⟩ := hnRelRows
  obtain ⟨Cv, _, hvMP⟩ := timeReg_layer_ring_s_cyl_8_aux_valMP g (n + 1)
  obtain ⟨Cχ, hCχ0, hcwt⟩ := cwt_rows_ring NStar Cr Cg T hT (n + 1)
  set Nm : ℝ := (T.pl.P m).N with hNmdef
  set lg : ℝ := Real.log Nm with hlg
  set θP : ℝ := (T.pl.P m).thetaPark with hθP
  set ν : ℝ := T.pl.nu m with hν
  have hNpos : 0 < Nm := by rw [hNmdef]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hθP0 : 0 ≤ θP := by
    rw [hθP]; unfold Layer.LayerParams.thetaPark; exact Real.rpow_nonneg hNpos.le _
  have hν0 : 0 ≤ ν := by
    rw [hν]; unfold Tower.TowerData.nu; rw [hNm]; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hϖ0 : 0 ≤ T.pl.varpiS (m - 1) :=
    le_of_lt ((SolutionConstruction.fan_currency NStar T.pl hT.toCore).2.2.1 (m - 1)).2.1
  intro j' hj'
  set Mv : ℝ := ∑ p ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 3),
    Cf (p + k) * lg ^ Cf (p + k) * L ^ p * ν * θP * Nm ^ ((p + k : ℕ) : ℝ)
  refine ⟨(Cχ * T.pl.varpiS (m - 1) + (1 + Y)) ^ j' * (2 * (Cv * Mv)), fun t ht htin ↦ ?_⟩
  obtain ⟨k', hk'1, hmk', htlt, hI⟩ := horizon t ht
  set τ : ℝ := T.pl.t (k' + 1)
  have htInT : T.pl.tIn m < T.pl.Tstar := htin.trans ht.2
  have hτT : τ < T.pl.Tstar := hsf.t_lt (k' + 1)
  have hc0 := hΘ.core (T.pl.tIn m) htIn0 htInT
  have hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0 := by
    intro i hi
    obtain ⟨Cε, -, hjets⟩ := hT.jets
    exact (hjets i (T.pl.tIn m) (show T.pl.t i ≤ T.pl.t (m - 1) from hmono (by omega)) htInT).diffθ
  have hins : T.node m (T.pl.tIn m) = T.xc (T.pl.tIn m) := (hred k' hk'1).node_ins m hm (by omega)
  obtain ⟨hAf, -, -⟩ := Tower.K0e_nbg_Aflat T m τ (htin.le.trans htlt.le) hc0.fderiv
      hc0.differentiableAt hdiff hins
  obtain ⟨R, hKin, hAmp, ⟨K₄, hH, hGl⟩, -, htIn, hτB, _, hnuB, -, hid⟩ :=
    timeReg_layer_ring_s_pot_12_aux_siteIdent NStar Cr Cg K hK χ₀ hχ η T hT m hm (k' + 1)
      (by omega) τ hI hAf
  obtain ⟨K₅, hH5, _, _, hBT, hNL, -, -, -, -, -⟩ :=
    timeReg_layer_ring_s_pot_12_aux_siteIdent2 NStar Cr Cg K hK χ₀ hχ η T hT n m hm τ L
      (hBG (k' + 1) (by omega) τ hI) R hKin K₄ hH hAmp hGl
  have hNe : Real.exp 1 ≤ Nm := hH5.gauge.N_ge
  have hL1 : 1 ≤ L := hH5.gauge.Nprev.1.trans hNL
  have hlg0 : 0 ≤ lg := by
    rw [hlg]
    exact Real.log_nonneg (le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe)
  have hMv0 : 0 ≤ Mv := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun k _ ↦ by
    have := (hC0 (p + k)).1; positivity
  have hera : T.pl.tIn m < τ := htin.trans htlt
  have htera : t ∈ Ioo (T.pl.tIn m) τ := ⟨htin, htlt⟩
  obtain ⟨hfields, -, -⟩ := hspec (T.pl.P m) rfl hNrate R K₅ (T.pl.N (m - 1)) hH5 hAmp n L hBT hNL
  obtain ⟨-, -, hvs, -⟩ := hjs (T.pl.P m) rfl hNjs R K₅ (T.pl.N (m - 1)) hH5 hAmp
  rw [htIn, hτB] at hfields hvs
  generalize hvdef : Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ = v at hfields hvs hid
  have hρC : ContDiffOn ℝ ∞ (fun s ↦ -T.nodeRel m s) (Icc (T.pl.tIn m) τ) :=
    (hnRelC (k' + 1) (by omega) τ hI).neg
  have hρrows : ∀ l, 1 ≤ l → l ≤ n + 1 → ∀ s ∈ Icc (T.pl.tIn m) τ,
      ‖iteratedDerivWithin l (fun s ↦ -T.nodeRel m s) (Icc (T.pl.tIn m) τ) s‖ ≤ Y := by
    intro l hl1 hl s hs
    rw [show (fun s ↦ -T.nodeRel m s) = -T.nodeRel m from rfl, iteratedDerivWithin_neg, norm_neg]
    exact hY (k' + 1) (by omega) τ hI l hl1 hl s hs
  have hρin : ∀ s ∈ Icc (T.pl.tIn m) τ, ‖-T.nodeRel m s‖ < g.r₀ / 2 := fun s hs ↦ by
    rw [norm_neg]; exact hnRelSmall (k' + 1) (by omega) τ hI s hs
  have hvrows : ∀ i : Fin 2, ∀ p ≤ n + 1, ∀ k ≤ n + 1 + 1, ∀ s ∈ Icc (T.pl.tIn m) τ,
      Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (fun x ↦ iteratedDerivWithin p (fun σ ↦ v σ x i) (Icc (T.pl.tIn m) τ) s) ≤
          ENNReal.ofReal Mv := by
    intro i p hp k hk s hs
    have h := (hfields p hp k s hs).2.2 i
    rw [← hnuB] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hmem : p ∈ Finset.range (n + 2) := Finset.mem_range.2 (by omega)
    have hmem' : k ∈ Finset.range (n + 3) := Finset.mem_range.2 (by omega)
    have hnn : ∀ p' ∈ Finset.range (n + 2), 0 ≤ ∑ k' ∈ Finset.range (n + 3),
        Cf (p' + k') * lg ^ Cf (p' + k') * L ^ p' * ν * θP * Nm ^ ((p' + k' : ℕ) : ℝ) :=
      fun p' _ ↦ Finset.sum_nonneg fun k' _ ↦ by have := (hC0 (p' + k')).1; positivity
    refine le_trans ?_ (Finset.single_le_sum hnn hmem)
    exact Finset.single_le_sum (f := fun k' ↦
        Cf (p + k') * lg ^ Cf (p + k') * L ^ p * ν * θP * Nm ^ ((p + k' : ℕ) : ℝ))
      (fun k' _ ↦ by have := (hC0 (p + k')).1; positivity) hmem'
  have hV := fun i : Fin 2 ↦
      hvMP hera (fun σ x ↦ v σ x i) (hvs i) _ hρC hρin Mv Y hMv0 hY0 (hvrows i) hρrows
  set u : ℝ → R2 := fun s ↦ v s (-T.nodeRel m s)
  have huC : ContDiffOn ℝ ∞ u (Icc (T.pl.tIn m) τ) := by
    rw [contDiffOn_euclidean]; intro i; exact (hV i).1
  have hueq : ∀ s ∈ Icc (T.pl.tIn m) τ, T.pl.uL m s 0 = u s := fun s hs ↦ by
    have h := (hid s hs).1 0; rw [zero_sub] at h; exact h
  have hurow : ∀ i ≤ j', ∀ x ∈ Ioo (T.pl.tIn m) τ, ‖iteratedDerivWithin i u (Ici 0) x‖ ≤
      (1 + Y) ^ i * (2 * (Cv * Mv)) := by
    intro i hi x hx
    rw [SolutionConstruction.timeReg_layer_aux_transfer_open u u _ _ x htIn0 hx (fun _ _ ↦ rfl) i]
    have hxI : x ∈ Icc (T.pl.tIn m) τ := ⟨hx.1.le, hx.2.le⟩
    have hU : UniqueDiffOn ℝ (Icc (T.pl.tIn m) τ) := uniqueDiffOn_Icc hera
    have hcomp : ∀ c : Fin 2, |iteratedDerivWithin i u (Icc (T.pl.tIn m) τ) x c| ≤
        Cv * Mv * (1 + Y) ^ i := by
      intro c
      have hcl := Layer.timeRows_Xt_aux_clm (EuclideanSpace.proj c : R2 →L[ℝ] ℝ)
        (((huC.contDiffWithinAt hxI).of_le (show ((i : ℕ∞) : WithTop ℕ∞) ≤
          ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top))) hU hxI
      have hfun : (fun y ↦ (EuclideanSpace.proj c : R2 →L[ℝ] ℝ) (u y)) = fun y ↦
          v y (-T.nodeRel m y) c := rfl
      rw [hfun] at hcl
      have : iteratedDerivWithin i u (Icc (T.pl.tIn m) τ) x c =
          iteratedDerivWithin i (fun y ↦ v y (-T.nodeRel m y) c) (Icc (T.pl.tIn m) τ) x :=
        hcl.symm
      rw [this]; exact (hV c).2 i (hi.trans hj') x hxI
    have h2 : ‖iteratedDerivWithin i u (Icc (T.pl.tIn m) τ) x‖ ≤
        |iteratedDerivWithin i u (Icc (T.pl.tIn m) τ) x 0| +
        |iteratedDerivWithin i u (Icc (T.pl.tIn m) τ) x 1| := by
      have hdec := eq_smul_e_add_smul_e (iteratedDerivWithin i u (Icc (T.pl.tIn m) τ) x)
      have h0 : ‖(e 0 : R2)‖ = 1 := by simp [e]
      have h1 : ‖(e 1 : R2)‖ = 1 := by simp [e]
      calc ‖iteratedDerivWithin i u (Icc (T.pl.tIn m) τ) x‖
          = ‖iteratedDerivWithin i u (Icc (T.pl.tIn m) τ) x 0 • (e 0 : R2) +
            iteratedDerivWithin i u (Icc (T.pl.tIn m) τ) x 1 • (e 1 : R2)‖ := by rw [← hdec]
        _ ≤ ‖iteratedDerivWithin i u (Icc (T.pl.tIn m) τ) x 0 • (e 0 : R2)‖ +
            ‖iteratedDerivWithin i u (Icc (T.pl.tIn m) τ) x 1 • (e 1 : R2)‖ := norm_add_le _ _
        _ = _ := by rw [norm_smul, norm_smul, h0, h1, mul_one, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
    calc ‖iteratedDerivWithin i u (Icc (T.pl.tIn m) τ) x‖ ≤ Cv * Mv * (1 + Y) ^ i +
          Cv * Mv * (1 + Y) ^ i := h2.trans (add_le_add (hcomp 0) (hcomp 1))
      _ = (1 + Y) ^ i * (2 * (Cv * Mv)) := by ring
  obtain ⟨hcwC, -, hcwR⟩ := hcwt m hm
  have hcC : ContDiffOn ℝ ∞ (T.cwt m) (Icc (T.pl.tIn m) τ) := hcwC.mono fun s hs ↦
      ⟨htIn0.trans hs.1, lt_of_le_of_lt hs.2 hτT⟩
  have hcrow : ∀ i ≤ j', ∀ x ∈ Ioo (T.pl.tIn m) τ, |iteratedDerivWithin i (T.cwt m) (Ici 0) x| ≤
      (Cχ * T.pl.varpiS (m - 1)) ^ i := by
    intro i hi x hx
    rw [mul_pow]
    exact hcwR i (hi.trans hj') x ⟨hx.1.le, hx.2.trans hτT⟩
  have hprod := timeReg_layer_ring_s_cyl_8_aux_smulRowsEra htIn0 hera (mul_nonneg hCχ0 hϖ0)
    (T.cwt m) u hcC huC j' hcrow hurow j' le_rfl t htera
  have hev : (fun s ↦ T.cwt m s • T.pl.uL m s 0) =ᶠ[𝓝[Ici 0] t] fun s ↦ T.cwt m s • u s := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds htin htlt)] with s hs
    rw [hueq s ⟨hs.1.le, hs.2.le⟩]
  rw [hev.iteratedDerivWithin_eq (by rw [hueq t ⟨htin.le, htlt.le⟩])]
  exact hprod

/-- The recorded vorticity of layer `m` is the recipe vorticity at the offset from its node. -/
private theorem timeReg_layer_ring_s_pot_12_aux_omIdent (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m) (k₁ : ℕ) (hk₁ : m ≤ k₁) (t' : ℝ) (ht' : t' ∈ T.pl.I k₁)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (hKin : T.IsKinOnRing m t' R) :
    ∀ s ∈ Icc (T.pl.tIn m) t', ∀ x,
      T.pl.omL m s x = Layer.omegaLayerR Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s
        (x - T.nodeRel m s) := by
  obtain ⟨-, -, -, -, hsz⟩ := hT.older k₁ (hm.trans hk₁) t' ht' m hm hk₁
  obtain ⟨R', hKin', tv, -, -, -, -, hωL', -, -⟩ := hsz
  have hcg := Tower.layerR_congr_of_isKinOnRing K T m t' (T.pl.N (m - 1)) χ₀ R R' hKin hKin'
  intro s hs x
  rw [hωL' s hs x, (hcg s hs _).2.1]

/-- Time rows of the swirl, vorticity and velocity of layer `m` seen from its node. -/
theorem timeReg_layer_ring_s_pot_12_aux_fieldsNode (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n m : ℕ) (hm : 1 ≤ m) (L : ℝ)
    (hBG : ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
      ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
        T.IsKinOnRing m t' R →
        Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
        Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L) :
    ∀ j' ≤ n + 1, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn m ≤ τ then T.pl.θL m τ (T.nodeRel m τ + y) else 0) t) ≤
        ENNReal.ofReal (CfR Cr K hK χ₀ hχ T m (j' + k) * Real.log (T.pl.N m) ^ CfR Cr K hK χ₀ hχ T m
          (j' + k) * L ^ j' *
          (T.pl.P m).thetaPark * T.pl.N m ^ ((j' + k : ℕ) : ℝ)) ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn m ≤ τ then T.pl.omL m τ (T.nodeRel m τ + y) else 0) t) ≤
        ENNReal.ofReal (CfR Cr K hK χ₀ hχ T m (j' + k) * Real.log (T.pl.N m) ^ CfR Cr K hK χ₀ hχ T m
          (j' + k) * L ^ j' *
          T.pl.nu m * (T.pl.P m).thetaPark * T.pl.N m ^ ((j' + k : ℕ) : ℝ)) ∧
      ∀ i : Fin 2, Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k
          (SolutionConstruction.Designed.dtj j' (fun τ y ↦
            if T.pl.tIn m ≤ τ then T.pl.uL m τ (T.nodeRel m τ + y) i else 0) t) ≤
        ENNReal.ofReal (CfR Cr K hK χ₀ hχ T m (j' + k) * Real.log (T.pl.N m) ^ CfR Cr K hK χ₀ hχ T m
          (j' + k) * L ^ j' *
          T.pl.nu m * (T.pl.P m).thetaPark * T.pl.N m ^ ((j' + k : ℕ) : ℝ)) := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hNm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hthr : NStar (T.pl.P m).β ≤ (T.pl.P m).N := by rw [← hNm]; exact hT.thresholds m hm
  have hκ : 0 < κc := hT.kpos
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← hsf.t_zero]; exact hmono (Nat.zero_le _)
  have hmax : max (Cr (T.pl.P m).β) 0 = Cr (T.pl.P m).β := max_eq_left (hΘ.cr0 _ hβ).le
  have key : ∀ (c : ℝ) (hc : 0 ≤ c), c = Cr (T.pl.P m).β →
      Layer.NthrRatesRing g K hK Pr (T.pl.P m).β c hc χ₀ hχ ≤ (T.pl.P m).N ∧
      ∀ {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κc (T.pl.P m).M B)
      (K₅ : Layer.S4Const),
        Layer.RecipeHyp (T.pl.P m) R K₅ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.RecipeHyp (T.pl.P m) R K₅ (T.pl.N (m - 1)) c := by
    intro c hc hce; subst hce; exact ⟨(hΘ.rateR _ hβ).trans hthr, fun R K₅ h ↦ h⟩
  obtain ⟨hNrate, hHup⟩ := key (max (Cr (T.pl.P m).β) 0) (le_max_right _ _) hmax
  have hspec :=
    Classical.choose_spec (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
        (le_max_right _ _) χ₀ hχ)
  obtain ⟨Ccr, _, hRates⟩ := hspec
  intro j' hj' k t ht htin
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.pl.t k₀ := by
    by_contra hno; push Not at hno
    exact absurd ht.2 (not_lt.2 (le_of_tendsto' hsf.t_tendsto hno))
  set k' := max k₀ m
  have hmk' : m ≤ k' := le_max_right _ _
  have htlt : t < T.pl.t (k' + 1) := lt_of_lt_of_le hk₀ (hmono (by omega))
  have hI : T.pl.t (k' + 1) ∈ T.pl.I k' := ⟨hmono (Nat.le_succ _), le_rfl⟩
  set τ := T.pl.t (k' + 1)
  have htInT : T.pl.tIn m < T.pl.Tstar := htin.trans ht.2
  have hc0 := hΘ.core (T.pl.tIn m) htIn0 htInT
  have hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0 := by
    intro i hi
    obtain ⟨Cε, -, hjets⟩ := hT.jets
    exact (hjets i (T.pl.tIn m) (show T.pl.t i ≤ T.pl.t (m - 1) from hmono (by omega)) htInT).diffθ
  have hins : T.node m (T.pl.tIn m) = T.xc (T.pl.tIn m) :=
    ((hT.state k' (by omega)).1).node_ins m hm (by omega)
  obtain ⟨hAf, -, -⟩ := Tower.K0e_nbg_Aflat T m τ (htin.le.trans htlt.le) hc0.fderiv
      hc0.differentiableAt hdiff hins
  obtain ⟨R, hKin, hAmp, ⟨K₄, hH, hGl⟩, -, -, -, -, hnu, -, hid⟩ :=
    timeReg_layer_ring_s_pot_12_aux_siteIdent NStar Cr Cg K hK χ₀ hχ η T hT m hm k' hmk' τ hI hAf
  obtain ⟨K₅, _, -, -, -, hH5, hGl5, hNP5⟩ :=
    timeReg_layer_ampRows_ring_s_pot_12_aux_kinConstRaise R K₄ (T.pl.N (m - 1))
      (Cr (T.pl.P m).β) hH hGl
  have hBT := hBG k' hmk' τ hI R K₅ hKin hH5 hAmp hGl5 hNP5
  have hNL : T.pl.N (m - 1) ≤ L := hNP5.trans hBT.planar.P_le
  obtain ⟨hrows, -, -⟩ := hRates (T.pl.P m) rfl hNrate R K₅ (T.pl.N (m - 1)) (hHup R K₅ hH5)
      hAmp n L hBT hNL
  have htera : t ∈ Ioo (T.pl.tIn m) τ := ⟨htin, htlt⟩
  have hθ : ∀ y : R2, EqOn (fun s ↦ if T.pl.tIn m ≤ s then T.pl.θL m s (T.nodeRel m s + y) else 0)
      (fun s ↦ Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) s y) (Icc (T.pl.tIn m) τ) := by
    intro y s hs
    change (if T.pl.tIn m ≤ s then T.pl.θL m s (T.nodeRel m s + y) else 0) = _
    rw [ite_eq_left hs.1, (hid s hs).2.1, add_sub_cancel_left]
  have hω : ∀ y : R2, EqOn (fun s ↦ if T.pl.tIn m ≤ s then T.pl.omL m s (T.nodeRel m s + y) else 0)
      (fun s ↦ Layer.omegaLayerR Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s y) (Icc (T.pl.tIn m) τ) := by
    intro y s hs
    change (if T.pl.tIn m ≤ s then T.pl.omL m s (T.nodeRel m s + y) else 0) = _
    rw [ite_eq_left hs.1, timeReg_layer_ring_s_pot_12_aux_omIdent NStar Cr Cg K hK χ₀ hχ η T hT m hm
        k' hmk' τ hI R hKin s hs (T.nodeRel m s + y),
      add_sub_cancel_left]
  have hu : ∀ (y : R2) (i : Fin 2),
      EqOn (fun s ↦ if T.pl.tIn m ≤ s then T.pl.uL m s (T.nodeRel m s + y) i else 0)
      (fun s ↦ Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s y i) (Icc (T.pl.tIn m) τ) := by
    intro y i s hs
    change (if T.pl.tIn m ≤ s then T.pl.uL m s (T.nodeRel m s + y) i else 0) = _
    rw [ite_eq_left hs.1, (hid s hs).1, add_sub_cancel_left]
  have hdtj : ∀ (F : ℝ → R2 → ℝ) (G : ℝ → R2 → ℝ),
      (∀ y, EqOn (fun s ↦ F s y) (fun s ↦ G s y) (Icc (T.pl.tIn m) τ)) →
      SolutionConstruction.Designed.dtj j' F t = fun y ↦
        iteratedDerivWithin j' (fun s ↦ G s y) (Icc (T.pl.tIn m) τ) t := by
    intro F G hFG; funext y
    exact SolutionConstruction.timeReg_layer_aux_transfer_open (fun s ↦ F s y) (fun s ↦ G s y)
        (T.pl.tIn m) τ t htIn0
        htera (hFG y) j'
  obtain ⟨hγ, hωr, hvr⟩ := hrows j' hj' k t ⟨htin.le, htlt.le⟩
  have hnu' : (T.nbg m τ).nu κc (T.pl.P m).N = T.pl.nu m := hnu.symm
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [hdtj _ _ hθ, hNm]; exact hγ
  · rw [hdtj _ _ hω, hNm, ← hnu']; exact hωr
  · rw [hdtj (fun τ y ↦ if T.pl.tIn m ≤ τ then T.pl.uL m τ (T.nodeRel m τ + y) i else 0) _
        (fun y ↦ hu y i), hNm, ← hnu']
    exact hvr i

end SolutionConstruction
end Ring
end EulerBlowup
