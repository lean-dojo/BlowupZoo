/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStepSlow.Riccati
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth
import EulerBlowup.SolutionConstruction.FanRing.Order0
import EulerBlowup.SolutionConstruction.LayerRows.FanBridge
import EulerBlowup.SolutionConstruction.LayerRows.Layer
import EulerBlowup.SolutionConstruction.LayerRows.NodeVel
import EulerBlowup.SolutionConstruction.LayerRows.SiteGradDisp
import EulerBlowup.SolutionConstruction.TimeRegularity.NodeTh
import EulerBlowup.SolutionConstruction.TimeRegularity.Readout

public import EulerBlowup.SolutionConstruction.TimeRegularity.Zero.CentreControl
public import EulerBlowup.Layer.TimeRates.CoMovingBall

/-!
# Time regularity at order zero

The time regularity record `TimeRegR` holds at order `0` (`timeRegR_zero`). Its rows come from the
`C^k` bounds on the background swirl (`timeRegR_zero_aux_gamBar`), the rows of the weighted layer
velocity at the centre (`timeRegR_zero_aux_nodeVel`, `timeRegR_zero_aux_NV0`), node rows with first
derivatives bounded uniformly in the layer (`timeRegR_zero_aux_nodeU`), and the rows of the node
correction `Mgrad` from its parts `MgradLayers` and `Msteer`
(`timeRegR_zero_aux_Mgrad_rows_of_split`). The control, vorticity, swirl and buoyancy rows at order
zero are in `EulerBlowup.SolutionConstruction.TimeRegularity.Zero.ReducedRows`, and the bounds
on the centre, the control and the node component in
`EulerBlowup.SolutionConstruction.TimeRegularity.Zero.CentreControl`.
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
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- `C^k` bounds `CgamR` on the background swirl, which is smooth and compactly supported. -/
private theorem timeRegR_zero_aux_gamBar (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    (∀ k : ℕ, cnorm k T.GamBar ≤ ENNReal.ofReal (CgamR g b k)) ∧
    (ContDiff ℝ ∞ T.GamBar ∧ HasCompactSupport T.GamBar ∧ ∀ k : ℕ, cnorm k T.GamBar < ⊤) := by
  have heq : T.GamBar = b.GamBar := hT.base.GamBar_eq
  have hsm := timeReg_layer_ampRows_ring_s_pot_12_aux_bg_gamBar_smooth b
  have hcs := timeReg_bgTimeData_ring_s_tr_1_aux_gamBar_supp b
  have hfin : ∀ k, cnorm k b.GamBar < ⊤ := fun k ↦ by
    rw [cnorm_eq_cm24]
    exact Analysis.cnorm_lt_top (hsm.of_le (by exact_mod_cast le_top)) hcs
  rw [heq]
  exact ⟨fun k ↦ (cnorm_gamBar_eq g b k (hfin k)).le, hsm, hcs, hfin⟩

/-- The centre is smooth on every `[0, t (k + 1)]`. -/
theorem timeRegR_zero_aux_xc_prefix (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) :
    ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))) := fun k ↦
  hΘ.xc.mono fun _ hu ↦
    ⟨hu.1, lt_of_le_of_lt hu.2 ((staircase_facts_ring NStar Cr Cg T hT).t_lt (k + 1))⟩

/-- Rows `Ls^j' Lv` after `t_m` and `Ls'^(j'+1) Lv'` before it of the weighted layer velocity at the
centre, from the node rows and the rows of `Omega`. -/
theorem timeRegR_zero_aux_nodeVel (Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (n : ℕ)
    (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hstub :
    ∀ (Kn : ℝ), 1 ≤ Kn → ∀ (Cδ : ℝ), 1 ≤ Cδ → ∀ (KS : ℝ), 1 ≤ KS → ∀ (KΩ : ℝ), 0 ≤ KΩ →
    ∃ Kv : ℝ, 1 ≤ Kv ∧ ∀ (m : ℕ), 1 ≤ m → n ≤ (T.pl.P m).m0 →
      Kn * Snd Cg T n m ≤ Cδ * (T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) *
        (T.pl.P m).gauge (Cg (T.pl.P m).β)) →
      Kn * SndGrow Cg T n m ≤ Cδ *
        (T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β)) →
      Kn * Snd Cg T n m ≤ KS → Kn * SndGrow Cg T n m ≤ KS →
      T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤ min (1 / 8) (g.R₀ / 16) →
      (∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 → ∀ t ∈ Ico 0 T.pl.Tstar,
        T.pl.tIn m ≤ t →
          (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
            (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
          (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
            (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1))) →
      (∀ a ≤ n + 1, ∀ k₁, 1 ≤ k₁ → m ≤ k₁ → ∀ s ∈ Ico (T.pl.t k₁) (T.pl.t (k₁ + 1)),
        s < T.pl.Tstar →
          |iteratedDerivWithin a (T.pl.Omega m) (Ici 0) s| ≤
              KΩ * T.pl.sigmaFlat m * T.pl.Ufan m k₁ a) →
      ∀ (L : ℝ), (SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
              ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
              T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
              (Cr (T.pl.P m).β) → Layer.AmpBound (T.pl.P m) R →
              Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
              Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L) →
      ∀ (bbar bbar' : ℝ), 0 ≤ bbar → 0 ≤ bbar' →
        (∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
              ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
              T.IsKinOnRing m t' R →
          Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
              Layer.AmpBound (T.pl.P m) R →
          Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
          ∀ a ≤ n, ∀ s ∈ Icc (T.pl.t m) t',
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc (T.pl.t m) t') s‖ ≤
              bbar * L ^ a) →
        (∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
              ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
              T.IsKinOnRing m t' R →
          Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
              Layer.AmpBound (T.pl.P m) R →
          Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
          ∀ a ≤ n, ∀ s ∈ Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m),
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
              (Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m)) s‖ ≤ bbar' * L ^ a) →
        (n ≤ (T.pl.P m).m0 + 1 → ∀ j', j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
              ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
            (T.pl.t m ≤ t → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
              (Ici (T.pl.tIn m)) t| ≤
              (Kn * SndN T m) *
                (Kn * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m)) ^ j') ∧
            (t < T.pl.t m → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
              (Ici (T.pl.tIn m)) t| ≤
              (Kn * SndNGrow Cg T m) * (Kn *
                (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m)) ^ j')) →
        ∃ Ls Ls' Lv Lv' : ℝ, 1 ≤ Ls ∧ 1 ≤ Ls' ∧ 0 ≤ Lv ∧ 0 ≤ Lv' ∧
          Ls ≤ Kv * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) +
              Rnd Cg T n m + T.pl.varpiS (m - 1)) ∧
          Ls' ≤ Kv * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) +
              RndGrow Cg T n m + T.pl.varpiS (m - 1)) ∧
          Lv ≤ Kv * LvPin Cg T m ∧ Lv' ≤ Kv * LvGrow Cg T m ∧
          ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
            (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0)
              (Ici 0) t‖ ≤ Ls ^ j' * Lv) ∧
            (t < T.pl.t m → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
              Ls' ^ (j' + 1) * Lv'))
    (hnodeRel : ∀ m : ℕ, 1 ≤ m →
      (∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 → ∀ t ∈ Ico 0 T.pl.Tstar,
              T.pl.tIn m ≤ t →
          (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
              (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
          (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
              (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1))))
    (hΩ : ∃ KΩ : ℝ, 0 ≤ KΩ ∧ ∀ m : ℕ, 1 ≤ m →
      (∀ a ≤ n + 1, ∀ k₁, 1 ≤ k₁ → m ≤ k₁ → ∀ s ∈ Ico (T.pl.t k₁) (T.pl.t (k₁ + 1)),
              s < T.pl.Tstar →
          |iteratedDerivWithin a (T.pl.Omega m) (Ici 0) s| ≤
              KΩ * T.pl.sigmaFlat m * T.pl.Ufan m k₁ a))
    (hNN : ∀ m : ℕ, 1 ≤ m → n ≤ (T.pl.P m).m0 →
      ∀ (L : ℝ), (SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
              ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
              T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
              (Cr (T.pl.P m).β) → Layer.AmpBound (T.pl.P m) R →
              Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
              Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L) →
      ∀ (bbar bbar' : ℝ), 0 ≤ bbar → 0 ≤ bbar' →
        (∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
              ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
              T.IsKinOnRing m t' R →
          Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
              Layer.AmpBound (T.pl.P m) R →
          Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
          ∀ a ≤ n, ∀ s ∈ Icc (T.pl.t m) t',
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc (T.pl.t m) t') s‖ ≤
              bbar * L ^ a) →
        (∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
              ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
              T.IsKinOnRing m t' R →
          Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
              Layer.AmpBound (T.pl.P m) R →
          Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
          ∀ a ≤ n, ∀ s ∈ Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m),
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
              (Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m)) s‖ ≤ bbar' * L ^ a) →
        (n ≤ (T.pl.P m).m0 + 1 → ∀ j', j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
              ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
            (T.pl.t m ≤ t → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
              (Ici (T.pl.tIn m)) t| ≤
              (Kn * SndN T m) *
                (Kn * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m)) ^ j') ∧
            (t < T.pl.t m → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
              (Ici (T.pl.tIn m)) t| ≤
              (Kn * SndNGrow Cg T m) * (Kn *
                (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m)) ^ j'))) :
    ∀ (Cδ : ℝ), 1 ≤ Cδ → ∀ (KS : ℝ), 1 ≤ KS →
    ∃ Kv : ℝ, 1 ≤ Kv ∧ ∀ (m : ℕ), 1 ≤ m → n ≤ (T.pl.P m).m0 →
      Kn * Snd Cg T n m ≤ Cδ * (T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) *
              (T.pl.P m).gauge (Cg (T.pl.P m).β)) →
      Kn * SndGrow Cg T n m ≤ Cδ *
              (T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β)) →
      Kn * Snd Cg T n m ≤ KS → Kn * SndGrow Cg T n m ≤ KS →
      T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤ min (1 / 8) (g.R₀ / 16) →
      ∀ (L : ℝ), (SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
              ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
              T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
              (Cr (T.pl.P m).β) → Layer.AmpBound (T.pl.P m) R →
              Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
              Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L) →
      ∀ (bbar bbar' : ℝ), 0 ≤ bbar → 0 ≤ bbar' →
        (∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
              ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
              T.IsKinOnRing m t' R →
          Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
              Layer.AmpBound (T.pl.P m) R →
          Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
          ∀ a ≤ n, ∀ s ∈ Icc (T.pl.t m) t',
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc (T.pl.t m) t') s‖ ≤
              bbar * L ^ a) →
        (∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
              ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
              T.IsKinOnRing m t' R →
          Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
              Layer.AmpBound (T.pl.P m) R →
          Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
          ∀ a ≤ n, ∀ s ∈ Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m),
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
              (Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m)) s‖ ≤ bbar' * L ^ a) →
        ∃ Ls Ls' Lv Lv' : ℝ, 1 ≤ Ls ∧ 1 ≤ Ls' ∧ 0 ≤ Lv ∧ 0 ≤ Lv' ∧
          Ls ≤ Kv * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) +
              Rnd Cg T n m + T.pl.varpiS (m - 1)) ∧
          Ls' ≤ Kv * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) +
              RndGrow Cg T n m + T.pl.varpiS (m - 1)) ∧
          Lv ≤ Kv * LvPin Cg T m ∧ Lv' ≤ Kv * LvGrow Cg T m ∧
          ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
            (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0)
              (Ici 0) t‖ ≤ Ls ^ j' * Lv) ∧
            (t < T.pl.t m → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
              Ls' ^ (j' + 1) * Lv') := by
  intro Cδ hCδ KS hKS
  obtain ⟨KΩ, hKΩ0, hΩ'⟩ := hΩ
  obtain ⟨Kv, hKv, h⟩ := hstub Kn hKn Cδ hCδ KS hKS KΩ hKΩ0
  refine ⟨Kv, hKv, fun m hm hn0 h1 h2 h3 h4 h5 L hlic bbar bbar' hb hb' hP hG ↦ ?_⟩
  exact h m hm hn0 h1 h2 h3 h4 h5 (hnodeRel m hm) (hΩ' m hm) L hlic bbar bbar' hb hb' hP hG
    (hNN m hm hn0 L hlic bbar bbar' hb hb' hP hG)

/-- Normal node rows of order `1` with rates `Rnd` give the rows with the rates
`L + bbar √(κc Aflat4) + Rnd` and any larger constant. -/
private theorem timeRegR_zero_aux_NN0 (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (Kn₀ Kn : ℝ) (hKn₀ : 0 ≤ Kn₀) (hKn : Kn₀ ≤ Kn)
    (hrows : ∀ m, 1 ≤ m → ∀ j', j' ≤ 0 + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
        (Ici (T.pl.tIn m)) t| ≤
        (Kn₀ * SndN T m) * (Kn₀ * Rnd Cg T 0 m) ^ j') ∧
      (t < T.pl.t m → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
        (Ici (T.pl.tIn m)) t| ≤
        (Kn₀ * SndNGrow Cg T m) * (Kn₀ * RndGrow Cg T 0 m) ^ j'))
    (m : ℕ) (hm : 1 ≤ m) (L bbar bbar' : ℝ) (hL : SolutionConstruction.Reg.rate T.pl Cg m ≤ L)
    (hb : 0 ≤ bbar)
    (hb' : 0 ≤ bbar') :
    0 ≤ (T.pl.P m).m0 + 1 → ∀ j', j' ≤ 0 + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
    ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
        (Ici (T.pl.tIn m)) t| ≤
        (Kn * SndN T m) * (Kn * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T 0 m)) ^ j') ∧
      (t < T.pl.t m → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
        (Ici (T.pl.tIn m)) t| ≤
        (Kn * SndNGrow Cg T m) * (Kn *
          (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T 0 m)) ^ j') := by
  intro _ j' hj' hj'' t ht htin
  obtain ⟨hP, hG⟩ := hrows m hm j' hj' hj'' t ht htin
  obtain ⟨h100, -, hN1, hlogmono, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hKn0 : 0 ≤ Kn := hKn₀.trans hKn
  have hN0 : 0 ≤ T.pl.N m := zero_le_one.trans (hN1 m)
  have hRnd1 : 1 ≤ Rnd Cg T 0 m := one_le_Rnd NStar Cr Cg T hT hCg 0 m hm
  have hRnd0 : 0 ≤ Rnd Cg T 0 m := zero_le_one.trans hRnd1
  have hRndG0 : 0 ≤ RndGrow Cg T 0 m := by
    unfold RndGrow; exact mul_nonneg hRnd0 (Real.rpow_nonneg hN0 _)
  have hSN0 : 0 ≤ SndN T m := by
    unfold SndN; exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hN0 _)
  have hSNG0 : 0 ≤ SndNGrow Cg T m := by
    unfold SndNGrow; exact mul_nonneg (Real.rpow_nonneg hN0 _) (sq_nonneg _)
  have hrate : 0 ≤ SolutionConstruction.Reg.rate T.pl Cg m := by
    have hlog : 1 ≤ Real.log (T.pl.N m) :=
      le_trans (by norm_num) (h100.trans (hlogmono 1 m le_rfl hm))
    unfold SolutionConstruction.Reg.rate Tower.TowerData.gaugeJ
    exact add_nonneg (Real.rpow_nonneg (le_trans zero_le_one hlog) _) (Real.sqrt_nonneg _)
  have hsq : 0 ≤ Real.sqrt (κc * T.pl.Aflat4 m) := Real.sqrt_nonneg _
  constructor
  · intro htm
    refine (hP htm).trans ?_
    have h1 : Kn₀ * Rnd Cg T 0 m ≤
        Kn * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T 0 m) :=
      mul_le_mul hKn (by nlinarith) hRnd0 hKn0
    exact mul_le_mul (mul_le_mul_of_nonneg_right hKn hSN0)
        (pow_le_pow_left₀ (mul_nonneg hKn₀ hRnd0) h1 j')
      (pow_nonneg (mul_nonneg hKn₀ hRnd0) _) (mul_nonneg hKn0 hSN0)
  · intro htm
    refine (hG htm).trans ?_
    have h1 : Kn₀ * RndGrow Cg T 0 m ≤
        Kn * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T 0 m) :=
      mul_le_mul hKn (by nlinarith) hRndG0 hKn0
    exact mul_le_mul (mul_le_mul_of_nonneg_right hKn hSNG0)
        (pow_le_pow_left₀ (mul_nonneg hKn₀ hRndG0) h1 j')
      (pow_nonneg (mul_nonneg hKn₀ hRndG0) _) (mul_nonneg hKn0 hSNG0)

/-- Graded node rows with constant `Kn₀` hold with any `Kn ≥ Kn₀`. -/
theorem timeRegR_zero_aux_nodeRelMono (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ)
    (Kn₀ Kn : ℝ) (hKn₀ : 0 ≤ Kn₀) (hKn : Kn₀ ≤ Kn)
    (hrows : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn₀ * Snd Cg T n m) * (Kn₀ * Rnd Cg T n m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn₀ * SndGrow Cg T n m) * (Kn₀ * RndGrow Cg T n m) ^ (j' - 1))) :
    ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
    ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1)) := by
  intro m hm j' hj1 hj2 hj3 t ht htin
  obtain ⟨hP, hG⟩ := hrows m hm j' hj1 hj2 hj3 t ht htin
  obtain ⟨-, -, hN1, -, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hKn0 : 0 ≤ Kn := hKn₀.trans hKn
  have hNm : 1 ≤ T.pl.N m := hN1 m
  have hN0 : 0 ≤ T.pl.N m := zero_le_one.trans hNm
  have hNP : (T.pl.P m).N = T.pl.N m := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hG0 : 0 ≤ T.gaugeL Cg m := by
    change 0 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β)
    unfold Layer.LayerParams.gauge
    exact Real.rpow_nonneg (Real.log_nonneg (by rw [hNP]; exact hNm)) _
  have henv : 0 ≤ envU Cg T n m := by
    unfold envU
    have hK : 0 ≤ Layer.Kreg n (T.pl.P m).β := by unfold Layer.Kreg; positivity
    exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (Real.log_nonneg hNm) _))
        (pow_nonneg (zero_le_one.trans (hN1 (m - 1))) 3)
  obtain ⟨-, -, hposC, -⟩ := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := (hposC m).2.2.le
  have hRnd0 : 0 ≤ Rnd Cg T n m := zero_le_one.trans (one_le_Rnd NStar Cr Cg T hT hCg n m hm)
  have hRndG0 : 0 ≤ RndGrow Cg T n m := by
    unfold RndGrow; exact mul_nonneg hRnd0 (Real.rpow_nonneg hN0 _)
  have hS0 : 0 ≤ Snd Cg T n m := by
    unfold Snd
    exact add_nonneg (mul_nonneg (mul_nonneg henv (Real.rpow_nonneg hN0 _)) hG0)
        (mul_nonneg (mul_nonneg hσ0 (Real.rpow_nonneg hN0 _)) hG0)
  have hSG0 : 0 ≤ SndGrow Cg T n m := by
    unfold SndGrow; exact mul_nonneg (mul_nonneg hRnd0 (Real.rpow_nonneg hN0 _)) (sq_nonneg _)
  constructor
  · intro htm
    refine (hP htm).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hKn hS0)
      (pow_le_pow_left₀ (mul_nonneg hKn₀ hRnd0) (mul_le_mul_of_nonneg_right hKn hRnd0) _)
      (pow_nonneg (mul_nonneg hKn₀ hRnd0) _) (mul_nonneg hKn0 hS0)
  · intro htm
    refine (hG htm).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hKn hSG0)
      (pow_le_pow_left₀ (mul_nonneg hKn₀ hRndG0) (mul_le_mul_of_nonneg_right hKn hRndG0) _)
      (pow_nonneg (mul_nonneg hKn₀ hRndG0) _) (mul_nonneg hKn0 hSG0)

/-- The nodes have first derivatives bounded uniformly in the layer. -/
private theorem timeRegR_zero_aux_nodeU (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n : ℕ) (Kn KS C₀ C₁ : ℝ)
    (hXc1 : ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin 1 T.xc (Ici 0) t‖ ≤ 1)
    (hKS : ∀ m, 1 ≤ m → Kn * Snd Cg T n m ≤ KS ∧ Kn * SndGrow Cg T n m ≤ KS)
    (hnodeRel : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1)))
    (h0 : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, T.pl.tIn m ≤ t → ‖T.node m t‖ ≤ C₀)
    (h1base : ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin 1 (T.node 0) (Ici (T.pl.tIn 0)) t‖ ≤ C₁) :
    ∀ j' ≤ 0 + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, T.pl.tIn m ≤ t →
    ‖iteratedDerivWithin j' (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ C := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  intro j' hj'
  rcases Nat.eq_zero_or_pos j' with h0' | hpos
  · subst h0'
    exact ⟨C₀, fun t ht m htin ↦ by rw [iteratedDerivWithin_zero]; exact h0 t ht m htin⟩
  obtain rfl : j' = 1 := by omega
  refine ⟨max C₁ (KS + 1), fun t ht m htin ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0; exact (h1base t ht).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have htIn0 : 0 ≤ T.pl.tIn m := by
    have := hSF.t_strictMono.monotone (Nat.zero_le (m - 1)); rw [hSF.t_zero] at this; exact this
  have hnodeD : DifferentiableWithinAt ℝ (T.node m) (Ici (T.pl.tIn m)) t := by
    have hc := (hΘ.node m) t ⟨htin, ht.2⟩
    have hmem : Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar ∈ 𝓝[Ici (T.pl.tIn m)] t :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2)
    exact ((hc.mono_of_mem_nhdsWithin hmem).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        self_mem_nhdsWithin
  have hxcD : DifferentiableWithinAt ℝ T.xc (Ici (T.pl.tIn m)) t := by
    have hc := hΘ.xc t ht
    have hmem : Ico 0 T.pl.Tstar ∈ 𝓝[Ici (T.pl.tIn m)] t :=
      Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2)) fun s hs ↦
        ⟨htIn0.trans hs.1, hs.2⟩
    exact (hc.differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin hmem
  have hU : UniqueDiffWithinAt ℝ (Ici (T.pl.tIn m)) t := (uniqueDiffOn_Ici _) t htin
  have hrelEq : T.nodeRel m = fun s ↦ T.node m s - T.xc s := rfl
  have hrelD : DifferentiableWithinAt ℝ (T.nodeRel m) (Ici (T.pl.tIn m)) t := by
    rw [hrelEq]; exact hnodeD.sub hxcD
  have hsplit : iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t =
      iteratedDerivWithin 1 (T.nodeRel m) (Ici (T.pl.tIn m)) t +
        derivWithin T.xc (Ici (T.pl.tIn m)) t := by
    rw [iteratedDerivWithin_one, iteratedDerivWithin_one]
    have hfun : T.node m = fun s ↦ T.nodeRel m s + T.xc s := by
      funext s; exact (sub_add_cancel (T.node m s) (T.xc s)).symm
    rw [hfun, derivWithin_fun_add hrelD hxcD]
  have hxcEq : derivWithin T.xc (Ici (T.pl.tIn m)) t = iteratedDerivWithin 1 T.xc (Ici 0) t := by
    rw [iteratedDerivWithin_one]
    rcases eq_or_lt_of_le ht.1 with h00 | hpos0
    · have : T.pl.tIn m = 0 := le_antisymm (h00 ▸ htin) htIn0
      rw [this]
    · have hdiff : DifferentiableAt ℝ T.xc t :=
        (hΘ.xc.differentiableOn (by simp) t ht).differentiableAt
          (mem_nhds_iff.2 ⟨Ioo 0 T.pl.Tstar, fun s hs ↦ ⟨hs.1.le, hs.2⟩, isOpen_Ioo, ⟨hpos0, ht.2⟩⟩)
      rw [hdiff.derivWithin hU, hdiff.derivWithin ((uniqueDiffOn_Ici _) t ht.1)]
  have hrel : ‖iteratedDerivWithin 1 (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ KS := by
    obtain ⟨hP, hG⟩ := hnodeRel m hm 1 le_rfl (by omega) (by omega) t ht htin
    rcases le_or_gt (T.pl.t m) t with htm | htm
    · have h := hP htm; rw [pow_zero, mul_one] at h; exact h.trans (hKS m hm).1
    · have h := hG htm; rw [pow_zero, mul_one] at h; exact h.trans (hKS m hm).2
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [hxcEq]
  linarith [hXc1 t ht]

/-- Rows of order `0` of the weighted layer velocity at the centre, from the bounds on its size. -/
private theorem timeRegR_zero_aux_NV0 (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hnodeVel0 : ∃ Kv : ℝ, 1 ≤ Kv ∧ ∀ l, 1 ≤ l → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn l < t →
      (T.pl.t l ≤ t → ‖T.cwt l t • T.pl.uL l t 0‖ ≤ Kv * LvPin Cg T l) ∧
      (t < T.pl.t l → ‖T.cwt l t • T.pl.uL l t 0‖ ≤ Kv * SndGrow Cg T 0 l)) :
    ∃ Kc : ℝ, 1 ≤ Kc ∧ ∀ m, 1 ≤ m → ∃ Ls Ls' Lv Lv' : ℝ, 0 ≤ Ls ∧ 0 ≤ Ls' ∧ 0 ≤ Lv ∧ 0 ≤ Lv' ∧
      Ls ≤ Kc * (envU Cg T 0 m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
      Ls' ≤ Kc * RndGrow Cg T 0 m ∧
      Lv ≤ Kc * LvPin Cg T m ∧ Lv' ≤ Kc * LvGrow Cg T m ∧
      (0 ≤ (T.pl.P m).m0 → ∀ j' ≤ 0, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
        (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0)
          (Ici 0) t‖ ≤ Ls ^ j' * Lv) ∧
        (t < T.pl.t m → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
          Ls' ^ (j' + 1) * Lv')) ∧
      (∀ j' ≤ 0, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
        ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤ C) := by
  obtain ⟨Kv, hKv, hV⟩ := hnodeVel0
  obtain ⟨-, -, hN1, -, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  obtain ⟨-, -, hposC, -⟩ := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hKv0 : 0 ≤ Kv := by linarith
  refine ⟨Kv, hKv, fun m hm ↦ ?_⟩
  have hNm : 1 ≤ T.pl.N m := hN1 m
  have hN0 : 0 < T.pl.N m := by linarith
  have hNP : (T.pl.P m).N = T.pl.N m := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hG0 : 0 ≤ T.gaugeL Cg m := by
    change 0 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β)
    unfold Layer.LayerParams.gauge
    exact Real.rpow_nonneg (Real.log_nonneg (by rw [hNP]; exact hNm)) _
  have henv : 0 ≤ envU Cg T 0 m := by
    unfold envU
    have hK : 0 ≤ Layer.Kreg 0 (T.pl.P m).β := by unfold Layer.Kreg; positivity
    exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (Real.log_nonneg hNm) _))
        (pow_nonneg (zero_le_one.trans (hN1 (m - 1))) 3)
  have hRnd0 : 0 ≤ Rnd Cg T 0 m := zero_le_one.trans (one_le_Rnd NStar Cr Cg T hT hCg 0 m hm)
  have hRG0 : 0 ≤ RndGrow Cg T 0 m := by
    unfold RndGrow; exact mul_nonneg hRnd0 (Real.rpow_nonneg hN0.le _)
  have hLP0 : 0 ≤ LvPin Cg T m := by
    unfold LvPin; exact mul_nonneg (mul_nonneg (hposC m).2.2.le (Real.rpow_nonneg hN0.le _)) hG0
  have hLG0 : 0 ≤ LvGrow Cg T m := by
    unfold LvGrow; exact mul_nonneg (Real.rpow_nonneg hN0.le _) (sq_nonneg _)
  have hψσ : 0 ≤ T.pl.psi0 (m + 1) * T.pl.sigmaFlat m := (mul_pos (hposC m).1 (hposC m).2.2).le
  have hSG : SndGrow Cg T 0 m = RndGrow Cg T 0 m * LvGrow Cg T m := by
    unfold SndGrow RndGrow LvGrow
    have he : T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) =
        T.pl.N m ^ (3 / 4 * (T.pl.P m).β) * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) := by
      rw [← Real.rpow_add hN0]; ring_nf
    rw [he]; ring
  refine ⟨0, RndGrow Cg T 0 m, Kv * LvPin Cg T m, Kv * LvGrow Cg T m, le_rfl, hRG0,
      mul_nonneg hKv0 hLP0, mul_nonneg hKv0 hLG0,
    mul_nonneg hKv0 (add_nonneg henv hψσ), le_mul_of_one_le_left hRG0 hKv, le_rfl, le_rfl,
      fun _ j' hj' t ht htin ↦ ?_, fun j' hj' ↦ ?_⟩
  · obtain rfl : j' = 0 := by omega
    obtain ⟨hP, hG⟩ := hV m hm t ht htin
    refine ⟨fun htm ↦ ?_, fun htm ↦ ?_⟩
    · rw [iteratedDerivWithin_zero, pow_zero, one_mul]; exact hP htm
    · rw [iteratedDerivWithin_zero, zero_add, pow_one, ← mul_assoc,
          mul_comm (RndGrow Cg T 0 m) Kv, mul_assoc, ← hSG]
      exact hG htm
  · obtain rfl : j' = 0 := by omega
    refine ⟨Kv * LvPin Cg T m + Kv * SndGrow Cg T 0 m, fun t ht htin ↦ ?_⟩
    obtain ⟨hP, hG⟩ := hV m hm t ht htin
    have hS0 : 0 ≤ Kv * SndGrow Cg T 0 m := by
      rw [hSG]; exact mul_nonneg hKv0 (mul_nonneg hRG0 hLG0)
    rw [iteratedDerivWithin_zero]
    rcases le_or_gt (T.pl.t m) t with htm | htm
    · exact (hP htm).trans (by linarith [mul_nonneg hKv0 hLP0])
    · exact (hG htm).trans (by linarith [mul_nonneg hKv0 hLP0])

/-- The base node moves at speed at most `Ψ1`, the bound on `ψ'`. -/
private theorem timeRegR_zero_aux_nodeBase1 (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hbox : ∀ m : ℕ, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
      min (1 / 8) (g.R₀ / 16))
    (Ψ1 : ℝ) (hΨ1 : 0 ≤ Ψ1) (hctrl1 : ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin 1 T.pl.ψ (Ici 0) t| ≤ Ψ1) :
    ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin 1 (T.node 0) (Ici (T.pl.tIn 0)) t‖ ≤ Ψ1 := by
  intro t ht
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hr0 := g.r₀_pos
  have hR1 := g.one_le_R₀
  obtain ⟨n, -, htn⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
  obtain ⟨hD, hrun⟩ := hT.run (n + 1) (by omega)
  have hst : T.SteerAlongRun η (T.pl.t (n + 1 + 1)) := hrun.steering
  have htIn0 : T.pl.tIn 0 = 0 := by change T.pl.t (0 - 1) = 0; exact hSF.t_zero
  have ht12 : T.pl.t (n + 1) < T.pl.t (n + 1 + 1) := hSF.t_strictMono (by omega)
  have hND : HasDerivWithinAt (T.node 0) (T.Vlt 0 t (T.nodeRel 0 t)) (Ici (T.pl.tIn 0)) t := by
    have h :=
      hrun.nodeKin.nodes 0 (by omega) t ⟨by rw [htIn0]; exact ht.1, (htn.trans ht12).le⟩ ht.1
    refine h.mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (htn.trans ht12))) fun s hs ↦
        ⟨hs.1, hs.2.le⟩
  rw [iteratedDerivWithin_one, hND.derivWithin ((uniqueDiffOn_Ici _) t (by rw [htIn0]; exact ht.1))]
  have hV : T.Vlt 0 t (T.nodeRel 0 t) =
      ReducedSystem.vSt g η T.xc T.pl.ψ t (T.xc t + T.nodeRel 0 t) := by
    have hst1 := (hst.2 t ⟨ht.1, (htn.trans ht12).le⟩).1
    change T.vStS t (T.nodeRel 0 t) + ∑ i ∈ Finset.range 0, T.pl.uL i t (T.nodeRel 0 t) = _
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    change T.vSt t (T.xc t + T.nodeRel 0 t) = _
    rw [hst1]
  have hxc : ‖T.xc t‖ ≤ g.r₀ / 2 := by
    have h := ((node_near_ring NStar Cr Cg thr4 Kc hKc hNring hΘ.cg T hT).2 t ht).1; linarith
  have hnr : ‖T.nodeRel 0 t‖ ≤ 1 / 4 := by
    have hd := ((hT.state (n + 1) (by omega)).2).Lnode0.dist t ⟨ht.1, htn.le⟩
    have hb : T.betaL 1 = (T.pl.P 1).β := rfl
    rw [hb] at hd
    have h8 := (hbox 1 le_rfl).trans (min_le_left _ _)
    linarith
  have hnR : ‖T.nodeRel 0 t‖ ≤ g.R₀ / 2 := by linarith
  obtain ⟨hcoreF, -, -, -⟩ := ReducedSystem.vSt_eq_rotation_near_node g η hst.1 T.xc T.pl.ψ t hxc
  rw [hV, hcoreF _ hnR, norm_smul, ReducedSystem.norm_rotJ, Real.norm_eq_abs, abs_mul]
  have hψ : |deriv T.pl.ψ t| ≤ Ψ1 := by
    by_cases hd : DifferentiableAt ℝ T.pl.ψ t
    · have := hctrl1 t ht
      rw [iteratedDerivWithin_one, hd.derivWithin ((uniqueDiffOn_Ici 0) t ht.1)] at this
      exact this
    · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact hΨ1
  have hrc : g.r₀ / 2 ≤ g.rc T.xc t := by
    have h1 : |T.xc t 1| ≤ ‖T.xc t‖ := by
      have h := PiLp.norm_apply_le (T.xc t) 1; rwa [Real.norm_eq_abs] at h
    change g.r₀ / 2 ≤ g.rad (T.xc t)
    rw [show g.rad (T.xc t) = g.r₀ + T.xc t 1 from rfl]
    have := neg_abs_le (T.xc t 1); linarith
  have hn1 : |T.nodeRel 0 t 1| ≤ 1 / 4 := by
    have h := PiLp.norm_apply_le (T.nodeRel 0 t) 1; rw [Real.norm_eq_abs] at h; exact h.trans hnr
  have hfour := g.four_le_r₀
  have hden : 0 < g.rc T.xc t + T.nodeRel 0 t 1 := by have := neg_abs_le (T.nodeRel 0 t 1); linarith
  have hfac : |g.rc T.xc t / (g.rc T.xc t + T.nodeRel 0 t 1)| ≤ 2 := by
    rw [abs_of_nonneg (div_nonneg (by linarith) hden.le), div_le_iff₀ hden]
    have := neg_abs_le (T.nodeRel 0 t 1); linarith
  calc |deriv T.pl.ψ t| * |g.rc T.xc t / (g.rc T.xc t + T.nodeRel 0 t 1)| * ‖T.nodeRel 0 t‖
      ≤ Ψ1 * 2 * (1 / 4) := by
        refine mul_le_mul (mul_le_mul hψ hfac (abs_nonneg _) hΨ1) hnr (norm_nonneg _)
            (by positivity)
    _ ≤ Ψ1 := by linarith

/-- The background swirl at the node, `GamC`, is smooth on each stage and at most `CG Gbar0`. -/
private theorem timeRegR_zero_aux_Gam0 (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hbox : ∀ m : ℕ, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
      min (1 / 8) (g.R₀ / 16))
    (hθΓsz : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l,
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| * Real.log (T.pl.P i).N ^
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| *
      (T.pl.P i).thetaPark) ≤ b.Gbar0)
    (Cb : ℝ) (hCb : 0 ≤ Cb)
    (hbase0 : ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm 0 (fun y ↦ if T.pl.tIn 0 ≤ t then T.pl.θL 0 t y else 0) ≤ ENNReal.ofReal Cb)
    (hlayK : ∀ m : ℕ, ∀ τ₁, 0 < τ₁ → τ₁ < T.pl.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ y ↦ if T.pl.tIn m ≤ τ then T.pl.θL m τ y else 0)) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ (T.nbg l u).GamC u) (Icc a' b') ∧
        ∀ u ∈ Icc a' b', |(T.nbg l u).GamC u| ≤ CG * b.Gbar0 := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hG0 := b.Gbar0_pos
  have hR1 := g.one_le_R₀
  refine ⟨2 + Cb / b.Gbar0, by positivity, fun k hk lam hlam a' b' ha hab hb l hl1 hl2 ↦ ?_⟩
  have hlk : l ≤ k := hl2.trans hlam
  have htIn : ∀ i, i ≤ k → T.pl.tIn i ≤ T.pl.t k := fun i hi ↦ by
    change T.pl.t (i - 1) ≤ T.pl.t k; exact hSF.t_strictMono.monotone (by omega)
  have hIu : ∀ u ∈ Icc a' b', u ∈ Ico 0 T.pl.Tstar ∧ T.pl.tIn l ≤ u ∧
      u ≤ T.pl.t (k + 1) := fun u hu ↦ by
    have h0 : 0 ≤ T.pl.t k := by
      have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; exact this
    exact ⟨⟨by linarith [hu.1], lt_of_le_of_lt hu.2 (hb.trans (hSF.t_lt _))⟩,
        (htIn l hlk).trans (by linarith [hu.1]), by linarith [hu.2]⟩
  have hread : ∀ u ∈ Icc a' b', (T.nbg l u).GamC u = T.GamBar (T.node l u) + ∑ i ∈ Finset.range l,
      T.pl.θL i u (T.nodeRel l u) := by
    intro u hu
    obtain ⟨-, htin, -⟩ := hIu u hu
    change T.GamFlat l (min u u) (T.nodeRel l (max (min u u) (T.pl.tIn l)) + 0) = _
    rw [min_self, max_eq_left htin, add_zero]
    change T.GamBar (T.xc u + T.nodeRel l u) + _ = _
    congr 2
    change T.xc u + (T.node l u - T.xc u) = T.node l u; abel
  have hcore : ∀ u ∈ Icc a' b', T.GamBar (T.node l u) = b.Gbar0 := by
    intro u hu
    obtain ⟨huT, htin, -⟩ := hIu u hu
    have hxc := (fanBridge_E_rows_s_asm_6_aux_xcOK NStar Cr Cg K hK χ₀ hχ T hT hΘ u huT).1
    have hrel : ‖T.nodeRel l u‖ ≤ 1 / 8 := by
      have h1 := nodeVelW2_prefix_dist1 NStar Cr Cg T hT l hl1 u ⟨htin, huT.2⟩
      have hb : T.betaL l = (T.pl.P l).β := rfl
      rw [hb] at h1
      linarith [(hbox l hl1).trans (min_le_left _ _)]
    have hn : ‖T.node l u‖ ≤ g.R₀ / 2 := by
      have : T.node l u = T.xc u + T.nodeRel l u := by
        change T.node l u = T.xc u + (T.node l u - T.xc u); abel
      rw [this]; refine (norm_add_le _ _).trans ?_; linarith [b.ell0_le]
    rw [hT.base.GamBar_eq]
    change b.Gbar0 * b.η ‖T.node l u‖ = b.Gbar0
    rw [b.η_one _ hn, mul_one]
  constructor
  · have hb' : b' < T.pl.Tstar := hb.trans (hSF.t_lt _)
    have hτ1 : 0 < (b' + T.pl.Tstar) / 2 := by have := (hIu a' ⟨le_rfl, hab.le⟩).1.1; linarith
    have hτ1T : (b' + T.pl.Tstar) / 2 < T.pl.Tstar := by linarith
    have hnode : ContDiffOn ℝ ∞ (T.node l) (Icc a' b') :=
      (hΘ.node l).mono fun u hu ↦ ⟨(hIu u hu).2.1, (hIu u hu).1.2⟩
    have hxc : ContDiffOn ℝ ∞ T.xc (Icc a' b') := hΘ.xc.mono fun u hu ↦ (hIu u hu).1
    have hrelC : ContDiffOn ℝ ∞ (T.nodeRel l) (Icc a' b') := by
      have : T.nodeRel l = fun s ↦ T.node l s - T.xc s := rfl
      rw [this]; exact hnode.sub hxc
    have hGB : ContDiffOn ℝ ∞ (fun u ↦ T.GamBar (T.node l u)) (Icc a' b') :=
      contDiffOn_const.congr fun u hu ↦ hcore u hu
    have hθ : ∀ i, i < l → ContDiffOn ℝ ∞ (fun u ↦ T.pl.θL i u (T.nodeRel l u)) (Icc a' b') := by
      intro i hi
      have hE := (hlayK i ((b' + T.pl.Tstar) / 2) hτ1 hτ1T)
      have hJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn i ≤ z.1 then T.pl.θL i z.1 z.2 else 0)
          (Icc 0 ((b' + T.pl.Tstar) / 2) ×ˢ Set.univ) := hE
      have hγ : ContDiffOn ℝ ∞ (fun u ↦ (u, T.nodeRel l u)) (Icc a' b') :=
        contDiffOn_id.prodMk hrelC
      have hmaps : Set.MapsTo (fun u ↦ (u, T.nodeRel l u)) (Icc a' b')
          (Icc 0 ((b' + T.pl.Tstar) / 2) ×ˢ Set.univ) :=
        fun u hu ↦ ⟨⟨(hIu u hu).1.1, by linarith [hu.2]⟩, Set.mem_univ _⟩
      refine (hJ.comp hγ hmaps).congr fun u hu ↦ ?_
      have hti : T.pl.tIn i ≤ u := (htIn i (by omega)).trans (by linarith [hu.1])
      change T.pl.θL i u (T.nodeRel l u) = if T.pl.tIn i ≤ u then T.pl.θL i u (T.nodeRel l u) else 0
      rw [ite_eq_left hti]
    have hsum : ContDiffOn ℝ ∞ (fun u ↦ ∑ i ∈ Finset.range l,
        T.pl.θL i u (T.nodeRel l u)) (Icc a' b') :=
      ContDiffOn.sum fun i hi ↦ hθ i (Finset.mem_range.1 hi)
    exact (hGB.add hsum).congr fun u hu ↦ hread u hu
  · intro u hu
    obtain ⟨huT, _, hut⟩ := hIu u hu
    rw [hread u hu, hcore u hu]
    have h0 : |T.pl.θL 0 u (T.nodeRel l u)| ≤ Cb := by
      have h := BoussinesqBlowup.Evolution.reg_corrCoeff_aux3 hCb (hbase0 u huT) (T.nodeRel l u)
      have ht0 : T.pl.tIn 0 ≤ u := by
        change T.pl.t (0 - 1) ≤ u; rw [show (0 - 1 : ℕ) = 0 from rfl, hSF.t_zero]; exact huT.1
      simpa [ite_eq_left ht0] using h
    have hrec : ∀ i ∈ Finset.Ico 1 l, |T.pl.θL i u (T.nodeRel l u)| ≤
        |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| * Real.log (T.pl.P i).N ^
            |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| *
            (T.pl.P i).thetaPark := by
      intro i hi
      obtain ⟨hi1, hil⟩ := Finset.mem_Ico.1 hi
      obtain ⟨R, -, tv, hOut, -, -, hθeq, -⟩ :=
        ((hT.state (k + 1) (by omega)).2.recipes i hi1 (by omega)).2.1
      have hui : T.pl.tIn i ≤ u := (htIn i (by omega)).trans (by linarith [hu.1])
      have hsize := hOut.size_gam 0 u ⟨hui, hut⟩
      rw [hθeq u ⟨hui, hut⟩]
      obtain ⟨hNe, -, -, -, -, -⟩ :=
        Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle i hi1
      have hNP : (T.pl.P i).N = T.pl.N i := by
        unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
      have hlog1 : 1 ≤ Real.log (T.pl.P i).N := by
        rw [hNP, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
      have hθp : 0 ≤ (T.pl.P i).thetaPark := by
        unfold Layer.LayerParams.thetaPark; exact Real.rpow_nonneg
            (by rw [hNP]; linarith [Real.exp_pos 1, hNe]) _
      set Cz := Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0
      have hmaj : Cz * Real.log (T.pl.P i).N ^ Cz * (T.pl.P i).thetaPark * (T.pl.P i).N ^
          ((0 : ℕ) : ℝ) ≤
          |Cz| * Real.log (T.pl.P i).N ^ |Cz| * (T.pl.P i).thetaPark := by
        rw [Nat.cast_zero, Real.rpow_zero, mul_one]
        refine mul_le_mul_of_nonneg_right ?_ hθp
        have hp1 : Real.log (T.pl.P i).N ^ Cz ≤ Real.log (T.pl.P i).N ^ |Cz| :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (le_abs_self _)
        calc Cz * Real.log (T.pl.P i).N ^ Cz ≤ |Cz| * Real.log (T.pl.P i).N ^ Cz :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)
          _ ≤ |Cz| * Real.log (T.pl.P i).N ^ |Cz| := mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
      have hnn : 0 ≤ |Cz| * Real.log (T.pl.P i).N ^ |Cz| * (T.pl.P i).thetaPark :=
        mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)) hθp
      exact BoussinesqBlowup.Evolution.reg_corrCoeff_aux3 hnn
          (hsize.trans (ENNReal.ofReal_le_ofReal hmaj)) _
    have hsplit : ∑ i ∈ Finset.range l, T.pl.θL i u (T.nodeRel l u) =
        T.pl.θL 0 u (T.nodeRel l u) + ∑ i ∈ Finset.Ico 1 l, T.pl.θL i u (T.nodeRel l u) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < l by omega)]
    have hS : |∑ i ∈ Finset.Ico 1 l, T.pl.θL i u (T.nodeRel l u)| ≤ b.Gbar0 :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hrec).trans (hθΓsz l))
    have hCb' : Cb = Cb / b.Gbar0 * b.Gbar0 := by field_simp
    calc |b.Gbar0 + ∑ i ∈ Finset.range l, T.pl.θL i u (T.nodeRel l u)|
        ≤ |b.Gbar0| + |∑ i ∈ Finset.range l, T.pl.θL i u (T.nodeRel l u)| := abs_add_le _ _
      _ ≤ b.Gbar0 + (Cb + b.Gbar0) := by grind
      _ = (2 + Cb / b.Gbar0) * b.Gbar0 := by rw [add_mul, add_comm Cb, ← hCb']; ring

/-- Rows of the node correction `Mgrad` of the velocity gradient from the rows of its parts
`MgradLayers` and `Msteer`. -/
theorem timeRegR_zero_aux_Mgrad_rows_of_split (T : Tower.TowerData g κc Pr) (N : ℕ)
    (hL : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ MgradLayers T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) N
          (fun s ↦ inner ℝ (e i₁) ((MgradLayers T l s) (e j₁))) (Icc a' b'))
    (hS : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ Msteer T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) N
          (fun s ↦ inner ℝ (e i₁) ((Msteer T l s) (e j₁))) (Icc a' b')) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ Mgrad T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) N
          (fun s ↦ inner ℝ (e i₁) ((Mgrad T l s) (e j₁))) (Icc a' b') := by
  obtain ⟨CL, hCL0, hL⟩ := hL
  obtain ⟨CS, hCS0, hS⟩ := hS
  refine ⟨CL + CS, add_nonneg hCL0 hCS0, fun k hk lam hlam a' b' ha hab hb l hl1 hl2 hg ↦ ?_⟩
  obtain ⟨hLC, hLB⟩ := hL k hk lam hlam a' b' ha hab hb l hl1 hl2 hg
  obtain ⟨hSC, hSB⟩ := hS k hk lam hlam a' b' ha hab hb l hl1 hl2 hg
  have hN : ((N : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast; exact le_top
  refine ⟨(hLC.add hSC).congr fun s _ ↦ Mgrad_split_ring T l s, fun i j ↦ ?_⟩
  have hcL : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i) ((MgradLayers T l s) (e j))) (Icc a' b') :=
    contDiffOn_const.inner ℝ (hLC.clm_apply contDiffOn_const)
  have hcS : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i) ((Msteer T l s) (e j))) (Icc a' b') :=
    contDiffOn_const.inner ℝ (hSC.clm_apply contDiffOn_const)
  have h := Kit.Weight.Bdd.add hab (hcL.of_le hN) (hcS.of_le hN) (hLB i j) (hSB i j)
  have e1 : CL * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) + CS * T.pl.psi0 (min l k + 1) *
      T.pl.varpiS (min l k) =
      (CL + CS) * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) := by ring
  rw [e1] at h
  exact SolutionConstruction.fan_step_slow_aux_bdd_congr h fun x _ ↦ by
    rw [Mgrad_split_ring]; simp only [add_apply, inner_add_right]

/-- The time regularity record `TimeRegR` at order `0`. -/
theorem timeRegR_zero (NStar Cr Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNregR : ∀ β : ℝ, 0 < β → NthrRegR g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNssR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) β (Cr β)
        (hCr0 β hβ).le ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hNdispR : ∀ β : ℝ, 0 < β → NthrDispRing g K hK Pr Cr Cg χ₀ hχ β ≤ NStar β)
    (hNnodeThR : ∀ β : ℝ, 0 < β → Layer.NthrNodeThRing g Pr Cg β ≤ NStar β)
(hNprofR : ∀ β : ℝ, 0 < β →
    NthrProfR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) β ≤ NStar β)
    (hSndle : ∀ n m : ℕ, 1 ≤ m → Snd Cg T n m ≤ SndGrow Cg T n m)
    (hθΓ : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l, (T.pl.P i).thetaPark * T.gaugeL Cg i) ≤ b.Gbar0)
    (hθΓsz : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l,
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| * Real.log (T.pl.P i).N ^
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| *
      (T.pl.P i).thetaPark) ≤ b.Gbar0)
    (hgrad0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m t) x ∧ ‖fderiv ℝ (T.Vlt m t) x‖ ≤ Kg * T.gaugeL Cg m ^ 2)
    (hhess0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (fderiv ℝ (T.Vlt m t)) x ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m t)) x‖ ≤
          Kg * T.gaugeL Cg m ^ 3)
    (hNdispValR : ∀ β : ℝ, 0 < β →
      NthrDispValRing g K hK Pr β (max (Cr β) 0) (max (Cg β) 0) (le_max_right _ _)
      (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤ NStar β)
    (hNdispVal0R : ∀ (β : ℝ) (hβ : 0 < β),
      NthrDispVal0Ring g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNsaR : ∀ (n : ℕ) (β : ℝ) (hβ : 0 < β), n ≤ Tower.m0β β + 2 →
      NthrSiteAmpsRing g Pr β (Cr β) hβ n ≤ NStar β)
    (hbox : ∀ m : ℕ, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
      min (1 / 8) (g.R₀ / 16))
    (hVel0 : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ T.pl.N (m - 1)) :
    TimeRegR Cr Cg K hK χ₀ hχ η b T 0 := by
  classical
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hΨ1 : ∀ i, 1 ≤ PsiMax T i := one_le_PsiMax T
  have hΨmono : Monotone (PsiMax T) := timeRegR_zero_aux_PsiMax_mono T
  have hX0 : ∀ i, 0 ≤ XMax T i := XMax_nonneg T
  have hXmono : Monotone (XMax T) := timeRegR_zero_aux_XMax_mono T
  have hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))) :=
    timeRegR_zero_aux_xc_prefix NStar Cr Cg K hK χ₀ hχ T hT hΘ
  have hnodeC : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))) :=
    fun k i _ ↦
    (hΘ.node i).mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 (hSF.t_lt (k + 1))⟩
  have hgam := timeRegR_zero_aux_gamBar NStar Cr Cg T hT
  have hψex := controlRows_ring_zero NStar Cr Cg K hK χ₀ hχ η T hT
  have hcontrol : ∀ j' ≤ 0 + 1, ∀ t ∈ Ico 0 T.pl.Tstar, |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤
      PsiBar T j' := by
    intro j' hj'
    obtain ⟨C, hC⟩ := hψex j' (by omega)
    exact timeRegR_zero_aux_le_PsiBar T j' C hC
  have hctrl : ∀ j' ≤ 0 + 1, ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ PsiMax T j' :=
    timeRegR_zero_aux_ctrlMax T (0 + 1) hcontrol
  have hXc1 : ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin 1 T.xc (Ici 0) t‖ ≤ 1 :=
    timeRegR_zero_aux_xc1 NStar Cr Cg K hK χ₀ hχ η T hT hΘ
      hT.siteSpeed
  have hnode : ∀ j', 1 ≤ j' → j' ≤ 0 + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ XBar T j' := by
    intro j' hj1 hj2 t ht
    obtain rfl : j' = 1 := by omega
    exact timeRegR_zero_aux_le_XBar T 1 1 hXc1 t ht
  have hxc0 : ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin 0 T.xc (Ici 0) t‖ ≤ XBar T 0 := by
    refine timeRegR_zero_aux_le_XBar T 0 (1e-7 * g.r₀) fun t ht ↦ ?_
    rw [iteratedDerivWithin_zero]
    exact ((node_near_ring NStar Cr Cg thr4 Kc hKc hNring hCg T hT).2 t ht).1
  have hxcBar : ∀ j' ≤ 0 + 1, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤
      XBar T j' := by
    intro j' hj' t ht
    rcases Nat.eq_zero_or_pos j' with h0 | hpos
    · subst h0; exact hxc0 t ht
    · exact hnode j' hpos hj' t ht
  have hxcRows : ∀ j' ≤ 0 + 1, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ XMax T j' :=
    timeRegR_zero_aux_xcMax T (0 + 1) hxcBar
  have hnode_base := (timeRegR_zero_aux_node_base NStar Cr Cg K hK χ₀ hχ T hT hΘ hXc1).1
  have hsteer0 := steerRowsKin_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ 0
    (fun i hi1 hi2 t ht ↦ (hctrl i (by omega) t ht).trans (hΨmono hi2))
    (fun i hi1 hi2 t ht ↦ (hxcRows i (by omega) t ht).trans (hXmono hi2))
  have hsteerKin : ∀ j' ≤ 0, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤
        ENNReal.ofReal (EsteerKinR g b η (PsiMax T) (XMax T) j' k) ∧
      ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (EsteerKinR g b η (PsiMax T) (XMax T) j' k) := by
    intro j' hj' k t ht
    obtain rfl : j' = 0 := by omega
    exact hsteer0 k t ht
  have hsteerRes : ∀ j' : ℕ, j' + 1 ≤ 0 → ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j' (Designed.fSteerPhi T) t) ≤
        ENNReal.ofReal (EsteerR g b η (PsiMax T) (XMax T) j' k) ∧
      cnorm k (SolutionConstruction.Designed.dtj j' (Designed.rSt T) t) ≤
        ENNReal.ofReal (EsteerR g b η (PsiMax T) (XMax T) j' k) :=
    fun j' hj' ↦ absurd hj' (by omega)
  have hbase := timeReg_succ_base_ring NStar Cr Cg K hK χ₀ hχ η T hT 0 (PsiMax T) (XMax T)
      hctrl hxc hxcRows
  have hfan0 : FanBoundsR T 0 := fan_order0_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.core
  have hGam0 : ∃ CG : ℝ, 0 ≤ CG ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ (T.nbg l u).GamC u) (Icc a' b') ∧
        ∀ u ∈ Icc a' b', |(T.nbg l u).GamC u| ≤ CG * b.Gbar0 := by
    have hb00 := fun t ht ↦ (hbase 0 (by omega) 0 t ht).1
    have hCb0 : 0 ≤ max (CbaseRT Pr g b κc T (PsiMax T) (XMax T) 0 0) 0 := le_max_right _ _
    refine timeRegR_zero_aux_Gam0 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hbox hθΓsz
        (max (CbaseRT Pr g b κc T (PsiMax T) (XMax T) 0 0) 0) hCb0
      (fun t ht ↦ ?_) (fun m τ₁ _ h1 ↦
        (forceRows_ring_succ_aux_siteSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ m τ₁ h1).1)
    have h := hb00 t ht
    have hd : SolutionConstruction.Designed.dtj 0 (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t =
        fun y ↦ if T.pl.tIn 0 ≤ t then T.pl.θL 0 t y else 0 := by rfl
    rw [hd] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hKap0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ kappaEff T l u - κc) (Icc a' b') ∧
        Kit.Weight.Bdd C (fun m ↦ T.pl.Ufan lam k m) 0 (fun u ↦ kappaEff T l u - κc)
          (Icc a' b') := by
    exact kapEff_rows_zero_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hGam0
  have hEOm0 := eom_of_kap_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ 0 hfan0 hKap0
  have hΩ1rows := fan_step_ring_s_for_3_aux_shear NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.core 0 hfan0
    (SolutionConstruction.fan_currency NStar T.pl hT.toCore)
      (fanBridge_base_shear NStar Cr Cg K hK χ₀ hχ η T hT) hEOm0
  obtain ⟨KΩ', hKΩ'0, hΩ01⟩ : ∃ KΩ : ℝ, 0 ≤ KΩ ∧ ∀ m : ℕ, 1 ≤ m →
      ∀ a ≤ 0 + 1, ∀ k₁, 1 ≤ k₁ → m ≤ k₁ →
      ∀ s ∈ Ico (T.pl.t k₁) (T.pl.t (k₁ + 1)), s < T.pl.Tstar →
        |iteratedDerivWithin a (T.pl.Omega m) (Ici 0) s| ≤
            KΩ * T.pl.sigmaFlat m * T.pl.Ufan m k₁ a := by
    obtain ⟨C0, hC0⟩ := hfan0.shear
    obtain ⟨C1, hC1⟩ := hΩ1rows
    obtain ⟨-, -, hposC, -⟩ := SolutionConstruction.fan_currency NStar T.pl hT.toCore
    refine ⟨max (max C0 C1) 0, le_max_right _ _, fun m hm a ha k₁ hk₁ hmk s hs hsT ↦ ?_⟩
    have hnn : 0 ≤ T.pl.sigmaFlat m * T.pl.Ufan m k₁ a :=
      mul_nonneg (hposC m).2.2.le
        ((SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_pos m k₁ a hmk).le
    rcases Nat.eq_zero_or_pos a with h0 | h1
    · subst h0
      refine (hC0 0 le_rfl k₁ hk₁ m hmk s hs hsT).trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hnn
    · obtain rfl : a = 0 + 1 := by omega
      refine (hC1 k₁ hk₁ m hmk s hs).trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hnn
  have hΦP := timeRegR_zero_aux_PhiP NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  have hΦG : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t → t < T.pl.t m →
      |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤ T.pl.N m ^ (-1 + (T.pl.P m).β) * T.gaugeL Cg m :=
    timeRegR_zero_aux_PhiG Cg T hT.nodesGrow
  obtain ⟨KΩ, hKΩ0, hΩ0⟩ : ∃ KΩ : ℝ, 0 ≤ KΩ ∧ ∀ m : ℕ, 1 ≤ m → ∀ a ≤ 0, ∀ k₁, 1 ≤ k₁ → m ≤ k₁ →
      ∀ s ∈ Ico (T.pl.t k₁) (T.pl.t (k₁ + 1)), s < T.pl.Tstar →
        |iteratedDerivWithin a (T.pl.Omega m) (Ici 0) s| ≤
            KΩ * T.pl.sigmaFlat m * T.pl.Ufan m k₁ a := by
    obtain ⟨C, hC⟩ := hfan0.shear
    obtain ⟨-, -, hposC, -⟩ := SolutionConstruction.fan_currency NStar T.pl hT.toCore
    refine ⟨max C 0, le_max_right _ _, fun m hm a ha k₁ hk₁ hmk s hs hsT ↦
        (hC a ha k₁ hk₁ m hmk s hs hsT).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (hposC m).2.2.le)
      ((SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_pos m k₁ a hmk).le
  have hthr0room : ∀ m, 1 ≤ m → T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := fun m hm ↦
    (Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle m hm).2.2.2.1
  have hstub0 : ∀ (KΩ : ℝ), 0 ≤ KΩ →
    ∃ Kv : ℝ, 1 ≤ Kv ∧ ∀ (m : ℕ), 1 ≤ m →
      T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) →
      (∀ a ≤ 0, ∀ k₁, 1 ≤ k₁ → m ≤ k₁ → ∀ s ∈ Ico (T.pl.t k₁) (T.pl.t (k₁ + 1)), s < T.pl.Tstar →
          |iteratedDerivWithin a (T.pl.Omega m) (Ici 0) s| ≤
              KΩ * T.pl.sigmaFlat m * T.pl.Ufan m k₁ a) →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
        ((T.pl.t m ≤ t → ‖T.cwt m t • T.pl.uL m t 0‖ ≤ Kv * LvPin Cg T m) ∧
          (t < T.pl.t m → ‖T.cwt m t • T.pl.uL m t 0‖ ≤ Kv * SndGrow Cg T 0 m)) ∧
        ((T.pl.t m ≤ t → |T.cwt m t * inner ℝ (T.pl.xi m t) (T.pl.uL m t 0)| ≤
              Kv * (SndN T m * Rnd Cg T 0 m)) ∧
          (t < T.pl.t m → |T.cwt m t * inner ℝ (T.pl.xi m t) (T.pl.uL m t 0)| ≤
              Kv * (SndNGrow Cg T m * RndGrow Cg T 0 m))) := by
    exact timeReg_layer_nodeVel0_ring NStar Cr Cg hNreg K hK χ₀ hχ η hCg hCr0 hCrle T hT hΘ
      (fun m hm ↦ (hNdispVal0R _ (T.pl.P m).β_pos).trans
        (timeRegR_zero_aux_NP NStar Cr Cg T hT m hm)) hΦP hΦG
  have hNV0 : ∃ Kv : ℝ, 1 ≤ Kv ∧ ∀ (m : ℕ), 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
      ((T.pl.t m ≤ t → ‖T.cwt m t • T.pl.uL m t 0‖ ≤ Kv * LvPin Cg T m) ∧
        (t < T.pl.t m → ‖T.cwt m t • T.pl.uL m t 0‖ ≤ Kv * SndGrow Cg T 0 m)) ∧
      ((T.pl.t m ≤ t → |T.cwt m t * inner ℝ (T.pl.xi m t) (T.pl.uL m t 0)| ≤
        Kv * (SndN T m * Rnd Cg T 0 m)) ∧
        (t < T.pl.t m → |T.cwt m t * inner ℝ (T.pl.xi m t) (T.pl.uL m t 0)| ≤
          Kv * (SndNGrow Cg T m * RndGrow Cg T 0 m))) := by
    obtain ⟨Kv, hKv, h⟩ := hstub0 KΩ hKΩ0
    exact ⟨Kv, hKv, fun m hm t ht htin ↦ h m hm (hthr0room m hm) (hΩ0 m hm) t ht htin⟩
  have hnodeVel0 : ∃ Kv : ℝ, 1 ≤ Kv ∧ ∀ l, 1 ≤ l → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn l < t →
      (T.pl.t l ≤ t → ‖T.cwt l t • T.pl.uL l t 0‖ ≤ Kv * LvPin Cg T l) ∧
      (t < T.pl.t l → ‖T.cwt l t • T.pl.uL l t 0‖ ≤ Kv * SndGrow Cg T 0 l) := by
    obtain ⟨Kv, hKv, h⟩ := hNV0
    exact ⟨Kv, hKv, fun l hl t ht htin ↦ (h l hl t ht htin).1⟩
  have hnodeVelN0 : ∃ Kv : ℝ, 1 ≤ Kv ∧ ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
      (T.pl.t m ≤ t → |T.cwt m t * inner ℝ (T.pl.xi m t) (T.pl.uL m t 0)| ≤
        Kv * (SndN T m * Rnd Cg T 0 m)) ∧
      (t < T.pl.t m → |T.cwt m t * inner ℝ (T.pl.xi m t) (T.pl.uL m t 0)| ≤
        Kv * (SndNGrow Cg T m * RndGrow Cg T 0 m)) := by
    obtain ⟨Kv, hKv, h⟩ := hNV0
    exact ⟨Kv, hKv, fun m hm t ht htin ↦ (h m hm t ht htin).2⟩
  have hNR : (∃ Kn : ℝ, 1 ≤ Kn ∧ ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ 0 + 1 →
      j' ≤ Tower.m0β (T.pl.P m).β + 2 → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T 0 m) * (Kn * Rnd Cg T 0 m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T 0 m) * (Kn * RndGrow Cg T 0 m) ^ (j' - 1))) ∧
    (∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ 0 + 1 → ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ C) := by
    exact nodeRel_rows_zero NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnodeVel0 hgrad0
  obtain ⟨Kn₁, hKn₁, hnodeRel₁⟩ := hNR.1
  have hnodeRelCrude := hNR.2
  have hTay0 := timeRegR_zero_aux_tay0 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hgrad0 hhess0
  have hNN : ∃ Kn : ℝ, 1 ≤ Kn ∧ ∀ m, 1 ≤ m → ∀ j', j' ≤ 0 + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
        (Ici (T.pl.tIn m)) t| ≤
        (Kn * SndN T m) * (Kn * Rnd Cg T 0 m) ^ j') ∧
      (t < T.pl.t m → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
        (Ici (T.pl.tIn m)) t| ≤
        (Kn * SndNGrow Cg T m) * (Kn * RndGrow Cg T 0 m) ^ j') := by
    exact nodeRelN_rows_zero NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΦP hΦG hnodeVel0 hnodeVelN0 hTay0
  obtain ⟨Kn₂, hKn₂, hNNrows⟩ := hNN
  obtain ⟨Kn, hKnDef⟩ : ∃ Kn : ℝ, Kn = max Kn₁ Kn₂ := ⟨_, rfl⟩
  have hKn : 1 ≤ Kn := by rw [hKnDef]; exact le_max_of_le_left hKn₁
  have hnodeRel : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ 0 + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T 0 m) * (Kn * Rnd Cg T 0 m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T 0 m) * (Kn * RndGrow Cg T 0 m) ^ (j' - 1)) := by
    exact timeRegR_zero_aux_nodeRelMono NStar Cr Cg T hT hCg 0 Kn₁ Kn (by linarith)
        (by rw [hKnDef]; exact le_max_left _ _) hnodeRel₁
  obtain ⟨CS, hCS0, hS4⟩ := timeRegR_zero_aux_S4 NStar Cr Cg K hK χ₀ hχ η T hT hΘ 0
  have hroomE : ∀ m, 1 ≤ m →
      T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β) ≤ 1 := by
    intro m hm
    obtain ⟨hNe, -, -, hgauge, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle m hm
    have hβ0 : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
    have hβle : (T.pl.P m).β ≤ 1 / 80 := (T.pl.P m).β_le
    have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hN0 : 0 < T.pl.N m := by linarith
    have hg : (T.pl.P m).gauge (Cg (T.pl.P m).β) ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := hgauge
    calc T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β)
        ≤ T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * T.pl.N m ^ ((T.pl.P m).β / 4) :=
          mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hN0.le _)
      _ = T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β + (T.pl.P m).β / 4) := by rw [← Real.rpow_add hN0]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hKS : ∀ m, 1 ≤ m → Kn * Snd Cg T 0 m ≤ Kn * CS ∧ Kn * SndGrow Cg T 0 m ≤ Kn * CS := by
    intro m hm
    have hKn0 : 0 ≤ Kn := by linarith
    obtain ⟨h1, h2⟩ := hS4 m hm
    have hb : CS * (T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β)) ≤
        CS := by
      have := mul_le_mul_of_nonneg_left (hroomE m hm) hCS0; rwa [mul_one] at this
    exact ⟨mul_le_mul_of_nonneg_left (h1.trans hb) hKn0,
        mul_le_mul_of_nonneg_left (h2.trans hb) hKn0⟩
  have hnodeVal : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, T.pl.tIn m ≤ t → ‖T.node m t‖ ≤ 2 := by
    intro t ht m htin
    have hxc := timeRegR_zero_aux_xc0 NStar Cr Cg K hK χ₀ hχ T hT hΘ t ht
    have hsplit : T.node m t = T.xc t + T.nodeRel m t := by
      change T.node m t = T.xc t + (T.node m t - T.xc t); abel
    have hrel : ‖T.nodeRel m t‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm
      · subst hm0
        obtain ⟨n, -, htn⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
        have hL0 := ((hT.state (n + 1) (by omega)).2).Lnode0
        have hd := hL0.dist t ⟨ht.1, htn.le⟩
        have hb : T.betaL 1 = (T.pl.P 1).β := rfl
        rw [hb] at hd
        have h8 := (hbox 1 le_rfl).trans (min_le_left _ _)
        linarith
      · have h1 := nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm t ⟨htin, ht.2⟩
        have hb : T.betaL m = (T.pl.P m).β := rfl
        rw [hb] at h1
        have h8 := (hbox m hm).trans (min_le_left _ _)
        linarith
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hnodeBase1 : ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin 1 (T.node 0) (Ici (T.pl.tIn 0)) t‖ ≤ PsiMax T 1 :=
    timeRegR_zero_aux_nodeBase1 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hbox (PsiMax T 1)
      (by linarith [hΨ1 1]) (hctrl 1 le_rfl)
  have hnodeU := timeRegR_zero_aux_nodeU NStar Cr Cg K hK χ₀ hχ T hT hΘ 0 Kn (Kn * CS) 2
      (PsiMax T 1) hXc1 hKS hnodeRel hnodeVal hnodeBase1
  have hnodeU1 : ∀ j' ≤ 0 + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ C :=
    fun j' hj' ↦ (hnodeU j' hj').imp fun C hC t ht m _ htin ↦ hC t ht m htin
  have hNV0 := timeRegR_zero_aux_NV0 NStar Cr Cg T hT hCg hnodeVel0
  have herr0 : (∀ k, 1 ≤ k →
      ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s)
      (Icc 0 (T.pl.t (k + 1)))) ∧
      ∃ C : ℝ, ∀ i ≤ 0, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
      ‖iteratedDerivWithin i (fun s ↦
        Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Ici 0) t'‖ ≤
        C * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 t' * T.pl.Ufan 0 k i := by
    have htilt0 : ∃ C : ℝ, ∀ i ≤ 0, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
        t' < T.pl.Tstar →
        |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc 0 k,
            T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i := by
      obtain ⟨C, hC⟩ := hfan0.tilt
      exact ⟨C, fun i hi k hk t' ht' hT' ↦ hC i hi k hk 0 (Nat.zero_le _) t' ht' hT'⟩
    exact fanBridge_errG_base_rows_of_nodeVel NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle thr4 Kc hKc
        hNring hCg hΘ.cutR hNreg
      0 0 le_rfl hfan0 hxc 0 (by omega) hNV0 htilt0
  have hgen0 : T.pl.GenRows 0 := genRows_of_fan_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ 0 hfan0 herr0
  have hX1 : XMax T 1 + 1 ≤ T.pl.N 0 :=
    (timeRegR_zero_aux_node_base NStar Cr Cg K hK χ₀ hχ T hT hΘ hXc1).2
  have hprof := timeRegR_zero_aux_prof NStar Cr Cg η T hT hNprofR
  have hNNlic : ∀ m : ℕ, 1 ≤ m → 0 ≤ (T.pl.P m).m0 →
      ∀ (L : ℝ), (SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
            (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R → Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
          T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ 0 L) →
      ∀ (bbar bbar' : ℝ), 0 ≤ bbar → 0 ≤ bbar' →
        (∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R →
          Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R →
          Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
          ∀ a ≤ 0, ∀ s ∈ Icc (T.pl.t m) t',
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc (T.pl.t m) t') s‖ ≤
              bbar * L ^ a) →
        (∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R →
          Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R →
          Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
          ∀ a ≤ 0, ∀ s ∈ Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m),
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
              (Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m)) s‖ ≤ bbar' * L ^ a) →
        (0 ≤ (T.pl.P m).m0 + 1 → ∀ j', j' ≤ 0 + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
          ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
            (T.pl.t m ≤ t → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
              (Ici (T.pl.tIn m)) t| ≤
              (Kn * SndN T m) *
                (Kn * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T 0 m)) ^ j') ∧
            (t < T.pl.t m → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
              (Ici (T.pl.tIn m)) t| ≤
              (Kn * SndNGrow Cg T m) * (Kn *
                (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T 0 m)) ^ j')) :=
    fun m hm _ L hlic bbar bbar' hb hb' _ _ ↦
      timeRegR_zero_aux_NN0 NStar Cr Cg T hT hCg Kn₂ Kn (by linarith)
        (by rw [hKnDef]; exact le_max_right _ _) hNNrows m hm L bbar bbar' hlic.1 hb hb'
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ, ∀ m, m₁ ≤ m → ∀ s ≤ 0,
      Real.log (T.pl.N m) ^ EbudRT b η T 0 (T.pl.P m).β *
        (Kn * SndGrow Cg T 0 m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β * (0 : ℕ)) * T.pl.N (m - 1)) *
          (2 * Kn * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ s ≤ 1 := by
    exact timeReg_layer_ring_s_cyl_6_aux_supp_eventually NStar Cr Cg K hK χ₀ hχ η T hT hNreg
        hCrle 0 Kn hKn hprof
  have hsupp : ∀ m, m₁ ≤ m → 1 ≤ m → ∀ s ≤ 0,
      Real.log (T.pl.N m) ^ EbudRT b η T 0 (T.pl.P m).β *
        (Kn * SndGrow Cg T 0 m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β * (0 : ℕ)) * T.pl.N (m - 1)) *
          (2 * Kn * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ s ≤ 1 :=
    fun m hm _ s hs ↦ hm₁ m hm s hs
  have hTL : ∃ K' K'' : ℝ, 1 ≤ K'' ∧ ∀ (m : ℕ), 1 ≤ m → 0 + 1 ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ (K₀ : ℝ), 1 ≤ K₀ →
      (∀ l, 1 ≤ l → l < m → ∃ L Ls Ls' Lv Lv' : ℝ, SolutionConstruction.Reg.rate T.pl Cg l ≤ L ∧
        L ≤ K₀ * envU Cg T 0 l ∧
        LayerTimeRowsRing Cr Cg K hK χ₀ hχ T 0 l L Ls Ls' Lv Lv') →
      ∃ L Ls Ls' Lv Lv' : ℝ, SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧ 0 ≤ Ls ∧ 0 ≤ Ls' ∧
      0 ≤ Lv ∧ 0 ≤ Lv' ∧
        L ≤ (1 / 2) * max K₀ K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T 0 m) * envU Cg T 0 m) ∧
        Ls ≤ K'' * (max K₀ K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T 0 m) * envU Cg T 0 m) +
          T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
        Ls' ≤ K'' * (max K₀ K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T 0 m) * envU Cg T 0 m) +
          T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) ∧
        Lv ≤ K'' * LvPin Cg T m ∧ Lv' ≤ K'' * LvGrow Cg T m ∧
        LayerTimeRowsRing Cr Cg K hK χ₀ hχ T 0 m L Ls Ls' Lv Lv' := by
    have hstubD := timeReg_layer_nodeVel_ring NStar Cr Cg hNreg K hK χ₀ hχ η hCg hCr0
        hCrle T hT hΘ 0
      (timeRegR_zero_aux_thrD NStar Cr Cg K hK χ₀ hχ T hT hNdispValR)
        (timeRegR_zero_aux_thrA NStar Cr Cg T hT 0 hNsaR)
      (timeRegR_zero_aux_ramp85 NStar Cr Cg T hT (varpiS_le_N_ring NStar Cr Cg T hT)) hnodeU1
    exact timeReg_layer_ring NStar Cr Cg hNuni hNreg K hK χ₀ hχ η thr4 Kc hKc hNring hCg hCr0 hCrle
        hNrateR hΘ.kinR hNssR T hT hΘ 0 (PsiMax T) (XMax T) hΨ1 hX0
        (fun j' hj' ↦ hbase j' (by omega))
      hsteerKin hxcRows hnodeU1 Kn hKn hnodeRel m₁ hsupp (fun m hm ↦ hSndle 0 m hm)
        hVel0 hprof hgen0
      (timeRegR_zero_aux_nodeVel Cr Cg T 0 Kn hKn hstubD hnodeRel ⟨KΩ', hKΩ'0, hΩ01⟩ hNNlic)
  have hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T 0 := by
    obtain ⟨K', K'', hK'', hstep⟩ := hTL
    obtain ⟨m₂, hm₂⟩ := junkRatio_eventually_ring NStar Cr Cg K hK χ₀ hχ η hNregR T hT 0
    obtain ⟨-, -, hN1, -, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
    obtain ⟨-, -, hposC, -⟩ := SolutionConstruction.fan_currency NStar T.pl hT.toCore
    have hNP : ∀ m, 1 ≤ m → (T.pl.P m).N = T.pl.N m := fun m hm ↦ by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hG0 : ∀ m, 1 ≤ m → 0 ≤ T.gaugeL Cg m := fun m hm ↦ by
      change 0 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β)
      unfold Layer.LayerParams.gauge
      exact Real.rpow_nonneg (Real.log_nonneg (by rw [hNP m hm]; exact hN1 m)) _
    refine layersStructGauge_of_step_ring Cr Cg K hK χ₀ hχ T 0 (fun m ↦
        T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) (LvPin Cg T) (LvGrow Cg T)
      (fun m ↦ JunkRatioR Cr K hK χ₀ hχ T 0 m) K' K'' hK'' ?_ ?_ ?_ ?_ ?_ ⟨m₂, hm₂⟩
        (fun m hm ↦ ⟨rfl, rfl, rfl⟩) ?_
    · intro m hm
      unfold envU
      have hK : 0 ≤ Layer.Kreg 0 (T.pl.P m).β := by unfold Layer.Kreg; positivity
      exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (Real.log_nonneg (hN1 m)) _))
          (pow_nonneg (zero_le_one.trans (hN1 (m - 1))) 3)
    · exact fun m hm ↦ (mul_pos (hposC m).1 (hposC m).2.2).le
    · intro m hm; unfold LvPin
      exact mul_nonneg (mul_nonneg (hposC m).2.2.le
          (Real.rpow_nonneg (zero_le_one.trans (hN1 m)) _)) (hG0 m hm)
    · intro m hm; unfold LvGrow
      exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hN1 m)) _) (sq_nonneg _)
    · exact fun m ↦ junkRatio_nonneg_ring NStar Cr Cg K hK χ₀ hχ η T hT 0 m
    · exact fun m hm K₀ hK₀ ih ↦ hstep m hm (by omega) K₀ hK₀ ih
  have hBGT : ∃ K' : ℝ, ∀ (m : ℕ), 1 ≤ m → 0 + 1 ≤ Tower.m0β (T.pl.P m).β + 2 → ∀ (K₀ : ℝ), 1 ≤ K₀ →
      (∀ l, 1 ≤ l → l < m → ∃ L Ls Ls' Lv Lv' : ℝ, SolutionConstruction.Reg.rate T.pl Cg l ≤ L ∧
        L ≤ K₀ * envU Cg T 0 l ∧
        LayerTimeRowsRing Cr Cg K hK χ₀ hχ T 0 l L Ls Ls' Lv Lv') →
      ∃ L : ℝ, SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
        L ≤ (1 / 2) * max K₀ K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T 0 m) * envU Cg T 0 m) ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
            T.IsKinOnRing m t' R →
            Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
            Layer.AmpBound (T.pl.P m) R →
            Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
            T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ 0 L := by
    exact timeReg_bgTimeData_ring NStar Cr Cg hNreg K hK χ₀ hχ η thr4 Kc hKc hNring hCg hCrle T hT
        hΘ 0 (PsiMax T) (XMax T) hΨ1 hX0 (fun j' hj' ↦ hbase j' (by omega))
      hsteerKin hxcRows hnodeU1 Kn hKn hnodeRel m₁ hsupp (fun m hm ↦ hSndle 0 m hm) hVel0 hprof
  have hbg : ∃ Kb : ℝ, 1 ≤ Kb ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ L : ℝ, SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
      L ≤ Kb * envU Cg T 0 m ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
            (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R → Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
          T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ 0 L := by
    obtain ⟨K', hK'⟩ := hBGT
    obtain ⟨Kc', hKc1, hlay⟩ := hsites
    obtain ⟨m₂, hm₂⟩ := junkRatio_eventually_ring NStar Cr Cg K hK χ₀ hχ η hNregR T hT 0
    obtain ⟨-, -, hN1, -, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
    have hJ0 := fun m ↦ junkRatio_nonneg_ring NStar Cr Cg K hK χ₀ hχ η T hT 0 m
    obtain ⟨Jsup, hJsup0, hJsup⟩ : ∃ Js : ℝ, 0 ≤ Js ∧ ∀ m, JunkRatioR Cr K hK χ₀ hχ T 0 m ≤ Js := by
      refine ⟨1 + ∑ i ∈ Finset.range m₂, JunkRatioR Cr K hK χ₀ hχ T 0 i,
        add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ hJ0 i), fun m ↦ ?_⟩
      rcases Nat.lt_or_ge m m₂ with hlt | hge
      · have h := Finset.single_le_sum (fun i _ ↦ hJ0 i) (Finset.mem_range.2 hlt)
        linarith
      · have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.range m₂) ↦ hJ0 i)
        linarith [hm₂ m hge]
    have henv0 : ∀ m, 1 ≤ m → 0 ≤ envU Cg T 0 m := by
      intro m hm; unfold envU
      have hK : 0 ≤ Layer.Kreg 0 (T.pl.P m).β := by unfold Layer.Kreg; positivity
      exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (Real.log_nonneg (hN1 m)) _))
          (pow_nonneg (zero_le_one.trans (hN1 (m - 1))) 3)
    refine ⟨max 1 ((1 / 2) * max Kc' K' * (1 + Jsup)), le_max_left _ _, fun m hm ↦ ?_⟩
    obtain ⟨L, hrate, hLle, hlic⟩ := hK' m hm (by omega) Kc' hKc1 fun l hl hlm ↦ by
      obtain ⟨L, Ls, Ls', Lv, Lv', hr, -, -, -, -, hL, -, -, -, -, hrows⟩ := hlay l hl
      exact ⟨L, Ls, Ls', Lv, Lv', hr, hL, hrows⟩
    refine ⟨L, hrate, hLle.trans ?_, hlic⟩
    have hmax0 : 0 ≤ (1 / 2) * max Kc' K' := by
      have : (1 : ℝ) ≤ max Kc' K' := le_max_of_le_left hKc1; positivity
    calc (1 / 2) * max Kc' K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T 0 m) * envU Cg T 0 m)
        ≤ (1 / 2) * max Kc' K' * ((1 + Jsup) * envU Cg T 0 m) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith [hJsup m]) (henv0 m hm)) hmax0
      _ = ((1 / 2) * max Kc' K' * (1 + Jsup)) * envU Cg T 0 m := by ring
      _ ≤ max 1 ((1 / 2) * max Kc' K' * (1 + Jsup)) * envU Cg T 0 m :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (henv0 m hm)
  have hnd0 : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖T.nodeRel m t‖ ≤ g.r₀ / 16 := by
    intro m hm t ht htin
    have h1 := nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm t ⟨htin, ht.2⟩
    have h2 := (hbox m hm).trans (min_le_right _ _)
    have h3 := g.R₀_le
    have h4 := g.r₀_pos
    have hb : T.betaL m = (T.pl.P m).β := rfl
    rw [hb] at h1
    linarith
  have hplain : ∀ m, 1 ≤ m → ∀ j' ≤ 0, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn m ≤ τ then T.pl.θL m τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn m ≤ τ then T.pl.omL m τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (5 * g.r₀ / 8)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn m ≤ τ then T.pl.uL m τ y i else 0) t) ≤
          ENNReal.ofReal C := by
    intro m hm
    obtain ⟨Kc', hKc1, hL⟩ := hsites
    obtain ⟨L, Ls, Ls', Lv, Lv', -, -, -, -, -, -, -, -, -, -, hrows⟩ := hL m hm
    exact timeReg_plain_of_struct_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ 0 m hm L Ls Ls' Lv Lv' hrows
      (fun j' hj1 hj2 ↦ absurd hj2 (by omega)) (hnd0 m hm)
  have hforce : ∀ m, 1 ≤ m → ∀ j' : ℕ, j' + 1 ≤ 0 → ∀ k : ℕ, ∃ Φ : ℝ, 0 ≤ Φ ∧
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
      cnorm k (SolutionConstruction.Designed.dtj j'
        (Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m) t) ≤ ENNReal.ofReal Φ ∧
      cnorm k (SolutionConstruction.Designed.dtj j'
        (Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T)
          (Designed.GamL T) (Designed.omL T) m) t) ≤
        ENNReal.ofReal Φ := fun m hm j' hj' ↦ absurd hj' (by omega)
  have hconjOm0 := conjOm_rows_zero NStar Cr Cg K hK χ₀ hχ η T hT hΘ hfan0
  have hsiteRows0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k 0 :=
    siteRows_of_nodeRows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ 0 hsites hfan0 hconjOm0
      (PsiMax T) (XMax T)
      hsteerKin hbase hctrl hxc hxcRows hbg hNdispR hgen0 Kn hKn hnodeRel
      (fun m hm j' hj1 hj2 ↦ absurd hj2 (by omega))
  have hnodeTh := nodeTh_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ 0 hsites (PsiMax T)
      (XMax T) hsiteRows0
    hbase hbg hNnodeThR
  have hGamC := gamC_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ 0 hθΓ hnodeTh
  have hKap1 := kapEff_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ 0 (XMax T) hxcRows
      hsiteRows0 hGamC
  have hE0 := fanBridge_E_rows NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hΘ.core 0 hsites
    (PsiMax T) (XMax T) hbase hxc hxcRows hsiteRows0
  have hETG1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ steerG η T l s) (Icc a' b') ∧
        (∀ s ∈ Icc a' b', ∀ i₁ j₁ : Fin 2, |inner ℝ (e i₁) ((steerG η T l s) (e j₁))| ≤ 1e-12) ∧
        ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (0 + 1)
          (fun s ↦ inner ℝ (e i₁) ((steerG η T l s) (e j₁))) (Icc a' b') := by
    exact steerG_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ 0 (XMax T) hX0 hXmono hxcRows hsiteRows0
  have hMsteer0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ Msteer T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) 0
          (fun s ↦ inner ℝ (e i₁) ((Msteer T l s) (e j₁))) (Icc a' b') := by
    have hG0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
        b' < T.pl.t (k + 1) →
        ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
          ContDiffOn ℝ ∞ (fun s ↦ steerG η T l s) (Icc a' b') ∧
          (∀ s ∈ Icc a' b', ∀ i₁ j₁ : Fin 2, |inner ℝ (e i₁) ((steerG η T l s) (e j₁))| ≤ 1e-12) ∧
          ∀ i₁ j₁ : Fin 2,
          Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
            (fun m ↦ T.pl.Ufan lam k m) 0
            (fun s ↦ inner ℝ (e i₁) ((steerG η T l s) (e j₁))) (Icc a' b') := by
      obtain ⟨C, hC0, h⟩ := hETG1
      refine ⟨C, hC0, fun k hk lam hlam a' b' ha hab hb l hl1 hlk hman ↦ ?_⟩
      obtain ⟨hc, hs, hB⟩ := h k hk lam hlam a' b' ha hab hb l hl1 hlk hman
      exact ⟨hc, hs, fun i₁ j₁ m hm x hx ↦ hB i₁ j₁ m (by omega) x hx⟩
    exact msteer_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ 0 (PsiMax T) hΨ1 hΨmono hctrl hG0
  have hET0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ Mgrad T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) 0
          (fun s ↦ inner ℝ (e i₁) ((Mgrad T l s) (e j₁))) (Icc a' b') := by
    have hL0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
        b' < T.pl.t (k + 1) →
        ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
          ContDiffOn ℝ ∞ (fun s ↦ MgradLayers T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
          Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
            (fun m ↦ T.pl.Ufan lam k m) 0
            (fun s ↦ inner ℝ (e i₁) ((MgradLayers T l s) (e j₁))) (Icc a' b') := by
      obtain ⟨C, hC0, hL⟩ := hE0.2.1
      refine ⟨C, hC0, fun k hk lam hlam a' b' ha hab hb l hl1 hlk hman ↦ ?_⟩
      obtain ⟨hc, hB⟩ := hL k hk lam hlam a' b' ha hab hb l hl1 hlk hman
      exact ⟨hc, fun i₁ j₁ m hm x hx ↦ hB i₁ j₁ m (by omega) x hx⟩
    exact timeRegR_zero_aux_Mgrad_rows_of_split T 0 hL0 hMsteer0
  have hFR : FanBoundsR T 1 ∧ SolutionConstruction.ReducedStruct T.pl 1 := by
    exact reducedRows_ring_zero NStar Cr Cg hNreg K hK χ₀ hχ η T hT hΘ hCrle hsites hsiteRows0 hET0
        hE0.2.1 hETG1 hEOm0 hKap1 hE0.2.2
  exact {
    control := hcontrol
    base := hbase
    layers_plain := hplain
    forceRows := hforce
    sites := hsites
    bg := hbg
    fan := hFR.1
    conjOm := hconjOm0
    siteRows := hsiteRows0
    reduced := hFR.2
    node_smooth := hΘ.xc
    node := hnode
    node_base := hnode_base
    nodeRel := ⟨Kn, hKn, hnodeRel⟩
    nodeRelCrude := hnodeRelCrude
    nodeRelN := ⟨Kn₂, hKn₂, fun m hm _ ↦ hNNrows m hm⟩
    steerKin := hsteerKin
    steerRes := hsteerRes
    gamBar_le := hgam.1
    gamBar := hgam.2 }

end SolutionConstruction
end Ring
end EulerBlowup
