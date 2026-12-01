/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Construction.StageAnalysis.GrowthGoals
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthRun
public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Framework.StageAux.GexpAlong
import AffineCore.Skeleton.Framework.StageAux.GWindowReadback
import AffineCore.Skeleton.Framework.StageAux.GCoeffReadback
import AffineCore.Skeleton.Framework.StageAux.GExpansionWindow

/-!
# The coefficient goal of Step G

We prove `GoalCoeff`, the coefficient part of Step G (`StageAnalysis.GrowthCoeffs`): during growth
the effective gradient `𝒢_m` is within relative `kGyr εs` of `A_{m-1} κ`, `a` and `b` are positive,
`sqrt (a b)` is within `kGamma εs` of `Γ_m`, and `sqrt (b / a)` is within `kEigen εs` of
`N_m e^ρ / σ_{m-1}` and of `N_m / σ_{m-1}`. The inputs are the growth-expansion leaves
`GexpWindowAkRec`, `GexpWindowRec`, `GexpGammaRec`, `GexpUstarRec` and `GexpEigenRec`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Construction
namespace StageAnalysis
namespace GrowthGoalCoeff

open AffineCore.StageAnalysis AffineCore.Leaves AffineCore.Skeleton AffineCore.Skeleton.StageAux
open Protocol

/-- The coefficient goal from the growth-expansion leaves, given explicit letter inequalities: the
rows `Ku` and `Ke` for the eigen-slope windows, the smallness of their products with `εs`, and the
domination of `kGyr`, `kGamma` and `kEigen` by these rows. -/
private theorem goalCoeff_of_letters (d : LeafData) (hst : GenStanding d)
    (hC : GrowthGoals.Concl d) (hAk : GexpWindowAkRec) (hwin : GexpWindowRec) (hγ : GexpGammaRec)
    (hu : GexpUstarRec) (he : GexpEigenRec) {Ku Ke : ℝ}
    (hKu_row :
      d.L.kGrowthDrift + 2 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) ≤ Ku)
    (hKe_row : 10 * d.L.kGrowthDrift + 4 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W)
      ≤ Ke)
    (hsAk : (2 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * (1 + 8 * d.W.Cvth) +
      2 * (d.L.kGrowthDrift + d.L.kRhoIncr)) + 2) * d.epsS ≤ 1 / 2)
    (hsγ : ((d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) + 2 * d.L.kGrowthDrift) *
      d.epsS ≤ 1 / 2)
    (hsu : Ku * d.epsS ≤ 1 / 2) (hse : Ke * d.epsS ≤ 1 / 2)
    (hKgyr : 2 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * (1 + 8 * d.W.Cvth) +
      2 * (d.L.kGrowthDrift + d.L.kRhoIncr)) + 2 ≤ d.L.kGyr)
    (hKγ : (d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) + 2 * d.L.kGrowthDrift ≤
      d.L.kGamma)
    (hKu : Ku ≤ d.L.kEigen) (hKe : Ke ≤ d.L.kEigen) :
    GrowthGoals.GoalCoeff d := by
  intro lam hlam t' hm hBJ hH hB hctrl t ht
  have hj := hst.one_le
  have hεs := hst.hεs
  have hl : lam ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax := by
    rw [← GrowthRun.lamDom_eq d]; exact hlam
  have hctrl' :
      ∀ s ∈ Icc ((Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot s =
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j s := by
    simpa only [Nat.add_sub_cancel, GrowthGoals.famR] using hctrl
  obtain ⟨hw, htI, -, -, heq⟩ := GrowthRun.member_at d hst hC hl hBJ hB hctrl' ht
  have hal := GexpAlong.along_virtualGrowth d hst hC (c := t) htI.2
  have htt : t ∈ Icc (Readout.stageSetup d.pd d.j).tin t := ⟨htI.1, le_rfl⟩
  have hwin_sm : (d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W) * d.epsS ≤ 1 / 2 := by
    nlinarith [hst.hL.kGrowthDrift_pos]
  have hAkt := hAk d t _ hst hal hsAk t htt
  have hgt := hwin d t _ hst hal hwin_sm t htt
  have hγt := hγ d t _ hst hal hsγ t htt
  have hut := hu d t _ hst hal Ku hKu_row hsu t htt
  have het := he d t _ hst hal Ke hKe_row hse t htt
  obtain ⟨-, -, hall⟩ := RecoverGTop.run_charts_of d hst
    (RecoverGTop.chartBudgetG_of_standing d hst) ⟨hal.1, hal.2.1, hal.2.2.1⟩ t htt
  have hrec := GrowthRun.growth_inRecovered d hC
  have hW := RecoverGTop.growthWindows_of_standing d hst hal.1 hal.2.1
    (fun s hs ↦ hrec s ⟨hs.1, hs.2.trans htI.2⟩)
  have ha : 0 < Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t
      ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j) :=
    (RecoverGTop.aLoG_pos d hst hst.hCdef).trans_le (hW.acoef_lo t htt)
  have hb := hW.bcoef_pos t htt
  have hζ : Readings.zeta (Readout.stageSetup d.pd d.j).P
      ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j) ≠ 0 :=
    norm_pos_iff.1 (hst.thNonneg.len.trans_lt (hal.1.mem t htt (Fin.last d.j)).2.1)
  rw [← heq] at hAkt hgt hγt hut het hall ha hb hζ
  have h26 := GCoeffReadback.coeff_conjuncts_of_state d lam hw hall hεs.le ha hb
    (GExpansionWindow.sigJ_pos d hst).le (GexpAlong.sin_sAngG_pos d hst).le
      (GexpAlong.NTopG_pos d hst).le
    hγt hut het hKγ hKu hKe
  have hK0 : 0 < 2 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * (1 + 8 * d.W.Cvth) +
      2 * (d.L.kGrowthDrift + d.L.kRhoIncr)) + 2 := by
    have h1 := hst.hL.kEpsA_pos
    have h2 := hst.hL.kGrowthDrift_pos
    have h3 := hst.hL.kRhoIncr_pos
    have h4 := hst.hW.Cvth_gt
    positivity
  refine ⟨?_, h26⟩
  clear h26 hgt hγt hut het hall ha hb hW hrec hctrl hctrl' hB hBJ hH
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, Kc, k1, j⟩ := d
  rcases j with _ | n
  · exact absurd hj (by simp)
  dsimp only [LeafData.pd, GrowthGoals.famR] at hw hAkt hζ ⊢
  exact GWindowReadback.calG_memScaled_of_window W P N1 k lam hw hAkt (mul_pos hK0 hεs)
    (mul_le_mul_of_nonneg_right hKgyr hεs.le) hζ

/-- The coefficient goal for every datum in standing with its stage conclusions, from the
growth-expansion leaves alone, the letter inequalities being read from standing. -/
theorem goalCoeff_of_rows (hAk : GexpWindowAkRec) (hwin : GexpWindowRec) (hγ : GexpGammaRec)
    (hu : GexpUstarRec) (he : GexpEigenRec) (d : LeafData) (hst : GenStanding d)
    (hC : GrowthGoals.Concl d) : GrowthGoals.GoalCoeff d := by
  have hε := hst.hεs
  have h1 := hst.hL.kEpsA_pos
  have h2 := hst.hL.kGrowthDrift_pos
  have h3 := hst.hL.kRhoIncr_pos
  have h4 := hst.hW.Cvth_gt
  have hsm := hst.hsmall.gexp_small
  have hdG := hst.hDom.kGyr_domG
  have hdΓ := hst.hDom.kGamma_domG
  have hdE := hst.hDom.kEigen_domG
  refine goalCoeff_of_letters d hst hC hAk hwin hγ hu he
    (Ku := d.L.kGrowthDrift + 2 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W))
    (Ke := 10 * d.L.kGrowthDrift + 4 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W))
    le_rfl le_rfl ?_ ?_ ?_ ?_ (by linarith) ?_ ?_ ?_
  · have h : 2 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * (1 + 8 * d.W.Cvth) +
        2 * (d.L.kGrowthDrift + d.L.kRhoIncr)) + 2 ≤
        2 * (d.L.kEpsA + 6 * d.L.kRhoIncr + 7 * d.L.kGrowthDrift + 16 * d.W.Cvth + 4) := by linarith
    have := mul_le_mul_of_nonneg_right h hε.le
    linarith
  · unfold GExpansion.K_og
    have h : (d.L.kEpsA + d.L.kGrowthDrift + 2 * (1 + 8 * d.W.Cvth)) + 2 * d.L.kGrowthDrift ≤
        d.L.kEpsA + 6 * d.L.kRhoIncr + 7 * d.L.kGrowthDrift + 16 * d.W.Cvth + 4 := by linarith
    have := mul_le_mul_of_nonneg_right h hε.le
    linarith
  · unfold GExpansion.K_og
    have h : d.L.kGrowthDrift + 2 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * (1 + 8 * d.W.Cvth)) ≤
        2 * (d.L.kEpsA + 6 * d.L.kRhoIncr + 7 * d.L.kGrowthDrift + 16 * d.W.Cvth + 4) := by linarith
    have := mul_le_mul_of_nonneg_right h hε.le
    linarith
  · unfold GExpansion.K_og
    have h : 10 * d.L.kGrowthDrift + 4 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * (1 + 8 * d.W.Cvth)) ≤
        4 * (d.L.kEpsA + 6 * d.L.kRhoIncr + 7 * d.L.kGrowthDrift + 16 * d.W.Cvth + 4) := by linarith
    have := mul_le_mul_of_nonneg_right h hε.le
    linarith
  · unfold GExpansion.K_og; linarith
  · unfold GExpansion.K_og; linarith
  · unfold GExpansion.K_og; linarith

end GrowthGoalCoeff
end StageAnalysis
end Construction
end AffineCore
