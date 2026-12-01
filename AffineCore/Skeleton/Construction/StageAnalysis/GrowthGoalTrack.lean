/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.GexpAlong
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong

import AffineCore.Skeleton.Statement.StageAnalysis.Steps
public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Framework.StageAux.GrowthTrackReadback
public import AffineCore.Skeleton.Construction.StageAnalysis.GrowthGoals
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthRun
import AffineCore.Skeleton.Framework.StageAux.GExpansionWindow
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init

/-!
# The tracking goal of Step G

We prove `GoalTrack`, the tracking part of Step G (`StageAnalysis.GrowthTrack`): during growth the
slope `Ω / Θ` of the newest layer is within relative `kTrack εs` of the eigen-slope `sqrt (b / a)`,
and the growth rate `a Ω / Θ` is positive and within relative `kGrowthRate εs` of `Γ_m`. The input
is the growth-expansion leaf `GexpGammaRec`, and `Kgam` is the combination of letters that bounds
the relative error of `Γ`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Construction.StageAnalysis.GrowthGoalTrack

open AffineCore AffineCore.StageAnalysis AffineCore.Leaves AffineCore.Skeleton
open AffineCore.Skeleton.StageAux
open Protocol RecoverGTop GExpansion GExpansionRates GrowthTrackReadback

/-- The letter combination `k_εA + k_GD + 2 K_og + 2 k_GD` that bounds the relative error of the
rate in growth. -/
def Kgam (d : LeafData) : ℝ :=
  (d.L.kEpsA + d.L.kGrowthDrift + 2 * K_og d.W) + 2 * d.L.kGrowthDrift

/-- In standing, `Kgam ≥ 0`. -/
private theorem Kgam_nonneg (d : LeafData) (hst : GenStanding d) : 0 ≤ Kgam d := by
  unfold Kgam K_og
  have h1 := hst.hL.kEpsA_pos
  have h2 := hst.hL.kGrowthDrift_pos
  have h3 := hst.hW.Cvth_gt
  nlinarith

/-- In standing, `Kgam εs ≤ 1/2`. -/
private theorem Kgam_small (d : LeafData) (hst : GenStanding d) : Kgam d * d.epsS ≤ 1 / 2 := by
  unfold Kgam K_og
  have h := hst.hsmall.gexp_small
  have h1 := hst.hL.kRhoIncr_pos
  have h2 := hst.hL.kGrowthDrift_pos
  have hεs := hst.hεs
  nlinarith

/-- In standing, `Kgam ≤ kGamma`. -/
private theorem Kgam_le_kGamma (d : LeafData) (hst : GenStanding d) : Kgam d ≤ d.L.kGamma := by
  unfold Kgam K_og
  have h := hst.hDom.kGamma_domG
  linarith

/-- Tracking for a member of the kick family under the bootstrap boxes and the growth control: the
slope is within relative `kTrack εs` of `sqrt (b / a)`, `a Ω / Θ` is within relative
`kGrowthRate εs` of `Γ`, and the growth rate is positive. -/
private theorem track_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hγ : GexpGammaRec)
    {lam : ℝ} (hl : lam ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax) {t' : ℝ}
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t)
    {t : ℝ} (ht : t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') :
    (Window.relTol (d.L.kTrack * d.epsS)).Mem
        ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).slope (d.j + 1) t /
          Real.sqrt ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1) t /
            (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1) t)) ∧
    (Window.relTol (d.L.kGrowthRate * d.epsS)).MemScaled
        ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1))
        ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1) t *
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).slope (d.j + 1) t) ∧
    0 < (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1) t *
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).slope (d.j + 1) t := by
  obtain ⟨htI, hthor, -, -, hxt⟩ := GrowthRun.member_at d hst hC hl hBJ hB hctrl ht
  have hεs := hst.hεs
  set x := (Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th
  have hA : Along d t x := GexpAlong.along_virtualGrowth d hst hC hthor.2
  have hc : (Readout.stageSetup d.pd d.j).tin ≤ t := hthor.1
  have htt : t ∈ Icc (Readout.stageSetup d.pd d.j).tin t := ⟨hthor.1, le_rfl⟩
  have hγw : GammaWindowAlong d t x (Kgam d) := hγ d t x hst hA (Kgam_small d hst)
  have hW := GrowthRun.growth_windows d hst hC hthor
  have ha0 : 0 < Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
      (Fin.last d.j) :=
    lt_of_lt_of_le (RecoverGTop.aLoG_pos d hst hst.hCdef) (hW.acoef_lo t htt)
  have hb0 : 0 < Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) :=
    hW.bcoef_pos t htt
  obtain ⟨⟨hlo, hhi⟩, ⟨hrlo, hrhi⟩, hpos⟩ :=
    track_along d hst hA hc hγw (Kgam_nonneg d hst) htt ha0
  have ea := ReadoutAlong.familyReadout_acoef_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
    (GrowthRun.charts_of_bootB d hB ⟨htI.1, ht.2⟩)
  have eb := ReadoutAlong.familyReadout_bcoef_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
  have eΘ := Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
  have eΩ := Bridge.familyReadout_Omega_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)
  rw [Fin.val_last] at ea eb eΘ eΩ
  have eA : (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1) t =
      Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) := by
    rw [ea]
    change Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t
      ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t) (Fin.last d.j) = _
    rw [hxt]
  have eB : (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1) t =
      Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) := by
    rw [eb]
    change Readings.bcoef (Readout.stageSetup d.pd d.j).P
      ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t) (Fin.last d.j) = _
    rw [hxt]
  have eU : (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).slope (d.j + 1) t =
      Readings.slope (x t) (Fin.last d.j) := by
    unfold SkeletonReadout.slope Readings.slope
    rw [eΘ, eΩ]
    change ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t).Omega (Fin.last d.j) /
        ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t).Theta (Fin.last d.j) = _
    rw [hxt]
  have eG : (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1) = GamTopG d :=
    (GrowthRun.GamTopG_eq_rec d lam).symm
  have eus : Real.sqrt (Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) /
        Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)) =
      Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) := rfl
  rw [eA, eB, eU, eG, eus]
  set a := Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)
  set u := Readings.slope (x t) (Fin.last d.j)
  set us := Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
      (Fin.last d.j) with hus_def
  have hus0 : 0 < us := by
    rw [hus_def]
    change 0 < Real.sqrt (Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) /
      Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j))
    exact Real.sqrt_pos.2 (div_pos hb0 ha0)
  have hKT := hst.hDom.kLogCoef_le_kTrack
  have hau := hst.hDom.au_dom
  have hKγ := Kgam_le_kGamma d hst
  have hkL := hst.hL.kLogCoef_pos
  have hdom : (2 * Kgam d + d.L.kLogCoef) * d.epsS ≤ d.L.kGrowthRate * d.epsS :=
    mul_le_mul_of_nonneg_right (by linarith) hεs.le
  have hΓ0 : 0 ≤ GamTopG d := by
    rw [GamTopG_eq]
    exact (mul_pos (GExpansionWindow.sigJ_pos d hst) (GexpAlong.sin_sAngG_pos d hst)).le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hpos⟩
  · change 1 - d.L.kTrack * d.epsS ≤ u / us
    rw [le_div_iff₀ hus0]
    have : (1 - d.L.kTrack * d.epsS) * us ≤ (1 - d.L.kLogCoef * d.epsS) * us :=
      mul_le_mul_of_nonneg_right (by nlinarith) hus0.le
    exact this.trans hlo
  · change u / us ≤ 1 + d.L.kTrack * d.epsS
    rw [div_le_iff₀ hus0]
    have : (1 + d.L.kLogCoef * d.epsS) * us ≤ (1 + d.L.kTrack * d.epsS) * us :=
      mul_le_mul_of_nonneg_right (by nlinarith) hus0.le
    exact hhi.trans this
  · change (1 - d.L.kGrowthRate * d.epsS) * GamTopG d ≤ a * u
    have : (1 - d.L.kGrowthRate * d.epsS) * GamTopG d ≤
        (1 - (2 * Kgam d + d.L.kLogCoef) * d.epsS) * GamTopG d :=
      mul_le_mul_of_nonneg_right (by linarith) hΓ0
    exact this.trans hrlo
  · change a * u ≤ (1 + d.L.kGrowthRate * d.epsS) * GamTopG d
    have : (1 + (2 * Kgam d + d.L.kLogCoef) * d.epsS) * GamTopG d ≤
        (1 + d.L.kGrowthRate * d.epsS) * GamTopG d :=
      mul_le_mul_of_nonneg_right (by linarith) hΓ0
    exact hrhi.trans this

/-- The tracking goal for every datum in standing with its stage conclusions, from the leaf
`GexpGammaRec`. -/
theorem goalTrack_of_rows (hγ : GexpGammaRec) (d : LeafData) (hst : GenStanding d)
    (hC : GrowthGoals.Concl d) : GrowthGoals.GoalTrack d := by
  unfold GrowthGoals.GoalTrack GrowthGoals.famR GrowthGoals.lamDom
  intro lam hlam t'
  unfold GrowthTrack
  intro _h2 hBJ _hH hB hctrl t ht
  have hl : lam ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax := by
    rw [GrowthRun.lamDom_eq d] at hlam
    exact hlam
  have hctrl' : ∀ s ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot s =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j s := by grind
  exact track_of_standing d hst hC hγ hl hBJ hB hctrl' ht

end AffineCore.Construction.StageAnalysis.GrowthGoalTrack
