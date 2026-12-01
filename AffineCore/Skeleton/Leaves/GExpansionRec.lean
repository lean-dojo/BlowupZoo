/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Leaves.R05
public import AffineCore.Skeleton.Framework.StageAux.GExpansion

/-!
# Leaves of the expansion of the growth coefficient

During the growth of a generic stage the coefficient `calG` of the amplitude system is expanded
around its leading term along every growth path (`GExpansion.Along`). The leaves state the pieces
of that expansion (`I1` to `I4`) and the windows it gives: for `calG`, for its product with the
length of the covector and the sine of the relative tilt, for the rate `γ`, for `ustar`, for the
eigenvector ratio and for the top pair, and the hit time from the rate window.
-/

public section

open Set
open AffineCore.Protocol AffineCore.Skeleton.StageAux

namespace AffineCore
namespace Leaves

/-- Along the path up to `c`, `calG` differs from `A_(j-1) |ζ| sin(relTilt)` by at most `K εs` times
that product. -/
@[expose]
def GWindowAkappaAlong (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) (K : ℝ) : Prop :=
  ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    |GrowthReadings.calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) -
        Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ *
          (‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ *
            Real.sin (BoxesGrowth.relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)))| ≤
      (K * d.epsS) *
        (Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ *
          (‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ *
            Real.sin (BoxesGrowth.relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j))))

/-- The first piece `I1` of the expansion along every growth path of a generic stage, with constant
`kEpsA`. -/
@[expose] def GexpI1Rec : Prop :=
  ∀ (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)), GenStanding d →
    AffineCore.Skeleton.StageAux.GExpansion.Along d c x →
    AffineCore.Skeleton.StageAux.GExpansion.I1 d c x d.L.kEpsA

/-- The second piece `I2` of the expansion, with constant `K_og`. -/
@[expose] def GexpI2Rec : Prop :=
  ∀ (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)), GenStanding d →
    AffineCore.Skeleton.StageAux.GExpansion.Along d c x →
    AffineCore.Skeleton.StageAux.GExpansion.I2 d c x
      (AffineCore.Skeleton.StageAux.GExpansion.K_og d.W)

/-- The third piece `I3` of the expansion, with constant `kGrowthDrift`. -/
@[expose] def GexpI3Rec : Prop :=
  ∀ (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)), GenStanding d →
    AffineCore.Skeleton.StageAux.GExpansion.Along d c x →
    AffineCore.Skeleton.StageAux.GExpansion.I3 d c x d.L.kGrowthDrift

/-- The fourth piece `I4` of the expansion, with constant `2 kGrowthDrift`. -/
@[expose] def GexpI4Rec : Prop :=
  ∀ (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)), GenStanding d →
    AffineCore.Skeleton.StageAux.GExpansion.Along d c x →
    AffineCore.Skeleton.StageAux.GExpansion.I4 d c x (2 * d.L.kGrowthDrift)

/-- The window `GWindowAlong` for `calG` along every growth path, when its constant times `εs` is at
most `1/2`. -/
@[expose] def GexpWindowRec : Prop :=
  ∀ (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)), GenStanding d →
    AffineCore.Skeleton.StageAux.GExpansion.Along d c x →
    (d.L.kEpsA + d.L.kGrowthDrift + 2 * AffineCore.Skeleton.StageAux.GExpansion.K_og d.W) *
      d.epsS ≤ 1/2 →
    AffineCore.Skeleton.StageAux.GExpansion.GWindowAlong d c x (d.L.kEpsA + d.L.kGrowthDrift +
      2 * AffineCore.Skeleton.StageAux.GExpansion.K_og d.W)

/-- The window `GWindowAkappaAlong` along every growth path, when its constant times `εs` is at most
`1/2`. -/
@[expose] def GexpWindowAkRec : Prop :=
  ∀ (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)), GenStanding d →
    AffineCore.Skeleton.StageAux.GExpansion.Along d c x →
    (2 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * (1 + 8 * d.W.Cvth) +
      2 * (d.L.kGrowthDrift + d.L.kRhoIncr)) + 2) * d.epsS ≤ 1/2 →
    GWindowAkappaAlong d c x (2 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * (1 + 8 * d.W.Cvth) +
      2 * (d.L.kGrowthDrift + d.L.kRhoIncr)) + 2)

/-- The window `GammaWindowAlong` for the growth rate along every growth path. -/
@[expose] def GexpGammaRec : Prop :=
  ∀ (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)), GenStanding d →
    AffineCore.Skeleton.StageAux.GExpansion.Along d c x →
    ((d.L.kEpsA + d.L.kGrowthDrift + 2 * AffineCore.Skeleton.StageAux.GExpansion.K_og d.W) +
      2 * d.L.kGrowthDrift) * d.epsS ≤ 1/2 →
    AffineCore.Skeleton.StageAux.GExpansion.GammaWindowAlong d c x
      ((d.L.kEpsA + d.L.kGrowthDrift + 2 * AffineCore.Skeleton.StageAux.GExpansion.K_og d.W) +
        2 * d.L.kGrowthDrift)

/-- The window `UstarWindowAlong` for `ustar` along every growth path, for every large enough
constant. -/
@[expose] def GexpUstarRec : Prop :=
  ∀ (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)), GenStanding d →
    AffineCore.Skeleton.StageAux.GExpansion.Along d c x →
    ∀ K : ℝ, d.L.kGrowthDrift +
      2 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * AffineCore.Skeleton.StageAux.GExpansion.K_og d.W) ≤
      K → K * d.epsS ≤ 1/2 →
      AffineCore.Skeleton.StageAux.GExpansion.UstarWindowAlong d c x K

/-- The window `EigenRatioAlong` for the eigenvector ratio along every growth path, for every large
enough constant. -/
@[expose] def GexpEigenRec : Prop :=
  ∀ (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)), GenStanding d →
    AffineCore.Skeleton.StageAux.GExpansion.Along d c x →
    ∀ K : ℝ, 10 * d.L.kGrowthDrift +
      4 * (d.L.kEpsA + d.L.kGrowthDrift + 2 * AffineCore.Skeleton.StageAux.GExpansion.K_og d.W) ≤
      K → K * d.epsS ≤ 1/2 →
      AffineCore.Skeleton.StageAux.GExpansion.EigenRatioAlong d c x K

/-- Along the path up to `c`, the vorticity of the newest layer is at most
`(1 + K εs) NTopG Pamp / σ`. -/
@[expose] def TopPairAlong (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) (K : ℝ) : Prop :=
  ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    |(x t).Omega (Fin.last d.j)| ≤
      (1 + K * d.epsS) * RecoverGTop.NTopG d * Readings.Pamp (x t) (Fin.last d.j) /
        RecoverGTop.sigJ d

/-- The top pair bound `TopPairAlong` along every growth path whose ramped amplitude is positive and
whose slope lies between 0 and `(1 + ν) ustar`. -/
@[expose] def GexpTopPairRec : Prop :=
  ∀ (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) (ν Ku K : ℝ), GenStanding d →
    AffineCore.Skeleton.StageAux.GExpansion.Along d c x →
    (∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.Pamp (x t) (Fin.last d.j) ∧
      0 ≤ Readings.slope (x t) (Fin.last d.j) ∧
      Readings.slope (x t) (Fin.last d.j) ≤
        (1 + ν) * Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
          (Fin.last d.j)) →
    AffineCore.Skeleton.StageAux.GExpansion.UstarWindowAlong d c x Ku →
    0 ≤ ν → 0 ≤ Ku →
    (1 + ν) * (1 + Ku * d.epsS) * (1 + 2 * (d.L.kGrowthDrift * d.epsS)) ≤ 1 + K * d.epsS →
    TopPairAlong d c x K

/-- The hit time of the growth phase read off the rate window, under smallness conditions on the
constants. -/
@[expose] def GexpHitTauOfGammaRec : Prop :=
  ∀ (d : LeafData) (x : ℝ → StageState (d.j + 1)) (Kgam K : ℝ), GenStanding d →
    AffineCore.Skeleton.StageAux.GExpansion.Along d (Protocol.Readout.stageSetup d.pd d.j).thor x →
    AffineCore.Skeleton.StageAux.GExpansion.GammaWindowAlong d
      (Protocol.Readout.stageSetup d.pd d.j).thor x Kgam →
    0 ≤ Kgam → Kgam * d.epsS ≤ 1 → Kgam + d.L.kLogCoef * d.epsS + 1 ≤ K →
    6 * K * d.epsS ≤ 1 →
    (4 * K + 8) * d.epsS ≤ 1 →
    (1 + 2 * (K * d.epsS)) * (1 + 2 * d.epsS) ≤ d.W.CS →
    ∀ t ∈ Set.Ioo (Protocol.Readout.stageSetup d.pd d.j).tin
        (Protocol.Readout.stageSetup d.pd d.j).thor,
      AffineCore.Skeleton.StageAux.GExpansion.HitTauClaim K (4 * K + 8) d.epsS
        (AffineCore.Skeleton.StageAux.RecoverGTop.GamTopG d)
        (AffineCore.Skeleton.StageAux.RecoverGTop.LTopG d) (d.S.sigma (d.j - 1))
        (Readings.acoef d.pd.pr.eta (Protocol.Readout.stageSetup d.pd d.j).P t (x t)
            (Fin.last d.j) * Readings.slope (x t) (Fin.last d.j))
        (ODE.hitTime (fun s ↦ Readings.Pamp (x s) (Fin.last d.j))
            (Protocol.Readout.stageSetup d.pd d.j).inp.target
            (Protocol.Readout.stageSetup d.pd d.j).tin (Protocol.Readout.stageSetup d.pd d.j).thor -
          (Protocol.Readout.stageSetup d.pd d.j).tin)

end Leaves
end AffineCore
