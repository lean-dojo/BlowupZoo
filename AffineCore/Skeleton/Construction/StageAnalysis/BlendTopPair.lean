/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.StageAux.SteerCharts
import AffineCore.Skeleton.Framework.StageAux.Bridge

/-!
# The top pair through the blend

We prove `top_pair_of_recovered`: along a member of the kick family that follows the pre-steer
trajectory through the blend, while the blend states lie in their recovered boxes, the newest layer
keeps `Θ < 0`, `Ω < 0` and `|Ω| ≤ (1 + kTopPair εs) N P / σ`, the top-pair clause of Step B.
-/

public section

noncomputable section

open Set

namespace AffineCore.Construction.StageAnalysis.BlendTopPair

open AffineCore AffineCore.StageAnalysis AffineCore.Protocol AffineCore.Leaves
open AffineCore.Skeleton AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.BoxesGeneric

/-- Top pair in the blend: on `[t_a, t_1]` the newest layer of the family readout has `Θ < 0`,
`Ω < 0`, and `|Ω|` bounded by `(1 + kTopPair εs)` times `N_{j+1} (-Θ) / σ_{j-1}`, provided the box
factors satisfy `(1 + k_logcoef εs)(1 + k_eigen εs)(1 + Kus εs) ≤ 1 + kTopPair εs`. -/
theorem top_pair_of_recovered (d : LeafData) (hst : GenStanding d) {lam : ℝ}
    (hfamB : ∀ t ∈ Icc (Readout.tA d.pd d.j) (Readout.tOne d.pd d.j),
      (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t =
        (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t)
    (hrecBall : ∀ t ∈ Icc (Readout.tA d.pd d.j) (Readout.tOne d.pd d.j),
      (blendBoxes d.cB d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t))
    (htarget : 0 < (Readout.stageSetup d.pd d.j).inp.target)
    (hwin : Readout.tIn d.pd d.j ≤ Readout.tA d.pd d.j ∧
      Readout.tOne d.pd d.j ≤ Readout.tB d.pd d.j)
    (hN : 0 < N d.P d.N1 (d.j + 1)) (hσ : 0 < Readout.sigma d.pd (d.j - 1))
    {Kus : ℝ}
    (hus : (Window.relTol (Kus * d.epsS)).Mem
      (Readout.sigma d.pd (d.j - 1) * ustarAt d.pd d.j / N d.P d.N1 (d.j + 1)))
    (hdom : (1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS) * (1 + Kus * d.epsS)
      ≤ 1 + d.L.kTopPair * d.epsS) :
    ∀ t ∈ Icc (Readout.tA d.pd d.j) (Readout.tOne d.pd d.j),
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Theta (d.j + 1) t < 0 ∧
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Omega (d.j + 1) t < 0 ∧
      |(familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Omega (d.j + 1) t| ≤
        (1 + d.L.kTopPair * d.epsS) * N d.P d.N1 (d.j + 1) *
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Pamp (d.j + 1) t /
          Readout.sigma d.pd (d.j - 1) := by
  intro t ht
  set R := familyReadout d.W d.P d.N1 d.k (d.j + 1) lam with hR
  set y := (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t
  have hcB : d.cB = BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS := hst.hcBeq
  have sd := hst.steerData
  have sc := hst.boxFacts.scales
  have hw : Readout.tIn d.pd d.j ≤ t ∧ t ≤ Readout.tB d.pd d.j :=
    ⟨hwin.1.trans ht.1, ht.2.trans hwin.2⟩
  have hpd : protocolData d.W.CS d.P d.N1 d.k = d.pd := rfl
  have hΘ : R.Theta (d.j + 1) t = y.Theta (Fin.last d.j) := by
    have h := Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k lam hw (Fin.last d.j)
    simp only [Fin.val_last] at h
    rw [hR, h, hpd, hfamB t ht]
  have hΩ : R.Omega (d.j + 1) t = y.Omega (Fin.last d.j) := by
    have h := Bridge.familyReadout_Omega_eq d.W d.P d.N1 d.k lam hw (Fin.last d.j)
    simp only [Fin.val_last] at h
    rw [hR, h, hpd, hfamB t ht]
  have hrec := hrecBall t ht
  obtain ⟨p1, -⟩ := SteerCharts.bound_of_inRecovered_blend hrec (spec_PampTopB_mem d.cB d.pd d.j)
  have hPlo : d.cB.pTopLoR * (Readout.stageSetup d.pd d.j).inp.target ≤
      Readings.Pamp y (Fin.last d.j) := by
    have h : d.cB.pTopLoR ≤ Readings.Pamp y (Fin.last d.j) /
        (Readout.stageSetup d.pd d.j).inp.target := p1
    rwa [le_div_iff₀ htarget] at h
  have hpR : d.cB.pTopLoR = 1 := by rw [hcB]; rfl
  have hP : 0 < Readings.Pamp y (Fin.last d.j) := by nlinarith
  have hΘneg : y.Theta (Fin.last d.j) < 0 := by unfold Readings.Pamp at hP; linarith
  have hclamp : y.Theta (Fin.last d.j) ≤ -(seedAmpAt d.pd d.j / 2) := by
    have hc := sd.clamp
    unfold Readings.Pamp at hPlo
    simp only [LeafData.pd] at hc hPlo ⊢
    linarith
  obtain ⟨r0, r1⟩ := SteerCharts.bound_of_inRecovered_blend hrec
      (spec_slopeRatioB_mem d.cB d.pd d.j)
  have hmin : min (y.Theta (Fin.last d.j)) (-(seedAmpAt d.pd d.j / 2)) = y.Theta (Fin.last d.j) :=
    min_eq_left hclamp
  have hus0 := sc.ustar_pos
  have hden : ustarAt d.pd d.j * y.Theta (Fin.last d.j) < 0 := mul_neg_of_pos_of_neg hus0 hΘneg
  have hr1 : y.Omega (Fin.last d.j) / (ustarAt d.pd d.j * y.Theta (Fin.last d.j)) ≤ d.cB.rHiR := by
    have h : SlopeRatio.slopeRatio (ustarAt d.pd d.j) (seedAmpAt d.pd d.j) (Fin.last d.j) y ≤
        d.cB.rHiR := r1
    unfold SlopeRatio.slopeRatio at h
    rwa [hmin] at h
  have hr0 : d.cB.rLoR ≤ y.Omega (Fin.last d.j) / (ustarAt d.pd d.j * y.Theta (Fin.last d.j)) := by
    have h : d.cB.rLoR ≤ SlopeRatio.slopeRatio (ustarAt d.pd d.j) (seedAmpAt d.pd d.j)
        (Fin.last d.j) y := r0
    unfold SlopeRatio.slopeRatio at h
    rwa [hmin] at h
  have hΩneg : y.Omega (Fin.last d.j) < 0 := by
    have hpos : 0 < y.Omega (Fin.last d.j) / (ustarAt d.pd d.j * y.Theta (Fin.last d.j)) :=
      sd.slope_pos.trans_le hr0
    exact (div_pos_iff.1 hpos).elim (fun h ↦ absurd h.2 (not_lt.2 hden.le)) (fun h ↦ h.1)
  have hΩle : |y.Omega (Fin.last d.j)| ≤
      d.cB.rHiR * ustarAt d.pd d.j * Readings.Pamp y (Fin.last d.j) := by
    rw [abs_of_neg hΩneg]
    have h := (div_le_iff_of_neg hden).1 hr1
    unfold Readings.Pamp
    nlinarith
  have husle : ustarAt d.pd d.j ≤ (1 + Kus * d.epsS) * N d.P d.N1 (d.j + 1) /
      Readout.sigma d.pd (d.j - 1) := by
    have h := hus.2
    simp only [Window.relTol] at h
    rw [div_le_iff₀ hN] at h
    rw [le_div_iff₀ hσ]
    linarith
  have hrHi : d.cB.rHiR = (1 + d.L.kLogCoef * d.epsS) * (1 + d.L.kEigen * d.epsS) := by
    rw [hcB]; rfl
  have hrHi0 : 0 ≤ d.cB.rHiR := sd.slope_pos.le.trans (hr0.trans hr1)
  refine ⟨by rw [hΘ]; exact hΘneg, by rw [hΩ]; exact hΩneg, ?_⟩
  rw [hΩ, show R.Pamp (d.j + 1) t = Readings.Pamp y (Fin.last d.j) by
    unfold SkeletonReadout.Pamp Readings.Pamp; rw [hΘ]]
  calc |y.Omega (Fin.last d.j)|
      ≤ d.cB.rHiR * ustarAt d.pd d.j * Readings.Pamp y (Fin.last d.j) := hΩle
    _ ≤ d.cB.rHiR * ((1 + Kus * d.epsS) * N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1))
          * Readings.Pamp y (Fin.last d.j) := by gcongr
    _ = (d.cB.rHiR * (1 + Kus * d.epsS)) * Readings.Pamp y (Fin.last d.j)
          * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)) := by ring
    _ ≤ (1 + d.L.kTopPair * d.epsS) * Readings.Pamp y (Fin.last d.j)
          * (N d.P d.N1 (d.j + 1) / Readout.sigma d.pd (d.j - 1)) := by
        gcongr
        rw [hrHi]; exact hdom
    _ = (1 + d.L.kTopPair * d.epsS) * N d.P d.N1 (d.j + 1) * Readings.Pamp y (Fin.last d.j)
          / Readout.sigma d.pd (d.j - 1) := by ring

end AffineCore.Construction.StageAnalysis.BlendTopPair
