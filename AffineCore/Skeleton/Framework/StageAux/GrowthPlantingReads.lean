/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.PlantingSlope

import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH
public import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRatesOfLetters
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRestOfStanding
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# More planting facts for the growth boxes

Further facts about the planted state of stage `j + 1` under the planting standing: `ψ` in its
recovered window (`psi_planting_lo_of_pre`, `psi_planting_hi_of_pre`), the new tilt within the frame
cap and its covector upright enough (`normCap_top_of_pre`, `z2_top_of_pre'`), the planted vorticity
of the new layer below its cap (`OmegaTop_of_pre`), and the drift of `ψ` over the growth horizon
inside the recovered band (`psiRateFine_horizon_le`). We also check the room in the cap and
tolerance constants chosen from the letters.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthPlantingReads

open Protocol Leaves BoxesGrowth GrowthAdequate GrowthPlanting

/-- The frozen tilt of the first layer is `s*`. -/
theorem sOne_eq (d : LeafData) : sOne (Frozen.ofStage d.cG.cap d.pd d.j) = d.P.sStar := by rfl

/-- Under the planting standing the planted angle `ψ` lies in `(1 ± psiTol) s*`. -/
private theorem psi_window_of_pre {d : LeafData} (hst : PreStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j) :
    (1 - d.C.psiTol) * d.P.sStar ≤ (Readout.stageSetup d.pd d.j).x0.psi ∧
    (Readout.stageSetup d.pd d.j).x0.psi ≤ (1 + d.C.psiTol) * d.P.sStar := by
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have hH := hst.hH
  rw [hn] at hH hidx ⊢
  exact (InitGeneric.planting_facts_of_hypH hH hidx).psi_window

/-- Under the planting standing the planted angle lies above the recovered lower edge
`(1 - psiTolR) s*`. -/
theorem psi_planting_lo_of_pre {d : LeafData} (hst : PreStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (psiTol_le : d.C.psiTol ≤ d.cG.box.psiTolR) :
    (1 - d.cG.box.psiTolR) * sOne (Frozen.ofStage d.cG.cap d.pd d.j) ≤
      (Readout.stageSetup d.pd d.j).x0.psi := by
  rw [sOne_eq]
  have h := (psi_window_of_pre hst hidx).1
  have hs := hst.hP.sStar_pos
  nlinarith

/-- Under the planting standing the planted angle lies below the recovered upper edge
`(1 + psiTolR) s*`. -/
theorem psi_planting_hi_of_pre {d : LeafData} (hst : PreStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (psiTol_le : d.C.psiTol ≤ d.cG.box.psiTolR) :
    (Readout.stageSetup d.pd d.j).x0.psi ≤
      (1 + d.cG.box.psiTolR) * sOne (Frozen.ofStage d.cG.cap d.pd d.j) := by
  rw [sOne_eq]
  have h := (psi_window_of_pre hst hidx).2
  have hs := hst.hP.sStar_pos
  nlinarith

/-- Under the planting standing with `εs ≤ normCapCoef`, the tilt of the new stage is at most
`normCapCoef`. -/
theorem normCap_top_of_pre {d : LeafData} (hst : PreStanding d)
    (normCapCoef_room : d.epsS ≤ d.cG.cap.normCapCoef) :
    Readout.tiltS d.pd d.j ≤ d.cG.cap.normCapCoef := by
  rw [GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt d d.j]
  exact (sTilt_le_epsS hst).1.trans normCapCoef_room

/-- Under the planting standing with `z2C = 1/4` and `ε ≤ 1/4`, `z2C ≤ cos (s)` for the new tilt. -/
theorem z2_top_of_pre' {d : LeafData} (hst : PreStanding d) (z2C_val : d.cG.box.z2C = 1 / 4)
    (hε : d.eps ≤ 1 / 4) :
    d.cG.box.z2C ≤ Real.cos (Readout.tiltS d.pd d.j) := by
  have htilt : Readout.tiltS d.pd d.j = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).sAngle =
      (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
    rw [ReadoutDict.readout_sTilt_succ]; rfl
  rw [htilt, z2C_val]
  obtain ⟨hsε, -⟩ := sTilt_le_epsS hst
  have hs0 := (sTilt_pos hst d.j le_rfl).le
  have hε4 : d.epsS ≤ 1 / 4 := hst.hsmall.epss_le_eps.trans hε
  have hcos := Real.one_sub_sq_div_two_le_cos (x := d.S.sTilt d.P d.N1 d.k (d.j + 1))
  have : (31 : ℝ) / 32 ≤ 1 - d.S.sTilt d.P d.N1 d.k (d.j + 1) ^ 2 / 2 := by nlinarith
  linarith

/-- Under the planting standing, `σ` of protocol stage `j - 1` is the readout `σ_j`. -/
theorem sigma_parent_eq {d : LeafData} (hst : PreStanding d) :
    Readout.sigma d.pd (d.j - 1) = d.S.sigma d.j := by
  have hj := hst.one_le
  have h := frozen_sig_eq d ⟨d.j - 1, by omega⟩
  rw [show (⟨d.j - 1, _⟩ : Fin (d.j + 1)).val + 1 = d.j from Nat.sub_add_cancel hj] at h
  exact h

/-- `sqrt (N² x) = N sqrt x` for `N ≥ 0`. -/
private theorem sqrt_sq_mul {N x : ℝ} (hN : 0 ≤ N) :
    Real.sqrt (N ^ 2 * x) = N * Real.sqrt x := by cas

/-- Under the planting standing, the planted vorticity `u*₀ seed` of the new layer is below its
cap. -/
theorem OmegaTop_of_pre {d : LeafData} (hst : PreStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (hTol : d.C.aTolLand ≤ d.cG.box.aPrevR) (hz2 : 0 ≤ d.C.zeta2Floor) (hOld : OldAmpsAtPlanting d)
    (haOld : 0 ≤ 1 + d.cG.box.aOldR) (hΘcoef : 0 ≤ d.cG.cap.ThetaTopCoef)
    (hΩcoef : 0 ≤ d.cG.cap.OmTopCoef)
    (OmTopCoef_room : 1 ≤ d.cG.cap.OmTopCoef ^ 2 *
      ((1 - d.cG.box.aPrevR) - Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)))) :
    |(Readout.stageSetup d.pd d.j).x0.Omega (Fin.last d.j)| ≤
      (Frozen.ofStage d.cG.cap d.pd d.j).OmegaCap (Fin.last d.j) := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hH := hst.hH
  have hcap : (Frozen.ofStage d.cG.cap d.pd d.j).OmegaCap (Fin.last d.j) =
      d.cG.cap.OmTopCoef * (Readout.inputs d.pd d.j).Nlay *
        (|(Readout.inputs d.pd d.j).seed| * Real.exp (d.cG.cap.ThetaTopCoef *
          (Readout.inputs d.pd d.j).Gam * (Readout.inputs d.pd d.j).horizon)) / d.S.sigma d.j := by
    rw [← sigma_parent_eq hst]
    change (if (Fin.last d.j).val = d.j then _ else _) = _
    rw [ite_eq_left (Fin.val_last _)]
  rw [hcap]
  have hsA : (Readout.stageSetup d.pd d.j).inp.sAngle = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).sAngle =
      (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
    rw [ReadoutDict.readout_sTilt_succ]; rfl
  have hσ : 0 < d.S.sigma d.j := hst.hH.sigma_pos d.j (by omega)
  have hs0 : 0 < (Readout.stageSetup d.pd d.j).inp.sAngle := by rw [hsA]; exact hst.sched.sTilt_pos
  have hsε : (Readout.stageSetup d.pd d.j).inp.sAngle ≤ d.epsS := by
    rw [hsA]; exact (sTilt_le_epsS hst).1
  have hεh := hst.hsmall.epss_le_half
  have hsπ : (Readout.stageSetup d.pd d.j).inp.sAngle ≤ Real.pi / 2 := by
    have := Real.pi_gt_three; linarith
  have hsin0 : 0 < Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by have := Real.pi_gt_three; linarith)
  have hjordan : (Readout.stageSetup d.pd d.j).inp.sAngle ≤
      Real.pi / 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle := by
    have := Real.mul_le_sin hs0.le hsπ
    have hπ : 0 < Real.pi := Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at this
    nlinarith
  have hA := massA_le hst haOld
  rw [← hsA] at hA
  have hcoef0 : 0 ≤ d.epsS * (3 + 2 * d.cG.box.aOldR) :=
    mul_nonneg hεs.le (by linarith only [haOld])
  have hAη : |(Readout.stageSetup d.pd d.j).P.A0| +
      HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) ≤
      Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)) *
        (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) := by
    refine hA.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hjordan
      (mul_nonneg hcoef0 (sq_nonneg (d.S.sigma d.j)))
    calc d.epsS * (3 + 2 * d.cG.box.aOldR) *
          (d.S.sigma d.j ^ 2 * (Readout.stageSetup d.pd d.j).inp.sAngle)
        = d.epsS * (3 + 2 * d.cG.box.aOldR) * d.S.sigma d.j ^ 2 *
          (Readout.stageSetup d.pd d.j).inp.sAngle := by ring
      _ ≤ d.epsS * (3 + 2 * d.cG.box.aOldR) * d.S.sigma d.j ^ 2 *
          (Real.pi / 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) := h3
      _ = _ := by ring
  set c₁ := (1 - d.cG.box.aPrevR) - Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)) with hc₁
  have hc₁pos : 0 < c₁ := by
    by_contra h
    have : d.cG.cap.OmTopCoef ^ 2 * c₁ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.1 h)
    linarith
  set X := d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle with hX
  have hX0 : 0 < X := mul_pos (pow_pos hσ 2) hsin0
  set floor := (1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
      Real.sin (1 * (Readout.stageSetup d.pd d.j).inp.sAngle) -
    |(Readout.stageSetup d.pd d.j).P.A0| -
    HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) with hfl
  have hfloor_ge : c₁ * X ≤ floor := by grind
  have hfloor_pos : 0 < floor := lt_of_lt_of_le (mul_pos hc₁pos hX0) hfloor_ge
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have hNpos : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) := by
    rw [hn, Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]
    change 0 < (Readout.inputs d.pd (n + 1)).Nlay
    unfold LeafData.pd; rw [ReadoutDict.inputs_Nlay]
    exact lt_trans zero_lt_one (one_lt_N_of_pre hst _ (by omega))
  have hNlay : (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) =
      (Readout.inputs d.pd d.j).Nlay := by
    rw [hn, Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]; rfl
  have hOld' : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ n + 1 →
      (Protocol.readout d.W d.P d.N1 d.k).Aamp d.P d.N1 i
          ((Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2)) ≤
        (1 + d.cG.box.aOldR) * (Protocol.readout d.W d.P d.N1 d.k).sigma i ^ 2 := by
    intro i hi hij; have := hOld i hi (by omega); rw [hn] at this; exact this
  have hfloor' : floor = (1 - d.cG.box.aPrevR) * (Protocol.readout d.W d.P d.N1 d.k).sigma d.j ^ 2 *
        Real.sin (1 * (Readout.stageSetup d.pd d.j).inp.sAngle) -
      |(Readout.stageSetup d.pd d.j).P.A0| -
      ∑ i : Fin (d.j + 1), (if i.val + 2 ≤ d.j then
        (1 + d.cG.box.aOldR) * (Protocol.readout d.W d.P d.N1 d.k).sigma (i.val + 1) ^ 2
        else 0) := by rfl
  have hHn : StageAnalysis.HypH d.C d.P d.N1 d.k d.S (n + 2) := by rw [hn] at hH; exact hH
  have hidxn := hidx; rw [hn] at hidxn
  have hang0 : 0 ≤ (Readout.stageSetup d.pd (n + 1)).inp.sAngle := by rw [← hn]; exact hs0.le
  have hang1 : (Readout.stageSetup d.pd (n + 1)).inp.sAngle ≤ Real.pi / 2 := by rw [← hn]; exact hsπ
  have ha := acoef_top_x0_ge d.W d.P d.N1 d.k d.C d.cG n hst.hP hst.hN1.le hHn hidxn hTol hz2
    (v := 1) zero_le_one le_rfl hang0 hang1 hOld'
  have hfloorN : floor / (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) ≤
      Readings.acoef d.P.eta (Readout.stageSetup d.pd d.j).P (Readout.tIn d.pd d.j)
        (Readout.stageSetup d.pd d.j).x0 (Fin.last d.j) := by
    rw [hfloor', hn]; exact ha
  have hPF := InitGeneric.planting_facts_of_hypH hHn hidxn
  have hΩ : (Readout.stageSetup d.pd d.j).x0.Omega (Fin.last d.j) =
      Readings.ustar d.P.eta (Readout.stageSetup d.pd d.j).P (Readout.tIn d.pd d.j)
        (Readout.stageSetup d.pd d.j).x0 (Fin.last d.j) *
        (Readout.stageSetup d.pd d.j).x0.Theta (Fin.last d.j) := by
    rw [hn]; unfold LeafData.pd; rw [hPF.top_Omega, hPF.top_Theta]; rfl
  have htop : Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
      (Fin.last d.j) = Mat2.unitAt (Readout.stageSetup d.pd d.j).inp.sAngle := by
    have h := hPF.top_zeta; rw [← hn] at h; exact h
  have hΘ : (Readout.stageSetup d.pd d.j).x0.Theta (Fin.last d.j) =
      (Readout.inputs d.pd d.j).seed := by
    have h := hPF.top_Theta; rw [← hn] at h; exact h
  have hNs : 0 ≤ (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
      Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle := by positivity
  have haLo : 0 < floor / (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) :=
    div_pos hfloor_pos hNpos
  have hE : 1 ≤ Real.exp (d.cG.cap.ThetaTopCoef * (Readout.inputs d.pd d.j).Gam *
      (Readout.inputs d.pd d.j).horizon) := by
    refine Real.one_le_exp ?_
    have hΓ : 0 < (Readout.inputs d.pd d.j).Gam := by
      have e : (Readout.inputs d.pd d.j).Gam =
          (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) :=
        (ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j).symm
      rw [e]; exact hst.sched.Gam_pos
    have hh : 0 < (Readout.inputs d.pd d.j).horizon := by
      rw [inputs_horizon_eq hst]
      exact div_pos (lt_trans one_pos hst.hW.CS_gt) (hst.hH.sigma_pos _ (by omega))
    positivity
  have hsqrt : Real.sqrt ((Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
      Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle /
        (floor / (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j))) ≤
      d.cG.cap.OmTopCoef * (Readout.inputs d.pd d.j).Nlay / d.S.sigma d.j := by
    rw [hNlay] at hNpos ⊢
    set N := (Readout.inputs d.pd d.j).Nlay
    have e1 : N * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle / (floor / N) =
        N ^ 2 * (Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle / floor) := by grind
    rw [e1, sqrt_sq_mul hNpos.le, show d.cG.cap.OmTopCoef * N / d.S.sigma d.j =
      N * (d.cG.cap.OmTopCoef / d.S.sigma d.j) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    have hq : Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle / floor ≤
        (d.cG.cap.OmTopCoef / d.S.sigma d.j) ^ 2 := by
      have h1 : Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle / floor ≤
          Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle / (c₁ * X) :=
        div_le_div_of_nonneg_left hsin0.le (mul_pos hc₁pos hX0) hfloor_ge
      have h2 : Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle / (c₁ * X) =
          1 / c₁ * (1 / d.S.sigma d.j ^ 2) := by grind
      have h3 : 1 / c₁ ≤ d.cG.cap.OmTopCoef ^ 2 := by
        rw [div_le_iff₀ hc₁pos]; linarith only [OmTopCoef_room]
      have h4 : 1 / c₁ * (1 / d.S.sigma d.j ^ 2) ≤
          d.cG.cap.OmTopCoef ^ 2 * (1 / d.S.sigma d.j ^ 2) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      calc Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle / floor
          ≤ 1 / c₁ * (1 / d.S.sigma d.j ^ 2) := h1.trans_eq h2
        _ ≤ d.cG.cap.OmTopCoef ^ 2 * (1 / d.S.sigma d.j ^ 2) := h4
        _ = (d.cG.cap.OmTopCoef / d.S.sigma d.j) ^ 2 := by rw [div_pow]; ring
    calc Real.sqrt (Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle / floor)
        ≤ Real.sqrt ((d.cG.cap.OmTopCoef / d.S.sigma d.j) ^ 2) := Real.sqrt_le_sqrt hq
      _ = d.cG.cap.OmTopCoef / d.S.sigma d.j := Real.sqrt_sq (div_nonneg hΩcoef hσ.le)
  have hcapineq : Real.sqrt ((Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
      Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle /
        (floor / (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j))) *
      |(Readout.stageSetup d.pd d.j).x0.Theta (Fin.last d.j)| ≤
      d.cG.cap.OmTopCoef * (Readout.inputs d.pd d.j).Nlay *
        (|(Readout.inputs d.pd d.j).seed| * Real.exp (d.cG.cap.ThetaTopCoef *
          (Readout.inputs d.pd d.j).Gam * (Readout.inputs d.pd d.j).horizon)) / d.S.sigma d.j := by
    rw [hΘ]
    have hT : 0 ≤ |(Readout.inputs d.pd d.j).seed| := abs_nonneg _
    have hK : 0 ≤ d.cG.cap.OmTopCoef * (Readout.inputs d.pd d.j).Nlay / d.S.sigma d.j := by
      rw [← hNlay]; positivity
    calc Real.sqrt _ * |(Readout.inputs d.pd d.j).seed|
        ≤ (d.cG.cap.OmTopCoef * (Readout.inputs d.pd d.j).Nlay / d.S.sigma d.j) *
            (|(Readout.inputs d.pd d.j).seed| * 1) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hsqrt hT
      _ ≤ (d.cG.cap.OmTopCoef * (Readout.inputs d.pd d.j).Nlay / d.S.sigma d.j) *
            (|(Readout.inputs d.pd d.j).seed| * Real.exp (d.cG.cap.ThetaTopCoef *
              (Readout.inputs d.pd d.j).Gam * (Readout.inputs d.pd d.j).horizon)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hT) hK
      _ = _ := by ring
  rw [hn] at htop haLo hNs hfloorN hΩ hcapineq ⊢
  exact PlantingSlope.abs_Omega_top_le_of_floor d.P.eta _ _ _ _ htop haLo hNs hfloorN hΩ hcapineq

section PsiFine

open GrowthRates

/-- Under the planting standing `2 Cvth s_m ≤ εs s*` for `2 ≤ m ≤ j + 1`. -/
private theorem cone_sTilt_le {d : LeafData} (hst : PreStanding d) {m : ℕ} (h2 : 2 ≤ m)
    (hm : m ≤ d.j + 1) :
    2 * d.W.Cvth * d.S.sTilt d.P d.N1 d.k m ≤ d.epsS * d.P.sStar :=
  ((hst.hschedF (d.j + 1) (clockLaw_of_standing hst)).2.2.1.1 m h2 hm).2.2.2.2.2.1

/-- Under the planting standing `(Cphi + 2 Cvth) ϖ ≤ εs s*`. -/
private theorem cone_varpi_le {d : LeafData} (hst : PreStanding d) :
    (d.W.Cphi + 2 * d.W.Cvth) * (Frozen.ofStage d.cG.cap d.pd d.j).varpi ≤ d.epsS * d.P.sStar := by
  rw [GrowthFactsBRatesOfLetters.frozen_varpi_eq hst]
  exact ((hst.hschedF (d.j + 1) (clockLaw_of_standing hst)).2.2.1.1 (d.j + 1)
    (by have := hst.one_le; omega) le_rfl).2.2.2.2.2.2

/-- With constants from the letters, the drift rate of `ψ` times the horizon is at most
`336 CW CS εs² s*²`. -/
theorem psiRateFine_horizon_le {d : LeafData} (hst : PreStanding d) (hPW : d.P.Compatible d.W)
    (hcG : GrowthFactsBRatesOfLetters.IsOfLetters d) :
    0 ≤ psiRateFine d.cG d.pd d.j * (Readout.inputs d.pd d.j).horizon ∧
    psiRateFine d.cG d.pd d.j * (Readout.inputs d.pd d.j).horizon ≤
      336 * d.W.CW * d.W.CS * (d.epsS ^ 2 * d.P.sStar ^ 2) := by
  have hεs := hst.hεs
  have hεh := GrowthFactsBRatesOfLetters.epsS_le_half hst
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hj := hst.one_le
  have hW := hst.hW
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCv := hW.Cvth_gt
  have hCS : 0 < d.W.CS := lt_trans one_pos hW.CS_gt
  have hζ : (0 : ℝ) < 2 := by norm_num
  have hs0 := hst.hP.sStar_pos
  have hCphi : 0 ≤ d.W.Cphi := by
    have := hPW.Cphi_gt; have := hst.hP.cLam_pos; have := hst.hP.one_le_H2; nlinarith
  have hσ : 0 < d.S.sigma (d.j - 1) :=
    lt_of_lt_of_le one_pos (GrowthFactsBRatesOfLetters.one_le_sigma hst (by omega))
  have hom := GrowthFactsBRatesOfLetters.omOldAbs_eq hW hcG
  have hv := GrowthFactsBRatesOfLetters.vthOldHiA_eq hcG
  have hpA := GrowthFactsBRatesOfLetters.phiPrevA_eq hcG
  have hlen := GrowthFactsBRatesOfLetters.lenHiC_eq hcG
  have hvp0 := GrowthFactsBRatesOfLetters.frozen_varpi_nonneg hst
  have hth : d.pd.th.z2Lo = 1 / 8 := rfl
  have hϖ :
      d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi ≤ 2 * (d.epsS * d.P.sStar) := by
    rw [hpA]; have := cone_varpi_le hst; nlinarith
  have hT : ∀ kk : Fin (d.j + 1), kk.val + 2 ≤ d.j →
      0 ≤ oldTiltSum d.cG d.pd d.j kk ∧
        oldTiltSum d.cG d.pd d.j kk ≤ 3 / 2 * (d.epsS * d.P.sStar) := by
    intro kk hk
    have hv0 : 0 ≤ d.cG.box.vthOldHiA := by rw [hv]; linarith
    refine ⟨oldTiltSum_nonneg _ _ _ _ hv0 (fun l hl ↦ by
      rw [GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt]; exact GrowthPlanting.sTilt_pos hst
          l.val (by omega)), ?_⟩
    have h1 := GrowthFactsBRatesOfLetters.oldTiltSum_le hst hv0 kk hk
    rw [hv] at h1
    have h2 := cone_sTilt_le hst (m := kk.val + 2) (by omega) (by omega)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + d.epsS by linarith)
    have e : 2 * d.W.Cvth * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (kk.val + 2)) =
        (1 + d.epsS) * (2 * d.W.Cvth * d.S.sTilt d.P d.N1 d.k (kk.val + 2)) := by ring
    rw [e] at h1
    have hεP : 0 ≤ d.epsS * d.P.sStar := by positivity
    nlinarith [h1, h3]
  have hsum : (∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then
      1 * (omOldAbs d.cG * Readout.sigma d.pd kk.val) *
        (d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
          oldTiltSum d.cG d.pd d.j kk) *
        oldTiltSum d.cG d.pd d.j kk else 0) ≤
      2 * d.W.CW * ((7 / 2) * (d.epsS * d.P.sStar)) * ((3 / 2) * (d.epsS * d.P.sStar)) *
        ∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then Readout.sigma d.pd kk.val else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun kk _ ↦ ?_
    by_cases hk : kk.val + 2 ≤ d.j
    · have hlt : kk < prevIdx d.j := by simp [Fin.lt_def, prevIdx]; omega
      rw [ite_eq_left hlt, ite_eq_left hlt, one_mul, hom]
      have hσk : 0 ≤ Readout.sigma d.pd kk.val := by
        rw [GrowthFactsBRatesOfLetters.sigma_eq]; exact zero_le_one.trans
            (GrowthFactsBRatesOfLetters.one_le_sigma hst (q := kk.val + 1) (by omega))
      obtain ⟨hT0, hT1⟩ := hT kk hk
      have hE : d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
          oldTiltSum d.cG d.pd d.j kk ≤ (7 / 2) * (d.epsS * d.P.sStar) := by linarith
      have hE0 : 0 ≤ d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi := by
        rw [hpA]; positivity
      have := mul_le_mul hE hT1 hT0 (by positivity)
      have h2CW : (0 : ℝ) ≤ 2 * d.W.CW := by positivity
      have := mul_le_mul_of_nonneg_left this (mul_nonneg h2CW hσk)
      nlinarith [this]
    · have hn : ¬ kk < prevIdx d.j := by simp [Fin.lt_def, prevIdx]; omega
      rw [ite_eq_right hn, ite_eq_right hn]; simp
  have hSig := GrowthFactsBRatesOfLetters.sum_old_sigma_le hst
  have hrate0 : 0 ≤ psiRateFine d.cG d.pd d.j := by
    unfold psiRateFine
    rw [hth, hlen]
    refine div_nonneg (mul_nonneg (Finset.sum_nonneg fun kk _ ↦ ?_) hζ.le) (by norm_num)
    split_ifs with hk
    · have hk' : kk.val + 2 ≤ d.j := by simp [Fin.lt_def, prevIdx] at hk; omega
      obtain ⟨hT0, -⟩ := hT kk hk'
      have hσk : 0 ≤ Readout.sigma d.pd kk.val := by
        rw [GrowthFactsBRatesOfLetters.sigma_eq]; exact zero_le_one.trans
            (GrowthFactsBRatesOfLetters.one_le_sigma hst (q := kk.val + 1) (by omega))
      rw [hom, one_mul]
      have hE0 : 0 ≤ d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi := by
        rw [hpA]; positivity
      positivity
    · exact le_rfl
  rw [inputs_horizon_eq hst]
  refine ⟨mul_nonneg hrate0 (by positivity), ?_⟩
  unfold psiRateFine
  rw [hth, hlen]
  have hX :
      0 ≤ 2 * d.W.CW * ((7 / 2) * (d.epsS * d.P.sStar)) * ((3 / 2) * (d.epsS * d.P.sStar)) := by
    positivity
  calc (∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then
        1 * (omOldAbs d.cG * Readout.sigma d.pd kk.val) *
          (d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
            oldTiltSum d.cG d.pd d.j kk) *
          oldTiltSum d.cG d.pd d.j kk else 0) * 2 / (1 / 8) *
          (d.W.CS / d.S.sigma (d.j - 1))
      ≤ (2 * d.W.CW * ((7 / 2) * (d.epsS * d.P.sStar)) * ((3 / 2) * (d.epsS * d.P.sStar)) *
          (d.S.sigma (d.j - 1) / (1 - d.epsS))) * 2 / (1 / 8) *
          (d.W.CS / d.S.sigma (d.j - 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_div_iff_of_pos_right (by norm_num)]
        exact mul_le_mul_of_nonneg_right (hsum.trans (mul_le_mul_of_nonneg_left hSig hX)) hζ.le
    _ = 168 * d.W.CW * d.W.CS * (d.epsS ^ 2 * d.P.sStar ^ 2) * (1 / (1 - d.epsS)) := by grind
    _ ≤ 168 * d.W.CW * d.W.CS * (d.epsS ^ 2 * d.P.sStar ^ 2) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ h1ε]; linarith
    _ = 336 * d.W.CW * d.W.CS * (d.epsS ^ 2 * d.P.sStar ^ 2) := by ring

/-- The planted `psi` plus or minus the fine drift lies within relative `psiTolR` of `sOne`. -/
theorem psi_drift_fine_of_pre {d : LeafData} (hst : PreStanding d) (hPW : d.P.Compatible d.W)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (hcG : GrowthFactsBRatesOfLetters.IsOfLetters d)
    (psiG_room : d.C.psiTol + 336 * d.W.CW * d.W.CS * d.epsS ^ 2 ≤ d.cG.box.psiTolR) :
    (1 - d.cG.box.psiTolR) * sOne (Frozen.ofStage d.cG.cap d.pd d.j) +
        psiRateFine d.cG d.pd d.j *
          ((Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin) ≤
      (Readout.stageSetup d.pd d.j).x0.psi ∧
    (Readout.stageSetup d.pd d.j).x0.psi +
        psiRateFine d.cG d.pd d.j *
          ((Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin) ≤
      (1 + d.cG.box.psiTolR) * sOne (Frozen.ofStage d.cG.cap d.pd d.j) := by
  rw [sOne_eq, GrowthFactsBRatesOfLetters.thor_sub_tin]
  obtain ⟨h1, h2⟩ := psi_window_of_pre hst hidx
  obtain ⟨-, hr⟩ := psiRateFine_horizon_le hst hPW hcG
  have hs0 := hst.hP.sStar_pos
  have hs1 := hst.hP.sStar_lt_one
  have hK : 0 ≤ 336 * d.W.CW * d.W.CS * d.epsS ^ 2 := by
    have hCW : 0 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
    have := hst.hW.CS_gt; positivity
  have hsq : d.P.sStar ^ 2 ≤ d.P.sStar := by nlinarith
  constructor <;>
    nlinarith [mul_le_mul_of_nonneg_left hsq hK, mul_le_mul_of_nonneg_right psiG_room hs0.le]

end PsiFine

section AtRecords

/-- With constants from the letters, `OmTopCoef² ((1 - aPrevR) - (π/2) εs (3 + 2 aOldR)) ≥ 1`. -/
theorem OmTopCoef_room_ofLetters {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hcG : GrowthFactsBRatesOfLetters.IsOfLetters d) :
    1 ≤ d.cG.cap.OmTopCoef ^ 2 *
      ((1 - d.cG.box.aPrevR) - Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) := by
  rw [GrowthFactsBRatesOfLetters.OmTopCoef_eq hcG, GrowthFactsBRatesOfLetters.aPrevR_eq hcG,
    GrowthFactsBRatesOfLetters.aOldR_eq hcG]
  have h := hst.hsmall.omTop_room
  have hεs := hst.hεs
  have hπ : Real.pi / 2 ≤ 2 := by have := Real.pi_le_four; linarith
  have hk : 0 ≤ d.L.kAmpHold * d.epsS := by have := hL.kAmpHold_pos; positivity
  have hb : 0 ≤ d.epsS * (3 + 2 * (d.L.kAmpHold * d.epsS)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hπ hb]

/-- With constants from the letters, `OmTopCoef ≥ 0`. -/
theorem OmTopCoef_nonneg_ofLetters {d : LeafData} (hcG : GrowthFactsBRatesOfLetters.IsOfLetters d) :
    0 ≤ d.cG.cap.OmTopCoef := by rw [GrowthFactsBRatesOfLetters.OmTopCoef_eq hcG]; norm_num
/-- With constants from the letters, `ThetaTopCoef ≥ 0`. -/
theorem ThetaTopCoef_nonneg_ofLetters {d : LeafData} (hst : PreStanding d)
    (hcG : GrowthFactsBRatesOfLetters.IsOfLetters d) : 0 ≤ d.cG.cap.ThetaTopCoef := by
  rw [GrowthFactsBRatesOfLetters.ThetaTopCoef_eq hcG]
  have := hst.hW.zetaLo_pos; have := hst.hW.Cvth_gt; positivity

/-- With constants from the letters, `psiTol ≤ psiTolR`. -/
theorem psiTol_le_ofLetters {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hcG : GrowthFactsBRatesOfLetters.IsOfLetters d) : d.C.psiTol ≤ d.cG.box.psiTolR := by
  rw [GrowthFactsBRatesOfLetters.psiTolR_eq hcG, hst.hCdef]
  change d.L.kPsi * d.epsS ≤ (d.L.kPsi + d.L.kPsiG * d.epsS) * d.epsS
  have hG := hL.kPsiG_pos; have hε := hst.hεs
  have : 0 ≤ d.L.kPsiG * d.epsS * d.epsS := by positivity
  nlinarith [this]

/-- With constants from the letters, `psiTol + 336 CW CS εs² ≤ psiTolR`. -/
theorem psiG_room_ofLetters {d : LeafData} (hst : PreStanding d) (hdom : d.L.Dominates d.W d.P)
    (hcG : GrowthFactsBRatesOfLetters.IsOfLetters d) :
    d.C.psiTol + 336 * d.W.CW * d.W.CS * d.epsS ^ 2 ≤ d.cG.box.psiTolR := by
  rw [GrowthFactsBRatesOfLetters.psiTolR_eq hcG, hst.hCdef]
  change d.L.kPsi * d.epsS + 336 * d.W.CW * d.W.CS * d.epsS ^ 2 ≤
    (d.L.kPsi + d.L.kPsiG * d.epsS) * d.epsS
  have h := hdom.kPsiG_dom2
  have hε2 : 0 ≤ d.epsS ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h hε2]

/-- With constants from the letters, `normCapCoef = CK e^{normCapG}`. -/
private theorem normCapCoef_eq {d : LeafData} (hcG : GrowthFactsBRatesOfLetters.IsOfLetters d) :
    d.cG.cap.normCapCoef = d.W.CK * Real.exp (BoxesGeneric.normCapG d.W) := by
  rw [GrowthFactsBRatesOfLetters.cap_eq hcG]; rfl

/-- With constants from the letters, `εs ≤ normCapCoef`. -/
theorem normCapCoef_room_ofLetters {d : LeafData} (hst : PreStanding d)
    (hcG : GrowthFactsBRatesOfLetters.IsOfLetters d) : d.epsS ≤ d.cG.cap.normCapCoef := by
  rw [normCapCoef_eq hcG]
  have hεh := GrowthFactsBRatesOfLetters.epsS_le_half hst
  have hW := hst.hW
  have hζp := hW.zetaLo_pos; have hζ1 := hW.zetaLo_lt_one; have hζH := hW.zetaHi_gt
  have hCW : 0 < d.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCS : 0 < d.W.CS := lt_trans one_pos hW.CS_gt
  have hCK : 3 ≤ d.W.CK := by
    unfold StageWindows.CK
    rw [le_div_iff₀ (by positivity)]
    have : d.W.zetaLo ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hexp : 1 ≤ Real.exp (BoxesGeneric.normCapG d.W) := by
    rw [Real.one_le_exp_iff]; unfold BoxesGeneric.normCapG; positivity
  nlinarith

end AtRecords

end GrowthPlantingReads
end StageAux
end Skeleton
end AffineCore
