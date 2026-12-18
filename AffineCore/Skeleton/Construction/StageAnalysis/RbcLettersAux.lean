/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict

public import AffineCore.Skeleton.Leaves.RecoverBSlots
import AffineCore.Skeleton.Framework.StageAux.ChartBudgetsOfStanding
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRatesOfLetters
import AffineCore.Skeleton.Proofs.Leaves.SteerOlderLayersUpper
import AffineCore.Skeleton.Proofs.Leaves.GrowthOlderLayersUpper
import AffineCore.Skeleton.Framework.StageAux.InitBSFactsBOfStanding.TiltsAndDrifts
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.OldTerms.Windows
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
# The letter conditions for confining the blend

We prove `rbl_rbcLetters`, the leaf `Leaves.RbcLettersRec`. During the blend of stage `j + 1` the
stage state must stay in the compact set `confine` of `BoxesGeneric`, whose edges are letters:
`|Θ_i| ≤ thetaMax` for the older layers, the tilts below `π / 2`, the covector lengths in
`[lenLo, lenHi] = [1/2, 2]` and the vertical components above `z2Lo = 1/4`. The leaf asks that the
blend's carried tolerances and drift bounds fit inside these edges, for every datum in standing.

The proof reads the constants of the standing datum off their `ofLetters` definitions
(`rbl_conf_eq`, `rbl_carried_eq` and the `_eq` lemmas), bounds the amplitude caps through the size
of `N_i^(7/8)` (`rbl_theta_item`), the drift of `log ‖ζ_i‖` over the horizon (`rbl_E_le`,
`36 C_W C_ϑ C_S εs`), and the tilt bounds, and then closes each clause from `SmallEnough`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Construction
namespace StageAnalysis
namespace RbcLettersAux

open AffineCore.Leaves AffineCore.StageAnalysis Protocol Skeleton Skeleton.StageAux
  Skeleton.StageAux.BoxesGeneric

/-- In standing, the confinement constants of the blend are `ConfineConsts.ofLetters W`. -/
private theorem rbl_conf_eq {d : LeafData} (hst : GenStanding d) :
    d.cB.conf = ConfineConsts.ofLetters d.W := by
  rw [hst.hcBeq]; rfl

/-- In standing, the carried constants of the blend are `CarriedConsts.ofLetters`. -/
private theorem rbl_carried_eq {d : LeafData} (hst : GenStanding d) :
    d.cB.carried = CarriedConsts.ofLetters d.W d.L d.eps d.epsS := by
  rw [hst.hcBeq]; rfl

/-- In standing, the lower covector length edge of `confine` is `1/2`. -/
private theorem rbl_lenLo_eq {d : LeafData} (hst : GenStanding d) : d.cB.conf.lenLo = 1 / 2 := by
  rw [rbl_conf_eq hst]; rfl

/-- In standing, the upper covector length edge of `confine` is `2`. -/
private theorem rbl_lenHi_eq {d : LeafData} (hst : GenStanding d) : d.cB.conf.lenHi = 2 := by
  rw [rbl_conf_eq hst]; rfl

/-- In standing, the lower edge of the vertical covector component in `confine` is `1/4`. -/
private theorem rbl_z2Lo_eq {d : LeafData} (hst : GenStanding d) : d.cB.conf.z2Lo = 1 / 4 := by
  rw [rbl_conf_eq hst]; rfl

/-- In standing, the amplitude cap of the older layers in `confine` is `2 e^(G_hi)`. -/
private theorem rbl_thetaMax_eq {d : LeafData} (hst : GenStanding d) :
    d.cB.conf.thetaMax = 2 * Real.exp d.W.Ghi := by
  rw [rbl_conf_eq hst]; rfl

/-- In standing, the carried tolerance of the previous layer's amplitude is twice
`blendAPrevTol`. -/
private theorem rbl_aPrevTolA_eq {d : LeafData} (hst : GenStanding d) :
    d.cB.carried.aPrevTolA = 2 * blendAPrevTol d.W d.L d.epsS := by
  rw [rbl_carried_eq hst]; rfl

/-- In standing, the carried tolerance of the older amplitudes is `2 ε`. -/
private theorem rbl_aOldTolA_eq {d : LeafData} (hst : GenStanding d) :
    d.cB.carried.aOldTolA = 2 * d.eps := by
  rw [rbl_carried_eq hst]; rfl

/-- In standing, the drift allowance of the top covector length in the blend is twice the inner
drift letter times `εs`. -/
private theorem rbl_rhoTopDriftA_eq {d : LeafData} (hst : GenStanding d) :
    d.cB.rhoTopDriftA = 2 * (d.L.blendInnerDrift d.W * d.epsS) := by
  rw [hst.hcBeq]; rfl

/-- In standing, `ε ≤ 1/4` and `εs ≤ 1/2`. -/
private theorem rbl_eps_le {d : LeafData} (hst : GenStanding d) : d.eps ≤ 1 / 4 ∧ d.epsS ≤ 1 / 2 :=
  ⟨hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _)), hst.hsmall.epss_le_half⟩

/-- In standing, `4 εs` is below the lower length edge `1/2`. -/
private theorem rbl_V_lenLo_ge {d : LeafData} (hst : GenStanding d) :
    4 * d.epsS ≤ d.cB.conf.lenLo := by
  rw [rbl_lenLo_eq hst]
  have := hst.hsmall.eps_28th
  linarith

/-- In standing, `c_Σ ≤ e^(G_hi)`. -/
private theorem rbl_cSig_le {d : LeafData} (hst : GenStanding d) : d.W.cSig ≤ Real.exp d.W.Ghi := by
  have hW := hst.hW
  unfold StageWindows.cSig
  refine Real.exp_le_exp.2 ?_
  have h1 := hW.Glo_lt
  have h2 := Skeleton.StageAux.I0_le_one
  have h3 := hW.vbar_gt
  have h4 := hW.Ghi_gt
  linarith

/-- In standing, `2 εs C_Σ ≤ e^(G_hi)`. -/
private theorem rbl_CSig_le {d : LeafData} (hst : GenStanding d) :
    2 * d.epsS * d.W.CSig ≤ Real.exp d.W.Ghi := by
  have hεs := hst.hεs
  have ht := hst.hsmall.tail_clock
  have hc := rbl_cSig_le hst
  have hk : 0 ≤ d.L.kAmpHold * d.epsS := (mul_pos hst.hL.kAmpHold_pos hεs).le
  have hCS : 0 ≤ d.W.CSig := by
    unfold StageWindows.CSig
    have := hst.hW.zetaHi_gt
    positivity
  have h1 : 2 * d.epsS * d.W.CSig ≤ 2 * (1 + d.L.kAmpHold * d.epsS) * d.epsS * d.W.CSig := by
    have h0 : 0 ≤ d.L.kAmpHold * d.epsS * (d.epsS * d.W.CSig) := mul_nonneg hk (by positivity)
    nlinarith
  linarith

/-- `(7/8)² y² / 4 ≤ exp (7 y / 8)` for `y ≥ 0`. -/
private theorem rbl_exp_seven_eighths_ge {y : ℝ} (hy : 0 ≤ y) :
    49 / 256 * y ^ 2 ≤ Real.exp (7 / 8 * y) := by
  have h := Real.add_one_le_exp (7 / 16 * y)
  have h0 : 0 ≤ 7 / 16 * y + 1 := by positivity
  have h2 : (7 / 16 * y + 1) ^ 2 ≤ Real.exp (7 / 16 * y) ^ 2 :=
    pow_le_pow_left₀ h0 h 2
  rw [← Real.exp_natCast_mul] at h2
  have e : ((2 : ℕ) : ℝ) * (7 / 16 * y) = 7 / 8 * y := by push_cast; ring
  rw [e] at h2
  nlinarith

/-- If `εs log N ≥ 1` then `N^(7/8) ≥ 49 / (256 εs²)`, so a large frequency beats any power of
`1 / εs` that the amplitude caps need. -/
private theorem rbl_carrier_large {N εs : ℝ} (hN : 1 < N) (hεs : 0 < εs)
    (hlog : 1 ≤ εs * Real.log N) :
    49 / 256 / εs ^ 2 ≤ N ^ ((7 : ℝ) / 8) := by
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hy : 1 / εs ≤ Real.log N := by rw [div_le_iff₀ hεs]; linarith
  have hy0 : 0 ≤ 1 / εs := by positivity
  have h1 := rbl_exp_seven_eighths_ge hy0
  have h2 : Real.exp (7 / 8 * (1 / εs)) ≤ N ^ ((7 : ℝ) / 8) := by
    rw [Real.rpow_def_of_pos hN0, Real.exp_le_exp]
    have : 7 / 8 * (1 / εs) ≤ 7 / 8 * Real.log N := by nlinarith
    linarith [mul_comm (Real.log N) ((7 : ℝ) / 8)]
  have e : 49 / 256 * (1 / εs) ^ 2 = 49 / 256 / εs ^ 2 := by ring
  linarith [h1, h2, e.symm.le, e.le]

/-- Arithmetic core of `rbl_theta_item`: from `σ² ≤ C_S N_b`, `2 εs C_S ≤ E`, `4 εs ≤ ζ` and
`N78 ≥ 49 / (256 εs²)`, the cap `(1 + tol) σ² / (N78 N_b ζ)` is at most `2 E` for `tol ≤ 2`. -/
private theorem rbl_theta_core {σsq CS E εs ζ Nb N78 tol : ℝ} (hεs : 0 < εs) (hE : 0 < E)
    (hNb : 0 < Nb) (hσ0 : 0 ≤ σsq) (hσ : σsq ≤ CS * Nb) (hCS : 2 * εs * CS ≤ E) (hζ : 4 * εs ≤ ζ)
    (hN : 49 / 256 / εs ^ 2 ≤ N78) (htol : tol ≤ 2) :
    (1 + tol) * σsq / (N78 * Nb * ζ) ≤ 2 * E := by
  have hζ0 : 0 < ζ := lt_of_lt_of_le (by positivity) hζ
  have hN0 : 0 < N78 := lt_of_lt_of_le (by positivity) hN
  have hden : 0 < N78 * Nb * ζ := by positivity
  rw [div_le_iff₀ hden]
  have h1 : (1 + tol) * σsq ≤ 3 * (CS * Nb) := by nlinarith
  have h2 : εs * (3 * (CS * Nb)) ≤ 3 / 2 * E * Nb := by nlinarith
  have h3 : 2 * E * (49 / 256 / εs ^ 2 * Nb * (4 * εs)) ≤ 2 * E * (N78 * Nb * ζ) := by
    have : 49 / 256 / εs ^ 2 * Nb * (4 * εs) ≤ N78 * Nb * ζ :=
      mul_le_mul (mul_le_mul_of_nonneg_right hN hNb.le) hζ (by positivity) (by positivity)
    nlinarith
  have h4 : 2 * E * (49 / 256 / εs ^ 2 * Nb * (4 * εs)) = (49 / 32) * (E * Nb) / εs := by grind
  have h5 : (1 + tol) * σsq ≤ 3 / 2 * E * Nb / εs := by
    rw [le_div_iff₀ hεs]; nlinarith
  have h6 : 3 / 2 * E * Nb / εs ≤ (49 / 32) * (E * Nb) / εs := by
    rw [div_le_div_iff_of_pos_right hεs]; nlinarith
  linarith

section Sched
open GrowthPlanting GrowthRates BoxesGrowth

/-- `C_φ ≥ 0` for valid windows. -/
private theorem rbl_Cphi_nonneg {d : LeafData} (hst : GenStanding d) : 0 ≤ d.W.Cphi := by
  have h1 := hst.hPW.Cphi_gt
  have h2 := hst.hP.cLam_pos
  have h3 := hst.hP.one_le_H2
  nlinarith

end Sched

/-- Amplitude cap for an older layer `i ≤ j`: `(1 + tol) σ_{i-1}² / (N_i lenLo)` is at most
`thetaMax` for any tolerance `tol ≤ 2`. -/
private theorem rbl_theta_item {d : LeafData} (hst : GenStanding d) {i : ℕ} (hi1 : 1 ≤ i)
    (hij : i ≤ d.j) {tol : ℝ} (htol : tol ≤ 2) :
    (1 + tol) * sigAt d.pd (i - 1) ^ 2 / (N d.P d.N1 i * d.cB.conf.lenLo) ≤ d.cB.conf.thetaMax := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hεs := hst.hεs
  have hcl := RecoverGTop.clockLaw_of d hst hst.hCdef
  rw [Nat.add_sub_cancel] at hcl
  obtain ⟨_, -, hσhi⟩ := hcl.2 (i' + 1) hi1 hij
  have hS15 := hst.sched_S15_succ
  have hN1 : 1 < N d.P d.N1 (i' + 1) := sched_S15.one_lt_N hS15 hi1 (by omega)
  have hN0 : 0 < N d.P d.N1 (i' + 1) := lt_trans zero_lt_one hN1
  have hlog := sched_S15.one_le_eps_log hS15 hi1 (by omega : i' + 1 ≤ d.j + 1)
  have hσeq : sigAt d.pd (i' + 1 - 1) = d.S.sigma (i' + 1) := by rfl
  have hsplit : N d.P d.N1 (i' + 1) =
      N d.P d.N1 (i' + 1) ^ ((7 : ℝ) / 8) * N d.P d.N1 (i' + 1) ^ beta := by
    rw [← Real.rpow_add hN0]; norm_num [beta]
  rw [hσeq, rbl_thetaMax_eq hst, hsplit]
  exact rbl_theta_core hεs (Real.exp_pos _) (Real.rpow_pos_of_pos hN0 _) (sq_nonneg _) hσhi
    (rbl_CSig_le hst) (rbl_V_lenLo_ge hst) (rbl_carrier_large hN1 hεs hlog) htol

/-- In standing, the blend tolerance `blendAPrevTol` is at most one. -/
private theorem rbl_blendAPrevTol_le_one {d : LeafData} (hst : GenStanding d) :
    blendAPrevTol d.W d.L d.epsS ≤ 1 := by
  have hεs := hst.hεs
  have hdom := hst.hDom.kEpsA_dom2
  have h1 := hst.hsmall.epsA_one
  have hkA := hst.hL.kARate_pos
  have hCS := hst.hW.CS_gt
  unfold blendAPrevTol growthAPrevTol
  have hCT : d.W.CT = 2 * d.W.CS := rfl
  rw [hCT] at hdom ⊢
  have h2 : d.L.kClock + 4 * d.L.kRhoIncr + d.L.kARate * (2 * d.W.CS) ≤ d.L.kEpsA := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 hεs.le
  nlinarith

/-- First clause of the leaf: the amplitude cap of the previous layer, with its carried tolerance,
fits under `thetaMax`. -/
private theorem rbl_thetaPrev {d : LeafData} {j : ℕ} (hj : d.j = j + 1) (hst : GenStanding d) :
    (1 + d.cB.carried.aPrevTolA) * sigAt d.pd j ^ 2 /
        ((setupAt d.pd (j + 1)).P.Nlay (prevIdx (j + 1)) * d.cB.conf.lenLo) ≤
      d.cB.conf.thetaMax := by
  have hN : (setupAt d.pd (j + 1)).P.Nlay (prevIdx (j + 1)) = N d.P d.N1 (j + 1) :=
    ReadoutDict.stageOut_P_Nlay_eq' d.W d.P d.N1 d.k (j + 1) j (by omega)
  rw [hN]
  have h := rbl_theta_item hst (i := j + 1) (by omega) (by omega) (tol := d.cB.carried.aPrevTolA)
    (by rw [rbl_aPrevTolA_eq hst]; linarith [rbl_blendAPrevTol_le_one hst])
  rwa [Nat.add_sub_cancel] at h

/-- Second clause of the leaf: the amplitude caps of the older layers fit under `thetaMax`. -/
private theorem rbl_thetaOld {d : LeafData} {j : ℕ} (hj : d.j = j + 1) (hst : GenStanding d) :
    ∀ i : Fin j, (1 + d.cB.carried.aOldTolA) * sigAt d.pd i ^ 2 /
        ((setupAt d.pd (j + 1)).P.Nlay ⟨i.val, by omega⟩ * d.cB.conf.lenLo) ≤
      d.cB.conf.thetaMax := by
  intro i
  have hN : (setupAt d.pd (j + 1)).P.Nlay ⟨i.val, by omega⟩ = N d.P d.N1 (i.val + 1) :=
    ReadoutDict.stageOut_P_Nlay_eq' d.W d.P d.N1 d.k (j + 1) i.val (by omega)
  rw [hN]
  have h := rbl_theta_item hst (i := i.val + 1) (by omega) (by omega) (tol := d.cB.carried.aOldTolA)
    (by rw [rbl_aOldTolA_eq hst]; linarith [(rbl_eps_le hst).1, hst.hε])
  rwa [Nat.add_sub_cancel] at h

section Stretch
open GrowthRates GrowthPlanting

/-- The growth drift rate of `log ‖ζ_i‖` for the layers below the newest is at most
`100/9 C_W C_ϑ εs σ_{j-1}`. -/
private theorem rbl_rhoRateAt_le {d : LeafData} (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i ≤ prevIdx d.j) :
    rhoRateAt d.cG d.pd d.j i ≤ 100 / 9 * d.W.CW * d.W.Cvth * d.epsS * d.S.sigma (d.j - 1) := by
  have hpre : PreStanding d := PreStanding.of hst
  have hεs := hst.hεs
  have hε4 := Leaves.SteerOlderLayersUpperStatement.v9t_sched_epss_le _ hst
  have hj := hst.one_le
  have hCW : 0 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hst.hW.Cvth_gt
  have hσ : 0 < d.S.sigma (d.j - 1) :=
    lt_of_lt_of_le one_pos (GrowthFactsBRatesOfLetters.one_le_sigma hpre (by omega))
  have h := GrowthFactsBRatesOfLetters.rhoRateAt_mul_sq_le hpre
    (Leaves.GrowthOlderLayersUpperStatement.v9t_omOldAbs_eq _ hst)
    (Leaves.GrowthOlderLayersUpperStatement.v9t_vthOldHiA_eq _ hst) i hi
  have h1ε2 : 0 < (1 - d.epsS) ^ 2 := pow_pos (by linarith) 2
  have hslack : 9 * (1 + d.epsS) ^ 2 ≤ 25 * (1 - d.epsS) ^ 2 := by nlinarith
  refine ((le_div_iff₀ h1ε2).2 h).trans ?_
  rw [div_le_iff₀ h1ε2]
  have h0 : 0 ≤ 4 / 9 * d.W.CW * d.W.Cvth * d.epsS * d.S.sigma (d.j - 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hslack h0]

/-- Over the horizon the growth drift of `log ‖ζ_i‖` is at most `100/9 C_W C_ϑ C_S εs`. -/
private theorem rbl_rhoRateAt_horizon_le {d : LeafData} (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i ≤ prevIdx d.j) :
    rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon ≤
      100 / 9 * d.W.CW * d.W.Cvth * d.W.CS * d.epsS := by
  have hpre : PreStanding d := PreStanding.of hst
  have hσ : 0 < d.S.sigma (d.j - 1) :=
    lt_of_lt_of_le one_pos (GrowthFactsBRatesOfLetters.one_le_sigma hpre
      (by have := hst.one_le; omega))
  have hCS : 0 < d.W.CS := lt_trans one_pos hst.hW.CS_gt
  rw [Leaves.SteerOlderLayersUpperStatement.stC_horizon_eq _ hst]
  have h := mul_le_mul_of_nonneg_right (rbl_rhoRateAt_le hst i hi)
    (show 0 ≤ d.W.CS / d.S.sigma (d.j - 1) by positivity)
  refine h.trans (le_of_eq ?_)
  field_simp

/-- In standing, `σ_{j-1} ≤ Γ_{j+1}`. -/
private theorem rbl_sigma_le_Gam {d : LeafData} (hst : GenStanding d) (hj : 2 ≤ d.j + 1) :
    d.S.sigma (d.j - 1) ≤ d.S.Gam d.P d.N1 d.k (d.j + 1) := by
  have hpre : PreStanding d := PreStanding.of hst
  have hεs := hst.hεs
  have hε4 := Leaves.SteerOlderLayersUpperStatement.v9t_sched_epss_le _ hst
  have h9 := GrowthFactsBRatesOfLetters.sTilt_sigma_le_Gam hpre (m := d.j + 1) hj le_rfl
  rw [Nat.add_sub_cancel] at h9
  have hS5 := (hst.hschedF (d.j + 1) (RecoverGTop.clockLaw_of d hst hst.hCdef)).2.2.2.2.1
  have hL := SchedS5.one_le_eps_L hS5 (l := d.j + 1) (by omega) le_rfl
  have hσj : 0 < d.S.sigma d.j :=
    lt_of_lt_of_le one_pos (GrowthFactsBRatesOfLetters.one_le_sigma hpre le_rfl)
  have hσ : 0 ≤ d.S.sigma (d.j - 1) :=
    zero_le_one.trans (GrowthFactsBRatesOfLetters.one_le_sigma hpre (by omega))
  have hs : d.S.sTilt d.P d.N1 d.k (d.j + 1) * d.S.sigma d.j =
      logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1) := by
    rw [GrowthFactsBRatesOfLetters.sTilt_eq_tiltAlong]
    unfold tiltAlong stageTilt
    rw [ite_eq_right (by omega), show d.j + 1 - 2 = d.j - 1 by omega, Nat.add_sub_cancel,
      div_mul_cancel₀ _ hσj.ne']
  rw [hs] at h9
  have hG : 0 ≤ d.S.Gam d.P d.N1 d.k (d.j + 1) := hst.sched.Gam_pos.le
  have h1 : d.S.sigma (d.j - 1) ≤ d.epsS * (logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1)) :=
    by nlinarith [mul_le_mul_of_nonneg_right hL hσ]
  have h2 : d.epsS * (logGain d.P d.N1 d.k (d.j + 1) * d.S.sigma (d.j - 1)) ≤
      d.epsS * ((1 + d.epsS) * d.S.Gam d.P d.N1 d.k (d.j + 1)) :=
    mul_le_mul_of_nonneg_left h9 hεs.le
  have h3 : d.epsS * ((1 + d.epsS) * d.S.Gam d.P d.N1 d.k (d.j + 1)) ≤
      d.S.Gam d.P d.N1 d.k (d.j + 1) := by
    have hc : d.epsS * (1 + d.epsS) ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_right hc hG
    linarith [this]
  linarith

/-- In standing, the bound on the old vorticities in the blend is `2 C_W`. -/
private theorem rbl_omAbsB_eq {d : LeafData} (hst : GenStanding d) :
    BlendRates.omOldAbsB d.cB = 2 * d.W.CW := by
  unfold BlendRates.omOldAbsB
  rw [rbl_carried_eq hst]
  change max |d.W.cW / 2| |2 * d.W.CW| = 2 * d.W.CW
  have h1 := hst.hW.cW_pos
  have h2 := hst.hW.cW_lt
  have h3 := hst.hW.CW_gt
  have h4 := hst.hW.vbar_gt
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  exact max_eq_right (by linarith)

/-- The drift bound used by the compact recovery of the blend is the growth drift rate
`rhoRateAt`. -/
private theorem rbl_driftBound_eq {d : LeafData} (hst : GenStanding d) (i : Fin (d.j + 1)) :
    RecoverBCompactDriftAux.rbcDDriftBound d.cB d.pd d.j i = rhoRateAt d.cG d.pd d.j i := by
  unfold RecoverBCompactDriftAux.rbcDDriftBound RecoverBCompactDriftAux.rbcDRate rhoRateAt
  rw [rbl_omAbsB_eq hst, Leaves.GrowthOlderLayersUpperStatement.v9t_omOldAbs_eq _ hst]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · unfold CarriedDrift.c3TiltSum tiltSumBetween
    rw [show d.cB.carried.vthOldHiA = 2 * d.W.Cvth by rw [rbl_carried_eq hst]; rfl,
      Leaves.GrowthOlderLayersUpperStatement.v9t_vthOldHiA_eq _ hst, one_mul]
    rfl
  · rfl

/-- The blend drift `rbc_Delta` of `log ‖ζ_i‖` for the layers below the newest is at most
`100/9 C_W C_ϑ C_S εs`. -/
private theorem rbl_Delta_le {d : LeafData} (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i ≤ prevIdx d.j) :
    RecoverBCompactAux.rbcDelta d.cB d.pd d.j i ≤
      100 / 9 * d.W.CW * d.W.Cvth * d.W.CS * d.epsS := by
  have hpre : PreStanding d := PreStanding.of hst
  have hj := hst.one_le
  have hεs := hst.hεs
  have hi' : i.val < d.j := by have := Fin.le_def.1 hi; simp [prevIdx] at this; omega
  have hCW : 0 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hst.hW.Cvth_gt
  have hCS : 1 < d.W.CS := hst.hW.CS_gt
  have hσ : 0 < d.S.sigma (d.j - 1) :=
    lt_of_lt_of_le one_pos (GrowthFactsBRatesOfLetters.one_le_sigma hpre (by omega))
  unfold RecoverBCompactAux.rbcDelta
  rw [ite_eq_left hi', rbl_driftBound_eq hst i]
  have hbl : (setupAt d.pd d.j).inp.blendLen = 1 := ReadoutDict.inputs_blendLen d.W d.P d.N1 d.k d.j
  have hG : (setupAt d.pd d.j).inp.Gam = d.S.Gam d.P d.N1 d.k (d.j + 1) :=
    InitBSFactsBOfStanding.Gam_eq d
  rw [hbl, hG]
  have hΓ := rbl_sigma_le_Gam hst (by omega)
  have hΓ0 : 0 < d.S.Gam d.P d.N1 d.k (d.j + 1) := hst.sched.Gam_pos
  have hR := rbl_rhoRateAt_le hst i hi
  have hR0 : 0 ≤ rhoRateAt d.cG d.pd d.j i := by
    rw [← rbl_driftBound_eq hst i]
    exact RecoverBCompactDriftAux.rbc_d_rate_nonneg (BlendRates.omOldAbsB_nonneg _)
      (by rw [rbl_carried_eq hst]; change (0 : ℝ) ≤ 2 * d.W.Cvth; positivity)
      (fun l hl ↦ zero_le_one.trans (by
        have h := GrowthFactsBRatesOfLetters.one_le_sigma hpre (q := l + 1) (by omega)
        have e : d.S.sigma (l + 1) = sigAt d.pd l := Bridge.readout_sigma_succ d.W d.P d.N1 d.k l
        rwa [e] at h))
      (fun l hl ↦ (hst.growthFacts.tiltS_pos l (by omega)).le) i hi'
  calc rhoRateAt d.cG d.pd d.j i * (1 / d.S.Gam d.P d.N1 d.k (d.j + 1))
      ≤ (100 / 9 * d.W.CW * d.W.Cvth * d.epsS * d.S.sigma (d.j - 1)) *
          (1 / d.S.sigma (d.j - 1)) := by
        refine mul_le_mul hR ?_ (by positivity) (by positivity)
        exact one_div_le_one_div_of_le hσ hΓ
    _ = 100 / 9 * d.W.CW * d.W.Cvth * d.epsS * 1 := by field_simp
    _ ≤ 100 / 9 * d.W.CW * d.W.Cvth * d.W.CS * d.epsS := by nlinarith

/-- The total drift of `log ‖ζ_i‖` over growth and blend is at most `36 C_W C_ϑ C_S εs`. -/
private theorem rbl_E_le {d : LeafData} (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i ≤ prevIdx d.j) :
    rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon +
        RecoverBCompactAux.rbcDelta d.cB d.pd d.j i ≤
      36 * d.W.CW * d.W.Cvth * d.W.CS * d.epsS := by
  have h1 := rbl_rhoRateAt_horizon_le hst i hi
  have h2 := rbl_Delta_le hst i hi
  have hCW : 0 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hst.hW.Cvth_gt
  have hCS : 0 < d.W.CS := lt_trans one_pos hst.hW.CS_gt
  have h0 : 0 ≤ d.W.CW * d.W.Cvth * d.W.CS * d.epsS := by have := hst.hεs; positivity
  nlinarith

end Stretch

section Windows
open GrowthRates

/-- Length edges for the older layers: if `lenLo` and `lenHi` leave room `e^(∓ 36 C_W C_ϑ C_S εs)`
around the recovered lengths, the drifted lengths stay inside `[lenLo, lenHi]`. -/
private theorem rbl_len_old {d : LeafData} (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i ≤ prevIdx d.j)
    (hVlo : d.cB.conf.lenLo ≤
      d.C.lenLo * Real.exp (-(36 * d.W.CW * d.W.Cvth * d.W.CS * d.epsS)))
    (hVhi : d.C.lenHi * Real.exp (36 * d.W.CW * d.W.Cvth * d.W.CS * d.epsS) ≤ d.cB.conf.lenHi) :
    d.cB.conf.lenLo ≤ d.C.lenLo *
        Real.exp (-(rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon)) *
        Real.exp (-RecoverBCompactAux.rbcDelta d.cB d.pd d.j i) ∧
      d.C.lenHi * Real.exp (rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon) *
        Real.exp (RecoverBCompactAux.rbcDelta d.cB d.pd d.j i) ≤ d.cB.conf.lenHi := by
  have hE := rbl_E_le hst i hi
  have hl0 : 0 ≤ d.C.lenLo := hst.cpos.lenLo_pos.le
  have hh0 : 0 ≤ d.C.lenHi := hl0.trans hst.cpos.lenLo_le
  constructor
  · rw [mul_assoc, ← Real.exp_add]
    refine hVlo.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hl0)
    linarith
  · rw [mul_assoc, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hh0).trans hVhi
    linarith

end Windows

/-- Third clause of the leaf: every old tilt plus the previous layer's tilt stays below `π / 2`. -/
private theorem rbl_tilt_lt {d : LeafData} (hst : GenStanding d) :
    ∀ k : Fin (d.j + 1), k ≤ prevIdx d.j →
      d.cB.phiPrevA * tiltScaleAt d.pd d.j + BlendRates.oldTiltSumB d.cB d.pd d.j k <
        Real.pi / 2 :=
  (ChartBudgetsOfStanding.blendChartBudgetA_of_standing d hst).tilt_lt

/-- Fourth clause of the leaf: the top layer's tilt allowance stays below `π / 2`. -/
private theorem rbl_top_lt {d : LeafData} (hst : GenStanding d) :
    d.cB.phiTopVarpiA * varpiAt d.pd d.j + d.cB.phiTopSA * tiltScaleAt d.pd d.j < Real.pi / 2 :=
  (ChartBudgetsOfStanding.blendChartBudgetA_of_standing d hst).top_lt

/-- The tilt bound of the compact recovery is nonnegative and at most `(2 C_φ + 4 C_ϑ) εs`. -/
private theorem rbl_tiltBound_window {d : LeafData} (hst : GenStanding d) (i : Fin (d.j + 1)) :
    0 ≤ RecoverBCompactChartsAux.rbcCTiltBound d.cB d.pd d.j i ∧
      RecoverBCompactChartsAux.rbcCTiltBound d.cB d.pd d.j i ≤
        (2 * d.W.Cphi + 4 * d.W.Cvth) * d.epsS := by
  have hεs := hst.hεs
  have hε4 := Leaves.SteerOlderLayersUpperStatement.v9t_sched_epss_le d hst
  have hCv : 1 < d.W.Cvth := hst.hW.Cvth_gt
  have hCphi : 0 ≤ d.W.Cphi := rbl_Cphi_nonneg hst
  obtain ⟨hs0, hsε, hϖ0, hϖε, -, -⟩ := ChartBudgetsOfStanding.cbs_tilt_facts d hst
  have hs1 := hst.hP.sStar_lt_one
  have hpt : d.cB.phiTopVarpiA = 2 * (d.W.Cphi + d.W.Cvth) := by rw [hst.hcBeq]; rfl
  have hps : d.cB.phiTopSA = 2 * d.W.Cvth := by rw [hst.hcBeq]; rfl
  have hpp : d.cB.phiPrevA = 1 / (16 * d.W.Cvth) := by rw [hst.hcBeq]; rfl
  have hvh : d.cB.carried.vthOldHiA = 2 * d.W.Cvth := by rw [rbl_carried_eq hst]; rfl
  unfold RecoverBCompactChartsAux.rbcCTiltBound
  split_ifs with htop
  · rw [hpt, hps]
    refine ⟨by positivity, ?_⟩
    nlinarith
  · rw [hpp]
    have hiold : i.val ≤ d.j - 1 := by have := i.isLt; omega
    have hsum := ChartBudgetsOfStanding.cbs_oldTilt_small d hst i hiold
    have hsumeq : BlendRates.oldTiltSumB d.cB d.pd d.j i =
        ∑ l : Fin (d.j + 1), if i < l ∧ l ≤ prevIdx d.j then 2 * d.W.Cvth * tiltScaleAt d.pd l
          else 0 := by
      unfold BlendRates.oldTiltSumB; rw [hvh]
    have hsum0 : 0 ≤ BlendRates.oldTiltSumB d.cB d.pd d.j i := by
      rw [hsumeq]
      refine Finset.sum_nonneg fun l _ ↦ ?_
      split_ifs with hl
      · exact mul_nonneg (by positivity) (ChartBudgetsOfStanding.cbs_scale_nonneg d hst l
          (by have := l.isLt; omega))
      · exact le_rfl
    rw [← hsumeq] at hsum
    have h16 : 0 < 16 * d.W.Cvth := by positivity
    have hfrac : 1 / (16 * d.W.Cvth) * tiltScaleAt d.pd d.j ≤ d.epsS := by
      rw [one_div, inv_mul_le_iff₀ h16]; nlinarith
    refine ⟨add_nonneg (mul_nonneg (by positivity) hs0.le) hsum0, ?_⟩
    have h1 : BlendRates.oldTiltSumB d.cB d.pd d.j i ≤ 5 / 4 * d.epsS := by
      have ha : d.epsS * d.P.sStar ≤ d.epsS := by nlinarith
      have hb : (1 + d.epsS) * (d.epsS * d.P.sStar) ≤ (1 + d.epsS) * d.epsS :=
        mul_le_mul_of_nonneg_left ha (by linarith)
      nlinarith
    have h2 : 9 / 4 * d.epsS ≤ (2 * d.W.Cphi + 4 * d.W.Cvth) * d.epsS := by nlinarith
    linarith

/-- Vertical components: if `z2Lo ≤ lenLo cos ((2 C_φ + 4 C_ϑ) εs)`, then `z2Lo` is below
`lenLo cos` of every tilt bound, so a covector at least `lenLo` long keeps its vertical component
above `z2Lo`. -/
private theorem rbl_z2 {d : LeafData} (hst : GenStanding d)
    (hV : d.cB.conf.z2Lo ≤ d.cB.conf.lenLo * Real.cos ((2 * d.W.Cphi + 4 * d.W.Cvth) * d.epsS))
    (hl0 : 0 ≤ d.cB.conf.lenLo) :
    ∀ i : Fin (d.j + 1), d.cB.conf.z2Lo ≤
      d.cB.conf.lenLo * Real.cos (RecoverBCompactChartsAux.rbcCTiltBound d.cB d.pd d.j i) := by
  intro i
  obtain ⟨h0, h1⟩ := rbl_tiltBound_window hst i
  have hbc := hst.hsmall.blend_cos
  refine hV.trans (mul_le_mul_of_nonneg_left ?_ hl0)
  exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_gt_three]) h1

/-- In standing, `lenLo ≤ lenLo_C e^(-36 C_W C_ϑ C_S εs)`. -/
private theorem rbl_V_lenLo_old {d : LeafData} (hst : GenStanding d) :
    d.cB.conf.lenLo ≤ d.C.lenLo * Real.exp (-(36 * d.W.CW * d.W.Cvth * d.W.CS * d.epsS)) := by
  rw [rbl_lenLo_eq hst, hst.hCdef]
  exact hst.hsmall.rbc_len_old_lo

/-- In standing, `lenHi_C e^(36 C_W C_ϑ C_S εs) ≤ lenHi`. -/
private theorem rbl_V_lenHi_old {d : LeafData} (hst : GenStanding d) :
    d.C.lenHi * Real.exp (36 * d.W.CW * d.W.Cvth * d.W.CS * d.epsS) ≤ d.cB.conf.lenHi := by
  rw [rbl_lenHi_eq hst, hst.hCdef]
  exact hst.hsmall.rbc_len_old_hi

/-- In standing, `z2Lo ≤ lenLo cos ((2 C_φ + 4 C_ϑ) εs)`. -/
private theorem rbl_V_z2 {d : LeafData} (hst : GenStanding d) :
    d.cB.conf.z2Lo ≤ d.cB.conf.lenLo * Real.cos ((2 * d.W.Cphi + 4 * d.W.Cvth) * d.epsS) := by
  rw [rbl_z2Lo_eq hst, rbl_lenLo_eq hst]
  exact hst.hsmall.zeta2C_room_top_quarter.le

/-- In standing, the recovered growth band of the top covector length, widened by the blend drift,
stays inside `[lenLo, lenHi]`. -/
theorem rbl_V_len_top {d : LeafData} (hst : GenStanding d) :
    d.cB.conf.lenLo ≤ d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA) ∧
      d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftA ≤ d.cB.conf.lenHi := by
  have hlo : d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hst.hcGeq]; rfl
  have hhi : d.cG.box.chiHiR = 1 + 2 * (d.L.kGrowthDrift * d.epsS) := by rw [hst.hcGeq]; rfl
  rw [rbl_lenLo_eq hst, rbl_lenHi_eq hst, hlo, hhi, rbl_rhoTopDriftA_eq hst]
  have hεs := hst.hεs
  have htf := hst.hsmall.tiltfloor_small
  have ha0 : 0 ≤ d.L.kGrowthDrift * d.epsS := (mul_pos hst.hL.kGrowthDrift_pos hεs).le
  have hbID : 0 ≤ d.L.blendInnerDrift d.W := StageLetters.blendInnerDrift_nonneg hst.hW hst.hL
  have hb0 : 0 ≤ d.L.blendInnerDrift d.W * d.epsS := mul_nonneg hbID hεs.le
  have hF0 : 0 ≤ d.L.kF * d.epsS := (mul_pos hst.hL.kF_pos hεs).le
  set a := d.L.kGrowthDrift * d.epsS
  set b := 2 * (d.L.blendInnerDrift d.W * d.epsS)
  have hexp : 1 - b ≤ Real.exp (-b) := by
    have := Real.add_one_le_exp (-b); linarith
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ) / 2 ≤ (1 - a) * (1 - b) := by nlinarith
      _ ≤ (1 - a) * Real.exp (-b) := mul_le_mul_of_nonneg_left hexp (by linarith)
  · have hpos : 0 < Real.exp (-b) := Real.exp_pos _
    have he : Real.exp b = 1 / Real.exp (-b) := by rw [Real.exp_neg, one_div, inv_inv]
    rw [he, mul_one_div, div_le_iff₀ hpos]
    nlinarith

/-- The leaf `Leaves.RbcLettersRec`: for every datum in standing at stage `j + 1`, the amplitude,
tilt, length and vertical component conditions of the blend's compact set hold. -/
theorem rbl_rbcLetters : Leaves.RbcLettersRec := by
  intro d j hj hst
  have hconj_a2 := rbl_thetaPrev hj hst
  have hconj_a3 := rbl_thetaOld hj hst
  have hl0 : 0 ≤ d.cB.conf.lenLo := by rw [rbl_lenLo_eq hst]; norm_num
  have hg1 := rbl_tilt_lt hst
  have hg2 := rbl_top_lt hst
  have hg4 := rbl_z2 hst (rbl_V_z2 hst) hl0
  have hg3 : ∀ i : Fin (d.j + 1),
      d.cB.conf.lenLo ≤
          (if i.val < d.j then d.C.lenLo * Real.exp
              (-(GrowthRates.rhoRateAt d.cG d.pd d.j i *
                (Readout.stageSetup d.pd d.j).inp.horizon))
            else d.cG.box.chiLoR) *
            Real.exp (-RecoverBCompactAux.rbcDelta d.cB d.pd d.j i) ∧
        (if i.val < d.j then d.C.lenHi * Real.exp
              (GrowthRates.rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon)
            else d.cG.box.chiHiR) *
            Real.exp (RecoverBCompactAux.rbcDelta d.cB d.pd d.j i) ≤ d.cB.conf.lenHi := by
    intro i
    by_cases hi : i.val < d.j
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact rbl_len_old hst i (by rw [Fin.le_def]; change i.val ≤ d.j - 1; omega)
        (rbl_V_lenLo_old hst) (rbl_V_lenHi_old hst)
    · rw [ite_eq_right hi, ite_eq_right hi]
      have htop : RecoverBCompactAux.rbcDelta d.cB d.pd d.j i = d.cB.rhoTopDriftA := by
        unfold RecoverBCompactAux.rbcDelta; rw [ite_eq_right hi]
      rw [htop]
      exact rbl_V_len_top hst
  rw [hj] at hg1 hg2 hg3 hg4
  exact ⟨⟨hconj_a2, hconj_a3⟩, hg1, hg2, hg3, hg4⟩

end RbcLettersAux
end StageAnalysis
end Construction
end AffineCore
