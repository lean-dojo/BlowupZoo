/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantFacts
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.CloseCarry
import AffineCore.Skeleton.Framework.StageAux.OldAmps

public import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Stage-side growth facts from the planting standing

We prove fields of `GrowthAdequate.GrowthFactsB`, the stage-side facts of the growth boxes, for leaf
data whose growth constants are chosen from the letters, under the planting standing `PreStanding`
or `SubStanding`. They place the planted state in the recovered growth bands (tilts, relative tilts,
previous vorticity and `ρ` drift, old vorticities, gradient ratios and relative tilts after their
drift since landing), fit the growth time `taMax` in the horizon and the stage length, and bound the
rate and gap of the ramp phase (`ramp_rate_of_standing`, `ramp_gap_of_standing`).
-/

public section

noncomputable section

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthFactsBRestOfStanding

open Protocol Leaves BoxesGrowth GrowthAdequate GrowthPlanting

/-- The tilt of protocol stage `i` is the readout tilt of stage `i + 1`. -/
theorem gfbRest_tiltS_eq_sTilt (d : LeafData) (i : ℕ) :
    Readout.tiltS d.pd i = d.S.sTilt d.P d.N1 d.k (i + 1) := by
  unfold Readout.tiltS LeafData.pd LeafData.S
  rw [ReadoutDict.readout_sTilt_succ]

/-- If the growth constants are chosen from the letters, so are their box edges. -/
private theorem gfbRest_box_eq {d : LeafData}
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) :
    d.cG.box = Consts.ofLetters d.W d.L d.P d.eps d.epsS := by
  rw [hcGeq]; rfl

/-- Under the planting standing, the tilts of all stages up to `j` are positive. -/
theorem tiltS_pos_of_standing {d : LeafData} (hst : PreStanding d) :
    ∀ i, i ≤ d.j → 0 < Readout.tiltS d.pd i := fun i hi ↦ by
  rw [gfbRest_tiltS_eq_sTilt]; exact sTilt_pos hst i hi

/-- If `εs L ≥ 1` and `τ + (2 + εs) εs ≤ c`, then `τ L + 2 + 1/L ≤ c L`. -/
private theorem gfbRest_coef_of_cap {τ c εs L : ℝ} (hεs : 0 < εs) (hL : 1 ≤ εs * L)
    (hcap : τ + (2 + εs) * εs ≤ c) : τ * L + 2 + 1 / L ≤ c * L := by
  have hLpos : 0 < L := by nlinarith
  have h1 : 1 / L ≤ εs := by
    rw [div_le_iff₀ hLpos]; linarith
  have h2 : (2 + εs) * εs * L ≤ (c - τ) * L :=
    mul_le_mul_of_nonneg_right (by linarith) hLpos.le
  nlinarith

/-- Under the planting standing and the cap on `taMaxCoef`, `taMaxCoef L + 2 + 1/L ≤ CS (1 - εs) L`
for the log gain `L`. -/
private theorem gfbRest_taMaxCoef_ineq {d : LeafData} (hst : PreStanding d)
    (hcap : d.cG.cap.taMaxCoef + (2 + d.epsS) * d.epsS ≤ d.W.CS * (1 - d.epsS)) :
    d.cG.cap.taMaxCoef * logGain d.P d.N1 d.k (d.j + 1) + 2 + 1 / logGain d.P d.N1 d.k (d.j + 1) ≤
      d.W.CS * (1 - d.epsS) * logGain d.P d.N1 d.k (d.j + 1) :=
  gfbRest_coef_of_cap hst.hεs (sTilt_le_epsS hst).2 hcap

/-- Under the planting standing and the cap on `taMaxCoef`, the growth time bound fits in the
horizon: `tin + taMaxG ≤ thor`. -/
theorem taMax_fit_of_standing {d : LeafData} (hst : PreStanding d)
    (hcap : d.cG.cap.taMaxCoef + (2 + d.epsS) * d.epsS ≤ d.W.CS * (1 - d.epsS)) :
    (Readout.stageSetup d.pd d.j).tin + taMaxG d.cG d.pd d.j ≤ (Readout.stageSetup d.pd d.j).thor :=
  taMax_fit_of_coef hst (gfbRest_taMaxCoef_ineq hst hcap)

/-- Under the planting standing, the rate of the next stage is at least `(1 - e) L σ` and the growth
time and phase lengths fit in `CS (1 - e) L`, for some `e`. -/
theorem fit_of_standing {d : LeafData} (hst : PreStanding d)
    (hcap : d.cG.cap.taMaxCoef + (2 + d.epsS) * d.epsS ≤ d.W.CS * (1 - d.epsS)) :
    ∃ e : ℝ, e < 1 ∧
      (1 - e) *
          (logGain d.P d.N1 d.k (d.j + 1) * (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1)) ≤
        (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) ∧
      d.cG.cap.taMaxCoef * logGain d.P d.N1 d.k (d.j + 1) + 2 + 1 / logGain d.P d.N1 d.k (d.j + 1) ≤
        d.W.CS * (1 - e) * logGain d.P d.N1 d.k (d.j + 1) :=
  fit_of_coef hst (gfbRest_taMaxCoef_ineq hst hcap)

/-- Under the planting standing, the same fit with the stage length constant `lenStage` of
`HypH`. -/
theorem stageLen_of_standing {d : LeafData} (hst : PreStanding d)
    (hcap : d.cG.cap.taMaxCoef + (2 + d.epsS) * d.epsS ≤ d.W.CS * (1 - d.epsS)) :
    ∃ e : ℝ, e < 1 ∧
      (1 - e) *
          (logGain d.P d.N1 d.k (d.j + 1) * (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1)) ≤
        (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) ∧
      d.cG.cap.taMaxCoef * logGain d.P d.N1 d.k (d.j + 1) + 2 + 1 / logGain d.P d.N1 d.k (d.j + 1) ≤
        d.C.lenStage * (1 - e) * logGain d.P d.N1 d.k (d.j + 1) := by
  have hc := gfbRest_taMaxCoef_ineq hst hcap
  have hlen : d.C.lenStage = d.W.CS := by rw [hst.hCdef]; rfl
  refine stageLen_of_coef hst ?_
  rw [hlen]; exact hc

/-- Under the planting standing, the tilt of the new stage lies in `[-π/2, π/2]`. -/
theorem tiltS_top_range_of_standing {d : LeafData} (hst : PreStanding d) :
    -(Real.pi / 2) ≤ Readout.tiltS d.pd d.j ∧ Readout.tiltS d.pd d.j ≤ Real.pi / 2 := by
  rw [gfbRest_tiltS_eq_sTilt]
  have h1 := hst.sched.sTilt_pos
  have h2 := hst.sched.sTilt_lt
  have := Real.pi_pos
  constructor <;> linarith

/-- The recovered edge of the previous tilt box is nonnegative. -/
theorem phiPrev_of_standing {d : LeafData}
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) :
    0 ≤ d.cG.box.phiPrevR * ((Readout.inputs d.pd d.j).Lam * (Readout.inputs d.pd d.j).sAngle) := by
  rw [gfbRest_box_eq hcGeq]; change 0 ≤ 0 * _; rw [zero_mul]

/-- Under the planting standing, the planted tilt of the new layer is above the lower recovered edge
of its tilt box. -/
theorem phiTop_lo_of_standing {d : LeafData} (hst : PreStanding d)
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) :
    -(d.cG.box.phiTopR1 * ((Readout.inputs d.pd d.j).Lam * (Readout.inputs d.pd d.j).sAngle) +
        d.cG.box.phiTopR2 * Readout.tiltS d.pd d.j) ≤ Readout.tiltS d.pd d.j := by
  have hs := (tiltS_pos_of_standing hst d.j le_rfl).le
  rw [gfbRest_box_eq hcGeq]
  change -(0 * _ + 1 * Readout.tiltS d.pd d.j) ≤ Readout.tiltS d.pd d.j
  rw [zero_mul, one_mul, zero_add]; linarith

/-- The planted tilt of the new layer is below the upper recovered edge of its tilt box. -/
theorem phiTop_hi_of_standing {d : LeafData}
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) :
    Readout.tiltS d.pd d.j ≤ d.cG.box.phiTopR1 *
        ((Readout.inputs d.pd d.j).Lam * (Readout.inputs d.pd d.j).sAngle) +
      d.cG.box.phiTopR2 * Readout.tiltS d.pd d.j := by
  rw [gfbRest_box_eq hcGeq]
  change Readout.tiltS d.pd d.j ≤ 0 * _ + 1 * Readout.tiltS d.pd d.j
  rw [zero_mul, one_mul, zero_add]

/-- Under the planting standing, `vthTopLoR s ≤ s`, the lower recovered edge of the relative tilt
box at planting. -/
theorem vthTop_lo_of_standing {d : LeafData} (hst : PreStanding d)
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) :
    d.cG.box.vthTopLoR * Readout.tiltS d.pd d.j ≤ Readout.tiltS d.pd d.j := by
  have hs := (tiltS_pos_of_standing hst d.j le_rfl).le
  have hGD : 0 ≤ d.L.kGrowthDrift * d.epsS := by
    have := hst.hcG.vthTopLoR_nonneg
    have h1 : 0 ≤ d.epsS := hst.hεs.le
    rw [gfbRest_box_eq hcGeq] at this
    have h2 := hst.hcG.b1_vthTopLoR_le_one
    rw [gfbRest_box_eq hcGeq] at h2
    change 1 - d.L.kGrowthDrift * d.epsS ≤ 1 at h2
    linarith
  rw [gfbRest_box_eq hcGeq]
  change (1 - d.L.kGrowthDrift * d.epsS) * Readout.tiltS d.pd d.j ≤ Readout.tiltS d.pd d.j
  nlinarith

/-- `s ≤ vthTopHiR s`, the upper recovered edge of the relative tilt box at planting. -/
theorem vthTop_hi_of_standing {d : LeafData}
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) :
    Readout.tiltS d.pd d.j ≤ d.cG.box.vthTopHiR * Readout.tiltS d.pd d.j := by
  rw [gfbRest_box_eq hcGeq]; change _ ≤ 1 * _; rw [one_mul]

/-- The lower recovered edge of the previous vorticity box is nonnegative. -/
theorem OmPrev_lo_of_standing {d : LeafData}
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) :
    0 ≤ d.cG.box.OmPrevLoR * Readout.sigma d.pd (d.j - 1) := by
  rw [gfbRest_box_eq hcGeq]; change 0 ≤ 0 * _; rw [zero_mul]

/-- The upper recovered edge of the previous vorticity box is nonnegative. -/
theorem OmPrev_hi_of_standing {d : LeafData}
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) :
    0 ≤ d.cG.box.OmPrevHiR * Readout.sigma d.pd (d.j - 1) := by
  rw [gfbRest_box_eq hcGeq]; change 0 ≤ 0 * _; rw [zero_mul]

/-- The lower recovered edge of the `ρ` drift box is nonpositive, so the planted drift zero lies
above it. -/
theorem rhoDrift_lo_of_standing {d : LeafData}
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) :
    d.cG.box.rhoDriftLoR * Readout.tiltS d.pd (d.j - 1) ≤ 0 := by
  rw [gfbRest_box_eq hcGeq]; change 0 * _ ≤ 0; rw [zero_mul]

/-- The upper recovered edge of the `ρ` drift box is nonnegative. -/
theorem rhoDrift_hi_of_standing {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) :
    0 ≤ d.cG.box.rhoDriftHiR * Readout.tiltS d.pd (d.j - 1) := by
  have hs := (tiltS_pos_of_standing hst (d.j - 1) (Nat.sub_le _ _)).le
  rw [gfbRest_box_eq hcGeq]
  change 0 ≤ d.L.kRhoIncr * Readout.tiltS d.pd (d.j - 1)
  exact mul_nonneg hL.kRhoIncr_pos.le hs

/-- The relative tilt `s*` of the first layer lies above the lower recovered edge of its box. -/
theorem vthOld_one_lo_of_standing {d : LeafData} (hst : PreStanding d)
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) :
    d.cG.box.vthOldLoR * Readout.tiltS d.pd 0 ≤ d.P.sStar := by
  have hs0 : Readout.tiltS d.pd 0 = d.P.sStar := by rfl
  have hc2 := hst.hW.cvth_lt
  have hsS := hst.hP.sStar_pos
  rw [gfbRest_box_eq hcGeq, hs0]
  change d.W.cvth * d.P.sStar ≤ d.P.sStar
  nlinarith

/-- The relative tilt `s*` of the first layer lies below the upper recovered edge of its box. -/
theorem vthOld_one_hi_of_standing {d : LeafData} (hst : PreStanding d)
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS) :
    d.P.sStar ≤ d.cG.box.vthOldHiR * Readout.tiltS d.pd 0 := by
  have hs0 : Readout.tiltS d.pd 0 = d.P.sStar := by rfl
  have hC := hst.hW.Cvth_gt
  have hsS := hst.hP.sStar_pos
  rw [gfbRest_box_eq hcGeq, hs0]
  change d.P.sStar ≤ d.W.Cvth * d.P.sStar
  nlinarith

/-- If `1 + varthetaUpTol ≤ Cvth`, the bound `(1 + varthetaUpTol) s_q` on the old relative tilts
lies below the upper recovered edge. -/
theorem vthOld_hi_of_standing {d : LeafData} (hst : PreStanding d)
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hCvth : 1 + d.C.varthetaUpTol ≤ d.W.Cvth) :
    ∀ q, 2 ≤ q → q ≤ d.j → (1 + d.C.varthetaUpTol) * d.S.sTilt d.P d.N1 d.k q ≤
      d.cG.box.vthOldHiR * d.S.sTilt d.P d.N1 d.k q := by
  intro q hq hqj
  obtain ⟨i, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by omega⟩
  have hs := (sTilt_pos hst i (by omega)).le
  rw [gfbRest_box_eq hcGeq]
  change (1 + d.C.varthetaUpTol) * d.S.sTilt d.P d.N1 d.k (i + 1) ≤
    d.W.Cvth * d.S.sTilt d.P d.N1 d.k (i + 1)
  exact mul_le_mul_of_nonneg_right hCvth hs

/-- Under the planting standing the seed amplitude times `e²` is below the target, so the ramp phase
ends before the hit. -/
theorem ramp_gap_of_standing {d : LeafData} (hst : PreStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j) :
    (Frozen.ofStage d.cG.cap d.pd d.j).seedAmp * Real.exp 2 < (Readout.inputs d.pd d.j).target := by
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have hseed : (Frozen.ofStage d.cG.cap d.pd d.j).seedAmp =
      -(Readout.stageSetup d.pd d.j).inp.seed := by
    change -((Readout.stageSetup d.pd d.j).x0.Theta (Fin.last d.j)) = _
    have hH : StageAnalysis.HypH d.C d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) (n + 2) := by
      have := hst.hH; rw [hn] at this; exact this
    have hidx' : Readout.stageIndex (Protocol.protocolData d.W.CS d.P d.N1 d.k)
        (Readout.tIn (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)) = n + 1 := by
      rw [← hn]; exact hidx
    have hpf := InitGeneric.planting_facts_of_hypH hH hidx'
    have key : ∀ j, j = n + 1 →
        -((Readout.stageSetup d.pd j).x0.Theta (Fin.last j)) =
          -(Readout.stageSetup d.pd j).inp.seed := by
      intro j hj; subst hj; exact congrArg Neg.neg hpf.top_Theta
    exact key d.j hn
  have hsn := seed_neg hst
  have htg : 0 < (Readout.stageSetup d.pd d.j).inp.target := by
    linarith [seed_lt_target_of_standing hst]
  have hlog := log_target_div_seed hst
  have hall := hst.hschedF (d.j + 1) (clockLaw_of_standing hst)
  have h5 := (hall.2.2.2.2.1.1 (d.j + 1) (by omega) le_rfl).2.2.1
  have h15 := (hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (d.j + 1) (by omega) le_rfl).2.1
  have hε2 := hst.hsmall.epss_le_half
  have hlogN : 2 ≤ Real.log (N d.P d.N1 (d.j + 1)) := by nlinarith [hst.hεs]
  have hL : 2 < logGain d.P d.N1 d.k (d.j + 1) := by linarith
  have hratio : Real.exp 2 < (Readout.stageSetup d.pd d.j).inp.target /
      -(Readout.stageSetup d.pd d.j).inp.seed := by
    rw [← Real.exp_log (div_pos htg (neg_pos.2 hsn)), Real.exp_lt_exp, hlog]
    exact hL
  have h := (lt_div_iff₀ (neg_pos.2 hsn)).1 hratio
  rw [hseed]
  change -(Readout.stageSetup d.pd d.j).inp.seed * Real.exp 2 <
    (Readout.stageSetup d.pd d.j).inp.target
  linarith [mul_comm (Real.exp 2) (-(Readout.stageSetup d.pd d.j).inp.seed)]

/-- Under the planting standing, the time from the landing of layer `i` to the next planting is at
most `2 CS / σ_{i-1}`. -/
private theorem gfbRest_elapsed_le {d : LeafData} (hst : PreStanding d) {i : ℕ} (hi : 1 ≤ i)
    (hij : i ≤ d.j) : d.S.tIn (d.j + 1) - d.S.tB i ≤ 2 * d.W.CS / d.S.sigma (i - 1) := by
  have H := hst.hH
  have hsep : d.C.sigmaSep ≤ 1 / 2 := by rw [hst.hCdef]; exact hst.hsmall.epss_le_half
  have hlen : 0 ≤ d.C.lenStage := by
    rw [hst.hCdef]; change 0 ≤ d.W.CS; linarith [hst.hW.CS_gt]
  rcases lt_or_ge i d.j with hlt | hge
  · have h := OldAmps.elapsed_since_landing H hsep hlen i hi (by omega)
    rw [hst.hCdef] at h; exact h
  · have hieq : i = d.j := le_antisymm hij hge
    subst hieq
    rw [(H.times d.j hi (Nat.lt_succ_self _)).2.2.2, sub_self]
    have hσ := H.sigma_pos (d.j - 1) (by omega)
    have := hst.hW.CS_gt
    positivity

/-- The landing value of an old vorticity plus its drift since landing lies below the upper
recovered edge `OmOldHiR σ_q`. -/
theorem OmOld_hi_of_standing {d : LeafData} (hst : PreStanding d)
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hL : d.L.Valid) (hDom : d.L.Dominates d.W d.P) :
    ∀ q, 1 ≤ q → q ≤ d.j - 1 →
      d.C.OmegaLandHi * d.S.sigma q
        + d.C.omegaRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) q * (d.S.tIn (d.j + 1) - d.S.tB (q + 1))
      ≤ d.cG.box.OmOldHiR * d.S.sigma q := by
  intro q hq hqj
  have hεs := hst.hεs
  have hσ : 0 < d.S.sigma q := hst.hH.sigma_pos q (by omega)
  have hCS : 1 < d.W.CS := hst.hW.CS_gt
  have hel := gfbRest_elapsed_le hst (i := q + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hel
  have hs := sTilt_pos_le_of_pre hst (m := q + 1) (by omega) (by omega)
  have hdom := hDom.kOmegaIncr_dom2
  have hwin := hst.hsmall.omega_window.2
  have hkO := hL.kOmRate_pos
  rw [gfbRest_box_eq hcGeq, hst.hCdef]
  change (1 + d.W.vbar + d.L.kOmegaLand * d.epsS) * d.S.sigma q
      + d.L.kOmRate * d.S.sigma q ^ 2 * d.S.sTilt d.P d.N1 d.k (q + 1)
        * (d.S.tIn (d.j + 1) - d.S.tB (q + 1)) ≤ d.W.CW * d.S.sigma q
  have hCT : d.W.CT = 2 * d.W.CS := rfl
  have h1 : d.L.kOmRate * d.S.sigma q ^ 2 * d.S.sTilt d.P d.N1 d.k (q + 1)
      * (d.S.tIn (d.j + 1) - d.S.tB (q + 1))
      ≤ d.L.kOmRate * d.S.sigma q ^ 2 * d.S.sTilt d.P d.N1 d.k (q + 1)
        * (2 * d.W.CS / d.S.sigma q) :=
    mul_le_mul_of_nonneg_left hel (by have := hs.1; positivity)
  have h2 : d.L.kOmRate * d.S.sigma q ^ 2 * d.S.sTilt d.P d.N1 d.k (q + 1)
        * (2 * d.W.CS / d.S.sigma q)
      = d.L.kOmRate * d.W.CT * d.S.sTilt d.P d.N1 d.k (q + 1) * d.S.sigma q := by grind
  have h3 : d.L.kOmRate * d.W.CT * d.S.sTilt d.P d.N1 d.k (q + 1) * d.S.sigma q
      ≤ d.L.kOmegaIncr * d.epsS * d.S.sigma q := by
    have : d.L.kOmRate * d.W.CT * d.S.sTilt d.P d.N1 d.k (q + 1) ≤ d.L.kOmegaIncr * d.epsS :=
      calc d.L.kOmRate * d.W.CT * d.S.sTilt d.P d.N1 d.k (q + 1)
          ≤ d.L.kOmRate * d.W.CT * d.epsS :=
            mul_le_mul_of_nonneg_left hs.2 (by rw [hCT]; positivity)
        _ ≤ d.L.kOmegaIncr * d.epsS := mul_le_mul_of_nonneg_right hdom hεs.le
    exact mul_le_mul_of_nonneg_right this hσ.le
  have h4 : (1 + d.W.vbar + (d.L.kOmegaLand + d.L.kOmegaIncr) * d.epsS) * d.S.sigma q
      ≤ d.W.CW * d.S.sigma q := mul_le_mul_of_nonneg_right hwin hσ.le
  nlinarith

/-- The landing tolerance of an old gradient ratio plus its drift since landing is at most
`aOldR`. -/
theorem aOld_of_standing {d : LeafData} (hst : PreStanding d)
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hL : d.L.Valid) (hDom : d.L.Dominates d.W d.P) :
    ∀ q, 1 ≤ q → q ≤ d.j - 1 →
      d.C.aTolLand + d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) q
        * (d.S.tIn (d.j + 1) - d.S.tB q) ≤ d.cG.box.aOldR := by
  intro q hq hqj
  have hεs := hst.hεs
  have hσ : 0 < d.S.sigma (q - 1) := hst.hH.sigma_pos (q - 1) (by omega)
  have hCS : 1 < d.W.CS := hst.hW.CS_gt
  have hel := gfbRest_elapsed_le hst (i := q) hq (by omega)
  have hel0 : 0 ≤ d.S.tIn (d.j + 1) - d.S.tB q := by
    have := CloseCarry.tB_le_tIn hst.hH q hq (by omega); linarith
  have hkA := hL.kARate_pos
  have hCT : d.W.CT = 2 * d.W.CS := rfl
  have hdom := hDom.kAmpHold_dom2
  rw [gfbRest_box_eq hcGeq, hst.hCdef]
  change d.L.kClock * d.epsS
      + (if q = 1 then d.L.kARate * d.S.sTilt d.P d.N1 d.k 1 * d.S.sigma 0 ^ 2 / d.S.sigma 1
          else d.L.kARate * d.S.sTilt d.P d.N1 d.k q * d.S.sigma (q - 1))
        * (d.S.tIn (d.j + 1) - d.S.tB q) ≤ d.L.kAmpHold * d.epsS
  suffices hdr :
      (if q = 1 then d.L.kARate * d.S.sTilt d.P d.N1 d.k 1 * d.S.sigma 0 ^ 2 / d.S.sigma 1
      else d.L.kARate * d.S.sTilt d.P d.N1 d.k q * d.S.sigma (q - 1))
        * (d.S.tIn (d.j + 1) - d.S.tB q) ≤ d.L.kARate * d.W.CT * d.epsS by nlinarith
  split_ifs with h1
  · subst h1
    have hs1 : d.S.sTilt d.P d.N1 d.k 1 = d.P.sStar := by rfl
    have hs0 := hst.hP.sStar_pos
    have hs1' := hst.hP.sStar_lt_one
    have hσ0 : 0 < d.S.sigma 0 := hst.hH.sigma_pos 0 (by omega)
    have hσ1 : 0 < d.S.sigma 1 := hst.hH.sigma_pos 1 (by omega)
    have hsep := (hst.hH.clock_sep 1 le_rfl (by omega)).1
    rw [hst.hCdef] at hsep
    change d.S.sigma (1 - 1) ≤ d.epsS * d.S.sigma 1 at hsep
    rw [Nat.sub_self] at hsep hel
    rw [hs1]
    calc d.L.kARate * d.P.sStar * d.S.sigma 0 ^ 2 / d.S.sigma 1 * (d.S.tIn (d.j + 1) - d.S.tB 1)
        ≤ d.L.kARate * d.P.sStar * d.S.sigma 0 ^ 2 / d.S.sigma 1 * (2 * d.W.CS / d.S.sigma 0) :=
          mul_le_mul_of_nonneg_left hel (by positivity)
      _ = d.L.kARate * d.W.CT * d.P.sStar * (d.S.sigma 0 / d.S.sigma 1) := by grind
      _ ≤ d.L.kARate * d.W.CT * 1 * d.epsS := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hs1'.le (by rw [hCT]; positivity))
            ((div_le_iff₀ hσ1).2 hsep) (by positivity) (by rw [hCT]; positivity)
      _ = d.L.kARate * d.W.CT * d.epsS := by ring
  · have hq2 : 2 ≤ q := by omega
    have hs := sTilt_pos_le_of_pre hst hq2 (by omega)
    calc d.L.kARate * d.S.sTilt d.P d.N1 d.k q * d.S.sigma (q - 1) * (d.S.tIn (d.j + 1) - d.S.tB q)
        ≤ d.L.kARate * d.S.sTilt d.P d.N1 d.k q * d.S.sigma (q - 1)
            * (2 * d.W.CS / d.S.sigma (q - 1)) :=
          mul_le_mul_of_nonneg_left hel (by have := hs.1; positivity)
      _ = d.L.kARate * d.W.CT * d.S.sTilt d.P d.N1 d.k q := by rw [hCT]; field_simp
      _ ≤ d.L.kARate * d.W.CT * d.epsS :=
          mul_le_mul_of_nonneg_left hs.2 (by rw [hCT]; positivity)

/-- The landing floor of an old relative tilt, decayed at its logarithmic rate since landing, lies
above the lower recovered edge. -/
theorem vthOld_lo_of_standing {d : LeafData} (hst : PreStanding d)
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hL : d.L.Valid)
    (hcvth : d.W.cvth ≤ (2 / 3 - d.L.kVarthetaLand * d.epsS)
      * Real.exp (-(2 * d.W.CT * d.L.kVarthetaRate * d.epsS))) :
    ∀ q, 2 ≤ q → q ≤ d.j →
      d.cG.box.vthOldLoR * d.S.sTilt d.P d.N1 d.k q
      ≤ d.C.varthetaLandLo * d.S.sTilt d.P d.N1 d.k q * Real.exp
          (-((d.C.c1 * d.S.sigma (q - 1) * d.S.sTilt d.P d.N1 d.k q
              + (if 3 ≤ q then d.C.c2 * d.S.sTilt d.P d.N1 d.k (q - 1) * d.S.sigma (q - 2)
                 else 0)) * (d.S.tIn (d.j + 1) - d.S.tB q))) := by
  intro q hq hqj
  have hεs := hst.hεs
  have hεh : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  have hσ : 0 < d.S.sigma (q - 1) := hst.hH.sigma_pos (q - 1) (by omega)
  have hCS : 1 < d.W.CS := hst.hW.CS_gt
  have hCT : d.W.CT = 2 * d.W.CS := rfl
  have hkR := hL.kVarthetaRate_pos
  have hel := gfbRest_elapsed_le hst (i := q) (by omega) hqj
  have hel0 : 0 ≤ d.S.tIn (d.j + 1) - d.S.tB q := by
    have := CloseCarry.tB_le_tIn hst.hH q (by omega) (by omega); linarith
  have hs := sTilt_pos_le_of_pre hst hq (by omega)
  rw [gfbRest_box_eq hcGeq, hst.hCdef]
  change d.W.cvth * d.S.sTilt d.P d.N1 d.k q
      ≤ (2 / 3 - d.L.kVarthetaLand * d.epsS) * d.S.sTilt d.P d.N1 d.k q * Real.exp
          (-((d.L.kVarthetaRate * d.S.sigma (q - 1) * d.S.sTilt d.P d.N1 d.k q
              + (if 3 ≤ q then
                  d.L.kVarthetaRate * d.S.sTilt d.P d.N1 d.k (q - 1) * d.S.sigma (q - 2)
                 else 0)) * (d.S.tIn (d.j + 1) - d.S.tB q)))
  set R := d.L.kVarthetaRate * d.S.sigma (q - 1) * d.S.sTilt d.P d.N1 d.k q
      + (if 3 ≤ q then d.L.kVarthetaRate * d.S.sTilt d.P d.N1 d.k (q - 1) * d.S.sigma (q - 2)
         else 0) with hR
  have hRle : R ≤ 2 * d.L.kVarthetaRate * d.S.sigma (q - 1) * d.epsS := by
    rw [hR]
    have ha : d.L.kVarthetaRate * d.S.sigma (q - 1) * d.S.sTilt d.P d.N1 d.k q
        ≤ d.L.kVarthetaRate * d.S.sigma (q - 1) * d.epsS :=
      mul_le_mul_of_nonneg_left hs.2 (by positivity)
    have hb : (if 3 ≤ q then d.L.kVarthetaRate * d.S.sTilt d.P d.N1 d.k (q - 1) * d.S.sigma (q - 2)
        else 0) ≤ d.L.kVarthetaRate * d.S.sigma (q - 1) * d.epsS := by
      split_ifs with h3
      · have hs' := sTilt_pos_le_of_pre hst (m := q - 1) (by omega) (by omega)
        have hσ2 := hst.hH.sigma_pos (q - 2) (by omega)
        have hsep := (hst.hH.clock_sep (q - 1) (by omega) (by omega)).1
        rw [show q - 1 - 1 = q - 2 by omega, hst.hCdef] at hsep
        change d.S.sigma (q - 2) ≤ d.epsS * d.S.sigma (q - 1) at hsep
        have hσ21 : d.S.sigma (q - 2) ≤ d.S.sigma (q - 1) := by nlinarith
        calc d.L.kVarthetaRate * d.S.sTilt d.P d.N1 d.k (q - 1) * d.S.sigma (q - 2)
            ≤ d.L.kVarthetaRate * d.epsS * d.S.sigma (q - 1) := by
              have := hs'.1; have := hs'.2
              apply mul_le_mul (mul_le_mul_of_nonneg_left hs'.2 hkR.le) hσ21 hσ2.le (by positivity)
          _ = _ := by ring
      · positivity
    linarith
  have hRel : R * (d.S.tIn (d.j + 1) - d.S.tB q) ≤ 2 * d.W.CT * d.L.kVarthetaRate * d.epsS := by
    calc R * (d.S.tIn (d.j + 1) - d.S.tB q)
        ≤ (2 * d.L.kVarthetaRate * d.S.sigma (q - 1) * d.epsS) * (2 * d.W.CS / d.S.sigma (q - 1)) :=
          mul_le_mul hRle hel hel0 (by positivity)
      _ = 2 * d.W.CT * d.L.kVarthetaRate * d.epsS := by rw [hCT]; field_simp
  have hexp : Real.exp (-(2 * d.W.CT * d.L.kVarthetaRate * d.epsS))
      ≤ Real.exp (-(R * (d.S.tIn (d.j + 1) - d.S.tB q))) :=
    Real.exp_le_exp.2 (by linarith)
  have hfloor : 0 < 2 / 3 - d.L.kVarthetaLand * d.epsS := by
    by_contra h
    push Not at h
    have : (2 / 3 - d.L.kVarthetaLand * d.epsS)
        * Real.exp (-(2 * d.W.CT * d.L.kVarthetaRate * d.epsS)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
    linarith [hst.hW.cvth_pos]
  calc d.W.cvth * d.S.sTilt d.P d.N1 d.k q
      ≤ (2 / 3 - d.L.kVarthetaLand * d.epsS)
          * Real.exp (-(2 * d.W.CT * d.L.kVarthetaRate * d.epsS)) * d.S.sTilt d.P d.N1 d.k q :=
        mul_le_mul_of_nonneg_right hcvth hs.1.le
    _ ≤ (2 / 3 - d.L.kVarthetaLand * d.epsS)
          * Real.exp (-(R * (d.S.tIn (d.j + 1) - d.S.tB q))) * d.S.sTilt d.P d.N1 d.k q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hfloor.le) hs.1.le
    _ = _ := by ring

/-- The landing value of an old vorticity plus its drift since landing is below the cap
`OmOldCoef σ_q`. -/
theorem OmegaCap_hi_of_standing {d : LeafData} (hst : PreStanding d)
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hL : d.L.Valid) (hDom : d.L.Dominates d.W d.P) (hOmCap : d.W.CW ≤ d.cG.cap.OmOldCoef) :
    ∀ q, 1 ≤ q → q ≤ d.j - 1 →
      d.C.OmegaLandHi * d.S.sigma q
        + d.C.omegaRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) q * (d.S.tIn (d.j + 1) - d.S.tB (q + 1))
      ≤ d.cG.cap.OmOldCoef * d.S.sigma q := by
  intro q hq hqj
  have hσ : 0 < d.S.sigma q := hst.hH.sigma_pos q (by omega)
  have h := OmOld_hi_of_standing hst hcGeq hL hDom q hq hqj
  rw [gfbRest_box_eq hcGeq] at h
  have h' : d.C.OmegaLandHi * d.S.sigma q
      + d.C.omegaRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) q * (d.S.tIn (d.j + 1) - d.S.tB (q + 1))
      ≤ d.W.CW * d.S.sigma q := h
  exact h'.trans (mul_le_mul_of_nonneg_right hOmCap hσ.le)

/-- Real inequality behind `ramp_rate_of_standing`: `B / (N χ) r u ≤ 2 σ sn` from the bounds on `B`,
the numerator and `u`. -/
private theorem gfbRest_ramp_real {σ sn N χ r P Q num B u : ℝ} (hσ : 0 < σ) (hsn : 0 < sn)
    (hN : 0 < N) (hχ : 0 < χ) (hr : 0 ≤ r) (hQ : 0 < Q) (hB0 : 0 ≤ B)
    (hB : B ≤ P * (σ ^ 2 * sn)) (hnum : Q * (σ ^ 2 * sn) ≤ num) (hu0 : 0 ≤ u)
    (hu : u ≤ Real.sqrt (N * sn / (num / N))) (hlet : (P * r) ^ 2 ≤ 4 * χ ^ 2 * Q) :
    B / (N * χ) * r * u ≤ 2 * (σ * sn) := by
  have hX : 0 < σ ^ 2 * sn := by positivity
  have hnum0 : 0 < num := lt_of_lt_of_le (mul_pos hQ hX) hnum
  have hsq : Real.sqrt (N * sn / (num / N)) ≤ N / (σ * Real.sqrt Q) := by
    have h1 : N * sn / (num / N) ≤ N ^ 2 / (σ ^ 2 * Q) := by
      rw [show N * sn / (num / N) = N ^ 2 * sn / num by field_simp]
      rw [div_le_div_iff₀ hnum0 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hnum (by positivity : (0 : ℝ) ≤ N ^ 2)]
    have h2 : Real.sqrt (N ^ 2 / (σ ^ 2 * Q)) = N / (σ * Real.sqrt Q) := by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hN.le, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hσ.le]
    rw [← h2]
    exact Real.sqrt_le_sqrt h1
  have hu' : u ≤ N / (σ * Real.sqrt Q) := hu.trans hsq
  have hPr : P * r ≤ 2 * χ * Real.sqrt Q := by
    have h0 : 0 ≤ 2 * χ * Real.sqrt Q := by positivity
    have hsq' : (2 * χ * Real.sqrt Q) ^ 2 = 4 * χ ^ 2 * Q := by grind
    exact (abs_le_of_sq_le_sq' (by rw [hsq']; exact hlet) h0).2
  have hBdiv : B / (N * χ) ≤ P * (σ ^ 2 * sn) / (N * χ) :=
    div_le_div_of_nonneg_right hB (by positivity)
  have hBdiv0 : 0 ≤ B / (N * χ) := div_nonneg hB0 (by positivity)
  calc B / (N * χ) * r * u ≤ P * (σ ^ 2 * sn) / (N * χ) * r * (N / (σ * Real.sqrt Q)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hBdiv hr) hu' hu0
        exact mul_nonneg (hBdiv0.trans hBdiv) hr
    _ = (P * r) * (σ * sn) / (χ * Real.sqrt Q) := by grind
    _ ≤ (2 * χ * Real.sqrt Q) * (σ * sn) / (χ * Real.sqrt Q) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hPr (by positivity)
    _ = 2 * (σ * sn) := by grind

/-- Under the planting standing, the growth rate ceiling `acoefHiBox rHiR u*₀` is at most `2 Γ`. -/
theorem ramp_rate_of_standing {d : LeafData} (hst : PreStanding d)
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j)
    (hTol : d.C.aTolLand ≤ d.cG.box.aPrevR) (hz2 : 0 < d.C.zeta2Floor) (hOld : OldAmpsAtPlanting d)
    (haOld : 0 ≤ 1 + d.cG.box.aOldR) (hp1 : d.cG.box.aPrevR ≤ 1) (hp : 0 ≤ d.cG.box.aPrevR)
    (hchi : 0 < d.cG.box.chiLoR) (hr0 : 0 ≤ d.cG.box.rHiR)
    (hvH1 : 1 ≤ d.cG.box.vthTopHiR) (hvH3 : d.cG.box.vthTopHiR ≤ 3)
    (hramp : (((1 + d.cG.box.aPrevR) * (1 + (d.cG.box.vthTopHiR - 1) * (Real.pi / 2)) +
        Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) * d.cG.box.rHiR) ^ 2 ≤
      4 * d.cG.box.chiLoR ^ 2 *
        ((1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
          Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)))) :
    acoefHiBox d.cG.box (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j) *
        d.cG.box.rHiR * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 ≤
      2 * (Readout.inputs d.pd d.j).Gam := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hεh := hst.hsmall.epss_le_half
  have hp0 : 0 ≤ 1 + d.cG.box.aPrevR := by linarith only [hp]
  have hsA : (Readout.stageSetup d.pd d.j).inp.sAngle = d.S.sTilt d.P d.N1 d.k (d.j + 1) := by
    change (Readout.inputs d.pd d.j).sAngle =
      (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1)
    rw [ReadoutDict.readout_sTilt_succ]; rfl
  have hsig : (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) = d.S.sigma d.j := by
    rw [frozen_sig_eq]; congr 1; simp [prevIdx]; omega
  have hsl : (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) =
      (Readout.stageSetup d.pd d.j).inp.sAngle := by rfl
  have hσ : 0 < d.S.sigma d.j := hst.hH.sigma_pos d.j (by omega)
  have hs0 : 0 < (Readout.stageSetup d.pd d.j).inp.sAngle := by rw [hsA]; exact hst.sched.sTilt_pos
  have hsε : (Readout.stageSetup d.pd d.j).inp.sAngle ≤ d.epsS := by
    rw [hsA]; exact (sTilt_le_epsS hst).1
  have hsπ : (Readout.stageSetup d.pd d.j).inp.sAngle ≤ Real.pi / 2 := by
    have := Real.pi_gt_three; linarith
  have hsin0 : 0 < Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by have := Real.pi_gt_three; linarith)
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have hNpos : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) := by
    rw [hn, Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]
    change 0 < (Readout.inputs d.pd (n + 1)).Nlay
    unfold LeafData.pd; rw [ReadoutDict.inputs_Nlay]
    exact lt_trans zero_lt_one (one_lt_N_of_pre hst _ (by omega))
  have hΓ : (Readout.inputs d.pd d.j).Gam =
      d.S.sigma d.j * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle := by
    rw [hsA]
    have e : (Readout.inputs d.pd d.j).Gam =
        (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) :=
      (ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j).symm
    rw [e]; rfl
  have hjordan : (Readout.stageSetup d.pd d.j).inp.sAngle ≤
      Real.pi / 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle := by
    have := Real.mul_le_sin hs0.le hsπ
    have hπ : 0 < Real.pi := Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at this
    nlinarith
  obtain ⟨hAη, hnum, hfloorN⟩ := acoef_floor_facts_of_pre hst hidx hTol hz2 hOld haOld hp1
  have hA0' : 0 ≤ |(Readout.stageSetup d.pd d.j).P.A0| +
      HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j) := by
    refine add_nonneg (abs_nonneg _) ?_
    unfold HitsFromBoxes.oldMass
    exact Finset.sum_nonneg fun k _ ↦ by positivity
  have hcoef0 : 0 ≤ d.epsS * (3 + 2 * d.cG.box.aOldR) :=
    mul_nonneg hεs.le (by linarith only [haOld])
  have hXpos : 0 < d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle :=
    mul_pos (pow_pos hσ 2) hsin0
  have hsinH : Real.sin (d.cG.box.vthTopHiR * (Readout.stageSetup d.pd d.j).inp.sAngle) ≤
      (1 + (d.cG.box.vthTopHiR - 1) * (Real.pi / 2)) *
        Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle := by
    have h := Real.abs_sin_sub_sin_le
      (d.cG.box.vthTopHiR * (Readout.stageSetup d.pd d.j).inp.sAngle)
      (Readout.stageSetup d.pd d.j).inp.sAngle
    have h' : |d.cG.box.vthTopHiR * (Readout.stageSetup d.pd d.j).inp.sAngle -
        (Readout.stageSetup d.pd d.j).inp.sAngle| =
        (d.cG.box.vthTopHiR - 1) * (Readout.stageSetup d.pd d.j).inp.sAngle := by
      rw [abs_of_nonneg (sub_nonneg.2 (le_mul_of_one_le_left hs0.le hvH1))]; ring
    rw [h'] at h
    have h2 := (abs_le.1 h).2
    have h3 : (d.cG.box.vthTopHiR - 1) * (Readout.stageSetup d.pd d.j).inp.sAngle ≤
        (d.cG.box.vthTopHiR - 1) *
          (Real.pi / 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) :=
      mul_le_mul_of_nonneg_left hjordan (by linarith only [hvH1])
    have e : (1 + (d.cG.box.vthTopHiR - 1) * (Real.pi / 2)) *
        Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle =
        Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle + (d.cG.box.vthTopHiR - 1) *
          (Real.pi / 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) := by ring
    rw [e]; linarith only [h2, h3]
  have hB : (1 + d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
        Real.sin (d.cG.box.vthTopHiR * (Readout.stageSetup d.pd d.j).inp.sAngle) +
      (|(Readout.stageSetup d.pd d.j).P.A0| +
        HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j)) ≤
      ((1 + d.cG.box.aPrevR) * (1 + (d.cG.box.vthTopHiR - 1) * (Real.pi / 2)) +
          Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) *
        (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) := by
    have h1 := mul_le_mul_of_nonneg_left hsinH (mul_nonneg hp0 (sq_nonneg (d.S.sigma d.j)))
    have e : ((1 + d.cG.box.aPrevR) * (1 + (d.cG.box.vthTopHiR - 1) * (Real.pi / 2)) +
          Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) *
        (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) =
        (1 + d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
          ((1 + (d.cG.box.vthTopHiR - 1) * (Real.pi / 2)) *
            Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) +
        Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)) *
          (d.S.sigma d.j ^ 2 * Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle) := by ring
    rw [e]; exact add_le_add h1 hAη
  have hB0 : 0 ≤ (1 + d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
        Real.sin (d.cG.box.vthTopHiR * (Readout.stageSetup d.pd d.j).inp.sAngle) +
      (|(Readout.stageSetup d.pd d.j).P.A0| +
        HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j)) := by
    refine add_nonneg (mul_nonneg (mul_nonneg hp0 (sq_nonneg _)) ?_) hA0'
    have hvs : d.cG.box.vthTopHiR * (Readout.stageSetup d.pd d.j).inp.sAngle ≤ 3 * (1 / 2) :=
      mul_le_mul hvH3 (hsε.trans hεh) hs0.le (by norm_num)
    refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith only [hvH1]) hs0.le) ?_
    have hπ := Real.pi_gt_three; linarith only [hvs, hπ]
  have haBox :
      acoefHiBox d.cG.box (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j) =
      ((1 + d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
          Real.sin (d.cG.box.vthTopHiR * (Readout.stageSetup d.pd d.j).inp.sAngle) +
        (|(Readout.stageSetup d.pd d.j).P.A0| +
          HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j))) /
        ((Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) * d.cG.box.chiLoR) := by
    unfold acoefHiBox; rw [hsig, hsl]; ring
  have hu0 : 0 ≤ (Frozen.ofStage d.cG.cap d.pd d.j).ustar0 := by
    change 0 ≤ Readings.ustar _ _ _ _ _
    unfold Readings.ustar; exact Real.sqrt_nonneg _
  rcases hr0.eq_or_lt with hr | hr
  · rw [← hr, mul_zero, zero_mul, hΓ]; positivity
  have hQ : 0 < (1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
      Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR)) := by
    rw [← not_le]; intro hc
    have h1 : 4 * d.cG.box.chiLoR ^ 2 * _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    have h2 : 0 < (((1 + d.cG.box.aPrevR) * (1 + (d.cG.box.vthTopHiR - 1) * (Real.pi / 2)) +
        Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) * d.cG.box.rHiR) ^ 2 := by positivity
    linarith only [h1, h2, hramp]
  have hnum0 : 0 < (1 - d.cG.box.aPrevR) * d.S.sigma d.j ^ 2 *
      Real.sin (d.cG.box.vthTopLoR * (Readout.stageSetup d.pd d.j).inp.sAngle) -
      (|(Readout.stageSetup d.pd d.j).P.A0| +
        HitsFromBoxes.oldMass d.cG.box (Frozen.ofStage d.cG.cap d.pd d.j)) :=
    lt_of_lt_of_le (mul_pos hQ hXpos) hnum
  have hu := ustar0_le_of_pre hst hidx (div_pos hnum0 hNpos) hfloorN
  rw [haBox, hΓ]
  exact gfbRest_ramp_real hσ hsin0 hNpos hchi hr.le hQ hB0 hB hnum hu0 hu hramp

/-- Under the sub-standing, the growth box edges are those chosen from the letters. -/
private theorem gfbSide_box_eq {d : LeafData} (hst : SubStanding d) :
    d.cG.box = Consts.ofLetters d.W d.L d.P d.eps d.epsS := by
  rw [hst.hcGeq]; rfl

/-- Under the sub-standing, the stage index at `tIn j` is `j`. -/
theorem gfbSide_idx {d : LeafData} (hst : SubStanding d) :
    Readout.stageIndex d.pd (Readout.tIn d.pd d.j) = d.j :=
  (hst.idx d.j (Nat.lt_succ_self _)).2

/-- Under the sub-standing, the old amplitudes at planting satisfy `OldAmpsAtPlanting`. -/
theorem gfbSide_oldAmps {d : LeafData} (hst : SubStanding d) : OldAmpsAtPlanting d :=
  oldAmpsAtPlanting_of_pre hst.pre
    (oldAmps_lines_of_pre hst.pre hst.hL hst.hDom (by rw [gfbSide_box_eq hst]; rfl))
    hst.hL.kARate_pos.le

/-- Under the sub-standing, `1 + varthetaUpTol ≤ Cvth`. -/
theorem gfbSide_Cvth {d : LeafData} (hst : SubStanding d) : 1 + d.C.varthetaUpTol ≤ d.W.Cvth := by
  rw [hst.hCdef]; exact hst.hsmall.vartheta_window.2

end GrowthFactsBRestOfStanding
end StageAux
end Skeleton
end AffineCore
