/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Design.Statement.Windows
import AffineCore.Skeleton.Statement.StageAnalysis.HypShape
public import AffineCore.Skeleton.Statement.StageAnalysis.Letters
import AffineCore.Design.Statement.Protocol.Instance
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
public import AffineCore.Skeleton.Framework.StageAux.GrowthRates
public import AffineCore.Skeleton.Framework.StageAux.BlendCaps
public import AffineCore.Skeleton.Framework.StageAux.SteerAcoefState
public import AffineCore.Skeleton.Framework.StageAux.RecoverBPampBoxes
public import AffineCore.Skeleton.Framework.StageAux.HitsFromBoxes
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
# Fact bundles for the boxes of a generic stage

The hypotheses that the generic box leaves need, grouped in bundles. `Adequate` lists the conditions
on the growth box constants themselves. Each other bundle comes in two halves: `A`, inequalities
between the constants and letters, and `B`, facts about the protocol at stage `j` (planting data,
times, scales, starting values). `GrowthFacts` serves the growth boxes, `InitBSFacts` the starting
states of the blend and steer boxes, `SteerPampFacts` the amplitude boxes of the steer, `HitsGap`
the hit of the target with a margin, `SteerDataFacts` the data of the steer model, and `Us0Facts`
the planted growing-mode slope. The definitions `acoefHiBox`, `topRateBox`,
`HitsFromBoxes.acoefLoPoint` and `RecoverBPampBoxes.acoefHiBlend` are the coefficient bounds that
appear in them. The bundles are proved in the `*OfLetters` and `*OfStanding` modules.
-/

public section

noncomputable section

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthAdequate

open BoxesGrowth

/-- Conditions on the growth box constants: strict bands, `taMaxCoef > 0`, the recovered previous
tilt and vorticity edges zero, the relative tilt and old vorticity edges in range, the top length
box inside `confining`, and the tolerances below one. -/
structure Adequate (cG : GrowthBoxConsts) (W : StageWindows)
    (C : StageAnalysis.HypConsts) : Prop where

  /-- The recovered growth boxes satisfy the strict-inside conditions. -/
  strict : cG.box.Strict

  /-- The coefficient of the growth-time cap is positive. -/
  taMaxCoef_pos : 0 < cG.cap.taMaxCoef

  /-- The recovered previous-tilt coefficient is zero. -/
  phiPrevR_zero : cG.box.phiPrevR = 0

  /-- The recovered negative allowance for the previous vorticity is zero. -/
  OmPrevLoR_zero : cG.box.OmPrevLoR = 0
  /-- The recovered upper bound for the previous vorticity is zero. -/
  OmPrevHiR_zero : cG.box.OmPrevHiR = 0

  /-- The recovered lower coefficient of the newest relative tilt is nonnegative. -/
  vthTopLoR_nonneg : 0 ≤ cG.box.vthTopLoR

  /-- The landed gradient-ratio tolerance is at most one. -/
  b1_aTolLand_le_one : C.aTolLand ≤ 1

  /-- The recovered slope-ratio interval contains the planted value one. -/
  slopeRatio_planting : cG.box.rLoR ≤ 1 ∧ 1 ≤ cG.box.rHiR

  /-- The assumed lower coefficient of the older relative tilts is nonnegative. -/
  b1_vthOldLo_nonneg : 0 ≤ cG.box.vthOldLoA
  /-- The assumed upper coefficient of the older relative tilts is nonnegative. -/
  b1_vthOldHi_nonneg : 0 ≤ cG.box.vthOldHiA
  /-- The assumed lower coefficient of the newest relative tilt is nonnegative. -/
  b1_vthTopLoA_nonneg : 0 ≤ cG.box.vthTopLoA
  /-- The recovered upper relative-tilt coefficient is at least one. -/
  b1_vthTopHiR_one_le : 1 ≤ cG.box.vthTopHiR
  /-- The recovered lower relative-tilt coefficient is at most one. -/
  b1_vthTopLoR_le_one : cG.box.vthTopLoR ≤ 1
  /-- The recovered steering-scale coefficient of the newest tilt is nonnegative. -/
  b1_phiTopR1_nonneg : 0 ≤ cG.box.phiTopR1
  /-- The recovered stage-tilt coefficient of the newest tilt is at least one. -/
  b1_phiTopR2_one_le : 1 ≤ cG.box.phiTopR2
  /-- The assumed lower coefficient of the older vorticities is nonnegative. -/
  b1_OmOldLoA_nonneg : 0 ≤ cG.box.OmOldLoA

  /-- The older-vorticity cap contains both assumed vorticity edges. -/
  b1_omOld_le_cap : max |cG.box.OmOldLoA| |cG.box.OmOldHiA| ≤ cG.cap.OmOldCoef
  /-- The older-layer amplitude cap coefficient is at least one. -/
  b1_thetaOld_one_le : 1 ≤ cG.cap.ThetaOldCoef
  /-- The assumed newest-length floor lies above the common compact-set floor. -/
  b1_top_lenLo : cG.box.lenLoC ≤ cG.box.chiLoA
  /-- The assumed newest-length ceiling lies below the common compact-set ceiling. -/
  b1_top_lenHi : cG.box.chiHiA ≤ cG.box.lenHiC
  /-- The induction hypothesis has a positive covector-length floor. -/
  b1_lenLo_pos : 0 < C.lenLo

  /-- The assumed steering-angle tolerance is at most one. -/
  b1c_psiTol_le_one : cG.box.psiTolA ≤ 1
  /-- The induction flow-map constant is nonnegative. -/
  b1c_CK_nonneg : 0 ≤ C.CK
  /-- The assumed gradient-ratio tolerance for older layers is nonnegative. -/
  b1c_aOldA_nonneg : 0 ≤ cG.box.aOldA
  /-- The assumed gradient-ratio tolerance for older layers is smaller than one. -/
  b1c_aOldA_lt_one : cG.box.aOldA < 1
  /-- The assumed newest-covector length floor is positive. -/
  b1c_chiLoA_pos : 0 < cG.box.chiLoA

  /-- The compact-set vertical-component floor is at least one eighth. -/
  z2C_eighth : (1 / 8 : ℝ) ≤ cG.box.z2C
  /-- The assumed previous-layer gradient-ratio tolerance is nonnegative. -/
  b1c_aPrevA_nonneg : 0 ≤ cG.box.aPrevA
  /-- The assumed slope-ratio tolerance is smaller than one. -/
  b1c_slopeMu_lt_one : cG.box.slopeMu < 1

/-- Upper bound for `acoef` of the new layer in the growth boxes: the previous gradient times the
sine of the largest relative tilt, plus `|A0|` and the old mass, over `N chiLoR`. -/
@[expose] def acoefHiBox (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n) : ℝ :=
  ((1 + c.aPrevR) * F.sig (prevIdx n) ^ 2 * Real.sin (c.vthTopHiR * F.s (Fin.last n)) + |P.A0| +
    HitsFromBoxes.oldMass c F) /
    (P.Nlay (Fin.last n) * c.chiLoR)

/-- Upper bound for the growth rate `a · slope` of the new layer in the growth boxes, the ceiling of
`acoef` times the largest slope `(1 + slopeMu) u*₀`. -/
@[expose] def topRateBox (cG : GrowthBoxConsts) (pd : Protocol.ProtocolData) (j : ℕ) : ℝ :=
  ((Protocol.Readout.stageSetup pd j).P.A0 +
      (∑ k : Fin (j + 1), if k < prevIdx j then
        1 * ((1 + cG.box.aOldA) * Protocol.Readout.sigma pd k.val ^ 2) else 0) +
      (1 + cG.box.aPrevA) * Protocol.Readout.sigma pd (j - 1) ^ 2 *
        Real.sin (cG.box.vthTopHiA * Protocol.Readout.tiltS pd j)) /
    ((Protocol.Readout.stageSetup pd j).P.Nlay (Fin.last j) * cG.box.chiLoA) *
    ((1 + cG.box.slopeMu) * (Frozen.ofStage cG.cap pd j).ustar0)

/-- Letter-side facts of the growth boxes: caps on `ψ` and the frame norms, the length window around
one, positive floors, old amplitude and vorticity caps, the `chi` window and the previous gradient
tolerance. -/
structure GrowthFactsA (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts) (cG : GrowthBoxConsts) (j : ℕ) : Prop where
  /-- The growth compact-set angle cap contains the induction angle cap. -/
  psiCap : C.psiMax ≤ cG.box.psiCap
  /-- The flow-map cap of the first layer is at least one. -/
  normCapOne : 1 ≤ cG.cap.normCapOne
  /-- The later-layer flow-map cap dominates the induction norm coefficient. -/
  normCapCoef : C.CK ≤ cG.cap.normCapCoef
  /-- The growth compact-set length floor lies below the induction length floor. -/
  lenLo : cG.box.lenLoC ≤ C.lenLo
  /-- The growth compact-set length floor is at most one. -/
  lenLo_one : cG.box.lenLoC ≤ 1
  /-- The growth compact-set length ceiling lies above the induction length ceiling. -/
  lenHi : C.lenHi ≤ cG.box.lenHiC
  /-- The growth compact-set length ceiling is at least one. -/
  lenHi_one : 1 ≤ cG.box.lenHiC
  /-- The induction vertical-component floor is positive. -/
  zeta2Floor_pos : 0 < C.zeta2Floor
  /-- The induction covector-length floor is nonnegative. -/
  lenLo_nonneg : 0 ≤ C.lenLo
  /-- The older-layer amplitude cap coefficient is at least one. -/
  ThetaOld : 1 ≤ cG.cap.ThetaOldCoef
  /-- The older-vorticity cap includes the induction lower landing bound. -/
  OmegaCap_lo : -cG.cap.OmOldCoef ≤ C.OmegaLandLo
  /-- The older-vorticity cap coefficient is nonnegative. -/
  OmegaCap_nonneg : 0 ≤ cG.cap.OmOldCoef
  /-- The recovered newest-length lower edge permits unit initial length. -/
  chi_lo : cG.box.chiLoR ≤ 1
  /-- The recovered newest-length upper edge permits unit initial length. -/
  chi_hi : 1 ≤ cG.box.chiHiR
  /-- The recovered previous-gradient tolerance contains the landing tolerance. -/
  aPrev : C.aTolLand ≤ cG.box.aPrevR
  /-- The recovered previous-gradient tolerance is nonnegative. -/
  aPrev_nonneg : 0 ≤ cG.box.aPrevR
  /-- The recovered older-vorticity lower coefficient permits the landing bound. -/
  OmOld_lo : cG.box.OmOldLoR ≤ C.OmegaLandLo
  /-- The induction landing tolerance is nonnegative. -/
  aTolLand_nonneg : 0 ≤ C.aTolLand
  /-- The recovered lower logarithmic-length drift permits zero drift. -/
  b1_rhoDrift_floor_nonpos : cG.box.rhoDriftLoR ≤ 0

/-- Stage-side facts of the growth boxes at stage `j`: thresholds below the box edges, positive
frequency, the seed below the target, the growth time fit, tilt and frame bounds at planting, the
starting values inside the recovered bands, and the drift rates that the recoveries absorb. -/
structure GrowthFactsB (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts) (cG : GrowthBoxConsts) (j : ℕ) : Prop where
  /-- The length threshold lies strictly below the compact-set floor. -/
  thLenLo_lt : (Protocol.protocolData W.CS P N1 k).th.lenLo < cG.box.lenLoC
  /-- The vertical-component threshold lies strictly below the compact-set floor. -/
  thZ2Lo_lt : (Protocol.protocolData W.CS P N1 k).th.z2Lo < cG.box.z2C
  /-- The frequency of the newest layer is positive. -/
  nlay_pos :
    0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P.Nlay (Fin.last j)
  /-- The previous absolute-tilt allowance fits the newest relative-tilt floor. -/
  tilt_letters : cG.box.phiPrevR *
    (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).varpi ≤
    cG.box.vthTopLoR * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s (Fin.last j)
  /-- The planted newest-layer amplitude is strictly negative. -/
  seed_neg : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.seed < 0
  /-- The magnitude of the seed is strictly below the growth target. -/
  seed_lt_target : -(Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.seed <
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.target
  /-- The growth-time allowance is nonnegative. -/
  taMax_nonneg : 0 ≤ taMaxG cG (Protocol.protocolData W.CS P N1 k) j
  /-- The growth-time allowance fits before the stage horizon. -/
  taMax_fit : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tin +
      taMaxG cG (Protocol.protocolData W.CS P N1 k) j ≤
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).thor
  /-- A gain margin leaves room for growth within the protocol stage-time allowance. -/
  fit : ∃ ε : ℝ, ε < 1 ∧
    (1 - ε) * (logGain P N1 k (j + 1) * (Protocol.readout W P N1 k).sigma (j - 1)) ≤
      (Protocol.readout W P N1 k).Gam P N1 k (j + 1) ∧
    cG.cap.taMaxCoef * logGain P N1 k (j + 1) + 2 + 1 / logGain P N1 k (j + 1) ≤
      W.CS * (1 - ε) * logGain P N1 k (j + 1)
  /-- A gain margin leaves room for growth within the induction stage-length bound. -/
  stageLen : ∃ ε : ℝ, ε < 1 ∧
    (1 - ε) * (logGain P N1 k (j + 1) * (Protocol.readout W P N1 k).sigma (j - 1)) ≤
      (Protocol.readout W P N1 k).Gam P N1 k (j + 1) ∧
    cG.cap.taMaxCoef * logGain P N1 k (j + 1) + 2 + 1 / logGain P N1 k (j + 1) ≤
      C.lenStage * (1 - ε) * logGain P N1 k (j + 1)
  /-- The newest tilt is at most the flow-map cap coefficient. -/
  normCap_top : Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) j ≤ cG.cap.normCapCoef
  /-- Every tilt scale through the current stage is positive. -/
  tiltS_pos : ∀ i, i ≤ j → 0 < Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) i
  /-- The planted older covectors clear the vertical-component floor. -/
  z2_plant : ∀ i : Fin (j + 1), i.val + 1 ≤ j →
    cG.box.z2C ≤ C.lenLo * Real.cos
      (C.phiPast * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (i.val + 1))
  /-- The older planting-angle bound is at most pi. -/
  phiPast_tilt_le_pi : ∀ i : Fin (j + 1), i.val + 1 ≤ j →
    C.phiPast * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (i.val + 1) ≤ Real.pi
  /-- The planted newest unit covector clears the vertical-component floor. -/
  z2_top : cG.box.z2C ≤ Real.cos (Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) j)
  /-- The magnitude of the newest seed fits its frozen amplitude cap. -/
  ThetaTop : |(Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).seed| ≤
    (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).ThetaCap (Fin.last j)
  /-- The magnitude of the newest initial vorticity fits its frozen cap. -/
  OmegaTop : |(Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).x0.Omega
    (Fin.last j)| ≤
    (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).OmegaCap (Fin.last j)
  /-- The older landing vorticity plus accumulated drift fits the frozen cap. -/
  OmegaCap_hi : ∀ q, 1 ≤ q → q ≤ j - 1 →
    C.OmegaLandHi * (Protocol.readout W P N1 k).sigma q +
      C.omegaRate (Protocol.readout W P N1 k).sigma ((Protocol.readout W P N1 k).sTilt P N1 k) q *
        ((Protocol.readout W P N1 k).tIn (j + 1) - (Protocol.readout W P N1 k).tB (q + 1)) ≤
      cG.cap.OmOldCoef * (Protocol.readout W P N1 k).sigma q
  /-- The recovered absolute-tilt allowance for the previous layer is nonnegative. -/
  phiPrev : 0 ≤ cG.box.phiPrevR *
    ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).Lam *
      (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).sAngle)
  /-- The planted newest tilt lies above its recovered absolute-angle lower edge. -/
  phiTop_lo : -(cG.box.phiTopR1 *
      ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).Lam *
        (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).sAngle) +
      cG.box.phiTopR2 * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) j) ≤
    Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) j
  /-- The planted newest tilt lies below its recovered absolute-angle upper edge. -/
  phiTop_hi : Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) j ≤
    cG.box.phiTopR1 *
      ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).Lam *
        (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).sAngle) +
      cG.box.phiTopR2 * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) j
  /-- The newest tilt lies between minus pi over two and pi over two. -/
  tiltS_top_range : -(Real.pi / 2) ≤ Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) j ∧
    Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) j ≤ Real.pi / 2
  /-- The planted newest tilt lies above its recovered relative-tilt lower edge. -/
  vthTop_lo : cG.box.vthTopLoR * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) j ≤
    Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) j
  /-- The planted newest tilt lies below its recovered relative-tilt upper edge. -/
  vthTop_hi : Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) j ≤
    cG.box.vthTopHiR * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) j
  /-- The recovered negative-vorticity allowance permits zero initial vorticity. -/
  OmPrev_lo : 0 ≤ cG.box.OmPrevLoR * Protocol.Readout.sigma
    (Protocol.protocolData W.CS P N1 k) (j - 1)
  /-- The recovered upper-vorticity allowance permits zero initial vorticity. -/
  OmPrev_hi : 0 ≤ cG.box.OmPrevHiR * Protocol.Readout.sigma
    (Protocol.protocolData W.CS P N1 k) (j - 1)
  /-- The recovered logarithmic-length lower drift permits zero initial drift. -/
  rhoDrift_lo : cG.box.rhoDriftLoR * Protocol.Readout.tiltS
    (Protocol.protocolData W.CS P N1 k) (j - 1) ≤ 0
  /-- The recovered logarithmic-length upper drift permits zero initial drift. -/
  rhoDrift_hi : 0 ≤ cG.box.rhoDriftHiR * Protocol.Readout.tiltS
    (Protocol.protocolData W.CS P N1 k) (j - 1)
  /-- The older landing vorticity plus drift fits the recovered vorticity edge. -/
  OmOld_hi : ∀ q, 1 ≤ q → q ≤ j - 1 →
    C.OmegaLandHi * (Protocol.readout W P N1 k).sigma q +
      C.omegaRate (Protocol.readout W P N1 k).sigma ((Protocol.readout W P N1 k).sTilt P N1 k) q *
        ((Protocol.readout W P N1 k).tIn (j + 1) - (Protocol.readout W P N1 k).tB (q + 1)) ≤
      cG.box.OmOldHiR * (Protocol.readout W P N1 k).sigma q
  /-- The older landing gradient error plus drift fits the recovered tolerance. -/
  aOld : ∀ q, 1 ≤ q → q ≤ j - 1 →
    C.aTolLand + C.aRate (Protocol.readout W P N1 k).sigma
      ((Protocol.readout W P N1 k).sTilt P N1 k) q *
        ((Protocol.readout W P N1 k).tIn (j + 1) - (Protocol.readout W P N1 k).tB q) ≤ cG.box.aOldR
  /-- The first layer tilt lies above its recovered relative-tilt lower edge. -/
  vthOld_one_lo : cG.box.vthOldLoR * Protocol.Readout.tiltS
    (Protocol.protocolData W.CS P N1 k) 0 ≤ P.sStar
  /-- The first layer tilt lies below its recovered relative-tilt upper edge. -/
  vthOld_one_hi : P.sStar ≤
    cG.box.vthOldHiR * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) 0
  /-- The later older layers fit the recovered upper relative-tilt edge. -/
  vthOld_hi : ∀ q, 2 ≤ q → q ≤ j →
    (1 + C.varthetaUpTol) * (Protocol.readout W P N1 k).sTilt P N1 k q ≤
      cG.box.vthOldHiR * (Protocol.readout W P N1 k).sTilt P N1 k q
  /-- The landed older tilts retain the recovered lower edge after exponential loss. -/
  vthOld_lo : ∀ q, 2 ≤ q → q ≤ j →
    cG.box.vthOldLoR * (Protocol.readout W P N1 k).sTilt P N1 k q ≤
      C.varthetaLandLo * (Protocol.readout W P N1 k).sTilt P N1 k q *
        Real.exp
          (-((C.c1 * (Protocol.readout W P N1 k).sigma (q - 1) *
            (Protocol.readout W P N1 k).sTilt P N1 k q +
          (if 3 ≤ q then C.c2 * (Protocol.readout W P N1 k).sTilt P N1 k (q - 1) *
            (Protocol.readout W P N1 k).sigma (q - 2) else 0)) *
          ((Protocol.readout W P N1 k).tIn (j + 1) - (Protocol.readout W P N1 k).tB q)))
  /-- The planted growing-mode slope is positive. -/
  ustar0_pos : 0 < (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).ustar0
  /-- The planted steering angle lies above its recovered lower edge. -/
  psi_planting_lo : (1 - cG.box.psiTolR) *
    BoxesGrowth.sOne (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j) ≤
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).x0.psi
  /-- The planted steering angle lies below its recovered upper edge. -/
  psi_planting_hi : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).x0.psi ≤
    (1 + cG.box.psiTolR) * BoxesGrowth.sOne
      (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j)
  /-- From stage two, the previous gradient-ratio growth fits its upper edge. -/
  b1_aratioPrev_hi : 2 ≤ j →
    Real.exp (cG.box.rhoDriftHiA * Protocol.Readout.tiltS
      (Protocol.protocolData W.CS P N1 k) (j - 1)) ≤
      1 + cG.box.aPrevR
  /-- From stage two, the previous gradient-ratio loss fits its lower edge. -/
  b1_aratioPrev_lo : 2 ≤ j →
    1 - cG.box.aPrevR ≤
      (1 - C.aTolLand) *
        Real.exp (cG.box.rhoDriftLoA * Protocol.Readout.tiltS
          (Protocol.protocolData W.CS P N1 k) (j - 1))
  /-- The older-angle upper bounds are strictly below pi over two. -/
  b1_tilt_lt : ∀ kk : Fin (j + 1), kk ≤ BoxesGrowth.prevIdx j →
    cG.box.phiPrevA * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).varpi +
      GrowthRates.oldTiltSum cG (Protocol.protocolData W.CS P N1 k) j kk < Real.pi / 2
  /-- The previous logarithmic-length rate times the horizon fits its upper drift allowance. -/
  b1_rhoDrift_rate_hi :
    GrowthRates.rhoPrevRate cG (Protocol.protocolData W.CS P N1 k) j *
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.horizon ≤
      cG.box.rhoDriftHiR * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (j - 1)
  /-- The accumulated newest relative-tilt loss fits its recovered margin. -/
  b1_vthTop_drift :
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).thor -
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tin) *
      (∑ kk : Fin (j + 1), if kk.val < j - 1 then
        cG.box.OmOldHiA * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).sig kk *
          (2 * GrowthRates.oldTiltSum cG (Protocol.protocolData W.CS P N1 k) j kk +
            cG.box.vthTopHiA * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s
              (Fin.last j)) *
          (cG.box.vthTopHiA * (Frozen.ofStage cG.cap
            (Protocol.protocolData W.CS P N1 k) j).s (Fin.last j))
        else 0) ≤
      (1 - cG.box.vthTopLoR) * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s
            (Fin.last j)
  /-- Each older-to-newest angle bound is at most pi over two. -/
  b1_chart_top : ∀ kk : Fin (j + 1), kk.val < j - 1 →
    GrowthRates.oldTiltSum cG (Protocol.protocolData W.CS P N1 k) j kk +
            cG.box.vthTopHiA * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s
            (Fin.last j) ≤
      Real.pi / 2
  /-- Exponential newest-length growth fits its recovered upper edge. -/
  b1_chi_hi :
    Real.exp (GrowthRates.chiRate cG (Protocol.protocolData W.CS P N1 k) j *
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.horizon) ≤
            cG.box.chiHiR
  /-- Exponential newest-length loss fits its recovered lower edge. -/
  b1_chi_lo :
    cG.box.chiLoR ≤
            Real.exp (-(GrowthRates.chiRate cG (Protocol.protocolData W.CS P N1 k) j *
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.horizon))
  /-- Older covector lengths retain the compact-set floor after exponential loss. -/
  b1_zeta_lo : ∀ i : Fin (j + 1), i ≤ BoxesGrowth.prevIdx j →
    cG.box.lenLoC ≤ C.lenLo *
            Real.exp (-(GrowthRates.rhoRateAt cG (Protocol.protocolData W.CS P N1 k) j i *
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.horizon))
  /-- Older covector lengths stay below the compact-set ceiling after growth. -/
  b1_zeta_hi : ∀ i : Fin (j + 1), i ≤ BoxesGrowth.prevIdx j →
    C.lenHi * Real.exp (GrowthRates.rhoRateAt cG (Protocol.protocolData W.CS P N1 k) j i *
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.horizon) ≤
            cG.box.lenHiC
  /-- The older length and angle bounds retain the vertical-component floor. -/
  b1_zeta_z2 : ∀ i : Fin (j + 1), i ≤ BoxesGrowth.prevIdx j →
    cG.box.z2C ≤ C.lenLo * Real.exp
            (-(GrowthRates.rhoRateAt cG (Protocol.protocolData W.CS P N1 k) j i *
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.horizon)) *
      Real.cos (cG.box.phiPrevA *
            (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).varpi +
            GrowthRates.oldTiltSum cG (Protocol.protocolData W.CS P N1 k) j i)
  /-- The newest absolute-angle bound is strictly smaller than pi over two. -/
  b1_top_tilt_lt : cG.box.phiTopA1 *
            (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).varpi +
            cG.box.phiTopA2 * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s
            (Fin.last j) < Real.pi / 2
  /-- The newest length and angle bounds retain the vertical-component floor. -/
  b1_top_z2 : cG.box.z2C ≤ cG.box.chiLoA *
            Real.cos (cG.box.phiTopA1 *
              (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).varpi +
              cG.box.phiTopA2 * (Frozen.ofStage cG.cap
                (Protocol.protocolData W.CS P N1 k) j).s (Fin.last j))
  /-- The upper amplitude-growth rate is at most twice the stage clock rate. -/
  ramp_rate :
            acoefHiBox cG.box (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P
            (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j) * cG.box.rHiR *
            (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).ustar0 ≤
            2 * (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).Gam
  /-- Multiplying the seed magnitude by exp two still leaves it below the target. -/
  ramp_gap : (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).seedAmp * Real.exp 2 <
            (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).target
  /-- The initial steering angle leaves the full lower drift margin. -/
  psi_drift_lo : (1 - cG.box.psiTolR) *
            BoxesGrowth.sOne (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j) +
            GrowthRates.psiRateFine cG (Protocol.protocolData W.CS P N1 k) j *
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).thor -
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tin) ≤
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).x0.psi
  /-- The initial steering angle leaves the full upper drift margin. -/
  psi_drift_hi : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).x0.psi +
            GrowthRates.psiRateFine cG (Protocol.protocolData W.CS P N1 k) j *
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).thor -
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tin) ≤
    (1 + cG.box.psiTolR) * BoxesGrowth.sOne
            (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j)
  /-- The assumed steering-angle band fits the absolute-angle cap. -/
  b1c_psiCap : (1 + cG.box.psiTolA) *
            BoxesGrowth.sOne (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j) ≤
            cG.box.psiCap
  /-- Older flow-map norms remain below their caps after exponential growth. -/
  b1c_norm_below : ∀ i : Fin (j + 1), i ≤ prevIdx j →
    (if i.val + 1 ≤
            1 then
            (1 : ℝ) else C.CK / Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) i.val) *
        Real.exp (GrowthRates.normRateAt cG (Protocol.protocolData W.CS P N1 k) j i *
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.horizon) ≤
            (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).normCap i
  /-- The newest flow-map norm remains below its cap after exponential growth. -/
  b1c_norm_top :
            Real.exp (GrowthRates.normRateAt cG (Protocol.protocolData W.CS P N1 k) j (Fin.last j) *
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.horizon) ≤
            (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).normCap (Fin.last j)
  /-- The older amplitude-growth factors fit their common cap. -/
  b1c_thetaOldFine_cap : ∀ i : Fin (j + 1), i < prevIdx j →
    Real.exp (GrowthRates.thetaOldRateFine cG (Protocol.protocolData W.CS P N1 k) j i *
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.horizon) ≤
            cG.cap.ThetaOldCoef
  /-- The newest amplitude-growth factor fits its prescribed exponential cap. -/
  b1c_top_theta : Real.exp (topRateBox cG (Protocol.protocolData W.CS P N1 k) j *
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.horizon) ≤
    Real.exp (cG.cap.ThetaTopCoef *
            (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).Gam *
            (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).horizon)
  /-- The upper newest slope fits the vorticity cap in frequency-clock units. -/
  b1c_top_omega : (1 + cG.box.slopeMu) *
            (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).ustar0 ≤
    cG.cap.OmTopCoef * (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).Nlay /
            Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k) (j - 1)

/-- Both halves of the growth facts. -/
structure GrowthFacts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts)
    (cG : GrowthBoxConsts) (j : ℕ) : Prop
    extends GrowthFactsA W P N1 k C cG j, GrowthFactsB W P N1 k C cG j

/-- Letter-side facts for the starting states of the blend (`b_`) and steer (`s_`) boxes. -/
structure InitBSFactsA (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (cG : GrowthBoxConsts) (cB : BoxesGeneric.BlendBoxConsts) (cS : BoxesGeneric.SteerBoxConsts)
    (j : ℕ) : Prop where
  /-- The recovered blend amplitude-factor interval contains one. -/
  b_pTop : cB.pTopLoR ≤ 1 ∧ 1 ≤ cB.pTopHiR
  /-- The blend angle cap contains the growth angle cap. -/
  b_psiCap : cG.box.psiCap ≤ cB.conf.psiMax
  /-- The blend length floor lies below the growth compact-set floor. -/
  b_lenLo : cB.conf.lenLo ≤ cG.box.lenLoC
  /-- The blend length ceiling lies above the growth compact-set ceiling. -/
  b_lenHi : cG.box.lenHiC ≤ cB.conf.lenHi
  /-- The blend vertical-component floor lies below the growth floor. -/
  b_z2 : cB.conf.z2Lo ≤ cG.box.z2C
  /-- The recovered newest logarithmic-length drift allowance is nonnegative. -/
  b_rhoTopDrift : 0 ≤ cB.rhoTopDriftR
  /-- The recovered previous logarithmic-length drift is nonnegative. -/
  b_rhoDriftPrevR_nonneg : 0 ≤ cB.carried.rhoDriftPrevR
  /-- The blend tolerance contains the recovered previous gradient-ratio error. -/
  b_aPrev : cG.box.aPrevR ≤ cB.carried.aPrevTolR
  /-- The blend tolerance contains the recovered older gradient-ratio error. -/
  b_aOld : cG.box.aOldR ≤ cB.carried.aOldTolR
  /-- The recovered steering amplitude-factor band contains the blend band. -/
  s_pTop : cS.pTopLoR ≤ cB.pTopLoR ∧ cB.pTopHiR ≤ cS.pTopHiR
  /-- The steering angle cap contains the blend angle cap. -/
  s_psiMax : cB.conf.psiMax ≤ cS.conf.psiMax
  /-- The steering length floor lies below the blend length floor. -/
  s_lenLo : cS.conf.lenLo ≤ cB.conf.lenLo
  /-- The steering length ceiling lies above the blend length ceiling. -/
  s_lenHi : cB.conf.lenHi ≤ cS.conf.lenHi
  /-- The steering vertical-component floor lies below the blend floor. -/
  s_z2 : cS.conf.z2Lo ≤ cB.conf.z2Lo
  /-- The blend compact-set length floor is positive. -/
  s_lenLo_pos : 0 < cB.conf.lenLo
  /-- The recovered newest growth-length floor is positive. -/
  s_chiLo_pos : 0 < cG.box.chiLoR
  /-- The newest length after blend loss clears the steering lower edge. -/
  s_lenTop_lo : cS.lenLoR ≤ cG.box.chiLoR * Real.exp (-cB.rhoTopDriftR)
  /-- The newest length after blend growth fits the steering upper edge. -/
  s_lenTop_hi : cG.box.chiHiR * Real.exp cB.rhoTopDriftR ≤ cS.lenHiR
  /-- The steering previous-length drift band contains the blend band. -/
  s_rhoDriftPrev : cB.carried.rhoDriftPrevR ≤ cS.carried.rhoDriftPrevR
  /-- The steering previous gradient-ratio tolerance contains the blend tolerance. -/
  s_aPrev : cB.carried.aPrevTolR ≤ cS.carried.aPrevTolR
  /-- The recovered steering length-ratio interval contains one. -/
  s_chiRat : cS.chiRatLoR ≤ 1 ∧ 1 ≤ cS.chiRatHiR
  /-- The recovered sharp steering length-ratio interval contains one. -/
  s_chiSharp : cS.chiSharpLoR ≤ 1 ∧ 1 ≤ cS.chiSharpHiR
  /-- The recovered normalized-shear lower edge permits the negative blend bound. -/
  s_w_lo : cS.wLoR ≤ -cB.omPrevR
  /-- The recovered normalized-shear upper edge permits the blend bound. -/
  s_w_hi : cB.omPrevR ≤ cS.wHiR
  /-- The sharp normalized-shear lower edge permits the negative blend bound. -/
  s_wSharp_lo : cS.wSharpLoR ≤ -cB.omPrevR
  /-- The steering older gradient-ratio tolerance contains the blend tolerance. -/
  s_aOld : cB.carried.aOldTolR ≤ cS.carried.aOldTolR
  /-- The blend slope-ratio lower edge lies below the recovered growth lower edge. -/
  b_rLo : cB.rLoR ≤ cG.box.rLoR
  /-- The blend slope-ratio upper edge lies above the recovered growth upper edge. -/
  b_rHi : cG.box.rHiR ≤ cB.rHiR
  /-- The blend lower absolute-tilt edge allows relative and previous drifts. -/
  b1_phiTop_lo_drift : cB.phiTopLoR ≤ cG.box.vthTopLoR - cB.vthTopDriftR - cB.phiPrevR
  /-- The blend upper absolute-tilt edge allows relative and previous drifts. -/
  b1_phiTop_hi_drift : cG.box.vthTopHiR + cB.vthTopDriftR + cB.phiPrevR ≤ cB.phiTopHiR
  /-- The blend previous-vorticity cap allows the growth edge and tilt drift. -/
  b1_omPrev_drift : max cG.box.OmPrevLoR cG.box.OmPrevHiR +
    2 * (1 + cB.carried.aPrevTolA) * cB.phiPrevR ≤
    cB.omPrevR
  /-- The assumed sharp steering length-ratio floor is positive. -/
  a3_chiSharpLoA_pos : 0 < cS.chiSharpLoA
  /-- The sharp length-ratio loss still clears the recovered steering length floor. -/
  s_len_lo : cS.lenLoR ≤ cS.chiSharpLoA * (cG.box.chiLoR * Real.exp (-cB.rhoTopDriftR))
  /-- The sharp length-ratio growth still fits the recovered steering length ceiling. -/
  s_len_hi : cS.chiSharpHiA * (cG.box.chiHiR * Real.exp cB.rhoTopDriftR) ≤ cS.lenHiR
  /-- The assumed blend previous gradient-ratio tolerance is below one. -/
  b1_aPrevTolA_lt_one : cB.carried.aPrevTolA < 1
  /-- The assumed blend older gradient-ratio tolerance is at most one. -/
  b1_aOldTolA_le_one : cB.carried.aOldTolA ≤ 1
  /-- The previous-angle and relative-tilt allowances fit the growth lower edge. -/
  rb_phi_le : cB.phiPrevA + cB.vthTopDriftA ≤ cG.box.vthTopLoR
  /-- The assumed blend previous gradient-ratio tolerance is at most one. -/
  rb_aPrevTolA_le_one : cB.carried.aPrevTolA ≤ 1
  /-- The recovered blend amplitude-factor floor permits its initial value. -/
  rb_pTopLoR_le_one : cB.pTopLoR ≤ 1
  /-- The blend upper slope-ratio factor is nonnegative. -/
  rb_slopeMu_nonneg : 0 ≤ 1 + cB.slopeMu
  /-- The recovered steering length floor is at least one half. -/
  s_lenLoR_half : 1 / 2 ≤ cS.lenLoR
  /-- The recovered steering amplitude-factor floor is positive. -/
  s_pTopLoR_pos : 0 < cS.pTopLoR

/-- Stage-side facts for the starting states of the blend and steer boxes: times, frames,
amplitudes, tilts and vorticities at `ta` and `t1` inside the recovered bands, and the drifts across
the blend. -/
structure InitBSFactsB (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (cG : GrowthBoxConsts) (cB : BoxesGeneric.BlendBoxConsts) (cS : BoxesGeneric.SteerBoxConsts)
    (j : ℕ) : Prop where
  /-- The stage starts no later than its horizon. -/
  b_tin_le_thor : (BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).tin ≤
    (BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).thor
  /-- The growth target is positive. -/
  b_target_pos : 0 < (BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).inp.target
  /-- The blend flow-map cap contains each frozen growth cap. -/
  b_frame : ∀ i : Fin (j + 1),
    (BoxesGrowth.Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).normCap i ≤
    cB.conf.frameK / BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) i
  /-- Each older frozen amplitude cap fits its blend cap. -/
  b_theta_old : ∀ i : Fin (j + 1), i.val ≠ j →
    (BoxesGrowth.Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).ThetaCap i ≤
      BoxesGeneric.thetaCap cB.conf (Protocol.protocolData W.CS P N1 k) j i
  /-- The growth target fits the newest blend amplitude cap. -/
  b_theta_top : (BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).inp.target ≤
    BoxesGeneric.thetaCap cB.conf (Protocol.protocolData W.CS P N1 k) j (Fin.last j)
  /-- Each older frozen vorticity cap fits its blend cap. -/
  b_omega_old : ∀ i : Fin (j + 1), i.val ≠ j →
    (BoxesGrowth.Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).OmegaCap i ≤
      BoxesGeneric.omegaCap cB.conf (Protocol.protocolData W.CS P N1 k) j i
  /-- The growth slope and amplitude bands fit the newest blend vorticity cap. -/
  b_omega_top : max |cG.box.rLoR| |cG.box.rHiR| *
      |(BoxesGrowth.Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).ustar0 *
        min (-(BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).inp.target)
          (-((BoxesGrowth.Frozen.ofStage cG.cap
            (Protocol.protocolData W.CS P N1 k) j).seedAmp / 2))| ≤
    BoxesGeneric.omegaCap cB.conf (Protocol.protocolData W.CS P N1 k) j (Fin.last j)
  /-- The planted growing-mode slope is positive. -/
  b_ustar0_pos :
          0 < (BoxesGrowth.Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).ustar0
  /-- The previous growth tilt fits the blend absolute-tilt allowance. -/
  b_phiPrev : cG.box.phiPrevR * BoxesGeneric.varpiAt (Protocol.protocolData W.CS P N1 k) j ≤
          cB.phiPrevR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j
  /-- The newest growth tilt minus the previous tilt clears the blend lower edge. -/
  b_phiTop_lo : cB.phiTopLoR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j ≤
    cG.box.vthTopLoR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j -
          cG.box.phiPrevR * BoxesGeneric.varpiAt (Protocol.protocolData W.CS P N1 k) j
  /-- The newest growth tilt plus the previous tilt fits the blend upper edge. -/
  b_phiTop_hi : cG.box.vthTopHiR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j +
          cG.box.phiPrevR * BoxesGeneric.varpiAt (Protocol.protocolData W.CS P N1 k) j ≤
    cB.phiTopHiR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j
  /-- The recovered newest blend relative-tilt drift allowance is nonnegative. -/
  b_vthTopDrift : 0 ≤ cB.vthTopDriftR * BoxesGeneric.tiltScaleAt
          (Protocol.protocolData W.CS P N1 k) j
  /-- The negative previous-vorticity allowance fits the blend cap. -/
  b_omPrev_lo : cG.box.OmPrevLoR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) (j - 1) ≤
          cB.omPrevR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) (j - 1)
  /-- The positive previous-vorticity allowance fits the blend cap. -/
  b_omPrev_hi : cG.box.OmPrevHiR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) (j - 1) ≤
          cB.omPrevR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) (j - 1)
  /-- The previous growth logarithmic-length drift clears the blend floor. -/
  b_rhoDriftPrev_lo : -cB.carried.rhoDriftPrevR ≤
          cG.box.rhoDriftLoR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j - 1)
  /-- From stage two, the previous growth drift fits the blend ceiling. -/
  b_rhoDriftPrev_hi : 2 ≤ j →
          cG.box.rhoDriftHiR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k)
          (j - 1) ≤ cB.carried.rhoDriftPrevR
  /-- The recovered older growth-vorticity lower edge clears the blend floor. -/
  b_omOld_lo : ∀ i : Fin (j - 1),
          cB.carried.omOldLoR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) i ≤
    cG.box.OmOldLoR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) i
  /-- The recovered older growth-vorticity upper edge fits the blend ceiling. -/
  b_omOld_hi : ∀ i : Fin (j - 1),
          cG.box.OmOldHiR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) i ≤
    cB.carried.omOldHiR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) i
  /-- The recovered older growth relative-tilt floor clears the blend floor. -/
  b_vthOld_lo : ∀ i : Fin j,
          cB.carried.vthOldLoR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) i ≤
    cG.box.vthOldLoR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) i
  /-- The recovered older growth relative-tilt ceiling fits the blend ceiling. -/
  b_vthOld_hi : ∀ i : Fin j,
          cG.box.vthOldHiR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) i ≤
    cB.carried.vthOldHiR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) i
  /-- The end of growth occurs no later than the end of blend. -/
  s_ta_le_t1 : (BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
          (BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
  /-- Each blend flow-map cap fits the corresponding steering cap. -/
  s_frame : ∀ i : Fin (j + 1),
          cB.conf.frameK / BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) i ≤
    cS.conf.frameK / BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) i
  /-- Each blend amplitude cap fits the corresponding steering cap. -/
  s_theta : ∀ i : Fin (j + 1), BoxesGeneric.thetaCap cB.conf (Protocol.protocolData W.CS P N1 k) j
          i ≤ BoxesGeneric.thetaCap cS.conf (Protocol.protocolData W.CS P N1 k) j i
  /-- Each blend vorticity cap fits the corresponding steering cap. -/
  s_omega : ∀ i : Fin (j + 1), BoxesGeneric.omegaCap cB.conf (Protocol.protocolData W.CS P N1 k) j
          i ≤ BoxesGeneric.omegaCap cS.conf (Protocol.protocolData W.CS P N1 k) j i
  /-- The previous clock scale is positive. -/
  s_sig_pos : 0 < BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) (j - 1)
  /-- The blend previous-tilt bound fits the steering previous-tilt allowance. -/
  s_phiPrev : cB.phiPrevR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j ≤
          cS.phiPrevR * BoxesGeneric.varpiAt (Protocol.protocolData W.CS P N1 k) j
  /-- The blend newest absolute-tilt floor clears the steering lower edge. -/
  s_phiTop_lo : -(cS.phiTopVarpiR * BoxesGeneric.varpiAt (Protocol.protocolData W.CS P N1 k) j +
          cS.phiTopSR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j) ≤
    cB.phiTopLoR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j
  /-- The blend newest absolute-tilt ceiling fits the steering upper edge. -/
  s_phiTop_hi : cB.phiTopHiR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j ≤
    cS.phiTopVarpiR * BoxesGeneric.varpiAt (Protocol.protocolData W.CS P N1 k) j +
          cS.phiTopSR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j
  /-- The blend newest relative-tilt loss clears the steering lower edge. -/
  s_vthTop_lo : cS.vthTopLoR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j ≤
    cG.box.vthTopLoR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j -
          cB.vthTopDriftR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j
  /-- The blend newest relative-tilt growth fits the steering upper edge. -/
  s_vthTop_hi : cG.box.vthTopHiR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j +
          cB.vthTopDriftR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j ≤
    cS.vthTopHiR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j
  /-- The negative blend previous-vorticity cap clears the steering floor. -/
  s_omPrev_lo : cS.omPrevLoR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) (j - 1) ≤
          -(cB.omPrevR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) (j - 1))
  /-- The positive blend previous-vorticity cap fits the steering ceiling. -/
  s_omPrev_hi : cB.omPrevR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) (j - 1) ≤
          cS.omPrevHiR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) (j - 1)
  /-- The steering older-vorticity band contains the blend band. -/
  s_omOld : ∀ i : Fin (j - 1),
          cS.carried.omOldLoR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) i ≤
          cB.carried.omOldLoR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) i ∧
    cB.carried.omOldHiR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) i ≤
          cS.carried.omOldHiR * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) i
  /-- The steering older relative-tilt band contains the blend band. -/
  s_vthOld : ∀ i : Fin j, cS.carried.vthOldLoR * BoxesGeneric.tiltScaleAt
          (Protocol.protocolData W.CS P N1 k) i ≤
          cB.carried.vthOldLoR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) i ∧
    cB.carried.vthOldHiR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) i ≤
          cS.carried.vthOldHiR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) i
  /-- The arcsine estimate fits the recovered newest absolute steering-angle bound. -/
  a3_phiTop :
          Real.arcsin ((max (-cB.phiTopLoR) cB.phiTopHiR * BoxesGeneric.tiltScaleAt
            (Protocol.protocolData W.CS P N1 k) j +
      P.cLam * P.H2 * BoxesGeneric.varpiAt (Protocol.protocolData W.CS P N1 k) j) /
          cS.chiSharpLoA) ≤
    cS.phiTopVarpiR * BoxesGeneric.varpiAt (Protocol.protocolData W.CS P N1 k) j +
          cS.phiTopSR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j
  /-- The arcsine estimate clears the recovered newest relative-tilt floor. -/
  a3_vthTop_lo : cS.vthTopLoR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j ≤
    Real.arcsin (Real.sin (BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j) *
          Real.exp (-cS.carried.rhoDriftPrevA) /
      (cS.chiSharpHiA * (cG.box.chiHiR * Real.exp cB.rhoTopDriftR)))
  /-- The arcsine estimate fits the recovered newest relative-tilt ceiling. -/
  a3_vthTop_hi :
          Real.arcsin (Real.sin (BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j) *
            Real.exp cS.carried.rhoDriftPrevA /
      (cS.chiSharpLoA * (cG.box.chiLoR * Real.exp (-cB.rhoTopDriftR)))) ≤
    cS.vthTopHiR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j
  /-- The upper newest relative tilt fits the previous absolute-tilt allowance. -/
  a3_phiPrev_lo : cS.phiTopVarpiR * BoxesGeneric.varpiAt (Protocol.protocolData W.CS P N1 k) j +
      (cS.phiTopSR + cS.vthTopHiR) * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k)
          j ≤ cS.phiPrevR * BoxesGeneric.varpiAt (Protocol.protocolData W.CS P N1 k) j
  /-- The lower newest relative tilt fits the previous absolute-tilt allowance. -/
  a3_phiPrev_hi : cS.phiTopVarpiR * BoxesGeneric.varpiAt (Protocol.protocolData W.CS P N1 k) j +
      (cS.phiTopSR - cS.vthTopLoR) * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k)
          j ≤ cS.phiPrevR * BoxesGeneric.varpiAt (Protocol.protocolData W.CS P N1 k) j
  /-- The assumed newest relative-tilt floor is at least minus pi over two. -/
  a3_vthTopLoA_ge : -(Real.pi / 2) ≤
          cS.vthTopLoA * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j
  /-- The assumed newest relative-tilt ceiling is at most pi over two. -/
  a3_vthTopHiA_le : cS.vthTopHiA * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j ≤
          Real.pi / 2
  /-- The blend steering-angle lower band contains the growth lower band. -/
  b_psi_lo : (1 - cB.psiTolR) * BoxesGeneric.sStarAt (Protocol.protocolData W.CS P N1 k) ≤
          (1 - cG.box.psiTolR) * BoxesGeneric.sStarAt (Protocol.protocolData W.CS P N1 k)
  /-- The blend steering-angle upper band contains the growth upper band. -/
  b_psi_hi : (1 + cG.box.psiTolR) * BoxesGeneric.sStarAt (Protocol.protocolData W.CS P N1 k) ≤
          (1 + cB.psiTolR) * BoxesGeneric.sStarAt (Protocol.protocolData W.CS P N1 k)
  /-- The steering lower angle band contains the blend lower band. -/
  s_psi_lo : (1 - cS.psiTolR) * BoxesGeneric.sStarAt (Protocol.protocolData W.CS P N1 k) ≤
          (1 - cB.psiTolR) * BoxesGeneric.sStarAt (Protocol.protocolData W.CS P N1 k)
  /-- The steering upper angle band contains the blend upper band. -/
  s_psi_hi : (1 + cB.psiTolR) * BoxesGeneric.sStarAt (Protocol.protocolData W.CS P N1 k) ≤
          (1 + cS.psiTolR) * BoxesGeneric.sStarAt (Protocol.protocolData W.CS P N1 k)
  /-- From stage two, the blend logarithmic-length drift fits its recovered ceiling. -/
  b1_rhoDriftPrev_drift_hi : 2 ≤ j →
    cG.box.rhoDriftHiR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j - 1) +
        BlendRates.rhoPrevRateB cB (Protocol.protocolData W.CS P N1 k) j *
          (1 / (BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).inp.Gam) ≤
      cB.carried.rhoDriftPrevR
  /-- The blend logarithmic-length drift stays above its recovered lower edge. -/
  b1_rhoDriftPrev_drift_lo :
    -cB.carried.rhoDriftPrevR ≤
      cG.box.rhoDriftLoR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j - 1) -
        BlendRates.rhoPrevRateB cB (Protocol.protocolData W.CS P N1 k) j *
          (1 / (BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).inp.Gam)
  /-- The blend exponential growth of the upper ratio fits its tolerance. -/
  b1_aPrev_drift_hi :
    (1 + cG.box.aPrevR) *
        Real.exp ((BlendRates.rhoPrevRateB cB (Protocol.protocolData W.CS P N1 k) j +
          BlendRates.logPPrevRateB cB (Protocol.protocolData W.CS P N1 k) j) *
          (1 / (BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).inp.Gam)) ≤
      1 + cB.carried.aPrevTolR
  /-- The blend exponential loss in the lower ratio fits its tolerance. -/
  b1_aPrev_drift_lo :
    1 - cB.carried.aPrevTolR ≤
      (1 - cG.box.aPrevR) *
        Real.exp
          (-((BlendRates.rhoPrevRateB cB (Protocol.protocolData W.CS P N1 k) j +
            BlendRates.logPPrevRateB cB (Protocol.protocolData W.CS P N1 k) j) *
          (1 / (BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).inp.Gam)))
  /-- The newest relative-tilt lower bound after blend drift is nonnegative. -/
  rb_angle_nonneg : 0 ≤ (cG.box.vthTopLoR - cB.vthTopDriftA) * BoxesGeneric.tiltScaleAt
          (Protocol.protocolData W.CS P N1 k) j
  /-- The newest relative-tilt upper bound after blend drift is at most pi over two. -/
  rb_angle_le : (cG.box.vthTopHiR + cB.vthTopDriftA) * BoxesGeneric.tiltScaleAt
          (Protocol.protocolData W.CS P N1 k) j ≤ Real.pi / 2
  /-- The lower blend coefficient numerator remains strictly positive. -/
  rb_num_pos : 0 < (1 - cB.carried.aPrevTolA) *
          BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) (j - 1) ^ 2 *
      Real.sin ((cG.box.vthTopLoR - cB.vthTopDriftA) * BoxesGeneric.tiltScaleAt
          (Protocol.protocolData W.CS P N1 k) j) -
    |(BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).P.A0| -
        RecoverBPampBoxes.oldMassB cB (Protocol.protocolData W.CS P N1 k) j
  /-- The accumulated newest blend logarithmic-length drift fits its allowance. -/
  b1_rhoTop_drift :
    (BlendRates.rhoPrevRateB cB (Protocol.protocolData W.CS P N1 k) j +
        cB.omPrevA * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) (j - 1) *
          BlendCaps.vthTopCap cG cB (Protocol.protocolData W.CS P N1 k) j) *
      (1 / (BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).inp.Gam) ≤ cB.rhoTopDriftR
  /-- The newest relative-tilt rate times `1/Gam` fits its recovered blend drift allowance. -/
  b1_vthTop_drift_blend :
    BlendCaps.vthTopRate cG cB (Protocol.protocolData W.CS P N1 k) j /
        (BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).inp.Gam ≤
      cB.vthTopDriftR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j
  /-- The upper blend coefficient bound is nonnegative. -/
  rb_aHi_nonneg : 0 ≤ RecoverBPampBoxes.acoefHiBlend cG cB (Protocol.protocolData W.CS P N1 k) j
  /-- The blend exponential amplitude growth fits its recovered upper factor. -/
  rb_cap : Real.exp (RecoverBPampBoxes.acoefHiBlend cG cB (Protocol.protocolData W.CS P N1 k) j *
      ((1 + cB.slopeMu) * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).ustar0) *
      ((BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).inp.blendLen /
        (BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).inp.Gam)) ≤ cB.pTopHiR
  /-- The newest steering clock dominates the background and older gradients. -/
  s_clock_dom : |(Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P.A0| +
      ∑ i ∈ Finset.univ.erase (Fin.last j),
        (if i.val + 1 =
          j then
          (1 + cS.carried.aPrevTolR) *
           BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) (j - 1) ^ 2
          else (1 + cS.carried.aOldTolR) *
                BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) i ^ 2) ≤
    (cS.lenLoR * cS.pTopLoR / 2) *
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P.Nlay (Fin.last j) *
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.target)
  /-- The previous-angle linear coefficient times `1/Gam` is at most one. -/
  b1_phiPrev_alpha :
    (cB.omPrevA * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) (j - 1) *
        BlendCaps.vthTopCap cG cB (Protocol.protocolData W.CS P N1 k) j /
          Real.cos (cB.phiPrevA * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j +
            BlendCaps.vthTopCap cG cB (Protocol.protocolData W.CS P N1 k) j) +
        BlendRates.rhoPrevRateB cB (Protocol.protocolData W.CS P N1 k) j /
          Real.cos (cB.phiPrevA * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j)) *
      (1 / (BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).inp.Gam) ≤ 1
  /-- The older-layer forcing fits the previous-angle recovered allowance. -/
  b1_phiPrev_f0 :
    (BlendCaps.vthTopCap cG cB (Protocol.protocolData W.CS P N1 k) j *
          (∑ q : Fin (j + 1), (if q < BoxesGeneric.prevIdx j then
            BlendRates.omOldAbsB cB * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) q.val *
              ((BlendRates.oldTiltSumB cB (Protocol.protocolData W.CS P N1 k) j q +
                BlendCaps.vthTopCap cG cB (Protocol.protocolData W.CS P N1 k) j) +
                BlendRates.oldTiltSumB cB (Protocol.protocolData W.CS P N1 k) j q) else 0)) +
        (∑ q : Fin (j + 1), (if q < BoxesGeneric.prevIdx j then
            BlendRates.omOldAbsB cB * BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) q.val *
              (BlendRates.oldTiltSumB cB (Protocol.protocolData W.CS P N1 k) j q +
                BlendCaps.vthTopCap cG cB (Protocol.protocolData W.CS P N1 k) j) else 0)) *
          ((cB.phiPrevA * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j +
                BlendCaps.vthTopCap cG cB (Protocol.protocolData W.CS P N1 k) j) /
            Real.cos (cB.phiPrevA * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j +
                BlendCaps.vthTopCap cG cB (Protocol.protocolData W.CS P N1 k) j))) *
        (1 / (BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).inp.Gam) * Real.exp 1 ≤
      cB.phiPrevR * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j
  /-- The combined previous/newest blend-angle bound is strictly below pi over two. -/
  b1_phiPrev_cone : cB.phiPrevA * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j +
                BlendCaps.vthTopCap cG cB (Protocol.protocolData W.CS P N1 k) j < Real.pi / 2

/-- Both halves of the blend and steer starting facts. -/
structure InitBSFacts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (cG : GrowthBoxConsts) (cB : BoxesGeneric.BlendBoxConsts) (cS : BoxesGeneric.SteerBoxConsts)
    (j : ℕ) : Prop
    extends InitBSFactsA W P N1 k cG cB cS j, InitBSFactsB W P N1 k cG cB cS j

/-- Letter-side facts of the steer amplitude boxes: positive slope ratio floor, the `chi` and `W`
windows, and the tolerances. -/
structure SteerPampFactsA (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (cB : BoxesGeneric.BlendBoxConsts) (cS : BoxesGeneric.SteerBoxConsts) (j : ℕ)
    (δ : ℝ) : Prop where
  /-- The recovered blend slope-ratio floor is positive. -/
  slopeRatio_lo_pos : 0 < cB.rLoR
  /-- The recovered steering length-ratio floor is at least one half. -/
  half_le_chiRatLoR : 1 / 2 ≤ cS.chiRatLoR
  /-- The recovered steering length-ratio ceiling is at most two. -/
  chiRatHiR_le_two : cS.chiRatHiR ≤ 2
  /-- The recovered normalized-shear floor is at least minus one. -/
  neg_one_le_wLoR : -1 ≤ cS.wLoR
  /-- The recovered normalized-shear ceiling is at most `2 + cLam`. -/
  wHiR_le : cS.wHiR ≤ 2 + P.cLam
  /-- The assumed previous gradient-ratio tolerance is at most one. -/
  s11_aPrevTolA_le_one : cS.carried.aPrevTolA ≤ 1
  /-- The assumed newest steering length floor is positive. -/
  s11_lenLoA_pos : 0 < cS.lenLoA
  /-- The recovered newest blend absolute-tilt floor is nonnegative. -/
  s11_phiTopLoR_nonneg : 0 ≤ cB.phiTopLoR

/-- Stage-side facts of the steer amplitude boxes: the relative tilt band, the floor numerator, the
dip and the upper amplitude bound. -/
structure SteerPampFactsB (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (cB : BoxesGeneric.BlendBoxConsts) (cS : BoxesGeneric.SteerBoxConsts) (j : ℕ)
    (δ : ℝ) : Prop where
  /-- The assumed newest steering relative-tilt floor is nonnegative. -/
  s11_vthTopLo_nonneg : 0 ≤
    cS.vthTopLoA * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j
  /-- The assumed newest steering relative-tilt ceiling is at most pi over two. -/
  s11_vthTopHi_le : cS.vthTopHiA * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j ≤
    Real.pi / 2
  /-- The lower steering coefficient numerator is strictly positive. -/
  s11_floor_num_pos :
    0 < (1 - cS.carried.aPrevTolA) *
      BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) (j - 1) ^ 2 *
          Real.sin (cS.vthTopLoA * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) j) -
        |(BoxesGeneric.setupAt (Protocol.protocolData W.CS P N1 k) j).P.A0| -
            SteerAcoefState.oldMassS cS (Protocol.protocolData W.CS P N1 k) j
  /-- Positive comparison parameters bound the steering amplitude dip by the lower edge. -/
  s11_dip : ∃ θ c₀ : ℝ, 0 < c₀ ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      c₀ * SteerAcoefState.acoefHiSteer cS (Protocol.protocolData W.CS P N1 k) j *
            (1 / ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.Lam *
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.Gam)) ≤ θ ∧
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.Nlay *
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.lamMax *
              cS.lenHiA * P.H2) ≤
            c₀ * (c₀ * SteerAcoefState.acoefHiSteer cS (Protocol.protocolData W.CS P N1 k) j) ∧
      cS.pTopLoR ≤ cB.pTopLoR * Real.exp (-(θ * Real.tan θ))
  /-- The steering exponential amplitude growth fits its recovered upper factor. -/
  s11_pTop_upper :
    cB.pTopHiR * Real.exp (SteerAcoefState.acoefHiSteer cS (Protocol.protocolData W.CS P N1 k) j *
            SteerAcoefState.slopeHiSteer cB cS P (Protocol.protocolData W.CS P N1 k) j *
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.steerLen /
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.Gam)) ≤
            cS.pTopHiR

/-- Both halves of the steer amplitude facts. -/
structure SteerPampFacts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (cB : BoxesGeneric.BlendBoxConsts) (cS : BoxesGeneric.SteerBoxConsts) (j : ℕ) (δ : ℝ) : Prop
    extends SteerPampFactsA W P N1 k cB cS j δ, SteerPampFactsB W P N1 k cB cS j δ

/-- Letter-side facts for the hit of the target: `0 < μ < 1`, the ratio window around the planted
slope, and signs of the growth edges. -/
structure HitsGapA (L : StageAnalysis.StageLetters) (εs : ℝ) (W : StageWindows) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ) (cG : GrowthBoxConsts) (j : ℕ) : Prop where
  /-- The logarithmic-growth relative margin is positive. -/
  mu_pos : 0 < L.kLogCoef * εs
  /-- The logarithmic-growth relative margin is smaller than one. -/
  mu_lt_one : L.kLogCoef * εs < 1
  /-- The planted eigenvector relative error allowance is nonnegative. -/
  delta_nonneg : 0 ≤ L.kEigen * εs
  /-- The recovered slope-ratio floor allows both logarithmic and eigenvector errors. -/
  ratio_lo_le : cG.box.rLoR ≤ (1 - L.kLogCoef * εs) * (1 - L.kEigen * εs)
  /-- The recovered slope-ratio ceiling allows both relative errors. -/
  ratio_hi_ge : (1 + L.kLogCoef * εs) * (1 + L.kEigen * εs) ≤ cG.box.rHiR
  /-- The recovered previous absolute-tilt coefficient vanishes. -/
  phiPrevR_zero : cG.box.phiPrevR = 0
  /-- The compact-set vertical-component floor is positive. -/
  z2C_pos : 0 < cG.box.z2C
  /-- The recovered previous gradient-ratio tolerance is at most one. -/
  aPrevR_le_one : cG.box.aPrevR ≤ 1
  /-- The recovered growing-mode slope-ratio floor is positive. -/
  rLoR_pos : 0 < cG.box.rLoR
  /-- The recovered newest-length ceiling is positive. -/
  chiHiR_pos : 0 < cG.box.chiHiR

/-- Stage-side facts for the hit of the target: the relative tilt band, positive clock size and
floor, `u*₀ > 0`, and the gap between growth rate and its bounds. -/
structure HitsGapB (L : StageAnalysis.StageLetters) (εs : ℝ) (W : StageWindows) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ) (cG : GrowthBoxConsts) (j : ℕ) : Prop where
  /-- The recovered newest relative-tilt floor is nonnegative. -/
  vthTopLo_nonneg : 0 ≤ cG.box.vthTopLoR *
    (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s (Fin.last j)
  /-- The recovered newest relative-tilt ceiling is at most pi over two. -/
  vthTopHi_le : cG.box.vthTopHiR * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s
    (Fin.last j) ≤ Real.pi / 2
  /-- The frozen clock scale of every older layer is positive. -/
  sig_pos : ∀ i : Fin (j + 1), i.val + 1 ≤ j →
    0 < (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).sig i
  /-- The lower growth coefficient numerator is strictly positive. -/
  floor_num_pos : 0 < (1 - cG.box.aPrevR) *
    (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).sig (prevIdx j) ^ 2 *
      Real.sin (cG.box.vthTopLoR *
        (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).s (Fin.last j)) -
    |(Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P.A0| -
        HitsFromBoxes.oldMass cG.box (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j)
  /-- The planted growing-mode slope is positive. -/
  ustar0_pos : 0 < (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).ustar0
  /-- The lower growth rate over the allowed time covers the logarithmic target gap. -/
  gap : Real.log ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.target /
        -(Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.seed) ≤
    HitsFromBoxes.acoefLoPoint cG.box
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P
        (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j) *
      cG.box.rLoR * (Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j).ustar0 *
        taMaxG cG (Protocol.protocolData W.CS P N1 k) j

/-- Both halves of the hit gap facts. -/
structure HitsGap (L : StageAnalysis.StageLetters) (εs : ℝ) (W : StageWindows) (P : DesignParams)
    (N1 : ℝ)
    (k : ℕ → ℕ) (cG : GrowthBoxConsts) (j : ℕ) : Prop
    extends HitsGapA L εs W P N1 k cG j, HitsGapB L εs W P N1 k cG j

/-- Letter-side facts of the steer data: the envelopes of `chi` and `W`, the window for `chi1`, the
starting `W0` and `v0`, a positive slope and amplitude, and the deviation bounds. -/
structure SteerDataFactsA (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts) (cG : GrowthBoxConsts) (cB : BoxesGeneric.BlendBoxConsts)
    (cS : BoxesGeneric.SteerBoxConsts) (j : ℕ) (εs δ : ℝ) : Prop where
  /-- The recovered steering length-ratio floor is at least one half. -/
  env_chiLo : 1 / 2 ≤ cS.chiRatLoR
  /-- The recovered steering length-ratio ceiling is at most two. -/
  env_chiHi : cS.chiRatHiR ≤ 2
  /-- The recovered normalized-shear floor is at least minus one. -/
  env_wLo : -1 ≤ cS.wLoR
  /-- The recovered normalized-shear ceiling is at most `2 + cLam`. -/
  env_wHi : cS.wHiR ≤ 2 + P.cLam
  /-- The recovered newest growth-length floor is positive. -/
  chi1_pos : 0 < cG.box.chiLoR
  /-- The newest length after blend loss lies above `1 - δ`. -/
  chi1_lo : 1 - δ ≤ cG.box.chiLoR * Real.exp (-cB.rhoTopDriftR)
  /-- The newest length after blend growth lies below `1 + δ`. -/
  chi1_hi : cG.box.chiHiR * Real.exp cB.rhoTopDriftR ≤ 1 + δ
  /-- The blend previous-vorticity bound fits the initial normalized-shear tolerance. -/
  W0 : cB.omPrevR ≤ δ
  /-- The recovered blend slope-ratio floor is positive. -/
  slope_pos : 0 < cB.rLoR
  /-- The recovered blend amplitude-factor floor is positive. -/
  pTop_pos : 0 < cB.pTopLoR
  /-- The blend slope and length bounds give an initial slope ratio above `1 - δ`. -/
  v0_lo : 1 - δ ≤ cB.rLoR * (1 - δ / 4) / (cG.box.chiHiR * Real.exp cB.rhoTopDriftR)
  /-- The blend slope and length bounds give an initial slope ratio below `1 + δ`. -/
  v0_hi : cB.rHiR * (1 + δ / 4) / (cG.box.chiLoR * Real.exp (-cB.rhoTopDriftR)) ≤ 1 + δ
  /-- The stage error is at most the steering deviation allowance. -/
  epsS_le : εs ≤ δ
  /-- The steering deviation allowance is at most one. -/
  dev_le : δ ≤ 1

/-- Stage-side facts of the steer data: the planted slope window, the clamp and `εs L` bound. -/
structure SteerDataFactsB (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts) (cG : GrowthBoxConsts) (cB : BoxesGeneric.BlendBoxConsts)
    (cS : BoxesGeneric.SteerBoxConsts) (j : ℕ) (εs δ : ℝ) : Prop where
  /-- The planted slope is at least `1 - δ/4` times the frequency-clock ratio. -/
  us0_lo :
    (1 - δ / 4) * (N P N1 (j + 1) / Protocol.Readout.sigma
      (Protocol.protocolData W.CS P N1 k) (j - 1)) ≤
    BoxesGeneric.ustarAt (Protocol.protocolData W.CS P N1 k) j
  /-- The planted slope is at most `1 + δ/4` times the frequency-clock ratio. -/
  us0_hi : BoxesGeneric.ustarAt (Protocol.protocolData W.CS P N1 k) j ≤
    (1 + δ / 4) * (N P N1 (j + 1) / Protocol.Readout.sigma
      (Protocol.protocolData W.CS P N1 k) (j - 1))
  /-- Half the seed magnitude fits the lower blend amplitude factor times the target. -/
  clamp : BoxesGeneric.seedAmpAt (Protocol.protocolData W.CS P N1 k) j / 2 ≤
    cB.pTopLoR * (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.target
  /-- The stage error times the logarithmic gain is at least one. -/
  epsS_L : 1 ≤ εs * logGain P N1 k (j + 1)

/-- Both halves of the steer data facts. -/
structure SteerDataFacts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts)
    (cG : GrowthBoxConsts) (cB : BoxesGeneric.BlendBoxConsts) (cS : BoxesGeneric.SteerBoxConsts)
    (j : ℕ) (εs δ : ℝ) : Prop
    extends SteerDataFactsA W P N1 k C cG cB cS j εs δ, SteerDataFactsB W P N1 k C cG cB cS j εs δ

/-- The planted growing-mode slope `u*₀` lies within `1 ± δ/4` of `N_{j+1} / σ_{j-1}`. -/
structure Us0Facts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ)
    (δ : ℝ) : Prop where
  /-- The planted slope is at least `1 - δ/4` times the frequency-clock ratio. -/
  us0_lo :
    (1 - δ / 4) * (N P N1 (j + 1) / Protocol.Readout.sigma
      (Protocol.protocolData W.CS P N1 k) (j - 1)) ≤
    BoxesGeneric.ustarAt (Protocol.protocolData W.CS P N1 k) j
  /-- The planted slope is at most `1 + δ/4` times the frequency-clock ratio. -/
  us0_hi : BoxesGeneric.ustarAt (Protocol.protocolData W.CS P N1 k) j ≤
    (1 + δ / 4) * (N P N1 (j + 1) / Protocol.Readout.sigma
      (Protocol.protocolData W.CS P N1 k) (j - 1))

end GrowthAdequate
end StageAux
end Skeleton
end AffineCore
