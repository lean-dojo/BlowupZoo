/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Statement.StageAnalysis.HypShape
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.IndexAt
public import AffineCore.Skeleton.Framework.StageAux.GrowthAdequate
import AffineCore.Skeleton.Framework.StageAux.CloseCarry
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
import Mathlib.RingTheory.WittVector.IsPoly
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
# The planted state inside the recovered growth bands

`initG_growthList`: the planted state of stage `n + 1` lies in the recovered growth bands. The old
layers contribute their values at the planting time, read off `HypH` together with their drift since
landing (`omega_at_tIn`, `aratio_at_tIn`, `vartheta_at_tIn`), and the new layer its planted values.
`InitCompatible` lists the inequalities on the growth constants that this needs, and
`initCompatible_of_growthFacts` derives them from the growth facts.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace InitGrowth

open BoxesGrowth

/-- For a layer above the lowest one, the relative tilt is its tilt minus that of the layer
below. -/
theorem relTilt_of_ne_zero {m : ℕ} (P : Planting m) (x : StageState m) {i j : Fin m}
    (hi : i.val ≠ 0) (hj : j.val = i.val - 1) :
    relTilt P x i = tiltChart P x i - tiltChart P x j := by
  unfold relTilt
  rw [dite_eq_right hi]
  congr 2
  exact Fin.ext hj.symm

/-- For the lowest layer, the relative tilt is its tilt plus `ψ`. -/
theorem relTilt_of_eq_zero {m : ℕ} (P : Planting m) (x : StageState m) {i : Fin m}
    (hi : i.val = 0) : relTilt P x i = tiltChart P x i + x.psi := by
  unfold relTilt
  rw [dite_eq_left hi]

/-- A unit vector is its own unit direction. -/
private theorem unitVec_of_norm_one {v : R2} (h : ‖v‖ = 1) : Mat2.unitVec v = v := by
  unfold Mat2.unitVec
  rw [h, div_one, one_smul]

/-- The readout tilt of stage `i + 1` is the tilt of protocol stage `i`. -/
theorem readout_sTilt_eq_tiltS (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (i : ℕ) :
    (Protocol.readout W P N1 k).sTilt P N1 k (i + 1) =
      Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) i :=
  ReadoutDict.readout_sTilt_succ W P N1 k i

/-- Under `HypH` at stage `m`, the vorticity of an old layer `q` at `tIn m` lies between its landing
floor and its landing ceiling plus the drift since landing. -/
theorem omega_at_tIn {C : StageAnalysis.HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : StageAnalysis.HypH C P N1 k S m) (q : ℕ) (hq : 1 ≤ q)
    (hqm : q ≤ m - 2) :
    C.OmegaLandLo * S.sigma q ≤ S.Omega q (S.tIn m) ∧
      S.Omega q (S.tIn m) ≤ C.OmegaLandHi * S.sigma q +
        C.omegaRate S.sigma (S.sTilt P N1 k) q * (S.tIn m - S.tB (q + 1)) := by
  have h2 := H.two_le
  obtain ⟨hlo, hhi⟩ := H.Omega_anchor q hq hqm
  have hle : S.tB (q + 1) ≤ S.tIn m := CloseCarry.tB_le_tIn H (q + 1) (by omega) (by omega)
  have hmono := H.Omega_monotone q hq hqm ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have hincr := H.Omega_incr q hq hqm (S.tIn m) ⟨hle, le_rfl⟩
  constructor
  · exact hlo.trans hmono
  · linarith

/-- Under `HypH` at stage `m`, the gradient ratio of an old layer at `tIn m` lies within its landing
window widened by the drift since landing. -/
theorem aratio_at_tIn {C : StageAnalysis.HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : StageAnalysis.HypH C P N1 k S m) (q : ℕ) (hq : 1 ≤ q)
    (hqm : q ≤ m - 2) :
    1 - C.aTolLand - C.aRate S.sigma (S.sTilt P N1 k) q * (S.tIn m - S.tB q) ≤
        S.Aamp P N1 q (S.tIn m) / S.sigma q ^ 2 ∧
      S.Aamp P N1 q (S.tIn m) / S.sigma q ^ 2 ≤
        1 + C.aRate S.sigma (S.sTilt P N1 k) q * (S.tIn m - S.tB q) := by
  have h2 := H.two_le
  have hd := H.Aratio_old q hq hqm (S.tIn m) ⟨CloseCarry.tB_le_tIn H q hq (by omega), le_rfl⟩
  have ha := H.A_anchor q hq (by omega)
  rw [abs_le] at hd
  constructor
  · linarith [hd.1, ha.1]
  · linarith [hd.2, ha.2]

/-- Under `HypH` at stage `m`, the relative tilt of a layer `q ≥ 2` at `tIn m` lies between its
decayed landing floor and `(1 + varthetaUpTol) s_q`. -/
theorem vartheta_at_tIn {C : StageAnalysis.HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : StageAnalysis.HypH C P N1 k S m) (q : ℕ) (hq : 2 ≤ q)
    (hqm : q ≤ m - 1) :
    C.varthetaLandLo * S.sTilt P N1 k q * Real.exp (-((C.c1 * S.sigma (q - 1) * S.sTilt P N1 k q +
        (if 3 ≤ q then C.c2 * S.sTilt P N1 k (q - 1) * S.sigma (q - 2) else 0)) *
          (S.tIn m - S.tB q))) ≤ S.vartheta q (S.tIn m) ∧
      S.vartheta q (S.tIn m) ≤ (1 + C.varthetaUpTol) * S.sTilt P N1 k q := by
  have h2 := H.two_le
  have hle : S.tB q ≤ S.tIn m := CloseCarry.tB_le_tIn H q (by omega) (by omega)
  have hin : S.tIn q ≤ S.tIn m := CloseCarry.tIn_le_tIn H q m (by omega) (by omega) le_rfl
  refine ⟨?_, H.vartheta_upper q hq hqm (S.tIn m) ⟨hin, le_rfl⟩⟩
  have hanc := H.vartheta_anchor q hq hqm
  have hrate := H.vartheta_lograte q hq hqm (S.tB q) (S.tIn m) le_rfl hle le_rfl
  set R := (C.c1 * S.sigma (q - 1) * S.sTilt P N1 k q +
    (if 3 ≤ q then C.c2 * S.sTilt P N1 k (q - 1) * S.sigma (q - 2) else 0)) * (S.tIn m - S.tB q)
  have hpos : 0 < Real.exp (-R) := Real.exp_pos _
  have h1 : S.vartheta q (S.tB q) * Real.exp (-R) ≤ S.vartheta q (S.tIn m) := by
    have h := mul_le_mul_of_nonneg_right hrate hpos.le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h
    exact h
  exact (mul_le_mul_of_nonneg_right hanc hpos.le).trans h1

/-- Under `HypH` the relative tilt of the first layer at `tIn m` is `s*`. -/
theorem vartheta_one_at_tIn {C : StageAnalysis.HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : StageAnalysis.HypH C P N1 k S m) :
    S.vartheta 1 (S.tIn m) = P.sStar :=
  H.vartheta_one (S.tIn m) ⟨InitGeneric.tIn_one_le H m (by have := H.two_le; omega) le_rfl, le_rfl⟩

/-- Inequalities between the growth constants, the hypothesis constants and the planting data of
stage `n + 1` that place the planted state in the recovered growth bands. -/
structure InitCompatible (c : GrowthBoxConsts) (C : StageAnalysis.HypConsts) (W : StageWindows)
    (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) : Prop where
  /-- The compact angle cap contains the hypothesis bound on `|ψ|`. -/
  psiCap : C.psiMax ≤ c.box.psiCap
  /-- The base-layer flow-map cap contains the identity norm one. -/
  normCapOne : 1 ≤ c.cap.normCapOne
  /-- The frozen flow-map coefficient dominates the hypothesis coefficient `CK`. -/
  normCapCoef : C.CK ≤ c.cap.normCapCoef
  /-- The frozen flow-map coefficient dominates the planted top tilt scale at stage `n+1`. -/
  normCap_top : Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (n + 1) ≤
    c.cap.normCapCoef
  /-- Every protocol tilt scale through stage `n+1` is positive. -/
  tiltS_pos : ∀ i, i ≤ n + 1 → 0 < Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) i
  /-- The compact length floor lies below the hypothesis length floor. -/
  lenLo : c.box.lenLoC ≤ C.lenLo
  /-- The compact length floor lies below the planted unit length. -/
  lenLo_one : c.box.lenLoC ≤ 1
  /-- The compact length ceiling contains the hypothesis length ceiling. -/
  lenHi : C.lenHi ≤ c.box.lenHiC
  /-- The compact length ceiling contains the planted unit length. -/
  lenHi_one : 1 ≤ c.box.lenHiC
  /-- For every inherited layer, the length floor times the cosine of its planting tilt bound
  exceeds the compact vertical floor. -/
  z2_plant : ∀ i : Fin (n + 2), i.val + 1 ≤ n + 1 →
    c.box.z2C ≤ C.lenLo * Real.cos
      (C.phiPast * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (i.val + 1))
  /-- The hypothesis vertical-component floor is positive. -/
  zeta2Floor_pos : 0 < C.zeta2Floor
  /-- The hypothesis covector-length floor is nonnegative. -/
  CLenLo_nonneg : 0 ≤ C.lenLo
  /-- The compact vertical-component floor is at least one eighth. -/
  z2C_eighth : (1 / 8 : ℝ) ≤ c.box.z2C
  /-- Every inherited planting tilt bound is at most `π`, as required for cosine comparison. -/
  phiPast_tilt_le_pi : ∀ i : Fin (n + 2), i.val + 1 ≤ n + 1 →
    C.phiPast * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (i.val + 1) ≤ Real.pi
  /-- The vertical component of the newly planted unit covector exceeds the compact floor. -/
  z2_top : c.box.z2C ≤ Real.cos (Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (n + 1))
  /-- The frozen older-layer amplitude multiplier is at least one. -/
  ThetaOld : 1 ≤ c.cap.ThetaOldCoef
  /-- The new layer's seed amplitude fits in its frozen amplitude cap. -/
  ThetaTop : |(Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).seed| ≤
    (Frozen.ofStage c.cap (Protocol.protocolData W.CS P N1 k) (n + 1)).ThetaCap (Fin.last (n + 1))
  /-- The planted top vorticity fits in its frozen vorticity cap. -/
  OmegaTop : |(Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.Omega
    (Fin.last (n + 1))| ≤
    (Frozen.ofStage c.cap (Protocol.protocolData W.CS P N1 k) (n + 1)).OmegaCap (Fin.last (n + 1))
  /-- The recovered lower slope ratio lies below the planted ratio one. -/
  rLo : c.box.rLoR ≤ 1
  /-- The recovered upper slope ratio lies above the planted ratio one. -/
  rHi : 1 ≤ c.box.rHiR
  /-- The frozen growing-mode slope at planting is positive. -/
  ustar0_pos : 0 < (Frozen.ofStage c.cap (Protocol.protocolData W.CS P N1 k) (n + 1)).ustar0
  /-- The new layer is planted with negative `Θ`. -/
  seed_neg : (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).seed < 0
  /-- The planted angle exceeds the recovered lower multiple of the initial tilt. -/
  psi_lo : (1 - c.box.psiTolR) *
    BoxesGrowth.sOne (Frozen.ofStage c.cap (Protocol.protocolData W.CS P N1 k) (n + 1)) ≤
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.psi
  /-- The planted angle is below the recovered upper multiple of the initial tilt. -/
  psi_hi : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.psi ≤
    (1 + c.box.psiTolR) * BoxesGrowth.sOne
      (Frozen.ofStage c.cap (Protocol.protocolData W.CS P N1 k) (n + 1))
  /-- The absolute older-vorticity cap contains the negative landing floor. -/
  OmegaCap_lo : -c.cap.OmOldCoef ≤ C.OmegaLandLo
  /-- For layers `1 ≤ q ≤ n`, landing vorticity plus drift until `tIn(n+2)` fits in the frozen
  cap. -/
  OmegaCap_hi : ∀ q, 1 ≤ q → q ≤ n →
    C.OmegaLandHi * (Protocol.readout W P N1 k).sigma q +
      C.omegaRate (Protocol.readout W P N1 k).sigma ((Protocol.readout W P N1 k).sTilt P N1 k) q *
        ((Protocol.readout W P N1 k).tIn (n + 2) - (Protocol.readout W P N1 k).tB (q + 1)) ≤
      c.cap.OmOldCoef * (Protocol.readout W P N1 k).sigma q
  /-- The frozen older-vorticity cap coefficient is nonnegative. -/
  OmegaCap_nonneg : 0 ≤ c.cap.OmOldCoef
  /-- The recovered previous-layer tilt allowance at planting is nonnegative. -/
  phiPrev : 0 ≤ c.box.phiPrevR *
    ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).Lam *
      (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).sAngle)
  /-- The planted top tilt lies above the recovered lower combination of steering and tilt
  scales. -/
  phiTop_lo : -(c.box.phiTopR1 *
      ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).Lam *
        (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).sAngle) +
      c.box.phiTopR2 * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (n + 1)) ≤
    Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (n + 1)
  /-- The planted top tilt lies below the recovered upper combination of steering and tilt
  scales. -/
  phiTop_hi : Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (n + 1) ≤
    c.box.phiTopR1 *
      ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).Lam *
        (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).sAngle) +
      c.box.phiTopR2 * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (n + 1)
  /-- The planted top tilt lies in the arcsine chart `[-π/2, π/2]`. -/
  tiltS_top_range : -(Real.pi / 2) ≤
    Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (n + 1) ∧
    Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (n + 1) ≤ Real.pi / 2
  /-- The recovered lower top relative-tilt multiple does not exceed the planted tilt. -/
  vthTop_lo : c.box.vthTopLoR * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (n + 1) ≤
    Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (n + 1)
  /-- The recovered upper top relative-tilt multiple contains the planted tilt. -/
  vthTop_hi : Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (n + 1) ≤
    c.box.vthTopHiR * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (n + 1)
  /-- The recovered lower previous-vorticity allowance contains its planted value zero. -/
  OmPrev_lo : 0 ≤ c.box.OmPrevLoR * Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k) n
  /-- The recovered upper previous-vorticity allowance contains its planted value zero. -/
  OmPrev_hi : 0 ≤ c.box.OmPrevHiR * Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k) n
  /-- The recovered lower covector-length ratio contains the planted ratio one. -/
  chi_lo : c.box.chiLoR ≤ 1
  /-- The recovered upper covector-length ratio contains the planted ratio one. -/
  chi_hi : 1 ≤ c.box.chiHiR
  /-- The recovered lower log-length drift allowance contains the planted drift zero. -/
  rhoDrift_lo : c.box.rhoDriftLoR * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) n ≤ 0
  /-- The recovered upper log-length drift allowance contains the planted drift zero. -/
  rhoDrift_hi : 0 ≤ c.box.rhoDriftHiR * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) n
  /-- The recovered previous-layer gradient-ratio tolerance dominates the landing tolerance. -/
  aPrev : C.aTolLand ≤ c.box.aPrevR
  /-- The recovered previous-layer gradient-ratio tolerance is nonnegative. -/
  aPrev_nonneg : 0 ≤ c.box.aPrevR
  /-- The recovered older-vorticity floor lies below the hypothesis landing floor. -/
  OmOld_lo : c.box.OmOldLoR ≤ C.OmegaLandLo
  /-- For layers `1 ≤ q ≤ n`, the landing ceiling and subsequent vorticity drift fit in the
  recovered ceiling. -/
  OmOld_hi : ∀ q, 1 ≤ q → q ≤ n →
    C.OmegaLandHi * (Protocol.readout W P N1 k).sigma q +
      C.omegaRate (Protocol.readout W P N1 k).sigma ((Protocol.readout W P N1 k).sTilt P N1 k) q *
        ((Protocol.readout W P N1 k).tIn (n + 2) - (Protocol.readout W P N1 k).tB (q + 1)) ≤
      c.box.OmOldHiR * (Protocol.readout W P N1 k).sigma q
  /-- For layers `1 ≤ q ≤ n`, the landing gradient-ratio error plus drift until `tIn(n+2)` fits
  in `aOldR`. -/
  aOld : ∀ q, 1 ≤ q → q ≤ n →
    C.aTolLand + C.aRate (Protocol.readout W P N1 k).sigma
      ((Protocol.readout W P N1 k).sTilt P N1 k) q *
        ((Protocol.readout W P N1 k).tIn (n + 2) - (Protocol.readout W P N1 k).tB q) ≤ c.box.aOldR
  /-- The hypothesis gradient-ratio landing tolerance is nonnegative. -/
  aTolLand_nonneg : 0 ≤ C.aTolLand
  /-- The recovered lower relative-tilt band of the lowest layer contains the initial tilt
  `sStar`. -/
  vthOld_one_lo : c.box.vthOldLoR * Protocol.Readout.tiltS
    (Protocol.protocolData W.CS P N1 k) 0 ≤ P.sStar
  /-- The recovered upper relative-tilt band of the lowest layer contains the initial tilt
  `sStar`. -/
  vthOld_one_hi : P.sStar ≤
    c.box.vthOldHiR * Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) 0
  /-- For layers two through `n+1`, the recovered relative-tilt ceiling dominates the hypothesis
  upper band. -/
  vthOld_hi : ∀ q, 2 ≤ q → q ≤ n + 1 →
    (1 + C.varthetaUpTol) * (Protocol.readout W P N1 k).sTilt P N1 k q ≤
      c.box.vthOldHiR * (Protocol.readout W P N1 k).sTilt P N1 k q
  /-- For layers two through `n+1`, the recovered floor lies below the landing relative tilt
  after exponential decay to `tIn(n+2)`. -/
  vthOld_lo : ∀ q, 2 ≤ q → q ≤ n + 1 →
    c.box.vthOldLoR * (Protocol.readout W P N1 k).sTilt P N1 k q ≤
      C.varthetaLandLo * (Protocol.readout W P N1 k).sTilt P N1 k q *
        Real.exp
          (-((C.c1 * (Protocol.readout W P N1 k).sigma (q - 1) *
            (Protocol.readout W P N1 k).sTilt P N1 k q +
          (if 3 ≤ q then C.c2 * (Protocol.readout W P N1 k).sTilt P N1 k (q - 1) *
            (Protocol.readout W P N1 k).sigma (q - 2) else 0)) *
          ((Protocol.readout W P N1 k).tIn (n + 2) - (Protocol.readout W P N1 k).tB q)))

/-- Adequate growth constants and the growth facts at stage `n + 1` give `InitCompatible`. -/
theorem initCompatible_of_growthFacts {c : GrowthBoxConsts} {C : StageAnalysis.HypConsts}
    {W : StageWindows}
    {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (hA : GrowthAdequate.Adequate c W C)
    (h : GrowthAdequate.GrowthFacts W P N1 k C c (n + 1)) : InitCompatible c C W P N1 k n where
  psiCap := h.psiCap
  normCapOne := h.normCapOne
  normCapCoef := h.normCapCoef
  normCap_top := h.normCap_top
  tiltS_pos := h.tiltS_pos
  lenLo := h.lenLo
  lenLo_one := h.lenLo_one
  lenHi := h.lenHi
  lenHi_one := h.lenHi_one
  z2_plant := h.z2_plant
  zeta2Floor_pos := h.zeta2Floor_pos
  CLenLo_nonneg := h.lenLo_nonneg
  z2C_eighth := hA.z2C_eighth
  phiPast_tilt_le_pi := h.phiPast_tilt_le_pi
  z2_top := h.z2_top
  ThetaOld := h.ThetaOld
  ThetaTop := h.ThetaTop
  OmegaTop := h.OmegaTop
  rLo := hA.slopeRatio_planting.1
  rHi := hA.slopeRatio_planting.2
  ustar0_pos := h.ustar0_pos
  seed_neg := h.seed_neg
  psi_lo := h.psi_planting_lo
  psi_hi := h.psi_planting_hi
  OmegaCap_lo := h.OmegaCap_lo
  OmegaCap_hi := h.OmegaCap_hi
  OmegaCap_nonneg := h.OmegaCap_nonneg
  phiPrev := h.phiPrev
  phiTop_lo := h.phiTop_lo
  phiTop_hi := h.phiTop_hi
  tiltS_top_range := h.tiltS_top_range
  vthTop_lo := h.vthTop_lo
  vthTop_hi := h.vthTop_hi
  OmPrev_lo := h.OmPrev_lo
  OmPrev_hi := h.OmPrev_hi
  chi_lo := h.chi_lo
  chi_hi := h.chi_hi
  rhoDrift_lo := h.rhoDrift_lo
  rhoDrift_hi := h.rhoDrift_hi
  aPrev := h.aPrev
  aPrev_nonneg := h.aPrev_nonneg
  OmOld_lo := h.OmOld_lo
  OmOld_hi := h.OmOld_hi
  aOld := h.aOld
  aTolLand_nonneg := h.aTolLand_nonneg
  vthOld_one_lo := h.vthOld_one_lo
  vthOld_one_hi := h.vthOld_one_hi
  vthOld_hi := h.vthOld_hi
  vthOld_lo := h.vthOld_lo

/-- For `det M = 1`, `adjT M p` is the covector `ζ`. -/
private theorem adjT_apply_eq_zeta {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m)
    (h : Mat2.det (x.M i) = 1) : adjT (x.M i) (P.p i) = Readings.zeta P x i := by
  unfold Readings.zeta
  rw [cotrans_eq_adjT h]

/-- The readout `Omega` of layer `i + 1` at the planting time is the planted `Omega i`. -/
private theorem initG_growthList_Omega (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {n : ℕ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (i : Fin (n + 2)) :
    (Protocol.readout W P N1 k).Omega (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 2)) =
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.Omega i := by
  rw [Bridge.readout_tIn_succ W P N1 k (n + 1), Bridge.readout_Omega_eq W P N1 k hidx i,
    InitGeneric.traj_tIn_eq_x0]

/-- The readout tilt of layer `i + 1` at the planting time is the planted chart angle. -/
private theorem initG_growthList_phi (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {n : ℕ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (i : Fin (n + 2)) :
    (Protocol.readout W P N1 k).phi (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 2)) =
        tiltChart (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i := by
  rw [Bridge.readout_tIn_succ W P N1 k (n + 1), Bridge.readout_phi_eq W P N1 k hidx i,
    InitGeneric.traj_tIn_eq_x0, InitGeneric.stageOut_P_eq]
  rfl

/-- Each inherited covector `ζ i` is planted with second coordinate at least `z2C`. -/
private theorem initG_growthList_z2 (c : GrowthBoxConsts) (W : StageWindows)
    (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts) {n : ℕ}
    (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (n + 2))
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (hc : InitCompatible c C W P N1 k n) (i : Fin (n + 2)) (hi : i.val ≤ n) :
    c.box.z2C ≤ (Readings.zeta (Protocol.Readout.stageSetup
      (Protocol.protocolData W.CS P N1 k) (n + 1)).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i) 1 := by
  have hPF := InitGeneric.planting_facts_of_hypH hH hidx
  have htIn : (Protocol.readout W P N1 k).tIn (n + 2) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) :=
    Bridge.readout_tIn_succ W P N1 k (n + 1)
  have hphi := initG_growthList_phi W P N1 k hidx
  have hz2pos :
      0 <
      (Readings.zeta (Protocol.Readout.stageSetup
        (Protocol.protocolData W.CS P N1 k) (n + 1)).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i) 1 :=
    hc.zeta2Floor_pos.trans_le (hPF.zeta2_floor i hi)
  have hlen := (hPF.zeta_len i hi).1
  have hcos1 :
      C.lenLo * Real.cos (C.phiPast * Protocol.Readout.tiltS
        (Protocol.protocolData W.CS P N1 k) (i.val + 1)) ≤
      C.lenLo := by
    have :=
      Real.cos_le_one (C.phiPast * Protocol.Readout.tiltS
          (Protocol.protocolData W.CS P N1 k) (i.val + 1))
    nlinarith [hc.CLenLo_nonneg]
  refine (hc.z2_plant i (by omega)).trans ?_
  rcases Nat.lt_or_ge (i.val + 1) (n + 1) with hold | hpar
  · have hchart := GrowthReadings.chart_zeta_eq_smul_unitAt
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i hz2pos
    have hζ1 :
        (Readings.zeta (Protocol.Readout.stageSetup
          (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i) 1 =
        ‖Readings.zeta (Protocol.Readout.stageSetup
          (Protocol.protocolData W.CS P N1 k) (n + 1)).P
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i‖ *
        Real.cos
          (tiltChart (Protocol.Readout.stageSetup
            (Protocol.protocolData W.CS P N1 k) (n + 1)).P
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
            i) := by
      conv_lhs => rw [hchart]
      rw [PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord _).2]
      rfl
    have htB : (Protocol.readout W P N1 k).tB (i.val + 1 + 1) ≤
        (Protocol.readout W P N1 k).tIn (n + 2) := by
      rw [(hH.times (i.val + 1 + 1) (by omega) (by omega)).2.2.2]
      have hch := IndexAt.chain_of_hypH hH
      have hmono : ∀ a b : ℕ, a ≤ b → b ≤ n + 1 →
          Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) a ≤
            Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) b := by
        intro a b hab hb
        induction b with
        | zero => rw [Nat.le_zero.1 hab]
        | succ b ih =>
          rcases Nat.lt_or_ge a (b + 1) with hlt | hge
          · exact (ih (by omega) (by omega)).trans (hch b (by omega)).le
          · rw [le_antisymm hab hge]
      rw [Bridge.readout_tIn_succ, htIn]
      exact hmono (i.val + 2) (n + 1) (by omega) le_rfl
    have hpast := hH.past_phi (i.val + 1) (by omega) (by omega) _ ⟨htB, le_rfl⟩
    rw [hphi i, readout_sTilt_eq_tiltS W P N1 k (i.val + 1)] at hpast
    have hpi := hc.phiPast_tilt_le_pi i (by omega)
    have hcos :
        Real.cos (C.phiPast * Protocol.Readout.tiltS
          (Protocol.protocolData W.CS P N1 k) (i.val + 1)) ≤
        Real.cos
          (tiltChart (Protocol.Readout.stageSetup
            (Protocol.protocolData W.CS P N1 k) (n + 1)).P
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
            i) := by
      rw [← Real.cos_abs (tiltChart _ _ i)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi hpast
    have hcosφ :
        0 ≤
        Real.cos
        (tiltChart (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i) := by
      by_contra hneg
      have hneg' := lt_of_not_ge hneg
      have := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg (Readings.zeta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i))
          hneg'.le
      rw [← hζ1] at this
      exact absurd hz2pos (not_lt.2 this)
    rw [hζ1]
    calc C.lenLo * Real.cos (C.phiPast * Protocol.Readout.tiltS
        (Protocol.protocolData W.CS P N1 k) (i.val + 1))
        ≤ C.lenLo * Real.cos (tiltChart
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i) :=
          mul_le_mul_of_nonneg_left hcos hc.CLenLo_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_right hlen hcosφ
  · have hin : i = ⟨n, by omega⟩ := Fin.ext (by simp only; omega)
    have hζ0 :
        (Readings.zeta (Protocol.Readout.stageSetup
          (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i)
          0 = 0 := by
      rw [hin]; exact hPF.land_zeta1
    have hζ1 :
        (Readings.zeta (Protocol.Readout.stageSetup
          (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i) 1 =
        ‖Readings.zeta (Protocol.Readout.stageSetup
          (Protocol.protocolData W.CS P N1 k) (n + 1)).P
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
            i‖ := by
      have hsq :
          ‖Readings.zeta (Protocol.Readout.stageSetup
            (Protocol.protocolData W.CS P N1 k) (n + 1)).P
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
            i‖ ^ 2 =
          ((Readings.zeta (Protocol.Readout.stageSetup
            (Protocol.protocolData W.CS P N1 k) (n + 1)).P
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
              i) 1) ^ 2 := by
        rw [normSq_coord, hζ0]; ring
      exact ((sq_eq_sq₀ (norm_nonneg _) hz2pos.le).1 hsq).symm
    rw [hζ1]
    exact hcos1.trans hlen

/-- The planted top layer has slope ratio exactly one. -/
private theorem initG_growthList_slopeRatio (c : GrowthBoxConsts) (W : StageWindows)
    (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts) {n : ℕ}
    (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (n + 2))
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (hc : InitCompatible c C W P N1 k n) :
    SlopeRatio.slopeRatio
      (Frozen.ofStage c.cap (Protocol.protocolData W.CS P N1 k) (n + 1)).ustar0
      (Frozen.ofStage c.cap (Protocol.protocolData W.CS P N1 k) (n + 1)).seedAmp
        (Fin.last (n + 1))
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 = 1 := by
  have hPF := InitGeneric.planting_facts_of_hypH hH hidx
  unfold SlopeRatio.slopeRatio
  have hsd :
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.seed <
      0 :=
    hc.seed_neg
  have hS : (Frozen.ofStage c.cap (Protocol.protocolData W.CS P N1 k) (n + 1)).seedAmp =
      -(Protocol.Readout.stageSetup
        (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.seed := by
    change -((Protocol.Readout.stageSetup
        (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.Theta
      (Fin.last (n + 1))) = _
    rw [hPF.top_Theta]
  have hU : (Frozen.ofStage c.cap (Protocol.protocolData W.CS P N1 k) (n + 1)).ustar0 =
      Readings.ustar (Protocol.protocolData W.CS P N1 k).pr.eta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
          (Fin.last (n + 1)) := rfl
  rw [hPF.top_Omega, hPF.top_Theta, hS, ← hU]
  rw [min_eq_left (by linarith)]
  exact div_self (mul_ne_zero hc.ustar0_pos.ne' hsd.ne)

/-- The planted state of stage `n + 1` satisfies every box of the recovered growth list. -/
private theorem initG_growthList_specs (c : GrowthBoxConsts) (W : StageWindows)
    (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts) {n : ℕ}
    (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (n + 2))
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (hc : InitCompatible c C W P N1 k n) :
    ∀ b ∈ growthList c (Protocol.protocolData W.CS P N1 k) (n + 1),
      b.lo' ≤ b.f (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 ∧
        b.f (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 ≤
          b.hi' := by
  have hPF := InitGeneric.planting_facts_of_hypH hH hidx
  have hx0 := InitGeneric.traj_tIn_eq_x0 (Protocol.protocolData W.CS P N1 k) (n + 1)
  have hP := InitGeneric.stageOut_P_eq (Protocol.protocolData W.CS P N1 k) (n + 1)
  have htIn : (Protocol.readout W P N1 k).tIn (n + 2) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) :=
    Bridge.readout_tIn_succ W P N1 k (n + 1)
  have hOm := initG_growthList_Omega W P N1 k hidx
  have hA : ∀ i : Fin (n + 2), (Protocol.readout W P N1 k).Aamp P N1 (i.val + 1)
      ((Protocol.readout W P N1 k).tIn (n + 2)) =
        Readings.Aamp (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i := by
    intro i
    rw [htIn, Bridge.readout_Aamp_eq_Aamp W P N1 k hidx i, hx0, hP]
  have hphi := initG_growthList_phi W P N1 k hidx
  have hpsi : (Protocol.readout W P N1 k).psi ((Protocol.readout W P N1 k).tIn (n + 2)) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.psi := by
    have hle : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
        Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) := by
      rw [Bridge.protocolData_tin, ← htIn, ← hH.tIn_one]
      exact InitGeneric.tIn_one_le hH (n + 2) (by omega) le_rfl
    rw [htIn, Bridge.readout_psi_eq W P N1 k hle hidx, hx0]
  have hsig : ∀ i : Fin (n + 2), (Protocol.readout W P N1 k).sigma (i.val + 1) =
      Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k) i.val :=
    fun i ↦ Bridge.readout_sigma_succ W P N1 k i.val
  have hsigpos : ∀ i : Fin (n + 2), i.val ≤ n →
      0 < Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k) i.val := by
    intro i hi
    rw [← hsig i]
    exact hH.sigma_pos (i.val + 1) (by omega)
  have hs : ∀ i : Fin (n + 2), (Protocol.readout W P N1 k).sTilt P N1 k (i.val + 1) =
      Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) i.val :=
    fun i ↦ readout_sTilt_eq_tiltS W P N1 k i.val
  have hvth0 : ∀ i : Fin (n + 2), i.val = 0 →
      relTilt (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i =
          P.sStar := by
    intro i hi
    have h := vartheta_one_at_tIn hH
    unfold SkeletonReadout.vartheta SkeletonReadout.tilt at h
    rw [ite_eq_right one_ne_zero, Nat.sub_self, ite_eq_left rfl] at h
    have hp := hphi i
    simp only [hi, zero_add] at hp
    rw [hp, hpsi, sub_neg_eq_add] at h
    rw [relTilt_of_eq_zero _ _ hi]
    exact h
  have hvth : ∀ i j : Fin (n + 2), i.val ≠ 0 → j.val = i.val - 1 →
      (Protocol.readout W P N1 k).vartheta (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 2)) =
      relTilt (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i := by
    intro i j hi hj
    have e : i.val + 1 - 1 = j.val + 1 := by omega
    unfold SkeletonReadout.vartheta SkeletonReadout.tilt
    rw [e, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.succ_ne_zero _), hphi i, hphi j,
      relTilt_of_ne_zero _ _ hi hj]
  intro b hb
  rw [growthList_eq] at hb
  have hprev : prevIdx (n + 1) = (⟨n, by omega⟩ : Fin (n + 2)) := Fin.ext rfl
  have htop_tilt :
      tiltChart (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
        (Fin.last (n + 1)) =
      Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (n + 1) := by
    unfold tiltChart Readings.ehat
    rw [hPF.top_zeta, unitVec_of_norm_one (by rw [← hPF.top_zeta]; exact hPF.top_zeta_norm),
      (Mat2.unitAt_coord _).1]
    exact Real.arcsin_sin hc.tiltS_top_range.1 hc.tiltS_top_range.2
  have hprev_tilt :
      tiltChart (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
        ⟨n, by omega⟩ = 0 :=
    hPF.land_phi
  rcases mem_specs.1 hb with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      (⟨i, hi, rfl⟩ | ⟨i, hi, rfl | rfl⟩)
  · dsimp only [boxPhiPrev]
    rw [hprev, hprev_tilt]
    exact ⟨neg_nonpos.2 hc.phiPrev, hc.phiPrev⟩
  · dsimp only [boxPhiTop]
    rw [htop_tilt]
    exact ⟨hc.phiTop_lo, hc.phiTop_hi⟩
  · dsimp only [boxVarthetaTop]
    rw [relTilt_of_ne_zero _ _ (i := Fin.last (n + 1)) (j := ⟨n, by omega⟩)
      (by rw [Fin.val_last]; omega) (by rw [Fin.val_last]; simp), htop_tilt, hprev_tilt, sub_zero]
    exact ⟨hc.vthTop_lo, hc.vthTop_hi⟩
  · dsimp only [boxOmegaPrev]
    rw [hprev, hPF.land_Omega]
    exact ⟨neg_nonpos.2 hc.OmPrev_lo, hc.OmPrev_hi⟩
  · dsimp only [boxZetaLenTop]
    rw [hPF.top_zeta_norm]
    exact ⟨hc.chi_lo, hc.chi_hi⟩
  · dsimp only [boxRhoDriftPrev]
    rw [show Readings.rho (Protocol.Readout.stageSetup
        (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
          (prevIdx (n + 1)) -
        (Frozen.ofStage c.cap (Protocol.protocolData W.CS P N1 k) (n + 1)).rho0 =
          0 from sub_self _]
    exact ⟨hc.rhoDrift_lo, hc.rhoDrift_hi⟩
  · dsimp only [boxAratioPrev]
    unfold ampRatio
    rw [hprev]
    have h := hPF.land_Aratio
    rw [Bridge.readout_sigma_succ W P N1 k n] at h
    change 1 - c.box.aPrevR ≤ Readings.Aamp _ _ ⟨n, _⟩ /
        Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k) n ^ 2 ∧
      Readings.Aamp _ _ ⟨n, _⟩ / Protocol.Readout.sigma
        (Protocol.protocolData W.CS P N1 k) n ^ 2 ≤
        1 + c.box.aPrevR
    exact ⟨by linarith [h.1, hc.aPrev], by linarith [h.2, hc.aPrev_nonneg]⟩
  · dsimp only [boxSlopeRatio]
    rw [initG_growthList_slopeRatio c W P N1 k C hH hidx hc]
    exact ⟨hc.rLo, hc.rHi⟩
  · dsimp only [boxPsi]
    exact ⟨hc.psi_lo, hc.psi_hi⟩
  · dsimp only [boxVarthetaAll]
    have hi' := mem_lowerLayers.1 hi
    by_cases h0 : i.val = 0
    · rw [hvth0 i h0]
      have : (Frozen.ofStage c.cap (Protocol.protocolData W.CS P N1 k) (n + 1)).s i =
          Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) 0 := by
        change Protocol.Readout.tiltS _ i.val = _
        rw [h0]
      rw [this]
      exact ⟨hc.vthOld_one_lo, hc.vthOld_one_hi⟩
    · have hw := vartheta_at_tIn hH (i.val + 1) (by omega) (by omega)
      rw [hvth i ⟨i.val - 1, by omega⟩ h0 rfl] at hw
      have hlo := hc.vthOld_lo (i.val + 1) (by omega) (by omega)
      have hhi := hc.vthOld_hi (i.val + 1) (by omega) (by omega)
      rw [hs i] at hlo hhi hw
      change c.box.vthOldLoR * Protocol.Readout.tiltS _ i.val ≤ _ ∧
          _ ≤ c.box.vthOldHiR * Protocol.Readout.tiltS _ i.val
      exact ⟨hlo.trans hw.1, hw.2.trans hhi⟩
  · dsimp only [boxOmegaOld]
    have hi' := mem_oldLayers.1 hi
    have hw := omega_at_tIn hH (i.val + 1) (by omega) (by omega)
    have hhi := hc.OmOld_hi (i.val + 1) (by omega) (by omega)
    rw [hOm i, hsig i] at hw
    rw [hsig i] at hhi
    have hσ := hsigpos i (by omega)
    have hlo' := mul_le_mul_of_nonneg_right hc.OmOld_lo hσ.le
    change c.box.OmOldLoR * Protocol.Readout.sigma _ i.val ≤ _ ∧
        _ ≤ c.box.OmOldHiR * Protocol.Readout.sigma _ i.val
    constructor
    · linarith [hw.1]
    · linarith [hw.2]
  · dsimp only [boxAratioOld]
    have hi' := mem_oldLayers.1 hi
    have hw := aratio_at_tIn hH (i.val + 1) (by omega) (by omega)
    have ha := hc.aOld (i.val + 1) (by omega) (by omega)
    rw [hA i, hsig i] at hw
    unfold ampRatio
    change 1 - c.box.aOldR ≤ _ / Protocol.Readout.sigma _ i.val ^ 2 ∧
        _ / Protocol.Readout.sigma _ i.val ^ 2 ≤ 1 + c.box.aOldR
    exact ⟨by linarith [hw.1, ha, hc.aTolLand_nonneg], by linarith [hw.2, ha, hc.aTolLand_nonneg]⟩

/-- Under `HypH` at stage `n + 2` with `InitCompatible`, the planted state of protocol stage `n + 1`
lies in the recovered growth bands. -/
theorem initG_growthList (c : GrowthBoxConsts) (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (C : StageAnalysis.HypConsts) {n : ℕ}
    (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (n + 2))
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (hc : InitCompatible c C W P N1 k n) :
    (Protocol.StageSetup.Boxes.ofList (growthList c (Protocol.protocolData W.CS P N1 k) (n + 1))
        (growthC c (Protocol.protocolData W.CS P N1 k) (n + 1))).InRecovered
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 := by
  have hPF := InitGeneric.planting_facts_of_hypH hH hidx
  have hOm := initG_growthList_Omega W P N1 k hidx
  have hsig : ∀ i : Fin (n + 2), (Protocol.readout W P N1 k).sigma (i.val + 1) =
      Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k) i.val :=
    fun i ↦ Bridge.readout_sigma_succ W P N1 k i.val
  have hsigpos : ∀ i : Fin (n + 2), i.val ≤ n →
      0 < Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k) i.val := by
    intro i hi
    rw [← hsig i]
    exact hH.sigma_pos (i.val + 1) (by omega)
  have hs : ∀ i : Fin (n + 2), (Protocol.readout W P N1 k).sTilt P N1 k (i.val + 1) =
      Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) i.val :=
    fun i ↦ readout_sTilt_eq_tiltS W P N1 k i.val
  rw [Protocol.StageSetup.Boxes.ofList_inRecovered]
  refine ⟨?_, ?_⟩
  · change _ ∈ confining c.box _ (Frozen.ofStage c.cap _ (n + 1))
    unfold confining
    rw [Set.mem_ofPred_eq]
    refine ⟨hPF.psi_abs.trans hc.psiCap, fun i ↦ ?_⟩
    rcases Nat.lt_or_ge i.val (n + 1) with hlt | hge
    · have hi : i.val ≤ n := by omega
      have hdet := hPF.det_one i hi
      have hzeta := adjT_apply_eq_zeta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P _ i hdet
      have hPpos := hPF.P_pos i hi
      refine ⟨hdet, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hn := (hPF.norm_frame i hi).1
        change ‖_‖ ≤ (if i.val = 0 then c.cap.normCapOne else
          c.cap.normCapCoef / Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) i.val)
        by_cases h0 : i.val = 0
        · rw [ite_eq_left h0]
          rw [ite_eq_left (by omega)] at hn
          exact hn.trans hc.normCapOne
        · rw [ite_eq_right h0]
          rw [ite_eq_right (by omega), hs i] at hn
          exact hn.trans (div_le_div_of_nonneg_right hc.normCapCoef
              (hc.tiltS_pos i.val (by omega)).le)
      · rw [hzeta]
        exact hc.lenLo.trans (hPF.zeta_len i hi).1
      · rw [hzeta]
        exact (hPF.zeta_len i hi).2.trans hc.lenHi
      · rw [hzeta]
        refine (fun hmain : c.box.z2C ≤ (Readings.zeta
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i) 1 ↦
          ⟨hc.z2C_eighth.trans hmain, fun _ ↦ hmain⟩) ?_
        exact initG_growthList_z2 c W P N1 k C hH hidx hc i hi
      · rw [show (Frozen.ofStage c.cap (Protocol.protocolData W.CS P N1 k) (n + 1)).ThetaCap i =
            c.cap.ThetaOldCoef * Readings.Pamp
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i from
          ite_eq_right (show ¬ (i.val = n + 1) by omega)]
        have hP' : Readings.Pamp (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k)
            (n + 1)).x0 i = -((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k)
              (n + 1)).x0.Theta i) := rfl
        rw [hP'] at hPpos ⊢
        rw [abs_of_neg (by linarith)]
        nlinarith [hc.ThetaOld]
      · rw [show (Frozen.ofStage c.cap (Protocol.protocolData W.CS P N1 k) (n + 1)).OmegaCap i =
            c.cap.OmOldCoef * Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k) i.val from
          ite_eq_right (show ¬ (i.val = n + 1) by omega)]
        rcases Nat.lt_or_ge i.val n with hlt' | hge'
        · have hw := omega_at_tIn hH (i.val + 1) (by omega) (by omega)
          have hhi := hc.OmegaCap_hi (i.val + 1) (by omega) (by omega)
          rw [hOm i, hsig i] at hw
          rw [hsig i] at hhi
          have hσ := hsigpos i hi
          have hlo' := mul_le_mul_of_nonneg_right hc.OmegaCap_lo hσ.le
          rw [abs_le]
          constructor
          · linarith [hw.1]
          · linarith [hw.2]
        · have hin : i = ⟨n, by omega⟩ := Fin.ext (by change i.val = n; omega)
          rw [hin, hPF.land_Omega, abs_zero]
          exact mul_nonneg hc.OmegaCap_nonneg (hsigpos ⟨n, by omega⟩ le_rfl).le
    · have hi : i = Fin.last (n + 1) := Fin.ext (by rw [Fin.val_last]; omega)
      subst hi
      have htopval : (Fin.last (n + 1)).val = n + 1 := Fin.val_last _
      have hz : adjT ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.M
          (Fin.last (n + 1))) ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k)
            (n + 1)).P.p (Fin.last (n + 1))) =
          Mat2.unitAt (Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (n + 1)) := by
        rw [adjT_apply_eq_zeta _ _ _ hPF.top_det, hPF.top_zeta]
        rfl
      have hnorm1 :
          ‖Mat2.unitAt (Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k) (n + 1))‖ =
          1 := by
        rw [← hz, adjT_apply_eq_zeta _ _ _ hPF.top_det]
        exact hPF.top_zeta_norm
      refine ⟨hPF.top_det, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change ‖_‖ ≤ (if (Fin.last (n + 1)).val = 0 then c.cap.normCapOne else
          c.cap.normCapCoef / Protocol.Readout.tiltS (Protocol.protocolData W.CS P N1 k)
              (Fin.last (n + 1)).val)
        rw [ite_eq_right (by rw [htopval]; omega), htopval, hPF.top_M]
        exact ContinuousLinearMap.norm_id_le.trans
          ((one_le_div (hc.tiltS_pos (n + 1) le_rfl)).2 hc.normCap_top)
      · rw [hz, hnorm1]
        exact hc.lenLo_one
      · rw [hz, hnorm1]
        exact hc.lenHi_one
      · rw [hz, (Mat2.unitAt_coord _).2]
        exact ⟨hc.z2C_eighth.trans hc.z2_top, fun _ ↦ hc.z2_top⟩
      · rw [hPF.top_Theta]
        exact hc.ThetaTop
      · exact hc.OmegaTop
  · exact initG_growthList_specs c W P N1 k C hH hidx hc

end InitGrowth
end StageAux
end Skeleton
end AffineCore
