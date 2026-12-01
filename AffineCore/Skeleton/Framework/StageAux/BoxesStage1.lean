/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.RunBoxes
public import AffineCore.Design.Statement.Schedule
public import AffineCore.Skeleton.Framework.StageAux.Stage1GrowthSet
public import AffineCore.Skeleton.Framework.StageAux.Stage1SteerSet
import AffineCore.Skeleton.Framework.StageAux.Stage1Plant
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
import Mathlib.Tactic.Basify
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Boxes of the first stage

The first stage has a single layer on the base, and its boxes are simpler than the generic ones.
Growth and blend carry no band at all, only a compact set: the arc `Stage1GrowthSet.arc` of states
`(ψ = 0, M = id, Θ, u0 Θ)` traced by the exact growing mode. The steer phase has one box, for the
angle `ψ`, and the compact set `Stage1SteerSet.box`. `FirstStageBoxConsts` holds the numbers of the
first stage, `consts1` reads them off the protocol and the letters `FirstStageLetters`, and
`runData1` packs the three phases into the `StageRunData` of stage `0`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace BoxesStage1

open Protocol.StageSetup

/-- The numbers of the first stage used by its boxes: the tilt `s`, the slope `u0`, the seed, the
rate `Γ`, the horizon and blend length, the target, the bound `psiPlus` on `ψ`, the bands for `Θ`
and `Ω` in the steer box, and the bound `taMax` on the growth time. -/
structure FirstStageBoxConsts where
  /-- The tilt of the first stage. -/
  s : ℝ
  /-- The growing-mode slope `N / sqrt A0` of the first layer. -/
  u0 : ℝ
  /-- The planted amplitude `Θ` of the first layer. -/
  seed : ℝ
  /-- The rate `Γ` of the first stage. -/
  gam : ℝ
  /-- The horizon of the growth phase. -/
  hG : ℝ
  /-- The target amplitude. -/
  target : ℝ
  /-- The blend length `blendLen / Γ`. -/
  hB : ℝ
  /-- Upper bound on `ψ` during the steer. -/
  psiPlus : ℝ
  /-- Lower edge of `Θ` in the steer box. -/
  thetaLo : ℝ
  /-- Upper edge of `Θ` in the steer box. -/
  thetaHi : ℝ
  /-- Lower edge of `Ω` in the steer box. -/
  omegaLo : ℝ
  /-- Upper edge of `Ω` in the steer box. -/
  omegaHi : ℝ
  /-- Bound on the growth time. -/
  taMax : ℝ

namespace FirstStageBoxConsts

/-- Conditions on the first stage numbers: `0 ≤ s < 1`, `s ≤ psiPlus < s + 1` and `psiPlus ≤ π`. -/
structure Valid (c : FirstStageBoxConsts) : Prop where
  /-- The first-stage tilt is nonnegative. -/
  s_nonneg : 0 ≤ c.s
  /-- The first-stage tilt is smaller than one. -/
  s_lt_one : c.s < 1
  /-- The first-stage angle cap includes the prescribed tilt. -/
  s_le_psiPlus : c.s ≤ c.psiPlus
  /-- The first-stage angle cap is less than one above the prescribed tilt. -/
  psiPlus_lt : c.psiPlus < c.s + 1
  /-- The first-stage angle cap does not exceed pi. -/
  psiPlus_le_pi : c.psiPlus ≤ Real.pi

end FirstStageBoxConsts

/-- Growth boxes of the first stage: no band, and the compact set is the growing-mode arc from the
seed. -/
@[expose] def growthBoxes1 (c : FirstStageBoxConsts) : Boxes 0 :=
  Boxes.ofList [] (Stage1GrowthSet.arc c.u0 c.seed c.gam c.hG)

/-- Blend boxes of the first stage: no band, and the compact set is the growing-mode arc from the
target. -/
@[expose] def blendBoxes1 (c : FirstStageBoxConsts) : Boxes 0 :=
  Boxes.ofList [] (Stage1GrowthSet.arc c.u0 (-c.target) c.gam c.hB)

/-- The steer box of the first stage for `ψ`: assumed in `[s - 1, s + 1]`, recovered in
`[0, psiPlus]`. -/
@[expose] def psiBox (c : FirstStageBoxConsts) : Boxes.BoxSpec 0 :=
  { f := fun x ↦ x.psi, lo := c.s - 1, hi := c.s + 1, lo' := 0, hi' := c.psiPlus }

/-- Steer boxes of the first stage: the box `psiBox` and the compact set `Stage1SteerSet.box`. -/
@[expose] def steerBoxes1 (c : FirstStageBoxConsts) : Boxes 0 :=
  Boxes.ofList [psiBox c]
    (Stage1SteerSet.box 0 c.psiPlus c.thetaLo c.thetaHi c.omegaLo c.omegaHi)

/-- The run data of the first stage: the three box records turned into one-sided constraints, with
the growth time bound `taMax`. -/
@[expose] def runData1 (c : FirstStageBoxConsts) (taMax : ℝ) : Protocol.StageSetup.StageRunData 0 :=
  ⟨(growthBoxes1 c).toRunData, (blendBoxes1 c).toRunData, (steerBoxes1 c).toRunData, taMax⟩

/-- A state is in the recovered blend set of the first stage exactly when it lies on the blend
arc. -/
theorem blendBoxes1_inRecovered (c : FirstStageBoxConsts) (x : StageState 1) :
    (blendBoxes1 c).InRecovered x ↔ x ∈ Stage1GrowthSet.arc c.u0 (-c.target) c.gam c.hB := by
  rw [blendBoxes1, Boxes.ofList_inRecovered]; simp

/-- A state is in the assumed steer bands of the first stage exactly when `ψ ∈ [s - 1, s + 1]`. -/
theorem steerBoxes1_inAssumed (c : FirstStageBoxConsts) (x : StageState 1) :
    (steerBoxes1 c).InAssumed x ↔ x.psi ∈ Icc (c.s - 1) (c.s + 1) := by
  rw [steerBoxes1, Boxes.ofList_inAssumed]
  simp [psiBox, mem_Icc]

/-- A state is in the recovered steer bands of the first stage exactly when it lies in the steer box
and `ψ ∈ [0, psiPlus]`. -/
theorem steerBoxes1_inRecovered (c : FirstStageBoxConsts) (x : StageState 1) :
    (steerBoxes1 c).InRecovered x ↔
      x ∈ Stage1SteerSet.box 0 c.psiPlus c.thetaLo c.thetaHi c.omegaLo c.omegaHi ∧
        x.psi ∈ Icc 0 c.psiPlus := by
  rw [steerBoxes1, Boxes.ofList_inRecovered]
  simp [psiBox, mem_Icc]

/-- The steer boxes of the first stage are well formed on `Uopen` when `p 0 = unitAt s`,
`detLo < 1`, `lenLo < 1` and `z2Lo < cos psiPlus`. -/
theorem steerBoxes1_wellFormed (c : FirstStageBoxConsts) (hc : c.Valid) {th : StageField.Thresholds}
    {P : Planting 1} (hp : P.p 0 = Mat2.unitAt c.s) (hdet : th.detLo < 1) (hlen : th.lenLo < 1)
    (hz2 : th.z2Lo < Real.cos c.psiPlus) :
    (steerBoxes1 c).WellFormed (StageField.Uopen th P) := by
  refine Boxes.ofList_wellFormed _ _ ?_ ?_ ?_ (Stage1SteerSet.isCompact_box _ _ _ _ _ _)
    (Stage1SteerSet.box_subset_Uopen hp hdet hlen hc.psiPlus_le_pi
      (fun ψ hψ ↦ Stage1SteerSet.abs_sub_le_of_mem_Icc hc.s_nonneg hc.s_le_psiPlus hψ) hz2 _ _ _ _)
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact StageState.continuous_psi.continuousOn
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    change c.s - 1 < 0
    linarith [hc.s_lt_one]
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    change c.psiPlus < c.s + 1
    exact hc.psiPlus_lt

/-- Letters of the first stage boxes: the bound `psiPlus` on `ψ` and the coefficients of the `Θ` and
`Ω` bands of the steer box. -/
structure FirstStageLetters where
  /-- Bound on `ψ` in the first stage steer box. -/
  psiPlus : ℝ
  /-- Coefficient of the target in the lower `Θ` edge. -/
  cThetaLo : ℝ
  /-- Coefficient of the target in the upper `Θ` edge. -/
  cThetaHi : ℝ
  /-- Coefficient of `N target / sqrt A0` in the `Ω` edges. -/
  cOmega : ℝ

/-- The first stage letters chosen from the design: `psiPlus` of the design, `Θ` between
`-(1 + 1/Λ1) e²` and `-1` times the target, and the matching `Ω` coefficient. -/
@[expose] def FirstStageLetters.ofLetters (P : DesignParams) : FirstStageLetters :=
  { psiPlus := P.psiPlus
    cThetaLo := -((1 + 1 / P.Lambda1) * Real.exp 1 * Real.exp 1)
    cThetaHi := -1
    cOmega := (2 * (1 + 1 / P.Lambda1) * P.cLam - 1) * (1 + 1 / P.Lambda1) *
        Real.exp 1 * Real.exp 1 }

/-- Range of the first stage letters: `psiPlus` between the design's `psiPlus` and `s* + 1`, at most
`π` with `cos psiPlus > 1/2`, and the `Θ` and `Ω` coefficients at least as wide as `ofLetters`. -/
structure FirstStageLetters.Valid (k : FirstStageLetters) (P : DesignParams) : Prop where
  /-- The chosen angle cap dominates the design cap. -/
  psiPlus_ge : P.psiPlus ≤ k.psiPlus
  /-- The chosen angle cap stays below `sStar + 1`. -/
  psiPlus_lt : k.psiPlus < P.sStar + 1
  /-- The chosen angle cap does not exceed pi. -/
  psiPlus_le_pi : k.psiPlus ≤ Real.pi
  /-- The cosine at the chosen angle cap is strictly greater than one half. -/
  cos_psiPlus : 1 / 2 < Real.cos k.psiPlus
  /-- The lower `Theta` coefficient allows the prescribed exponential losses. -/
  cThetaLo_le : k.cThetaLo ≤ -((1 + 1 / P.Lambda1) * Real.exp 1 * Real.exp 1)
  /-- The upper `Theta` coefficient is at least minus one. -/
  cThetaHi_ge : -1 ≤ k.cThetaHi
  /-- The vorticity coefficient dominates the growth and exponential-loss factors. -/
  cOmega_ge : (2 * (1 + 1 / P.Lambda1) * P.cLam - 1) * (1 + 1 / P.Lambda1) * Real.exp 1 *
    Real.exp 1 ≤ k.cOmega

/-- The first stage numbers read off protocol stage `0` and the letters: tilt, slope `N / sqrt A0`,
seed, rate, lengths, target, the steer bands and `taMax = log (target / -seed) / Γ`. -/
@[expose] def consts1 (k : FirstStageLetters) (pd : Protocol.ProtocolData) : FirstStageBoxConsts :=
  { s := (Protocol.Readout.stageSetup pd 0).inp.sAngle
    u0 := (Protocol.Readout.stageSetup pd 0).P.Nlay 0 /
        Real.sqrt (Protocol.Readout.stageSetup pd 0).P.A0
    seed := (Protocol.Readout.stageSetup pd 0).inp.seed
    gam := (Protocol.Readout.stageSetup pd 0).inp.Gam
    hG := (Protocol.Readout.stageSetup pd 0).inp.horizon
    target := (Protocol.Readout.stageSetup pd 0).inp.target
    hB := (Protocol.Readout.stageSetup pd 0).inp.blendLen /
        (Protocol.Readout.stageSetup pd 0).inp.Gam
    psiPlus := k.psiPlus
    thetaLo := k.cThetaLo * (Protocol.Readout.stageSetup pd 0).inp.target
    thetaHi := k.cThetaHi * (Protocol.Readout.stageSetup pd 0).inp.target
    omegaLo := -(k.cOmega * ((Protocol.Readout.stageSetup pd 0).P.Nlay 0 /
      Real.sqrt (Protocol.Readout.stageSetup pd 0).P.A0 *
        (Protocol.Readout.stageSetup pd 0).inp.target))
    omegaHi := k.cOmega * ((Protocol.Readout.stageSetup pd 0).P.Nlay 0 /
      Real.sqrt (Protocol.Readout.stageSetup pd 0).P.A0 *
        (Protocol.Readout.stageSetup pd 0).inp.target)
    taMax := Real.log ((Protocol.Readout.stageSetup pd 0).inp.target /
        -(Protocol.Readout.stageSetup pd 0).inp.seed) / (Protocol.Readout.stageSetup pd 0).inp.Gam }

/-- The `ψ` box of the first stage with the protocol numbers. -/
@[expose] def specPsi (k : FirstStageLetters) (pd : Protocol.ProtocolData) : Boxes.BoxSpec 0 :=
  psiBox (consts1 k pd)

/-- The growth box list of the first stage, empty. -/
@[expose] def growthList1 (_k : FirstStageLetters) (_pd : Protocol.ProtocolData) :
    List (Boxes.BoxSpec 0) := []

/-- The blend box list of the first stage, empty. -/
@[expose]
def blendList1 (_k : FirstStageLetters) (_pd : Protocol.ProtocolData) : List (Boxes.BoxSpec 0) := []

/-- The steer box list of the first stage, the single box `specPsi`. -/
@[expose]
def steerList1 (k : FirstStageLetters) (pd : Protocol.ProtocolData) : List (Boxes.BoxSpec 0) :=
  [specPsi k pd]

/-- The compact growth set of the first stage, the arc from the seed over the horizon. -/
@[expose] def CG1 (k : FirstStageLetters) (pd : Protocol.ProtocolData) : Set (StageState 1) :=
  Stage1GrowthSet.arc (consts1 k pd).u0 (consts1 k pd).seed (consts1 k pd).gam (consts1 k pd).hG

/-- The compact blend set of the first stage, the arc from the target over the blend length. -/
@[expose] def CB1 (k : FirstStageLetters) (pd : Protocol.ProtocolData) : Set (StageState 1) :=
  Stage1GrowthSet.arc (consts1 k pd).u0 (-(consts1 k pd).target) (consts1 k pd).gam
    (consts1 k pd).hB

/-- The compact steer set of the first stage. -/
@[expose] def CS1 (k : FirstStageLetters) (pd : Protocol.ProtocolData) : Set (StageState 1) :=
  Stage1SteerSet.box 0 (consts1 k pd).psiPlus (consts1 k pd).thetaLo (consts1 k pd).thetaHi
    (consts1 k pd).omegaLo (consts1 k pd).omegaHi

/-- The growth time of the first stage, `log (target / -seed) / Γ`. -/
@[expose] def taMax1 (pd : Protocol.ProtocolData) : ℝ :=
  Real.log ((Protocol.Readout.stageSetup pd 0).inp.target /
    -(Protocol.Readout.stageSetup pd 0).inp.seed) /
    (Protocol.Readout.stageSetup pd 0).inp.Gam

/-- The planted unit vector of protocol stage `0` is `unitAt s` for the tilt `s` of its inputs. -/
theorem stageSetup_zero_p (pd : Protocol.ProtocolData) :
    (Protocol.Readout.stageSetup pd 0).P.p 0 =
      Mat2.unitAt (Protocol.Readout.stageSetup pd 0).inp.sAngle :=
  (Stage1Plant.planting_plant_zero pd.H0.P _ _ _ _).1

end BoxesStage1
end StageAux
end Skeleton
end AffineCore
