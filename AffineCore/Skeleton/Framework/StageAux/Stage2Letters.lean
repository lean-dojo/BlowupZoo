/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import AffineCore.Skeleton.Framework.StageAux.Stage1Clock

import AffineCore.Skeleton.Framework.StageAux.Stage1Closed
import AffineCore.Skeleton.Framework.StageAux.Stage2Rows
import AffineCore.Skeleton.Framework.StageAux.Stage1GainFloor
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.ScheduleAuxS2
public import AffineCore.Skeleton.Framework.StageAux.Stage1ClosedB
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The letters at the second planting

In the first-stage standing, with the conclusions of the first stage and the `TrajPsiBox` window on
its steer, the letters give what the second stage needs: its inputs, read off the schedule
(`inp_one_fields`), the clock law up to the first layer (`clockLaw_one`), the schedule facts at
stage `2` (`schedule_two`), and the sizes of the tilt, the log gain and the rate (`two_facts`).

The planting itself is described by `planting_two_facts`: positive coefficients `a` and `b` of the
second layer, `a b` within `1 ± ε` of `Γ^2` and a floor on the growth rate `a · ustar`. From these,
`secondStageInputs_of_standing`, `regularInputs_two_of_standing`, `holdMass_of_standing` and
`tOne_two_lt_tIn_three` fill the slots `Stage1ClosedB.SecondStageSlot` and
`Stage1ClosedB.HoldMassSlot` of the first-stage closing argument.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage2Letters

open Protocol Protocol.StageSetup LemmaS

/-- The clock law holds at stage `0` for every choice of letters. -/
private theorem clockLaw_zero (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    SchedClockLaw W P N1 (readout W P N1 k).sigma 0 :=
  ⟨rfl, fun j hj hj0 ↦ absurd (hj.trans hj0) (by norm_num)⟩

/-- In the first-stage standing the first log gain is at least `1`. -/
theorem one_le_logGain_one {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (st : Stage1Closed.Standing W L P ε εs N1 k) :
    1 ≤ logGain P N1 k 1 := by
  obtain ⟨-, -, -, -, hS5, -⟩ := st.hSF 1 (clockLaw_zero W P N1 k)
  obtain ⟨hL, hεL, -⟩ := hS5.1 1 le_rfl le_rfl
  have h2 := st.hSE.epss_le_half
  have hε := st.hεs
  nlinarith

/-- In the first-stage standing the base amplitude is small against the first clock:
`A0 ≤ εs^2 cSig N1^β` and `A0^3 ≤ cSig N1^β`. -/
private theorem A0_small_one {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (st : Stage1Closed.Standing W L P ε εs N1 k) :
    P.A0 ≤ εs ^ 2 * (W.cSig * N1 ^ beta) ∧ P.A0 ^ 3 ≤ W.cSig * N1 ^ beta := by
  obtain ⟨-, -, -, -, -, -, hS7, -⟩ := st.hSF 1 (clockLaw_zero W P N1 k)
  exact hS7.2.2.2 le_rfl

/-- For valid windows and an admissible compatible design, `cSig ≤ e^{1 + log 2}`. -/
theorem cSig_le {W : LemmaSWindows} {P : DesignParams} (hW : W.Valid) (hP : P.Admissible)
    (hPW : P.Compatible W) : W.cSig ≤ Real.exp (1 + Real.log 2) := by
  change Real.exp W.Glo ≤ _
  exact Real.exp_le_exp.2 (Stage1GainFloor.firstStage_gain_bracket hW hPW hP).1

/-- `e^{1 + log 2} = 2e`. -/
private theorem exp_one_add_log_two : Real.exp (1 + Real.log 2) = 2 * Real.exp 1 := by
  rw [Real.exp_add, Real.exp_log two_pos]; ring

/-- For valid stage letters and small enough `εs`, `(3/2) e^{1 + vbar} ≤ CSig`. -/
private theorem CSig_ge {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hL : L.Valid) (hεs : 0 ≤ εs) (hSE : SmallEnough W L P ε εs) :
    3 / 2 * Real.exp (1 + W.vbar) ≤ W.CSig := by
  have h := hSE.clock_window.2
  have ha : 0 ≤ L.kClock * εs := mul_nonneg hL.kClock_pos.le hεs
  have hb : 0 ≤ L.kAmpLand * εs := mul_nonneg hL.kAmpLand_pos.le hεs
  have hE : Real.exp (1 + W.vbar) ≤ Real.exp (1 + W.vbar + L.kAmpLand * εs) :=
    Real.exp_le_exp.2 (by linarith)
  have hE0 : 0 ≤ Real.exp (1 + W.vbar) := (Real.exp_pos _).le
  calc 3 / 2 * Real.exp (1 + W.vbar)
      ≤ (3 / 2 + L.kAmpLand * εs) * Real.exp (1 + W.vbar + L.kAmpLand * εs) :=
        mul_le_mul (by linarith) hE hE0 (by linarith)
    _ = 1 * ((3 / 2 + L.kAmpLand * εs) * Real.exp (1 + W.vbar + L.kAmpLand * εs)) :=
      (one_mul _).symm
    _ ≤ (1 + L.kClock * εs) *
        ((3 / 2 + L.kAmpLand * εs) * Real.exp (1 + W.vbar + L.kAmpLand * εs)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ W.CSig := h

/-- The top of the clock window absorbs the first amplitude: if `A0 ≤ εs^2 cSig Nb`, then
`e^{2 + 1/Λ1} Nb + A0 ≤ CSig Nb`. -/
private theorem clock_top {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs Nb : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hP : P.Admissible) (hPW : P.Compatible W) (hεs : 0 ≤ εs)
    (hSE : SmallEnough W L P ε εs) (hNb : 0 ≤ Nb) (hA0 : P.A0 ≤ εs ^ 2 * (W.cSig * Nb)) :
    Real.exp (2 + 1 / P.Lambda1) * Nb + P.A0 ≤ W.CSig * Nb := by
  have hv := hW.vbar_gt
  have hcLam : 3 / 2 < P.cLam := lt_trans hW.vbar_gt hPW.vbar_lt_cLam
  have hH2 := hP.one_le_H2
  have hΛ3 : 3 ≤ P.Lambda1 := by have := hPW.Lambda1_ge; nlinarith
  have hinv : 1 / P.Lambda1 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hΛ3
  have e1 : Real.exp (2 + 1 / P.Lambda1) ≤ Real.exp (1 + W.vbar) := Real.exp_le_exp.2 (by linarith)
  have hhalf := hSE.epss_le_half
  have hc := cSig_le hW hP hPW
  rw [exp_one_add_log_two] at hc
  have hcpos : 0 ≤ W.cSig := (Real.exp_pos _).le
  have e2 : εs ^ 2 * W.cSig ≤ 1 / 2 * Real.exp (1 + W.vbar) := by
    have hsq : εs ^ 2 ≤ 1 / 4 := by nlinarith
    have hee : Real.exp 1 ≤ Real.exp (1 + W.vbar) := Real.exp_le_exp.2 (by linarith)
    calc εs ^ 2 * W.cSig ≤ 1 / 4 * (2 * Real.exp 1) := mul_le_mul hsq hc hcpos (by norm_num)
      _ = 1 / 2 * Real.exp 1 := by ring
      _ ≤ 1 / 2 * Real.exp (1 + W.vbar) := by linarith
  have hC := CSig_ge hL hεs hSE
  calc Real.exp (2 + 1 / P.Lambda1) * Nb + P.A0
      ≤ Real.exp (1 + W.vbar) * Nb + εs ^ 2 * W.cSig * Nb := by nlinarith
    _ ≤ Real.exp (1 + W.vbar) * Nb + 1 / 2 * Real.exp (1 + W.vbar) * Nb := by nlinarith
    _ = 3 / 2 * Real.exp (1 + W.vbar) * Nb := by ring
    _ ≤ W.CSig * Nb := mul_le_mul_of_nonneg_right hC hNb

/-- The hypothesis constants used for the terminal facts of the first stage: the gain window
`[e^{1 + log 2}, e^{2 + 1/Λ1}]`, the clock window `[cSig, CSig]`, separation `εs` and landing
tolerance `εs^2`, with every other constant zero. -/
@[expose] def tConsts (W : LemmaSWindows) (P : DesignParams) (εs : ℝ) : HypConsts :=
  { CK := 0, zeta2Floor := 0, lenLo := 0, lenHi := 0, psiMax := 0, psiTol := 0, sigmaSep := εs,
    lenStage := 0, rhoLandLo := 0, rhoLandHi := 0, gainLo := Real.exp (1 + Real.log 2),
    gainHi := Real.exp (2 + 1 / P.Lambda1), clockLo := W.cSig, clockHi :=
      W.CSig, aTolLand := εs ^ 2,
    varthetaLandLo := 0, varthetaUpTol := 0, c1 := 0, c2 := 0, OmegaLandLo := 0, OmegaLandHi := 0,
    omegaRate := fun _ _ _ ↦ 0, rhoRate := fun _ _ _ ↦ 0, logPRate := fun _ _ _ ↦ 0,
    aRate := fun _ _ _ ↦ 0, phiPast := 0, OmegaPast := 0, shearMassTol := 0 }

/-- In the first-stage standing, with the conclusions of the first stage and `TrajPsiBox`, the first
stage ends in the state `BaseCase.FirstStageTerminal` with the constants `tConsts`. -/
theorem firstStageTerminal_of_standing {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (st : Stage1Closed.Standing W L P ε εs N1 k) {D : StageRunData 0}
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    BaseCase.FirstStageTerminal P N1 (tConsts W P εs) (protocolData W.CS P N1 k) := by
  have hN1 : 1 ≤ N1 := st.growthHyps.one_lt_N1.le
  have hNb : 0 ≤ N1 ^ beta := Real.rpow_nonneg (zero_le_one.trans hN1) _
  obtain ⟨hA0, hA0c⟩ := A0_small_one st
  have hc := cSig_le st.hW st.hP st.hPW
  have hεs := st.hεs.le
  have hcN : W.cSig * N1 ^ beta ≤ Real.exp (1 + Real.log 2) * N1 ^ beta :=
    mul_le_mul_of_nonneg_right hc hNb
  have hanchor : P.A0 ≤ εs ^ 2 * (Real.exp (1 + Real.log 2) * N1 ^ beta) :=
    hA0.trans (mul_le_mul_of_nonneg_left hcN (sq_nonneg _))
  exact Stage1Terminal.firstStageTerminal_of_conclusions W P N1 k (tConsts W P εs) D
      st.hW st.hP st.hPW
    hN1 (one_le_logGain_one st) hC hbox hanchor hanchor (hA0c.trans hcN)
    (clock_top st.hW st.hL st.hP st.hPW hεs st.hSE hNb hA0) hc le_rfl le_rfl (sq_nonneg _) hεs

/-- In the first-stage standing, with the conclusions of the first stage and `TrajPsiBox`, the clock
law holds up to stage `1`: `cSig N1^β ≤ σ_1^2 ≤ CSig N1^β`. -/
private theorem clockLaw_one {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (st : Stage1Closed.Standing W L P ε εs N1 k) {D : StageRunData 0}
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    SchedClockLaw W P N1 (readout W P N1 k).sigma 1 := by
  have hT := firstStageTerminal_of_standing st hC hbox
  have hclock := hT.clock
  refine ⟨rfl, fun j hj hj1 ↦ ?_⟩
  have : j = 1 := le_antisymm hj1 hj
  subst this
  exact ⟨hT.sigma_pos, hclock.1, hclock.2⟩

/-- The inputs of the second stage are the schedule `scheduleOf` at layer `2` with clocks `σ0` and
`σ1`. -/
private theorem inp_one_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp =
      scheduleOf W.CS P N1 k 2 P.sigma0 ((readout W P N1 k).sigma 1) := by
  rfl

/-- The inputs of the second stage field by field: tilt `tiltAlong 2`, growth rate `Gam 2`, steering
rate `logGain 2`, horizon `CS / σ0`, seed `thetaSeed 2`, target `N_2^{β - 1}`, frequency `N_2`,
blend length `1`, and the horizon time `thor = tIn + horizon`. -/
theorem inp_one_fields (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle =
      tiltAlong P N1 k (readout W P N1 k).sigma 2 ∧
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.Gam = (readout W P N1 k).Gam P N1 k 2 ∧
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.Lam = logGain P N1 k 2 ∧
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.horizon = W.CS / P.sigma0 ∧
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.seed = thetaSeed P N1 k 2 ∧
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.target = N P N1 2 ^ (beta - 1) ∧
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.Nlay = N P N1 2 ∧
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.blendLen = 1 ∧
    (Readout.stageSetup (protocolData W.CS P N1 k) 1).thor =
      Readout.tIn (protocolData W.CS P N1 k) 1 +
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.horizon := by
  have h := inp_one_eq W P N1 k
  refine ⟨by rw [h]; rfl, by rw [h]; rfl, ?_, ?_, by rw [h]; rfl, by rw [h]; rfl, by rw [h]; rfl,
    by rw [h]; rfl, rfl⟩
  · rw [h]
    change (if 2 ≤ 1 then P.Lambda1 else logGain P N1 k 2) = logGain P N1 k 2
    rw [ite_eq_right (by norm_num)]
  · rw [h]
    change (if 2 ≤ 1 then
        W.CS * (logGain P N1 k 2 + 1 + (1 + 1 / steerRate P 2 (logGain P N1 k 2))) /
          stageRate P 2 (logGain P N1 k 2) P.sigma0 ((readout W P N1 k).sigma 1)
      else W.CS / P.sigma0) = W.CS / P.sigma0
    rw [ite_eq_right (by norm_num)]

/-- The second growth rate is `Gam 2 = σ_1 sin(tiltAlong 2)`. -/
private theorem Gam_two_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (readout W P N1 k).Gam P N1 k 2 =
      (readout W P N1 k).sigma 1 * Real.sin (tiltAlong P N1 k (readout W P N1 k).sigma 2) := rfl

/-- In the first-stage standing, with the conclusions of the first stage and `TrajPsiBox`, the
schedule facts `SchedS1`, `SchedS3` and `SchedS5` hold at stage `2`. -/
private theorem schedule_two {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (st : Stage1Closed.Standing W L P ε εs N1 k) {D : StageRunData 0}
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    SchedS1 εs (readout W P N1 k).sigma 2 ∧
    SchedS3 W P εs N1 k (tiltAlong P N1 k (readout W P N1 k).sigma)
      (tiltAmpAlong P N1 k (readout W P N1 k).sigma) 2 ∧
    SchedS5 W P εs N1 k 2 := by
  obtain ⟨h1, -, h3, -, h5, -⟩ := st.hSF 2 (clockLaw_one st hC hbox)
  exact ⟨h1, h3, h5⟩

/-- The sizes at the second planting, in the first-stage standing: the tilt `s_2` lies in `(0, εs]`,
the log gain `L_2` is positive with `εs L_2 ≥ 1`, `σ0 ≤ εs σ_1`, `s_2 σ_1 = L_2 σ0`, and the growth
rate lies between `(1 - s_2^2 / 6) L_2 σ0` and `L_2 σ0`. -/
theorem two_facts {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (st : Stage1Closed.Standing W L P ε εs N1 k) {D : StageRunData 0}
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    0 < tiltAlong P N1 k (readout W P N1 k).sigma 2 ∧
    tiltAlong P N1 k (readout W P N1 k).sigma 2 ≤ εs ∧
    0 < logGain P N1 k 2 ∧ 1 ≤ εs * logGain P N1 k 2 ∧
    P.sigma0 ≤ εs * (readout W P N1 k).sigma 1 ∧ 0 < (readout W P N1 k).sigma 1 ∧
    tiltAlong P N1 k (readout W P N1 k).sigma 2 * (readout W P N1 k).sigma 1 =
      logGain P N1 k 2 * P.sigma0 ∧
    (1 - tiltAlong P N1 k (readout W P N1 k).sigma 2 ^ 2 / 6) * (logGain P N1 k 2 * P.sigma0) ≤
      (readout W P N1 k).Gam P N1 k 2 ∧
    (readout W P N1 k).Gam P N1 k 2 ≤ logGain P N1 k 2 * P.sigma0 := by
  have hclk := clockLaw_one st hC hbox
  obtain ⟨h1, h3, h5⟩ := schedule_two st hC hbox
  obtain ⟨hs0, hsε, -⟩ := h3.1 2 le_rfl le_rfl
  obtain ⟨hL, hεL, -⟩ := h5.1 2 (by norm_num) le_rfl
  obtain ⟨-, hsep⟩ := h1.1 1 le_rfl le_rfl
  have hσ1 : 0 < (readout W P N1 k).sigma 1 := (hclk.2 1 le_rfl le_rfl).1
  have hid := ScheduleAuxS2.tilt_mul_clock (m := 2) (k := k) hclk 2 le_rfl le_rfl
  have hrw := ScheduleAuxS2.rate_window (m := 2) (k := k) hclk 2 le_rfl le_rfl hL.le
  exact ⟨hs0, hsε, hL, hεL, hsep, hσ1, hid, hrw.1, hrw.2⟩

/-- In the first-stage standing the amplitude `Aamp` of the first layer at the start of the second
stage lies in `[(1 - εs^2) σ_1^2, σ_1^2]` and is positive. -/
private theorem Aflat_facts {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (st : Stage1Closed.Standing W L P ε εs N1 k) {D : StageRunData 0}
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    0 < Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0 ∧
    (1 - εs ^ 2) * (readout W P N1 k).sigma 1 ^ 2 ≤
      Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0 ∧
    Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0 ≤ (readout W P N1 k).sigma 1 ^ 2 := by
  have hN1 : 1 ≤ N1 := st.growthHyps.one_lt_N1.le
  have hN1pos : 0 < N1 := zero_lt_one.trans_le hN1
  have hT := firstStageTerminal_of_standing st hC hbox
  obtain ⟨-, hNlay, -⟩ := Stage1Run.P0_facts W P N1 k
  have hA0 : Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0 =
      Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) 0).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) 0 := by
    rfl
  have hA : Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0 =
      N1 * Readings.Pamp ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)) 0 := by
    rw [hA0, Stage1Clock.Aamp_eq_of_landing _ _
        (Stage1Terminal.zeta_tb W P st.hP st.hPW N1 hN1 k D hC hbox),
      hNlay]
  have hσ1 := hT.sigma_pos
  have hσ1sq :
      0 < ((Readout.stageSetup (protocolData W.CS P N1 k) 0).sigma (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) ^ 2 := pow_pos hσ1 2
  have hP1 :
      0 < Readings.Pamp ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)) 0 := by
    unfold Readings.Pamp
    linarith [hT.Theta_tb]
  have hAr := hT.Aratio
  simp only [tConsts] at hAr
  rw [le_div_iff₀ hσ1sq, div_le_iff₀ hσ1sq] at hAr
  rw [hA, show (readout W P N1 k).sigma 1 =
      (Readout.stageSetup (protocolData W.CS P N1 k) 0).sigma (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th from rfl]
  exact ⟨mul_pos hN1pos hP1, by linarith [hAr.1], by linarith [hAr.2]⟩

/-- In the first-stage standing, with the conclusions of the first stage and `TrajPsiBox`, the
second stage has regular inputs. -/
theorem regularInputs_two_of_standing {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (st : Stage1Closed.Standing W L P ε εs N1 k) {D : StageRunData 0}
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 1) := by
  have hN1 : 1 ≤ N1 := st.growthHyps.one_lt_N1.le
  have h0 : 1 ≤ P.N0 := ScheduleAux.one_le_N0 P st.hP.one_le_A0
  obtain ⟨hs0, hsε, hL, -, -, _, -, hlo, -⟩ := two_facts st hC hbox
  obtain ⟨-, hGam, hLam, -, -, -, -, hbl, -⟩ := inp_one_fields W P N1 k
  have hs1 : tiltAlong P N1 k (readout W P N1 k).sigma 2 ≤ 1 :=
    hsε.trans (st.hSE.epss_le_half.trans (by norm_num))
  have hσ0 : 0 < P.sigma0 := Real.sqrt_pos.2 (zero_lt_one.trans_le st.hP.one_le_A0)
  have hΓ : 0 < (readout W P N1 k).Gam P N1 k 2 := by
    refine lt_of_lt_of_le ?_ hlo
    have : tiltAlong P N1 k (readout W P N1 k).sigma 2 ^ 2 ≤ 1 := by nlinarith
    have : 0 < 1 - tiltAlong P N1 k (readout W P N1 k).sigma 2 ^ 2 / 6 := by linarith
    positivity
  refine ReadoutAlong.regularInputs_protocolData W st.hP N1 k 1
    (fun j _ ↦ (zero_lt_one.trans_le (ScheduleAux.one_le_N P N1 h0 hN1 j)).ne') ?_ ?_ ?_
  · rw [hGam]; exact hΓ.le
  · rw [hLam]; exact hL.le
  · rw [hbl, hGam]; exact (one_div_pos.2 hΓ).le

/-- Arithmetic for the lower bound on `a b`: if `A1 ≥ (1 - e^2) σ1^2` and `A0`, `u`, `v ≥ 0`, then
`(1 - e^2)(σ1 u)^2 ≤ (A0 v + A1 u) u`. -/
private theorem tol_lower_arith {A0 A1 u v σ1 e : ℝ} (hA0 : 0 ≤ A0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA1 : (1 - e ^ 2) * σ1 ^ 2 ≤ A1) : (1 - e ^ 2) * (σ1 * u) ^ 2 ≤ (A0 * v + A1 * u) * u := by
  have h1 : (1 - e ^ 2) * σ1 ^ 2 * (u * u) ≤ A1 * (u * u) :=
    mul_le_mul_of_nonneg_right hA1 (mul_self_nonneg u)
  have h2 : 0 ≤ A0 * v * u := by positivity
  nlinarith

/-- Arithmetic for the upper bound on `a b`: with `A0 = σ0^2`, `A1 ≤ σ1^2`, `σ0 ≤ e σ1`, `e ≤ ε`,
`v ≤ 1` and `σ0 ≤ σ1 u`, `(A0 v + A1 u) u ≤ (1 + ε)(σ1 u)^2`. -/
private theorem tol_upper_arith {A0 A1 u v σ0 σ1 e ε : ℝ} (hu : 0 < u) (hv : v ≤ 1) (hA0 : 0 ≤ A0)
    (hA0sq : σ0 ^ 2 = A0) (hσ0 : 0 ≤ σ0) (hσ1 : 0 ≤ σ1) (hA1 : A1 ≤ σ1 ^ 2) (hsep : σ0 ≤ e * σ1)
    (heε : e ≤ ε) (hfloor : σ0 ≤ σ1 * u) : (A0 * v + A1 * u) * u ≤ (1 + ε) * (σ1 * u) ^ 2 := by
  have h1 : (A0 * v + A1 * u) * u ≤ A0 * u + σ1 ^ 2 * u ^ 2 := by
    have h11 : A0 * v * u ≤ A0 * 1 * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hA0) hu.le
    have h12 := mul_le_mul_of_nonneg_right hA1 (mul_self_nonneg u)
    calc (A0 * v + A1 * u) * u = A0 * v * u + A1 * (u * u) := by ring
      _ ≤ A0 * 1 * u + σ1 ^ 2 * (u * u) := add_le_add h11 h12
      _ = A0 * u + σ1 ^ 2 * u ^ 2 := by ring
  have h2 : A0 ≤ ε * σ1 * (σ1 * u) := by
    rw [← hA0sq]
    have h21 : σ0 ^ 2 ≤ (e * σ1) * σ0 := by nlinarith
    have h22 : e * σ1 * σ0 ≤ ε * σ1 * (σ1 * u) :=
      mul_le_mul (mul_le_mul_of_nonneg_right heε hσ1) hfloor hσ0 (by nlinarith)
    linarith
  have h3 : A0 * u ≤ ε * (σ1 * u) ^ 2 := by nlinarith
  nlinarith

/-- Arithmetic for the rate floor: if `(1 - e^2/6) X ≤ Γ` and `(1 - e^2) Γ^2 ≤ ab` with
`0 ≤ e ≤ 1/2`, then `(1 - e^2) X ≤ sqrt(ab)`. -/
private theorem sqrt_floor {e X Γ ab : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 2) (hX : 0 ≤ X)
    (hΓ : (1 - e ^ 2 / 6) * X ≤ Γ) (hab : (1 - e ^ 2) * Γ ^ 2 ≤ ab) :
    (1 - e ^ 2) * X ≤ Real.sqrt ab := by
  apply Real.le_sqrt_of_sq_le
  have hc0 : 0 ≤ 1 - e ^ 2 / 6 := by nlinarith
  have hd0 : 0 ≤ 1 - e ^ 2 := by nlinarith
  have h1 : ((1 - e ^ 2 / 6) * X) ^ 2 ≤ Γ ^ 2 := pow_le_pow_left₀ (mul_nonneg hc0 hX) hΓ 2
  have h2 : 1 - e ^ 2 ≤ (1 - e ^ 2 / 6) ^ 2 := by nlinarith
  calc ((1 - e ^ 2) * X) ^ 2 = (1 - e ^ 2) * ((1 - e ^ 2) * X ^ 2) := by ring
    _ ≤ (1 - e ^ 2) * ((1 - e ^ 2 / 6) ^ 2 * X ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) hd0
    _ = (1 - e ^ 2) * ((1 - e ^ 2 / 6) * X) ^ 2 := by ring
    _ ≤ (1 - e ^ 2) * Γ ^ 2 := mul_le_mul_of_nonneg_left h1 hd0
    _ ≤ ab := hab

/-- Arithmetic for the fit below the horizon: if `γ ≥ (1 - e^2) L σ0` and `(1 - K e)(1 - e) CS > 1`,
then `L / γ ≤ CS / σ0`. -/
private theorem fit_arith {e K CS L σ0 γ : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 2) (hKe : 0 ≤ K * e)
    (hCS : 0 < CS) (hreach : 1 < (1 - K * e) * (1 - e) * CS) (hL : 0 < L) (hσ0 : 0 < σ0)
    (hγ : (1 - e ^ 2) * (L * σ0) ≤ γ) : L / γ ≤ CS / σ0 := by
  have hd : 0 < 1 - e ^ 2 := by nlinarith
  have hγpos : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have h1 : 1 ≤ (1 - e ^ 2) * CS := by
    have ha : (1 - K * e) * (1 - e) * CS ≤ (1 - e) * CS := by cas
    have hb : (1 - e) * CS ≤ (1 - e ^ 2) * CS := by nlinarith
    linarith
  rw [div_le_iff₀ hγpos, div_mul_eq_mul_div, le_div_iff₀ hσ0]
  calc L * σ0 = 1 * (L * σ0) := (one_mul _).symm
    _ ≤ ((1 - e ^ 2) * CS) * (L * σ0) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = CS * ((1 - e ^ 2) * (L * σ0)) := by ring
    _ ≤ CS * γ := mul_le_mul_of_nonneg_left hγ hCS.le

/-- Arithmetic for the hold mass: if `γ ≥ (1 - e^2) L σ0` and `kh ≥ 1`, then
`σ0 si (L / γ) ≤ (1 + kh e) si`. -/
private theorem holdMass_arith {e kh L σ0 γ si : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 2) (hk : 1 ≤ kh)
    (hL : 0 < L) (hσ0 : 0 < σ0) (hsi : 0 ≤ si) (hγ : (1 - e ^ 2) * (L * σ0) ≤ γ) :
    σ0 * si * (L / γ) ≤ (1 + kh * e) * si := by
  have hd : 0 < 1 - e ^ 2 := by nlinarith
  have hγpos : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have h34 : 3 / 4 ≤ 1 - e ^ 2 := by nlinarith
  have hk34 : 1 * (3 / 4) ≤ kh * (1 - e ^ 2) := mul_le_mul hk h34 (by norm_num) (by linarith)
  have hke : e * e ≤ kh * e * (1 - e ^ 2) := by nlinarith
  have h1 : 1 ≤ (1 - e ^ 2) * (1 + kh * e) := by nlinarith
  rw [mul_div_assoc', div_le_iff₀ hγpos]
  calc σ0 * si * L = 1 * (L * σ0) * si := by ring
    _ ≤ ((1 - e ^ 2) * (1 + kh * e)) * (L * σ0) * si := by
        apply mul_le_mul_of_nonneg_right _ hsi
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (1 + kh * e) * si * ((1 - e ^ 2) * (L * σ0)) := by ring
    _ ≤ (1 + kh * e) * si * γ := by
        apply mul_le_mul_of_nonneg_left hγ
        have : 0 ≤ kh * e := by nlinarith
        positivity

/-- `a sqrt(b / a) = sqrt(a b)` for `a > 0`. -/
theorem mul_sqrt_div_eq {a b : ℝ} (ha : 0 < a) : a * Real.sqrt (b / a) = Real.sqrt (a * b) := by
  rw [show a * b = a ^ 2 * (b / a) by field_simp, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]

/-- The second planting, in the first-stage standing: `z2Lo < cos s_2`, the coefficients `a` and `b`
of the second layer are positive, `(1 - εs^2) Γ^2 ≤ a b ≤ (1 + ε) Γ^2` with `Γ = Gam 2`, and the
growth rate `a · ustar` is at least `(1 - εs^2) L_2 σ0`. -/
theorem planting_two_facts {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (st : Stage1Closed.Standing W L P ε εs N1 k) {D : StageRunData 0}
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    (protocolData W.CS P N1 k).th.z2Lo <
      Real.cos (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle ∧
    0 < Readings.acoef (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).P (Readout.tIn (protocolData W.CS P N1 k) 1)
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 ∧
    0 < Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 ∧
    (1 - εs ^ 2) * (readout W P N1 k).Gam P N1 k 2 ^ 2 ≤
      Readings.acoef (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
        (Readout.tIn (protocolData W.CS P N1 k) 1)
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
        Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 ∧
    Readings.acoef (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).P (Readout.tIn (protocolData W.CS P N1 k) 1)
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
        Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 ≤
          (1 + ε) * (readout W P N1 k).Gam P N1 k 2 ^ 2 ∧
    (1 - εs ^ 2) * (logGain P N1 k 2 * P.sigma0) ≤
      Readings.acoef (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
        (Readout.tIn (protocolData W.CS P N1 k) 1)
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
        Readings.ustar (protocolData W.CS P N1 k).pr.eta
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.tIn (protocolData W.CS P N1 k) 1)
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 := by
  have hP := st.hP
  have hPW := st.hPW
  have hN1 : 1 ≤ N1 := st.growthHyps.one_lt_N1.le
  have h0 : 1 ≤ P.N0 := ScheduleAux.one_le_N0 P hP.one_le_A0
  have hL1 := one_le_logGain_one st
  have hεs := st.hεs
  have hhalf := st.hSE.epss_le_half
  have hεε := st.hSE.epss_le_eps
  obtain ⟨hs0, hsε, hL, hεL, hsep, hσ1, _, hlo, _⟩ := two_facts st hC hbox
  obtain ⟨hsA, -, -, -, -, -, hNlay, -, -⟩ := inp_one_fields W P N1 k
  obtain ⟨hA1pos, hA1lo, hA1hi⟩ := Aflat_facts st hC hbox
  have hΓeq := Gam_two_eq W P N1 k
  have hσ0 : 0 < P.sigma0 := Real.sqrt_pos.2 (zero_lt_one.trans_le hP.one_le_A0)
  have hσ0sq : P.sigma0 ^ 2 = P.A0 := Real.sq_sqrt (zero_le_one.trans hP.one_le_A0)
  have hA0 : 0 ≤ P.A0 := zero_le_one.trans hP.one_le_A0
  have hN2 : 0 < N P N1 2 := zero_lt_one.trans_le (ScheduleAux.one_le_N P N1 h0 hN1 2)
  have hs1 : tiltAlong P N1 k (readout W P N1 k).sigma 2 ≤ 1 / 2 := hsε.trans hhalf
  have hpi := Real.pi_gt_three
  have hsin : 0 < Real.sin (tiltAlong P N1 k (readout W P N1 k).sigma 2) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith)
  have hsin' : 0 < Real.sin (tiltAlong P N1 k (readout W P N1 k).sigma 2 + P.sStar) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hP.sStar_pos]) (by linarith [hP.sStar_lt_one])
  have hcos_val : 7 / 8 ≤ Real.cos (tiltAlong P N1 k (readout W P N1 k).sigma 2) := by cas
  have hth := (Stage1Readout.th_facts W P N1 k).2.2.2
  have hcos : (protocolData W.CS P N1 k).th.z2Lo <
      Real.cos (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.sAngle := by
    rw [hsA]; linarith
  have hL2two : 2 ≤ logGain P N1 k 2 := by
    have h2 : εs * logGain P N1 k 2 ≤ 1 / 2 * logGain P N1 k 2 :=
      mul_le_mul_of_nonneg_right hhalf hL.le
    linarith
  have hLσ : 0 ≤ logGain P N1 k 2 * P.sigma0 := mul_nonneg hL.le hσ0.le
  have hssq : tiltAlong P N1 k (readout W P N1 k).sigma 2 ^ 2 ≤ 1 / 4 := by cega
  have hcoef : 23 / 24 ≤ 1 - tiltAlong P N1 k (readout W P N1 k).sigma 2 ^ 2 / 6 := by linarith
  have hfl : P.sigma0 ≤ (readout W P N1 k).sigma 1 *
      Real.sin (tiltAlong P N1 k (readout W P N1 k).sigma 2) := by
    rw [← hΓeq]
    have h1 := (mul_le_mul_of_nonneg_right hcoef hLσ).trans hlo
    have h2 : 23 / 24 * (2 * P.sigma0) ≤ 23 / 24 * (logGain P N1 k 2 * P.sigma0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL2two hσ0.le) (by norm_num)
    linarith
  have hΓlo2 : (1 - εs ^ 2 / 6) * (logGain P N1 k 2 * P.sigma0) ≤
      (readout W P N1 k).Gam P N1 k 2 := by
    refine le_trans ?_ hlo
    apply mul_le_mul_of_nonneg_right _ hLσ
    have := pow_le_pow_left₀ hs0.le hsε 2
    linarith
  have hb : Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 =
      N P N1 2 * Real.sin (tiltAlong P N1 k (readout W P N1 k).sigma 2) := by
    rw [Stage2Rows.bcoef_one_one, hNlay, hsA]
  have ha : Readings.acoef (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).P (Readout.tIn (protocolData W.CS P N1 k) 1)
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 =
      (P.A0 * Real.sin (tiltAlong P N1 k (readout W P N1 k).sigma 2 + P.sStar) +
        Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0 *
          Real.sin (tiltAlong P N1 k (readout W P N1 k).sigma 2)) / N P N1 2 := by
    rw [Stage2Rows.acoef_two_planting W P hP hPW N1 hN1 k hL1 D hC hbox hcos, hNlay, hsA]
  have hnum : 0 < P.A0 * Real.sin (tiltAlong P N1 k (readout W P N1 k).sigma 2 + P.sStar) +
      Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0 *
        Real.sin (tiltAlong P N1 k (readout W P N1 k).sigma 2) := by positivity
  have hapos : 0 < Readings.acoef (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).P (Readout.tIn (protocolData W.CS P N1 k) 1)
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 := by
    rw [ha]; exact div_pos hnum hN2
  have hbpos : 0 < Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 := by rw [hb]; exact mul_pos hN2 hsin
  have hab : Readings.acoef (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).P (Readout.tIn (protocolData W.CS P N1 k) 1)
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
      Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 =
      (P.A0 * Real.sin (tiltAlong P N1 k (readout W P N1 k).sigma 2 + P.sStar) +
        Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 0 *
          Real.sin (tiltAlong P N1 k (readout W P N1 k).sigma 2)) *
        Real.sin (tiltAlong P N1 k (readout W P N1 k).sigma 2) := by grind
  have htolL := tol_lower_arith (e := εs) hA0 hsin.le hsin'.le hA1lo
  have htolU :=
    tol_upper_arith hsin (Real.sin_le_one (tiltAlong P N1 k (readout W P N1 k).sigma 2 + P.sStar))
    hA0 hσ0sq hσ0.le hσ1.le hA1hi hsep hεε hfl
  rw [← hΓeq] at htolL htolU
  rw [← hab] at htolL htolU
  have hγ : Readings.acoef (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).P (Readout.tIn (protocolData W.CS P N1 k) 1)
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
      Readings.ustar (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
        (Readout.tIn (protocolData W.CS P N1 k) 1)
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 =
      Real.sqrt (Readings.acoef (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
        (Readout.tIn (protocolData W.CS P N1 k) 1)
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
        Readings.bcoef (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1) := by
    unfold Readings.ustar
    exact mul_sqrt_div_eq hapos
  have hfloor := sqrt_floor hεs.le hhalf hLσ hΓlo2 htolL
  rw [← hγ] at hfloor
  exact ⟨hcos, hapos, hbpos, htolL, htolU, hfloor⟩

/-- In the first-stage standing, with the conclusions of the first stage and `TrajPsiBox`, the
second stage has the inputs `Stage2Rows.SecondStageInputs`. -/
theorem secondStageInputs_of_standing {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (st : Stage1Closed.Standing W L P ε εs N1 k) {D : StageRunData 0}
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    Stage2Rows.SecondStageInputs W P N1 k ε := by
  have hP := st.hP
  have hN1 : 1 ≤ N1 := st.growthHyps.one_lt_N1.le
  have h0 : 1 ≤ P.N0 := ScheduleAux.one_le_N0 P hP.one_le_A0
  have hεs := st.hεs
  have hhalf := st.hSE.epss_le_half
  have hεε := st.hSE.epss_le_eps
  obtain ⟨hs0, hsε, hL, _, -, -, -, -, -⟩ := two_facts st hC hbox
  obtain ⟨hsA, -, -, hhor, hseed, htgt, -, -, hthor⟩ := inp_one_fields W P N1 k
  obtain ⟨hcos, hapos, hbpos, htolL, htolU, hfloor⟩ := planting_two_facts st hC hbox
  have hσ0 : 0 < P.sigma0 := Real.sqrt_pos.2 (zero_lt_one.trans_le hP.one_le_A0)
  have hN2 : 0 < N P N1 2 := zero_lt_one.trans_le (ScheduleAux.one_le_N P N1 h0 hN1 2)
  have hpi := Real.pi_gt_three
  have hKe : 0 ≤ L.kGrowthRate * εs := mul_nonneg st.hL.kGrowthRate_pos.le hεs.le
  have hCS : 0 < W.CS := zero_lt_one.trans st.hW.CS_gt
  have hΓsq : 0 ≤ (readout W P N1 k).Gam P N1 k 2 ^ 2 := sq_nonneg _
  have hcoefε : 1 - ε ≤ 1 - εs ^ 2 := by
    have : εs ^ 2 ≤ εs * 1 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hhalf.trans (by norm_num)) hεs.le
    linarith
  refine
    { cos_sAngle := hcos
      sAngle_mem := by grind
      acoef_pos := hapos
      bcoef_pos := hbpos
      horizon_nonneg := by rw [hhor]; exact (div_pos hCS hσ0).le
      seed_neg := by
        rw [hseed]
        change -((N P N1 2) ^ (-((k 2 : ℝ) + seedSlack))) < 0
        exact neg_neg_of_pos (Real.rpow_pos_of_pos hN2 _)
      logGain_pos := hL
      target_eq := ?_
      fit := ?_
      tol_lower := le_trans (mul_le_mul_of_nonneg_right hcoefε hΓsq) htolL
      tol_upper := htolU }
  · rw [htgt, hseed]
    change N P N1 2 ^ (beta - 1) =
      Real.exp (((k 2 : ℝ) + 5 + beta) * Real.log (N P N1 2)) *
        -(-((N P N1 2) ^ (-((k 2 : ℝ) + seedSlack))))
    rw [neg_neg, mul_comm ((k 2 : ℝ) + 5 + beta), ← Real.rpow_def_of_pos hN2, ← Real.rpow_add hN2]
    unfold seedSlack
    congr 1
    ring
  · rw [hthor, hhor]
    exact (add_le_add_iff_left _).2 (fit_arith hεs.le hhalf hKe hCS st.hSE.reach_CS hL hσ0 hfloor)

/-- The hold mass of the second growth, in the first-stage standing: `Gam 1 · L_2 / (a · ustar)` is
at most `(1 + kHoldMass εs) sin sStar` and at most `Ch`. -/
private theorem holdMass_of_standing {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (st : Stage1Closed.Standing W L P ε εs N1 k) {D : StageRunData 0}
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    (readout W P N1 k).Gam P N1 k 1 *
        (logGain P N1 k 2 /
          (Readings.acoef (protocolData W.CS P N1 k).pr.eta
            (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
            (Readout.tIn (protocolData W.CS P N1 k) 1)
            (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
            Readings.ustar (protocolData W.CS P N1 k).pr.eta
              (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
              (Readout.tIn (protocolData W.CS P N1 k) 1)
              (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1)) ≤
      (1 + L.kHoldMass * εs) * Real.sin P.sStar ∧
    (readout W P N1 k).Gam P N1 k 1 *
        (logGain P N1 k 2 /
          (Readings.acoef (protocolData W.CS P N1 k).pr.eta
            (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
            (Readout.tIn (protocolData W.CS P N1 k) 1)
            (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
            Readings.ustar (protocolData W.CS P N1 k).pr.eta
              (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
              (Readout.tIn (protocolData W.CS P N1 k) 1)
              (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1)) ≤ W.Ch := by
  have hP := st.hP
  obtain ⟨-, -, hL, -, -, -, -, -, -⟩ := two_facts st hC hbox
  obtain ⟨-, -, -, -, -, hfloor⟩ := planting_two_facts st hC hbox
  have hσ0 : 0 < P.sigma0 := Real.sqrt_pos.2 (zero_lt_one.trans_le hP.one_le_A0)
  have hsin : 0 ≤ Real.sin P.sStar := (Stage1Run.rate_pos hP).1.le
  have hΓ1 : (readout W P N1 k).Gam P N1 k 1 = P.sigma0 * Real.sin P.sStar := by rfl
  rw [hΓ1]
  have h1 := holdMass_arith st.hεs.le st.hSE.epss_le_half st.hD.kHoldMass_dom1 hL hσ0 hsin hfloor
  exact ⟨h1, h1.trans st.hSE.holdMass1_window⟩

/-- In the first-stage standing, with the conclusions of the first stage and `TrajPsiBox`, the blend
of the second layer ends before the third planting, `tOne 2 < tIn 3`. -/
theorem tOne_two_lt_tIn_three {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (st : Stage1Closed.Standing W L P ε εs N1 k) {D : StageRunData 0}
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    (readout W P N1 k).tOne 2 < (readout W P N1 k).tIn 3 := by
  obtain ⟨hs0, hsε, hL, -, -, _, -, hlo, -⟩ := two_facts st hC hbox
  obtain ⟨-, hGam, _, -, -, -, -, -, -⟩ := inp_one_fields W P N1 k
  have hσ0 : 0 < P.sigma0 := Real.sqrt_pos.2 (zero_lt_one.trans_le st.hP.one_le_A0)
  have hs1 : tiltAlong P N1 k (readout W P N1 k).sigma 2 ≤ 1 :=
    hsε.trans (st.hSE.epss_le_half.trans (by norm_num))
  have hΓ : 0 < (readout W P N1 k).Gam P N1 k 2 := by
    refine lt_of_lt_of_le ?_ hlo
    have : tiltAlong P N1 k (readout W P N1 k).sigma 2 ^ 2 ≤ 1 := by nlinarith
    have : 0 < 1 - tiltAlong P N1 k (readout W P N1 k).sigma 2 ^ 2 / 6 := by linarith
    positivity
  rw [Bridge.readout_tIn_succ, Protocol.tIn_succ]
  change (Readout.stageSetup (protocolData W.CS P N1 k) 1).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th <
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th +
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.steerLen /
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.Gam
  have hsteer : (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.steerLen =
      1 + 1 / logGain P N1 k 2 := by
    rfl
  rw [hsteer, hGam]
  exact lt_add_of_pos_right _ (div_pos (by positivity) hΓ)

/-- The slot `Stage1ClosedB.SecondStageSlot` holds. -/
theorem secondStageSlot_of_standing : Stage1ClosedB.SecondStageSlot :=
  fun _ _ _ _ _ _ _ st _ hC hbox ↦
    ⟨secondStageInputs_of_standing st hC hbox, regularInputs_two_of_standing st hC hbox,
      tOne_two_lt_tIn_three st hC hbox⟩

/-- The slot `Stage1ClosedB.HoldMassSlot` holds. -/
theorem holdMassSlot_of_standing : Stage1ClosedB.HoldMassSlot :=
  fun _ _ _ _ _ _ _ st _ hC hbox ↦ holdMass_of_standing st hC hbox

end Stage2Letters
end StageAux
end Skeleton
end AffineCore
