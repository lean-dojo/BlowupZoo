/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.RecoverG
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.BlendRates
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.BlendTiltPrevRate
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Lower recovery of blend box 5: the drift of `ρ` of the previous layer since planting

We prove `BlendPrevLogLengthDriftLowerStatement`, the stage-schema leaf for the lower edge of blend
box 5 at every generic stage. The box is the drift of `ρ` of the previous layer since planting,
recovered in `±rhoDriftPrevR`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace BlendPrevLogLengthDriftLowerStatement

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric AffineCore.Skeleton.StageAux.BlendRates

/-- Along a blend run in the assumed bands, `ρ` of the previous layer drifts from its value at `t_a`
by at most `rhoPrevRateB (t - t_a)`. -/
theorem drift {P : DesignParams} (hP : P.Admissible)
    {W : StageWindows} {N1 : ℝ}
    {k : ℕ → ℕ} (c : BlendBoxConsts) (j : ℕ)
    (hth : 0 ≤ (protocolData W.CS P N1 k).th.lenLo)
    (hσ : ∀ i : ℕ, i + 2 ≤ j → 0 ≤ sigAt (protocolData W.CS P N1 k) i)
    {ta cc : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt (protocolData W.CS P N1 k) j).preField
      (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) ((setupAt (protocolData W.CS P N1 k) j).U
      (protocolData W.CS P N1 k).th) ta cc x)
    (hA : ∀ t ∈ Icc ta cc, (blendBoxes c (protocolData W.CS P N1 k) j).InAssumed (x t)) :
    ∀ t ∈ Icc ta cc,
      |Readings.rho (setupAt (protocolData W.CS P N1 k) j).P (x t) (prevIdx j) -
        Readings.rho (setupAt (protocolData W.CS P N1 k) j).P (x ta) (prevIdx j)| ≤
        rhoPrevRateB c (protocolData W.CS P N1 k) j * (t - ta) := by
  have hne : ∀ s ∈ Icc ta cc,
      Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P (x s) (prevIdx j) ≠ 0 := by
    intro s hs h0
    have h := (hx.mem s hs (prevIdx j)).2.1
    rw [h0, norm_zero] at h
    exact absurd (hth.trans_lt h) (lt_irrefl _)
  change ODE.SolvesOn (StageField.fieldWith (protocolData W.CS P N1 k).pr.eta
    (setupAt (protocolData W.CS P N1 k) j).P
    (StageField.control (protocolData W.CS P N1 k).pr (setupAt (protocolData W.CS P N1 k) j).P
      (setupAt (protocolData W.CS P N1 k) j).clock
      ((setupAt (protocolData W.CS P N1 k) j).frozenWith (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0 0 0)))
    ((setupAt (protocolData W.CS P N1 k) j).U (protocolData W.CS P N1 k).th) ta cc x at hx
  have hcont := Along.continuousOn_rho hx (prevIdx j) hne
  have hder := fun t ht ↦
    Along.hasDerivAt_rho_ehat hx ht (prevIdx j) (hne t (Ioo_subset_Icc_self ht))
  have hrate := fun t (ht : t ∈ Ioo ta cc) ↦ (abs_neg _).trans_le
    (BlendTiltPrevRate.abs_oldSum_le hP c j hσ t (prevIdx j) (hA t (Ioo_subset_Icc_self ht)))
  exact RecoverG.Scalar.abs_sub_le_mul_of_abs_deriv_le hcont hder hrate

/-- The lower recovery of blend box 5 at stage `j + 1`, under the budget that the recovered growth
edge `rhoDriftLoR s_j` minus the blend drift over `1/Γ` stays above `-rhoDriftPrevR`. -/
theorem main (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (hbud : -cB.carried.rhoDriftPrevR ≤
      cG.box.rhoDriftLoR * tiltScaleAt (Protocol.protocolData W.CS P N1 k) j -
        rhoPrevRateB cB (Protocol.protocolData W.CS P N1 k) (j + 1) *
          (1 / (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).inp.Gam)) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    ∀ hn : 5 < (blendList cB pd (j + 1)).length,
    (∀ t ∈ Icc Sset.tin Sset.thor, (Boxes.ofList (BoxesGrowth.growthList cG pd (j + 1))
      (BoxesGrowth.growthC cG pd (j + 1))).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    ∀ c ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ x : ℝ → StageState (j + 1 + 1),
      ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
      x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, (blendBoxes cB pd (j + 1)).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, ((blendList cB pd (j + 1)).get ⟨5, hn⟩).lo' ≤
        ((blendList cB pd (j + 1)).get ⟨5, hn⟩).f (x t) := by
  intro pd Sset hn hG _hGsol _hhit cc hcc x hx hx0 hA t ht
  have hsig := hst.boxFacts.scales.sig
  have htil : Sset.tin ≤ Sset.thor := hst.initBS.b_tin_le_thor
  have hGam := hst.sched.Gam_pos
  have hth : 0 ≤ pd.th.lenLo := hst.thNonneg.len
  dsimp only [LeafData.S] at hGam
  set ta : ℝ := Sset.ta pd.pr pd.th
  change -cB.carried.rhoDriftPrevR ≤
      Readings.rho Sset.P (x t) (prevIdx (j + 1)) - Readings.rho Sset.P Sset.x0 (prevIdx (j + 1))
  have hσ : ∀ i : ℕ, i + 2 ≤ j + 1 → 0 ≤ sigAt pd i := fun i hi ↦
    (hsig i (show i + 1 ≤ j + 1 by omega)).le
  have hd : |Readings.rho Sset.P (x t) (prevIdx (j + 1)) -
      Readings.rho Sset.P (x ta) (prevIdx (j + 1))| ≤
      rhoPrevRateB cB pd (j + 1) * (t - ta) :=
    drift (W := W) (N1 := N1)
      (k := k) hst.hP cB (j + 1) hth hσ hx hA t ht
  have hta_mem : ta ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htil
  have hrec := (BoxesGrowth.inRecovered_iff cG.box Sset.P
    (BoxesGrowth.Frozen.ofStage cG.cap pd (j + 1)) _).1 (hG ta hta_mem)
  obtain ⟨-, -, -, -, -, -, hrho, -⟩ := hrec
  change cG.box.rhoDriftLoR * tiltScaleAt pd j ≤
      Readings.rho Sset.P (Sset.virtualGrowth pd.pr pd.th ta) (prevIdx (j + 1)) -
        Readings.rho Sset.P Sset.x0 (prevIdx (j + 1)) ∧
    Readings.rho Sset.P (Sset.virtualGrowth pd.pr pd.th ta) (prevIdx (j + 1)) -
        Readings.rho Sset.P Sset.x0 (prevIdx (j + 1)) ≤
          cG.box.rhoDriftHiR * tiltScaleAt pd j at hrho
  rw [← hx0] at hrho
  have hlen : t - ta ≤ 1 / Sset.inp.Gam := by
    have h1 : cc ≤ Sset.t1 pd.pr pd.th := hcc.2
    have h2 : Sset.t1 pd.pr pd.th = ta + Sset.inp.blendLen / Sset.inp.Gam := rfl
    have h3 : Sset.inp.blendLen = 1 := Skeleton.ReadoutDict.inputs_blendLen W P N1 k (j + 1)
    rw [h3] at h2
    linarith [ht.2]
  have hR0 : 0 ≤ rhoPrevRateB cB pd (j + 1) := rhoPrevRateB_nonneg cB pd (j + 1) hσ
  have hincr : rhoPrevRateB cB pd (j + 1) * (t - ta) ≤
      rhoPrevRateB cB pd (j + 1) * (1 / Sset.inp.Gam) :=
    mul_le_mul_of_nonneg_left hlen hR0
  have hsplit : Readings.rho Sset.P (x t) (prevIdx (j + 1)) -
      Readings.rho Sset.P Sset.x0 (prevIdx (j + 1)) =
      (Readings.rho Sset.P (x t) (prevIdx (j + 1)) - Readings.rho Sset.P (x ta) (prevIdx (j + 1))) +
      (Readings.rho Sset.P (x ta) (prevIdx (j + 1)) -
        Readings.rho Sset.P Sset.x0 (prevIdx (j + 1))) := by
    norm_num
  rw [hsplit]
  have hbud' : -cB.carried.rhoDriftPrevR ≤ cG.box.rhoDriftLoR * tiltScaleAt pd j -
      rhoPrevRateB cB pd (j + 1) * (1 / Sset.inp.Gam) := hbud
  have h1 := (abs_le.1 hd).1
  linarith [hrho.1, hincr, hbud']

end BlendPrevLogLengthDriftLowerStatement

open Leaves.BlendPrevLogLengthDriftLowerStatement in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the drift of `ρ` of the previous layer since planting stays at or above the lower edge of its
recovered band `±rhoDriftPrevR`. -/
theorem BlendPrevLogLengthDriftLowerStatement.proof : BlendPrevLogLengthDriftLowerStatement := by
  intro d hst
  have hbud := hst.initBS.b1_rhoDriftPrev_drift_lo
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  exact main W L P eps epsS dev N1 k C cG cB cS K k1 j hst hbud

end AffineCore.Leaves

end
