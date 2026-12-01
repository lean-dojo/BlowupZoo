/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Flow
import AffineCore.Framework.ODE.Hitting

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.BlendRates
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.RigidBase
import AffineCore.Skeleton.Proofs.Leaves.BlendPrevLogLengthDriftLower
import CAS.Continuum.Interval.Inclusion.Elementary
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Upper recovery of blend box 5: the drift of `ρ` of the previous layer since planting

We prove `BlendPrevLogLengthDriftUpperStatement`, the stage-schema leaf for the upper edge of blend
box 5 at every generic stage. The box is the drift of `ρ` of the previous layer since planting,
recovered in `±rhoDriftPrevR`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace BlendPrevLogLengthDriftUpperStatement

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric AffineCore.Skeleton.StageAux.BlendRates

/-- The upper recovery of blend box 5 at stage `j + 1`, under the budget that the recovered growth
edge `rhoDriftHiR s_j` plus the blend drift over `1/Γ` stays below `rhoDriftPrevR`. -/
private theorem main (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (hbud : 2 ≤ j + 1 → cG.box.rhoDriftHiR * tiltScaleAt (Protocol.protocolData W.CS P N1 k) j +
        rhoPrevRateB cB (Protocol.protocolData W.CS P N1 k) (j + 1) *
          (1 / (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).inp.Gam) ≤
            cB.carried.rhoDriftPrevR) :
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
      ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, ((blendList cB pd (j + 1)).get ⟨5, hn⟩).f (x t) ≤
        ((blendList cB pd (j + 1)).get ⟨5, hn⟩).hi' := by
  intro pd Sset hn hG hGsol _hhit cc hcc x hx hx0 hA t ht
  have hsig := hst.boxFacts.scales.sig
  have htil : Sset.tin ≤ Sset.thor := hst.initBS.b_tin_le_thor
  have hGam := hst.sched.Gam_pos
  have hth : 0 ≤ pd.th.lenLo := hst.thNonneg.len
  dsimp only [LeafData.S] at hGam
  set ta : ℝ := Sset.ta pd.pr pd.th with hta
  change Readings.rho Sset.P (x t) (prevIdx (j + 1)) -
      Readings.rho Sset.P Sset.x0 (prevIdx (j + 1)) ≤
      cB.carried.rhoDriftPrevR
  have hσ : ∀ i : ℕ, i + 2 ≤ j + 1 → 0 ≤ sigAt pd i := fun i hi ↦
    (hsig i (show i + 1 ≤ j + 1 by omega)).le
  have hd : |Readings.rho Sset.P (x t) (prevIdx (j + 1)) -
      Readings.rho Sset.P (x ta) (prevIdx (j + 1))| ≤
      rhoPrevRateB cB pd (j + 1) * (t - ta) :=
    Leaves.BlendPrevLogLengthDriftLowerStatement.drift (W := W) (N1 := N1)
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
  have hGam' : 0 < Sset.inp.Gam := by
    have := hGam
    rwa [Skeleton.ReadoutDict.readout_Gam_succ] at this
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
  have h1 := (abs_le.1 hd).2
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · subst hj0
    have hR0' : rhoPrevRateB cB pd (0 + 1) = 0 := by
      unfold rhoPrevRateB
      exact Finset.sum_eq_zero fun i _ ↦ by rfl
    have hgrow : Readings.rho Sset.P (x ta) (prevIdx (0 + 1)) -
        Readings.rho Sset.P Sset.x0 (prevIdx (0 + 1)) = 0 := by
      have hprev : (prevIdx (0 + 1) : Fin (0 + 1 + 1)) = ⟨0, Nat.succ_pos _⟩ :=
        Fin.ext (by simp [prevIdx])
      have hdet0 : Mat2.det ((Sset.virtualGrowth pd.pr pd.th Sset.tin).M ⟨0, by omega⟩) ≠ 0 :=
        Along.det_ne_zero_of_mem_Uopen hst.thNonneg.det
          (hGsol.mem Sset.tin ⟨le_rfl, htil⟩) ⟨0, by omega⟩
      have hnorm := RigidBase.norm_zeta_first (eta := pd.pr.eta) (P := Sset.P)
        (u := StageField.growthControl pd.pr Sset.P) hGsol
          (show 0 < 0 + 1 + 1 by omega) hdet0 hta_mem
      rw [hx0, hprev]
      unfold Readings.rho
      rw [show Sset.virtualGrowth pd.pr pd.th Sset.tin = Sset.x0 from ODE.flow_self] at hnorm
      rw [hnorm]; ring
    have hlo := hst.initBS.b1_rhoDriftPrev_drift_lo
    have hfl := hst.growthFacts.b1_rhoDrift_floor_nonpos
    have hs0 : 0 ≤ tiltScaleAt pd 0 := (hst.boxFacts.scales.tilt 0 (by omega)).le
    have hsign : 0 ≤ cB.carried.rhoDriftPrevR := by
      have h44 : -cB.carried.rhoDriftPrevR ≤ cG.box.rhoDriftLoR * tiltScaleAt pd (0 + 1 - 1) -
          rhoPrevRateB cB pd (0 + 1) * (1 / (setupAt pd (0 + 1)).inp.Gam) := hlo
      rw [hR0', show (0 + 1 - 1 : ℕ) = 0 from rfl] at h44
      nlinarith [h44, hfl, hs0]
    rw [hR0'] at h1
    nlinarith [h1, hgrow, hsign, ht.1]
  · have hbud' : cG.box.rhoDriftHiR * tiltScaleAt pd j +
        rhoPrevRateB cB pd (j + 1) * (1 / Sset.inp.Gam) ≤ cB.carried.rhoDriftPrevR :=
          hbud (by omega)
    linarith [hrho.2, hincr, hbud']

end BlendPrevLogLengthDriftUpperStatement

open Leaves.BlendPrevLogLengthDriftUpperStatement in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the drift of `ρ` of the previous layer since planting stays at or below the upper edge of its
recovered band `±rhoDriftPrevR`. -/
theorem BlendPrevLogLengthDriftUpperStatement.proof : BlendPrevLogLengthDriftUpperStatement := by
  intro d hst
  have hbud := hst.initBS.b1_rhoDriftPrev_drift_hi
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  exact main W L P eps epsS dev N1 k C cG cB cS K k1 j hst hbud

end AffineCore.Leaves

end
