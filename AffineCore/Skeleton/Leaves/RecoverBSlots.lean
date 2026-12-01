/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
public import AffineCore.Skeleton.Framework.StageAux.RecoverBCompactAux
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
# Slots for the blend recovery

Three leaves used by the recovery of the blend boxes of a generic stage `j + 1`: the fit of the
blend letters to the confinement constants (`RbcLettersRec`), the cap on the vorticity of the
newest layer (`RbcOmTopRec`) and the bound on the flow maps during the blend (`RbcFrameRec`).
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux

/-- For a datum in generic standing at stage `j + 1`, the blend letters fit the confinement
constants: the carried amplitudes of the previous and older layers stay below the cap `thetaMax`,
the tilt bands of the older layers and of the newest layer stay below `π/2`, the covector lengths
carried through the blend stay in `[lenLo, lenHi]`, and `z2Lo ≤ lenLo cos` of the tilt bound. -/
@[expose] def RbcLettersRec : Prop :=
  ∀ (d : LeafData) (j : ℕ), d.j = j + 1 → GenStanding d →
    ((1 + d.cB.carried.aPrevTolA) * BoxesGeneric.sigAt d.pd j ^ 2 /
          ((BoxesGeneric.setupAt d.pd (j + 1)).P.Nlay (BoxesGeneric.prevIdx (j + 1)) *
            d.cB.conf.lenLo) ≤ d.cB.conf.thetaMax ∧
      (∀ i : Fin j, (1 + d.cB.carried.aOldTolA) * BoxesGeneric.sigAt d.pd i ^ 2 /
          ((BoxesGeneric.setupAt d.pd (j + 1)).P.Nlay ⟨i.val, by omega⟩ * d.cB.conf.lenLo) ≤
        d.cB.conf.thetaMax)) ∧
    ((∀ k : Fin (j + 1 + 1), k ≤ BoxesGeneric.prevIdx (j + 1) →
        d.cB.phiPrevA * BoxesGeneric.tiltScaleAt d.pd (j + 1) +
          BlendRates.oldTiltSumB d.cB d.pd (j + 1) k < Real.pi / 2) ∧
      d.cB.phiTopVarpiA * BoxesGeneric.varpiAt d.pd (j + 1) +
          d.cB.phiTopSA * BoxesGeneric.tiltScaleAt d.pd (j + 1) < Real.pi / 2 ∧
      (∀ i : Fin (j + 1 + 1),
        d.cB.conf.lenLo ≤
            (if i.val < j + 1 then d.C.lenLo * Real.exp
                (-(GrowthRates.rhoRateAt d.cG d.pd (j + 1) i *
                  (Readout.stageSetup d.pd (j + 1)).inp.horizon))
              else d.cG.box.chiLoR) *
              Real.exp (-RecoverBCompactAux.rbcDelta d.cB d.pd (j + 1) i) ∧
          (if i.val < j + 1 then d.C.lenHi * Real.exp
                (GrowthRates.rhoRateAt d.cG d.pd (j + 1) i *
                  (Readout.stageSetup d.pd (j + 1)).inp.horizon)
              else d.cG.box.chiHiR) *
              Real.exp (RecoverBCompactAux.rbcDelta d.cB d.pd (j + 1) i) ≤ d.cB.conf.lenHi) ∧
      (∀ i : Fin (j + 1 + 1), d.cB.conf.z2Lo ≤
        d.cB.conf.lenLo * Real.cos (RecoverBCompactChartsAux.rbcCTiltBound d.cB d.pd (j + 1) i)))

/-- For a datum in generic standing at stage `j + 1`, the vorticity of the newest layer allowed by
the blend letters is at most the cap `omegaCap`. -/
@[expose] def RbcOmTopRec : Prop :=
  ∀ (d : LeafData) (j : ℕ), d.j = j + 1 → GenStanding d →
    (1 + d.cB.slopeMu) * BoxesGeneric.ustarAt d.pd (j + 1) *
        max (d.cB.pTopHiA * (BoxesGeneric.setupAt d.pd (j + 1)).inp.target)
          (BoxesGeneric.seedAmpAt d.pd (j + 1) / 2) ≤
      BoxesGeneric.omegaCap d.cB.conf d.pd (j + 1) (Fin.last (j + 1))

/-- For a datum in generic standing at stage `j + 1`, after a recovered growth that hits the target,
every solution of the pre-steer field from the hit state that stays in the assumed blend bands has
flow maps of norm at most `frameK / tiltScale`. -/
@[expose] def RbcFrameRec : Prop :=
  ∀ (d : LeafData) (j : ℕ), d.j = j + 1 → GenStanding d →
      let pd := d.pd
      let Sset := Readout.stageSetup pd (j + 1)
      (∀ t ∈ Icc Sset.tin Sset.thor,
        (Boxes.ofList (BoxesGrowth.growthList d.cG pd (j + 1))
          (BoxesGrowth.growthC d.cG pd (j + 1))).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
      ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
        (Sset.virtualGrowth pd.pr pd.th) →
      Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
      ∀ c ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ x : ℝ → StageState (j + 1 + 1),
        ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
        x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
        (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c,
          (Boxes.ofList (BoxesGeneric.blendList d.cB pd (j + 1))
            (BoxesGeneric.blendC d.cB pd (j + 1))).InAssumed (x t)) →
        ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, ∀ i : Fin (j + 1 + 1),
          ‖(x t).M i‖ ≤ d.cB.conf.frameK / BoxesGeneric.tiltScaleAt pd i

end AffineCore.Leaves
