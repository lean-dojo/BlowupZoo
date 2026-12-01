/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ClosureGlue

import AffineCore.Skeleton.Framework.StageAux.SteerMassClosed
public import AffineCore.Skeleton.Framework.StageAux.RootDirect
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
# The steer masses at the head of the closure

We prove `StageAnalysis.SteerMassesClosed`, the steer masses of stage `m ≥ 2` from the closed
standing and the root of the landing function. For every kick in `[0, lamMax]` the hypotheses of
Lemma 4.14 hold up to `tB` (`steerReductionHyp_of_standing_root`), they give the model hypotheses of
the steer system with its end at `tB` (`modelHyp_of_hyp`), and
`SteerMassClosed.steerMasses_of_standing` turns these into the masses.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerMassHead

open Protocol Protocol.StageSetup StageAnalysis SteerMassRow SteerMassClosed

/-- In the closed standing at stage `n + 1`, with the root of the landing function at stage `n + 2`,
the hypotheses of Lemma 4.14 hold up to `tB` for every kick `lam ∈ [0, lamMax]` of the family. -/
private theorem steerReductionHyp_of_standing_root {W : StageWindows}
    {L : StageAnalysis.StageLetters} {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (s : GenSlots.GenClosedStanding W L P ε εs N1 k (n + 1))
    (hroot : StageAnalysis.Root W L P εs N1 k (n + 2)) {lam : ℝ}
    (hlam : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2))) :
    SteerReductionHyp W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2) lam
      ((Protocol.readout W P N1 k).tB (n + 2)) :=
  RootDirect.steerReductionHyp_of_bootB_J s
    (ClosureGlue.bootB_J_tB_family W L P ε εs N1 k n s.hW s.hP s.hsmall
    s.hschedF s.noDefault s.hH (RootDirect.hypH_family_of_standing s _) s.clos hroot
    (s.stepGhit _ (RootDirect.lam_mem_of_standing s))) hlam

/-- In the closed standing, the hypotheses of Lemma 4.14 up to `tB` give the model hypotheses of the
steer system with tolerance `(1 + kRed + kChi1 + kW0 + kV0) εs`, its model end time equal to the
steer end, and `chiOne > 0`. -/
private theorem modelHyp_of_hyp {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (s : GenSlots.GenClosedStanding W L P ε εs N1 k n) {lam : ℝ}
    (hhyp : SteerReductionHyp W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
      ((Protocol.readout W P N1 k).tB (n + 1))) :
    (steerSystemOf P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
      ((Protocol.readout W P N1 k).tB (n + 1))).ModelHyp
        (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) ∧
      (steerSystemOf P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
        ((Protocol.readout W P N1 k).tB (n + 1))).tauEnd =
        (steerSystemOf P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
          ((Protocol.readout W P N1 k).tB (n + 1))).steerEnd ∧
      0 < chiOne (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) := by
  have hF := SteerClosedFacts.facts_of_hyp s.hW s.hP s.hsmall s.hschedF s.noDefault hhyp
  refine ⟨s.model lam _ hhyp, ?_, hF.chiOne_pos⟩
  change (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1) *
      ((Protocol.readout W P N1 k).tB (n + 1) -
        (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) =
    1 + (SkeletonReadout.Lam P N1 k (n + 1))⁻¹
  have htB : (Protocol.readout W P N1 k).tB (n + 1) =
      (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) := by
    rfl
  rw [htB, hF.tB_eq_tOne]
  field_simp [hF.Gam_pos.ne']
  ring

/-- The statement `StageAnalysis.SteerMassesClosed` holds. -/
theorem steerMasses_closed_of_head : StageAnalysis.SteerMassesClosed := by
  intro W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall ml hk hschedF m hm hND
      hHbelow hNDbelow hHyp
    hidx0 hidx1 hG hGhit hB hS h413 h414 hmodel hsigns hclos hroot
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  simp only [show n + 2 - 1 = n + 1 from rfl] at hND hidx0 hHbelow hNDbelow
  have s : GenSlots.GenClosedStanding W L P ε εs N1 k (n + 1) :=
    ⟨hW, hL, hDom, hP, hPW, hε, hεle, hεs, hsmall, ml, hk, hschedF, by omega, hND, hHbelow,
      hNDbelow, hHyp, hidx0,
      hidx1, hG, hGhit, hB, hS, h413, h414, hmodel, hsigns, hclos⟩
  obtain ⟨K, δ₀, hK0, -, hrow, hA, hWl, hs1, hs2, hs3, hsm⟩ := ml.steerMass
  exact steerMasses_of_standing s (fun lam hlam ↦
      modelHyp_of_hyp s (steerReductionHyp_of_standing_root s hroot hlam))
    (fun lam hlam ↦ steerReductionHyp_of_standing_root s hroot hlam)
    (massLinks_of_row hL hεs.le hK0 hA hWl hs1 hs2 hs3) hrow hsm

end SteerMassHead
end StageAux
end Skeleton
end AffineCore
