/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
public import AffineCore.Skeleton.Framework.StageAux.UpToGlue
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
import Mathlib.Topology.Sheaves.Init

/-!
# Lemma S (W) across a generic stage

`W_continue_of_witness` extends the induction form `CoreVorticityLowerBoundUpTo` of part (W) of
Lemma S, the lower bounds on `2 psidot + Σ ramp Ω` at the landing times, across stage `j + 1` from
the witness statement of the stage.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenUpToWw

open StageAnalysis

/-- Extends `CoreVorticityLowerBoundUpTo` from `tIn (j + 1)` to `tB (j + 1)` from the witness
statement of the stage. -/
theorem W_continue_of_witness (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (C : HypConsts) {j : ℕ}
    (hH : HypH C P N1 k (Protocol.readout W P N1 k) (j + 1))
    (hnew : (Protocol.readout W P N1 k).tIn (j + 1) < (Protocol.readout W P N1 k).tA (j + 1) ∧
      (Protocol.readout W P N1 k).tA (j + 1) < (Protocol.readout W P N1 k).tOne (j + 1) ∧
      (Protocol.readout W P N1 k).tOne (j + 1) < (Protocol.readout W P N1 k).tB (j + 1) ∧
      (Protocol.readout W P N1 k).tB (j + 1) = (Protocol.readout W P N1 k).tIn (j + 1 + 1))
    (hεs : 0 ≤ εs) (hsmall : SmallEnough W L P ε εs)
    (hwit : Witness W L P ε εs N1 k (Protocol.readout W P N1 k) (j + 1))
    (hprev : CoreVorticityLowerBoundUpTo W P ε N1 k (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tIn (j + 1))) :
    CoreVorticityLowerBoundUpTo W P ε N1 k (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tB (j + 1)) := by
  intro n hn hpl
  rcases UpToGlue.plantedBefore_tB_cases hH hnew hpl with hold' | rfl
  · exact hprev n hn hold'
  · have hσ : 0 ≤ (Protocol.readout W P N1 k).sigma (j + 1 - 1) := by
      rw [Nat.add_sub_cancel]; exact (hH.sigma_pos j (Nat.lt_succ_self j)).le
    obtain ⟨-, hw2, -⟩ := hwit
    have hk : L.kWitness * εs ≤ ε := hsmall.witness_eps
    have hcW : W.cW ≤ 1 / 3 - L.kWitness * εs :=
      hsmall.omega_window.1.trans (by
        have := mul_le_mul_of_nonneg_right
          (le_max_left L.kWitness (L.kOmegaLand + L.kOmegaIncr)) hεs
        linarith)
    have h1 := mul_le_mul_of_nonneg_right hcW hσ
    have h2 : (1 / 3 - ε) * (Protocol.readout W P N1 k).sigma (j + 1 - 1) ≤
        (1 / 3 - L.kWitness * εs) * (Protocol.readout W P N1 k).sigma (j + 1 - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hσ
    exact ⟨h1.trans hw2, h2.trans hw2⟩

end GenUpToWw
end StageAux
end Skeleton
end AffineCore
