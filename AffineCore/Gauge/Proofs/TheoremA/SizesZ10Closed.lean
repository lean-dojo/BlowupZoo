/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TheoremA.OrderZero
import AffineCore.Design.Statement.LemmaS
import AffineCore.Gauge.Proofs.TheoremA.SizesZ1Closed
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
# Order zero size Z10: vertical covector components

Every layer `j ≤ l` has vertical covector component and `cos` of its tilt at least `ζ2_lo` on the
window of stage `l` (`SizesZ10Closed.proof`), from Lemma S (b), (c), (e).
-/

public section

noncomputable section
open Set
open AffineCore.LemmaS

namespace AffineCore

namespace TheoremA

namespace SizesZ10Closed

/-- The stage window lies in `[0, T*)`. -/
private theorem Wwin_subset_Ico (W : LemmaSWindows) (P : DesignParams) (ε N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (hb : LemSB W P ε N1 k S) (l : ℕ) (hl : 1 ≤ l) :
    S.Wwin l ⊆ Ico 0 S.Tstar := by
  intro t ht
  have h := TheoremA.SizesZ1Closed.Wwin_subset_Iwin W P ε N1 k S hb 1 l le_rfl hl ht
  obtain ⟨-, h1, -⟩ := hb
  refine ⟨?_, h.2⟩
  have := h.1
  rw [h1] at this
  linarith

/-- Z10 at stage `l ≥ 1` from Lemma S (b), (c), (e). -/
private theorem core (W : LemmaSWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hb : LemSB W P ε N1 k S) (hc : LemSC W P ε N1 k S)
    (he : LemSE W P ε N1 k S) (l : ℕ) (hl : 1 ≤ l) : sizes_Z10 W P S l := by
  intro t ht
  refine ⟨fun j hj hjl ↦ ?_, ?_⟩
  · have htI : t ∈ S.Iwin j := TheoremA.SizesZ1Closed.Wwin_subset_Iwin W P ε N1 k S
        hb j l hj hjl ht
    obtain ⟨-, hcj⟩ := hc j hj
    obtain ⟨-, -, hlo, -, -, -, -, h2, hcos, -⟩ := hcj t htI
    have htilt : S.tilt j t = S.phi j t := by
      have hj0 : j ≠ 0 := by omega
      simp [SkeletonReadout.tilt, hj0]
    rw [htilt]
    exact ⟨h2, hcos, hlo⟩
  · have ht0 : t ∈ Ico 0 S.Tstar := Wwin_subset_Ico W P ε N1 k S hb l hl ht
    obtain ⟨-, -, -, -, hpsi, -⟩ := he
    rw [Real.norm_eq_abs]
    exact hpsi t ht0

end SizesZ10Closed

/-- Z10 at every stage for every readout in standing. -/
theorem SizesZ10Closed.proof : SizesZ10Closed := by
  intro W P B ε _ _ _ _
  refine ⟨0, fun N1 _ k S h l hl ↦ ?_⟩
  have hS : LemmaSFacts W P ε N1 k S := h.facts
  exact TheoremA.SizesZ10Closed.core W P ε N1 k S hS.b hS.c hS.e l hl

end TheoremA

end AffineCore
