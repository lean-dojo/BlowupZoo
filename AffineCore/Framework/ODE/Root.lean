/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Statement.Protocol.ODEDefs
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
# The least root of a continuous function

Properties of `leastRoot g lo hi`, the infimum of the zeros of `g` in `[lo, hi]` (and `lo` when
there is none). The landing root of a stage, the least kick strength at which the new layer's
vorticity vanishes at the end of the steer, is defined this way.

The main result is `leastRoot_spec`: for `g` continuous on `[lo, hi]` with `g lo < 0 ≤ g hi`, the
least root lies in `(lo, hi]`, is a zero of `g`, and `g` is negative on `[lo, leastRoot)`. The stage
schema uses it to pick the kick of each stage.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace ODE

/-- With no zero of `g` in `[lo, hi]`, `leastRoot` falls back to `lo`. -/
private theorem leastRoot_of_not {g : ℝ → ℝ} {lo : ℝ} {hi : ℝ} (h : ¬ ∃ l ∈ Icc lo hi, g l = 0) :
    leastRoot g lo hi = lo := by
  rw [leastRoot, ite_eq_right h]

/-- The least root always lies in `[lo, hi]` when `lo ≤ hi`, whether or not `g` has a zero there. -/
theorem leastRoot_mem {g : ℝ → ℝ} {lo : ℝ} {hi : ℝ} (hle : lo ≤ hi) : leastRoot g lo hi ∈
    Icc lo hi := by
  by_cases h : ∃ l ∈ Icc lo hi, g l = 0
  · rw [leastRoot, ite_eq_left h]
    obtain ⟨l, hl, hgl⟩ := h
    have hne : ({l ∈ Icc lo hi | g l = 0}).Nonempty := ⟨l, hl, hgl⟩
    have hbdd : BddBelow {l ∈ Icc lo hi | g l = 0} := ⟨lo, fun s hs ↦ hs.1.1⟩
    exact ⟨le_csInf hne (fun s hs ↦ hs.1.1), (csInf_le hbdd ⟨hl, hgl⟩).trans hl.2⟩
  · rw [leastRoot_of_not h]; exact ⟨le_rfl, hle⟩

/-- For `g` continuous on `[lo, hi]` with a zero there, `leastRoot g lo hi` is a zero of `g` in
`[lo, hi]` and `g` has no zero in `[lo, leastRoot)`. The zero set is closed, so its infimum is
attained. -/
private theorem leastRoot_isLeast {g : ℝ → ℝ} {lo : ℝ} {hi : ℝ} (hg : ContinuousOn g (Icc lo hi))
    (h : ∃ l ∈ Icc lo hi, g l = 0) :
    leastRoot g lo hi ∈ Icc lo hi ∧ g (leastRoot g lo hi) = 0 ∧
      ∀ l ∈ Ico lo (leastRoot g lo hi), g l ≠ 0 := by
  set Z : Set ℝ := {l ∈ Icc lo hi | g l = 0} with hZ
  have hT : leastRoot g lo hi = sInf Z := by rw [leastRoot, ite_eq_left h]
  have hZcl : IsClosed Z := by
    have : Z = Icc lo hi ∩ g ⁻¹' {0} := by ext s; simp [hZ]
    rw [this]
    exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨l, hl, hgl⟩ := h
  have hne : Z.Nonempty := ⟨l, hl, hgl⟩
  have hbdd : BddBelow Z := ⟨lo, fun s hs ↦ hs.1.1⟩
  have hmem : sInf Z ∈ Z := hZcl.csInf_mem hne hbdd
  rw [hT]
  refine ⟨hmem.1, hmem.2, fun s hs hgs ↦ ?_⟩
  have hsZ : s ∈ Z := ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hgs⟩
  exact absurd (csInf_le hbdd hsZ) (not_le.2 hs.2)

/-- A continuous function that is negative at `lo` and has no zero on `[lo, l)` is negative on all
of `[lo, l)`, by the intermediate value theorem. -/
private theorem neg_below_least_zero {g : ℝ → ℝ} {lo : ℝ} {hi : ℝ} (hg : ContinuousOn g (Icc lo hi))
    (hlo : g lo < 0) {l : ℝ}
    (hl : l ∈ Icc lo hi) (hmin : ∀ s ∈ Ico lo l, g s ≠ 0) : ∀ s ∈ Ico lo l, g s < 0 := by
  intro s hs
  by_contra hge
  rw [not_lt] at hge
  rcases hge.eq_or_lt with h0 | hpos
  · exact hmin s hs h0.symm
  · have hsub : Icc lo s ⊆ Icc lo hi := Icc_subset_Icc le_rfl (hs.2.le.trans hl.2)
    obtain ⟨r, hr, hgr⟩ := intermediate_value_Ioo hs.1 (hg.mono hsub) ⟨hlo, hpos⟩
    exact hmin r ⟨hr.1.le, hr.2.trans hs.2⟩ hgr

/-- Least-root theorem: for `g` continuous on `[lo, hi]` with `g lo < 0` and `0 ≤ g hi`, the least
root lies in `(lo, hi]`, `g` vanishes there, and `g` is negative on `[lo, leastRoot)`. -/
theorem leastRoot_spec {g : ℝ → ℝ} {lo : ℝ} {hi : ℝ} (hle : lo ≤ hi)
    (hg : ContinuousOn g (Icc lo hi)) (hlo : g lo < 0)
    (hhi : 0 ≤ g hi) :
    leastRoot g lo hi ∈ Ioc lo hi ∧ g (leastRoot g lo hi) = 0 ∧
      ∀ s ∈ Ico lo (leastRoot g lo hi), g s < 0 := by
  have hex : ∃ l ∈ Icc lo hi, g l = 0 := by
    obtain ⟨l, hl, hgl⟩ := intermediate_value_Icc hle hg ⟨hlo.le, hhi⟩
    exact ⟨l, hl, hgl⟩
  obtain ⟨hmem, hzero, hmin⟩ := leastRoot_isLeast hg hex
  have hgt : lo < leastRoot g lo hi := by
    rcases eq_or_lt_of_le hmem.1 with h | h
    · exact absurd hzero (by rw [← h]; exact hlo.ne)
    · exact h
  exact ⟨⟨hgt, hmem.2⟩, hzero, neg_below_least_zero hg hlo hmem hmin⟩

end ODE
end AffineCore
