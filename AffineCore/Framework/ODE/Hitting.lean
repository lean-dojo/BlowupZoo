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
# Hitting times

Properties of `hitTime P c a b`, the infimum of the times in `[a, b]` at which `P` reaches the level
`c` (and `b` when it never does). The growth phase of a stage ends at the hitting time `t_a` of the
target by the growing amplitude.

The main result is `hitTime_spec`: for `P` continuous on `[a, b]` with `P a < c ≤ P b`, the hitting
time lies in `(a, b]`, `P` equals `c` there and stays below `c` before it. `hitTime_eq_of_first_hit`
identifies the hitting time with any first time of reaching `c`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace ODE

/-- If `P` never reaches `c` on `[a, b]`, the hitting time is `b` by convention. -/
theorem hitTime_of_not {P : ℝ → ℝ} {c : ℝ} {a : ℝ} {b : ℝ} (h : ¬ ∃ t ∈ Icc a b, c ≤ P t) :
    hitTime P c a b = b := by
  rw [hitTime, ite_eq_right h]

/-- The hitting time lies in `[a, b]` whenever `a ≤ b`. -/
theorem hitTime_mem {P : ℝ → ℝ} {c : ℝ} {a : ℝ} {b : ℝ} (hab : a ≤ b) :
    hitTime P c a b ∈ Icc a b := by
  by_cases h : ∃ t ∈ Icc a b, c ≤ P t
  · rw [hitTime, ite_eq_left h]
    obtain ⟨t, ht, hct⟩ := h
    have hne : ({t ∈ Icc a b | c ≤ P t}).Nonempty := ⟨t, ht, hct⟩
    have hbdd : BddBelow {t ∈ Icc a b | c ≤ P t} := ⟨a, fun s hs ↦ hs.1.1⟩
    refine ⟨le_csInf hne (fun s hs ↦ hs.1.1), ?_⟩
    exact (csInf_le hbdd ⟨ht, hct⟩).trans ht.2
  · rw [hitTime_of_not h]; exact ⟨hab, le_rfl⟩

/-- Hitting-time theorem: for `P` continuous on `[a, b]` with `P a < c ≤ P b`, the hitting time lies
in `(a, b]`, `P` takes the value `c` there, and `P < c` on `[a, hitTime)`. -/
theorem hitTime_spec {P : ℝ → ℝ} {c : ℝ} {a : ℝ} {b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) (ha : P a < c) (hb : c ≤ P b) :
    hitTime P c a b ∈ Ioc a b ∧ P (hitTime P c a b) = c ∧
    ∀ t ∈ Ico a (hitTime P c a b), P t < c := by
  have hex : ∃ t ∈ Icc a b, c ≤ P t := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  set Z : Set ℝ := {t ∈ Icc a b | c ≤ P t} with hZ
  have hT : hitTime P c a b = sInf Z := by rw [hitTime, ite_eq_left hex]
  have hZcl : IsClosed Z := by
    have : Z = Icc a b ∩ P ⁻¹' (Ici c) := by ext s; simp [hZ]
    rw [this]
    exact hP.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : Z.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hbdd : BddBelow Z := ⟨a, fun s hs ↦ hs.1.1⟩
  have hmem : sInf Z ∈ Z := hZcl.csInf_mem hne hbdd
  have hbefore : ∀ t ∈ Ico a (sInf Z), P t < c := by
    intro t ht
    by_contra hct
    rw [not_lt] at hct
    have htZ : t ∈ Z := ⟨⟨ht.1, ht.2.le.trans hmem.1.2⟩, hct⟩
    exact absurd (csInf_le hbdd htZ) (not_le.2 ht.2)
  have hgt : a < sInf Z := by
    rcases eq_or_lt_of_le hmem.1.1 with h | h
    · exact absurd hmem.2 (by rw [← h]; exact not_le.2 ha)
    · exact h
  have heq : P (sInf Z) = c := by
    refine le_antisymm ?_ hmem.2
    by_contra hlt
    rw [not_le] at hlt
    have hsub : Icc a (sInf Z) ⊆ Icc a b := Icc_subset_Icc le_rfl hmem.1.2
    obtain ⟨s, hs, hPs⟩ := intermediate_value_Ioo hgt.le (hP.mono hsub) ⟨ha, hlt⟩
    exact absurd (hbefore s ⟨hs.1.le, hs.2⟩) (by rw [hPs]; exact lt_irrefl c)
  rw [hT]
  exact ⟨⟨hgt, hmem.1.2⟩, heq, hbefore⟩

/-- The hitting time comes no later than any time `t ∈ [a, b]` with `c ≤ P t`. -/
theorem hitTime_le_of_le {P : ℝ → ℝ} {c : ℝ} {a : ℝ} {b : ℝ} {t : ℝ} (ht : t ∈ Icc a b)
    (hct : c ≤ P t) : hitTime P c a b ≤ t := by
  have hex : ∃ t ∈ Icc a b, c ≤ P t := ⟨t, ht, hct⟩
  rw [hitTime, ite_eq_left hex]
  exact csInf_le ⟨a, fun s hs ↦ hs.1.1⟩ ⟨ht, hct⟩

/-- Two first times of reaching the level `c` coincide: if `P t₁ = P t₂ = c` and `P < c` before each
of them, then `t₁ = t₂`. -/
private theorem first_hit_unique {P : ℝ → ℝ} {c : ℝ} {a : ℝ} {b : ℝ} {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc a b)
    (h₂ : t₂ ∈ Icc a b)
    (he₁ : P t₁ = c) (he₂ : P t₂ = c)
    (hb₁ : ∀ t ∈ Ico a t₁, P t < c) (hb₂ : ∀ t ∈ Ico a t₂, P t < c) : t₁ = t₂ := by grind

/-- For continuous `P` with `P a < c`, a time `t₁ ∈ [a, b]` where `P` first equals `c` is the
hitting time. -/
theorem hitTime_eq_of_first_hit {P : ℝ → ℝ} {c : ℝ} {a : ℝ} {b : ℝ}
    (hP : ContinuousOn P (Icc a b)) (ha : P a < c)
    {t₁ : ℝ} (h₁ : t₁ ∈ Icc a b) (he₁ : P t₁ = c) (hb₁ : ∀ t ∈ Ico a t₁, P t < c) :
    hitTime P c a b = t₁ := by
  have hb : ∃ t ∈ Icc a b, c ≤ P t := ⟨t₁, h₁, he₁.ge⟩
  have hspec := hitTime_spec (b := t₁) h₁.1 (hP.mono (Icc_subset_Icc le_rfl h₁.2)) ha he₁.ge
  have key : hitTime P c a t₁ = hitTime P c a b := by
    have hex' : ∃ t ∈ Icc a t₁, c ≤ P t := ⟨t₁, ⟨h₁.1, le_rfl⟩, he₁.ge⟩
    rw [hitTime, ite_eq_left hex', hitTime, ite_eq_left hb]
    set Z1 : Set ℝ := {t ∈ Icc a t₁ | c ≤ P t}
    set Z : Set ℝ := {t ∈ Icc a b | c ≤ P t}
    have ht1 : t₁ ∈ Z1 := ⟨⟨h₁.1, le_rfl⟩, he₁.ge⟩
    have hneZ : Z.Nonempty := ⟨t₁, h₁, he₁.ge⟩
    have hbdd1 : BddBelow Z1 := ⟨a, fun r hr ↦ hr.1.1⟩
    have hbdd : BddBelow Z := ⟨a, fun r hr ↦ hr.1.1⟩
    have hsub : Z1 ⊆ Z := fun s hs ↦ ⟨⟨hs.1.1, hs.1.2.trans h₁.2⟩, hs.2⟩
    apply le_antisymm
    · apply le_csInf hneZ
      intro s hs
      by_cases hst : s ≤ t₁
      · exact csInf_le hbdd1 ⟨⟨hs.1.1, hst⟩, hs.2⟩
      · exact (csInf_le hbdd1 ht1).trans (not_le.1 hst).le
    · exact csInf_le_csInf hbdd ⟨t₁, ht1⟩ hsub
  rw [← key]
  exact first_hit_unique (Ioc_subset_Icc_self hspec.1) ⟨h₁.1, le_rfl⟩ hspec.2.1 he₁ hspec.2.2 hb₁

end ODE
end AffineCore
