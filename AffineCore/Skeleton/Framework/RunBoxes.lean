/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageSchema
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
import Mathlib.RingTheory.WittVector.IsPoly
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
# Two-sided boxes for the stage bootstrap

A box list `Boxes m` is a finite list of observables on the stage state, each with an assumed band
`[lo, hi]` and a recovered band `[lo', hi']`, together with a compact set `C`. `ofList` builds one
from entries `BoxSpec`, and `toRunData` turns each two-sided band into two one-sided constraints
`g ≤ bnd`, the form the bootstrap `ODE.closed_open_of_contDiffOn` uses through the stage schema.

The recovery of a box is split into lower edges `RecoverLower`, upper edges `RecoverUpper` and the
compact set `RecoverCompact`, and `recover_of_families` puts the three back together as the recovery
clause of the run data. Chapter 18 of the book ("Boxes as propositions") describes them.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Protocol
namespace StageSetup

/-- A list of `n` observables on states with `m + 1` layers, each with an assumed band
`[lo i, hi i]` and a recovered band `[lo' i, hi' i]`, and a compact set `C` for the recovered
states. -/
structure Boxes (m : ℕ) where
  /-- The number of observables. -/
  n : ℕ
  /-- The observables. -/
  f : Fin n → StageState (m + 1) → ℝ
  /-- Lower edges of the assumed bands. -/
  lo : Fin n → ℝ
  /-- Upper edges of the assumed bands. -/
  hi : Fin n → ℝ
  /-- Lower edges of the recovered bands. -/
  lo' : Fin n → ℝ
  /-- Upper edges of the recovered bands. -/
  hi' : Fin n → ℝ
  /-- The set that holds every recovered state. -/
  C : Set (StageState (m + 1))

namespace Boxes

/-- The state lies in every assumed band. -/
@[expose] def InAssumed {m : ℕ} (B : Boxes m) (x : StageState (m + 1)) : Prop :=
  ∀ i, B.lo i ≤ B.f i x ∧ B.f i x ≤ B.hi i

/-- The state lies in `C` and in every recovered band. -/
@[expose] def InRecovered {m : ℕ} (B : Boxes m) (x : StageState (m + 1)) : Prop :=
  x ∈ B.C ∧ ∀ i, B.lo' i ≤ B.f i x ∧ B.f i x ≤ B.hi' i

/-- A box list is well formed on an open set `U` when its observables are continuous on `U`, each
recovered band lies strictly inside its assumed band, and `C` is a compact subset of `U`. -/
structure WellFormed {m : ℕ} (B : Boxes m) (U : Set (StageState (m + 1))) : Prop where
  /-- Every observable is continuous on `U`. -/
  cont : ∀ i, ContinuousOn (B.f i) U
  /-- Each lower recovered edge is strictly above the assumed one. -/
  lo_strict : ∀ i, B.lo i < B.lo' i
  /-- Each upper recovered edge is strictly below the assumed one. -/
  hi_strict : ∀ i, B.hi' i < B.hi i
  /-- The recovered set is compact. -/
  compact : IsCompact B.C
  /-- The recovered set lies in `U`. -/
  subset : B.C ⊆ U

/-- One entry of a box list: an observable with its assumed edges `lo`, `hi` and recovered edges
`lo'`, `hi'`. -/
structure BoxSpec (m : ℕ) where
  /-- The observable. -/
  f : StageState (m + 1) → ℝ
  /-- The lower edge of the assumed band. -/
  lo : ℝ
  /-- The upper edge of the assumed band. -/
  hi : ℝ
  /-- The lower edge of the recovered band. -/
  lo' : ℝ
  /-- The upper edge of the recovered band. -/
  hi' : ℝ

/-- The box list whose observables and edges are read off a list of entries, with recovered set
`C`. -/
@[expose] def ofList {m : ℕ} (l : List (BoxSpec m)) (C : Set (StageState (m + 1))) : Boxes m where
  n := l.length
  f := fun i ↦ (l.get i).f
  lo := fun i ↦ (l.get i).lo
  hi := fun i ↦ (l.get i).hi
  lo' := fun i ↦ (l.get i).lo'
  hi' := fun i ↦ (l.get i).hi'
  C := C

/-- A state is in the assumed bands of `ofList l C` exactly when it is in the assumed band of every
entry of `l`. -/
theorem ofList_inAssumed {m : ℕ} (l : List (BoxSpec m)) (C : Set (StageState (m + 1)))
    (x : StageState (m + 1)) :
    (ofList l C).InAssumed x ↔ ∀ b ∈ l, b.lo ≤ b.f x ∧ b.f x ≤ b.hi := by
  unfold InAssumed ofList
  simp only
  constructor
  · intro h b hb
    obtain ⟨i, rfl⟩ := List.get_of_mem hb
    exact h i
  · intro h i
    exact h _ (List.get_mem l i)

/-- A state is in the recovered bands of `ofList l C` exactly when it lies in `C` and in the
recovered band of every entry of `l`. -/
theorem ofList_inRecovered {m : ℕ} (l : List (BoxSpec m)) (C : Set (StageState (m + 1)))
    (x : StageState (m + 1)) :
    (ofList l C).InRecovered x ↔ x ∈ C ∧ ∀ b ∈ l, b.lo' ≤ b.f x ∧ b.f x ≤ b.hi' := by
  unfold InRecovered ofList
  simp only
  refine and_congr_right (fun _ ↦ ?_)
  constructor
  · intro h b hb
    obtain ⟨i, rfl⟩ := List.get_of_mem hb
    exact h i
  · intro h i
    exact h _ (List.get_mem l i)

/-- `ofList l C` is well formed on `U` when every entry is continuous on `U` with strictly nested
bands, and `C` is a compact subset of `U`. -/
theorem ofList_wellFormed {m : ℕ} (l : List (BoxSpec m)) (C : Set (StageState (m + 1)))
    {U : Set (StageState (m + 1))} (hcont : ∀ b ∈ l, ContinuousOn b.f U)
    (hlo : ∀ b ∈ l, b.lo < b.lo') (hhi : ∀ b ∈ l, b.hi' < b.hi) (hC : IsCompact C) (hCU : C ⊆ U) :
    (ofList l C).WellFormed U :=
  { cont := fun i ↦ hcont _ (List.get_mem l i)
    lo_strict := fun i ↦ hlo _ (List.get_mem l i)
    hi_strict := fun i ↦ hhi _ (List.get_mem l i)
    compact := hC
    subset := hCU }

/-- The run data of a box list: each observable `f i` gives the two one-sided constraints
`-f i ≤ -lo i` and `f i ≤ hi i`, with the recovered edges as the narrower bounds and the same
compact set. -/
def toRunData {m : ℕ} (B : Boxes m) : RunData m where
  n := 2 * B.n
  g := fun j x ↦ if (finProdFinEquiv.symm j).1 = 0 then -(B.f (finProdFinEquiv.symm j).2 x)
    else B.f (finProdFinEquiv.symm j).2 x
  bnd := fun j ↦ if (finProdFinEquiv.symm j).1 = 0 then -(B.lo (finProdFinEquiv.symm j).2)
    else B.hi (finProdFinEquiv.symm j).2
  bnd' := fun j ↦ if (finProdFinEquiv.symm j).1 = 0 then -(B.lo' (finProdFinEquiv.symm j).2)
    else B.hi' (finProdFinEquiv.symm j).2
  C := B.C

/-- The one-sided assumed constraints of `toRunData` hold exactly when the state is in the assumed
bands. -/
theorem toRunData_assumed {m : ℕ} (B : Boxes m) (x : StageState (m + 1)) :
    B.toRunData.Assumed x ↔ B.InAssumed x := by
  unfold RunData.Assumed InAssumed toRunData
  simp only
  constructor
  · intro h i
    have h0 := h (finProdFinEquiv ((0 : Fin 2), i))
    have h1 := h (finProdFinEquiv ((1 : Fin 2), i))
    simp only [Equiv.symm_apply_apply] at h0 h1
    have hne : ((1 : Fin 2) = 0) ↔ False := by decide
    simp only [hne, ite_true, ite_false] at h0 h1
    exact ⟨by linarith, h1⟩
  · intro h j
    generalize finProdFinEquiv.symm j = q
    obtain ⟨s, i⟩ := q
    by_cases hs : s = 0
    · simp only [hs, ite_true]; linarith [(h i).1]
    · simp only [hs, ite_false]; exact (h i).2

/-- The one-sided recovered constraints of `toRunData` hold exactly when the state is in the
recovered bands and in `C`. -/
theorem toRunData_recovered {m : ℕ} (B : Boxes m) (x : StageState (m + 1)) :
    B.toRunData.Recovered x ↔ B.InRecovered x :=
  and_congr_right fun _ ↦ toRunData_assumed { B with lo := B.lo', hi := B.hi' } x

/-- A well-formed box list gives well-formed run data. -/
theorem toRunData_wellFormed {m : ℕ} (B : Boxes m) {U : Set (StageState (m + 1))}
    (h : B.WellFormed U) :
    B.toRunData.WellFormed U := by
  refine ⟨h.compact, h.subset, ?_, ?_⟩
  · intro j
    unfold toRunData
    simp only
    by_cases hs : (finProdFinEquiv.symm j).1 = 0
    · simp only [hs, ite_true]; exact (h.cont _).neg
    · simp only [hs, ite_false]; exact h.cont _
  · intro j
    unfold toRunData
    simp only
    by_cases hs : (finProdFinEquiv.symm j).1 = 0
    · simp only [hs, ite_true]; linarith [h.lo_strict (finProdFinEquiv.symm j).2]
    · simp only [hs, ite_false]; exact h.hi_strict _

/-- Lower recovery of observable `i`: every solution of `v` in `U` that starts at `x0` at time `t0`
and stays in the assumed bands up to a time `c ≤ tend` keeps `f i` at least `lo' i` up to `c`. -/
@[expose] def RecoverLower {m : ℕ} (B : Boxes m) (v : ℝ → StageState (m + 1) → StageState (m + 1))
    (U : Set (StageState (m + 1))) (t0 tend : ℝ) (x0 : StageState (m + 1)) (i : Fin B.n) : Prop :=
  ∀ c ∈ Icc t0 tend, ∀ x : ℝ → StageState (m + 1), ODE.SolvesOn v U t0 c x → x t0 = x0 →
    (∀ t ∈ Icc t0 c, B.InAssumed (x t)) → ∀ t ∈ Icc t0 c, B.lo' i ≤ B.f i (x t)

/-- Upper recovery of observable `i`: every solution of `v` in `U` that starts at `x0` at time `t0`
and stays in the assumed bands up to a time `c ≤ tend` keeps `f i` at most `hi' i` up to `c`. -/
@[expose] def RecoverUpper {m : ℕ} (B : Boxes m) (v : ℝ → StageState (m + 1) → StageState (m + 1))
    (U : Set (StageState (m + 1))) (t0 tend : ℝ) (x0 : StageState (m + 1)) (i : Fin B.n) : Prop :=
  ∀ c ∈ Icc t0 tend, ∀ x : ℝ → StageState (m + 1), ODE.SolvesOn v U t0 c x → x t0 = x0 →
    (∀ t ∈ Icc t0 c, B.InAssumed (x t)) → ∀ t ∈ Icc t0 c, B.f i (x t) ≤ B.hi' i

/-- Compact recovery: every solution of `v` in `U` that starts at `x0` at time `t0` and stays in the
assumed bands up to a time `c ≤ tend` stays in `C` up to `c`. -/
@[expose] def RecoverCompact {m : ℕ} (B : Boxes m) (v : ℝ → StageState (m + 1) → StageState (m + 1))
    (U : Set (StageState (m + 1))) (t0 tend : ℝ) (x0 : StageState (m + 1)) : Prop :=
  ∀ c ∈ Icc t0 tend, ∀ x : ℝ → StageState (m + 1), ODE.SolvesOn v U t0 c x → x t0 = x0 →
    (∀ t ∈ Icc t0 c, B.InAssumed (x t)) → ∀ t ∈ Icc t0 c, x t ∈ B.C

/-- Lower and upper recovery of every observable and compact recovery together give the recovery
clause of `toRunData`: a solution that stays in the assumed bands up to `c` stays in the recovered
bands and in `C` up to `c`. -/
theorem recover_of_families {m : ℕ} (B : Boxes m) {v : ℝ → StageState (m + 1) → StageState (m + 1)}
    {U : Set (StageState (m + 1))} {t0 tend : ℝ} {x0 : StageState (m + 1)}
    (hlo : ∀ i, B.RecoverLower v U t0 tend x0 i) (hhi : ∀ i, B.RecoverUpper v U t0 tend x0 i)
    (hC : B.RecoverCompact v U t0 tend x0) :
    ∀ c ∈ Icc t0 tend, ∀ x : ℝ → StageState (m + 1), ODE.SolvesOn v U t0 c x → x t0 = x0 →
      (∀ t ∈ Icc t0 c, B.toRunData.Assumed (x t)) →
      ∀ t ∈ Icc t0 c, B.toRunData.Recovered (x t) := by
  intro c hc x hx hx0 hass t ht
  have hass' : ∀ s ∈ Icc t0 c, B.InAssumed (x s) :=
    fun s hs ↦ (B.toRunData_assumed (x s)).1 (hass s hs)
  rw [toRunData_recovered]
  exact ⟨hC c hc x hx hx0 hass' t ht, fun i ↦
      ⟨hlo i c hc x hx hx0 hass' t ht, hhi i c hc x hx hx0 hass' t ht⟩⟩

/-- A state in the recovered bands of a box list satisfies the recovered constraints of its run
data. -/
theorem init_of_boxes {m : ℕ} (B : Boxes m) {x0 : StageState (m + 1)} (h : B.InRecovered x0) :
    B.toRunData.Recovered x0 :=
  (B.toRunData_recovered x0).2 h

end Boxes

end StageSetup
end Protocol
end AffineCore
