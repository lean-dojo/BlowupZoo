/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Elementary

public import BoussinesqBlowup.Num.OverTiltCertF
public import BoussinesqBlowup.Num.SlabRead
import BoussinesqBlowup.Num.PreCrossingCert
import BoussinesqBlowup.Num.OverTilt
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Chunk covers and the formula of the over-tilt margin

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `otBm1E`: `β - 1` in factored form as a formula, read by the landing rows of
  `BoussinesqBlowup.Num.DressedRows` for W9.
* `coverWalk`: A list of chunks with ranges `[Da c, Db c]` covers `[a, b]`: the first starts at or
  before `a`, each starts at or before the end of the one before, and the last ends at or after `b`.
* `coverWalk_sound`: Soundness of `coverWalk`: every point of `[a, b]` lies in some chunk.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- `β - 1` in factored form as a formula, read by the landing rows of
`BoussinesqBlowup.Num.DressedRows` for W9. -/
@[expose] def otBm1E : Expr :=
  Expr.add
    (Expr.mul (Expr.sub (Expr.mul (Expr.var 0) (Expr.var 4)) (Expr.const 1))
      (Expr.sub (Expr.const 1) (Expr.var 8)))
    (Expr.mul otBtE (Expr.var 8))

/-- A list of chunks with ranges `[Da c, Db c]` covers `[a, b]`: the first starts at or before `a`,
each starts at or before the end of the one before, and the last ends at or after `b`. The dressed
chunk lists are checked by this walk (`dChunksCover`). -/
@[expose] def coverWalk {α : Type*} (Da Db : α → ℚ) (l : List α) (a b : ℚ) : Bool :=
  match l with
  | [] => false
  | ch :: rest => decide (Da ch ≤ a) && go ch rest
where
  /-- Checks that each chunk starts at or before the previous end and that the last ends at or after
  `b`. -/
  go : α → List α → Bool
  | ch, [] => decide (b ≤ Db ch)
  | ch, ch' :: rest => decide (Da ch' ≤ Db ch) && go ch' rest

/-- Every point between the first chunk's start and `b` lies in some chunk of a list accepted
by `coverWalk.go`. -/
private theorem coverWalk_sound_go_aux {α : Type*} (Da Db : α → ℚ) (b : ℚ) :
    ∀ (rest : List α) (ch : α), coverWalk.go Da Db b ch rest = true →
      ∀ D : ℝ, (Da ch : ℝ) ≤ D → D ≤ (b : ℝ) → ∃ ch' ∈ ch :: rest, D ∈
        Icc (Da ch' : ℝ) (Db ch') := by
  intro rest
  induction rest with
  | nil =>
    intro ch h D h1 h2
    simp only [coverWalk.go, decide_eq_true_eq] at h
    exact ⟨ch, List.mem_cons_self, h1, h2.trans (by exact_mod_cast h)⟩
  | cons ch' rest ih =>
    intro ch h D h1 h2
    simp only [coverWalk.go, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_or_gt D (Db ch : ℝ) with hle | hlt
    · exact ⟨ch, List.mem_cons_self, h1, hle⟩
    · have hnext : (Da ch' : ℝ) ≤
          D := (show (Da ch' : ℝ) ≤ Db ch by exact_mod_cast h.1).trans hlt.le
      obtain ⟨c', hc', hDc⟩ := ih ch' h.2 D hnext h2
      exact ⟨c', List.mem_cons_of_mem _ hc', hDc⟩

/-- Soundness of `coverWalk`: every point of `[a, b]` lies in some chunk. -/
theorem coverWalk_sound {α : Type*} (Da Db : α → ℚ) (l : List α) (a b : ℚ)
    (h : coverWalk Da Db l a b = true) (D : ℝ) (hD : D ∈ Icc (a : ℝ) b) :
    ∃ ch ∈ l, D ∈ Icc (Da ch : ℝ) (Db ch) := by
  cases l with
  | nil => simp [coverWalk] at h
  | cons ch rest =>
    simp only [coverWalk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact coverWalk_sound_go_aux Da Db b rest ch h.2 D
      ((show (Da ch : ℝ) ≤ a by exact_mod_cast h.1).trans hD.1) hD.2

end BoussinesqBlowup.Num
