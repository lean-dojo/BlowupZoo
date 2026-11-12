/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting

public import AffineCore.Skeleton.Framework.PlantBridge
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The stage index on each stage window

`stageIndex_on_window` shows that the stage index of the protocol equals `n` on the window
`[tIn n, tIn (n + 1))` once the planting times increase strictly up to `n + 1`, and
`indexFactsBelow_of_chain` records this for every stage below `N`. `tIn_lt_tIn_succ` gives the
strict increase from a positive rate, a positive blend length and nonnegative steer length and
horizon.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Protocol

/-- For every stage `n < N`, the stage index equals `n` on `[tIn n, tIn (n + 1))` and at `tIn n`. -/
@[expose] def IndexFactsBelow (pd : ProtocolData) (N : ℕ) : Prop :=
  ∀ n : ℕ, n < N →
    (∀ t ∈ Ico (Readout.tIn pd n) (Readout.tIn pd (n + 1)), Readout.stageIndex pd t = n) ∧
    Readout.stageIndex pd (Readout.tIn pd n) = n

/-- If the planting times increase strictly up to stage `n` and `tIn n < tIn (n + 1)`, the stage
index is `n` on `[tIn n, tIn (n + 1))` and in particular at `tIn n`. -/
theorem stageIndex_on_window (pd : ProtocolData) {n : ℕ}
    (hchain : ∀ i, i < n → Readout.tIn pd i < Readout.tIn pd (i + 1))
    (hlen : Readout.tIn pd n < Readout.tIn pd (n + 1)) :
    (∀ t ∈ Ico (Readout.tIn pd n) (Readout.tIn pd (n + 1)), Readout.stageIndex pd t = n) ∧
      Readout.stageIndex pd (Readout.tIn pd n) = n := by
  have hmono : ∀ i, i ≤ n → Readout.tIn pd i ≤ Readout.tIn pd n := by
    intro i hi
    have key : ∀ d : ℕ, i + d ≤ n → Readout.tIn pd i ≤ Readout.tIn pd (i + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 : Readout.tIn pd i ≤ Readout.tIn pd (i + d) := ih (by omega)
        have h2 : Readout.tIn pd (i + d) < Readout.tIn pd (i + d + 1) := hchain (i + d) (by omega)
        have : i + (d + 1) = i + d + 1 := by omega
        rw [this]
        exact h1.trans h2.le
    have := key (n - i) (by omega)
    have hni : i + (n - i) = n := by omega
    rwa [hni] at this
  refine ⟨fun t ht ↦ stageIndex_eq_of_chain pd (fun i hi ↦ (hmono i hi).trans ht.1) ht.2,
    stageIndex_eq_of_chain pd (fun i hi ↦ hmono i hi) hlen⟩

/-- Planting times that increase strictly below `N` give the index facts below `N`. -/
theorem indexFactsBelow_of_chain (pd : ProtocolData) {N : ℕ}
    (hchain : ∀ i, i < N → Readout.tIn pd i < Readout.tIn pd (i + 1)) : IndexFactsBelow pd N :=
  fun n hn ↦ stageIndex_on_window pd (fun i hi ↦ hchain i (hi.trans hn)) (hchain n hn)

/-- A stage with positive rate `Gam`, positive blend length and nonnegative steer length and horizon
ends strictly after it starts. -/
theorem tin_lt_tb_of_pos (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : StageSetup m)
    (hΓ : 0 < S.inp.Gam) (hb : 0 < S.inp.blendLen) (hs : 0 ≤ S.inp.steerLen)
    (hh : 0 ≤ S.inp.horizon) : S.tin < S.tb pr th := by
  have hta : S.tin ≤ S.ta pr th := (ODE.hitTime_mem (a := S.tin) (b := S.thor) (by
    change S.tin ≤ S.tin + S.inp.horizon; linarith)).1
  have h1 : 0 < S.inp.blendLen / S.inp.Gam := div_pos hb hΓ
  have h2 : 0 ≤ S.inp.steerLen / S.inp.Gam := div_nonneg hs hΓ.le
  change S.tin < S.ta pr th + S.inp.blendLen / S.inp.Gam + S.inp.steerLen / S.inp.Gam
  linarith

/-- Under the same conditions on its inputs, stage `n + 1` is planted strictly after stage `n`. -/
theorem tIn_lt_tIn_succ (pd : ProtocolData) (n : ℕ)
    (hΓ : 0 < (Readout.stageSetup pd n).inp.Gam)
    (hb : 0 < (Readout.stageSetup pd n).inp.blendLen)
    (hs : 0 ≤ (Readout.stageSetup pd n).inp.steerLen)
    (hh : 0 ≤ (Readout.stageSetup pd n).inp.horizon) :
    Readout.tIn pd n < Readout.tIn pd (n + 1) := by
  rw [tIn_succ, ← stageSetup_tin pd n]
  exact tin_lt_tb_of_pos pd.pr pd.th _ hΓ hb hs hh

end Protocol
end AffineCore
