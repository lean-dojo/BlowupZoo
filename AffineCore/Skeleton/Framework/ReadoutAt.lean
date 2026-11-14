/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.Instance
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
# Reading the protocol at a time

We identify the readout of the protocol at a time `t` with the trajectory of the stage whose window
contains `t`. `stageIndex_eq_of_chain` and `stageIndex_eq` find the stage index from the planting
times, and `layerAt_eq` and `psi_eq` read the layers and the angle off that stage's trajectory.

We also treat the readouts `layerWith`, `psiWith` and `familyReadout`, in which stage `m - 1` runs
with a chosen kick strength `l` on its window (`FamActive`). Off that window they agree with the
plain readout, on it they are the run with kick `l`, and their times and scales are those of the
protocol.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Protocol

/-- The planting times of the readout are those of the protocol history. -/
theorem readout_tIn_eq (pd : ProtocolData) (m : ℕ) :
    Readout.tIn pd m = Protocol.tIn pd.pr pd.th pd.schedule pd.H0 m := by rfl

/-- If every planting time up to stage `n` is at most `t` and `t < tIn (n + 1)`, the stage index at
`t` is `n`. -/
theorem stageIndex_eq_of_chain (pd : ProtocolData) {n : ℕ} {t : ℝ}
    (hchain : ∀ i, i ≤ n → Readout.tIn pd i ≤ t) (hnext : t < Readout.tIn pd (n + 1)) :
    Readout.stageIndex pd t = n := by
  unfold Readout.stageIndex Protocol.stageIndex
  have hset : {m : ℕ | ∀ i ≤ m, Protocol.tIn pd.pr pd.th pd.schedule pd.H0 i ≤ t} = Iic n := by
    ext m
    simp only [mem_ofPred_eq, mem_Iic]
    constructor
    · intro hm
      by_contra hlt
      push Not at hlt
      have := hm (n + 1) (Nat.succ_le_of_lt hlt)
      rw [← readout_tIn_eq] at this
      exact absurd (hnext.trans_le this) (lt_irrefl _)
    · intro hm i hi
      rw [← readout_tIn_eq]
      exact hchain i (hi.trans hm)
  rw [hset]
  exact csSup_Iic

/-- For strictly increasing planting times, the stage index is `n` on `[tIn n, tIn (n + 1))`. -/
theorem stageIndex_eq (pd : ProtocolData) (hmono : StrictMono (Readout.tIn pd)) {n : ℕ} {t : ℝ}
    (h1 : Readout.tIn pd n ≤ t) (h2 : t < Readout.tIn pd (n + 1)) : Readout.stageIndex pd t = n :=
  stageIndex_eq_of_chain pd (fun _ hi ↦ (hmono.monotone hi).trans h1) h2

/-- At a time of stage index `n`, layer `i` of the readout is layer `i` of the trajectory of stage
`n`. -/
theorem layerAt_eq (pd : ProtocolData) {n : ℕ} {t : ℝ}
    (hidx : Protocol.stageIndex pd.pr pd.th pd.schedule pd.H0 t = n) (i : ℕ) (hi : i < n + 1) :
    Protocol.layerAt pd.pr pd.th pd.schedule pd.H0 i t =
      ((Readout.stageSetup pd n).traj pd.pr pd.th t).layer ⟨i, hi⟩ := by
  subst hidx
  unfold Protocol.layerAt Protocol.stateAt Readout.stageSetup
  rw [dite_eq_left hi]
  rfl

/-- At a time of stage index `n` after the start, the readout angle `psi` is that of the trajectory
of stage `n`. -/
theorem psi_eq (pd : ProtocolData) {n : ℕ} {t : ℝ}
    (hidx : Protocol.stageIndex pd.pr pd.th pd.schedule pd.H0 t = n) (ht : pd.H0.tin ≤ t) :
    Protocol.psi pd.pr pd.th pd.schedule pd.H0 t =
      ((Readout.stageSetup pd n).traj pd.pr pd.th t).psi := by
  subst hidx
  unfold Protocol.psi Protocol.stateAt Readout.stageSetup
  rw [ite_eq_right (not_lt.2 ht)]
  rfl

/-- No stage is replaced when the stage index is `0`. -/
theorem not_famActive_zero (pd : ProtocolData) (t : ℝ) : ¬ FamActive pd 0 t :=
  fun h ↦ absurd h.1 (lt_irrefl 0)

/-- With no replaced stage, layer `j ≥ 1` of `layerWith` is layer `j - 1` of the protocol. -/
theorem layerWith_plain (pd : ProtocolData) (l : ℝ) (j : ℕ) (hj : 0 < j) (t : ℝ) :
    layerWith pd 0 l j t = Protocol.layerAt pd.pr pd.th pd.schedule pd.H0 (j - 1) t := by
  unfold layerWith
  rw [dite_eq_right (fun h ↦ not_famActive_zero pd t h.1), ite_eq_left hj]

/-- With no replaced stage, `psiWith` is the protocol angle. -/
theorem psiWith_plain (pd : ProtocolData) (l : ℝ) (t : ℝ) :
    psiWith pd 0 l t = Protocol.psi pd.pr pd.th pd.schedule pd.H0 t := by
  unfold psiWith
  rw [ite_eq_right (not_famActive_zero pd t)]

/-- On the window of the replaced stage `m - 1`, layer `j ≥ 1` of `layerWith` is layer `j - 1` of
the run with kick strength `l`. -/
theorem layerWith_fam (pd : ProtocolData) {m : ℕ} {l t : ℝ} (h : FamActive pd m t)
    (j : ℕ) (hj : 0 < j)
    (hjm : j - 1 < m - 1 + 1) :
    layerWith pd m l j t = ((Readout.stageSetup pd (m - 1)).family pd.pr pd.th l t).layer
      ⟨j - 1, hjm⟩ := by
  unfold layerWith
  rw [dite_eq_left ⟨h, hj, hjm⟩]

/-- On the window of the replaced stage, `psiWith` is the angle of the run with kick strength
`l`. -/
theorem psiWith_fam (pd : ProtocolData) {m : ℕ} {l t : ℝ} (h : FamActive pd m t) :
    psiWith pd m l t = ((Readout.stageSetup pd (m - 1)).family pd.pr pd.th l t).psi := by
  unfold psiWith
  rw [ite_eq_left h]

/-- Off the window of the replaced stage, `layerWith` agrees with the plain layers. -/
theorem layerWith_off (pd : ProtocolData) {m : ℕ} {l t : ℝ} (h : ¬ FamActive pd m t) (j : ℕ) :
    layerWith pd m l j t = layerWith pd 0 l j t := by
  unfold layerWith
  rw [dite_eq_right (fun h' ↦ h h'.1), dite_eq_right (fun h' ↦ not_famActive_zero pd t h'.1)]

/-- Off the window of the replaced stage, `psiWith` agrees with the plain angle. -/
theorem psiWith_off (pd : ProtocolData) {m : ℕ} {l t : ℝ} (h : ¬ FamActive pd m t) :
    psiWith pd m l t = psiWith pd 0 l t := by
  unfold psiWith
  rw [ite_eq_right h, ite_eq_right (not_famActive_zero pd t)]

/-- The readout with a replaced stage has the same planting vectors `p`, stage times, `T*` and
scales as the readout of the protocol. -/
theorem familyReadout_times (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (l : ℝ) :
    (familyReadout W P N1 k m l).p = (readout W P N1 k).p ∧
    (familyReadout W P N1 k m l).tIn = (readout W P N1 k).tIn ∧
    (familyReadout W P N1 k m l).tA = (readout W P N1 k).tA ∧
    (familyReadout W P N1 k m l).tOne = (readout W P N1 k).tOne ∧
    (familyReadout W P N1 k m l).tB = (readout W P N1 k).tB ∧
    (familyReadout W P N1 k m l).Tstar = (readout W P N1 k).Tstar ∧
    (familyReadout W P N1 k m l).sigma = (readout W P N1 k).sigma :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- In the readout with stage `m - 1` run at kick strength `l`, the kick strength of layer `m` is
`l`. -/
theorem familyReadout_lam_self (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    (hm : 0 < m) (l : ℝ) : (familyReadout W P N1 k m l).lam m = l := by
  change (if m = 0 then (0 : ℝ) else if m = m then l else _) = l
  rw [ite_eq_right (Nat.pos_iff_ne_zero.1 hm), ite_eq_left rfl]

end Protocol
end AffineCore
