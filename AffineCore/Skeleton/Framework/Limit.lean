/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Induction
import AffineCore.Skeleton.Framework.UpToAnti
import AffineCore.Skeleton.Framework.StageAux.Bridge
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
# Lemma S from its base and its step

`factsUpTo_of_base_step` proves `Induction`: the base case `InductionBase` and the induction step
`InductionStep` give, for every datum in standing, a protocol with no default branch, the hypotheses
`hypH` at every stage `m ≥ 2` and the facts of Lemma S up to every time below `T*`. The supremum
form of `T*` is `readout_Tstar`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace StageAnalysis

/-- The blowup time `T*` of the readout is the supremum of the planting times of the protocol. -/
private theorem readout_Tstar (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).Tstar = ⨆ n : ℕ,
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n := rfl

/-- The induction of Lemma S: its base and its step give no default branch, `hypH` at every stage
`m ≥ 2` and `ReadoutFactsUpTo` at every `T < T*`. -/
theorem factsUpTo_of_base_step : Induction := by
  intro hbase hstep W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall hML hk hsched
  set S := Protocol.readout W P N1 k with hS
  set pd := Protocol.protocolData W.CS P N1 k
  obtain ⟨hND0, hH2, hUp2⟩ :=
    hbase W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall hML hk hsched
  have inv : ∀ m : ℕ, 2 ≤ m →
      (∀ n, n + 1 < m → Protocol.StageSetup.NoDefault pd.pr pd.th
        (Protocol.Readout.stageSetup pd n)) ∧
      (∀ n, 2 ≤ n → n ≤ m → hypH W L P ε εs N1 k S n) ∧
      ReadoutFactsUpTo W P ε N1 k S (S.tIn m) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_ge m 2 with hlt | hge
      · have hm2 : m = 1 := by omega
        subst hm2
        refine ⟨?_, ?_, hUp2⟩
        · intro n hn
          have : n = 0 := by omega
          subst this; exact hND0
        · intro n hn hnm
          have : n = 2 := by omega
          subst this; exact hH2
      · obtain ⟨hND, hHall, hUp⟩ := ih hge
        obtain ⟨hNDm, hHsucc, hUpB⟩ :=
          hstep W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall hML hk hsched m
            hge hND hHall hUp
        refine ⟨?_, ?_, ?_⟩
        · intro n hn
          rcases Nat.lt_or_ge (n + 1) m with h | h
          · exact hND n h
          · have : n = m - 1 := by omega
            subst this; exact hNDm
        · intro n hn hnm
          rcases Nat.lt_or_ge n (m + 1) with h | h
          · exact hHall n hn (by omega)
          · have : n = m + 1 := by omega
            subst this; exact hHsucc
        · have ht := (hHsucc.1.times m (by omega) (by omega)).2.2.2
          rw [← ht]; exact hUpB
  refine ⟨?_, fun m hm ↦ (inv m hm).2.1 m hm le_rfl, ?_⟩
  · intro n
    exact (inv (n + 2) (by omega)).1 n (by omega)
  · intro T hT
    have hchain : ∀ i : ℕ, Protocol.Readout.tIn pd i < Protocol.Readout.tIn pd (i + 1) := by
      intro i
      have hH := (inv (i + 2) (by omega)).2.1 (i + 2) (by omega) le_rfl
      have h := hH.1.times (i + 1) (by omega) (by omega)
      rw [← Skeleton.StageAux.Bridge.readout_tIn_succ W P N1 k i,
          ← Skeleton.StageAux.Bridge.readout_tIn_succ W P N1 k (i + 1), ← h.2.2.2]
      exact h.1.trans (h.2.1.trans h.2.2.1)
    have hmono : StrictMono (Protocol.Readout.tIn pd) := strictMono_nat_of_lt_succ hchain
    have hex : ∃ n : ℕ, T < Protocol.Readout.tIn pd n := by
      by_contra hne
      push Not at hne
      have hbdd : BddAbove (Set.range (Protocol.Readout.tIn pd)) :=
        ⟨T, by rintro _ ⟨n, rfl⟩; exact hne n⟩
      have : (⨆ n : ℕ, Protocol.Readout.tIn pd n) ≤ T := ciSup_le hne
      rw [hS, readout_Tstar] at hT
      exact absurd (hT.trans_le this) (lt_irrefl _)
    obtain ⟨n, hn⟩ := hex
    have hle : T ≤ S.tIn (max n 1 + 1) := by
      rw [hS, Skeleton.StageAux.Bridge.readout_tIn_succ]
      exact hn.le.trans (hmono.monotone (le_max_left n 1))
    exact ((inv (max n 1 + 1) (by omega)).2.2).anti hle

end StageAnalysis
end AffineCore
