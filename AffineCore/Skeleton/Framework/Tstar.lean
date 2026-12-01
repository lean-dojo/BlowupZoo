/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.UpToBridge
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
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
# The blowup time `T*` from the induction hypotheses

`tstar_of_hypH` reads the time facts of the protocol off the hypotheses `HypH` at every stage
`m ≥ 2`: the planting times increase to `T*`, the first layer is planted at time `1`, the phases of
each stage are strictly ordered and the next layer is planted when the steer ends, and the time left
after stage `j + 1` starts is at most `2 lenStage / sigma (j - 1)`. The tail bound comes from the
halving estimate `sub_le_of_halving`, since `sigmaSep ≤ 1/2` makes the stage lengths at least halve
from one stage to the next.
-/

public section

noncomputable section

open Set Filter Topology


namespace AffineCore
namespace StageAnalysis

/-- A telescoping bound: if `f (i + 1) - f i ≤ d i` and `d (i + 1) ≤ d i / 2` for `i ≥ n`, then
`f N - f n ≤ 2 d n - 2 d N` for every `N ≥ n`. -/
private theorem sub_le_of_halving {f d : ℕ → ℝ} {n : ℕ}
    (hstep : ∀ i, n ≤ i → f (i + 1) - f i ≤ d i) (hhalf : ∀ i, n ≤ i → d (i + 1) ≤ d i / 2) :
    ∀ N, n ≤ N → f N - f n ≤ 2 * d n - 2 * d N := by
  intro N hN
  induction N with
  | zero =>
    have : n = 0 := by omega
    subst this; simp
  | succ N ih =>
    rcases Nat.lt_or_ge N n with h | h
    · have : n = N + 1 := by omega
      subst this; simp
    · have h1 := ih h
      have h2 := hstep N h
      have h3 := hhalf N h
      linarith

/-- Under `HypH` at every stage `m ≥ 2`, with `sigmaSep ≤ 1/2` and `lenStage ≥ 0`, the readout
satisfies `TstarFacts`, plants its first layer at time `1`, has planting times tending to `T*`,
leaves at most `2 lenStage / sigma (j - 1)` after stage `j + 1` starts, and orders the times of each
stage as `tIn < tA < tOne < tB = tIn` of the next. -/
theorem tstar_of_hypH {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {W : StageWindows}
    (hH : ∀ m : ℕ, 2 ≤ m → HypH C P N1 k (Protocol.readout W P N1 k) m)
    (hsep : C.sigmaSep ≤ 1 / 2) (hlen : 0 ≤ C.lenStage) :
    let S := Protocol.readout W P N1 k
    TstarFacts S ∧ S.tIn 1 = 1 ∧ Tendsto (fun n : ℕ ↦ S.tIn (n + 1)) atTop (𝓝 S.Tstar) ∧
      (∀ j : ℕ, 1 ≤ j → S.Tstar - S.tIn (j + 1) ≤ 2 * C.lenStage / S.sigma (j - 1)) ∧
      (∀ m : ℕ, 1 ≤ m → S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧
        S.tB m = S.tIn (m + 1)) := by
  set S := Protocol.readout W P N1 k with hS
  have times : ∀ m : ℕ, 1 ≤ m →
      S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧ S.tB m = S.tIn (m + 1) :=
    fun m hm ↦ (hH (m + 1) (by omega)).times m hm (by omega)
  have sigpos : ∀ n : ℕ, 0 < S.sigma n := fun n ↦ (hH (n + 2) (by omega)).sigma_pos n (by omega)
  have slen : ∀ n : ℕ, 2 ≤ n → S.tB n - S.tIn n ≤ C.lenStage / S.sigma (n - 2) :=
    fun n hn ↦ (hH (n + 1) (by omega)).stage_len n hn (by omega)
  have csep : ∀ j : ℕ, 1 ≤ j → S.sigma (j - 1) ≤ C.sigmaSep * S.sigma j :=
    fun j hj ↦ ((hH (j + 1) (by omega)).clock_sep j hj (by omega)).1
  set f : ℕ → ℝ := fun n ↦ S.tIn (n + 1) with hf
  set d : ℕ → ℝ := fun n ↦ C.lenStage / S.sigma (n - 1) with hd
  have hstep : ∀ i, 1 ≤ i → f (i + 1) - f i ≤ d i := by grind
  have hhalf : ∀ i, 1 ≤ i → d (i + 1) ≤ d i / 2 := by
    intro i hi
    simp only [hd]
    have hs := csep i hi
    have : i + 1 - 1 = i := by omega
    rw [this]
    have hp := sigpos i
    have hp' := sigpos (i - 1)
    have hle : S.sigma (i - 1) ≤ S.sigma i / 2 := by nlinarith
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div, div_le_div_iff₀ hp hp']
    nlinarith
  have hdnn : ∀ i, 0 ≤ d i := fun i ↦ by simp only [hd]; exact div_nonneg hlen (sigpos _).le
  have htail : ∀ n, 1 ≤ n → ∀ N, n ≤ N → f N - f n ≤ 2 * d n := by
    intro n hn N hN
    have := sub_le_of_halving (fun i hi ↦ hstep i (hn.trans hi)) (fun i hi ↦
        hhalf i (hn.trans hi)) N hN
    linarith [hdnn N]
  have hmonof : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    have h := times (n + 1) (by omega)
    simp only [hf]
    rw [← h.2.2.2]; exact h.1.trans (h.2.1.trans h.2.2.1)
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨max (f 0) (f 1 + 2 * d 1), ?_⟩
    rintro _ ⟨N, rfl⟩
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; exact le_max_left _ _
    · have := htail 1 le_rfl N hpos
      exact (by linarith : f N ≤ f 1 + 2 * d 1).trans (le_max_right _ _)
  have hTstar : S.Tstar = ⨆ n, f n := by rfl
  have hle_sup : ∀ n, f n ≤ S.Tstar := fun n ↦ by rw [hTstar]; exact le_ciSup hbdd n
  have hlt_sup : ∀ n, f n < S.Tstar :=
    fun n ↦ (hmonof (Nat.lt_succ_self n)).trans_le (hle_sup (n + 1))
  have htend : Tendsto f atTop (𝓝 S.Tstar) := by
    rw [hTstar]; exact tendsto_atTop_ciSup hmonof.monotone hbdd
  have tIn_one : S.tIn 1 = 1 := (hH 2 le_rfl).tIn_one
  refine ⟨?_, tIn_one, htend, ?_, times⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j hi hij
      have := hmonof.monotone (show i - 1 ≤ j - 1 by omega)
      simp only [hf] at this
      have e1 : i - 1 + 1 = i := by omega
      have e2 : j - 1 + 1 = j := by omega
      rwa [e1, e2] at this
    · intro j hj
      have := hlt_sup (j - 1)
      simp only [hf] at this
      have e1 : j - 1 + 1 = j := by omega
      rwa [e1] at this
    · intro j hj
      have h := times j hj
      have := hle_sup j
      simp only [hf] at this
      exact ⟨h.1.le, (h.2.1.trans h.2.2.1).trans_le (h.2.2.2 ▸ this)⟩
    · intro j hj
      exact (times j hj).2.2.2
    · have := hle_sup 0
      simp only [hf] at this
      rw [zero_add, tIn_one] at this
      linarith
  · intro j hj
    have hev : ∀ᶠ N in atTop, f N ≤ f j + 2 * d j :=
      Filter.eventually_atTop.2 ⟨j, fun N hN ↦ by linarith [htail j hj N hN]⟩
    have := le_of_tendsto htend hev
    simp only [hf, hd] at this ⊢
    rw [mul_div_assoc]
    linarith

end StageAnalysis
end AffineCore
