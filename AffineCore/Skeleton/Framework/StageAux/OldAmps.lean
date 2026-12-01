/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.HypShape
import AffineCore.Skeleton.Framework.StageAux.CloseCarry
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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

/-!
# Older layers between their landing and a later planting

Under `HypH` at stage `m`, with `sigmaSep ≤ 1/2`, bounds how much time passes between the landing of
an older layer `i` and the planting of layer `m`, and deduces that the gradient amplitude `Aamp` of
layer `i` stays close to `sigma i ^ 2` at that planting (`oldAratio_at_planting`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace OldAmps

open StageAnalysis

/-- Between the planting of layer `i + 1` and that of a later layer `n ≤ m`, at most
`2 lenStage (1/sigma (i - 1) - 1/sigma (n - 2))` passes. -/
private theorem tIn_sub_tIn_le {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m) (hsep : C.sigmaSep ≤ 1 / 2)
    (hlen : 0 ≤ C.lenStage) {i : ℕ} (hi : 1 ≤ i) :
    ∀ n, i + 1 ≤ n → n ≤ m →
      S.tIn n - S.tIn (i + 1) ≤ 2 * C.lenStage * ((S.sigma (i - 1))⁻¹ - (S.sigma (n - 2))⁻¹) := by
  intro n hin hnm
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge (i + 1) (n + 1) with hlt | hge
    · have hn2 : 2 ≤ n := by omega
      have hnm' : n < m := by omega
      have hprev := ih (by omega) hnm'.le
      obtain ⟨_, _, _, hB⟩ := H.times n (by omega) hnm'
      have hlenN := H.stage_len n hn2 hnm'
      have hsepN := (H.clock_sep (n - 1) (by omega) (by omega)).1
      have hσa : 0 < S.sigma (n - 2) := H.sigma_pos (n - 2) (by omega)
      have hσb : 0 < S.sigma (n - 1) := H.sigma_pos (n - 1) (by omega)
      have hnn : n - 1 - 1 = n - 2 := by omega
      rw [hnn] at hsepN
      have h2σ : 2 * S.sigma (n - 2) ≤ S.sigma (n - 1) := by nlinarith
      have hinv : (S.sigma (n - 1))⁻¹ ≤ 2⁻¹ * (S.sigma (n - 2))⁻¹ := by
        rw [← mul_inv]
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h2σ
      have hstep : C.lenStage / S.sigma (n - 2) ≤
          2 * C.lenStage * ((S.sigma (n - 2))⁻¹ - (S.sigma (n - 1))⁻¹) := by
        rw [div_eq_mul_inv]
        nlinarith [inv_pos.mpr hσa]
      have hn1 : n + 1 - 2 = n - 1 := by omega
      rw [hn1]
      have : S.tIn (n + 1) - S.tIn (i + 1) = (S.tB n - S.tIn n) + (S.tIn n - S.tIn (i + 1)) := by
        rw [hB]; ring
      rw [this]
      linarith
    · have heq : n + 1 = i + 1 := by omega
      rw [heq]
      have : i + 1 - 2 = i - 1 := by omega
      rw [this, sub_self, sub_self, mul_zero]

/-- For `1 ≤ i ≤ m - 2`, at most `2 lenStage / sigma (i - 1)` passes from the landing of layer `i`
to the planting of layer `m`. -/
theorem elapsed_since_landing {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m) (hsep : C.sigmaSep ≤ 1 / 2)
    (hlen : 0 ≤ C.lenStage) :
    ∀ i, 1 ≤ i → i ≤ m - 2 → S.tIn m - S.tB i ≤ 2 * C.lenStage / S.sigma (i - 1) := by
  intro i hi him
  have h2 := H.two_le
  obtain ⟨_, _, _, hBi⟩ := H.times i hi (by omega)
  rw [hBi]
  have h := tIn_sub_tIn_le H hsep hlen hi m (by omega) le_rfl
  have hσ : 0 < S.sigma (m - 2) := H.sigma_pos (m - 2) (by omega)
  have hinv : 0 ≤ (S.sigma (m - 2))⁻¹ := (inv_pos.mpr hσ).le
  rw [div_eq_mul_inv]
  nlinarith

/-- At the planting of layer `m`, each older layer `i ≤ m - 2` has `|Aamp i / sigma i ^ 2 - 1|` at
most the landing tolerance `aTolLand` plus its drift rate `aRate` times the elapsed time bound. -/
theorem oldAratio_at_planting {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m) (hsep : C.sigmaSep ≤ 1 / 2)
    (hlen : 0 ≤ C.lenStage)
    (hrate : ∀ i, 1 ≤ i → i ≤ m - 2 → 0 ≤ C.aRate S.sigma (S.sTilt P N1 k) i) :
    ∀ i, 1 ≤ i → i ≤ m - 2 →
      |S.Aamp P N1 i (S.tIn m) / S.sigma i ^ 2 - 1| ≤
        C.aTolLand + C.aRate S.sigma (S.sTilt P N1 k) i * (2 * C.lenStage / S.sigma (i - 1)) := by
  intro i hi him
  have h2 := H.two_le
  obtain ⟨hlo, hhi⟩ := H.A_anchor i hi (by omega)
  have hel := elapsed_since_landing H hsep hlen i hi him
  have htB : S.tB i ≤ S.tIn m := CloseCarry.tB_le_tIn H i hi (by omega)
  have hdrift := H.Aratio_old i hi him (S.tIn m) ⟨htB, le_rfl⟩
  have hr := hrate i hi him
  have hanchor : |S.Aamp P N1 i (S.tB i) / S.sigma i ^ 2 - 1| ≤ C.aTolLand := by grind
  calc |S.Aamp P N1 i (S.tIn m) / S.sigma i ^ 2 - 1|
      ≤ |S.Aamp P N1 i (S.tIn m) / S.sigma i ^ 2 - S.Aamp P N1 i (S.tB i) / S.sigma i ^ 2| +
          |S.Aamp P N1 i (S.tB i) / S.sigma i ^ 2 - 1| := abs_sub_le _ _ _
    _ ≤ C.aRate S.sigma (S.sTilt P N1 k) i * (S.tIn m - S.tB i) + C.aTolLand :=
        add_le_add hdrift hanchor
    _ ≤ C.aRate S.sigma (S.sTilt P N1 k) i * (2 * C.lenStage / S.sigma (i - 1)) + C.aTolLand :=
        add_le_add (mul_le_mul_of_nonneg_left hel hr) le_rfl
    _ = _ := add_comm _ _

end OldAmps
end StageAux
end Skeleton
end AffineCore
