/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.RunBoxes
import AffineCore.Framework.ODE.Along
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The angle `psi` along a stage run

Along a solution of a stage field, the angle `psi` moves at the rate of the control, so a bound
`|u| ≤ K` gives `|psi t - psi a| ≤ K (t - a)` (`psi_drift_le`) and keeps `psi` in any window that
contains its start widened by `K (b - a)` (`psi_window_of_rate`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverGPsi

open Protocol

/-- Along a solution with control at most `K`, `|psi t - psi a| ≤ K (t - a)`. -/
private theorem psi_drift_le {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {K : ℝ}
    (hK : ∀ t ∈ Ioo a b, |u t (x t)| ≤ K) :
    ∀ t ∈ Icc a b, |(x t).psi - (x a).psi| ≤ K * (t - a) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; simp
  · have hcont : ContinuousOn (fun s ↦ (x s).psi) (Icc a t) :=
      (StageState.continuous_psi.continuousOn).comp (hx.cont.mono (Icc_subset_Icc le_rfl ht.2))
        (fun _ _ ↦ mem_univ _)
    have hder : ∀ s ∈ Ioo a t, HasDerivAt (fun s ↦ (x s).psi) (u s (x s)) s := fun s hs ↦
      Along.Pointwise.hasDerivAt_psi (hx.derivAt s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun s ↦ (x s).psi) (fun s ↦ u s (x s)) h hcont hder
    have hc' : c ∈ Ioo a b := ⟨hc.1, lt_of_lt_of_le hc.2 ht.2⟩
    have hpos : 0 < t - a := sub_pos.2 h
    have : (x t).psi - (x a).psi = u c (x c) * (t - a) := by
      rw [hslope]; field_simp
    rw [this, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hK c hc') hpos.le

/-- Along a solution with control at most `K`, if `psi a ± K (b - a)` lies in `[lo, hi]`, then `psi`
stays in `[lo, hi]` on `[a, b]`. -/
theorem psi_window_of_rate {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {K lo hi : ℝ}
    (hK : ∀ t ∈ Ioo a b, |u t (x t)| ≤ K)
    (hlo : lo + K * (b - a) ≤ (x a).psi) (hhi : (x a).psi + K * (b - a) ≤ hi) :
    ∀ t ∈ Icc a b, lo ≤ (x t).psi ∧ (x t).psi ≤ hi := by
  intro t ht
  rcases eq_or_lt_of_le (le_trans ht.1 ht.2) with hab | hab
  · have hta : t = a := le_antisymm (hab ▸ ht.2) ht.1
    subst hta
    have h0 : K * (b - t) = 0 := by rw [← hab, sub_self, mul_zero]
    rw [h0] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  · have hK0 : 0 ≤ K := by
      obtain ⟨c, hc⟩ : ∃ c, c ∈ Ioo a b := ⟨(a + b) / 2, by constructor <;> linarith⟩
      exact le_trans (abs_nonneg _) (hK c hc)
    have hd := psi_drift_le hx hK t ht
    have hmono : K * (t - a) ≤ K * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK0
    have h1 := abs_le.1 (le_trans hd hmono)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

end RecoverGPsi
end StageAux
end Skeleton
end AffineCore
