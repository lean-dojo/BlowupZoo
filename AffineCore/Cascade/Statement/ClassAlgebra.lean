/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Hypotheses
public import AffineCore.Design.Statement.CascadeClasses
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
# Parity, flatness and the time class

Notions shared by the level construction. `BiParity ε ε'` says how a function of `(t, s, a)`
changes under `s ↦ -s` and under `a ↦ -a`, and the level `n` signs are `epsSign n = (-1)^n`.
`SolvesForced` says that a pair `y = (V, W)` solves the forced amplitude system
`y' = ampOp â b̂ y + f` in time at every fixed `(s, a)`, with `ampOp a b = [[0, a], [b, 0]]`, and
that it is zero up to the planting time and from `Tstar` on. `FlatAtTin` asks that every
derivative vanish at the planting time, and `InnerIndep` that a function not depend on `a` on the
flat core.

`ClassAlgebraStatement` collects four ways into the time class `TMem`: derivative bounds with
bounded constants, the reciprocal `1/κ` of a coefficient bounded below (with the recursive constants
`kapRec`), a weight whose derivative bounds increase with the order, and the amplitude coefficients
under `CoeffBudget` (with the constant `Cbar`).
-/

public section

noncomputable section
open Real Set MeasureTheory
open scoped ContDiff Topology

namespace AffineCore

open BoussinesqBlowup
open AffineCore.CascadeClasses

namespace Cascade

/-- `φ(t, -s, a) = ε φ(t, s, a)` and `φ(t, s, -a) = ε' φ(t, s, a)` at every point. -/
@[expose] def BiParity (ε ε' : ℝ) (φ : P3 → ℝ) : Prop :=
  (∀ x : P3, φ (x.1, -x.2.1, x.2.2) = ε * φ x) ∧ (∀ x : P3, φ (x.1, x.2.1, -x.2.2) = ε' * φ x)

/-- The sign `(-1)^n` of level `n`. -/
@[expose] def epsSign (n : ℕ) : ℝ := (-1) ^ n

/-- The matrix `[[0, a], [b, 0]]` of the amplitude system `Θ' = a Ω`, `Ω' = b Θ`. -/
@[expose] def ampOp (a b : ℝ) : Mat2 := Mat2.ofEntries 0 a b 0

/-- The coefficients `â` and `b̂` are smooth on `(t0, Tstar)`, and on `[tin, Tstar)` their `j`-th
derivatives are at most `c_j Π^(j+1)` for every `j ≤ n`. -/
@[expose] def CoeffBudget (D : Frame) (ah bh : ℝ → ℝ) (c : ℕ → ℝ) (n : ℕ) : Prop :=
  ContDiffOn ℝ ∞ ah D.cdom ∧ ContDiffOn ℝ ∞ bh D.cdom ∧
    ∀ j : ℕ, j ≤ n → ∀ t ∈ D.I,
      |iteratedDeriv j ah t| ≤ c j * D.piL ^ (j + 1) ∧ |iteratedDeriv j bh t| ≤
          c j * D.piL ^ (j + 1)

/-- At every fixed phase and slow point, `y = (V, W)` solves `y' = [[0, â], [b̂, 0]] y + f` on
`(t0, Tstar)`, and `y` vanishes up to the planting time and from `Tstar` on. -/
structure SolvesForced (D : Frame) (ah bh : ℝ → ℝ) (f y : P3 → R2) : Prop where
  /-- The forced amplitude system on `(t0, Tstar)`. -/
  ode : ∀ (s : ℝ) (a : R2), ∀ t ∈ D.cdom,
    HasDerivAt (fun τ ↦ y (τ, s, a)) (ampOp (ah t) (bh t) (y (t, s, a)) + f (t, s, a)) t
  /-- `y` vanishes for `t ≤ tin`. -/
  planted : ∀ x : P3, x.1 ≤ D.tin → y x = 0
  /-- `y` vanishes for `t ≥ Tstar`. -/
  off : ∀ x : P3, D.Tstar ≤ x.1 → y x = 0

/-- Every iterated derivative of `φ` vanishes at the planting time. -/
@[expose] def FlatAtTin (D : Frame) (φ : P3 → ℝ) : Prop :=
  ∀ (w : List Ltr) (x : P3), x.1 = D.tin → iter w φ x = 0

/-- On the flat core `|a| < ℓ / 2` of the slab, `φ` depends only on time and phase. -/
@[expose] def InnerIndep (D : Frame) (φ : P3 → ℝ) : Prop :=
  ∀ x ∈ D.slab, ∀ y ∈ D.slab,
    x.1 = y.1 → x.2.1 = y.2.1 → ‖x.2.2‖ < D.ell / 2 → ‖y.2.2‖ < D.ell / 2 → φ x = φ y

/-- Bounds for the derivatives of a reciprocal, from Leibniz's rule on `κ · κ⁻¹ = 1`:
`kapRec 0 = κ₀` and `kapRec (b + 1) = c κ₀ C̄_{b+1} ∑_{i ≤ b} (b+1 choose i+1) kapRec (b - i)`. -/
@[expose] def kapRec (kap0 ck : ℝ) (Cbar : ℕ → ℝ) : ℕ → ℝ
  | 0 => kap0
  | b + 1 => ck * kap0 * Cbar (b + 1) *
      ∑ i ∈ Finset.range (b + 1), (((b + 1).choose (i + 1) : ℕ) : ℝ) * kapRec kap0 ck Cbar (b - i)
  decreasing_by exact Nat.lt_succ_of_le (Nat.sub_le b i)

/-- The largest of `1` and `C₀, …, C_r`, a nondecreasing majorant of `C` that is at least `1`. -/
@[expose] def Cbar (Cb : ℕ → ℝ) (r : ℕ) : ℝ :=
  max 1 ((Finset.range (r + 1)).sup' ⟨0, Finset.mem_range.2 r.succ_pos⟩ Cb)

/-- `Cbar Cb r` is at least `1`. -/
theorem one_le_Cbar (Cb : ℕ → ℝ) (r : ℕ) : 1 ≤ Cbar Cb r := le_max_left _ _

/-- `Cbar Cb r` is nonnegative. -/
theorem Cbar_nonneg (Cb : ℕ → ℝ) (r : ℕ) : 0 ≤ Cbar Cb r := zero_le_one.trans (one_le_Cbar Cb r)

/-- Each `C_j` with `j ≤ r` is at most `Cbar Cb r`. -/
theorem le_Cbar (Cb : ℕ → ℝ) {j r : ℕ} (hj : j ≤ r) : Cb j ≤ Cbar Cb r :=
  (Finset.le_sup' Cb (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans (le_max_right _ _)

/-- `Cbar Cb` is nondecreasing. -/
theorem Cbar_mono (Cb : ℕ → ℝ) : Monotone (Cbar Cb) := by
  intro a b hab
  refine max_le (le_max_left _ _) ((Finset.sup'_le _ _ fun j hj ↦ ?_).trans (le_max_right _ _))
  exact Finset.le_sup' Cb (Finset.mem_range.2
      ((Finset.mem_range.1 hj).trans_le (Nat.succ_le_succ hab)))

/-- Lemma 5.2(f), four entries into the time class with weight `1`. A function whose `b`-th
derivatives are at most `C_b Π^b S` with every `C_b ≤ C` lies in it with amplitude `C S`. The
reciprocal of a smooth nonvanishing `κ ≥ z²` whose derivatives are at most `C_b Π^b c` lies in it
with amplitude `kapRec (z²)⁻¹ c C̄ n`, when `C̄_b ≥ 1` dominates `C_j` for `j ≤ b`. A weight with
derivatives at most `η_b Π^b` for increasing `η` lies in it with amplitude `η_n`, and coefficients
under `CoeffBudget` lie in it with amplitude `Cbar c n · Π`. -/
@[expose] def ClassAlgebraStatement : Prop :=
  (∀ (D : Frame) (n : ℕ) (X : ℝ → ℝ) (C : ℕ → ℝ) (Cb S : ℝ),
      0 ≤ S → (∀ b : ℕ, b ≤ n → C b ≤ Cb) → ContDiffOn ℝ ∞ X D.cdom →
      (∀ b : ℕ, b ≤ n → ∀ t ∈ D.I, |iteratedDeriv b X t| ≤ C b * D.piL ^ b * S) →
        TMem D (fun _ ↦ 1) (Cb * S) n X) ∧
  (∀ (D : Frame) (n : ℕ) (κ : ℝ → ℝ) (C Cbar : ℕ → ℝ) (zlo ck : ℝ),
      0 < zlo → 0 ≤ ck → (∀ b : ℕ, b ≤ n → 1 ≤ Cbar b) → (∀ b j : ℕ, j ≤ b → b ≤ n → C j ≤ Cbar b) →
      ContDiffOn ℝ ∞ κ D.cdom → (∀ t ∈ D.cdom, κ t ≠ 0) → (∀ t ∈ D.I, zlo ^ 2 ≤ κ t) →
      (∀ b : ℕ, b ≤ n → ∀ t ∈ D.I, |iteratedDeriv b κ t| ≤ C b * D.piL ^ b * ck) →
        TMem D (fun _ ↦ 1) (kapRec (zlo ^ 2)⁻¹ ck Cbar n) n (fun t ↦ (κ t)⁻¹)) ∧
  (∀ (D : Frame) (n : ℕ) (w : ℝ → ℝ) (etaN : ℕ → ℝ),
      Monotone etaN → ContDiffOn ℝ ∞ w D.cdom →
      (∀ b : ℕ, b ≤ n → ∀ t ∈ D.I, |iteratedDeriv b w t| ≤ etaN b * D.piL ^ b) →
        TMem D (fun _ ↦ 1) (etaN n) n w) ∧
  (∀ (D : Frame) (n : ℕ) (ah bh : ℝ → ℝ) (c : ℕ → ℝ),
      CoeffBudget D ah bh c n →
        TMem D (fun _ ↦ 1) (Cbar c n * D.piL) n ah ∧ TMem D (fun _ ↦ 1) (Cbar c n * D.piL) n bh)

end Cascade

end AffineCore
