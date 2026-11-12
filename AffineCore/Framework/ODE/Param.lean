/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.ODE
public import AffineCore.Framework.ODE.Solution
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
# Continuous dependence on the kick strength

The stage field of the steer is affine in the kick strength `λ`: it has the form
`affineField v0 v1 λ = v0 + λ v1`. For such fields a Grönwall estimate bounds the distance of two
solutions by a multiple of `|λ - μ|` (`dist_le_of_param`), so the end point of the solution is
Lipschitz in the parameter (`lipschitzOnWith_param`).

`continuousOn_param_observable` composes with a continuous observable. This is how the landing
function `λ ↦ Ω_m(t_b; λ)` is shown continuous, which the least-root argument of the stage schema
needs (book chapter 18, "The stage schema").
-/

public section

noncomputable section

open Set Filter Topology Metric

namespace AffineCore
namespace ODE

/-- The field affine in a parameter: `v0 t z + l • v1 t z`. -/
@[expose]
def affineField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v0 v1 : ℝ → E → E) (l : ℝ) :
    ℝ → E → E := fun t z ↦ v0 t z + l • v1 t z

/-- If `v0 t` and `v1 t` are Lipschitz on `S` with constants `K0` and `K1`, then for `|l| ≤ Λ` the
affine field is Lipschitz on `S` with constant `K0 + Λ K1`. -/
theorem lipschitzOnWith_affineField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v0 v1 : ℝ → E → E} {S : Set E} {K0 K1 : NNReal} {t l Λ : ℝ}
    (h0 : LipschitzOnWith K0 (v0 t) S) (h1 : LipschitzOnWith K1 (v1 t) S) (hl : |l| ≤ Λ) :
    LipschitzOnWith (K0 + Real.toNNReal Λ * K1) (affineField v0 v1 l t) S := by
  have hΛ : 0 ≤ Λ := (abs_nonneg l).trans hl
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have e0 := h0.dist_le_mul x hx y hy
  have e1 := h1.dist_le_mul x hx y hy
  have hd : dist (affineField v0 v1 l t x) (affineField v0 v1 l t y) ≤
      dist (v0 t x) (v0 t y) + |l| * dist (v1 t x) (v1 t y) := by
    simp only [affineField, dist_eq_norm]
    have : v0 t x + l • v1 t x - (v0 t y + l • v1 t y) = (v0 t x - v0 t y) +
        l • (v1 t x - v1 t y) := by
      rw [smul_sub]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
  rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hΛ]
  calc dist (affineField v0 v1 l t x) (affineField v0 v1 l t y)
      ≤ dist (v0 t x) (v0 t y) + |l| * dist (v1 t x) (v1 t y) := hd
    _ ≤ K0 * dist x y + |l| * (K1 * dist x y) := by
        gcongr
    _ ≤ K0 * dist x y + Λ * (K1 * dist x y) := by
        gcongr
    _ = (K0 + Λ * K1) * dist x y := by ring

/-- Grönwall estimate in the parameter: two solutions of the affine field with parameters `l` and
`m`, from the same initial value and staying in `S` where the field is `K`-Lipschitz and `v1` is
bounded by `B`, are at distance at most `gronwallBound 0 K (B |l - m|) (t - a)`. -/
theorem dist_le_of_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v0 v1 : ℝ → E → E}
    {U : Set E} {S : Set E} {K : NNReal} {B : ℝ} {a b : ℝ} {l m : ℝ} {x y : ℝ → E}
    (hlip : ∀ t ∈ Ioo a b, LipschitzOnWith K (affineField v0 v1 l t) S)
    (hB : ∀ t ∈ Ioo a b, ∀ z ∈ S, ‖v1 t z‖ ≤ B)
    (hx : SolvesOn (affineField v0 v1 l) U a b x) (hy : SolvesOn (affineField v0 v1 m) U a b y)
    (hxS : ∀ t ∈ Ioo a b, x t ∈ S) (hyS : ∀ t ∈ Ioo a b, y t ∈ S) (h0 : x a = y a) :
    ∀ t ∈ Icc a b, dist (x t) (y t) ≤ gronwallBound 0 K (B * |l - m|) (t - a) := by
  have key := BoussinesqBlowup.Kit.dist_le_of_fields (v := affineField v0 v1 l)
      (w := affineField v0 v1 m)
    (s := fun _ ↦ S) (δ := B * |l - m|) hlip hx.cont hy.cont hx.derivAt hy.derivAt hxS hyS ?_
  · intro t ht
    have := key t ht
    rwa [h0, dist_self] at this
  · intro t ht
    have h1 : affineField v0 v1 l t (y t) - affineField v0 v1 m t (y t) = (l - m) • v1 t (y t) := by
      simp only [affineField, sub_smul]; abel
    rw [h1, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB t ht (y t) (hyS t ht)) (abs_nonneg _)

/-- The end point `l ↦ sol l b` of a family of solutions from one initial value is Lipschitz on the
parameter set, with constant `B (b - a) exp (K (b - a))`. -/
private theorem lipschitzOnWith_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v0 v1 : ℝ → E → E} {U : Set E} {S : Set E} {K : NNReal} {B : ℝ} {a b : ℝ} {P : Set ℝ}
    {sol : ℝ → ℝ → E} {x0 : E} (hab : a ≤ b) (hB0 : 0 ≤ B)
    (hlip : ∀ l ∈ P, ∀ t ∈ Ioo a b, LipschitzOnWith K (affineField v0 v1 l t) S)
    (hB : ∀ t ∈ Ioo a b, ∀ z ∈ S, ‖v1 t z‖ ≤ B)
    (hsol : ∀ l ∈ P, SolvesOn (affineField v0 v1 l) U a b (sol l) ∧ sol l a = x0 ∧
      ∀ t ∈ Ioo a b, sol l t ∈ S) :
    LipschitzOnWith (Real.toNNReal (B * (b - a) * Real.exp (K * (b - a)))) (fun l ↦ sol l b) P := by
  apply LipschitzOnWith.of_dist_le_mul
  intro l hl m hm
  obtain ⟨hx, hx0, hxS⟩ := hsol l hl
  obtain ⟨hy, hy0, hyS⟩ := hsol m hm
  have h1 := dist_le_of_param (hlip l hl) hB hx hy hxS hyS (hx0.trans hy0.symm) b ⟨hab, le_rfl⟩
  have h2 := PDE.Analysis.ODE.gronwallBound_le_add_mul_exp (δ := 0) (K := K)
      (ε := B * |l - m|) (x := b - a)
    K.coe_nonneg (mul_nonneg hB0 (abs_nonneg _))
  have hC : 0 ≤ B * (b - a) * Real.exp (K * (b - a)) :=
    mul_nonneg (mul_nonneg hB0 (by linarith)) (Real.exp_pos _).le
  rw [Real.coe_toNNReal _ hC, Real.dist_eq]
  calc dist (sol l b) (sol m b) ≤ gronwallBound 0 K (B * |l - m|) (b - a) := h1
    _ ≤ (0 + B * |l - m| * (b - a)) * Real.exp (K * (b - a)) := h2
    _ = B * (b - a) * Real.exp (K * (b - a)) * |l - m| := by ring

/-- The end point `l ↦ sol l b` is continuous on the parameter set, under the hypotheses of
`lipschitzOnWith_param`. -/
private theorem continuousOn_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v0 v1 : ℝ → E → E}
    {U : Set E} {S : Set E} {K : NNReal} {B : ℝ} {a b : ℝ} {P : Set ℝ} {sol : ℝ → ℝ → E} {x0 : E}
    (hab : a ≤ b) (hB0 : 0 ≤ B)
    (hlip : ∀ l ∈ P, ∀ t ∈ Ioo a b, LipschitzOnWith K (affineField v0 v1 l t) S)
    (hB : ∀ t ∈ Ioo a b, ∀ z ∈ S, ‖v1 t z‖ ≤ B)
    (hsol : ∀ l ∈ P, SolvesOn (affineField v0 v1 l) U a b (sol l) ∧ sol l a = x0 ∧
      ∀ t ∈ Ioo a b, sol l t ∈ S) :
    ContinuousOn (fun l ↦ sol l b) P :=
  (lipschitzOnWith_param hab hB0 hlip hB hsol).continuousOn

/-- For an observable `φ` continuous on `U`, the map `l ↦ φ (sol l b)` is continuous on the
parameter set. Applied to the vorticity of the new layer it makes the landing function continuous in
the kick strength. -/
theorem continuousOn_param_observable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v0 v1 : ℝ → E → E} {U : Set E} {S : Set E} {K : NNReal} {B : ℝ} {a b : ℝ} {P : Set ℝ}
    {sol : ℝ → ℝ → E} {x0 : E} {φ : E → ℝ}
    (hab : a ≤ b) (hB0 : 0 ≤ B)
    (hlip : ∀ l ∈ P, ∀ t ∈ Ioo a b, LipschitzOnWith K (affineField v0 v1 l t) S)
    (hB : ∀ t ∈ Ioo a b, ∀ z ∈ S, ‖v1 t z‖ ≤ B)
    (hsol : ∀ l ∈ P, SolvesOn (affineField v0 v1 l) U a b (sol l) ∧ sol l a = x0 ∧
      ∀ t ∈ Ioo a b, sol l t ∈ S)
    (hφ : ContinuousOn φ U) :
    ContinuousOn (fun l ↦ φ (sol l b)) P := by
  refine hφ.comp (continuousOn_param hab hB0 hlip hB hsol) ?_
  intro l hl
  exact (hsol l hl).1.mem b ⟨hab, le_rfl⟩

end ODE
end AffineCore
