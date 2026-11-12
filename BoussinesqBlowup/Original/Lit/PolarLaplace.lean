/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Hypotheses
import PDE.Elliptic.PotentialTheory.FundamentalSolution.Pole
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Polar directions and the Newtonian pairing

Defines the unit vectors `dir θ` and `dirPerp θ` of polar coordinates and proves
`newton_pairing`, the identity `∫ G(y) Δψ(x - y) dy = ψ x` for a compactly supported `C^2`
function `ψ`, where `G = (2π)⁻¹ log |z|` is the planar Newtonian kernel `Gfun`. The identity
comes from LeanPDE's `PotentialTheory.integral_fundamentalSolution_sub_mul_laplacian` after a
change of variables and a change of sign.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, [doi:10.1090/gsm/019](https://doi.org/10.1090/gsm/019).
  Section 2.2, Laplace's Equation.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup.Lit

/-- The unit vector `(cos θ, sin θ)`. -/
@[expose] def dir (θ : ℝ) : R2 := Real.cos θ • e 0 + Real.sin θ • e 1

/-- The unit vector `(-sin θ, cos θ)`, a quarter turn of `dir θ`. -/
def dirPerp (θ : ℝ) : R2 := (-Real.sin θ) • e 0 + Real.cos θ • e 1

/-- The coordinates of `dir θ` and `dirPerp θ`. -/
theorem dir_apply (θ : ℝ) :
    dir θ 0 = Real.cos θ ∧ dir θ 1 = Real.sin θ ∧ dirPerp θ 0 = -Real.sin θ ∧
    dirPerp θ 1 = Real.cos θ := by
  simp [dir, dirPerp, e]

/-- `dir θ` is a unit vector. -/
theorem norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := by
  have h := dir_apply θ
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h.1, h.2.1]
  simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]

/-- `dir` and `dirPerp` are `2π`-periodic. -/
theorem dir_periodic : Function.Periodic dir (2 * π) ∧ Function.Periodic dirPerp (2 * π) := by
  exact ⟨fun θ ↦ by simp [dir, Real.cos_add_two_pi, Real.sin_add_two_pi],
    fun θ ↦ by simp [dirPerp, Real.cos_add_two_pi, Real.sin_add_two_pi]⟩

/-- The Laplacian of a `C^2` planar function is continuous. -/
theorem continuous_laplacian (ψ : R2 → ℝ) (hψ : ContDiff ℝ 2 ψ) : Continuous (Δ ψ) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ R2) ℝ _).continuous.comp
    (hψ.continuous_iteratedFDeriv le_rfl)

/-- The Laplacian of a compactly supported planar function is compactly supported. -/
theorem hasCompactSupport_laplacian (ψ : R2 → ℝ) (hψc : HasCompactSupport ψ) :
    HasCompactSupport (Δ ψ) := by
  apply (hψc.iteratedFDeriv (𝕜 := ℝ) 2).mono
  intro p hp
  rw [Function.mem_support] at hp ⊢
  contrapose! hp
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [hp]

/-- The Newtonian pairing: `∫ Gfun y · Δψ (x - y) dy = ψ x` for every compactly supported `C^2`
function `ψ` and every point `x`. -/
theorem newton_pairing (ψ : R2 → ℝ) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (x : R2) :
    ∫ y, Gfun y * Δ ψ (x - y) = ψ x := by
  have h := integral_sub_left_eq_self (fun t ↦ Gfun t * Δ ψ (x - t)) (volume : Measure R2) x
  simp only [sub_sub_cancel] at h
  rw [← h, ← neg_neg (ψ x), ← PotentialTheory.integral_fundamentalSolution_sub_mul_laplacian
      le_rfl hψ hψc x,
    ← integral_neg]
  congr 1
  funext y
  rw [hψ.contDiffAt.coordinate_laplacian_eq_laplacian,
      PotentialTheory.fundamentalSolution_two, Gfun,
    norm_sub_rev]
  ring

end BoussinesqBlowup.Lit
