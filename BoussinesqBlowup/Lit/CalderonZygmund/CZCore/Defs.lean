/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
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
# Definitions of the Calderón-Zygmund layer

The vocabulary of the small Calderón-Zygmund theory in `BoussinesqBlowup.Lit.CalderonZygmund`, in
every dimension `n`. Functions are complex valued on `En n = ℝ^n`. `kop K f` is the convolution
`K * f`, `truncate` keeps a kernel on the shell `ε < |z| < R`, `kadj` is the adjoint kernel, and
`L2Bound` and `LpBound` say that convolution with a kernel is bounded on bounded compactly supported
functions (`BoundedCompactSupport`). `HormanderKernel` is Hörmander's condition, `homKer Ω` is the
homogeneous kernel `Ω (z / |z|) |z|^(-n)`, `AngularPart` the conditions on `Ω` (bounded and `C^1`
near the unit sphere, with mean zero), and `dcube` the dyadic cubes.
-/

public section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Convolution

noncomputable section

namespace BoussinesqBlowup.Lit.CalderonZygmund

/-- Euclidean space `ℝ^n`. -/
abbrev En (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- A bounded compactly supported measurable function, the class on which the operator bounds are
stated. -/
structure BoundedCompactSupport (f : En n → ℂ) : Prop where
  /-- The function is a.e. strongly measurable. -/
  aesm : AEStronglyMeasurable f volume
  /-- The function is bounded. -/
  bdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M
  /-- The function has compact support. -/
  cpt : HasCompactSupport f

/-- The convolution operator of a kernel `K`, `f ↦ K * f`. -/
@[expose] def kop (K : En n → ℂ) (f : En n → ℂ) : En n → ℂ :=
  K ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure (En n))] f

/-- `kop K f x = ∫ K z f (x - z) dz`. -/
theorem kop_apply (K f : En n → ℂ) (x : En n) :
    kop K f x = ∫ z, K z * f (x - z) := by rfl

/-- The truncation of a kernel to the shell `ε < |z| < R`. -/
@[expose] def truncate (K : En n → ℂ) (ε R : ℝ) (z : En n) : ℂ :=
  if ε < ‖z‖ ∧ ‖z‖ < R then K z else 0

/-- The adjoint kernel `z ↦ conj (K (-z))`. -/
@[expose] def kadj (K : En n → ℂ) (z : En n) : ℂ := starRingEnd ℂ (K (-z))

/-- Hörmander's condition with constant `A`: `∫_{|x| > 2|y|} |K (x - y) - K x| dx ≤ A` for every
`y ≠ 0`, for a measurable locally integrable kernel. -/
structure HormanderKernel (A : ℝ) (K : En n → ℂ) : Prop where
  /-- The kernel is a.e. strongly measurable. -/
  meas : AEStronglyMeasurable K volume
  /-- The kernel is locally integrable. -/
  locInt : LocallyIntegrable K volume
  /-- The Hörmander integral is at most `A` for every `y ≠ 0`. -/
  hormander : ∀ y : En n, y ≠ 0 →
    ∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖}, ‖K (x - y) - K x‖ₑ ≤ ENNReal.ofReal A

/-- Convolution with `K` is bounded on `L^2` with constant `B`, tested on bounded compactly
supported functions. -/
@[expose] def L2Bound (B : ℝ) (K : En n → ℂ) : Prop :=
  ∀ f : En n → ℂ, BoundedCompactSupport f →
    eLpNorm (kop K f) 2 volume ≤ ENNReal.ofReal B * eLpNorm f 2 volume

/-- Convolution with `K` is bounded on `L^p` with constant `C`, tested on bounded compactly
supported functions. -/
@[expose] def LpBound (p : ℝ≥0∞) (C : ℝ) (K : En n → ℂ) : Prop :=
  ∀ f : En n → ℂ, BoundedCompactSupport f →
    eLpNorm (kop K f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume

/-- The homogeneous kernel `Ω (z / |z|) |z|^(-n)` of degree `-n`, set to zero at the origin. -/
@[expose] def homKer (Ω : En n → ℂ) (z : En n) : ℂ :=
  if z = 0 then 0 else Ω (‖z‖⁻¹ • z) * ((‖z‖ ^ n)⁻¹ : ℝ)

/-- The conditions on an angular part `Ω` with constant `L`: `C^1` near the unit sphere, `Ω` and its
derivative bounded by `L` on the sphere, and `homKer Ω` of mean zero on the shell `1 < |z| < 2`. -/
structure AngularPart (L : ℝ) (Ω : En n → ℂ) : Prop where
  /-- `Ω` is `C^1` on the shell `1/2 < |z| < 2`. -/
  smooth : ContDiffOn ℝ 1 Ω {z : En n | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}
  /-- `Ω` is bounded by `L` on the unit sphere. -/
  bound : ∀ z : En n, ‖z‖ = 1 → ‖Ω z‖ ≤ L
  /-- The derivative of `Ω` is bounded by `L` on the unit sphere. -/
  dbound : ∀ z : En n, ‖z‖ = 1 → ‖fderiv ℝ Ω z‖ ≤ L
  /-- The homogeneous kernel has mean zero on the shell `1 < |z| < 2`. -/
  meanZero : ∫ z in {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2}, homKer Ω z = 0

/-- The dyadic cube of generation `k` with corner `m 2^(-k)`: the product of the intervals
`[m i 2^(-k), (m i + 1) 2^(-k))`. -/
@[expose] def dcube (k : ℤ) (m : Fin n → ℤ) : Set (En n) :=
  {x : En n | ∀ i : Fin n, (m i : ℝ) * (2 : ℝ) ^ (-k) ≤ x i ∧
    x i < ((m i : ℝ) + 1) * (2 : ℝ) ^ (-k)}

end BoussinesqBlowup.Lit.CalderonZygmund
