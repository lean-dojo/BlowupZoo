/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.StageState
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
# Readings of the stage state

The quantities that the stage equations read off a stage state, given the planting data
`Planting` of its layers. Layer `i` has covector `ζ_i = M_i⁻ᵀ p_i` (`Readings.zeta`), unit
direction `ê_i` and time ramp `ρ_i = η(Γ_i (t - t_in,i))`. On the core the base and the layers
numbered below `j` give the temperature gradient `Readings.Gbelow` and the velocity gradient
`Readings.Dbelow`, and layer `i` reads them at `j = i + 1`. From these come the coefficients
`acoef` and `bcoef` of the amplitude laws `Θ' = a Ω`, `Ω' = b Θ`, the slope `ustar = √(b / a)` of
the growing mode, and the stirring rates `feedbackIdx` that freeze the horizontal part of a
covector.
-/

public section

noncomputable section

open Set Finset
open BoussinesqBlowup

namespace AffineCore

/-- The data fixed when the `m` layers of a stage were planted, and the amplitude of the base. -/
structure Planting (m : ℕ) where
  /-- The planted unit vector `p_i` of each layer, with covector `ζ_i = M_i⁻ᵀ p_i`. -/
  p : Fin m → R2
  /-- The frequency `N_i` of each layer. -/
  Nlay : Fin m → ℝ
  /-- The planting time of each layer. -/
  tin : Fin m → ℝ
  /-- The growth rate `Γ_i` of each layer, which also sets the speed of its time ramp. -/
  Gam : Fin m → ℝ
  /-- The amplitude `A₀` of the base temperature gradient. -/
  A0 : ℝ

namespace Planting

/-- Appends the planting data of a new layer, with planted vector `p`, frequency `N`, planting time
`tin` and rate `Gam`, keeping those of the older layers. -/
@[expose] def plant {m : ℕ} (P : Planting m) (p : R2) (N tin Gam : ℝ) : Planting (m + 1) where
  p := Fin.snoc P.p p
  Nlay := Fin.snoc P.Nlay N
  tin := Fin.snoc P.tin tin
  Gam := Fin.snoc P.Gam Gam
  A0 := P.A0

end Planting

namespace Readings

/-- The stirring direction `ê₀ = (-sin ψ, cos ψ)`, the vertical `e₁` turned counterclockwise by the
angle `ψ`. The base temperature on the core is `-A₀ ⟨ê₀, x⟩`. -/
@[expose] def baseDir {m : ℕ} (x : StageState m) : R2 := Mat2.rot x.psi (e 1)

/-- The stirring direction is `unitAt (-ψ)`. -/
theorem baseDir_eq {m : ℕ} (x : StageState m) : baseDir x = Mat2.unitAt (-x.psi) := by
  obtain ⟨h0, h1⟩ := Mat2.rot_e1_coord x.psi
  apply Mat2.ext_coord
  · rw [baseDir, h0, (Mat2.unitAt_coord _).1, Real.sin_neg]
  · rw [baseDir, h1, (Mat2.unitAt_coord _).2, Real.cos_neg]

/-- The covector `ζ_i = M_i⁻ᵀ p_i` of layer `i`. -/
@[expose] def zeta {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) : R2 :=
  Mat2.cotrans (x.M i) (P.p i)

/-- The log length `log ‖ζ_i‖` of the covector of layer `i`. -/
@[expose]
def rho {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) : ℝ := Real.log ‖zeta P x i‖

/-- The unit direction `ê_i = ζ_i / ‖ζ_i‖` of layer `i`. -/
@[expose]
def ehat {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) : R2 := Mat2.unitVec (zeta P x i)

/-- The time ramp `ρ_i(t) = η(Γ_i (t - t_in,i))` of layer `i`, with `η` the smooth step. -/
@[expose] def ramp {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (i : Fin m) : ℝ :=
  eta (P.Gam i * (t - P.tin i))

/-- The growing amplitude `-Θ_i` of layer `i`. -/
@[expose] def Pamp {m : ℕ} (x : StageState m) (i : Fin m) : ℝ := -(x.Theta i)

/-- The gradient amplitude `N_i ‖ζ_i‖ (-Θ_i)` of layer `i`, the size of its temperature gradient on
the core without the ramp factor. -/
@[expose] def Aamp {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) : ℝ :=
  P.Nlay i * ‖zeta P x i‖ * Pamp x i

/-- The ratio `Ω_i / Θ_i` of the two amplitudes of layer `i`. -/
@[expose] def slope {m : ℕ} (x : StageState m) (i : Fin m) : ℝ := x.Omega i / x.Theta i

/-- The temperature gradient on the core of the base and of the layers numbered below `j`,
`-A₀ ê₀ + ∑_{i + 1 < j} ρ_i Θ_i N_i ζ_i`. -/
@[expose]
def Gbelow {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (j : ℕ) : R2 :=
  -(P.A0 • baseDir x) +
    ∑ i : Fin m, if i.val + 1 < j then (ramp eta P t i * x.Theta i * P.Nlay i) • zeta P x i else 0

/-- The velocity gradient on the core of the base rotation at rate `psidot` and of the layers
numbered below `j`, `ψ' R + ∑_{i + 1 < j} ρ_i Ω_i ê_i^⊥ ⊗ ê_i`. Each layer adds a shear whose
vorticity is `ρ_i Ω_i`. -/
@[expose] def Dbelow {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (psidot : ℝ)
    (j : ℕ) : Mat2 :=
  psidot • Mat2.rotGen +
    ∑ i : Fin m, if i.val + 1 < j then
      (ramp eta P t i * x.Omega i) • Mat2.outer (Mat2.perp (ehat P x i)) (ehat P x i) else 0

/-- The coefficient `a = -⟨ζ_i^⊥, G⟩ / (N_i ‖ζ_i‖²)` in the law `Θ_i' = a Ω_i`, with `G` the
gradient below layer `i`. -/
@[expose]
def acoef {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (i : Fin m) : ℝ :=
  -(inner ℝ (Mat2.perp (zeta P x i)) (Gbelow eta P t x (i.val + 1))) / (P.Nlay i * ‖zeta P x i‖ ^ 2)

/-- The coefficient `b = N_i (ζ_i)₀` in the law `Ω_i' = b Θ_i`. -/
@[expose]
def bcoef {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) : ℝ := P.Nlay i * (zeta P x i) 0

/-- The slope `u* = √(b / a)` of the growing mode `Ω = u* Θ` of the pair `Θ' = a Ω`, `Ω' = b Θ`,
along which it grows at rate `√(a b)`. -/
@[expose]
def ustar {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (i : Fin m) : ℝ :=
  Real.sqrt (bcoef P x i / acoef eta P t x i)

/-- The stirring rate that freezes the horizontal component of `ζ_i`: minus the shear feedback
`∑_{k < i} ρ_k Ω_k (ê_k)₀ ⟨ê_k^⊥, ζ_i⟩` of the older layers, divided by `(ζ_i)₁`. Along the stage
field, where `(ζ_i)₁ ≠ 0`, `(ζ_i)₀' = (ζ_i)₁ (feedbackIdx i - ψ')`. -/
@[expose]
def feedbackIdx {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (i : Fin m) : ℝ :=
  -(∑ k : Fin m, if k < i then
      ramp eta P t k * x.Omega k * (ehat P x k) 0 * inner ℝ (Mat2.perp (ehat P x k))
          (zeta P x i) else 0) /
    (zeta P x i) 1

/-- The freezing rate `feedbackIdx` of the layer numbered `j` (layer `j - 1`), and `0` when there
is no such layer. -/
@[expose]
def feedback {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (j : ℕ) : ℝ :=
  if h : 0 < j ∧ j ≤ m then feedbackIdx eta P t x ⟨j - 1, by omega⟩ else 0

/-- There is no layer numbered `0`, so its freezing rate is `0`. -/
theorem feedback_zero {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) :
    feedback eta P t x 0 = 0 := by rfl

/-- The turning rate `∑_{k < i} ρ_k Ω_k ⟨ê_k^⊥, ê_i⟩²` of the direction of layer `i` caused by the
shears of the older layers. Along the stage field, where `(ζ_i)₁ > 0`, the tilt `arcsin (ê_i)₀`
has rate `-ψ' - SigmaIdx i`. -/
@[expose]
def SigmaIdx {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (i : Fin m) : ℝ :=
  ∑ k : Fin m, if k < i then
    ramp eta P t k * x.Omega k * (inner ℝ (Mat2.perp (ehat P x k)) (ehat P x i)) ^ 2 else 0

end Readings

end AffineCore
