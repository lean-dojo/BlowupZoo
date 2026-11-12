/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Readout
public import AffineCore.Design.Statement.TwoScale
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
# The base fields and the fields of a layer from its levels

The base temperature `baseTheta` is the profile form `-(A₀/N₀) F(N₀ ⟨ê₀(t), x⟩) χ₀(x)`, turned by
the stirring direction `ê₀(t)`, plus the correction `(1 - η(t)) (θ_in - θ♯)`, which swaps the sine
of the datum for the profile `F` while the smooth step `η` climbs from `0` to `1`. The base stream
function is `ψ̇(t) H(x)`, with velocity `baseU` and vorticity `baseOmega`.

A layer is a finite sum of levels in the cascade variables. `thetaOfLevels` and `psiOfLevels` sum
the levels `0, …, J` with `J = 2 k_m + 8` and read the sum at the phase `N_m ⟨ζ_m(t), x⟩` and the
slow variable `M_m⁻¹(t) x`. `uOfLevels` and `omegaOfLevels` are the velocity and the vorticity of
that stream function.
-/

public section

noncomputable section
open Real Set InnerProductSpace Laplacian
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup TwoScale
open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)

namespace Fields

/-- The profile form of the base, `-(A₀/N₀) F(N₀ ⟨ê₀(t), x⟩) χ₀(x)`, turned by the stirring
direction `ê₀(t)`. -/
@[expose] def baseTheta0 (P : DesignParams) (S : SkeletonReadout) (t : ℝ) (x : R2) : ℝ :=
  -(P.A0 / P.N0) * P.F (P.N0 * inner ℝ (S.ehat 0 t) x) * P.chi0 x

/-- The unturned profile form `θ♯ = -(A₀/N₀) F(N₀ x₁) χ₀(x)`, which differs from the datum only in
the profile. -/
@[expose] def baseTheta0Sharp (P : DesignParams) (x : R2) : ℝ :=
  -(P.A0 / P.N0) * P.F (P.N0 * x 1) * P.chi0 x

/-- The base temperature: the profile form plus `(1 - η(t)) (θ_in - θ♯)`, which swaps the sine of
the datum for the profile `F` while `η` climbs from `0` to `1`. -/
@[expose] def baseTheta (P : DesignParams) (S : SkeletonReadout) (t : ℝ) (x : R2) : ℝ :=
  baseTheta0 P S t x + (1 - P.eta t) * (thetaIn P.A0 P.chi0 x - baseTheta0Sharp P x)

/-- The base stream function `ψ̇(t) H(x)`, a rigid rotation at rate `ψ̇` where `H = |x|² / 2`. -/
@[expose] def basePsi (P : DesignParams) (S : SkeletonReadout) (t : ℝ) (x : R2) : ℝ :=
  S.psidot t * P.H x

/-- The base velocity, the rotated gradient of the base stream function. -/
@[expose] def baseU (P : DesignParams) (S : SkeletonReadout) (t : ℝ) (x : R2) : R2 :=
  perpGrad (basePsi P S t) x

/-- The base vorticity, the Laplacian of the base stream function. -/
@[expose] def baseOmega (P : DesignParams) (S : SkeletonReadout) (t : ℝ) (x : R2) : ℝ :=
  Δ (basePsi P S t) x

/-- The sum of the levels `0, …, J`. -/
@[expose] def sumUpTo (J : ℕ) (V : ℕ → ℝ × ℝ × R2 → ℝ) : ℝ × ℝ × R2 → ℝ :=
  fun z ↦ ∑ n ∈ Finset.range (J + 1), V n z

/-- The temperature of layer `m` from its temperature levels: their sum up to `J = 2 k_m + 8`,
read at the phase `N_m ⟨ζ_m(t), x⟩` and the slow variable `M_m⁻¹(t) x`. -/
@[expose] def thetaOfLevels (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (V : ℕ → ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  natural (N P N1 m) (S.zeta m) (S.Minv m) (sumUpTo (J k m) V) (t, x)

/-- The stream function of layer `m` from its stream levels, summed and read in the same way. -/
@[expose] def psiOfLevels (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Psi : ℕ → ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  natural (N P N1 m) (S.zeta m) (S.Minv m) (sumUpTo (J k m) Psi) (t, x)

/-- The velocity of layer `m`, the rotated gradient of `psiOfLevels`. -/
@[expose] def uOfLevels (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Psi : ℕ → ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2) : R2 :=
  perpGrad (psiOfLevels P N1 k S m Psi t) x

/-- The vorticity of layer `m`, the Laplacian of `psiOfLevels`. -/
@[expose] def omegaOfLevels (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Psi : ℕ → ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  Δ (psiOfLevels P N1 k S m Psi t) x

end Fields

end AffineCore
