/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Main
public import AffineCore.Design.Statement.CascadeOperators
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
# The level operators of a layer

A layer is expanded in levels `n = 0, 1, …`, each a pair `(V_n, W_n)` of functions of `(t, s, a)`,
a temperature part and a vorticity part, with the stream level `Ψ_n = (N σ)⁻¹ κ⁻¹ ∂_s⁻¹ W_n`.
`LayerCoeffs` holds the time coefficients of the layer. The level `q` vorticity `Zq` and its
rescaled lower part `calZ` come from the two-scale Laplacian, and the sources `Stheta` and `Somega`
collect what the lower levels feed into level `n` of the temperature and the vorticity equation.
Level zero is planted, and `SthetaRamp` and `SomegaRamp` are its residuals.

The forcings `fTheta` and `fOmega` are minus the mean free parts of the sources, the vorticity
source integrated once in the phase. They drive the level equations
`y' = [[0, â], [b̂, 0]] y + f` for `y = (V_n, W_n)` (`SolvesForced`).
-/

public section

noncomputable section
open Real Set MeasureTheory
open scoped ContDiff Topology

namespace AffineCore

open BoussinesqBlowup
open AffineCore.CascadeClasses

namespace Cascade

/-- The time coefficients of one layer in the cascade variables: the frequency, the rate scale,
the unit vector `p`, the squared covector length `κ = |ζ|²` and its reciprocal, the metric
`C = M⁻¹ M⁻ᵀ` applied to `p` and its entries, the background gradient and the horizontal unit
vector in slow coordinates, and the coefficients `c₁ = ⟨ζ^⊥, G⟩` and `c₂ = ζ₀`. `LevelDataOK` ties
them to the geometry of the layer. -/
structure LayerCoeffs where

  /-- The frequency `N`. -/
  N : ℝ

  /-- The rate scale `σ`. -/
  sigma : ℝ

  /-- The unit vector `p` of the covector `ζ = M⁻ᵀ p`. -/
  p : R2

  /-- The squared covector length `κ = |ζ|²`. -/
  kap : ℝ → ℝ

  /-- The reciprocal `κ⁻¹`. -/
  kinv : ℝ → ℝ

  /-- The components of `C p`, the metric `C = M⁻¹ M⁻ᵀ` applied to `p`. -/
  cp : Fin 2 → ℝ → ℝ

  /-- The entries `C_kl` of the metric. -/
  Cm : Fin 2 → Fin 2 → ℝ → ℝ

  /-- The components of the background gradient in slow coordinates, `G̃ = Mᵀ G`. -/
  Gt : Fin 2 → ℝ → ℝ

  /-- The components of `M⁻¹ e₀`, the horizontal unit vector in slow coordinates. -/
  e1t : Fin 2 → ℝ → ℝ

  /-- The coefficient `c₁ = ⟨ζ^⊥, G⟩` of the temperature equation. -/
  c1 : ℝ → ℝ

  /-- The coefficient `c₂ = ζ₀` of the vorticity equation. -/
  c2 : ℝ → ℝ

/-- A level of a layer as functions of `(t, s, a)`: its temperature part `V` and its vorticity
part `W`, whose phase derivative `(N/σ) ∂_s W` is the leading part of the level's vorticity. -/
abbrev LevelPair := (P3 → ℝ) × (P3 → ℝ)

/-- The temperature parts `V_n` of a family of levels. -/
@[expose] def lvV (Y : ℕ → LevelPair) : ℕ → P3 → ℝ := fun n ↦ (Y n).1

/-- The vorticity parts `W_n` of a family of levels. -/
@[expose] def lvW (Y : ℕ → LevelPair) : ℕ → P3 → ℝ := fun n ↦ (Y n).2

/-- The family with every level from `n` on replaced by zero. -/
@[expose] def truncLv (Y : ℕ → LevelPair) (n : ℕ) : ℕ → LevelPair :=
  fun j ↦ if j < n then Y j else (fun _ ↦ 0, fun _ ↦ 0)

/-- The sum `V_0 + … + V_J`. -/
@[expose] def levelSum (V : ℕ → P3 → ℝ) (J : ℕ) : P3 → ℝ :=
  fun z ↦ ∑ n ∈ Finset.range (J + 1), V n z

/-- The stream function `(N σ)⁻¹ κ⁻¹ sAnti X` of a vorticity part `X`. For `X` smooth and
periodic in the phase and `kinv = kap⁻¹`, the fast part `N² κ ∂_s² Ψ` of its Laplacian is
`(N/σ) ∂_s X`. -/
@[expose] def Psi (L : LayerCoeffs) (X : P3 → ℝ) : P3 → ℝ :=
  fun y ↦ (L.N * L.sigma)⁻¹ * (L.kinv y.1 * sAnti X y)

/-- The stream level `Ψ_i`, the stream function of `W_i`. -/
@[expose] def PsiLv (L : LayerCoeffs) (Y : ℕ → LevelPair) (i : ℕ) : P3 → ℝ := Psi L (lvW Y i)

/-- The part of the level `q` vorticity that the lower stream levels contribute,
`N D1 Ψ_{q-1} + ΔM Ψ_{q-2}`, from the mixed and the slow part of the Laplacian. -/
@[expose] def Zflat (L : LayerCoeffs) (Y : ℕ → LevelPair) : ℕ → P3 → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun x ↦ L.N * D1 L.cp (PsiLv L Y 0) x
  | q + 2 => fun x ↦ L.N * D1 L.cp (PsiLv L Y (q + 1)) x + DeltaM L.Cm (PsiLv L Y q) x

/-- The vorticity of level `q`, the fast part `N² κ ∂_s² Ψ_q` of the Laplacian plus `Zflat`. -/
@[expose] def Zq (L : LayerCoeffs) (Y : ℕ → LevelPair) (q : ℕ) : P3 → ℝ :=
  fun x ↦ L.N ^ 2 * L.kap x.1 * dd Ltr.s.vec (dd Ltr.s.vec (PsiLv L Y q)) x + Zflat L Y q x

/-- `(2/N) κ⁻¹ ⟨C p, ∇_a W_{q-1}⟩`, the mixed term of `calZ` written with the vorticity part. -/
@[expose] def termZ1 (L : LayerCoeffs) (Y : ℕ → LevelPair) (q : ℕ) : P3 → ℝ :=
  fun x ↦ (2 / L.N) * (L.kinv x.1 * (L.cp 0 x.1 * dd (Ltr.a 0).vec (lvW Y (q - 1)) x
    + L.cp 1 x.1 * dd (Ltr.a 1).vec (lvW Y (q - 1)) x))

/-- `(σ/N) ΔM Ψ_{q-2}`, the slow Laplacian term of `calZ`, zero for `q < 2`. -/
@[expose] def termZ2 (L : LayerCoeffs) (Y : ℕ → LevelPair) : ℕ → P3 → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun _ ↦ 0
  | q + 2 => fun x ↦ L.sigma / L.N * DeltaM L.Cm (PsiLv L Y q) x

/-- The rescaled lower vorticity `termZ1 + termZ2`, which is `(σ/N) Zflat` on the frame interval
(`LevelExpansionStatement`). -/
@[expose] def calZ (L : LayerCoeffs) (Y : ℕ → LevelPair) (q : ℕ) : P3 → ℝ :=
  fun x ↦ termZ1 L Y q x + termZ2 L Y q x

/-- `∇_a^⊥ Ψ_{n-1} · G̃`, the slow transport of the background temperature by level `n - 1`. -/
@[expose] def termT1 (L : LayerCoeffs) (Y : ℕ → LevelPair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ -(dd (Ltr.a 1).vec (PsiLv L Y (n - 1)) x) * L.Gt 0 x.1
    + dd (Ltr.a 0).vec (PsiLv L Y (n - 1)) x * L.Gt 1 x.1

/-- `N ∑_{i<n} Js(Ψ_i, V_{n-1-i})`, the fast-slow transport of the temperature levels. -/
@[expose] def termT2 (L : LayerCoeffs) (Y : ℕ → LevelPair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ L.N * ∑ i ∈ Finset.range n, Js L.p (PsiLv L Y i) (lvV Y (n - 1 - i)) x

/-- `∑_{i<n-1} brA(Ψ_i, V_{n-2-i})`, the slow transport of the temperature levels. -/
@[expose] def termT3 (L : LayerCoeffs) (Y : ℕ → LevelPair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ ∑ i ∈ Finset.range (n - 1), brA (PsiLv L Y i) (lvV Y (n - 2 - i)) x

/-- The source of level `n` in the temperature equation: the background term `termT1` plus the
transport terms `termT2` and `termT3` of the lower levels. -/
@[expose] def Stheta (L : LayerCoeffs) (Y : ℕ → LevelPair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ termT1 L Y n x + termT2 L Y n x + termT3 L Y n x

/-- `∂_t (N D1 Ψ_{n-1})`, the time derivative of the mixed vorticity term. -/
@[expose] def termU1 (L : LayerCoeffs) (Y : ℕ → LevelPair) (n : ℕ) : P3 → ℝ :=
  dd Ltr.t.vec (fun x ↦ L.N * D1 L.cp (PsiLv L Y (n - 1)) x)

/-- `∂_t ΔM Ψ_{n-2}`, the time derivative of the slow vorticity term, zero for `n < 2`. -/
@[expose] def termU2 (L : LayerCoeffs) (Y : ℕ → LevelPair) : ℕ → P3 → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun _ ↦ 0
  | n + 2 => dd Ltr.t.vec (DeltaM L.Cm (PsiLv L Y n))

/-- `-⟨M⁻¹ e₀, ∇_a V_{n-1}⟩`, the slow part of the buoyancy term `∂_{x₀} θ`. -/
@[expose] def termU3 (L : LayerCoeffs) (Y : ℕ → LevelPair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ -(L.e1t 0 x.1 * dd (Ltr.a 0).vec (lvV Y (n - 1)) x
    + L.e1t 1 x.1 * dd (Ltr.a 1).vec (lvV Y (n - 1)) x)

/-- `N ∑_{i<n} Js(Ψ_i, Z_{n-1-i})`, the fast-slow transport of vorticity. -/
@[expose] def termU4 (L : LayerCoeffs) (Y : ℕ → LevelPair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ L.N * ∑ i ∈ Finset.range n, Js L.p (PsiLv L Y i) (Zq L Y (n - 1 - i)) x

/-- `∑_{i<n-1} brA(Ψ_i, Z_{n-2-i})`, the slow transport of vorticity. -/
@[expose] def termU5 (L : LayerCoeffs) (Y : ℕ → LevelPair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ ∑ i ∈ Finset.range (n - 1), brA (PsiLv L Y i) (Zq L Y (n - 2 - i)) x

/-- The source of level `n` in the vorticity equation, the sum of `termU1` to `termU5`. -/
@[expose] def Somega (L : LayerCoeffs) (Y : ℕ → LevelPair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ termU1 L Y n x + termU2 L Y n x + termU3 L Y n x + termU4 L Y n x + termU5 L Y n x

/-- The rescaled vorticity source `(σ/N) Somega`. -/
@[expose] def Stomega (L : LayerCoeffs) (Y : ℕ → LevelPair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ L.sigma / L.N * Somega L Y n x

/-- The residual of level zero in the temperature equation, `∂_t V_0 + N c₁ ∂_s Ψ_0`. -/
@[expose] def SthetaRamp (L : LayerCoeffs) (Y : ℕ → LevelPair) : P3 → ℝ :=
  fun x ↦ dd Ltr.t.vec (lvV Y 0) x + L.N * L.c1 x.1 * dd Ltr.s.vec (PsiLv L Y 0) x

/-- The residual of level zero in the vorticity equation,
`∂_t (N² κ ∂_s² Ψ_0) - N c₂ ∂_s V_0`. -/
@[expose] def SomegaRamp (L : LayerCoeffs) (Y : ℕ → LevelPair) : P3 → ℝ :=
  fun x ↦ dd Ltr.t.vec (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (PsiLv L Y 0)) y) x
    - L.N * L.c2 x.1 * dd Ltr.s.vec (lvV Y 0) x

/-- The temperature forcing of level `n`, minus the mean free part of `Stheta n`. -/
@[expose] def fTheta (L : LayerCoeffs) (Y : ℕ → LevelPair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ -(Pne (Stheta L Y n) x)

/-- The vorticity forcing of level `n`, minus the phase antiderivative `sAnti` of the mean free
part of `Stomega n`. -/
@[expose] def fOmega (L : LayerCoeffs) (Y : ℕ → LevelPair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ -(sAnti (Pne (Stomega L Y n)) x)

/-- The forcing `(fTheta, fOmega)` of level `n` as a plane vector. -/
@[expose] def fPair (L : LayerCoeffs) (Y : ℕ → LevelPair) (n : ℕ) : P3 → R2 :=
  fun x ↦ fTheta L Y n x • e 0 + fOmega L Y n x • e 1

/-- Level `n` as the plane vector `(V_n, W_n)`. -/
@[expose]
def yPair (Y : ℕ → LevelPair) (n : ℕ) : P3 → R2 := fun x ↦ lvV Y n x • e 0 + lvW Y n x • e 1

end Cascade

end AffineCore
