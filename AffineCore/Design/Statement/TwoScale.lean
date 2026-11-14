/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Hypotheses
public import AffineCore.Design.Statement.Schedule
public import AffineCore.Design.Statement.Windows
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
# Two scales and nested cores

The two-scale description of a layer. A profile `Φ(t, s, a)` of time, phase and envelope variable is
evaluated at the natural variables `s = N ⟨ζ, x⟩` and `a = M⁻¹ x` by `natural`, with the covector
`ζ = M^{-T} p` from `covec`; `natural`, the derivative `dd` and the brackets `Js` and `brA` are
those of `AffineCore.Design.Statement.CascadeOperators`. The operators `brN`, `DeltaNMAt`, `XiAt`
and `X0At` are the Poisson bracket, the Laplacian, the partial derivatives and the time derivative
in these variables, and the parts `lem_2_3_*` of Lemma 2.3 say that they compute the corresponding
operators of the composed fields on the plane. `LevelZeroShearStatement` shows that the level zero
terms `V0` and `Psi0` of a layer are exactly linear and an exact shear on the flat core intersected
with the cell.

The sets `tube`, `flatCore` and `cell` describe where a layer is simple. Under `NestingData` the
nesting lemma, Lemma 2.5 in the parts `NestingTubeBallStatement` to `NestingBaseCellStatement`, puts
the tube of layer `m` in a ball of radius `K_m ℓ_m ≤ 1/4` inside the strip of the base, and every
later core inside the flat core and the cell of every earlier layer.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace Laplacian
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace TwoScale

open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)

/-- The planar cross product `ξ₀ ξ'₁ - ξ₁ ξ'₀`, which equals `⟨ξ^⊥, ξ'⟩`. -/
@[expose] def wedge (ξ ξ' : R2) : ℝ := ξ 0 * ξ' 1 - ξ 1 * ξ' 0

/-- The covector `Minvᵀ p`, which is `ζ = M^{-T} p` when `Minv = M⁻¹`. -/
@[expose] def covec (Minv : Mat2) (p : R2) : R2 := Mat2.transpose Minv p

/-- `Minv` is a two-sided inverse of `M`. -/
@[expose] def IsTwoSidedInv (M Minv : Mat2) : Prop := Minv ∘L M = 1 ∧ M ∘L Minv = 1

/-- The time derivative `∂_t Φ` of a two-scale profile. -/
@[expose] def dT (Φ : ℝ × ℝ × R2 → ℝ) : ℝ × ℝ × R2 → ℝ := dd CascadeClasses.Ltr.t.vec Φ

/-- The phase derivative `∂_s Φ` of a two-scale profile. -/
@[expose] def dS (Φ : ℝ × ℝ × R2 → ℝ) : ℝ × ℝ × R2 → ℝ := dd CascadeClasses.Ltr.s.vec Φ

/-- The derivative `∂_{a_k} Φ` in the `k`-th envelope variable. -/
@[expose] def dA (k : Fin 2) (Φ : ℝ × ℝ × R2 → ℝ) : ℝ × ℝ × R2 → ℝ := dd (dirA (e k)) Φ

/-- The derivative along the phase letter is `dS`. -/
theorem dd_s_eq_dS (Φ : ℝ × ℝ × R2 → ℝ) (z : ℝ × ℝ × R2) :
    dd CascadeClasses.Ltr.s.vec Φ z = dS Φ z := by rfl

/-- The derivative along the slow letter `a k` is `dA k`. -/
theorem dd_a_eq_dA (k : Fin 2) (Φ : ℝ × ℝ × R2 → ℝ) (z : ℝ × ℝ × R2) :
    dd (CascadeClasses.Ltr.a k).vec Φ z = dA k Φ z := by rfl

/-- The metric `C = Minv Minvᵀ` of the envelope variables. -/
@[expose] def metricC (Minv : Mat2) : Mat2 := Minv ∘L Mat2.transpose Minv

/-- The squared length `‖Minvᵀ p‖²` of the covector. -/
@[expose] def kappaOf (Minv : Mat2) (p : R2) : ℝ := ‖covec Minv p‖ ^ 2

/-- The image `Minv e_i` of the `i`-th basis vector. -/
@[expose] def eTilde (Minv : Mat2) (i : Fin 2) : R2 := Minv (e i)

/-- The pulled back gradient `Mᵀ G`. -/
@[expose] def gTilde (M : Mat2) (G : R2) : R2 := Mat2.transpose M G

/-- The Poisson bracket in natural variables, `N` times the mixed bracket plus the envelope bracket.
By `BracketLiftStatement` it computes `∇^⊥ψ · ∇φ` for the composed fields. -/
@[expose] def brN (N : ℝ) (p : R2) (Ψ Φ : ℝ × ℝ × R2 → ℝ) : ℝ × ℝ × R2 → ℝ :=
  fun z ↦ N * Js p Ψ Φ z + brA Ψ Φ z

/-- The cross term `2 Σ_k (C p)_k ∂_{a_k} ∂_s Ψ` of the Laplacian in natural variables. -/
@[expose] def D1At (Minv : Mat2) (p : R2) (Ψ : ℝ × ℝ × R2 → ℝ) : ℝ × ℝ × R2 → ℝ :=
  fun z ↦ 2 * ∑ k : Fin 2, (metricC Minv p) k * dA k (dS Ψ) z

/-- The Laplacian `Σ_{k,l} C_{kl} ∂_{a_k} ∂_{a_l} Ψ` of the envelope variables with the metric
`C`. -/
@[expose] def DeltaMAt (Minv : Mat2) (Ψ : ℝ × ℝ × R2 → ℝ) : ℝ × ℝ × R2 → ℝ :=
  fun z ↦ ∑ k : Fin 2, ∑ l : Fin 2, (metricC Minv (e l)) k * dA k (dA l Ψ) z

/-- The Laplacian in natural variables, `N² ‖ζ‖² ∂_s² Ψ + N D₁Ψ + Δ_C Ψ` with `ζ = Minvᵀ p`. By
`LaplacianLiftStatement` it computes the Laplacian of the composed field. -/
@[expose] def DeltaNMAt (N : ℝ) (Minv : Mat2) (p : R2) (Ψ : ℝ × ℝ × R2 → ℝ) :
    ℝ × ℝ × R2 → ℝ :=
  fun z ↦ N ^ 2 * kappaOf Minv p * dS (dS Ψ) z + N * D1At Minv p Ψ z + DeltaMAt Minv Ψ z

/-- The partial derivative `∂_i` in natural variables,
`N ζ_i ∂_s Φ + Σ_k (Minv e_i)_k ∂_{a_k} Φ`. -/
@[expose] def XiAt (N : ℝ) (Minv : Mat2) (p : R2) (i : Fin 2) (Φ : ℝ × ℝ × R2 → ℝ) :
    ℝ × ℝ × R2 → ℝ :=
  fun z ↦ N * (covec Minv p) i * dS Φ z + ∑ k : Fin 2, (eTilde Minv i) k * dA k Φ z

/-- The time derivative at fixed `x` in natural variables,
`∂_t Φ - Σ_{k,l} (Minv D M)_{kl} a_l (N p_k ∂_s Φ + ∂_{a_k} Φ)`. By `TimeDerivLiftStatement` it
computes the time derivative of the composed field. -/
@[expose] def X0At (N : ℝ) (M Minv D : Mat2) (p : R2) (Φ : ℝ × ℝ × R2 → ℝ) : ℝ × ℝ × R2 → ℝ :=
  fun z ↦ dT Φ z - ∑ k : Fin 2, ∑ l : Fin 2,
    ((Minv ∘L D ∘L M) (e l)) k * (z.2.2 l * (N * p k * dS Φ z + dA k Φ z))

/-- The standing data of the transfer identities: `M` and `Minv` are inverse to each other with
`det M = 1`, and `U` is an open set that contains the natural point
`(t, N ⟨Minvᵀ p, x⟩, Minv x)`. -/
@[expose] def TransferData (M Minv : Mat2) (p : R2) (N : ℝ) (U : Set (ℝ × ℝ × R2))
    (t : ℝ) (x : R2) : Prop :=
  IsTwoSidedInv M Minv ∧ Mat2.det M = 1 ∧ IsOpen U ∧
    (t, N * inner ℝ (covec Minv p) x, Minv x) ∈ U

/-- Lemma 2.3 (I1). Let `M' = D M` and `Minv' = -Minv D` at `t` with `tr D = 0`, and let `Φ` be `C¹`
near the natural point. Then the material derivative `∂_t + (D x) · ∇` of the composed field
`Φ ∘ natural` at `(t, x)` is the composition of `∂_t Φ`. -/
@[expose] def MaterialDerivLiftStatement : Prop :=
  ∀ (I : Set ℝ) (M Minv : ℝ → Mat2) (D : Mat2) (p : R2) (N : ℝ)
    (U : Set (ℝ × ℝ × R2)) (Φ : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2),
    Convex ℝ I → t ∈ I → (∀ τ ∈ I, IsTwoSidedInv (M τ) (Minv τ)) →
    Mat2.tr (D) = 0 →
    HasDerivWithinAt M (D ∘L M t) I t → HasDerivWithinAt Minv (-(Minv t ∘L D)) I t →
    IsOpen U → (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) ∈ U → ContDiffOn ℝ 1 Φ U →
    HasDerivWithinAt (fun τ ↦ natural N (fun τ ↦ covec (Minv τ) p) Minv Φ (τ, x))
        (natural N (fun τ ↦ covec (Minv τ) p) Minv (dT Φ) (t, x)
          - advect (fun y ↦ D y) (fun y ↦ natural N (fun τ ↦ covec (Minv τ) p) Minv Φ (t, y)) x)
        I t

/-- Lemma 2.3 (I2): for `C¹` profiles and `M`, `Minv` held fixed in time,
`∇^⊥(Ψ ∘ natural) · ∇(Φ ∘ natural)` equals `brN N p Ψ Φ` at the natural point. -/
@[expose] def BracketLiftStatement : Prop :=
  ∀ (M Minv : Mat2) (p : R2) (N : ℝ) (U : Set (ℝ × ℝ × R2))
    (Ψ Φ : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2),
    TransferData M Minv p N U t x → ContDiffOn ℝ 1 Ψ U → ContDiffOn ℝ 1 Φ U →
    inner ℝ (perpGrad (fun y ↦ natural N (fun _ ↦ covec Minv p) (fun _ ↦ Minv) Ψ (t, y)) x)
        (∑ i : Fin 2, pd i (fun y ↦
          natural N (fun _ ↦ covec Minv p) (fun _ ↦ Minv) Φ (t, y)) x • e i)
      = brN N p Ψ Φ (t, N * inner ℝ (covec Minv p) x, Minv x)

/-- Lemma 2.3 (I3): for a `C²` profile and `M`, `Minv` held fixed in time, the Laplacian of
`Ψ ∘ natural` equals `DeltaNMAt N Minv p Ψ` at the natural point. -/
@[expose] def LaplacianLiftStatement : Prop :=
  ∀ (M Minv : Mat2) (p : R2) (N : ℝ) (U : Set (ℝ × ℝ × R2))
    (Ψ : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2),
    TransferData M Minv p N U t x → ContDiffOn ℝ 2 Ψ U →
    Δ (fun y ↦ natural N (fun _ ↦ covec Minv p) (fun _ ↦ Minv) Ψ (t, y)) x
      = DeltaNMAt N Minv p Ψ (t, N * inner ℝ (covec Minv p) x, Minv x)

/-- Lemma 2.3 (I5): the velocity `∇^⊥(Ψ ∘ natural)` against a fixed vector `G` equals
`N ⟨ζ^⊥, G⟩ ∂_s Ψ - ∂_{a₁} Ψ (Mᵀ G)₀ + ∂_{a₀} Ψ (Mᵀ G)₁` at the natural point. -/
@[expose] def VelocityLiftStatement : Prop :=
  ∀ (M Minv : Mat2) (p : R2) (N : ℝ) (U : Set (ℝ × ℝ × R2)) (G : R2)
    (Ψ : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2),
    TransferData M Minv p N U t x → ContDiffOn ℝ 1 Ψ U →
    inner ℝ (perpGrad (fun y ↦ natural N (fun _ ↦ covec Minv p) (fun _ ↦ Minv) Ψ (t, y)) x) G
      = N * inner ℝ (Mat2.perp (covec Minv p)) G * dS Ψ (t, N * inner ℝ (covec Minv p) x, Minv x)
        + (-(dA 1 Ψ (t, N * inner ℝ (covec Minv p) x, Minv x)) * (gTilde M G) 0
            + dA 0 Ψ (t, N * inner ℝ (covec Minv p) x, Minv x) * (gTilde M G) 1)

/-- Lemma 2.3, the partial derivatives: `∂_i (Φ ∘ natural) = XiAt N Minv p i Φ` at the natural
point, for a `C¹` profile and `M`, `Minv` held fixed in time. -/
@[expose] def PartialDerivLiftStatement : Prop :=
  ∀ (M Minv : Mat2) (p : R2) (N : ℝ) (U : Set (ℝ × ℝ × R2))
    (Φ : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2) (i : Fin 2),
    TransferData M Minv p N U t x → ContDiffOn ℝ 1 Φ U →
    pd i (fun y ↦ natural N (fun _ ↦ covec Minv p) (fun _ ↦ Minv) Φ (t, y)) x
      = XiAt N Minv p i Φ (t, N * inner ℝ (covec Minv p) x, Minv x)

/-- Lemma 2.3, the time derivative: under the hypotheses of `MaterialDerivLiftStatement`, the time
derivative at fixed `x` of `Φ ∘ natural` is `X0At` at the natural point. -/
@[expose] def TimeDerivLiftStatement : Prop :=
  ∀ (I : Set ℝ) (M Minv : ℝ → Mat2) (D : Mat2) (p : R2) (N : ℝ)
    (U : Set (ℝ × ℝ × R2)) (Φ : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2),
    Convex ℝ I → t ∈ I → (∀ τ ∈ I, IsTwoSidedInv (M τ) (Minv τ)) →
    Mat2.tr (D) = 0 →
    HasDerivWithinAt M (D ∘L M t) I t → HasDerivWithinAt Minv (-(Minv t ∘L D)) I t →
    IsOpen U → (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) ∈ U → ContDiffOn ℝ 1 Φ U →
    HasDerivWithinAt (fun τ ↦ natural N (fun τ ↦ covec (Minv τ) p) Minv Φ (τ, x))
        (X0At N (M t) (Minv t) D p Φ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)) I t

/-- The level zero temperature profile `w Θ F(s) f(a / ℓ)` of a layer. -/
@[expose] def V0 (w Θ ℓ : ℝ) (F : ℝ → ℝ) (f : R2 → ℝ) : ℝ × ℝ × R2 → ℝ :=
  fun z ↦ w * Θ * F z.2.1 * f (ℓ⁻¹ • z.2.2)

/-- The level zero stream function profile `w B F_r(s) f(a / ℓ)` of a layer. -/
@[expose] def Psi0 (w B ℓ : ℝ) (Fr : ℝ → ℝ) (f : R2 → ℝ) : ℝ × ℝ × R2 → ℝ :=
  fun z ↦ w * B * Fr z.2.1 * f (ℓ⁻¹ • z.2.2)

/-- Lemma 2.4 at level zero. Let `M` have determinant `1` and inverse `Minv`, `ζ = Minvᵀ p ≠ 0`,
`F(s) = s` and `F_r(s) = F_r(0) + s²/2` for `|s| ≤ s₀`, and `f = 1` on the ball of radius `1/2`. At
every `x` with `‖Minv x‖ < ℓ/2` and `|N ⟨ζ, x⟩| < s₀` the level zero temperature is `w Θ N ⟨ζ, x⟩`,
and the level zero stream function is `C²` near `x` with the exact shear velocity
`(w B N² ‖ζ‖² ⟨ζ̂, x⟩) ζ̂^⊥`, whose derivative is the same linear map and whose Laplacian is the
constant `w B N² ‖ζ‖²`. -/
@[expose] def LevelZeroShearStatement : Prop :=
  ∀ (M Minv : Mat2) (p : R2) (N w Θ B ℓ s₀ : ℝ) (F Fr : ℝ → ℝ) (f : R2 → ℝ),
    IsTwoSidedInv M Minv → Mat2.det (M) = 1 → covec Minv p ≠ 0 →
    0 < ℓ → 0 < s₀ → (∀ s : ℝ, |s| ≤ s₀ → F s = s) → (∀ s : ℝ, |s| ≤ s₀ → Fr s = Fr 0 + s ^ 2 / 2) →
    (∀ a : R2, ‖a‖ < 1 / 2 → f a = 1) →
    ∀ (t : ℝ) (x : R2), ‖Minv x‖ < ℓ / 2 → |N * inner ℝ (covec Minv p) x| < s₀ →
      natural N (fun _ ↦ covec Minv p) (fun _ ↦ Minv) (V0 w Θ ℓ F f) (t, x)
          = w * Θ * N * inner ℝ (covec Minv p) x ∧
      ContDiffAt ℝ 2 (fun y ↦ natural N (fun _ ↦ covec Minv p) (fun _ ↦ Minv)
        (Psi0 w B ℓ Fr f) (t, y)) x ∧
      DifferentiableAt ℝ (perpGrad (fun y ↦ natural N (fun _ ↦ covec Minv p) (fun _ ↦ Minv)
            (Psi0 w B ℓ Fr f) (t, y))) x ∧
      perpGrad (fun y ↦ natural N (fun _ ↦ covec Minv p) (fun _ ↦ Minv) (Psi0 w B ℓ Fr f) (t, y)) x
          = (w * (B * N ^ 2 * ‖covec Minv p‖ ^ 2)
              * inner ℝ (‖covec Minv p‖⁻¹ • covec Minv p) x)
            • Mat2.perp (‖covec Minv p‖⁻¹ • covec Minv p) ∧
      (∀ y : R2, fderiv ℝ (perpGrad (fun y ↦ natural N (fun _ ↦ covec Minv p) (fun _ ↦ Minv)
            (Psi0 w B ℓ Fr f) (t, y))) x y
          = (w * (B * N ^ 2 * ‖covec Minv p‖ ^ 2)
              * inner ℝ (‖covec Minv p‖⁻¹ • covec Minv p) y)
            • Mat2.perp (‖covec Minv p‖⁻¹ • covec Minv p)) ∧
      Δ (fun y ↦ natural N (fun _ ↦ covec Minv p) (fun _ ↦ Minv) (Psi0 w B ℓ Fr f) (t, y)) x
          = w * (B * N ^ 2 * ‖covec Minv p‖ ^ 2)

/-- The tube `{x : ‖Minv x‖ ≤ ℓ}` of size `ℓ` carried by the flow map. -/
@[expose] def tube (Minv : Mat2) (ℓ : ℝ) : Set R2 := {x | ‖Minv x‖ ≤ ℓ}

/-- The flat core `{x : ‖Minv x‖ < ℓ/2}` of a tube, where the envelope equals `1`. -/
@[expose] def flatCore (Minv : Mat2) (ℓ : ℝ) : Set R2 := {x | ‖Minv x‖ < ℓ / 2}

/-- The cell `{x : |N ⟨ζ, x⟩| < s₀}`, the strip in which the profile is linear. -/
@[expose] def cell (Nm : ℝ) (ζ : R2) (s₀ : ℝ) : Set R2 := {x | |Nm * inner ℝ ζ x| < s₀}

/-- The flat core is open. -/
theorem isOpen_flatCore (Minv : Mat2) (ℓ : ℝ) : IsOpen (flatCore Minv ℓ) :=
  isOpen_lt (continuous_norm.comp Minv.continuous) continuous_const

/-- The largeness conditions on `N₁` that the nesting lemma uses: `N₁ ≥ 1`,
`√C_Σ N₁ ^ (-47/16) < ℓ₁ / 2`, `ζ_hi √C_Σ N₁ ^ (-31/16) < s₀` and
`2 C_Σ N₁ ^ (49/16) < N₁ ^ (47 Q₂ / 16)`. -/
@[expose] def NestingLarge (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) : Prop :=
  1 ≤ N1 ∧
  Real.sqrt W.CSig * N1 ^ (-(47 : ℝ) / 16) < ell P N1 1 / 2 ∧
  W.zetaHi * Real.sqrt W.CSig * N1 ^ (-(31 : ℝ) / 16) < P.s0 ∧
  2 * W.CSig * N1 ^ ((49 : ℝ) / 16) < N1 ^ ((47 : ℝ) / 16 * (Q P 2 : ℝ))

/-- The hypotheses of the nesting lemma: `N₁` is large, the life intervals `I m` of the layers
decrease in `m`, `M m t` and `Minv m t` are inverse to each other on `I m`, `‖ζ_j‖ ≤ ζ_hi`, the
norms of `M m t` and `Minv m t` are at most `K_m` with `K₁ = 1`, and from stage `2` on
`K_m ≤ σ_{m-1} ≤ √C_Σ N_{m-1} ^ (1/16)`. -/
@[expose] def NestingData (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (I : ℕ → Set ℝ)
    (M Minv : ℕ → ℝ → Mat2) (ζ : ℕ → ℝ → R2) (K σ : ℕ → ℝ) : Prop :=
  NestingLarge W P N1 ∧
  (∀ j m : ℕ, 1 ≤ j → j ≤ m → I m ⊆ I j) ∧
  (∀ m : ℕ, 1 ≤ m → ∀ t ∈ I m, IsTwoSidedInv (M m t) (Minv m t)) ∧
  (∀ j : ℕ, 1 ≤ j → ∀ t ∈ I j, ‖ζ j t‖ ≤ W.zetaHi) ∧
  K 1 = 1 ∧ (∀ m : ℕ, 1 ≤ m → ∀ t ∈ I m, ‖M m t‖ ≤ K m ∧ ‖Minv m t‖ ≤ K m) ∧
  (∀ m : ℕ, 2 ≤ m → K m ≤ σ (m - 1) ∧
    σ (m - 1) ≤ Real.sqrt W.CSig * N P N1 (m - 1) ^ ((1 : ℝ) / 16))

/-- Nesting lemma, part (a): the tube of layer `m` lies in the closed ball of radius `K_m ℓ_m`, and
the first tube is exactly the closed ball of radius `ℓ₁`. -/
@[expose] def NestingTubeBallStatement : Prop :=
  ∀ W : LemmaSWindows, W.Valid → ∀ P : DesignParams, P.Admissible → ∀ (N1 : ℝ) (I : ℕ → Set ℝ)
    (M Minv : ℕ → ℝ → Mat2) (ζ : ℕ → ℝ → R2) (K σ : ℕ → ℝ),
    NestingData W P N1 I M Minv ζ K σ →
    (∀ m : ℕ, 1 ≤ m → ∀ t ∈ I m,
      tube (Minv m t) (ell P N1 m) ⊆ Metric.closedBall (0 : R2) (K m * ell P N1 m)) ∧
    (∀ t ∈ I 1, tube (Minv 1 t) (ell P N1 1) = Metric.closedBall (0 : R2) (ell P N1 1))

/-- Nesting lemma, part (b): from stage `2` on `K_m ℓ_m ≤ √C_Σ N_{m-1} ^ (-47/16) ≤ ℓ₁ / 2`, and at
every stage `K_m ℓ_m ≤ 1/4` and `N₀ K_m ℓ_m < s₀`, which puts every core inside the strip of the
base. -/
@[expose] def NestingRadiusStatement : Prop :=
  ∀ W : LemmaSWindows, W.Valid → ∀ P : DesignParams, P.Admissible → ∀ (N1 : ℝ) (I : ℕ → Set ℝ)
    (M Minv : ℕ → ℝ → Mat2) (ζ : ℕ → ℝ → R2) (K σ : ℕ → ℝ),
    NestingData W P N1 I M Minv ζ K σ →
    (∀ m : ℕ, 2 ≤ m →
      K m * ell P N1 m ≤ Real.sqrt W.CSig * N P N1 (m - 1) ^ (-(47 : ℝ) / 16) ∧
      Real.sqrt W.CSig * N P N1 (m - 1) ^ (-(47 : ℝ) / 16) ≤ ell P N1 1 / 2) ∧
    (∀ m : ℕ, 1 ≤ m → K m * ell P N1 m ≤ 1 / 4 ∧ P.N0 * (K m * ell P N1 m) < P.s0)

/-- Nesting lemma, part (c): for `1 ≤ j < m`, the core of layer `m`, the closed ball of radius
`K_m ℓ_m`, lies in the flat core and in the cell of layer `j` at every time of `I m`. -/
@[expose] def NestingCoreStatement : Prop :=
  ∀ W : LemmaSWindows, W.Valid → ∀ P : DesignParams, P.Admissible → ∀ (N1 : ℝ) (I : ℕ → Set ℝ)
    (M Minv : ℕ → ℝ → Mat2) (ζ : ℕ → ℝ → R2) (K σ : ℕ → ℝ),
    NestingData W P N1 I M Minv ζ K σ →
    ∀ m j : ℕ, 2 ≤ m → 1 ≤ j → j < m → ∀ t ∈ I m,
      Metric.closedBall (0 : R2) (K m * ell P N1 m)
        ⊆ flatCore (Minv j t) (ell P N1 j) ∩ cell (N P N1 j) (ζ j t) P.s0

/-- Nesting lemma, part (d): every tube lies in the closed ball of radius `1/4`, that ball lies in
the balls of radius `2` and `R₀ + 1`, and every tube lies in the cell `|N₀ ⟨e₀, x⟩| < s₀` of the
base for every unit vector `e₀`. -/
@[expose] def NestingBaseCellStatement : Prop :=
  ∀ W : LemmaSWindows, W.Valid → ∀ P : DesignParams, P.Admissible → ∀ (N1 : ℝ) (I : ℕ → Set ℝ)
    (M Minv : ℕ → ℝ → Mat2) (ζ : ℕ → ℝ → R2) (K σ : ℕ → ℝ),
    NestingData W P N1 I M Minv ζ K σ →
    (∀ m : ℕ, 1 ≤ m → ∀ t ∈ I m,
      tube (Minv m t) (ell P N1 m) ⊆ Metric.closedBall (0 : R2) (1 / 4)) ∧
    Metric.closedBall (0 : R2) (1 / 4) ⊆ Metric.ball (0 : R2) 2 ∩ Metric.ball (0 : R2) (P.R0 + 1) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ t ∈ I m, ∀ e₀ : R2, ‖e₀‖ = 1 →
      tube (Minv m t) (ell P N1 m) ⊆ cell P.N0 e₀ P.s0)

end TwoScale

end AffineCore
