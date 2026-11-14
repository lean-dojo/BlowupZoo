/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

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
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Planar residuals, the curl inverse and the pressure

The planar statements that turn the layers into a solution with a force. `Rtheta` and `Romega` are
the residuals of the temperature and vorticity equations for a temperature `Θ` and a stream function
`Ψ`, and Proposition 2.7 (`OwnedThetaNaturalStatement`, `OwnedOmegaNaturalStatement`) computes in
natural variables the residual that a layer adds to an exactly affine background. Lemma 3.1 builds
from a unit bump `φ₀` the Bogovskii operator `bogB` and its rotation `Rc`, a right inverse of the
curl on even sources with integral zero, with `C^k` bounds, and bounds the `W^{r,1}` and moment
norms of a compactly supported function. Lemma 3.2 gives the primitive `primQ` of a curl-free field
and the identity `curl (u · ∇u) = u · ∇ curl u`.

Proposition 3.3 (`SubstVelocityStatement` to `SubstNormBoundsStatement`) turns an odd temperature
and an even stream function with compact support into a solution of the forced Boussinesq system:
the velocity `substU`, the velocity force `substFu`, the curl-free remainder `substZ` and the
pressure `substP`, with their symmetries, supports and `C^k` bounds on a time slab, measured by
`cnormST`. Lemma 3.4 extends a smooth function with bounded derivatives from `[0, T) × ℝ²` to
`[0, T] × ℝ²`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace AffineCore

open BoussinesqBlowup TwoScale
open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)

namespace Planar

open PDE

/-- The mixed derivative `∂_t^a ∂^w g`: `a` time derivatives of the spatial derivative along the
word `w`. -/
@[expose] def mixedPartial (a : ℕ) (w : List (Fin 2)) (g : ℝ → R2 → ℝ) : ℝ → R2 → ℝ :=
  (pdt^[a]) (fun t y ↦ iteratedPartialDeriv w (g t) y)

/-- The space-time `C^k` norm of `g` on the slab `S × ℝ²`, the supremum of `|∂_t^a ∂^w g(t, x)|`
over `t ∈ S`, all `x` and `a + |w| ≤ k`, with values in `[0, ∞]`. -/
@[expose] def cnormST (S : Set ℝ) (k : ℕ) (g : ℝ → R2 → ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℕ) (w : List (Fin 2)) (_ : a + w.length ≤ k) (t : ℝ) (_ : t ∈ S) (x : R2),
    (‖mixedPartial a w g t x‖₊ : ℝ≥0∞)

/-- A time slab is `[0, ∞)` or `[0, T)` with `T > 0`. -/
@[expose] def IsTimeSlab (S : Set ℝ) : Prop := S = Ici 0 ∨ ∃ T : ℝ, 0 < T ∧ S = Ico 0 T

/-- `g` is odd in `x` at every time of `S`. -/
@[expose] def OddOn (S : Set ℝ) (g : ℝ → R2 → ℝ) : Prop := ∀ t ∈ S, ∀ x : R2, g t (-x) = -g t x

/-- `g` is even in `x` at every time of `S`. -/
@[expose] def EvenOn (S : Set ℝ) (g : ℝ → R2 → ℝ) : Prop := ∀ t ∈ S, ∀ x : R2, g t (-x) = g t x

/-- The residual `∂_t Θ + ∇^⊥Ψ · ∇Θ` of the temperature equation for a temperature `Θ` and a stream
function `Ψ`. -/
@[expose] def Rtheta (Θ Ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  pdt Θ t x + advect (perpGrad (Ψ t)) (Θ t) x

/-- The residual `∂_t ΔΨ + ∇^⊥Ψ · ∇ΔΨ - ∂₀Θ` of the vorticity equation. -/
@[expose] def Romega (Θ Ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  pdt (fun τ y ↦ Δ (Ψ τ) y) t x + advect (perpGrad (Ψ t)) (fun y ↦ Δ (Ψ t) y) x - pd 0 (Θ t) x

/-- The temperature residual owned by a layer `(θ, ψ)` on a background `(Θ, Ψ)`: the residual of the
sum minus that of the background. -/
@[expose] def ownedTheta (Θ Ψ θ ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  Rtheta (fun τ y ↦ Θ τ y + θ τ y) (fun τ y ↦ Ψ τ y + ψ τ y) t x - Rtheta Θ Ψ t x

/-- The vorticity residual owned by a layer `(θ, ψ)` on a background `(Θ, Ψ)`: the residual of the
sum minus that of the background. -/
@[expose] def ownedOmega (Θ Ψ θ ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  Romega (fun τ y ↦ Θ τ y + θ τ y) (fun τ y ↦ Ψ τ y + ψ τ y) t x - Romega Θ Ψ t x

/-- The owned temperature residual in natural variables,
`∂_t V + N ⟨ζ^⊥, G⟩ ∂_s Ψ - ∂_{a₁} Ψ (Mᵀ G)₀ + ∂_{a₀} Ψ (Mᵀ G)₁ + brN N p Ψ V`: the transported time
derivative of the layer temperature, the layer velocity against the background gradient `G`, and the
self-advection of the layer. -/
@[expose] def Etheta (N : ℝ) (M Minv : ℝ → Mat2) (p : R2) (G : ℝ → R2)
    (V Ψ : ℝ × ℝ × R2 → ℝ) (z : ℝ × ℝ × R2) : ℝ :=
  dT V z + N * inner ℝ (Mat2.perp (covec (Minv z.1) p)) (G z.1) * dS Ψ z
    + (-(dA 1 Ψ z) * (gTilde (M z.1) (G z.1)) 0 + dA 0 Ψ z * (gTilde (M z.1) (G z.1)) 1)
    + brN N p Ψ V z

/-- The owned vorticity residual in natural variables: the transported time derivative of the layer
vorticity `DeltaNMAt N Minv p Ψ` and its self-advection, minus the derivative `∂₀` of the layer
temperature in the form of `XiAt`. -/
@[expose] def Eomega (N : ℝ) (Minv : ℝ → Mat2) (p : R2)
    (V Ψ : ℝ × ℝ × R2 → ℝ) (z : ℝ × ℝ × R2) : ℝ :=
  dT (fun ζ' ↦ DeltaNMAt N (Minv ζ'.1) p Ψ ζ') z
    + brN N p Ψ (fun ζ' ↦ DeltaNMAt N (Minv ζ'.1) p Ψ ζ') z
    - N * (covec (Minv z.1) p) 0 * dS V z
    - ∑ k : Fin 2, (eTilde (Minv z.1) 0) k * dA k V z

/-- The hypotheses of Proposition 2.7 at `(t, x)`. On an open time set `J ⊆ (0, ∞)` the flow maps
are inverse to each other with determinant `1`, `M' = D M` and `Minv' = -Minv D` at `t` with
`tr D = 0`, and on an open set `O ∋ x` the background is exactly affine, with temperature
`⟨G(τ), y⟩`, velocity `D(τ) y` and vorticity constant in `y`. The background is smooth enough, and
the profiles `V`, `Ψ` are `C³` on an open set `U` that contains the natural point. -/
@[expose] def OwnedData (J : Set ℝ) (Dp M Minv : ℝ → Mat2) (G : ℝ → R2) (N : ℝ) (p : R2)
    (Θb Ψb : ℝ → R2 → ℝ) (V Ψ : ℝ × ℝ × R2 → ℝ) (U : Set (ℝ × ℝ × R2)) (O : Set R2)
    (t : ℝ) (x : R2) : Prop :=
  IsOpen J ∧ J ⊆ Ioi 0 ∧ t ∈ J ∧ (∀ τ ∈ J, IsTwoSidedInv (M τ) (Minv τ)) ∧
  (∀ τ ∈ J, Mat2.det (M τ) = 1) ∧
  Mat2.tr (Dp t) = 0 ∧
  HasDerivAt M (Dp t ∘L M t) t ∧ HasDerivAt Minv (-(Minv t ∘L Dp t)) t ∧
  DifferentiableAt ℝ G t ∧ IsOpen O ∧ x ∈ O ∧
  (∀ τ ∈ J, ∀ y ∈ O, Θb τ y = inner ℝ (G τ) y ∧ perpGrad (Ψb τ) y = Dp τ y) ∧
  (∀ τ ∈ J, ∀ y ∈ O, ∀ y' ∈ O, Δ (Ψb τ) y = Δ (Ψb τ) y') ∧
  (∀ τ ∈ J, ContDiffOn ℝ 3 (Ψb τ) O ∧ DifferentiableOn ℝ (Θb τ) O) ∧
  DifferentiableAt ℝ (fun τ ↦ Δ (Ψb τ) x) t ∧
  IsOpen U ∧ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) ∈ U ∧
  ContDiffOn ℝ 3 V U ∧ ContDiffOn ℝ 3 Ψ U

/-- Proposition 2.7, temperature: under `OwnedData`, the temperature residual that the layer
`(V, Ψ) ∘ natural` adds to the affine background equals `Etheta` at the natural point. -/
@[expose] def OwnedThetaNaturalStatement : Prop :=
  ∀ (J : Set ℝ) (Dp M Minv : ℝ → Mat2) (G : ℝ → R2) (N : ℝ) (p : R2)
    (Θb Ψb : ℝ → R2 → ℝ) (V Ψ : ℝ × ℝ × R2 → ℝ) (U : Set (ℝ × ℝ × R2)) (O : Set R2)
    (t : ℝ) (x : R2),
    OwnedData J Dp M Minv G N p Θb Ψb V Ψ U O t x →
    ownedTheta Θb Ψb
        (fun τ y ↦ natural N (fun τ' ↦ covec (Minv τ') p) Minv V (τ, y))
        (fun τ y ↦ natural N (fun τ' ↦ covec (Minv τ') p) Minv Ψ (τ, y)) t x
      = Etheta N M Minv p G V Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)

/-- Proposition 2.7, vorticity: under `OwnedData`, the vorticity residual that the layer adds equals
`Eomega` at the natural point, and the layer velocity does not advect the background vorticity. -/
@[expose] def OwnedOmegaNaturalStatement : Prop :=
  ∀ (J : Set ℝ) (Dp M Minv : ℝ → Mat2) (G : ℝ → R2) (N : ℝ) (p : R2)
    (Θb Ψb : ℝ → R2 → ℝ) (V Ψ : ℝ × ℝ × R2 → ℝ) (U : Set (ℝ × ℝ × R2)) (O : Set R2)
    (t : ℝ) (x : R2),
    OwnedData J Dp M Minv G N p Θb Ψb V Ψ U O t x →
    ownedOmega Θb Ψb
        (fun τ y ↦ natural N (fun τ' ↦ covec (Minv τ') p) Minv V (τ, y))
        (fun τ y ↦ natural N (fun τ' ↦ covec (Minv τ') p) Minv Ψ (τ, y)) t x
      = Eomega N Minv p V Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) ∧
    advect (perpGrad (fun y ↦ natural N (fun τ' ↦ covec (Minv τ') p) Minv Ψ (t, y)))
        (fun y ↦ Δ (Ψb t) y) x = 0

/-- A unit bump: smooth, radial, supported in the open ball of radius `1/2`, with integral `1`. -/
@[expose] def IsUnitBump (φ₀ : R2 → ℝ) : Prop :=
  ContDiff ℝ ∞ φ₀ ∧ IsRadial φ₀ ∧ tsupport φ₀ ⊆ Metric.ball (0 : R2) (1 / 2) ∧ ∫ x, φ₀ x = 1

/-- The scalar Bogovskii kernel `∫_1^∞ s φ₀(x + (s - 1) z) ds`. -/
@[expose] def kerScalar (φ₀ : R2 → ℝ) (x z : R2) : ℝ := ∫ s in Ioi (1 : ℝ), s * φ₀ (x + (s - 1) • z)

/-- The Bogovskii kernel `K(x, z)`, the vector `z` times the scalar kernel. -/
@[expose] def kerK (φ₀ : R2 → ℝ) (x z : R2) : R2 := kerScalar φ₀ x z • z

/-- The Bogovskii operator `B E(x) = ∫ E(x - z) K(x, z) dz` of the bump `φ₀`. By
`BogovskiiOperatorStatement` it satisfies `div (B E) = E - (∫ E) φ₀`. -/
@[expose] def bogB (φ₀ : R2 → ℝ) (E : R2 → ℝ) (x : R2) : R2 := ∫ z, E (x - z) • kerK φ₀ x z

/-- The rotated Bogovskii operator `(B E)^⊥`, a right inverse of the curl on even sources with
integral zero (`RotatedBogovskiiStatement`). -/
@[expose] def Rc (φ₀ : R2 → ℝ) (E : R2 → ℝ) (x : R2) : R2 := Mat2.perp (bogB φ₀ E x)

/-- `Rc` of the zero function is zero. -/
theorem Rc_zero (φ₀ : R2 → ℝ) (x : R2) : Rc φ₀ (fun _ ↦ (0 : ℝ)) x = 0 := by
  unfold Rc bogB
  simp [Mat2.perp]

/-- The constant `C_{k,R} = 2^k (π R² + 2π (max R (1/2) + 1/2) (R + max R (1/2))) ‖φ₀‖_{C^k}` of the
`C^k` bounds of Lemma 3.1 for sources supported in the ball of radius `R`. -/
@[expose] def CkR (φ₀ : R2 → ℝ) (k : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ k * (Real.pi * R ^ 2
      + 2 * Real.pi * (max R (1 / 2) + 1 / 2) * (R + max R (1 / 2)))) * cnorm k φ₀

/-- Lemma 3.1 (a): for `z ≠ 0` the kernel `K(·, z)` is smooth, the derivatives of the scalar kernel
in `x` pass under the integral, and the scalar kernel `k` satisfies
`|∂^γ k(x, z)| ‖z‖ ≤ C (1 + (‖x‖ + 1/2) / ‖z‖)` whenever `C` bounds `|∂^γ φ₀|`. -/
@[expose] def BogovskiiKernelStatement : Prop :=
  ∀ φ₀ : R2 → ℝ, IsUnitBump φ₀ → ∀ z : R2, z ≠ 0 →
    ContDiff ℝ ∞ (fun x ↦ kerK φ₀ x z) ∧
    ∀ γ : List (Fin 2), ∀ x : R2,
      iteratedPartialDeriv γ (fun y ↦ kerScalar φ₀ y z) x
        = ∫ s in Ioi (1 : ℝ), s * iteratedPartialDeriv γ φ₀ (x + (s - 1) • z) ∧
      ∀ C : ℝ, (∀ y : R2, |iteratedPartialDeriv γ φ₀ y| ≤ C) →
        |iteratedPartialDeriv γ (fun y ↦ kerScalar φ₀ y z) x| * ‖z‖ ≤ C * (1 + (‖x‖ + 1 / 2) / ‖z‖)

/-- Lemma 3.1 (c): for a `C^k` source `E` that vanishes outside the ball of radius `R`, `B E` is
`C^k`, it vanishes outside the convex hull of the support of `E` and the ball of radius `1/2` and
outside the ball of radius `max R (1/2)`, and each component satisfies
`‖B E‖_{C^k} ≤ C_{k,R} ‖E‖_{C^k}`. When `k ≥ 1` its first derivatives may be taken under the
integral and `div (B E) = E - (∫ E) φ₀`. -/
@[expose] def BogovskiiOperatorStatement : Prop :=
  ∀ φ₀ : R2 → ℝ, IsUnitBump φ₀ → ∀ (k : ℕ) (R : ℝ) (E : R2 → ℝ), 0 < R →
    ContDiff ℝ k E → (∀ x : R2, R < ‖x‖ → E x = 0) →
    (∀ j : Fin 2, ContDiff ℝ k (fun x ↦ (bogB φ₀ E x) j)) ∧
    (1 ≤ k → ∀ (i j : Fin 2) (x : R2),
      pd i (fun y ↦ (bogB φ₀ E y) j) x
        = (∫ z, pd i E (x - z) * (kerK φ₀ x z) j) + ∫ z,
          E (x - z) * pd i (fun y ↦ (kerK φ₀ y z) j) x) ∧
    (∀ x : R2, x ∉ convexHull ℝ (tsupport E ∪ Metric.closedBall (0 : R2) (1 / 2)) →
      bogB φ₀ E x = 0) ∧
    (∀ x : R2, max R (1 / 2) < ‖x‖ → bogB φ₀ E x = 0) ∧
    (∀ j : Fin 2, cnorm k (fun x ↦ (bogB φ₀ E x) j) ≤ CkR φ₀ k R * cnorm k E) ∧
    (1 ≤ k → ∀ x : R2, div2 (bogB φ₀ E) x = E x - (∫ y, E y) * φ₀ x)

/-- Lemma 3.1 (d): for an even `C^k` source `E` with integral zero that vanishes outside the ball of
radius `R`, `Rc E` is odd, has curl `E` when `k ≥ 1`, vanishes outside the ball of radius
`max R (1/2)`, and satisfies the `C^k` bound with `C_{k,R}`. -/
@[expose] def RotatedBogovskiiStatement : Prop :=
  ∀ φ₀ : R2 → ℝ, IsUnitBump φ₀ → ∀ (k : ℕ) (R : ℝ) (E : R2 → ℝ), 0 < R →
    ContDiff ℝ k E → (∀ x : R2, R < ‖x‖ → E x = 0) → (∀ x : R2, E (-x) = E x) → ∫ x, E x = 0 →
    (∀ x : R2, Rc φ₀ E (-x) = -Rc φ₀ E x) ∧ (1 ≤ k → ∀ x : R2, curl2 (Rc φ₀ E) x = E x) ∧
    (∀ x : R2, max R (1 / 2) < ‖x‖ → Rc φ₀ E x = 0) ∧
    (∀ j : Fin 2, cnorm k (fun x ↦ (Rc φ₀ E x) j) ≤ CkR φ₀ k R * cnorm k E)

/-- Lemma 3.1 (e), the time-dependent form: for a source `E(t)` on a time slab that is `C^k` in
space and time and vanishes outside the ball of radius `R`, `Rc (E t)` is `C^k` in space and time,
commutes with `∂_t` when `k ≥ 1`, and satisfies the space-time `C^k` bound with `C_{k,R}`. -/
@[expose] def RotatedBogovskiiTimeStatement : Prop :=
  ∀ φ₀ : R2 → ℝ, IsUnitBump φ₀ → ∀ (S : Set ℝ) (k : ℕ) (R : ℝ) (E : ℝ → R2 → ℝ),
    IsTimeSlab S → 0 < R →
    ContDiffOn ℝ k (fun z : ℝ × R2 ↦ E z.1 z.2) (S ×ˢ univ) →
    (∀ t ∈ S, ∀ x : R2, R < ‖x‖ → E t x = 0) →
    (∀ j : Fin 2, ContDiffOn ℝ k (fun z : ℝ × R2 ↦ (Rc φ₀ (E z.1) z.2) j) (S ×ˢ univ)) ∧
    (1 ≤ k → ∀ t ∈ S, ∀ x : R2, ∀ j : Fin 2,
      pdt (fun τ y ↦ (Rc φ₀ (E τ) y) j) t x = (Rc φ₀ (pdt E t) x) j) ∧
    (∀ j : Fin 2, cnormST S k (fun t x ↦ (Rc φ₀ (E t) x) j) ≤ CkR φ₀ k R * cnormST S k E)

/-- The multi-indices `(i, j)` with `i + j ≤ r`. -/
@[expose] def multiIndices (r : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (r + 1)) ×ˢ (Finset.range (r + 1))).filter (fun ij ↦ ij.1 + ij.2 ≤ r)

/-- The derivative word of the multi-index `α`: `α.1` derivatives in `x₀` followed by `α.2` in
`x₁`. -/
@[expose] def multiWord (α : ℕ × ℕ) : List (Fin 2) := List.replicate α.1 0 ++ List.replicate α.2 1

/-- The `W^{r,1}` norm `Σ_{|α| ≤ r} ∫ |∂^α h|`. -/
@[expose] def sobolevW1 (r : ℕ) (h : R2 → ℝ) : ℝ :=
  ∑ α ∈ multiIndices r, ∫ x, |iteratedPartialDeriv (multiWord α) h x|

/-- The moment norm `Σ_{|α| ≤ r} ∫ |x^α h|`. -/
@[expose] def momentNorm (r : ℕ) (h : R2 → ℝ) : ℝ :=
  ∑ α ∈ multiIndices r, ∫ x, |(x 0) ^ α.1 * (x 1) ^ α.2 * h x|

/-- Lemma 3.1 (f): if `h` is `C^r`, vanishes outside the ball of radius `R` and has all derivatives
of order at most `r` bounded by `B`, then its `W^{r,1}` norm plus its moment norm is at most
`C(r + 2, 2) π R² (1 + max(1, R)^r) B`. -/
@[expose] def SobolevMomentBoundStatement : Prop :=
  ∀ (r : ℕ) (R : ℝ) (h : R2 → ℝ) (B : ℝ), 0 < R → ContDiff ℝ r h →
    (∀ x : R2, R < ‖x‖ → h x = 0) →
    (∀ w : List (Fin 2), w.length ≤ r → ∀ x : R2, |iteratedPartialDeriv w h x| ≤ B) →
    sobolevW1 r h + momentNorm r h
      ≤ (Nat.choose (r + 2) 2 : ℝ) * Real.pi * R ^ 2 * (1 + (max 1 R) ^ r) * B

/-- The radial primitive `Q(x) = ∫₀¹ ⟨Z(ς x), x⟩ dς` of a vector field `Z`. -/
@[expose] def primQ (Z : R2 → R2) (x : R2) : ℝ := ∫ ς in (0 : ℝ)..1, inner ℝ (Z (ς • x)) x

/-- Lemma 3.2 (ii): for a curl-free `C¹` field `Z`, `primQ Z` is differentiable with gradient `Z`
and vanishes at `0`. For a time-dependent field of class `C^n` on a time slab the primitive is `C^n`
in space and time. -/
@[expose] def CurlFreePrimitiveStatement : Prop :=
  (∀ Z : R2 → R2, ContDiff ℝ 1 Z →
    (∀ x : R2, pd 0 (fun y ↦ (Z y) 1) x = pd 1 (fun y ↦ (Z y) 0) x) →
    Differentiable ℝ (primQ Z) ∧ (∀ x : R2, ∀ i : Fin 2, pd i (primQ Z) x = (Z x) i) ∧
      primQ Z 0 = 0) ∧
  (∀ (S : Set ℝ) (n : ℕ∞) (Z : ℝ → R2 → R2), IsTimeSlab S →
    ContDiffOn ℝ n (fun z : ℝ × R2 ↦ Z z.1 z.2) (S ×ˢ univ) →
    ContDiffOn ℝ n (fun z : ℝ × R2 ↦ primQ (Z z.1) z.2) (S ×ˢ univ))

/-- Lemma 3.2 (iii): for a divergence-free `C²` velocity, `curl (u · ∇u) = u · ∇ curl u`. -/
@[expose] def CurlAdvectionStatement : Prop :=
  ∀ u : R2 → R2, ContDiff ℝ 2 u → (∀ x : R2, div2 u x = 0) →
    ∀ x : R2, curl2 (fun y ↦ ∑ i : Fin 2, advect u (fun y' ↦ (u y') i) y • e i) x
      = advect u (curl2 u) x

/-- The hypotheses of Proposition 3.3: a time slab `S`, a unit bump `φ₀`, and a smooth odd
temperature `Θ` and a smooth even stream function `Ψ` on `S × ℝ²` that both vanish for `‖x‖ ≥ R`,
with `R ≥ 1/2`. -/
@[expose] def SubstData (S : Set ℝ) (φ₀ : R2 → ℝ) (Θ Ψ : ℝ → R2 → ℝ) (R : ℝ) : Prop :=
  IsTimeSlab S ∧ IsUnitBump φ₀ ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Θ z.1 z.2) (S ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (S ×ˢ univ) ∧
    OddOn S Θ ∧ EvenOn S Ψ ∧ (1 : ℝ) / 2 ≤ R ∧
    ∀ t ∈ S, ∀ x : R2, R ≤ ‖x‖ → Θ t x = 0 ∧ Ψ t x = 0

/-- The velocity `u = ∇^⊥Ψ` of the stream function. -/
@[expose] def substU (Ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : R2 := perpGrad (Ψ t) x

/-- The vorticity `ω = ΔΨ`. -/
@[expose] def substOmega (Ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ := Δ (Ψ t) x

/-- The velocity force `f_u = Rc (R_ω)`, the curl inverse of the vorticity residual. -/
@[expose] def substFu (φ₀ : R2 → ℝ) (Θ Ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : R2 :=
  Rc φ₀ (Romega Θ Ψ t) x

/-- The remainder `Z = ∂_t u + u · ∇u - Θ e₁ - f_u` of the momentum equation, which is curl-free. -/
@[expose] def substZ (φ₀ : R2 → ℝ) (Θ Ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : R2 :=
  ∑ i : Fin 2, (pdt (fun τ y ↦ (substU Ψ τ y) i) t x
      + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) i) x) • e i
    - (Θ t x) • e 1 - substFu φ₀ Θ Ψ t x

/-- The pressure `p = -primQ Z`. -/
@[expose] def substP (φ₀ : R2 → ℝ) (Θ Ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  -primQ (substZ φ₀ Θ Ψ t) x

/-- Proposition 3.3 (a): under `SubstData`, the velocity `u = ∇^⊥Ψ` is smooth, odd, divergence-free,
vanishes for `‖x‖ ≥ R`, and has `u(t, 0) = 0` and a trace-free gradient at `0`. The vorticity is
even with integral zero, `Ψ` is its Newton potential and `u` is its Biot-Savart velocity. -/
@[expose] def SubstVelocityStatement : Prop :=
  ∀ (S : Set ℝ) (φ₀ : R2 → ℝ) (Θ Ψ : ℝ → R2 → ℝ) (R : ℝ), SubstData S φ₀ Θ Ψ R →
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (substU Ψ z.1 z.2) i) (S ×ˢ univ)) ∧
    (∀ t ∈ S, ∀ x : R2, substU Ψ t (-x) = -substU Ψ t x) ∧
    (∀ t ∈ S, ∀ x : R2, div2 (substU Ψ t) x = 0) ∧
    (∀ t ∈ S, ∀ x : R2, R ≤ ‖x‖ → substU Ψ t x = 0) ∧
    (∀ t ∈ S, substU Ψ t 0 = 0 ∧
      Mat2.tr (fderiv ℝ (substU Ψ t) 0) = 0) ∧
    EvenOn S (substOmega Ψ) ∧ (∀ t ∈ S, ∫ x, substOmega Ψ t x = 0) ∧
    (∀ t ∈ S, (∀ x : R2, newtonPotential (substOmega Ψ t) x = Ψ t x) ∧
      ∀ x : R2, substU Ψ t x = biotSavart (substOmega Ψ t) x)

/-- Proposition 3.3 (b): the temperature residual is odd, the vorticity residual is even with
integral zero, and both are smooth and vanish for `‖x‖ ≥ R`. The velocity force `f_u` is odd,
smooth, vanishes for `‖x‖ > R`, has curl `R_ω`, and its time derivatives are the curl inverses of
those of `R_ω`. -/
@[expose] def SubstForcesStatement : Prop :=
  ∀ (S : Set ℝ) (φ₀ : R2 → ℝ) (Θ Ψ : ℝ → R2 → ℝ) (R : ℝ), SubstData S φ₀ Θ Ψ R →
    OddOn S (Rtheta Θ Ψ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Rtheta Θ Ψ z.1 z.2) (S ×ˢ univ) ∧
    (∀ t ∈ S, ∀ x : R2, R ≤ ‖x‖ → Rtheta Θ Ψ t x = 0) ∧
    EvenOn S (Romega Θ Ψ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Romega Θ Ψ z.1 z.2) (S ×ˢ univ) ∧
    (∀ t ∈ S, ∀ x : R2, R ≤ ‖x‖ → Romega Θ Ψ t x = 0) ∧ (∀ t ∈ S, ∫ x, Romega Θ Ψ t x = 0) ∧
    (∀ t ∈ S, ∀ x : R2, substFu φ₀ Θ Ψ t (-x) = -substFu φ₀ Θ Ψ t x) ∧
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (substFu φ₀ Θ Ψ z.1 z.2) i) (S ×ˢ univ)) ∧
    (∀ t ∈ S, ∀ x : R2, R < ‖x‖ → substFu φ₀ Θ Ψ t x = 0) ∧
    (∀ t ∈ S, ∀ x : R2, curl2 (substFu φ₀ Θ Ψ t) x = Romega Θ Ψ t x) ∧
    (∀ (a : ℕ) (i : Fin 2), ∀ t ∈ S, ∀ x : R2,
      (pdt^[a]) (fun τ y ↦ (substFu φ₀ Θ Ψ τ y) i) t x
        = (Rc φ₀ ((pdt^[a]) (Romega Θ Ψ) t) x) i)

/-- Proposition 3.3 (c): the remainder `Z` is odd, smooth, curl-free and vanishes for `‖x‖ > R`, and
the pressure `p = -primQ Z` is smooth, even, zero at the origin, has gradient `-Z` and is constant
outside the ball of radius `R`. -/
@[expose] def SubstPressureStatement : Prop :=
  ∀ (S : Set ℝ) (φ₀ : R2 → ℝ) (Θ Ψ : ℝ → R2 → ℝ) (R : ℝ), SubstData S φ₀ Θ Ψ R →
    (∀ t ∈ S, ∀ x : R2, substZ φ₀ Θ Ψ t (-x) = -substZ φ₀ Θ Ψ t x) ∧
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (substZ φ₀ Θ Ψ z.1 z.2) i) (S ×ˢ univ)) ∧
    (∀ t ∈ S, ∀ x : R2, R < ‖x‖ → substZ φ₀ Θ Ψ t x = 0) ∧
    (∀ t ∈ S, ∀ x : R2, curl2 (substZ φ₀ Θ Ψ t) x = 0) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ substP φ₀ Θ Ψ z.1 z.2) (S ×ˢ univ) ∧
    EvenOn S (substP φ₀ Θ Ψ) ∧ (∀ t ∈ S, substP φ₀ Θ Ψ t 0 = 0) ∧
    (∀ t ∈ S, ∀ x : R2, ∀ i : Fin 2, pd i (substP φ₀ Θ Ψ t) x = -(substZ φ₀ Θ Ψ t x) i) ∧
    (∀ t ∈ S, ∀ x y : R2, R < ‖x‖ → R < ‖y‖ → substP φ₀ Θ Ψ t x = substP φ₀ Θ Ψ t y)

/-- Proposition 3.3 (d): with the forces `R_θ` and `f_u`, the fields `(Θ, u, p)` solve the forced
Boussinesq system with buoyancy constant `1`, `u` is divergence-free, and the vorticity solves
`∂_t ω + u · ∇ω = ∂₀Θ + curl f_u`. -/
@[expose] def SubstSolvesStatement : Prop :=
  ∀ (S : Set ℝ) (φ₀ : R2 → ℝ) (Θ Ψ : ℝ → R2 → ℝ) (R : ℝ), SubstData S φ₀ Θ Ψ R →
    ∀ t ∈ S, ∀ x : R2,
      pdt Θ t x + advect (substU Ψ t) (Θ t) x = Rtheta Θ Ψ t x ∧
      (∀ i : Fin 2,
        pdt (fun τ y ↦ (substU Ψ τ y) i) t x + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) i) x
            + pd i (substP φ₀ Θ Ψ t) x
          = Θ t x * (if i = 1 then 1 else 0) + (substFu φ₀ Θ Ψ t x) i) ∧
      div2 (substU Ψ t) x = 0 ∧
      pdt (substOmega Ψ) t x + advect (substU Ψ t) (substOmega Ψ t) x
        = pd 0 (Θ t) x + curl2 (substFu φ₀ Θ Ψ t) x

/-- Proposition 3.3 (e): explicit bounds of the space-time `C^k` norms of `u`, `ω`, `R_θ`, `R_ω`,
`f_u`, `Z` and `p` on the slab by norms of `Θ` and `Ψ` of order up to `k + 3` and by each other. All
these norms are finite when every norm of `Θ` and `Ψ` is finite. -/
@[expose] def SubstNormBoundsStatement : Prop :=
  ∀ (S : Set ℝ) (φ₀ : R2 → ℝ) (Θ Ψ : ℝ → R2 → ℝ) (R : ℝ), SubstData S φ₀ Θ Ψ R → ∀ k : ℕ,
    (∀ i : Fin 2, cnormST S k (fun t x ↦ (substU Ψ t x) i) ≤ cnormST S (k + 1) Ψ) ∧
    cnormST S k (substOmega Ψ) ≤ 2 * cnormST S (k + 2) Ψ ∧
    cnormST S k (Rtheta Θ Ψ)
      ≤ cnormST S (k + 1) Θ * (1 + (2 : ℝ≥0∞) ^ (k + 1) * cnormST S (k + 1) Ψ) ∧
    cnormST S k (Romega Θ Ψ)
      ≤ 2 * cnormST S (k + 3) Ψ * (1 + (2 : ℝ≥0∞) ^ (k + 1) * cnormST S (k + 1) Ψ)
          + cnormST S (k + 1) Θ ∧
    (∀ i : Fin 2, cnormST S k (fun t x ↦ (substFu φ₀ Θ Ψ t x) i)
      ≤ CkR φ₀ k R * cnormST S k (Romega Θ Ψ)) ∧
    (∀ i : Fin 2, cnormST S k (fun t x ↦ (substZ φ₀ Θ Ψ t x) i)
      ≤ cnormST S (k + 2) Ψ * (1 + (2 : ℝ≥0∞) ^ (k + 2) * cnormST S (k + 2) Ψ)
          + cnormST S k Θ + ⨆ j : Fin 2, cnormST S k (fun t x ↦ (substFu φ₀ Θ Ψ t x) j)) ∧
    cnormST S k (substP φ₀ Θ Ψ)
      ≤ (2 : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (R + 1)
          * ⨆ i : Fin 2, cnormST S k (fun t x ↦ (substZ φ₀ Θ Ψ t x) i) ∧
    ((∀ j : ℕ, cnormST S j Θ < (⊤ : ℝ≥0∞) ∧ cnormST S j Ψ < (⊤ : ℝ≥0∞)) →
      ∀ j : ℕ, (∀ i : Fin 2, cnormST S j (fun t x ↦ (substU Ψ t x) i) < (⊤ : ℝ≥0∞)) ∧
        cnormST S j (substOmega Ψ) < (⊤ : ℝ≥0∞) ∧ cnormST S j (Rtheta Θ Ψ) < (⊤ : ℝ≥0∞) ∧
        cnormST S j (Romega Θ Ψ) < (⊤ : ℝ≥0∞) ∧
        (∀ i : Fin 2, cnormST S j (fun t x ↦ (substFu φ₀ Θ Ψ t x) i) < (⊤ : ℝ≥0∞)) ∧
        (∀ i : Fin 2, cnormST S j (fun t x ↦ (substZ φ₀ Θ Ψ t x) i) < (⊤ : ℝ≥0∞)) ∧
        cnormST S j (substP φ₀ Θ Ψ) < (⊤ : ℝ≥0∞))

/-- Lemma 3.4: a smooth function on `[0, T) × ℝ²` whose derivatives of each order are bounded
extends to a smooth function on `[0, T] × ℝ²` with the same bounds, and at time `T` the extension
keeps oddness, evenness and vanishing outside a closed set. Two continuous extensions to
`[0, T] × ℝ²` agree. -/
@[expose] def SmoothExtensionStatement : Prop :=
  ∀ (T : ℝ) (g : ℝ × R2 → ℝ), 0 < T → ContDiffOn ℝ ∞ g (Ico 0 T ×ˢ univ) →
    (∀ k : ℕ, ∃ M : ℝ, ∀ z ∈ Ico 0 T ×ˢ (univ : Set R2),
      ‖iteratedFDerivWithin ℝ k g (Ico 0 T ×ˢ univ) z‖ ≤ M) →
    (∃ gbar : ℝ × R2 → ℝ, ContDiffOn ℝ ∞ gbar (Icc 0 T ×ˢ univ) ∧
      (∀ z ∈ Ico 0 T ×ˢ (univ : Set R2), gbar z = g z) ∧
      (∀ (k : ℕ) (M : ℝ), (∀ z ∈ Ico 0 T ×ˢ (univ : Set R2),
          ‖iteratedFDerivWithin ℝ k g (Ico 0 T ×ˢ univ) z‖ ≤ M) →
        ∀ z ∈ Icc 0 T ×ˢ (univ : Set R2), ‖iteratedFDerivWithin ℝ k gbar (Icc 0 T ×ˢ univ) z‖ ≤ M) ∧
      ((∀ t ∈ Ico 0 T, ∀ x : R2, g (t, -x) = -g (t, x)) → ∀ x : R2, gbar (T, -x) = -gbar (T, x)) ∧
      ((∀ t ∈ Ico 0 T, ∀ x : R2, g (t, -x) = g (t, x)) → ∀ x : R2, gbar (T, -x) = gbar (T, x)) ∧
      (∀ F : Set R2, IsClosed F → (∀ t ∈ Ico 0 T, ∀ x ∉ F, g (t, x) = 0) →
        ∀ x ∉ F, gbar (T, x) = 0)) ∧
    (∀ g₁ g₂ : ℝ × R2 → ℝ, ContinuousOn g₁ (Icc 0 T ×ˢ univ) → ContinuousOn g₂ (Icc 0 T ×ˢ univ) →
      (∀ z ∈ Ico 0 T ×ˢ (univ : Set R2), g₁ z = g z) →
      (∀ z ∈ Ico 0 T ×ˢ (univ : Set R2), g₂ z = g z) →
      ∀ z ∈ Icc 0 T ×ˢ (univ : Set R2), g₁ z = g₂ z)

end Planar

end AffineCore
