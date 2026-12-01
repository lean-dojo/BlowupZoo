/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
/-
Challenge.lean: the statement, over Mathlib alone, of the theorem
forced_boussinesq_affine_core_blowup on finite-time gradient blow-up, with bounded temperature,
of a forced classical solution of the two-dimensional inviscid Boussinesq system issuing from an
explicit odd initial temperature and zero initial velocity. The definitions in this file are
copies, under the same names and in the same order, of those of the proof development (the planar
layer of the supporting library, then the module AffineCore.Statement.External), so that this file
elaborates to the same constants with Mathlib as its only import. Solution.lean proves the theorem, and the
comparator checks that the two statements coincide. The final sorry is deliberate: this file is
the challenge side and only states the theorem.
-/
import Mathlib

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace ChainPlanar

/-- The Euclidean plane ℝ², realized as EuclideanSpace ℝ (Fin 2); its coordinates are indexed by
0 and 1 and written x₁, x₂ in prose, the direction of index 1 being the direction of gravity. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- The i-th standard basis vector of ℝ², for i ∈ {0, 1} corresponding to the coordinate
directions of x₁, x₂. -/
def e (i : Fin 2) : R2 := EuclideanSpace.single i (1 : ℝ)

/-- The partial derivative of a scalar function g : ℝ² → ℝ at the point x in the i-th coordinate
direction, defined as the Fréchet derivative of g at x evaluated at the i-th standard basis
vector; by convention this value is 0 at points where g is not differentiable. -/
def pd (i : Fin 2) (g : R2 → ℝ) (x : R2) : ℝ := fderiv ℝ g x (e i)

/-- The time derivative at time t, at a fixed spatial point x, of a time-dependent scalar function
g : ℝ → ℝ² → ℝ, defined as the derivative of τ ↦ g τ x within the half-line [0, ∞); at t = 0 this
is a one-sided (right) derivative, and by convention the value is 0 where the map is not
differentiable within [0, ∞). -/
def pdt (g : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ := derivWithin (fun τ => g τ x) (Ici 0) t

/-- The size of the gradient of a scalar function g : ℝ² → ℝ at the point x: the operator norm of
the Fréchet derivative of g at x (by convention this derivative, hence the value, is 0 where g
is not differentiable). -/
def gradSize (g : R2 → ℝ) (x : R2) : ℝ := ‖fderiv ℝ g x‖

/-- The rotated gradient ∇^⊥ψ = (−∂₂ψ, ∂₁ψ) of a scalar function ψ : ℝ² → ℝ at the point x, formed
from the partial derivatives pd: the vector whose component of index 0 is −∂₂ψ(x) and whose
component of index 1 is ∂₁ψ(x). -/
def perpGrad (ψ : R2 → ℝ) (x : R2) : R2 := -(pd 1 ψ x) • e 0 + (pd 0 ψ x) • e 1

/-- The planar curl (vorticity) ∂₁u₂ − ∂₂u₁ of a vector field u : ℝ² → ℝ² at the point x, formed
from the partial derivatives pd of the components of u. -/
def curl2 (u : R2 → R2) (x : R2) : ℝ :=
  pd 0 (fun y => (u y) 1) x - pd 1 (fun y => (u y) 0) x

/-- The divergence ∂₁u₁ + ∂₂u₂ of a vector field u : ℝ² → ℝ² at the point x, formed from the
partial derivatives pd. -/
def div2 (u : R2 → R2) (x : R2) : ℝ :=
  pd 0 (fun y => (u y) 0) x + pd 1 (fun y => (u y) 1) x

/-- The advective derivative (u · ∇)g at the point x of a scalar function g : ℝ² → ℝ along a vector
field u : ℝ² → ℝ², namely u₁(x) · ∂₁g(x) + u₂(x) · ∂₂g(x), formed from the partial derivatives
pd. -/
def advect (u : R2 → R2) (g : R2 → ℝ) (x : R2) : ℝ := (u x) 0 * pd 0 g x + (u x) 1 * pd 1 g x

/-- The parity class of a scalar field θ : ℝ² → ℝ and a vector field u : ℝ² → ℝ²: both are odd
under the reflection x ↦ −x, that is, θ(−x) = −θ(x) and u(−x) = −u(x) for every x. -/
def InClassP (θ : R2 → ℝ) (u : R2 → R2) : Prop :=
  (∀ x, θ (-x) = -θ x) ∧ (∀ x, u (-x) = -u x)

/-- The property that a function F : ℝ × E → ℝ, for a real normed space E and a time horizon T, is
an admissible smooth forcing term on the time interval [0, T): F is infinitely differentiable on
[0, T) × E; there is a radius R such that F(t, x) = 0 whenever t ∈ [0, T) and ‖x‖ > R (support
in a fixed ball, uniformly in time); and for every natural number k there is a constant M such
that the norm of the k-th iterated Fréchet derivative of F, taken within the set [0, T) × E, is
at most M at every point of [0, T) × E. -/
structure SmoothForce {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (F : ℝ × E → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ F (Ico 0 T ×ˢ univ)
  support : ∃ Rball : ℝ, ∀ t ∈ Ico 0 T, ∀ x : E, Rball < ‖x‖ → F (t, x) = 0
  bounded : ∀ k : ℕ, ∃ M : ℝ, ∀ z ∈ Ico 0 T ×ˢ (univ : Set E),
    ‖iteratedFDerivWithin ℝ k F (Ico 0 T ×ˢ univ) z‖ ≤ M

/-- The property that the triple (θ, p, u) is a classical solution on the time interval [0, T) of
the two-dimensional inviscid Boussinesq system with buoyancy constant κ, scalar forcing fθ and
vector forcing fu: the maps (t, x) ↦ θ(t, x), (t, x) ↦ u(t, x) and (t, x) ↦ p(t, x) are
infinitely differentiable on [0, T) × ℝ²; for every t ∈ [0, T) the velocity field u(t) is
divergence-free at every point of ℝ²; for every t ∈ [0, T) the fields u(t) and θ(t) are
square-integrable with respect to Lebesgue measure (finite energy); for every t ∈ [0, T) and
every x ∈ ℝ² the transport equation ∂ₜθ(t, x) + ((u(t) · ∇)θ(t))(x) = fθ(t, x) holds; and for
every t ∈ [0, T), every x ∈ ℝ² and every component index i (the two components being indexed
0, 1 in the Lean text and written with subscripts 1, 2 here), the momentum equation
∂ₜuᵢ(t, x) + ((u(t) · ∇)uᵢ(t))(x) + ∂ᵢp(t, x) = κ · θ(t, x) · δ_{i,2} + (fu)ᵢ(t, x) holds
pointwise (the buoyancy κθ acts in the direction of index 1, that is, of x₂), where the time
derivatives are taken within [0, ∞) (so one-sided at t = 0) and the spatial derivatives are the
partial derivatives pd. -/
structure ClassicalBoussinesq (κ T : ℝ) (θ p : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2)
    (fθ : ℝ → R2 → ℝ) : Prop where
  smoothθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 => θ z.1 z.2) (Ico 0 T ×ˢ univ)
  smoothu : ContDiffOn ℝ ∞ (fun z : ℝ × R2 => u z.1 z.2) (Ico 0 T ×ˢ univ)
  smoothp : ContDiffOn ℝ ∞ (fun z : ℝ × R2 => p z.1 z.2) (Ico 0 T ×ˢ univ)
  divFree : ∀ t ∈ Ico 0 T, ∀ x, div2 (u t) x = 0
  finiteEnergy : ∀ t ∈ Ico 0 T, MemLp (u t) 2 volume ∧ MemLp (θ t) 2 volume
  eqθ : ∀ t ∈ Ico 0 T, ∀ x, pdt θ t x + advect (u t) (θ t) x = fθ t x
  equ : ∀ t ∈ Ico 0 T, ∀ x, ∀ i : Fin 2,
    pdt (fun τ y => (u τ y) i) t x + advect (u t) (fun y => (u t y) i) x + pd i (p t) x
      = κ * θ t x * (if i = 1 then 1 else 0) + (fu t x) i

/-- The property that a pair (θ, u) of a scalar field and a velocity field belongs, with buoyancy
constant κ and forcing (fθ, fu), to a locally Lipschitz finite-energy class on the closed time
interval [0, T']: the map (t, x) ↦ (θ(t, x), u(t, x)) is locally Lipschitz on [0, T'] × ℝ²;
there is a constant M such that for every t ∈ [0, T'] the fields u(t) and θ(t) are
square-integrable and their L² norms with respect to Lebesgue measure are at most M; there is a
constant M such that for every t ∈ [0, T'] and every point x the operator norms of the Fréchet
derivatives of θ(t) and of u(t) at x are at most M (with the convention that these derivatives
are 0 where the field is not differentiable); for every t ∈ [0, T'] the field u(t) is
divergence-free at Lebesgue-almost every point; the transport equation
∂ₜθ + (u · ∇)θ = fθ holds at almost every point of [0, T'] × ℝ² with respect to Lebesgue measure
restricted to that slab (time derivative within [0, ∞), spatial derivatives pd); and u is a
weak solution of the forced momentum equation in the following sense: for every test field
φ : ℝ × ℝ² → ℝ² that is infinitely differentiable, has compact support, has topological support
contained in (0, T') × ℝ², and is divergence-free in its spatial variable at every point, the
integral over ℝ × ℝ² of ∑ᵢ ( uᵢ · ∂ₜφᵢ + ∑ⱼ uᵢ · uⱼ · ∂ⱼφᵢ + (κ · θ · δ_{i,2} + (fu)ᵢ) · φᵢ )
vanishes, where ∂ₜφᵢ is the ordinary time derivative and ∂ⱼφᵢ is the spatial partial
derivative pd. The integral is the Bochner integral with respect to Lebesgue measure on
ℝ × ℝ²; by the library's convention it takes the value 0 when the integrand is not integrable.
In this weak formulation, tested against divergence-free fields, the pressure does not
appear. -/
structure InLipschitzClass (κ T' : ℝ) (θ : ℝ → R2 → ℝ) (u : ℝ → R2 → R2)
    (fθ : ℝ → R2 → ℝ) (fu : ℝ → R2 → R2) : Prop where
  lip : LocallyLipschitzOn (Icc 0 T' ×ˢ univ) (fun z : ℝ × R2 => (θ z.1 z.2, u z.1 z.2))
  energy : ∃ M, ∀ t ∈ Icc 0 T', MemLp (u t) 2 volume ∧ MemLp (θ t) 2 volume ∧
    (eLpNorm (u t) 2 volume).toReal ≤ M ∧ (eLpNorm (θ t) 2 volume).toReal ≤ M
  gradBounded : ∃ M, ∀ t ∈ Icc 0 T', ∀ x, ‖fderiv ℝ (θ t) x‖ ≤ M ∧ ‖fderiv ℝ (u t) x‖ ≤ M
  divFree : ∀ t ∈ Icc 0 T', ∀ᵐ x ∂(volume : Measure R2), div2 (u t) x = 0
  solvesθAE : ∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 T' ×ˢ univ)),
    pdt θ z.1 z.2 + advect (u z.1) (θ z.1) z.2 = fθ z.1 z.2
  solvesuWeak : ∀ φ : ℝ × R2 → R2, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo 0 T' ×ˢ univ → (∀ z : ℝ × R2, div2 (fun y => φ (z.1, y)) z.2 = 0) →
    ∫ z : ℝ × R2, ∑ i : Fin 2,
      ( (u z.1 z.2) i * deriv (fun τ => (φ (τ, z.2)) i) z.1
        + ∑ j : Fin 2, (u z.1 z.2) i * (u z.1 z.2) j * pd j (fun y => (φ (z.1, y)) i) z.2
        + (κ * θ z.1 z.2 * (if i = 1 then 1 else 0) + (fu z.1 z.2) i) * (φ z) i ) = 0

end ChainPlanar

namespace AffineCore.External

open ChainPlanar

/-- The logarithmic kernel of the plane: G(z) = (2π)⁻¹ · log |z| for z ∈ ℝ² (by the library's
convention for the logarithm this is 0 at z = 0). -/
def Gfun (z : R2) : ℝ := (2 * π)⁻¹ * Real.log ‖z‖

/-- The logarithmic potential of a function F : ℝ² → ℝ at the point x: the Bochner integral over
y ∈ ℝ² of G(x − y) · F(y) with respect to Lebesgue measure, that is (2π)⁻¹ ∫ log |x − y| F(y) dy;
by the library's convention it is 0 when the integrand is not integrable. -/
def newtonPotential (F : R2 → ℝ) (x : R2) : ℝ := ∫ y, Gfun (x - y) * F y

/-- The Biot–Savart velocity of a scalar function ζ : ℝ² → ℝ: the rotated gradient
∇^⊥ = (−∂₂, ∂₁), in the sense of perpGrad, of the logarithmic potential of ζ. -/
def biotSavart (ζ : R2 → ℝ) : R2 → R2 := perpGrad (newtonPotential ζ)


/-- For a real number A₀, the natural number N₀ = ⌈(√A₀)/2⌉: the ceiling, taken in ℕ, of half the
real square root of A₀ (the square root being 0 for A₀ ≤ 0, and the ceiling in ℕ of a real
number r being the least natural number n with r ≤ n). For A₀ ≥ 1 one has N₀ ≥ 1. -/
def datumN0 (A₀ : ℝ) : ℕ := ⌈Real.sqrt A₀ / 2⌉₊

/-- The property that a function χ₀ : ℝ² → ℝ is an admissible cut-off for the initial datum: χ₀ is
infinitely differentiable on ℝ²; χ₀ has compact support; χ₀ is radial, in the sense that
χ₀(x) = χ₀(y) whenever |x| = |y|; and χ₀(x) = 1 for every x in the open ball of radius 2 about
the origin. -/
def IsRadialCutoff (χ₀ : R2 → ℝ) : Prop :=
  ContDiff ℝ ∞ χ₀ ∧ HasCompactSupport χ₀ ∧ (∀ x y : R2, ‖x‖ = ‖y‖ → χ₀ x = χ₀ y) ∧
    ∀ x : R2, ‖x‖ < 2 → χ₀ x = 1

/-- The initial temperature attached to a real number A₀ and a cut-off χ₀: the function
x ↦ −(A₀ / N₀) · sin(N₀ · x₂) · χ₀(x) on ℝ², where N₀ = datumN0 A₀ is regarded as a real number
and x₂ is the component of x of index 1 (the direction in which the buoyancy acts). It is odd
under x ↦ −x when χ₀ is radial, and its gradient at the origin is −A₀ times the basis vector of
index 1 when χ₀ = 1 near the origin. -/
def thetaIn (A₀ : ℝ) (χ₀ : R2 → ℝ) (x : R2) : ℝ :=
  -(A₀ / (datumN0 A₀ : ℝ)) * Real.sin ((datumN0 A₀ : ℝ) * x 1) * χ₀ x

/-- The initial velocity: the zero vector field on ℝ². -/
def uIn : R2 → R2 := fun _ => 0

/-- The precise statement of forced planar Boussinesq gradient blow-up from explicit data. The
proposition asserts: for every real number A₀ ≥ 1 and every function χ₀ : ℝ² → ℝ satisfying
IsRadialCutoff (infinitely differentiable, compactly supported, radial, equal to 1 on the open
ball of radius 2 about the origin), there exist a real number T > 0 and functions
θ, p, f_θ : ℝ → ℝ² → ℝ and u, f_u : ℝ → ℝ² → ℝ² (time first, then space) such that all of the
following hold.
1. (θ, p, u) is a classical solution on [0, T) of the two-dimensional inviscid Boussinesq system
with buoyancy constant 1 and forcing (f_θ, f_u), in the sense of ClassicalBoussinesq: θ, u, p
are jointly infinitely differentiable on [0, T) × ℝ²; for every t ∈ [0, T) the field u(t) is
divergence-free at every point and u(t), θ(t) are square-integrable; and at every
(t, x) ∈ [0, T) × ℝ² the equations ∂ₜθ + (u·∇)θ = f_θ and
∂ₜuᵢ + (u·∇)uᵢ + ∂ᵢp = θ·δ_{i,2} + (f_u)ᵢ hold, the time derivative being one-sided at t = 0
(the two components are indexed 0, 1 in the formal text and written with subscripts 1, 2 here;
the buoyancy θ acts on the second component).
2. For every t ∈ [0, T), θ(t) and u(t) are odd under x ↦ −x.
3. For every t ∈ [0, T), f_θ(t) and f_u(t) are odd under x ↦ −x.
4. For every T' with 0 < T' < T, the pair (θ, u) with the forcing (f_θ, f_u) belongs to the
finite-energy Lipschitz class InLipschitzClass with buoyancy constant 1 on [0, T'].
5. θ(0) has compact support.
6. u(0) has compact support.
7. θ(0) is the function thetaIn A₀ χ₀, that is θ(0, x) = −(A₀/N₀) sin(N₀ x₂) χ₀(x) with
N₀ = ⌈(√A₀)/2⌉.
8. u(0) is the zero field.
9. f_θ, and each of the two components of f_u, satisfies SmoothForce on [0, T): infinitely
differentiable on [0, T) × ℝ², spatially supported in a fixed ball, and with every iterated
derivative (taken within the slab) bounded on the slab by a constant depending on the order.
10. There is one radius R such that for every t ∈ [0, T) and every x with |x| > R:
θ(t, x) = 0, the planar curl of u(t) vanishes at x, f_θ(t, x) = 0 and f_u(t, x) = 0 (one fixed
ball carries the supports of the temperature, of the vorticity and of both forces at all
times).
11. For every t ∈ [0, T): the logarithmic potential newtonPotential of the planar curl of u(t)
(the function x ↦ ∫ (2π)⁻¹ log |x − y| · curl u(t)(y) dy) is differentiable on ℝ², and u(t, x)
equals biotSavart (curl u(t)) (x), its rotated gradient (−∂₂, ∂₁), for every x; that is, u is
recovered from its vorticity by the Biot–Savart law with the logarithmic kernel.
12. For every t ∈ [0, T), p(t, 0) = 0.
13. For every real M, for all τ < T sufficiently close to T there is a point x at which the norm
of the Fréchet derivative of θ(τ) (by convention 0 where θ(τ) is not differentiable) is at
least M; that is, the supremum norm of ∇θ(t) tends to +∞ as t ↑ T.
14. There is a constant M with |θ(τ, x)| ≤ M for every τ ∈ [0, T) and every x.
15. For every real M there are times τ < T arbitrarily close to T at which the planar curl of
u(τ) has absolute value at least M at some point; that is, the limes superior of the supremum
norm of the vorticity as t ↑ T is +∞.
16. For every T' with 0 < T' < T and every pair (θ', u') in InLipschitzClass with buoyancy
constant 1 on [0, T'], with the same forcing (f_θ, f_u) and with θ'(0) = θ(0), u'(0) = u(0), one
has θ'(t) = θ(t) and u'(t) = u(t) for every t ∈ [0, T']. -/
def ForcedBoussinesqBlowup : Prop :=
  ∀ A₀ : ℝ, 1 ≤ A₀ → ∀ χ₀ : R2 → ℝ, IsRadialCutoff χ₀ →
  ∃ (T : ℝ) (_ : 0 < T) (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2),
    ClassicalBoussinesq 1 T θ p u fu fθ ∧ (∀ t ∈ Ico 0 T, InClassP (θ t) (u t)) ∧
    (∀ t ∈ Ico 0 T, InClassP (fθ t) (fu t)) ∧
    (∀ T' < T, 0 < T' → InLipschitzClass 1 T' θ u fθ fu) ∧
    HasCompactSupport (θ 0) ∧ HasCompactSupport (u 0) ∧
    θ 0 = thetaIn A₀ χ₀ ∧ u 0 = uIn ∧
    SmoothForce T (fun z => fθ z.1 z.2) ∧ (∀ i : Fin 2, SmoothForce T (fun z => (fu z.1 z.2) i)) ∧
    (∃ R : ℝ, ∀ t ∈ Ico 0 T, ∀ x : R2, R < ‖x‖ →
        θ t x = 0 ∧ curl2 (u t) x = 0 ∧ fθ t x = 0 ∧ fu t x = 0) ∧
    (∀ t ∈ Ico 0 T, Differentiable ℝ (newtonPotential (curl2 (u t))) ∧
        ∀ x : R2, u t x = biotSavart (curl2 (u t)) x) ∧
    (∀ t ∈ Ico 0 T, p t 0 = 0) ∧
    (∀ M : ℝ, ∀ᶠ τ in 𝓝[<] T, ∃ x, gradSize (θ τ) x ≥ M) ∧
    (∃ M, ∀ τ ∈ Ico 0 T, ∀ x, |θ τ x| ≤ M) ∧
    (∀ M : ℝ, ∃ᶠ τ in 𝓝[<] T, ∃ x, |curl2 (u τ) x| ≥ M) ∧
    (∀ T' < T, 0 < T' → ∀ θ' u', InLipschitzClass 1 T' θ' u' fθ fu →
        θ' 0 = θ 0 → u' 0 = u 0 → ∀ t ∈ Icc 0 T', θ' t = θ t ∧ u' t = u t)

end AffineCore.External

/-- Finite-time gradient blow-up with bounded temperature for the forced two-dimensional inviscid
Boussinesq system, from explicit data. For every real A₀ ≥ 1 and every radial smooth compactly
supported cut-off χ₀ equal to 1 on the open ball of radius 2 about the origin, there exist a
finite time T > 0, forcing terms f_θ, f_u and a classical solution (θ, u, p) on [0, T) of the
Boussinesq system with buoyancy constant 1 such that: θ(t), u(t) and the forces are odd under
x ↦ −x at every time t ∈ [0, T); the initial temperature is −(A₀/N₀) sin(N₀ x₂) χ₀(x) with
N₀ = ⌈(√A₀)/2⌉ and the initial velocity is zero; the forces are smooth on [0, T) × ℝ² with
derivatives bounded order by order; one fixed ball contains the supports of θ(t), of the
vorticity curl u(t) and of both forces for every t ∈ [0, T); u(t) is the Biot–Savart velocity
of its vorticity through the logarithmic kernel; the pressure vanishes at the origin; the
temperature stays bounded on [0, T) × ℝ² while the supremum norm of its gradient tends to +∞ as
t ↑ T, and the supremum norm of the vorticity has limes superior +∞ as t ↑ T; and on every
[0, T'] with 0 < T' < T the pair (θ, u) belongs to the finite-energy Lipschitz class defined
with these forces (momentum equation in weak, pressure-free form) and is the only member of
that class with its initial values. The precise content of the theorem is the proposition
AffineCore.Theorem1_External. -/
theorem forced_boussinesq_affine_core_blowup : AffineCore.External.ForcedBoussinesqBlowup := by
  sorry
