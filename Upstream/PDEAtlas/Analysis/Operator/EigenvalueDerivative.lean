/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.GroupWithZero

/-!
# The derivative of an eigenvalue along a family of operators

## Motivation

An operator `A(s)` depends on a parameter `s` and has an eigenvalue `λ(s)` with eigenvector
`v(s)`. What is `λ'(0)`, when `A(0)` is not self-adjoint and may be unbounded?

## The idea

Let `w` be a left eigenvector of `A(0)`: `⟨w, A(0) x⟩ = λ(0) ⟨w, x⟩` for every `x` in the domain.
Pair the eigenvalue equation `A(s) v(s) = λ(s) v(s)` with `w` and subtract the left eigenvector
equation at the point `x = v(s)`. The result is exact, with no limit taken:

`(λ(s) - λ(0)) ⟨w, v(s)⟩ = ⟨w, (A(s) - A(0)) v(s)⟩`.

Divide by `s` and let `s → 0`. If `⟨w, v(s)⟩ → ⟨w, v(0)⟩` and the right side divided by `s` tends
to a number `c`, then `λ'(0) ⟨w, v(0)⟩ = c`. When the family is differentiable, `c` is
`⟨w, A'(0) v(0)⟩`. This is the Hellmann-Feynman formula for an operator that is not self-adjoint.

Only the pairings with `w` enter. So the statements are made for the numbers
`B s x = ⟨w, A(s) x⟩` and `ℓ x = ⟨w, x⟩`, with `x` in any set `X`. Nothing is assumed about `X`
in the first part: `X` stands for the domain of the operators, and `x ↦ B s x` need not be
continuous for any norm. This is the choice that lets an unbounded operator in.

The eigenvector is not differentiated. Its continuity at `s = 0`, tested against `w`, is all
that is used, and the differentiability of `λ` is then a conclusion when `⟨w, v(0)⟩ ≠ 0`.

## Main results

All statements hold for every nontrivially normed field `𝕜` of parameters and scalars, except
the last group, which is over `ℝ` (scope of each: all families with the stated properties).

* `eigenvalue_sub_mul_pairing`: the exact identity for the difference.
* `eigenvalue_deriv_mul_pairing`: `λ'(0) ⟨w, v(0)⟩ = c`, with `λ` differentiable at `0` and the
  two limits above.
* `hasDerivAt_eigenvalue_of_pairing`: if `⟨w, v(0)⟩ ≠ 0`, the two limits give that `λ` is
  differentiable at `0` with `λ'(0) = c / ⟨w, v(0)⟩`.
* `eigenvalue_deriv_mul_pairing_of_affine`, `hasDerivAt_eigenvalue_of_affine`: the case
  `A(s) = A₀ + s A₁`, where `c = ⟨w, A₁ v(0)⟩` and `A₀` is arbitrary.
* `eigenvalue_deriv_mul_pairing_of_hasDerivAt`, `hasDerivAt_eigenvalue_of_hasDerivAt`: the case
  of functionals `B s` on a normed space that are differentiable in the dual norm, with a
  continuous eigenvector.
* `deriv_pairing_eigen_eq`: for a differentiable eigenvector, the eigenvalue equation
  differentiated and paired,
  `⟨w, A'(0) v(0)⟩ + ⟨w, A(0) v'(0)⟩ = λ'(0) ⟨w, v(0)⟩ + λ(0) ⟨w, v'(0)⟩`.
* `eigenvalue_deriv_mul_inner`, `hasDerivAt_eigenvalue_inner`: operators `A s : X →L[ℝ] H` into a
  real inner product space, with the pairing `⟪w, ·⟫`.

## Relations

`NavierStokes.Nonuniqueness.Exact.Construction.hasDerivAt_eigenvalue` and `eigenvalue_derivative`
apply the affine case to the linearization of the self-similar Navier-Stokes equation, which
gives Appendix C of Hou, Wang and Yang. The proofs use `HasDerivAt.tendsto_slope_zero`,
`hasDerivAt_iff_tendsto_slope_zero`, `tendsto_nhds_unique` and, for the normed case,
`isBoundedBilinearMap_apply`.

## What stays open

Nothing here shows that an eigenvalue branch exists or is continuous. For a simple isolated
eigenvalue that is analytic perturbation theory (Kato), which is not formalized. The statements
are for one real or one field-valued parameter; a Fréchet derivative in a direction `g` is the
derivative along `s ↦ U + s g`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Section 5.1, p. 48, and Appendix C,
  pp. 73-74.
-/

@[expose] public section

namespace PDE.Analysis

open Filter Topology
open scoped InnerProductSpace

/-! ### Pairings on an arbitrary domain -/

section Pairing

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] {B : 𝕜 → X → 𝕜} {ℓ : X → 𝕜} {v : 𝕜 → X}
  {lambda : 𝕜 → 𝕜}

/-- **The exact identity behind the derivative of an eigenvalue.** Write `B s x` for
`⟨w, A(s) x⟩` and `ℓ x` for `⟨w, x⟩`. If `w` is a left eigenvector at `s = 0`, that is
`B 0 x = λ(0) ℓ x` for every `x`, and `v s` is an eigenvector at `s`, paired with `w`, that is
`B s (v s) = λ(s) ℓ (v s)`, then

`(λ(s) - λ(0)) ℓ (v s) = B s (v s) - B 0 (v s)`.

No limit is taken. The proof substitutes the two equations. -/
theorem eigenvalue_sub_mul_pairing (hleft : ∀ x, B 0 x = lambda 0 * ℓ x) {s : 𝕜}
    (hs : B s (v s) = lambda s * ℓ (v s)) :
    (lambda s - lambda 0) * ℓ (v s) = B s (v s) - B 0 (v s) := by
  rw [hs, hleft (v s), sub_mul]

/-- **The derivative of an eigenvalue, in pairings.** Write `B s x` for `⟨w, A(s) x⟩` and `ℓ x`
for `⟨w, x⟩`. Assume that `w` is a left eigenvector at `s = 0`, that the eigenvalue equation
paired with `w` holds for `s ≠ 0` near `0`, that `λ` has the derivative `λ'` at `0`, that
`ℓ (v s) → ℓ (v 0)`, and that the difference quotient `s⁻¹ (B s (v s) - B 0 (v s))` tends to `c`.
Then `λ' ℓ (v 0) = c`.

The domain `X` carries no structure, so the operators may be unbounded. The eigenvector is not
assumed differentiable. The proof divides `eigenvalue_sub_mul_pairing` by `s` and compares the
two limits. -/
theorem eigenvalue_deriv_mul_pairing {lam' c : 𝕜} (hleft : ∀ x, B 0 x = lambda 0 * ℓ x)
    (heq : ∀ᶠ s in 𝓝[≠] 0, B s (v s) = lambda s * ℓ (v s)) (hlam : HasDerivAt lambda lam' 0)
    (hℓ : Tendsto (fun s ↦ ℓ (v s)) (𝓝[≠] 0) (𝓝 (ℓ (v 0))))
    (hB : Tendsto (fun s ↦ s⁻¹ * (B s (v s) - B 0 (v s))) (𝓝[≠] 0) (𝓝 c)) :
    lam' * ℓ (v 0) = c := by
  -- the difference quotient of the eigenvalue
  have hslope : Tendsto (fun s ↦ s⁻¹ * (lambda s - lambda 0)) (𝓝[≠] 0) (𝓝 lam') := by
    simpa only [zero_add, smul_eq_mul] using hlam.tendsto_slope_zero
  -- the exact identity, divided by `s`
  have key : (fun s ↦ s⁻¹ * (lambda s - lambda 0) * ℓ (v s)) =ᶠ[𝓝[≠] 0]
      fun s ↦ s⁻¹ * (B s (v s) - B 0 (v s)) := by
    filter_upwards [heq] with s hs
    rw [mul_assoc, eigenvalue_sub_mul_pairing hleft hs]
  exact tendsto_nhds_unique ((hslope.mul hℓ).congr' key) hB

/-- **The eigenvalue is differentiable.** In the setting of `eigenvalue_deriv_mul_pairing`, do
not assume that `λ` is differentiable, and assume `ℓ (v 0) ≠ 0` instead, that is
`⟨w, v(0)⟩ ≠ 0`. Then `λ` has the derivative `c / ℓ (v 0)` at `0`.

So the continuity of `s ↦ ⟨w, v(s)⟩` at `0` and the limit of the difference quotient of the
operators are enough. The proof solves `eigenvalue_sub_mul_pairing` for the difference quotient
of `λ`, which is possible near `0` because `ℓ (v s) ≠ 0` there. -/
theorem hasDerivAt_eigenvalue_of_pairing {c : 𝕜} (hleft : ∀ x, B 0 x = lambda 0 * ℓ x)
    (heq : ∀ᶠ s in 𝓝[≠] 0, B s (v s) = lambda s * ℓ (v s))
    (hℓ : Tendsto (fun s ↦ ℓ (v s)) (𝓝[≠] 0) (𝓝 (ℓ (v 0)))) (h0 : ℓ (v 0) ≠ 0)
    (hB : Tendsto (fun s ↦ s⁻¹ * (B s (v s) - B 0 (v s))) (𝓝[≠] 0) (𝓝 c)) :
    HasDerivAt lambda (c / ℓ (v 0)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have key : (fun s ↦ s⁻¹ * (B s (v s) - B 0 (v s)) / ℓ (v s)) =ᶠ[𝓝[≠] 0]
      fun t ↦ t⁻¹ • (lambda (0 + t) - lambda 0) := by
    filter_upwards [heq, hℓ.eventually_ne h0] with s hs hne
    simp only [zero_add, smul_eq_mul]
    rw [← eigenvalue_sub_mul_pairing hleft hs, ← mul_assoc, mul_div_cancel_right₀ _ hne]
  exact (hB.div hℓ h0).congr' key

/-- For `s ≠ 0`, the difference quotient of the affine family `s ↦ a + s b` at `0` is `b`. -/
private theorem eventuallyEq_inv_mul_affine_sub (B₀ B₁ : X → 𝕜) (v : 𝕜 → X) :
    (fun s ↦ B₁ (v s)) =ᶠ[𝓝[≠] 0]
      fun s ↦ s⁻¹ * (B₀ (v s) + s * B₁ (v s) - (B₀ (v s) + 0 * B₁ (v s))) := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := hs
  rw [zero_mul, add_zero, add_sub_cancel_left, inv_mul_cancel_left₀ hs0]

/-- **An affine family of operators.** Let `A(s) = A₀ + s A₁`, and write `B₀ x = ⟨w, A₀ x⟩`,
`B₁ x = ⟨w, A₁ x⟩`, `ℓ x = ⟨w, x⟩`. Assume that `w` is a left eigenvector of `A₀`, that the
eigenvalue equation paired with `w` holds for `s ≠ 0` near `0`, that `λ` has the derivative `λ'`
at `0`, and that `ℓ (v s) → ℓ (v 0)` and `B₁ (v s) → B₁ (v 0)`. Then `λ' ℓ (v 0) = B₁ (v 0)`,
that is `λ'(0) ⟨w, v(0)⟩ = ⟨w, A₁ v(0)⟩`.

Nothing is assumed about `B₀`. So `A₀` may be unbounded, and only the perturbation `A₁` has to
be continuous along the eigenvector branch. This is `eigenvalue_deriv_mul_pairing`, where the
difference quotient is `B₁ (v s)` exactly. -/
theorem eigenvalue_deriv_mul_pairing_of_affine {B₀ B₁ : X → 𝕜} {lam' : 𝕜}
    (hleft : ∀ x, B₀ x = lambda 0 * ℓ x)
    (heq : ∀ᶠ s in 𝓝[≠] 0, B₀ (v s) + s * B₁ (v s) = lambda s * ℓ (v s))
    (hlam : HasDerivAt lambda lam' 0)
    (hℓ : Tendsto (fun s ↦ ℓ (v s)) (𝓝[≠] 0) (𝓝 (ℓ (v 0))))
    (hB₁ : Tendsto (fun s ↦ B₁ (v s)) (𝓝[≠] 0) (𝓝 (B₁ (v 0)))) :
    lam' * ℓ (v 0) = B₁ (v 0) :=
  eigenvalue_deriv_mul_pairing (B := fun s x ↦ B₀ x + s * B₁ x)
    (fun x ↦ by simpa only [zero_mul, add_zero] using hleft x) heq hlam hℓ
    (hB₁.congr' (eventuallyEq_inv_mul_affine_sub B₀ B₁ v))

/-- **An affine family: the eigenvalue is differentiable.** In the setting of
`eigenvalue_deriv_mul_pairing_of_affine`, do not assume that `λ` is differentiable, and assume
`ℓ (v 0) ≠ 0`. Then `λ` has the derivative `B₁ (v 0) / ℓ (v 0)` at `0`, that is
`λ'(0) = ⟨w, A₁ v(0)⟩ / ⟨w, v(0)⟩`. This is `hasDerivAt_eigenvalue_of_pairing`. -/
theorem hasDerivAt_eigenvalue_of_affine {B₀ B₁ : X → 𝕜} (hleft : ∀ x, B₀ x = lambda 0 * ℓ x)
    (heq : ∀ᶠ s in 𝓝[≠] 0, B₀ (v s) + s * B₁ (v s) = lambda s * ℓ (v s))
    (hℓ : Tendsto (fun s ↦ ℓ (v s)) (𝓝[≠] 0) (𝓝 (ℓ (v 0)))) (h0 : ℓ (v 0) ≠ 0)
    (hB₁ : Tendsto (fun s ↦ B₁ (v s)) (𝓝[≠] 0) (𝓝 (B₁ (v 0)))) :
    HasDerivAt lambda (B₁ (v 0) / ℓ (v 0)) 0 :=
  hasDerivAt_eigenvalue_of_pairing (B := fun s x ↦ B₀ x + s * B₁ x)
    (fun x ↦ by simpa only [zero_mul, add_zero] using hleft x) heq hℓ h0
    (hB₁.congr' (eventuallyEq_inv_mul_affine_sub B₀ B₁ v))

end Pairing

/-! ### Functionals on a normed domain -/

section Normed

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {B : 𝕜 → StrongDual 𝕜 X} {B' ℓ : StrongDual 𝕜 X} {v : 𝕜 → X} {lambda : 𝕜 → 𝕜}

/-- If the functionals `B s` have the derivative `B'` at `s = 0` in the dual norm and `v` is
continuous at `0`, then `s⁻¹ (B s (v s) - B 0 (v s)) → B' (v 0)`: the difference quotient of the
family, taken on the moving vector `v s`, tends to the derivative on `v 0`. The proof is the
joint continuity of `(f, x) ↦ f x`. -/
theorem tendsto_inv_mul_apply_sub (hB : HasDerivAt B B' 0) (hv : ContinuousAt v 0) :
    Tendsto (fun s ↦ s⁻¹ * (B s (v s) - B 0 (v s))) (𝓝[≠] 0) (𝓝 (B' (v 0))) := by
  have hS : Tendsto (fun s ↦ s⁻¹ • (B s - B 0)) (𝓝[≠] 0) (𝓝 B') := by
    simpa only [zero_add] using hB.tendsto_slope_zero
  have hv' : Tendsto v (𝓝[≠] 0) (𝓝 (v 0)) := hv.tendsto.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun s ↦ (s⁻¹ • (B s - B 0)) (v s)) (𝓝[≠] 0) (𝓝 (B' (v 0))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (B', v 0)).comp (hS.prodMk_nhds hv')
  refine h.congr fun s ↦ ?_
  rw [smul_apply, sub_apply, smul_eq_mul]

/-- **The derivative of an eigenvalue for functionals on a normed domain.** Let `X` be a normed
space, for instance the domain of an unbounded operator with its graph norm. Let `B s` and `ℓ`
be continuous functionals on `X`, with `B s x = ⟨w, A(s) x⟩` and `ℓ x = ⟨w, x⟩` in mind. Assume
that `w` is a left eigenvector at `s = 0`, that the paired eigenvalue equation holds for `s ≠ 0`
near `0`, that `λ` has the derivative `λ'` and `s ↦ B s` the derivative `B'` at `0`, and that
`v` is continuous at `0`. Then `λ' ℓ (v 0) = B' (v 0)`, that is
`λ'(0) ⟨w, v(0)⟩ = ⟨w, A'(0) v(0)⟩`.

A differentiable eigenvector, as in a formal derivation, is in particular continuous. The
proof is `eigenvalue_deriv_mul_pairing` with the limit `tendsto_inv_mul_apply_sub`. -/
theorem eigenvalue_deriv_mul_pairing_of_hasDerivAt {lam' : 𝕜}
    (hleft : ∀ x, B 0 x = lambda 0 * ℓ x)
    (heq : ∀ᶠ s in 𝓝[≠] 0, B s (v s) = lambda s * ℓ (v s)) (hlam : HasDerivAt lambda lam' 0)
    (hB : HasDerivAt B B' 0) (hv : ContinuousAt v 0) : lam' * ℓ (v 0) = B' (v 0) :=
  eigenvalue_deriv_mul_pairing (B := fun s x ↦ B s x) (ℓ := fun x ↦ ℓ x) hleft heq hlam
    ((ℓ.continuous.continuousAt.comp hv).tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_inv_mul_apply_sub hB hv)

/-- **The eigenvalue is differentiable, for functionals on a normed domain.** In the setting of
`eigenvalue_deriv_mul_pairing_of_hasDerivAt`, do not assume that `λ` is differentiable, and
assume `ℓ (v 0) ≠ 0`. Then `λ` has the derivative `B' (v 0) / ℓ (v 0)` at `0`, that is
`λ'(0) = ⟨w, A'(0) v(0)⟩ / ⟨w, v(0)⟩`. -/
theorem hasDerivAt_eigenvalue_of_hasDerivAt (hleft : ∀ x, B 0 x = lambda 0 * ℓ x)
    (heq : ∀ᶠ s in 𝓝[≠] 0, B s (v s) = lambda s * ℓ (v s)) (hB : HasDerivAt B B' 0)
    (hv : ContinuousAt v 0) (h0 : ℓ (v 0) ≠ 0) :
    HasDerivAt lambda (B' (v 0) / ℓ (v 0)) 0 :=
  hasDerivAt_eigenvalue_of_pairing (B := fun s x ↦ B s x) (ℓ := fun x ↦ ℓ x) hleft heq
    ((ℓ.continuous.continuousAt.comp hv).tendsto.mono_left nhdsWithin_le_nhds) h0
    (tendsto_inv_mul_apply_sub hB hv)

/-- **The eigenvalue equation, differentiated and paired.** Let the functionals `B s`, the
vector `v s` and the number `λ(s)` be differentiable at `s = 0`, with derivatives `B'`, `v'` and
`λ'`, and let `B s (v s) = λ(s) ℓ (v s)` for `s` near `0`. Then

`B' (v 0) + B 0 v' = λ' ℓ (v 0) + λ(0) ℓ v'`.

With `B s x = ⟨w, A(s) x⟩` and `ℓ x = ⟨w, x⟩` this is
`⟨w, A'(0) v(0)⟩ + ⟨w, A(0) v'(0)⟩ = λ'(0) ⟨w, v(0)⟩ + λ(0) ⟨w, v'(0)⟩`, the first step of a
derivation that differentiates the eigenvector. No left eigenvector is used. The proof is the
product rule on both sides and the uniqueness of the derivative. -/
theorem deriv_pairing_eigen_eq {lam' : 𝕜} {v' : X}
    (heq : ∀ᶠ s in 𝓝 0, B s (v s) = lambda s * ℓ (v s)) (hlam : HasDerivAt lambda lam' 0)
    (hB : HasDerivAt B B' 0) (hv : HasDerivAt v v' 0) :
    B' (v 0) + B 0 v' = lam' * ℓ (v 0) + lambda 0 * ℓ v' := by
  have h1 : HasDerivAt (fun s ↦ B s (v s)) (B' (v 0) + B 0 v') 0 := hB.clm_apply hv
  have h2 : HasDerivAt (fun s ↦ lambda s * ℓ (v s)) (lam' * ℓ (v 0) + lambda 0 * ℓ v') 0 :=
    hlam.mul (HasFDerivAt.comp_hasDerivAt (0 : 𝕜) ℓ.hasFDerivAt hv)
  exact h1.unique (h2.congr_of_eventuallyEq heq)

end Normed

/-! ### Operators into a real inner product space -/

section InnerProduct

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {A : ℝ → X →L[ℝ] H} {A' j : X →L[ℝ] H} {v : ℝ → X} {lambda : ℝ → ℝ}
  {w : H}

/-- The paired family `s ↦ ⟪w, A s ·⟫` is differentiable in the dual norm when `s ↦ A s` is
differentiable in the operator norm. -/
private theorem hasDerivAt_innerSL_comp (hA : HasDerivAt A A' 0) :
    HasDerivAt (fun s ↦ (innerSL ℝ w).comp (A s)) ((innerSL ℝ w).comp A') 0 :=
  HasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (ContinuousLinearMap.compL ℝ X H ℝ (innerSL ℝ w)).hasFDerivAt hA

/-- The eigenvalue equation in `H`, paired with `w`. -/
private theorem eventually_inner_eigen (heq : ∀ᶠ s in 𝓝[≠] 0, A s (v s) = lambda s • j (v s)) :
    ∀ᶠ s in 𝓝[≠] 0,
      ((innerSL ℝ w).comp (A s)) (v s) = lambda s * ((innerSL ℝ w).comp j) (v s) := by
  filter_upwards [heq] with s hs
  change ⟪w, A s (v s)⟫_ℝ = lambda s * ⟪w, j (v s)⟫_ℝ
  rw [hs, real_inner_smul_right]

/-- **The Hellmann-Feynman formula for an operator that is not self-adjoint.** Let `X` be a
normed space (the domain), `H` a real inner product space, `j : X → H` the inclusion and
`A s : X → H` bounded operators with the derivative `A'` at `s = 0` in the operator norm. Let
`A s (v s) = λ(s) j (v s)` for `s ≠ 0` near `0`, with `v` continuous at `0` and `λ` differentiable
at `0` with derivative `λ'`. Let `w` be a left eigenvector at `s = 0`:
`⟪w, A 0 x⟫ = λ(0) ⟪w, j x⟫` for all `x`. Then

`λ' ⟪w, j (v 0)⟫ = ⟪w, A' (v 0)⟫`.

An unbounded operator on `H` enters with `X` its domain under the graph norm. This is
`eigenvalue_deriv_mul_pairing_of_hasDerivAt` for the functionals `⟪w, A s ·⟫` and `⟪w, j ·⟫`. -/
theorem eigenvalue_deriv_mul_inner {lam' : ℝ}
    (hleft : ∀ x, ⟪w, A 0 x⟫_ℝ = lambda 0 * ⟪w, j x⟫_ℝ)
    (heq : ∀ᶠ s in 𝓝[≠] 0, A s (v s) = lambda s • j (v s)) (hlam : HasDerivAt lambda lam' 0)
    (hA : HasDerivAt A A' 0) (hv : ContinuousAt v 0) :
    lam' * ⟪w, j (v 0)⟫_ℝ = ⟪w, A' (v 0)⟫_ℝ :=
  eigenvalue_deriv_mul_pairing_of_hasDerivAt (B := fun s ↦ (innerSL ℝ w).comp (A s))
    (B' := (innerSL ℝ w).comp A') (ℓ := (innerSL ℝ w).comp j) hleft (eventually_inner_eigen heq)
    hlam (hasDerivAt_innerSL_comp hA) hv

/-- **The Hellmann-Feynman formula: the eigenvalue is differentiable.** In the setting of
`eigenvalue_deriv_mul_inner`, do not assume that `λ` is differentiable, and assume
`⟪w, j (v 0)⟫ ≠ 0`. Then `λ` has the derivative `⟪w, A' (v 0)⟫ / ⟪w, j (v 0)⟫` at `0`. -/
theorem hasDerivAt_eigenvalue_inner (hleft : ∀ x, ⟪w, A 0 x⟫_ℝ = lambda 0 * ⟪w, j x⟫_ℝ)
    (heq : ∀ᶠ s in 𝓝[≠] 0, A s (v s) = lambda s • j (v s)) (hA : HasDerivAt A A' 0)
    (hv : ContinuousAt v 0) (h0 : ⟪w, j (v 0)⟫_ℝ ≠ 0) :
    HasDerivAt lambda (⟪w, A' (v 0)⟫_ℝ / ⟪w, j (v 0)⟫_ℝ) 0 :=
  hasDerivAt_eigenvalue_of_hasDerivAt (B := fun s ↦ (innerSL ℝ w).comp (A s))
    (B' := (innerSL ℝ w).comp A') (ℓ := (innerSL ℝ w).comp j) hleft (eventually_inner_eigen heq)
    (hasDerivAt_innerSL_comp hA) hv h0

end InnerProduct

end PDE.Analysis
