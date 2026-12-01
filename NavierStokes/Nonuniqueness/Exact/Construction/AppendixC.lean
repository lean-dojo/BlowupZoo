/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Operator.EigenvalueDerivative
public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.GraphLinearizationCoefficient
public import PDE.Fluid.NavierStokes.Selfsimilar.GraphConvection
public import PDE.Fluid.NavierStokes.Selfsimilar.GraphWeakForm
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Section 5.1 and Appendix C: the gradient of the eigenvalue

## Motivation

Section 5.1 of arXiv:2509.25116v3 (pp. 48-49) lowers the eigenvalue `λ(Ũ)` of `-L(Ũ)` by a
gradient descent in the profile `Ũ`. Which function is the gradient `δλ/δŨ`, and what does its
derivation in Appendix C (pp. 73-74) use?

## The idea

The operator `L(Ũ) = L_Ũ` of (1.9) is taken in weak form. PDEAtlas has `-L(Ũ)` as
`DilationTestSpace.linearization b`, with `b` the class of `Ũ` in `L∞` and with values in the
dual of the energy space `E`, the closed span of the test fields. For the divergence-free test
fields this is the form with the Leray projection `Π`: a pairing with a divergence-free field
does not see `Π`.

Move the profile along `s ↦ Ũ + s g`, with `g` bounded. The operator is affine in the profile,
`-L(Ũ + s g) = -L(Ũ) + s C_g`, where `C_g(v, w) = ⟨Π(g·∇v + v·∇g), w⟩` is the convection form.
So `δL(Ũ) g v = -Π(g·∇v + v·∇g)` is exact, which is the fifth display of Appendix C.

Let `-L(Ũ + s g) v^r(s) = λ(s) v^r(s)` and let `v^l` be a left eigenvector at `s = 0`. Appendix C
differentiates this equation, pairs it with `v^l` and cancels the terms with `δv^r` by the
adjoint equation. The four displays are proved here in that order, for a branch `v^r(s)` that is
differentiable in `H¹` with its derivative in the graph domain. The differentiated equation is
an identity in `E*`: it is first proved against test fields, where every term is continuous in
`H¹`, and both sides are continuous functionals on `E`.

The result needs less than the derivation. Subtracting the adjoint equation from the paired
eigenvalue equation gives `(λ(s) - λ(0)) ⟨v^l, v^r(s)⟩ = s C_g(v^r(s), v^l)` with no limit taken.
So a branch that is only continuous in `H¹` at `s = 0` already has a differentiable eigenvalue,
with the same formula (`hasDerivAt_eigenvalue`).

Last, for a divergence-free `v^r` the convection form is
`C_g(v^r, v^l) = ⟨g·∇v^r, v^l⟩ - ⟨v^r·∇v^l, g⟩ = ∫ g · (v^l·∇ᵀv^r - v^r·∇v^l)`, which is (5.1).

## Main results

All statements are for every dimension `n`, every dilation invariant space `T` of test fields,
every coefficient `b` and direction `γ` with components in `L∞`, and every branch with the
stated properties (scope: all), unless a divergence-free field is required.

* `IsRightEigenvector`, `IsLeftEigenvector`: the two equations of p. 48.
* `variationPairing`, `hasDerivAt_pairing_linearization`: `⟨w, δL(Ũ) g v⟩` and the fifth display
  of Appendix C.
* `differentiated_eigen_equation`, `differentiated_eigen_equation_paired`,
  `adjoint_cancellation`: the first three displays of Appendix C.
* `eigenvalue_derivative`: the fourth display, `δλ g = -⟨v^l, δL g v^r⟩ / ⟨v^l, v^r⟩`, which is
  also the Hellmann-Feynman display of p. 48.
* `hasDerivAt_eigenvalue`: the same formula for a continuous branch, with the differentiability
  of `λ` as a conclusion.
* `eigenvalue_derivative_transport`, `transport_pairing_eq_by_parts`,
  `eigenvalue_derivative_by_parts`: the last display of Appendix C (the second and third for
  divergence-free `v^r`).
* `eigenvalue_gradient`, `eigenvalue_gradient_solenoidal`: (5.1),
  `δλ g = ∫ g · (v^l·∇ᵀv^r - v^r·∇v^l) / ⟨v^l, v^r⟩` (divergence-free `v^r`; automatic for the
  divergence-free test fields).
* `tangentSpace`: the space `T_Ū = {g : div g = 0, L(Ū) g = 0}` of p. 49.

## Relations

The abstract statement is `PDE.Analysis.hasDerivAt_eigenvalue_of_affine`. The dependence on the
coefficient is `DilationTestSpace.linearization_add_smul_apply`, and the integral form is
`integral_coeff_mul_convectionGradient`. `IsRightEigenvector.weakEigenEquation` and
`weakEigenEquation_zero_of_mem_tangentSpace` link the two definitions to
`NavierStokes.Nonuniqueness.WeakEigenEquation` of level 8, with `μ = -λ` and `μ = 0`.
`convectionForm_eq_sum_inner` gives the form with `g·∇v + v·∇g` for a direction in `W^{1,∞}`.

## What stays open

The paper assumes that `λ(Ũ)` is real, algebraically simple and isolated, and derives the
gradient formally. Nothing here proves that a branch `λ(s)`, `v^r(s)` exists or is continuous:
that is perturbation theory for a non-self-adjoint operator with an unbounded drift, which the
paper does not do. The existence of the left eigenvector is a hypothesis, as in the paper.

The tangent space is defined inside the energy space. An increment that changes the far-field
datum `A` decays like `1/|x|` and is not in `L²(ℝ³)`, so it is a direction `γ` of the theorems
here and not an element of `tangentSpace`.

The following steps of Section 5.1 make no mathematical claim and have no Lean counterpart.
They are recorded as provenance of the candidate: the constraints (5.2) `‖∇²A‖_∞ ≤ γ_U` and
(5.3) `λ_max(-Q^A_s) ≤ γ_U` on the datum, the convex problem
`min ‖g_n + k_n δλ/δŨ‖_{L²}` over `T_{Ū_n}` under (5.2) and (5.3), the Barzilai-Borwein step
size `k_n`, the projection of `Ū_n + g_n` onto the solution set by Newton steps on the finite
element system, and the stopping rule `λ < -0.1` with `γ_U` increased otherwise.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Section 5.1, pp. 48-49, and
  Appendix C, pp. 73-74.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact.Construction

open NavierStokes.Selfsimilar NavierStokes.Stationary
open PDE.Analysis.Evolution (restrictForm restrictForm_apply)

variable {n : ℕ}

local notation "H" => PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))

/-! ### The setting of p. 48 -/

/-- **Section 5.1, p. 48: the right eigenvector.** "`-L(Ũ) v^r(Ũ) = λ(Ũ) v^r(Ũ)`", in weak
form: `v` is in the graph domain and `⟨-L(Ũ) v, φ⟩ = λ ∫ v·φ` for every `φ` in the energy
space. Here `T.linearization b` is the paper's `-L(Ũ)` with `b` the class of `Ũ`, since
PDEAtlas takes the linearization with the sign opposite to (1.9). -/
def IsRightEigenvector (T : DilationTestSpace n) (b : Fin n → DerivLp n ∞ univ) (lam : ℝ)
    (v : T.graphDomain) : Prop :=
  T.linearization b v = lam • T.l2Form (v : T.space)

/-- **Section 5.1, p. 48: the left eigenvector.** "`(-L(Ũ))* v^l(Ũ) = λ(Ũ) v^l(Ũ)`", read as
the adjoint equation tested on the domain: `⟨-L(Ũ) h, w⟩ = λ ⟨h, w⟩` for every `h` in the graph
domain, with `w` in the energy space. -/
def IsLeftEigenvector (T : DilationTestSpace n) (b : Fin n → DerivLp n ∞ univ) (lam : ℝ)
    (w : T.space) : Prop :=
  ∀ h : T.graphDomain, T.linearization b h w = lam * massPairing ((h : T.space) : H) (w : H)

/-- A right eigenvector for the divergence-free test fields of `ℝ³` is a weak eigenfunction in
the sense of level 8: `WeakEigenEquation U (-λ) v`, when `b` is the class of `U`. The sign is
that of (1.12), where `λ̃ = -μ`. This is `weakEigenEquation_of_linearization_eq`. -/
theorem IsRightEigenvector.weakEigenEquation {U : ℝ^3 → ℝ^3} {b : Fin 3 → DerivLp 3 ∞ univ}
    (hb : ∀ i, (b i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ U x i) {lam : ℝ}
    {v : (solenoidalTestSpace 3).graphDomain}
    (hv : IsRightEigenvector (solenoidalTestSpace 3) b lam v) :
    NavierStokes.Nonuniqueness.WeakEigenEquation U (-lam)
      ((v : (solenoidalTestSpace 3).space) : _) := by
  have hv' : (solenoidalTestSpace 3).linearization b v =
      lam • (solenoidalTestSpace 3).l2Form (v : (solenoidalTestSpace 3).space) := hv
  refine weakEigenEquation_of_linearization_eq U b hb ?_
  rw [hv', ← add_smul, add_neg_cancel, zero_smul]

/-! ### The variation of the operator: the fifth display of Appendix C -/

/-- **Appendix C, p. 74: the pairing with `δL(Ũ) g`.** The number `⟨w, (δL(Ũ)/δŨ) g v⟩` for
the direction `g` with class `γ`, where "`(δL(Ũ)/δŨ) g v^r = -Π(g·∇v^r + v^r·∇g)`". In weak form
it is minus the convection form with coefficient `γ`. That it is the derivative of
`s ↦ ⟨w, L(Ũ + s g) v⟩` is `hasDerivAt_pairing_linearization`. -/
def variationPairing (γ : Fin n → DerivLp n ∞ univ) (v w : H) : ℝ :=
  -convectionForm γ v w

/-- **Appendix C, p. 74, fifth display, and p. 48:** "`∂L(δU) := -Π((δU)·∇(·) + (·)·∇(δU))`".
For `h` in the graph domain and `φ` in the energy space, the function
`s ↦ ⟨φ, L(Ũ + s g) h⟩ = -(T.linearization (b + s • γ) h φ)` has the derivative
`variationPairing γ h φ` at `s = 0`. The function is affine in `s`, by
`DilationTestSpace.linearization_add_smul_apply`, so no smallness enters. -/
theorem hasDerivAt_pairing_linearization (T : DilationTestSpace n)
    (b γ : Fin n → DerivLp n ∞ univ) (h : T.graphDomain) (φ : T.space) :
    HasDerivAt (fun s : ℝ ↦ -(T.linearization (b + s • γ) h φ))
      (variationPairing γ ((h : T.space) : H) (φ : H)) 0 := by
  have hfun : (fun s : ℝ ↦ -(T.linearization (b + s • γ) h φ)) = fun s ↦
      -(T.linearization b h φ) + s * variationPairing γ ((h : T.space) : H) (φ : H) := by
    funext s
    rw [T.linearization_add_smul_apply, variationPairing]
    ring
  have hd := ((hasDerivAt_id' (0 : ℝ)).mul_const
    (variationPairing γ ((h : T.space) : H) (φ : H))).const_add (-(T.linearization b h φ))
  rw [one_mul] at hd
  rw [hfun]
  exact hd

/-! ### The derivation as printed: the first four displays of Appendix C -/

/-- **Appendix C, p. 73, first display.** "We derive the gradient of `λ(Ũ)` by differentiating
the eigenvalue equation with respect to `Ũ`:
`-(δL(Ũ)/δŨ) g v^r - L(Ũ) (δv^r/δŨ) g = (δλ/δŨ) g v^r + λ (δv^r/δŨ) g`."

Let `vr s` be a right eigenvector of `-L(Ũ + s g)` with eigenvalue `lam s` for `s` near `0`. Let
`lam` have the derivative `lam'` at `0`, and let `vr` have the derivative `vr'` at `0` in the
`H¹` norm, with `vr'` in the graph domain. These are the assumptions of the formal derivation.
Then the identity holds in the dual of the energy space, with `-δL g v^r` the convection form of
`γ` at `vr 0`.

The proof tests against a test field `φ`. There each term is a continuous functional of the
branch in `H¹`, so both sides of the tested eigenvalue equation can be differentiated, and the
derivatives agree. Both sides of the claim are continuous functionals on the energy space, so
they are equal once they agree on the test fields (`DilationTestSpace.ext_point`). -/
theorem differentiated_eigen_equation (T : DilationTestSpace n)
    {b γ : Fin n → DerivLp n ∞ univ} {lam : ℝ → ℝ} {lam' : ℝ} {vr : ℝ → T.graphDomain}
    {vr' : T.graphDomain}
    (hr : ∀ᶠ s in 𝓝 0, IsRightEigenvector T (b + s • γ) (lam s) (vr s))
    (hlam : HasDerivAt lam lam' 0)
    (hvr : HasDerivAt (fun s ↦ ((vr s : T.space) : H)) ((vr' : T.space) : H) 0)
    :
    restrictForm T.space (convectionForm γ) (vr 0 : T.space) + T.linearization b vr' =
      lam' • T.l2Form (vr 0 : T.space) + lam 0 • T.l2Form (vr' : T.space) := by
  refine T.ext_point fun φ ↦ ?_
  -- the branch as a curve in vector `H¹`
  have hu : HasDerivAt (fun s ↦ ((vr s : T.space) : H)) ((vr' : T.space) : H) 0 := hvr
  -- the four tested quantities along the branch
  have hp : HasDerivAt (fun s ↦ boundedPart b ((vr s : T.space) : H) (T.toH1 φ))
      (boundedPart b ((vr' : T.space) : H) (T.toH1 φ)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) ((boundedPart b).flip (T.toH1 φ)).hasFDerivAt hu
  have hd : HasDerivAt (fun s ↦ T.driftAt φ ((vr s : T.space) : H))
      (T.driftAt φ ((vr' : T.space) : H)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (T.driftAt φ).hasFDerivAt hu
  have hg : HasDerivAt (fun s ↦ convectionForm γ ((vr s : T.space) : H) (T.toH1 φ))
      (convectionForm γ ((vr' : T.space) : H) (T.toH1 φ)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) ((convectionForm γ).flip (T.toH1 φ)).hasFDerivAt hu
  have hm : HasDerivAt (fun s ↦ massPairing ((vr s : T.space) : H) (T.toH1 φ))
      (massPairing ((vr' : T.space) : H) (T.toH1 φ)) 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (massForm.flip (T.toH1 φ)).hasFDerivAt hu
    simpa only [Function.comp_def, ContinuousLinearMap.flip_apply, massForm_apply] using h
  -- the two sides of the tested eigenvalue equation and their derivatives
  have hL : HasDerivAt (fun s ↦ boundedPart b ((vr s : T.space) : H) (T.toH1 φ) -
        (1 / 2) * T.driftAt φ ((vr s : T.space) : H) +
          s * convectionForm γ ((vr s : T.space) : H) (T.toH1 φ))
      (boundedPart b ((vr' : T.space) : H) (T.toH1 φ) -
        (1 / 2) * T.driftAt φ ((vr' : T.space) : H) +
          (1 * convectionForm γ ((vr 0 : T.space) : H) (T.toH1 φ) +
            0 * convectionForm γ ((vr' : T.space) : H) (T.toH1 φ))) 0 :=
    (hp.sub (hd.const_mul (1 / 2))).add ((hasDerivAt_id' (0 : ℝ)).mul hg)
  have hR : HasDerivAt (fun s ↦ lam s * massPairing ((vr s : T.space) : H) (T.toH1 φ))
      (lam' * massPairing ((vr 0 : T.space) : H) (T.toH1 φ) +
        lam 0 * massPairing ((vr' : T.space) : H) (T.toH1 φ)) 0 :=
    hlam.mul hm
  have hpair : (fun s ↦ boundedPart b ((vr s : T.space) : H) (T.toH1 φ) -
        (1 / 2) * T.driftAt φ ((vr s : T.space) : H) +
          s * convectionForm γ ((vr s : T.space) : H) (T.toH1 φ)) =ᶠ[𝓝 0]
      fun s ↦ lam s * massPairing ((vr s : T.space) : H) (T.toH1 φ) := by
    filter_upwards [hr] with s hs
    have hs' : T.linearization (b + s • γ) (vr s) = lam s • T.l2Form (vr s : T.space) := hs
    have h1 : T.linearization (b + s • γ) (vr s) (T.point φ) =
        boundedPart b ((vr s : T.space) : H) (T.toH1 φ) -
          (1 / 2) * T.driftAt φ ((vr s : T.space) : H) +
            s * convectionForm γ ((vr s : T.space) : H) (T.toH1 φ) := by
      rw [T.linearization_point, boundedPart_add_smul]
      ring
    have h2 : (lam s • T.l2Form (vr s : T.space)) (T.point φ) =
        lam s * massPairing ((vr s : T.space) : H) (T.toH1 φ) := by
      rw [smul_apply, T.l2Form_apply, smul_eq_mul, DilationTestSpace.coe_point]
    exact h1.symm.trans ((DFunLike.congr_fun hs' (T.point φ)).trans h2)
  have key := hL.unique (hR.congr_of_eventuallyEq hpair)
  -- the claim, tested against `φ`
  rw [add_apply, add_apply, smul_apply, smul_apply, restrictForm_apply, T.linearization_point,
    T.l2Form_apply, T.l2Form_apply, DilationTestSpace.coe_point, smul_eq_mul, smul_eq_mul]
  linear_combination key

/-- **Appendix C, p. 73, second display.** "Taking the inner product with `v^l(Ũ)`, we have:
`-⟨v^l, (δL/δŨ) g v^r⟩ + ⟨v^l, -L(Ũ) (δv^r/δŨ) g⟩ = ⟨v^l, v^r⟩ (δλ/δŨ) g + λ ⟨v^l, (δv^r/δŨ) g⟩`."

In the setting of `differentiated_eigen_equation`, for every `vl` in the energy space. This is
that identity applied to `vl`. No property of `vl` is used. -/
theorem differentiated_eigen_equation_paired (T : DilationTestSpace n)
    {b γ : Fin n → DerivLp n ∞ univ} {lam : ℝ → ℝ} {lam' : ℝ} {vr : ℝ → T.graphDomain}
    {vr' : T.graphDomain}
    (hr : ∀ᶠ s in 𝓝 0, IsRightEigenvector T (b + s • γ) (lam s) (vr s))
    (hlam : HasDerivAt lam lam' 0)
    (hvr : HasDerivAt (fun s ↦ ((vr s : T.space) : H)) ((vr' : T.space) : H) 0)
    (vl : T.space) :
    convectionForm γ ((vr 0 : T.space) : H) (vl : H) + T.linearization b vr' vl =
      lam' * massPairing ((vr 0 : T.space) : H) (vl : H) +
        lam 0 * massPairing ((vr' : T.space) : H) (vl : H) := by
  have h := DFunLike.congr_fun (differentiated_eigen_equation T hr hlam hvr) vl
  rw [add_apply, add_apply, smul_apply, smul_apply, restrictForm_apply, T.l2Form_apply,
    T.l2Form_apply, smul_eq_mul, smul_eq_mul] at h
  exact h

/-- **Appendix C, p. 73, third display.** "Since
`⟨v^l, -L(Ũ) (δv^r/δŨ) g⟩ = ⟨(-L(Ũ))* v^l, (δv^r/δŨ) g⟩ = λ ⟨v^l, (δv^r/δŨ) g⟩`."

For a left eigenvector `vl` this holds with any `h` of the graph domain in the place of
`(δv^r/δŨ) g`. It is the definition `IsLeftEigenvector` applied to `h`: the middle term of the
display is how the paper writes that definition. -/
theorem adjoint_cancellation {T : DilationTestSpace n} {b : Fin n → DerivLp n ∞ univ}
    {lam : ℝ} {vl : T.space} (hl : IsLeftEigenvector T b lam vl) (h : T.graphDomain) :
    T.linearization b h vl = lam * massPairing ((h : T.space) : H) (vl : H) :=
  hl h

/-- **Appendix C, p. 73, fourth display, and the Hellmann-Feynman display of p. 48.** "We
simplify the expression by assuming `⟨v^l, v^r⟩ ≠ 0`:
`(δλ(Ũ)/δŨ) g = -⟨v^l, (δL(Ũ)/δŨ) g v^r⟩ / ⟨v^l, v^r⟩`", and
"`∂λ = -⟨v^l, (∂L) v^r⟩ / ⟨v^l, v^r⟩`".

Let `vr s` be a right eigenvector of `-L(Ũ + s g)` with eigenvalue `lam s` for `s` near `0`, let
`vl` be a left eigenvector of `-L(Ũ)` for `lam 0` with `⟨v^l, v^r(0)⟩ ≠ 0`, and let `lam` and `vr`
be differentiable at `0` as in `differentiated_eigen_equation`. Then the derivative `lam'` of
`lam` at `0` is the printed quotient.

The proof is the paper's: the second display, with the third display at `h = vr'` cancelling the
terms that contain `vr'`. For a branch that is only continuous see `hasDerivAt_eigenvalue`. -/
theorem eigenvalue_derivative (T : DilationTestSpace n) {b γ : Fin n → DerivLp n ∞ univ}
    {lam : ℝ → ℝ} {lam' : ℝ} {vr : ℝ → T.graphDomain} {vr' : T.graphDomain} {vl : T.space}
    (hr : ∀ᶠ s in 𝓝 0, IsRightEigenvector T (b + s • γ) (lam s) (vr s))
    (hl : IsLeftEigenvector T b (lam 0) vl) (hlam : HasDerivAt lam lam' 0)
    (hvr : HasDerivAt (fun s ↦ ((vr s : T.space) : H)) ((vr' : T.space) : H) 0)
    (hne : massPairing (vl : H) ((vr 0 : T.space) : H) ≠ 0) :
    lam' = -variationPairing γ ((vr 0 : T.space) : H) (vl : H) /
      massPairing (vl : H) ((vr 0 : T.space) : H) := by
  have h := differentiated_eigen_equation_paired T hr hlam hvr vl
  have hc := adjoint_cancellation hl vr'
  rw [variationPairing, neg_neg, eq_div_iff hne, massPairing_comm (vl : H)]
  linarith

/-! ### The same formula for a continuous branch -/

/-- **The eigenvalue is differentiable along a continuous branch.** Let `vr s` be a right
eigenvector of `-L(Ũ + s g)` with eigenvalue `lam s` for `s` near `0`, and let `vl` be a left
eigenvector of `-L(Ũ)` for `lam 0` with `⟨v^l, v^r(0)⟩ ≠ 0`. If the branch `vr` is continuous at
`s = 0` in the `H¹` norm, then `lam` is differentiable at `0`, with

`lam'(0) = -⟨v^l, δL(Ũ) g v^r⟩ / ⟨v^l, v^r⟩`.

So Appendix C assumes more than its formula needs: neither the differentiability of `v^r` nor
that of `λ` is a hypothesis. The reason is the exact identity
`(λ(s) - λ(0)) ⟨v^l, v^r(s)⟩ = s ⟨Π(g·∇v^r(s) + v^r(s)·∇g), v^l⟩`, in which the unbounded part of
the operator has cancelled. The proof is `PDE.Analysis.hasDerivAt_eigenvalue_of_affine` with
`B₀ x = ⟨-L(Ũ) x, v^l⟩`, `B₁ x = ⟨Π(g·∇x + x·∇g), v^l⟩` and `ℓ x = ⟨x, v^l⟩`. -/
theorem hasDerivAt_eigenvalue (T : DilationTestSpace n) {b γ : Fin n → DerivLp n ∞ univ}
    {lam : ℝ → ℝ} {vr : ℝ → T.graphDomain} {vl : T.space}
    (hr : ∀ᶠ s in 𝓝 0, IsRightEigenvector T (b + s • γ) (lam s) (vr s))
    (hl : IsLeftEigenvector T b (lam 0) vl) (hvr : ContinuousAt (fun s ↦ ((vr s : T.space) : H)) 0)
    (hne : massPairing (vl : H) ((vr 0 : T.space) : H) ≠ 0) :
    HasDerivAt lam (-variationPairing γ ((vr 0 : T.space) : H) (vl : H) /
      massPairing (vl : H) ((vr 0 : T.space) : H)) 0 := by
  -- the two pairings are continuous along the branch
  have hcoe : ContinuousAt (fun s ↦ ((vr s : T.space) : H)) 0 := hvr
  have hℓ : ContinuousAt (fun s ↦ massPairing ((vr s : T.space) : H) (vl : H)) 0 := by
    have h := (massForm.flip (vl : H)).continuous.continuousAt.comp hcoe
    simpa only [Function.comp_def, ContinuousLinearMap.flip_apply, massForm_apply] using h
  have hB : ContinuousAt (fun s ↦ convectionForm γ ((vr s : T.space) : H) (vl : H)) 0 :=
    ((convectionForm γ).flip (vl : H)).continuous.continuousAt.comp hcoe
  -- the eigenvalue equation paired with `vl`, with the operator split as `-L(Ũ) + s C_g`
  have heq : ∀ᶠ s in 𝓝[≠] (0 : ℝ), T.linearization b (vr s) vl +
      s * convectionForm γ ((vr s : T.space) : H) (vl : H) =
        lam s * massPairing ((vr s : T.space) : H) (vl : H) := by
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds] with s hs
    have hs' : T.linearization (b + s • γ) (vr s) = lam s • T.l2Form (vr s : T.space) := hs
    have h2 : (lam s • T.l2Form (vr s : T.space)) vl =
        lam s * massPairing ((vr s : T.space) : H) (vl : H) := by
      rw [smul_apply, T.l2Form_apply, smul_eq_mul]
    exact (T.linearization_add_smul_apply b γ s (vr s) vl).symm.trans
      ((DFunLike.congr_fun hs' vl).trans h2)
  have hne' : massPairing ((vr 0 : T.space) : H) (vl : H) ≠ 0 := by rwa [massPairing_comm]
  have key := PDE.Analysis.hasDerivAt_eigenvalue_of_affine
    (B₀ := fun x : T.graphDomain ↦ T.linearization b x vl)
    (B₁ := fun x : T.graphDomain ↦ convectionForm γ ((x : T.space) : H) (vl : H))
    (ℓ := fun x : T.graphDomain ↦ massPairing ((x : T.space) : H) (vl : H))
    (v := vr) (lambda := lam) hl heq (hℓ.tendsto.mono_left nhdsWithin_le_nhds) hne'
    (hB.tendsto.mono_left nhdsWithin_le_nhds)
  rw [variationPairing, neg_neg, massPairing_comm (vl : H)]
  exact key

/-! ### The last display of Appendix C and (5.1) -/

/-- **Appendix C, p. 74, last display, first equality.** "It follows via an integration by
parts that `(δλ/δŨ) g = ⟨g·∇v^r + v^r·∇g, v^l⟩ / ⟨v^l, v^r⟩`."

In the setting of `eigenvalue_derivative`, let the direction be a field `G` with components in
`W^{1,∞}`, so that `g·∇v^r + v^r·∇g` is a function in `L²`: it is
`BoundedTransport.transport γ c (vr 0)` with `γ` the base functions of `G` and `c j i = ∂ᵢGⱼ`.
Then `lam'` is the `L²` pairing of this function with `vl`, divided by `⟨v^l, v^r⟩`. No
integration by parts is needed for this equality in the weak form; it is
`convectionForm_eq_sum_inner`. -/
theorem eigenvalue_derivative_transport (T : DilationTestSpace n)
    (G : Fin n → W^{1,∞}(ℝ^n)) {b γ : Fin n → DerivLp n ∞ univ}
    {c : Fin n → Fin n → DerivLp n ∞ univ} (hG : ∀ i, wkpBaseCoordinateCLM (G i) = γ i)
    (hc : ∀ j i, c j i = wkpCoordinateCLM (singleDerivIndex n i) (G j))
    {lam : ℝ → ℝ} {lam' : ℝ} {vr : ℝ → T.graphDomain} {vr' : T.graphDomain} {vl : T.space}
    (hr : ∀ᶠ s in 𝓝 0, IsRightEigenvector T (b + s • γ) (lam s) (vr s))
    (hl : IsLeftEigenvector T b (lam 0) vl) (hlam : HasDerivAt lam lam' 0)
    (hvr : HasDerivAt (fun s ↦ ((vr s : T.space) : H)) ((vr' : T.space) : H) 0)
    (hne : massPairing (vl : H) ((vr 0 : T.space) : H) ≠ 0) :
    lam' = (∑ i, inner ℝ
        (wkpBaseCoordinateCLM (BoundedTransport.transport γ c ((vr 0 : T.space) : H) i))
        (wkpBaseCoordinateCLM ((vl : H) i))) / massPairing (vl : H) ((vr 0 : T.space) : H) :=
  (eigenvalue_derivative T hr hl hlam hvr hne).trans
    (by rw [variationPairing, neg_neg, convectionForm_eq_sum_inner G hG hc])

/-- **Appendix C, p. 74: the integration by parts.** For a direction `G` with components in
`W^{1,∞}`, a divergence-free `v` and any `w` in `H¹`,

`⟨g·∇v + v·∇g, w⟩ = ⟨g·∇v, w⟩ - ⟨v·∇w, g⟩`,

that is `⟨v·∇g, w⟩ = -⟨v·∇w, g⟩`. Both sides are the convection form: the left side by
`convectionForm_eq_sum_inner`, the right side by `convectionForm_of_divergence_eq_zero`. -/
theorem transport_pairing_eq_by_parts (G : Fin n → W^{1,∞}(ℝ^n))
    {γ : Fin n → DerivLp n ∞ univ} {c : Fin n → Fin n → DerivLp n ∞ univ}
    (hG : ∀ i, wkpBaseCoordinateCLM (G i) = γ i)
    (hc : ∀ j i, c j i = wkpCoordinateCLM (singleDerivIndex n i) (G j)) {v : H}
    (hv : divergenceCLM v = 0) (w : H) :
    ∑ i, inner ℝ (wkpBaseCoordinateCLM (BoundedTransport.transport γ c v i))
        (wkpBaseCoordinateCLM (w i)) =
      ∑ i, ∑ j,
        (inner ℝ (mulLpLeft (γ j) (wkpCoordinateCLM (singleDerivIndex n j) (v i)))
            (wkpBaseCoordinateCLM (w i)) -
          inner ℝ (mulLpLeft (γ i) (wkpBaseCoordinateCLM (v j)))
            (wkpCoordinateCLM (singleDerivIndex n j) (w i))) :=
  (convectionForm_eq_sum_inner G hG hc v w).symm.trans
    (convectionForm_of_divergence_eq_zero γ hv w)

/-- **Appendix C, p. 74, last display, second equality.**
"`= (⟨g·∇v^r, v^l⟩ - ⟨v^r·∇v^l, g⟩) / ⟨v^l, v^r⟩`."

In the setting of `eigenvalue_derivative`, let `v^r(0)` be divergence free. Then `lam'` is the
printed quotient, with `⟨g·∇v^r, v^l⟩ = Σᵢⱼ ⟪γⱼ ∂ⱼv^rᵢ, v^lᵢ⟫` and
`⟨v^r·∇v^l, g⟩ = Σᵢⱼ ⟪γᵢ v^rⱼ, ∂ⱼv^lᵢ⟫`. The direction `γ` is only bounded here: the derivative
of `g` does not occur any more. -/
theorem eigenvalue_derivative_by_parts (T : DilationTestSpace n)
    {b γ : Fin n → DerivLp n ∞ univ} {lam : ℝ → ℝ} {lam' : ℝ} {vr : ℝ → T.graphDomain}
    {vr' : T.graphDomain} {vl : T.space}
    (hr : ∀ᶠ s in 𝓝 0, IsRightEigenvector T (b + s • γ) (lam s) (vr s))
    (hl : IsLeftEigenvector T b (lam 0) vl) (hlam : HasDerivAt lam lam' 0)
    (hvr : HasDerivAt (fun s ↦ ((vr s : T.space) : H)) ((vr' : T.space) : H) 0)
    (hdiv : divergenceCLM ((vr 0 : T.space) : H) = 0)
    (hne : massPairing (vl : H) ((vr 0 : T.space) : H) ≠ 0) :
    lam' = (∑ i, ∑ j,
        (inner ℝ (mulLpLeft (γ j)
              (wkpCoordinateCLM (singleDerivIndex n j) (((vr 0 : T.space) : H) i)))
            (wkpBaseCoordinateCLM ((vl : H) i)) -
          inner ℝ (mulLpLeft (γ i) (wkpBaseCoordinateCLM (((vr 0 : T.space) : H) j)))
            (wkpCoordinateCLM (singleDerivIndex n j) ((vl : H) i)))) /
      massPairing (vl : H) ((vr 0 : T.space) : H) :=
  (eigenvalue_derivative T hr hl hlam hvr hne).trans
    (by rw [variationPairing, neg_neg, convectionForm_of_divergence_eq_zero γ hdiv])

/-- **(5.1), p. 48.** "the gradient of `λ(Ū_n)` is explicitly given by
`δλ(Ū_n)/δŨ = (v^l_n·∇ᵀv^r_n - v^r_n·∇v^l_n) / ⟨v^l_n, v^r_n⟩`."

In the setting of `eigenvalue_derivative`, let `v^r(0)` be divergence free. Then the function
`x ↦ Σⱼ gⱼ(x) (v^l·∇ᵀv^r - v^r·∇v^l)ⱼ(x)` is integrable, and the derivative of the eigenvalue in
the direction `g` is its integral divided by `⟨v^l, v^r⟩`. So the printed field represents the
derivative in the `L²` pairing with the direction. The numerator is
`convectionGradient (vr 0) vl`, with `(v^l·∇ᵀv^r)ⱼ = Σᵢ v^lᵢ ∂ⱼv^rᵢ` and
`(v^r·∇v^l)ⱼ = Σᵢ v^rᵢ ∂ᵢv^lⱼ`. The proof is `eigenvalue_derivative` and
`integral_coeff_mul_convectionGradient`. -/
theorem eigenvalue_gradient (T : DilationTestSpace n) {b γ : Fin n → DerivLp n ∞ univ} {lam : ℝ → ℝ}
    {lam' : ℝ} {vr : ℝ → T.graphDomain} {vr' : T.graphDomain} {vl : T.space}
    (hr : ∀ᶠ s in 𝓝 0, IsRightEigenvector T (b + s • γ) (lam s) (vr s))
    (hl : IsLeftEigenvector T b (lam 0) vl) (hlam : HasDerivAt lam lam' 0)
    (hvr : HasDerivAt (fun s ↦ ((vr s : T.space) : H)) ((vr' : T.space) : H) 0)
    (hdiv : divergenceCLM ((vr 0 : T.space) : H) = 0)
    (hne : massPairing (vl : H) ((vr 0 : T.space) : H) ≠ 0) :
    Integrable (fun x ↦ ∑ j, (γ j : ℝ^n → ℝ) x *
        convectionGradient ((vr 0 : T.space) : H) (vl : H) x j) ∧
      lam' = (∫ x, ∑ j, (γ j : ℝ^n → ℝ) x *
          convectionGradient ((vr 0 : T.space) : H) (vl : H) x j) /
        massPairing (vl : H) ((vr 0 : T.space) : H) := by
  obtain ⟨hint, hval⟩ := integral_coeff_mul_convectionGradient γ hdiv (vl : H)
  exact ⟨hint, (eigenvalue_derivative T hr hl hlam hvr hne).trans
    (by rw [variationPairing, neg_neg, hval])⟩

/-- Every field of the graph domain of the divergence-free test fields is divergence free, in
dimension `n ≥ 1`. This is `mem_space_solenoidalTestSpace_iff`. -/
theorem divergenceCLM_coe_graphDomain (hn : 0 < n) (g : (solenoidalTestSpace n).graphDomain) :
    divergenceCLM ((g : (solenoidalTestSpace n).space) : H) = 0 :=
  (mem_space_solenoidalTestSpace_iff hn _).mp (g : (solenoidalTestSpace n).space).2

/-- **(5.1), p. 48, for the Leray projected operator.** For the divergence-free test fields,
which give the operator `L(Ũ)` with the Leray projection, every right eigenvector is divergence
free. So (5.1) holds in the setting of `eigenvalue_derivative` with no further hypothesis: the
derivative of the eigenvalue in the direction `g` is
`∫ g · (v^l·∇ᵀv^r - v^r·∇v^l) / ⟨v^l, v^r⟩`. The dimension is any `n ≥ 1`; the paper has
`n = 3`. -/
theorem eigenvalue_gradient_solenoidal (hn : 0 < n) {b γ : Fin n → DerivLp n ∞ univ} {lam : ℝ → ℝ}
    {lam' : ℝ} {vr : ℝ → (solenoidalTestSpace n).graphDomain}
    {vr' : (solenoidalTestSpace n).graphDomain} {vl : (solenoidalTestSpace n).space}
    (hr : ∀ᶠ s in 𝓝 0, IsRightEigenvector (solenoidalTestSpace n) (b + s • γ) (lam s) (vr s))
    (hl : IsLeftEigenvector (solenoidalTestSpace n) b (lam 0) vl)
    (hlam : HasDerivAt lam lam' 0)
    (hvr : HasDerivAt (fun s ↦ ((vr s : (solenoidalTestSpace n).space) : H))
      ((vr' : (solenoidalTestSpace n).space) : H) 0)
    (hne : massPairing (vl : H) ((vr 0 : (solenoidalTestSpace n).space) : H) ≠ 0) :
    Integrable (fun x ↦ ∑ j, (γ j : ℝ^n → ℝ) x *
        convectionGradient ((vr 0 : (solenoidalTestSpace n).space) : H) (vl : H) x j) ∧
      lam' = (∫ x, ∑ j, (γ j : ℝ^n → ℝ) x *
          convectionGradient ((vr 0 : (solenoidalTestSpace n).space) : H) (vl : H) x j) /
        massPairing (vl : H) ((vr 0 : (solenoidalTestSpace n).space) : H) :=
  eigenvalue_gradient (solenoidalTestSpace n) hr hl hlam hvr
      (divergenceCLM_coe_graphDomain hn (vr 0)) hne

/-! ### The tangent space of p. 49 -/

/-- **Section 5.1, p. 49: the tangent space.** "the increment `g_n` must belong to the tangent
space of this manifold at the current iterate `Ū_n`:
`T_{Ū_n} := {g : div g = 0, L(Ū_n) g = 0}`."

In weak form: the fields `g` of the graph domain with `L(Ū) g = 0` as a functional on the
energy space. For the divergence-free test fields the energy space is `{g ∈ H¹ : div g = 0}`, so
the first condition is part of the type (`divergenceCLM_coe_graphDomain`). The definition is
made for every space of test fields. It contains the increments in the energy space only: an
increment that changes the far-field datum `A` is not in `L²(ℝ³)`. -/
def tangentSpace (T : DilationTestSpace n) (b : Fin n → DerivLp n ∞ univ) :
    Submodule ℝ T.graphDomain :=
  LinearMap.ker (T.linearization b)

/-- A field of the graph domain is in the tangent space exactly when the linearization
annihilates it. -/
theorem mem_tangentSpace_iff (T : DilationTestSpace n) (b : Fin n → DerivLp n ∞ univ)
    (g : T.graphDomain) : g ∈ tangentSpace T b ↔ T.linearization b g = 0 :=
  LinearMap.mem_ker

/-- A tangent vector for the divergence-free test fields of `ℝ³` is a weak solution of the
linearized equation in the sense of level 8: `WeakEigenEquation U 0 g`, when `b` is the class of
`U`. This is `weakEigenEquation_of_linearization_eq` with `μ = 0`. -/
theorem weakEigenEquation_zero_of_mem_tangentSpace {U : ℝ^3 → ℝ^3}
    {b : Fin 3 → DerivLp 3 ∞ univ} (hb : ∀ i, (b i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ U x i)
    {g : (solenoidalTestSpace 3).graphDomain}
    (hg : g ∈ tangentSpace (solenoidalTestSpace 3) b) :
    NavierStokes.Nonuniqueness.WeakEigenEquation U 0
      ((g : (solenoidalTestSpace 3).space) : _) := by
  have h0 : (solenoidalTestSpace 3).linearization b g = 0 :=
    (mem_tangentSpace_iff (solenoidalTestSpace 3) b g).mp hg
  exact weakEigenEquation_of_linearization_eq U b hb (by rw [h0, zero_smul, add_zero])

end NavierStokes.Nonuniqueness.Exact.Construction
