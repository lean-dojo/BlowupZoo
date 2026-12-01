/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.MeasureTheory.Function.Holder
public import NavierStokes.Nonuniqueness.Exact.Framework.ExactSolution
public import PDE.Elliptic.Variational.PrincipalForms
public import PDE.Spaces.Sobolev.Compactness.RellichKondrachov.Subcritical.ZeroTrace
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.Interpolation

/-!
# The toy model of Section 3.1: the nonlinear Poisson equation

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 3.1, pp. 21-23:

> We illustrate our framework with a simple toy model: the nonlinear Poisson equation on
> `D = [0, 1]³`: `-Δw̃ + w̃² = f` in `D`, `w̃ = 0` on `∂D`. […] Suppose we have a bounded
> numerical solution `w̄` satisfying `-Δw̄ + w̄² = f + E_w` in `D`, `w̄ = 0` on `∂D`, where `E_w`
> stands for the residual. If an exact solution exists, the error `w = w̃ - w̄` should satisfy
>
> `-Δw + 2w̄w + w² = -E_w` in `D`, `w = 0` on `∂D`. (3.3)
>
> […] 3.1.1 Simple case: `w̄ ⩾ 0`. […] by the Lax-Milgram theorem, `L` is invertible in
> `H¹₀(D)`. […] Since the bounded ball in `H¹` is compact in `L³`, by the Schauder fixed-point
> theorem, a solution to the equation (3.3) exists.

## Motivation

Section 3.1 explains the framework of Theorem 3 on an example. Is the example an instance of
the Lean theorem, with its Sobolev spaces, and does the simple case give a solution?

## The idea

Let `Ω ⊂ ℝ³` be open, measurable and bounded (the paper takes the cube). The spaces are
`H₁ = H¹₀(Ω)`, `B = L³(Ω)` and `H₀ = L²(Ω)`. The embedding `H¹₀ → L³` is compact (Rellich and
Kondrachov), and `L³ ⊂ L²` because `Ω` has finite measure. The cubic term is the trilinear form
`T(a, b, c) = ∫ a b c` on `L³`, bounded by Hölder's inequality with the exponents `3, 3, 3`.
The equations are tested with `g ∈ H¹₀`:

* the nonlinear Poisson equation: `∫ ∇w̃·∇g + T(w̃, w̃, g) = ∫ f g`;
* (3.3): `∫ ∇w·∇g + 2 T(w̄, w, g) + T(w, w, g) = -∫ E_w g`.

Since `(w̄ + w)² = w̄² + 2 w̄ w + w²`, the sum `w̄ + w` solves the first equation exactly when `w`
solves (3.3). This is (3.1) and (3.2) for the example.

In the simple case `w̄ ⩾ 0` the form `L(w, g) = ∫ ∇w·∇g + 2 T(w̄, w, g)` is coercive:
`L(w, w) ⩾ ∫ |∇w|²`, and `∫ |∇w|²` controls the `H¹` norm by Poincaré's inequality. So the
example is Theorem 3 with `L₁ = L`, `L₂ = 0`, `N(w) = w²` and an empty finite-rank part, and a
solution exists when the residual is small.

In the difficult case `w̄ ⩽ 0` the paper splits `L = L₁ + L₂` with `L₁ = -Δ` and `L₂ = 2w̄`, and
(3.4), (3.5), (3.6) are the system (3.13) and the map `G` of Theorem 3 for these operators.
That case needs the numerical data of Assumption 3. With these data as hypotheses it is
Theorem 3 for the toy operators (`exists_solution_of_finiteRank`).

## Main results

All for **all** bounded open measurable sets `Ω ⊂ ℝ³`.

* `ι`, `j`, `tri`: the embeddings `H¹₀ → L³ → L²` and the trilinear form `∫ a b c` on `L³`;
  `tri_apply`, `tri_comm`, `tri_nonneg`, `abs_tri_le`, `j_ι`.
* `IsWeakSolution`, `PoissonErrorEquation`, `isWeakSolution_add_iff` (**all** `f`, `E_w ∈ L²`, all
  `w̄`, `w ∈ H¹₀`): the nonlinear Poisson equation, (3.3), and the equivalence of the two for
  `w̃ = w̄ + w`.
* `form`, `nonlinear`, `errorEquation_iff`: `L`, `N`, and (3.3) is (3.2) for them.
* `aprioriBounds_of_nonneg` (**all** `w̄ ⩾ 0`), `finiteRankApproximation_zero`, `nonlinearEstimate`:
  the assumptions of Theorem 3 for the simple case.
* `exists_solution` (**all** `w̄ ⩾ 0`, all residuals with `‖E_w‖₂ ⩽ ε₂ ⩽ K₁² / (16 K₃)`): the
  simple case, a solution of (3.3) in the ball of radius (3.18).
* `L₂`, `inner_L₂`, `errorEquation_iff_of_split`, `exists_solution_of_finiteRank` (**all** bounded
  `w̄`, all numerical data with Assumption 3, (3.16) and (3.17)): the difficult case, a solution
  `w₁` of (3.4) and (3.5) with `w₂ = G w₁` of (3.6), and `w₁ + w₂` solves (3.3).
* `exists_solution_of_finiteRank_zero` (**one example**, `w̄ = 0` with an empty finite-rank
  part): the hypotheses of the difficult case can hold.
* `cube`, `exists_solution_cube` (**one example** domain, the cube `(0, 1)³` of the paper): the
  simple case on `D`.

## Readings

* The domain is any bounded open measurable set of `ℝ³`; the paper's `[0, 1]³` is read as the
  open cube with the boundary condition in `H¹₀`.
* "`w̄` bounded" is not used: `w̄ ∈ H¹₀ ⊂ L³` is enough for `∫ w̄ w g`.
* The `H¹₀` norm is the full `H¹` norm, not `‖∇w‖₂`; the two are equivalent by Poincaré's
  inequality, which is where the constant `K₁` comes from.

## Relations

`exists_solution` is `exists_errorEquation_norm_le` for the constants `constants K₁ K₃ ε₂`, and
`exists_solution_of_finiteRank` is `exists_splitSystem_norm_le` for `L₁ = -Δ`, `L₂ = 2w̄`. Uses
PDEAtlas's `h10LpEmbedding`, `h10LpEmbedding_isCompactOperator`, `dirichletForm_isCoercive`
and Mathlib's `ContinuousLinearMap.holderL` and `lpPairing`, with the Hölder triples of
`PDE.Analysis.holderTriple_ofReal_of_inv_add_inv_eq`. `Scalar.exists_root` of
`Framework.ScalarInstances` is the same argument for one real unknown.

## What stays open

The difficult case `w̄ ⩽ 0` is conditional on its numerical data: no interpolation operator
`Iₙ` on the cube is constructed, and no approximate solutions `φᵢ` are computed. The paper does
not give such data either.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.Framework.Toy

set_option linter.missingDocs true

/-- `1 ≤ 3`, for the norm of `L³`. -/
local instance : Fact (1 ≤ ENNReal.ofReal 3) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩

/-- `1 ≤ 3/2`, for the norm of `L^{3/2}`. -/
local instance : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩

/-- `1 ≤ 6`, for the norm of `L⁶`. -/
local instance : Fact (1 ≤ ENNReal.ofReal 6) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩

/-- `1/3 + 1/3 = 2/3`: the product of two `L³` functions is in `L^{3/2}`. -/
local instance : ENNReal.HolderTriple (ENNReal.ofReal 3) (ENNReal.ofReal 3)
    (ENNReal.ofReal (3 / 2)) :=
  PDE.Analysis.holderTriple_ofReal_of_inv_add_inv_eq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- `2/3 + 1/3 = 1`: `L^{3/2}` and `L³` are in duality. -/
local instance : ENNReal.HolderConjugate (ENNReal.ofReal (3 / 2)) (ENNReal.ofReal 3) := by
  have h := PDE.Analysis.holderTriple_ofReal_of_inv_add_inv_eq (p := 3 / 2) (q := 3) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [ENNReal.ofReal_one] at h

/-- `1/6 + 1/3 = 1/2`: on a set of finite measure `L³ ⊂ L²`. -/
local instance : ENNReal.HolderTriple (ENNReal.ofReal 6) (ENNReal.ofReal 3) 2 := by
  have h := PDE.Analysis.holderTriple_ofReal_of_inv_add_inv_eq (p := 6) (q := 3) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [ENNReal.ofReal_ofNat 2] at h

variable {Ω : Set (ℝ^3)}

/-! ### The spaces and the trilinear form -/

/-- **The product `L³ × L³ → L^{3/2}`**, bounded by Hölder's inequality. -/
def mulL : DerivLp 3 (ENNReal.ofReal 3) Ω →L[ℝ] DerivLp 3 (ENNReal.ofReal 3) Ω →L[ℝ]
    DerivLp 3 (ENNReal.ofReal (3 / 2)) Ω :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (domainMeasure 3 Ω) (ENNReal.ofReal 3)
    (ENNReal.ofReal 3) (ENNReal.ofReal (3 / 2))

/-- **The pairing `L^{3/2} × L³ → ℝ`**, `(F, c) ↦ ∫ F c`. -/
def pairL : DerivLp 3 (ENNReal.ofReal (3 / 2)) Ω →L[ℝ] DerivLp 3 (ENNReal.ofReal 3) Ω →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing (domainMeasure 3 Ω) (ENNReal.ofReal (3 / 2))
    (ENNReal.ofReal 3)

/-- **The trilinear form `T(a, b, c) = ∫ a b c` on `L³(Ω)`**: the product `a b` is in
`L^{3/2}`, which pairs with `L³`. -/
def tri (a b c : DerivLp 3 (ENNReal.ofReal 3) Ω) : ℝ :=
  pairL (mulL a b) c

/-- The trilinear form is the integral of the product. -/
theorem tri_apply (a b c : DerivLp 3 (ENNReal.ofReal 3) Ω) :
    tri a b c = ∫ x, a x * b x * c x ∂(domainMeasure 3 Ω) := by
  change (ContinuousLinearMap.mul ℝ ℝ).lpPairing (domainMeasure 3 Ω) (ENNReal.ofReal (3 / 2))
    (ENNReal.ofReal 3) ((ContinuousLinearMap.mul ℝ ℝ).holder (ENNReal.ofReal (3 / 2)) a b) c = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := ENNReal.ofReal (3 / 2)) a b]
    with x hx
  rw [hx]
  rfl

/-- The trilinear form is symmetric in its first two arguments. -/
theorem tri_comm (a b c : DerivLp 3 (ENNReal.ofReal 3) Ω) : tri a b c = tri b a c := by
  rw [tri_apply, tri_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- `∫ a b² ⩾ 0` for `a ⩾ 0`. -/
theorem tri_nonneg {a : DerivLp 3 (ENNReal.ofReal 3) Ω}
    (ha : 0 ≤ᵐ[domainMeasure 3 Ω] (a : ℝ^3 → ℝ)) (b : DerivLp 3 (ENNReal.ofReal 3) Ω) :
    0 ≤ tri a b b := by
  rw [tri_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ha] with x hx
  have h : (a : ℝ^3 → ℝ) x * (b : ℝ^3 → ℝ) x * (b : ℝ^3 → ℝ) x =
      (a : ℝ^3 → ℝ) x * (b : ℝ^3 → ℝ) x ^ 2 := by ring
  rw [Pi.zero_apply, h]
  exact mul_nonneg hx (sq_nonneg _)

variable (Ω) in
/-- The constant of the trilinear form: the product of the norms of the pairing and of the
product. -/
def triConstant : ℝ :=
  ‖(pairL : DerivLp 3 (ENNReal.ofReal (3 / 2)) Ω →L[ℝ] _)‖ *
    ‖(mulL : DerivLp 3 (ENNReal.ofReal 3) Ω →L[ℝ] _)‖

variable (Ω) in
/-- The constant of the trilinear form is not negative. -/
theorem triConstant_nonneg : 0 ≤ triConstant Ω :=
  mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)

/-- **Hölder's inequality for three functions**:
`|∫ a b c| ⩽ C ‖a‖_{L³} ‖b‖_{L³} ‖c‖_{L³}`. -/
theorem abs_tri_le (a b c : DerivLp 3 (ENNReal.ofReal 3) Ω) :
    |tri a b c| ≤ triConstant Ω * ‖a‖ * ‖b‖ * ‖c‖ := by
  rw [← Real.norm_eq_abs]
  calc ‖tri a b c‖ ≤ ‖(pairL : DerivLp 3 (ENNReal.ofReal (3 / 2)) Ω →L[ℝ] _)‖ * ‖mulL a b‖ * ‖c‖ :=
        pairL.le_opNorm₂ (mulL a b) c
    _ ≤ ‖(pairL : DerivLp 3 (ENNReal.ofReal (3 / 2)) Ω →L[ℝ] _)‖ *
          (‖(mulL : DerivLp 3 (ENNReal.ofReal 3) Ω →L[ℝ] _)‖ * ‖a‖ * ‖b‖) * ‖c‖ := by
        gcongr
        exact mulL.le_opNorm₂ a b
    _ = triConstant Ω * ‖a‖ * ‖b‖ * ‖c‖ := by
        unfold triConstant
        ring

/-- The square of a sum: `∫ (a + b)² c = ∫ a² c + 2 ∫ a b c + ∫ b² c`. -/
theorem tri_add_add (a b c : DerivLp 3 (ENNReal.ofReal 3) Ω) :
    tri (a + b) (a + b) c = tri a a c + 2 * tri a b c + tri b b c := by
  have h : tri (a + b) (a + b) c = tri a a c + tri a b c + tri b a c + tri b b c := by
    simp only [tri, map_add, add_apply]
    ring
  rw [h, tri_comm b a c]
  ring

/-- The difference of two squares: `∫ (a² - b²) c = ∫ (a - b) a c + ∫ b (a - b) c`. -/
theorem tri_sub (a b c : DerivLp 3 (ENNReal.ofReal 3) Ω) :
    tri a a c - tri b b c = tri (a - b) a c + tri b (a - b) c := by
  simp only [tri, map_sub, sub_apply]
  ring

variable [IsFiniteMeasure (domainMeasure 3 Ω)]

/-- **The embedding `H¹₀(Ω) → L³(Ω)`**, the space `B` of the toy model. -/
def ι (hΩ : MeasurableSet Ω) : H¹₀(Ω) →L[ℝ] DerivLp 3 (ENNReal.ofReal 3) Ω :=
  h10LpEmbedding (by norm_num) hΩ (by norm_num : (2 : ℝ) ≤ 3) fun _ ↦ by norm_num

/-- The embedding does not change the function. -/
theorem ι_ae (hΩ : MeasurableSet Ω) (u : H¹₀(Ω)) :
    (ι hΩ u : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 Ω] (baseCoordCLM u : ℝ^3 → ℝ) :=
  h10LpEmbedding_ae (by norm_num) hΩ (by norm_num : (2 : ℝ) ≤ 3) (fun _ ↦ by norm_num) u

/-- **"Since the bounded ball in `H¹` is compact in `L³`"** (p. 22): the embedding
`H¹₀(Ω) → L³(Ω)` is compact on a bounded set, by the theorem of Rellich and Kondrachov. -/
theorem isCompactOperator_ι (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) :
    IsCompactOperator (ι hΩ) :=
  h10LpEmbedding_isCompactOperator (by norm_num) hΩ hb (by norm_num : (2 : ℝ) ≤ 3)
    fun _ ↦ by norm_num

/-- **The inclusion `L³(Ω) → L²(Ω)`** on a set of finite measure, as the product with the
constant function `1 ∈ L⁶`. -/
def j : DerivLp 3 (ENNReal.ofReal 3) Ω →L[ℝ] DerivLp 3 2 Ω :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (domainMeasure 3 Ω) (ENNReal.ofReal 6)
    (ENNReal.ofReal 3) 2 (Lp.const (ENNReal.ofReal 6) (domainMeasure 3 Ω) (1 : ℝ))

/-- The inclusion does not change the function. -/
theorem j_ae (f : DerivLp 3 (ENNReal.ofReal 3) Ω) :
    (j f : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 Ω] (f : ℝ^3 → ℝ) := by
  have h₁ := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    (Lp.const (ENNReal.ofReal 6) (domainMeasure 3 Ω) (1 : ℝ)) f
  have h₂ := Lp.coeFn_const (ENNReal.ofReal 6) (domainMeasure 3 Ω) (1 : ℝ)
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  change (ContinuousLinearMap.mul ℝ ℝ).holder 2
    (Lp.const (ENNReal.ofReal 6) (domainMeasure 3 Ω) (1 : ℝ)) f x = _
  rw [hx₁, hx₂]
  simp

/-- **`H¹₀ ⊂ L³ ⊂ L²`**: the two embeddings compose to the `L²` function of an `H¹₀`
function. -/
theorem j_ι (hΩ : MeasurableSet Ω) (g : H¹₀(Ω)) : j (ι hΩ g) = baseCoordCLM g :=
  Lp.ext ((j_ae (ι hΩ g)).trans (ι_ae hΩ g))

/-- The embedding `H¹₀(Ω) → L³(Ω)` is injective on an open set. -/
theorem ι_injective (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω) : Function.Injective (ι hΩ) :=
  fun g₁ g₂ h ↦ baseCoordCLM_injective hΩo (by rw [← j_ι hΩ, ← j_ι hΩ, h])

/-! ### The equations -/

/-- **The nonlinear Poisson equation** `-Δw + w² = f` in `Ω`, `w = 0` on `∂Ω`, in weak form:
`∫ ∇w·∇g + ∫ w² g = ∫ f g` for every `g ∈ H¹₀(Ω)`. -/
def IsWeakSolution (hΩ : MeasurableSet Ω) (f : DerivLp 3 2 Ω) (w : H¹₀(Ω)) : Prop :=
  ∀ g : H¹₀(Ω), dirichletForm w g + tri (ι hΩ w) (ι hΩ w) (ι hΩ g) = ⟪f, baseCoordCLM g⟫_ℝ

/-- **Equation (3.3)**, `-Δw + 2w̄w + w² = -E_w` in `Ω`, `w = 0` on `∂Ω`, in weak form:
`∫ ∇w·∇g + 2 ∫ w̄ w g + ∫ w² g = -∫ E_w g` for every `g ∈ H¹₀(Ω)`. -/
def PoissonErrorEquation (hΩ : MeasurableSet Ω) (wbar : H¹₀(Ω)) (E : DerivLp 3 2 Ω)
    (w : H¹₀(Ω)) : Prop :=
  ∀ g : H¹₀(Ω), dirichletForm w g + 2 * tri (ι hΩ wbar) (ι hΩ w) (ι hΩ g) +
    tri (ι hΩ w) (ι hΩ w) (ι hΩ g) = -⟪E, baseCoordCLM g⟫_ℝ

/-- **(3.3) is the equation of the error** (p. 21). Let the numerical solution `w̄` solve
`-Δw̄ + w̄² = f + E_w`. Then `w̃ = w̄ + w` solves `-Δw̃ + w̃² = f` if and only if `w` solves (3.3).
This is the passage from (3.1) to (3.2) for the toy model: `(w̄ + w)² = w̄² + 2 w̄ w + w²`. -/
theorem isWeakSolution_add_iff (hΩ : MeasurableSet Ω) {f E : DerivLp 3 2 Ω} {wbar : H¹₀(Ω)}
    (hbar : IsWeakSolution hΩ (f + E) wbar) (w : H¹₀(Ω)) :
    IsWeakSolution hΩ f (wbar + w) ↔ PoissonErrorEquation hΩ wbar E w := by
  have key : ∀ g : H¹₀(Ω), dirichletForm (wbar + w) g +
      tri (ι hΩ (wbar + w)) (ι hΩ (wbar + w)) (ι hΩ g) - ⟪f, baseCoordCLM g⟫_ℝ =
      dirichletForm w g + 2 * tri (ι hΩ wbar) (ι hΩ w) (ι hΩ g) +
        tri (ι hΩ w) (ι hΩ w) (ι hΩ g) + ⟪E, baseCoordCLM g⟫_ℝ := fun g ↦ by
    have h := hbar g
    rw [inner_add_left] at h
    rw [map_add, add_apply, map_add, tri_add_add]
    linarith
  exact ⟨fun h g ↦ by have := key g; have := h g; linarith,
    fun h g ↦ by have := key g; have := h g; linarith⟩

/-! ### The simple case `w̄ ⩾ 0` as an instance of Theorem 3 -/

/-- **The linear part `L w = -Δw + 2w̄w`** of the toy model, as a bounded bilinear form on
`H¹₀(Ω)`: `L(w, g) = ∫ ∇w·∇g + 2 ∫ w̄ w g`. -/
def form (hΩ : MeasurableSet Ω) (wbar : H¹₀(Ω)) : H¹₀(Ω) →L[ℝ] StrongDual ℝ H¹₀(Ω) :=
  dirichletForm + (2 : ℝ) • (pairL.comp (mulL (ι hΩ wbar))).bilinearComp (ι hΩ) (ι hΩ)

/-- The linear part is `∫ ∇w·∇g + 2 ∫ w̄ w g`. -/
theorem form_apply (hΩ : MeasurableSet Ω) (wbar w g : H¹₀(Ω)) :
    form hΩ wbar w g = dirichletForm w g + 2 * tri (ι hΩ wbar) (ι hΩ w) (ι hΩ g) :=
  rfl

/-- **The nonlinear part `N(w) = w²`** of the toy model: `⟨N(u), g⟩ = ∫ u² g`. -/
def nonlinear (hΩ : MeasurableSet Ω) (u : H¹₀(Ω)) : StrongDual ℝ H¹₀(Ω) :=
  (pairL (mulL (ι hΩ u) (ι hΩ u))).comp (ι hΩ)

/-- The nonlinear part is `∫ u² g`. -/
theorem nonlinear_apply (hΩ : MeasurableSet Ω) (u g : H¹₀(Ω)) :
    nonlinear hΩ u g = tri (ι hΩ u) (ι hΩ u) (ι hΩ g) :=
  rfl

/-- **(3.3) is (3.2) for the toy model**, with `L₁ = L`, `L₂ = 0` and `N(w) = w²`. -/
theorem errorEquation_iff (hΩ : MeasurableSet Ω) (wbar : H¹₀(Ω)) (E : DerivLp 3 2 Ω) (w : H¹₀(Ω)) :
    ErrorEquation (H₁ := H¹₀(Ω)) (ι hΩ) j (form hΩ wbar) 0 (nonlinear hΩ) E w ↔
      PoissonErrorEquation hΩ wbar E w := by
  refine forall_congr' fun g ↦ ?_
  rw [form_apply, nonlinear_apply, zero_apply, inner_zero_left, j_ι]
  constructor <;> intro h <;> linarith

/-- The constants of the simple case: `K₀ = 1`, the coercivity constant `K₁` of the Dirichlet
form, `K₂ = K₁ / 2` for `L₂ = 0`, the constant `K₃` of the cubic term, `δ₁ = 1` for the empty
interpolation, no residuals of a finite-rank part, and the bound `ε₂` of `E_w`. The left side
of (3.16) is `K₁ / 2`. -/
def constants (K₁ K₃ ε₂ : ℝ) : Constants where
  K₀ := 1
  K₁ := K₁
  K₂ := K₁ / 2
  K₃ := K₃
  δ₁ := 1
  ε₁ := 0
  ε₂ := ε₂
  γ₁ := 0
  γ₂ := 0

/-- The constant of the cubic term: `|∫ u² g| ⩽ K₃ ‖u‖²_{H¹} ‖g‖_{H¹}`. -/
def cubicConstant (hΩ : MeasurableSet Ω) : ℝ :=
  triConstant Ω * ‖ι hΩ‖ ^ 3 + 1

/-- The constant of the cubic term is positive. -/
theorem cubicConstant_pos (hΩ : MeasurableSet Ω) : 0 < cubicConstant hΩ := by
  have h := mul_nonneg (triConstant_nonneg Ω) (pow_nonneg (norm_nonneg (ι hΩ)) 3)
  unfold cubicConstant
  linarith

/-- **Assumption 2 for the simple case** `w̄ ⩾ 0`: `H¹₀ ⊂ L³ ⊂ L²` with a compact first
embedding, and `L = -Δ + 2w̄` is coercive with the constant `K₁` of the Dirichlet form, because
`∫ w̄ w² ⩾ 0`. -/
theorem aprioriBounds_of_nonneg (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {wbar : H¹₀(Ω)} (hwbar : 0 ≤ᵐ[domainMeasure 3 Ω] (baseCoordCLM wbar : ℝ^3 → ℝ))
    {K₁ K₃ ε₂ : ℝ} (hK₁ : 0 < K₁)
    (hcoer : ∀ u : H¹₀(Ω), K₁ * ‖u‖ * ‖u‖ ≤ dirichletForm u u) :
    AprioriBounds (H₁ := H¹₀(Ω)) (ι hΩ) j (form hΩ wbar) 0 (constants K₁ K₃ ε₂) where
  injective := ι_injective hΩ hΩo
  compact := isCompactOperator_ι hΩ hb
  K₀_pos := one_pos
  norm_embedding_le := fun f ↦ by
    rw [j_ι]
    simpa [constants] using baseCoordCLM_norm_le f
  K₁_pos := hK₁
  K₁_mul_norm_sq_le := fun f ↦ by
    have hι : 0 ≤ᵐ[domainMeasure 3 Ω] (ι hΩ wbar : ℝ^3 → ℝ) := by
      filter_upwards [hwbar, ι_ae hΩ wbar] with x h₁ h₂
      rw [Pi.zero_apply] at h₁ ⊢
      exact h₁.trans_eq h₂.symm
    have h := tri_nonneg hι (ι hΩ f)
    have h' := hcoer f
    rw [form_apply]
    simp only [constants]
    nlinarith
  K₂_pos := by simpa [constants] using hK₁
  norm_L₂_le := fun f ↦ by
    simpa [constants] using mul_nonneg (by linarith : (0 : ℝ) ≤ K₁ / 2) (norm_nonneg f)

/-- **Assumption 3 with an empty finite-rank part** (`n = 0`), for any operators `L₁`, `L₂`:
the interpolation operator is zero and (3.14) holds with `δ₁ = 1`. This is the simple case. -/
theorem finiteRankApproximation_zero (hΩ : MeasurableSet Ω) (L₁ : H¹₀(Ω) →L[ℝ] StrongDual ℝ H¹₀(Ω))
    (L₂ : DerivLp 3 2 Ω →L[ℝ] DerivLp 3 2 Ω) (K₁ K₃ ε₂ : ℝ) :
    FiniteRankApproximation (H₁ := H¹₀(Ω)) (n := 0) (ι hΩ) j L₁ L₂ 0 (fun i ↦ i.elim0)
      (fun i ↦ i.elim0) (fun i ↦ i.elim0) (constants K₁ K₃ ε₂) where
  norm_interpolation_sub_le := fun f ↦ by
    rw [j_ι]
    simpa [interpolation, constants] using baseCoordCLM_norm_le f
  inverseField_eq := fun i ↦ i.elim0
  norm_R_le := by simp [constants]
  γ₁_nonneg := le_rfl
  norm_coefficients_le := fun f ↦ by simp [constants]
  eq_3_15_Φ := by simp [constants]

/-- **Assumption 5 for the toy model**: `|∫ u² g| ⩽ ‖u‖²_{L³} ‖g‖_{L³}` and
`|∫ (u₁² - u₂²) g| ⩽ (‖u₁‖_{L³} + ‖u₂‖_{L³}) ‖u₁ - u₂‖_{L³} ‖g‖_{L³}`, by Hölder's inequality
and the embedding `H¹₀ → L³`. -/
theorem nonlinearEstimate (hΩ : MeasurableSet Ω) {c : Constants} (hc : cubicConstant hΩ ≤ c.K₃) :
    NonlinearEstimate (H₁ := H¹₀(Ω)) (ι hΩ) (nonlinear hΩ) c where
  K₃_pos := (cubicConstant_pos hΩ).trans_le hc
  bounded := fun u w ↦ by
    have h := abs_tri_le (ι hΩ u) (ι hΩ u) (ι hΩ w)
    have hu := (ι hΩ).le_opNorm u
    have hw := (ι hΩ).le_opNorm w
    have hT := triConstant_nonneg Ω
    have hι := norm_nonneg (ι hΩ)
    rw [nonlinear_apply]
    calc |tri (ι hΩ u) (ι hΩ u) (ι hΩ w)|
        ≤ triConstant Ω * ‖ι hΩ u‖ * ‖ι hΩ u‖ * ‖ι hΩ w‖ := h
      _ ≤ triConstant Ω * (‖ι hΩ‖ * ‖u‖) * (‖ι hΩ‖ * ‖u‖) * (‖ι hΩ‖ * ‖w‖) := by gcongr
      _ = triConstant Ω * ‖ι hΩ‖ ^ 3 * ‖u‖ ^ 2 * ‖w‖ := by ring
      _ ≤ cubicConstant hΩ * ‖u‖ ^ 2 * ‖w‖ := by
          unfold cubicConstant
          have := mul_nonneg (sq_nonneg ‖u‖) (norm_nonneg w)
          nlinarith
      _ ≤ c.K₃ * ‖u‖ ^ 2 * ‖w‖ := by gcongr
  continuous := ⟨triConstant Ω * ‖ι hΩ‖, fun u₁ u₂ w ↦ by
    have hT := triConstant_nonneg Ω
    have h₁ := abs_tri_le (ι hΩ (u₁ - u₂)) (ι hΩ u₁) (ι hΩ w)
    have h₂ := abs_tri_le (ι hΩ u₂) (ι hΩ (u₁ - u₂)) (ι hΩ w)
    have hu₁ := (ι hΩ).le_opNorm u₁
    have hu₂ := (ι hΩ).le_opNorm u₂
    rw [nonlinear_apply, nonlinear_apply, tri_sub, ← map_sub]
    calc |tri (ι hΩ (u₁ - u₂)) (ι hΩ u₁) (ι hΩ w) + tri (ι hΩ u₂) (ι hΩ (u₁ - u₂)) (ι hΩ w)|
        ≤ triConstant Ω * ‖ι hΩ (u₁ - u₂)‖ * ‖ι hΩ u₁‖ * ‖ι hΩ w‖ +
            triConstant Ω * ‖ι hΩ u₂‖ * ‖ι hΩ (u₁ - u₂)‖ * ‖ι hΩ w‖ :=
          (abs_add_le _ _).trans (add_le_add h₁ h₂)
      _ ≤ triConstant Ω * ‖ι hΩ (u₁ - u₂)‖ * (‖ι hΩ‖ * ‖u₁‖) * ‖ι hΩ w‖ +
            triConstant Ω * (‖ι hΩ‖ * ‖u₂‖) * ‖ι hΩ (u₁ - u₂)‖ * ‖ι hΩ w‖ := by gcongr
      _ = triConstant Ω * ‖ι hΩ‖ * (‖u₁‖ + ‖u₂‖) * ‖ι hΩ (u₁ - u₂)‖ * ‖ι hΩ w‖ := by ring⟩

/-- **The simple case `w̄ ⩾ 0` of the toy model** (Section 3.1.1, pp. 21-22). Let `Ω ⊂ ℝ³` be
bounded, open and measurable. There are constants `K₁, K₃ > 0`, depending on `Ω` only, such
that for every `w̄ ∈ H¹₀(Ω)` with `w̄ ⩾ 0` and every residual `E_w ∈ L²(Ω)` with
`‖E_w‖₂ ⩽ ε₂ ⩽ K₁² / (16 K₃)` the equation (3.3),

`-Δw + 2w̄w + w² = -E_w` in `Ω`, `w = 0` on `∂Ω`,

has a weak solution `w ∈ H¹₀(Ω)` with `‖w‖_{H¹} ⩽ R_w`, the radius (3.18) for the constants of
the simple case. If `w̄` solves `-Δw̄ + w̄² = f + E_w`, then `w̄ + w` solves `-Δw̃ + w̃² = f`
(`isWeakSolution_add_iff`).

This is Theorem 3 with the coercive form `L = -Δ + 2w̄`, `L₂ = 0` and an empty finite-rank
part: Lax and Milgram for `L`, the ball `B_r`, continuity in `L³` and Schauder's theorem, as
on p. 22. -/
theorem exists_solution (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ K₁ K₃ : ℝ, 0 < K₁ ∧ 0 < K₃ ∧ ∀ wbar : H¹₀(Ω),
      0 ≤ᵐ[domainMeasure 3 Ω] (baseCoordCLM wbar : ℝ^3 → ℝ) →
      ∀ (E : DerivLp 3 2 Ω) (ε₂ : ℝ), ‖E‖ ≤ ε₂ → ε₂ ≤ K₁ ^ 2 / (16 * K₃) →
        ∃ w : H¹₀(Ω), ‖w‖ ≤ (constants K₁ K₃ ε₂).Rw ∧ PoissonErrorEquation hΩ wbar E w := by
  obtain ⟨K₁, hK₁, hcoer⟩ := dirichletForm_isCoercive (n := 3) (Ω := Ω) (by norm_num) hb
  refine ⟨K₁, cubicConstant hΩ, hK₁, cubicConstant_pos hΩ, fun wbar hwbar E ε₂ hE hε₂ ↦ ?_⟩
  have hK₃ := cubicConstant_pos hΩ
  have h316 : 0 < (constants K₁ (cubicConstant hΩ) ε₂).coercivity := by
    simp only [Constants.coercivity, constants]
    linarith
  have h317 : 0 ≤ (constants K₁ (cubicConstant hΩ) ε₂).M₄ := by
    simp only [Constants.M₄, Constants.coercivity, constants]
    rw [le_div_iff₀ (by positivity)] at hε₂
    nlinarith
  obtain ⟨w, hw, heq⟩ := exists_errorEquation_norm_le (H₁ := H¹₀(Ω))
    (aprioriBounds_of_nonneg hΩ hΩo hb hwbar hK₁ hcoer)
    (nonlinearEstimate hΩ (c := constants K₁ (cubicConstant hΩ) ε₂) le_rfl)
    (finiteRankApproximation_zero hΩ (form hΩ wbar) 0 K₁ (cubicConstant hΩ) ε₂) h316 hE h317
  refine ⟨w, ?_, (errorEquation_iff hΩ wbar E w).mp heq⟩
  simpa [constants] using hw

/-! ### The difficult case `w̄ ⩽ 0`: (3.4), (3.5), (3.6) -/

/-- **`L₂ w = 2 w̄ w`** on `L²(Ω)`, for a bounded function `w̄` (p. 22). -/
def L₂ (W : Lp ℝ ∞ (domainMeasure 3 Ω)) : DerivLp 3 2 Ω →L[ℝ] DerivLp 3 2 Ω :=
  (2 : ℝ) • (ContinuousLinearMap.mul ℝ ℝ).holderL (domainMeasure 3 Ω) ∞ 2 2 W

/-- `⟨L₂ w, g⟩ = 2 ∫ w̄ w g` for `w`, `g ∈ H¹₀(Ω)`, when the bounded function is `w̄`. -/
theorem inner_L₂ (hΩ : MeasurableSet Ω) {W : Lp ℝ ∞ (domainMeasure 3 Ω)} {wbar : H¹₀(Ω)}
    (hW : (W : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 Ω] (baseCoordCLM wbar : ℝ^3 → ℝ)) (w g : H¹₀(Ω)) :
    ⟪L₂ W (j (ι hΩ w)), j (ι hΩ g)⟫_ℝ = 2 * tri (ι hΩ wbar) (ι hΩ w) (ι hΩ g) := by
  rw [j_ι, j_ι, L₂, smul_apply, real_inner_smul_left, tri_apply, MeasureTheory.L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) W (baseCoordCLM w), hW,
    ι_ae hΩ wbar, ι_ae hΩ w, ι_ae hΩ g] with x h₁ h₂ h₃ h₄ h₅
  change inner ℝ ((ContinuousLinearMap.mul ℝ ℝ).holder 2 W (baseCoordCLM w) x) _ = _
  rw [h₁, h₂, h₃, h₄, h₅]
  simp only [ContinuousLinearMap.mul_apply', RCLike.inner_apply, conj_trivial]
  ring

/-- **(3.3) is (3.2) for the split `L = L₁ + L₂`** of the difficult case, `L₁ w = -Δw` and
`L₂ w = 2w̄w` (p. 22). -/
theorem errorEquation_iff_of_split (hΩ : MeasurableSet Ω) {W : Lp ℝ ∞ (domainMeasure 3 Ω)}
    {wbar : H¹₀(Ω)}
    (hW : (W : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 Ω] (baseCoordCLM wbar : ℝ^3 → ℝ))
    (E : DerivLp 3 2 Ω) (w : H¹₀(Ω)) :
    ErrorEquation (H₁ := H¹₀(Ω)) (ι hΩ) j dirichletForm (L₂ W) (nonlinear hΩ) E w ↔
      PoissonErrorEquation hΩ wbar E w := by
  refine forall_congr' fun g ↦ ?_
  rw [inner_L₂ hΩ hW, nonlinear_apply, j_ι]
  constructor <;> intro h <;> linarith

/-- **The difficult case of the toy model: (3.4), (3.5), (3.6)** (Section 3.1.2, pp. 22-23).
Let `w̄ ∈ H¹₀(Ω)` be bounded, `L₁ = -Δ` and `L₂ = 2w̄`. Let the numerical data of Assumption 3
be given for these operators: the coefficients `S`, the basis `Ψ`, the approximate solutions
`Φ` of `-Δφᵢ + L₂φᵢ = -L₂ψᵢ + rᵢ` and the residuals `r`, with constants `c` such that
`K₀ ⩾ 1`, `K₁` is a coercivity constant of the Dirichlet form, `K₂` bounds `L₂` (3.10) and `K₃`
is at least the constant of the cubic term. If (3.16) and (3.17) hold and `‖E_w‖₂ ⩽ ε₂`, then
the modified system

`-Δw₁ + L_res w₁ = -E_w - (w₁ + w₂)²`, (3.4)
`-Δw₂ + L₂ w₂ = -L_ap w₁`, (3.5)

has a solution `w₁` with `w₂ = G w₁ = Σⱼ sⱼ(w₁) φⱼ` (3.6) and `‖w₁‖_{H¹} ⩽ R_w`, and
`w = w₁ + w₂` solves (3.3).

This is Theorem 3 for the toy model. The numerical data are hypotheses, as in the paper: no
interpolation operator on the cube is constructed here. The hypotheses can hold
(`exists_solution_of_finiteRank_zero`, for `w̄ = 0` and an empty finite-rank part). -/
theorem exists_solution_of_finiteRank (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {W : Lp ℝ ∞ (domainMeasure 3 Ω)} {wbar : H¹₀(Ω)}
    (hW : (W : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 Ω] (baseCoordCLM wbar : ℝ^3 → ℝ)) {n : ℕ}
    {S : DerivLp 3 2 Ω →L[ℝ] EuclideanSpace ℝ (Fin n)} {Ψ : Fin n → DerivLp 3 2 Ω}
    {Φ : Fin n → H¹₀(Ω)} {r : Fin n → DerivLp 3 2 Ω} {c : Constants} {E : DerivLp 3 2 Ω}
    (hK₀ : 1 ≤ c.K₀) (hK₁ : 0 < c.K₁)
    (hcoer : ∀ u : H¹₀(Ω), c.K₁ * ‖u‖ * ‖u‖ ≤ dirichletForm u u)
    (hK₂ : 0 < c.K₂) (hL₂ : ∀ f : DerivLp 3 2 Ω, ‖L₂ W f‖ ≤ c.K₂ * ‖f‖)
    (hK₃ : cubicConstant hΩ ≤ c.K₃)
    (h3 : FiniteRankApproximation (H₁ := H¹₀(Ω)) (ι hΩ) j dirichletForm (L₂ W) S Ψ Φ r c)
    (h316 : 0 < c.coercivity) (h4 : ResidualEstimate E c) (h317 : 0 ≤ c.M₄) :
    ∃ w₁ : H¹₀(Ω), ‖w₁‖ ≤ c.Rw ∧
      SplitSystem (H₁ := H¹₀(Ω)) (ι hΩ) j dirichletForm (L₂ W) (nonlinear hΩ) S Ψ Φ r E w₁ ∧
      PoissonErrorEquation hΩ wbar E (w₁ + solutionMap (ι hΩ) j S Φ w₁) := by
  have h2 : AprioriBounds (H₁ := H¹₀(Ω)) (ι hΩ) j dirichletForm (L₂ W) c :=
    { injective := ι_injective hΩ hΩo
      compact := isCompactOperator_ι hΩ hb
      K₀_pos := one_pos.trans_le hK₀
      norm_embedding_le := fun f ↦ by
        rw [j_ι]
        exact (baseCoordCLM_norm_le f).trans (le_mul_of_one_le_left (norm_nonneg f) hK₀)
      K₁_pos := hK₁
      K₁_mul_norm_sq_le := fun f ↦ by
        have h := hcoer f
        rwa [mul_assoc, ← pow_two] at h
      K₂_pos := hK₂
      norm_L₂_le := hL₂ }
  obtain ⟨w₁, hw₁, h⟩ := exists_splitSystem_norm_le (H₁ := H¹₀(Ω)) h2 (nonlinearEstimate hΩ hK₃)
      h3 h316 h4 h317
  exact ⟨w₁, hw₁, h, (errorEquation_iff_of_split hΩ hW E _).mp h.errorEquation⟩

/-- **The hypotheses of the difficult case can hold.** For `w̄ = 0` and an empty finite-rank
part (`n = 0`), with the constants of the simple case, all hypotheses of
`exists_solution_of_finiteRank` hold when the residual is small, and the theorem gives a
solution of `-Δw + w² = -E_w`. This is one example with trivial data; it shows that the
hypotheses of the difficult case are consistent, and nothing more. -/
theorem exists_solution_of_finiteRank_zero (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) :
    ∃ K₁ K₃ : ℝ, 0 < K₁ ∧ 0 < K₃ ∧ ∀ (E : DerivLp 3 2 Ω) (ε₂ : ℝ), ‖E‖ ≤ ε₂ →
      ε₂ ≤ K₁ ^ 2 / (16 * K₃) → ∃ w : H¹₀(Ω), PoissonErrorEquation hΩ 0 E w := by
  obtain ⟨K₁, hK₁, hcoer⟩ := dirichletForm_isCoercive (n := 3) (Ω := Ω) (by norm_num) hb
  refine ⟨K₁, cubicConstant hΩ, hK₁, cubicConstant_pos hΩ, fun E ε₂ hE hε₂ ↦ ?_⟩
  have hK₃ := cubicConstant_pos hΩ
  have hW : ((0 : Lp ℝ ∞ (domainMeasure 3 Ω)) : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 Ω]
      (baseCoordCLM (0 : H¹₀(Ω)) : ℝ^3 → ℝ) := by
    rw [map_zero]
    exact (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm
  have hL₂ : ∀ f : DerivLp 3 2 Ω, L₂ (0 : Lp ℝ ∞ (domainMeasure 3 Ω)) f = 0 := fun f ↦ by
    rw [L₂, map_zero]
    simp
  obtain ⟨w₁, -, -, h⟩ := exists_solution_of_finiteRank hΩ hΩo hb hW (n := 0)
    (c := constants K₁ (cubicConstant hΩ) ε₂) (E := E) le_rfl hK₁ hcoer
    (by simpa [constants] using hK₁)
    (fun f ↦ by
      rw [hL₂ f, norm_zero]
      exact mul_nonneg (by simp only [constants]; linarith) (norm_nonneg f))
    le_rfl (finiteRankApproximation_zero hΩ dirichletForm (L₂ 0) K₁ (cubicConstant hΩ) ε₂)
    (by simp only [Constants.coercivity, constants]; linarith) hE
    (by
      simp only [Constants.M₄, Constants.coercivity, constants]
      rw [le_div_iff₀ (by positivity)] at hε₂
      nlinarith)
  exact ⟨_, h⟩

/-! ### The cube of the paper -/

/-- **The open unit cube `(0, 1)³`**, the domain `D` of the toy model. -/
def cube : Set (ℝ^3) :=
  {x | ∀ i : Fin 3, x i ∈ Ioo (0 : ℝ) 1}

/-- The cube is open. -/
theorem isOpen_cube : IsOpen cube := by
  have h : cube = ⋂ i : Fin 3, (fun x : ℝ^3 ↦ x i) ⁻¹' Ioo (0 : ℝ) 1 := by
    ext x
    simp [cube]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).continuous

/-- The cube is bounded. -/
theorem isBounded_cube : Bornology.IsBounded cube := by
  refine isBounded_iff_forall_norm_le.mpr ⟨3, fun x hx ↦ ?_⟩
  have hsq : ‖x‖ ^ 2 ≤ 3 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hi : ∀ i : Fin 3, x i ^ 2 ≤ 1 := fun i ↦ by
      have h := hx i
      nlinarith [h.1, h.2]
    calc ∑ i : Fin 3, x i ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hi i
      _ ≤ 3 ^ 2 := by norm_num
  exact (pow_le_pow_iff_left₀ (norm_nonneg x) (by norm_num) two_ne_zero).mp hsq

/-- The cube has finite measure. -/
instance : IsFiniteMeasure (domainMeasure 3 cube) :=
  isFiniteMeasure_domainMeasure_of_isBounded isBounded_cube

/-- **The simple case on the cube `D = (0, 1)³`** (Section 3.1.1): `exists_solution` for the
domain of the paper. For a numerical solution `w̄ ⩾ 0` in `H¹₀(D)` and a small residual, (3.3)
has a weak solution in `H¹₀(D)`. -/
theorem exists_solution_cube :
    ∃ K₁ K₃ : ℝ, 0 < K₁ ∧ 0 < K₃ ∧ ∀ wbar : H¹₀(cube),
      0 ≤ᵐ[domainMeasure 3 cube] (baseCoordCLM wbar : ℝ^3 → ℝ) →
      ∀ (E : DerivLp 3 2 cube) (ε₂ : ℝ), ‖E‖ ≤ ε₂ → ε₂ ≤ K₁ ^ 2 / (16 * K₃) →
        ∃ w : H¹₀(cube), ‖w‖ ≤ (constants K₁ K₃ ε₂).Rw ∧
          PoissonErrorEquation isOpen_cube.measurableSet wbar E w :=
  exists_solution isOpen_cube.measurableSet isOpen_cube isBounded_cube

end NavierStokes.Nonuniqueness.Exact.Framework.Toy
