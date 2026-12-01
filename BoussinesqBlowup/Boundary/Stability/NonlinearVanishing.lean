/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.NonlinearDecomposition
public import BoussinesqBlowup.Boundary.FiniteRank.RangeJets
import PDE.FDeriv.Calculus
import PDE.FDeriv.Laplacian.LocalizedQuartic
import PDE.FDeriv.PartialDeriv.WithinVanishing
import PDE.Analysis.Calculus.HalfSpaceGluing

/-!
# Quadratic jets at the origin: the monomials and the order of vanishing

## Motivation

In which terms is the behaviour of a state near the origin stated, where the weights of the
energy are singular? This module defines the quadratic jets of the three components of a state
and gives the calculus of the order of vanishing (step 4 of the outline, the bootstrap: the
near-origin terms of the modified system, Part I, Section 5.8; question `bb-steps`).

## The idea

Part I, Section 5.8, after (5.99b): with `U = U_x(0)(x, -y) + O(|x|²)` and `ω, η, ξ = O(|x|²)`,
`D²ᵢ B_op,ᵢ(U, W)(0) = U_x(0) D²ᵢWᵢ(0)`, so that `Ñᵢ = Iᵢ - D²ᵢIᵢ(0) f_{χ,i}` with
`I = B_op(U, W)`, and the modified nonlinearity vanishes to third order at the origin.

Under the symmetry (Sym) the second-order Taylor polynomial of each component of a state is a
multiple of one monomial: `ω ≈ ω_xy(0) x y`, `η ≈ η_xy(0) x y`, `ξ ≈ ξ_xx(0) x²/2`
(`jetMonomial`). A component `Gᵢ` has the quadratic jet `aᵢ qᵢ` when `Gᵢ = aᵢ qᵢ + Rᵢ` with
`Rᵢ = O(|x|³)` and `∇Rᵢ = O(|x|²)` (`HasQuadraticJet`). The nonlinear ranges have the same
monomials, `f_{χ,i} = qᵢ + O(|x|³)`, because the cutoff `χ_NF` is `1` up to higher order.

All asymptotic statements are `VanishesToOrder`: bounds on the closed upper half-plane near the
origin. The derivatives are taken within the closed half-plane, so two facts about them are
proved here: mixed second derivatives commute up to the boundary, and a derivative along a ray
on which the function vanishes is zero.

## Main results

* `VanishesToOrder.add`, `VanishesToOrder.const_mul`, `VanishesToOrder.mono`,
  `VanishesToOrder.congr`: sums, multiples, lower orders, and dependence only on the values on
  the closed upper half-plane (all functions).
* `jetMonomial`, `jetMonomialDeriv`: the monomials `(x y, x y, x²/2)` and their partial
  derivatives (definitions).
* `HasQuadraticJet`: a component has the second-order Taylor polynomial `a qᵢ` at the origin,
  with the remainders of the value and of the first derivatives (definition).
* `partialDerivWithin_partialDerivWithin_comm`: mixed second derivatives within the closed upper
  half-plane commute (all functions `C²` there).
* `partialDerivWithin_eq_zero_of_ray`: a function that vanishes on a ray from a point has zero
  derivative along it at that point (all functions differentiable within the half-plane there).

## Relations

`VanishesToOrder` is defined in `Interfaces/Perturbation.lean`. The commutation on the open
half-plane is `Boussinesq.eqOn_partialDeriv_comm`, and the derivative along a ray is
`PDE.fderivWithin_apply_eq_zero_of_ray`, of PDEAtlas.

`Stability/NonlinearJets.lean` proves `HasQuadraticJet` for the components of a symmetric state
and uses the two lemmas on derivatives; `Stability/NonlinearTables.lean` uses them too.
`FiniteRank/ProfileTaylor.lean` compares the nonlinear ranges with the monomials. For 3D Euler,
the modules on the finite-rank part near the origin in `EulerBlowup/Boundary/Stability/` use the
monomials (for example `FiniteRankNearOrigin.lean` and `VelocityTermIncrement.lean`), and
`ModeRangeBounds.lean` and `FiniteRankSpan.lean` use the calculus of `VanishesToOrder`.

## What stays open

The cubic vanishing of the modified nonlinearity itself is not in this module: it gives the
definitions and the calculus only.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 5.8, (5.99).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter Asymptotics PDE PDE.Common
open PDE (partialDerivWithin)
open scoped Topology ContDiff

set_option linter.missingDocs true

/-! ### Calculus of `VanishesToOrder` -/

namespace VanishesToOrder

variable {m n k : ℕ} {f g : ℝ^2 → ℝ}

/-- The sum of two functions that vanish to order `n` at the origin vanishes to order `n`. -/
theorem add (hf : VanishesToOrder n f) (hg : VanishesToOrder n g) :
    VanishesToOrder n (fun x ↦ f x + g x) :=
  IsBigO.add hf hg

/-- A constant multiple of a function that vanishes to order `n` at the origin vanishes to order
`n`. -/
theorem const_mul (c : ℝ) (hf : VanishesToOrder n f) : VanishesToOrder n (fun x ↦ c * f x) :=
  IsBigO.const_mul_left hf c

/-- A higher order of vanishing implies a lower one. -/
theorem mono (hf : VanishesToOrder n f) (h : m ≤ n) : VanishesToOrder m f := by
  refine IsBigO.trans hf (IsBigO.of_bound 1 ?_)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ^2) one_pos)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  simp only [norm_pow, norm_norm, one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg x) hx.le h

/-- `VanishesToOrder` depends only on the values on the closed upper half-plane near the
origin. -/
theorem congr (hf : VanishesToOrder n f) (h : ∀ x : ℝ^2, 0 ≤ x 1 → f x = g x) :
    VanishesToOrder n g :=
  IsBigO.congr' hf (eventually_nhdsWithin_of_forall fun x hx ↦ h x hx) EventuallyEq.rfl

end VanishesToOrder

/-! ### The expansions at the origin -/

/-- The monomials `(x y, x y, x²/2)` of the second-order Taylor polynomials of the three
components of a state with the symmetry (Sym); their jets `∂ₓ∂ᵧ`, `∂ₓ∂ᵧ`, `∂ₓ²` are `1`, as for
`f_{χ,i}`. -/
def jetMonomial : Fin 3 → ℝ^2 → ℝ :=
  ![fun x ↦ x 0 * x 1, fun x ↦ x 0 * x 1, fun x ↦ x 0 ^ 2 / 2]

/-- The partial derivatives `∂ⱼ qᵢ` of the monomials `jetMonomial`: `(y, x)`, `(y, x)` and
`(x, 0)`. -/
def jetMonomialDeriv : Fin 3 → Fin 2 → ℝ^2 → ℝ :=
  ![![fun x ↦ x 1, fun x ↦ x 0], ![fun x ↦ x 1, fun x ↦ x 0], ![fun x ↦ x 0, fun _ ↦ 0]]

/-- The component `f` of a state has the second-order Taylor polynomial `a qᵢ` at the origin, with
remainders `f - a qᵢ = O(|x|³)` and `∂ⱼf - a ∂ⱼqᵢ = O(|x|²)` (derivatives within the closed upper
half-plane). -/
structure HasQuadraticJet (f : ℝ^2 → ℝ) (a : ℝ) (i : Fin 3) : Prop where
  /-- `f - a qᵢ = O(|x|³)`. -/
  value : VanishesToOrder 3 (fun x ↦ f x - a * jetMonomial i x)
  /-- `∂ⱼ f - a ∂ⱼ qᵢ = O(|x|²)`. -/
  deriv : ∀ j : Fin 2,
    VanishesToOrder 2 (fun x ↦ partialDerivWithin j f {y | 0 ≤ y 1} x - a * jetMonomialDeriv i j x)

/-! ### Derivatives within the closed upper half-plane -/

section StreamExpansion

variable {ψ : ℝ^2 → ℝ}

/-- Mixed second derivatives within the closed upper half-plane commute, for a function `C²`
there: on the open half-plane they are the ordinary ones, and both are continuous up to the
boundary. -/
theorem partialDerivWithin_partialDerivWithin_comm (hψ : ContDiffOn ℝ 2 ψ {x | 0 ≤ x 1})
    {x : ℝ^2} (hx : 0 ≤ x 1) :
    partialDerivWithin 1 (partialDerivWithin 0 ψ {y | 0 ≤ y 1}) {y | 0 ≤ y 1} x =
      partialDerivWithin 0 (partialDerivWithin 1 ψ {y | 0 ≤ y 1}) {y | 0 ≤ y 1} x := by
  set H : Set (ℝ^2) := {y | 0 ≤ y 1}
  have hU : UniqueDiffOn ℝ H := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have hsub : upperHalfPlane ⊆ H := fun y (hy : 0 < y 1) ↦ (le_of_lt hy : 0 ≤ y 1)
  have cF : ContinuousOn (partialDerivWithin 1 (partialDerivWithin 0 ψ H) H) H :=
    ((hψ.partialDerivWithin (m := 1) 0 hU (by norm_num)).partialDerivWithin (m := 0) 1 hU
      (by norm_num)).continuousOn
  have cG : ContinuousOn (partialDerivWithin 0 (partialDerivWithin 1 ψ H) H) H :=
    ((hψ.partialDerivWithin (m := 1) 1 hU (by norm_num)).partialDerivWithin (m := 0) 0 hU
      (by norm_num)).continuousOn
  have hFG : EqOn (partialDerivWithin 1 (partialDerivWithin 0 ψ H) H)
      (partialDerivWithin 0 (partialDerivWithin 1 ψ H) H) upperHalfPlane := fun y hy ↦ by
    rw [eqOn_partialDerivWithin_partialDerivWithin isOpen_upperHalfPlane hsub 0 1 hy,
      eqOn_partialDerivWithin_partialDerivWithin isOpen_upperHalfPlane hsub 1 0 hy,
      Boussinesq.eqOn_partialDeriv_comm (hψ.mono hsub) hy]
  have hne : (𝓝[upperHalfPlane] x).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Boussinesq.closure_upperHalfPlane]
    exact hx
  have tF := ((cF x hx).mono hsub).tendsto
  have tG := ((cG x hx).mono hsub).tendsto
  exact tendsto_nhds_unique (tF.congr' (eventuallyEq_nhdsWithin_of_eqOn hFG)) tG

/-- A function differentiable within the closed upper half-plane at `p` that vanishes on the ray
`p + t eᵢ`, `t ≥ 0`, has zero partial derivative `∂ᵢ` within the half-plane at `p`. -/
theorem partialDerivWithin_eq_zero_of_ray {f : ℝ^2 → ℝ} {p : ℝ^2} (i : Fin 2)
    (hp : 0 ≤ p 1) (hd : DifferentiableWithinAt ℝ f {y | 0 ≤ y 1} p)
    (hray : ∀ t : ℝ, 0 ≤ t → f (p + t • EuclideanSpace.single i (1 : ℝ)) = 0) :
    partialDerivWithin i f {y | 0 ≤ y 1} p = 0 := by
  refine fderivWithin_apply_eq_zero_of_ray (fun t ht ↦ ⟨?_, hray t ht⟩) hd
  change 0 ≤ (p + t • EuclideanSpace.single i (1 : ℝ)) 1
  fin_cases i
  · simpa using hp
  · simp
    linarith

end StreamExpansion

end Boussinesq.BoundaryBlowup
