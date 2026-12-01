/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Stationary.Exhaustion

/-!
# The weighted `H¹` norm and inner product of (1.19)

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 1.7, p. 9:

> For `η > 0`, define the weighted `H¹` norm and inner product by
> `‖f‖²_{H¹(Ω),η} := η ‖f‖²_{L²(Ω)} + ‖∇f‖²_{L²(Ω)}`,
> `⟨f, g⟩_{H¹(Ω),η} := η ⟨f, g⟩_Ω + ⟨∇f, ∇g⟩_Ω`. (1.19)
> We likewise omit the domain when `Ω = ℝ³`.

## Motivation

The estimates of Sections 3 and 4 are written in the norm (1.19), with a weight `η` that
changes from one estimate to the next. Which object of the library is this norm, and how does
it compare with the norm of `H¹`?

## The idea

A vector field in `H¹(ℝ³)` has its `L²` part and its gradient, a matrix field in `L²` with the
Frobenius norm of Section 1.7. PDEAtlas has both as bounded maps, `Stationary.massCLM` and
`Stationary.gradientCLM`, and the `H¹` norm satisfies `‖f‖² = ‖f‖²_{L²} + ‖∇f‖²_{L²}`. So (1.19)
is the same sum with the weight `η` on the first term, and `η = 1` gives the norm of `H¹`. For
`η > 0` the weighted norm is equivalent to it, with the constants `min η 1` and `max η 1`.

## Main results

All for **all** vector fields in `H¹(ℝ³)` and all weights `η` with the sign stated.

* `h1NormSq`, `h1Inner`: (1.19) for `Ω = ℝ³`.
* `h1Inner_self`, `h1Inner_comm`: `⟨f, f⟩_{H¹,η} = ‖f‖²_{H¹,η}`, and the symmetry.
* `h1NormSq_one`: `‖f‖²_{H¹,1}` is the square of the `H¹` norm.
* `abs_h1Inner_le` (`η ≥ 0`): the Cauchy–Schwarz inequality.
* `min_mul_norm_sq_le_h1NormSq`, `h1NormSq_le_max_mul_norm_sq` (`η ≥ 0`): the equivalence with
  the `H¹` norm.

## Readings

* `Ω = ℝ³` only. On a ball the same sum is the form `energy` of `FiniteRank.Setting`, with
  `energy_eq` as (1.19).
* The square of the norm is defined, not the norm.

## Relations

Uses `Stationary.norm_sq_eq_mass_add_gradient`. The bounds of Propositions 1 and 2 are stated
with `‖Stationary.massCLM ·‖`, the `L²` part of this norm.

## What stays open

The norms of `W^{k,p}(Ω)` for general `k`, `p` and `Ω` are those of PDEAtlas; no comparison with
the printed sum over multi-indices is proved here.
-/

@[expose] public noncomputable section

open SobolevSpace SobolevSpace.GraphSpace
open scoped RealInnerProductSpace Sobolev

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

/-- Vector fields in `H¹(ℝ³)`. -/
local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

/-- **(1.19), the norm**: `‖f‖²_{H¹,η} = η ‖f‖²_{L²} + ‖∇f‖²_{L²}` on `ℝ³`. -/
def h1NormSq (η : ℝ) (f : H) : ℝ :=
  η * ‖Stationary.massCLM f‖ ^ 2 + ‖Stationary.gradientCLM f‖ ^ 2

/-- **(1.19), the inner product**: `⟨f, g⟩_{H¹,η} = η ⟨f, g⟩ + ⟨∇f, ∇g⟩` on `ℝ³`. -/
def h1Inner (η : ℝ) (f g : H) : ℝ :=
  η * ⟪Stationary.massCLM f, Stationary.massCLM g⟫ +
    ⟪Stationary.gradientCLM f, Stationary.gradientCLM g⟫

variable {η : ℝ}

/-- `⟨f, f⟩_{H¹,η} = ‖f‖²_{H¹,η}`. -/
theorem h1Inner_self (η : ℝ) (f : H) : h1Inner η f f = h1NormSq η f := by
  rw [h1Inner, h1NormSq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- The inner product of (1.19) is symmetric. -/
theorem h1Inner_comm (η : ℝ) (f g : H) : h1Inner η f g = h1Inner η g f := by
  rw [h1Inner, h1Inner, real_inner_comm, real_inner_comm (Stationary.gradientCLM g)]

/-- With `η = 1` the norm of (1.19) is the norm of `H¹`. -/
theorem h1NormSq_one (f : H) : h1NormSq 1 f = ‖f‖ ^ 2 := by
  rw [h1NormSq, one_mul, Stationary.norm_sq_eq_mass_add_gradient]

/-- The norm of (1.19) is not negative for `η ≥ 0`. -/
theorem h1NormSq_nonneg (hη : 0 ≤ η) (f : H) : 0 ≤ h1NormSq η f :=
  add_nonneg (mul_nonneg hη (sq_nonneg _)) (sq_nonneg _)

/-- **The Cauchy–Schwarz inequality for (1.19)**:
`|⟨f, g⟩_{H¹,η}| ≤ ‖f‖_{H¹,η} ‖g‖_{H¹,η}` for `η ≥ 0`. -/
theorem abs_h1Inner_le (hη : 0 ≤ η) (f g : H) :
    |h1Inner η f g| ≤ √(h1NormSq η f) * √(h1NormSq η g) := by
  rw [← Real.sqrt_mul (h1NormSq_nonneg hη f)]
  refine Real.abs_le_sqrt ?_
  have h1 := abs_real_inner_le_norm (Stationary.massCLM f) (Stationary.massCLM g)
  have h2 := abs_real_inner_le_norm (Stationary.gradientCLM f) (Stationary.gradientCLM g)
  have hb : |h1Inner η f g| ≤ η * (‖Stationary.massCLM f‖ * ‖Stationary.massCLM g‖) +
      ‖Stationary.gradientCLM f‖ * ‖Stationary.gradientCLM g‖ := by
    refine (abs_add_le _ _).trans (add_le_add ?_ h2)
    rw [abs_mul, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left h1 hη
  have hsq : h1Inner η f g ^ 2 ≤ (η * (‖Stationary.massCLM f‖ * ‖Stationary.massCLM g‖) +
      ‖Stationary.gradientCLM f‖ * ‖Stationary.gradientCLM g‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  refine hsq.trans ?_
  have hid : h1NormSq η f * h1NormSq η g -
      (η * (‖Stationary.massCLM f‖ * ‖Stationary.massCLM g‖) +
        ‖Stationary.gradientCLM f‖ * ‖Stationary.gradientCLM g‖) ^ 2 =
      η * (‖Stationary.massCLM f‖ * ‖Stationary.gradientCLM g‖ -
        ‖Stationary.gradientCLM f‖ * ‖Stationary.massCLM g‖) ^ 2 := by
    unfold h1NormSq
    ring
  linarith [mul_nonneg hη (sq_nonneg (‖Stationary.massCLM f‖ * ‖Stationary.gradientCLM g‖ -
    ‖Stationary.gradientCLM f‖ * ‖Stationary.massCLM g‖))]

/-- **The norm of (1.19) bounds the norm of `H¹`**: `min η 1 ‖f‖²_{H¹} ≤ ‖f‖²_{H¹,η}` for
`η ≥ 0`. -/
theorem min_mul_norm_sq_le_h1NormSq (hη : 0 ≤ η) (f : H) : min η 1 * ‖f‖ ^ 2 ≤ h1NormSq η f := by
  have h0 : 0 ≤ min η 1 := le_min hη zero_le_one
  rw [Stationary.norm_sq_eq_mass_add_gradient, h1NormSq, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _))

/-- **The norm of `H¹` bounds the norm of (1.19)**: `‖f‖²_{H¹,η} ≤ max η 1 ‖f‖²_{H¹}`. -/
theorem h1NormSq_le_max_mul_norm_sq (η : ℝ) (f : H) : h1NormSq η f ≤ max η 1 * ‖f‖ ^ 2 := by
  rw [Stationary.norm_sq_eq_mass_add_gradient, h1NormSq, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    (le_mul_of_one_le_left (sq_nonneg _) (le_max_right _ _))

end NavierStokes.Nonuniqueness.Exact
