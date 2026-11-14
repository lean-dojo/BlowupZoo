/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Parametric.ODE
public import NavierStokes.Analysis.Calculus.CompactSmoothFamily

/-!
# Smooth dependence of finite-interval ODE solutions

The pulse equation of Section 7.2 of the paper reduces to a linear ODE along each pulse, with
coefficients and forcing depending on parameters. `odeFamily` is the solution on `[a, b]` for
jointly smooth coefficient and forcing families, and it depends smoothly on the parameter. The
families are lifted to curve-valued maps by `CompactSmoothFamily`, and the solution keeps its
initial value.

## Main definitions

* `odeFamily`: the solution on `[a, b]` as a function of the parameter.

## Main results

* `contDiffOn_odeFamily_of_joint`: the solution family is smooth.
* `odeFamily_initial`: it takes the prescribed initial value at `a`.
-/

public section

namespace NavierStokes.SmoothPathFamily

noncomputable section

open Set CompactSmoothFamily
open scoped Topology ContDiff

universe u

variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b : ℝ}

section ODE

variable [CompleteSpace E] (hab : a ≤ b)

/-- The finite-interval ODE solution for the supplied joint coefficient
and forcing families. -/
@[expose] noncomputable def odeFamily (A : P × ℝ → E →L[ℝ] E) (x₀ : P → E)
    (f : P × ℝ → E) (p : P) : C(Icc a b, E) :=
  ParametricODE.solution hab (family (Icc a b) A p) (x₀ p) (family (Icc a b) f p)

/-- Jointly smooth coefficients, forcing and initial data give a smooth solution family on `U`. -/
theorem contDiffOn_odeFamily_of_joint (U : Set P) (V : Set ℝ)
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V)
    (A : P × ℝ → E →L[ℝ] E) (x₀ : P → E) (f : P × ℝ → E)
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ V)) (hx₀ : ContDiffOn ℝ ∞ x₀ U)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (odeFamily hab A x₀ f) U :=
  ParametricODE.contDiffOn_solution_family hab (family (Icc a b) A) x₀ (family (Icc a b) f)
    (contDiffOn_family_of_joint (Icc a b) U V hU hV hI A hA) hx₀
    (contDiffOn_family_of_joint (Icc a b) U V hU hV hI f hf)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The solution family takes the prescribed initial value at `a`. -/
theorem odeFamily_initial (A : P × ℝ → E →L[ℝ] E) (x₀ : P → E)
    (f : P × ℝ → E) (p : P) :
    odeFamily hab A x₀ f p ⟨a, le_rfl, hab⟩ = x₀ p :=
  ParametricODE.solution_initial hab (family (Icc a b) A p) (x₀ p) (family (Icc a b) f p)

end ODE

end

end NavierStokes.SmoothPathFamily
