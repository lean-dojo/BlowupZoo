/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/LinearODEParameterDependence.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.LinearFlowExistence

/-!
# Lipschitz dependence of a linear differential equation on a parameter

Solutions `x(t, p)` of `x' = A(t, p) x + f(t, p)` on `[a, b]` are Lipschitz in the parameter `p`,
uniformly in time, when the data are. `TorusEuler.linearODE_parameters_joint_continuous`: if
`|A| ≤ K`, `|x| ≤ C`, and `A(t, ·)`, `f(t, ·)` and `x(a, ·)` are Lipschitz with constants `L`, `H`,
`D`, then every `x(t, ·)` is Lipschitz with one constant `B`, and `x` is continuous in `(t, p)`. The
parameters form any pseudometric space, and the proof is Gronwall's inequality.
`Euler.Torus.Flow.HigherVariations` uses the lemma for label derivatives of a flow.

## Motivation

How much does the solution of a forced linear differential equation move when a parameter of
its coefficients moves? This module proves the uniform dependence on a parameter for continuous
linear equations, by Gronwall's inequality. In the construction the parameter is the label of a
particle, or the label and the phase, and the equation is an equation along particle paths. The
estimate is used for the derivatives of the flow of a parent in the label, which Proposition 5.1
of the paper (Section 5.2) bounds: there the variational equation of the flow is a linear
equation whose coefficient depends on the label. Proposition 5.1 supplies the coefficient bounds
for every step of the construction of Theorem 1.1.

## The idea

Let `x(·, p)` solve `x' = A(t, p) x + f(t, p)` for each parameter `p`. The difference of two
solutions solves a linear equation with the coefficient of the first and with the force
`(A(t, p) - A(t, q)) x(t, q) + f(t, p) - f(t, q)`. If `A` and `f` are Lipschitz in the parameter,
uniformly in time, and the solutions are bounded, this force is at most a constant times the
distance of `p` and `q`. Gronwall's inequality then bounds the difference of the solutions by a
constant times that distance, uniformly on the time interval. A family that is Lipschitz in the
parameter uniformly in time, and continuous in time for each parameter, is continuous in both
variables together.

## Main results

* **lemma** `TorusEuler.linearODE_parameters_joint_continuous`: for every pseudometric space `P`
  of parameters and every family `x(t, p)` on `[a, b]` with `x' = A(t, p) x + f(t, p)`: if
  `|A| ≤ K`, `A(t, ·)` and `f(t, ·)` are Lipschitz with constants `L` and `H` for all `t`, the
  initial value `x(a, ·)` is Lipschitz with constant `D`, and `|x| ≤ C`, then there is `B` such
  that every `x(t, ·)` is Lipschitz with constant `B`, and `x` is continuous on `[a, b] × P`.
* **lemma** `TorusEuler.gronwallBound_scale_initial_forcing`: Gronwall's bound is homogeneous of
  degree one in the pair of the initial bound and the bound of the force.

## Relations

The module uses Gronwall's inequality of Mathlib. Both lemmas are used in
`Euler.Torus.Flow.HigherVariations`, for the Lipschitz continuity in the label of the
derivatives of the flow and for the proof that they are Fréchet derivatives.
`Euler.Torus.Hierarchy.LinearODEHigherParameter` proves smooth dependence when the data are
smooth with values in the uniform norm.

## What stays open

The solutions `x(·, p)` and their bound `C` are inputs; existence is not proved here. The
constant is `B = gronwallBound D K (L C + H) (b - a)`, which grows exponentially in
`K (b - a)`. No derivative in the parameter is produced.
-/

@[expose] public section

open Set
open scoped NNReal

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Multiplying the initial bound and the forcing bound by the same factor multiplies
the Grönwall bound by that factor.

Statement: `gronwallBound (D d) K (F d) t = gronwallBound D K F t · d` for all real numbers. It
is used to write a Gronwall estimate whose initial value and force are both proportional to a
distance `d` as a constant times `d`. The proof unfolds the definition of the bound. -/
theorem gronwallBound_scale_initial_forcing (D K F d t : ℝ) :
    gronwallBound (D * d) K (F * d) t = gronwallBound D K F t * d := by
  by_cases hK : K = 0 <;> simp [gronwallBound, hK] <;> ring

omit [CompleteSpace E] in
/-- Uniform boundedness and Lipschitz dependence of the coefficients and
forcing give joint continuity of the closed-interval solution in time and
parameters. The parameter may include both the label and the phase.

Statement: let `a ≤ b`, let `P` be a pseudometric space, and for every `p` let `x(·, p)` have on
`[a, b]` the derivative `A(t, p) x(t, p) + f(t, p)`, within the interval. Assume, for all
`t ∈ [a, b]`: `|A(t, p)| ≤ K`, `A(t, ·)` is Lipschitz with constant `L`, `f(t, ·)` is Lipschitz
with constant `H`, and `|x(t, p)| ≤ C`; and let `x(a, ·)` be Lipschitz with constant `D`. Then
there is a constant `B` such that `x(t, ·)` is Lipschitz with constant `B` for every
`t ∈ [a, b]`, and `(t, p) ↦ x(t, p)` is continuous on `[a, b] × P`.

`Euler.Torus.Flow.HigherVariations` applies it to the variational equations of the flow of a
parent, with the label as the parameter. The proof applies Gronwall's inequality to the
difference of the solutions at two parameters, whose force is at most
`(L C + H)` times their distance. -/
theorem linearODE_parameters_joint_continuous
    {P : Type*} [PseudoMetricSpace P] {A : ℝ → P → E →L[ℝ] E} {x f : ℝ → P → E}
    {a b C : ℝ} {K L H D : ℝ≥0} (hab : a ≤ b) (hC : 0 ≤ C)
    (hA : ∀ t ∈ Icc a b, ∀ p, ‖A t p‖ ≤ K)
    (hAlip : ∀ t ∈ Icc a b, LipschitzWith L (A t))
    (hflip : ∀ t ∈ Icc a b, LipschitzWith H (f t))
    (h₀ : LipschitzWith D (x a))
    (hx : ∀ p, ∀ t ∈ Icc a b, HasDerivWithinAt (fun u => x u p)
      (A t p (x t p) + f t p) (Icc a b) t)
    (hX : ∀ t ∈ Icc a b, ∀ p, ‖x t p‖ ≤ C) :
    ∃ B : ℝ≥0, (∀ t ∈ Icc a b, LipschitzWith B (x t)) ∧
      ContinuousOn (Function.uncurry x) (Icc a b ×ˢ univ) := by
  let F := (L : ℝ) * C + H
  let B := gronwallBound D K F (b - a)
  have hF₀ : 0 ≤ F := add_nonneg (mul_nonneg L.coe_nonneg hC) H.coe_nonneg
  have hB₀ : 0 ≤ B := by
    have hmon := gronwallBound_mono D.coe_nonneg hF₀ K.coe_nonneg (sub_nonneg.mpr hab)
    rw [gronwallBound_x0] at hmon
    exact D.coe_nonneg.trans hmon
  -- Gronwall for the difference of the solutions at two parameters
  have hDiff (t : ℝ) (ht : t ∈ Icc a b) (p q : P) :
      ‖x t p - x t q‖ ≤ B * dist p q := by
    let Δ (u : ℝ) := x u p - x u q
    let dΔ (u : ℝ) := A u p (Δ u) + (A u p - A u q) (x u q) + (f u p - f u q)
    have hΔ (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt Δ (dΔ u) (Icc a b) u := by
      refine ((hx p u hu).sub (hx q u hu)).congr_deriv ?_
      simp only [dΔ, Δ, sub_apply, map_sub]
      abel
    have hinit : ‖Δ a‖ ≤ (D : ℝ) * dist p q := by
      simpa only [dist_eq_norm] using h₀.dist_le_mul p q
    -- the difference solves the equation at `p` with a force of size `(L C + H) dist p q`
    have hrate (u : ℝ) (hu : u ∈ Icc a b) : ‖dΔ u‖ ≤ K * ‖Δ u‖ + F * dist p q := by
      have hap := (A u p).le_of_opNorm_le (hA u hu p) (Δ u)
      have haΔ : ‖A u p - A u q‖ ≤ (L : ℝ) * dist p q := by
        simpa only [dist_eq_norm] using (hAlip u hu).dist_le_mul p q
      have hfΔ : ‖f u p - f u q‖ ≤ (H : ℝ) * dist p q := by
        simpa only [dist_eq_norm] using (hflip u hu).dist_le_mul p q
      have haX : ‖(A u p - A u q) (x u q)‖ ≤ ((L : ℝ) * dist p q) * C :=
        ((A u p - A u q).le_opNorm _).trans
          (mul_le_mul haΔ (hX u hu q) (norm_nonneg _) (mul_nonneg L.coe_nonneg dist_nonneg))
      calc
        _ ≤ ‖A u p (Δ u)‖ + ‖(A u p - A u q) (x u q)‖ + ‖f u p - f u q‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ K * ‖Δ u‖ + ((L : ℝ) * dist p q) * C + H * dist p q :=
          add_le_add (add_le_add hap haX) hfΔ
        _ = _ := by unfold F; ring
    have hbound := norm_le_gronwallBound_of_norm_deriv_right_le (HasDerivWithinAt.continuousOn hΔ)
      (fun u hu => (hΔ u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu))
      hinit (fun u hu => hrate u (Ico_subset_Icc_self hu)) t ht
    rw [gronwallBound_scale_initial_forcing] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right
      (gronwallBound_mono D.coe_nonneg hF₀ K.coe_nonneg (sub_le_sub_right ht.2 a)) dist_nonneg)
  have hL (t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith ⟨B, hB₀⟩ (x t) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [dist_eq_norm]
      exact hDiff t ht p q
  -- Lipschitz in the parameter uniformly in time, and continuous in time: jointly continuous
  exact ⟨⟨B, hB₀⟩, hL, continuousOn_prod_of_continuousOn_lipschitzOnWith' _ ⟨B, hB₀⟩
    (fun t ht => (hL t ht).lipschitzOnWith)
    (fun p _ => HasDerivWithinAt.continuousOn (hx p))⟩

end TorusEuler
