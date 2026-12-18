/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Calculus.ODE.TangentProjection
import PDE.Analysis.ODE.Volterra
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Existence on finite intervals for the projected tangent equation

Proposition 7.2 solves the principal amplitude equation (7.5) on the whole pulse interval through
the projected evolution operator `A_Φ` of (7.6). The ODE facts behind that step are the Picard
argument on all continuous curves on a compact interval, which gives a contracting iterate of the
Picard map for a globally Lipschitz field, and Lipschitz bounds and uniqueness for linear equations
with continuous operator coefficients.

## Main definitions

* `IntervalSystem`: a continuous, globally Lipschitz vector field on a compact time interval.
* `IntervalSystem.next`: the Picard map on continuous curves on the interval.
* `projectedOperator`: the operator `A_Φ` of (7.6) with the viscous damping.

## Main results

* `IntervalSystem.exists_contracting_iterate`: some iterate of the Picard map is a contraction.
* `linear_uniform_lipschitz`: a continuous operator coefficient on `[a, b]` gives a common
  Lipschitz bound.
* `linear_solution_unique`: two solutions of a linear equation that agree at `a` agree on
  `[a, b]`.
* `projectedOperator_apply`: `projectedOperator` minus the projected forcing is the projected
  right side of the amplitude equation.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.2: the projected operator `A_Φ` of (7.6) and the existence and uniqueness of the
  amplitude in (7.13).
-/

public section

namespace NavierStokes.TangentODE

noncomputable section

open Filter Function Set Metric intervalIntegral MeasureTheory
open scoped Topology NNReal ENNReal Nat Interval InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]

/-- A continuous vector field, globally Lipschitz in its state variable, on a compact time
interval, with an initial value. -/
structure IntervalSystem (E : Type*) [NormedAddCommGroup E] where
  /-- The initial time. -/
  left : ℝ
  /-- The final time. -/
  right : ℝ
  /-- The initial time is no later than the final time. -/
  ordered : left ≤ right
  /-- The initial value at time `left`. -/
  initial : E
  /-- The vector field `F(t, x)`. -/
  field : ℝ → E → E
  /-- The Lipschitz constant of `field t` for each time in the interval. -/
  lip : ℝ≥0
  /-- The vector field is uniformly Lipschitz in space at every time of the closed interval. -/
  lipschitz : ∀ t ∈ Icc left right, LipschitzWith lip (field t)
  /-- The vector field is jointly continuous on the closed interval times the state space. -/
  continuous : Continuous (fun p : Icc left right × E ↦ field p.1 p.2)

namespace IntervalSystem

variable (v : IntervalSystem E)

/-- Projection of the real line onto the time interval. -/
@[expose] def proj : ℝ → Icc v.left v.right := projIcc v.left v.right v.ordered

/-- The vector field along a curve on the interval, extended constantly outside it. -/
@[expose] def composeField (f : C(Icc v.left v.right, E)) (t : ℝ) : E :=
  v.field (v.proj t) (IccExtend v.ordered f t)

/-- The composed field is continuous. -/
private theorem continuous_composeField (f : C(Icc v.left v.right, E)) :
    Continuous (v.composeField f) :=
  v.continuous.comp ((continuous_projIcc (h := v.ordered)).prodMk
    (continuous_IccExtend_iff.mpr f.continuous))

/-- The composed field is interval integrable. -/
private theorem integrable_composeField (f : C(Icc v.left v.right, E)) (a b : ℝ) :
    IntervalIntegrable (v.composeField f) volume a b :=
  (v.continuous_composeField f).intervalIntegrable _ _

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- The Picard integral `x₀ + ∫ₗᵗ F(s, f s) ds` of a curve. -/
@[expose] def integralCurve (f : C(Icc v.left v.right, E)) (t : ℝ) : E :=
  v.initial + ∫ s in v.left..t, v.composeField f s

/-- The Picard integral has the composed field as derivative. -/
private theorem hasDerivAt_integralCurve (f : C(Icc v.left v.right, E)) (t : ℝ) :
    HasDerivAt (v.integralCurve f) (v.composeField f t) t :=
  (integral_hasDerivAt_right (v.integrable_composeField f _ _)
    ((v.continuous_composeField f).stronglyMeasurableAtFilter _ _)
    (v.continuous_composeField f).continuousAt).const_add v.initial

/-- The Picard map on continuous curves on the interval. -/
@[expose] def next (f : C(Icc v.left v.right, E)) : C(Icc v.left v.right, E) :=
  ⟨fun t ↦ v.integralCurve f t,
    by
      exact (continuous_iff_continuousAt.mpr (fun t ↦
        (v.hasDerivAt_integralCurve f t).continuousAt)).comp continuous_subtypeVal⟩

/-- The Picard map evaluated at a time. -/
private theorem next_apply (f : C(Icc v.left v.right, E)) (t : Icc v.left v.right) :
    v.next f t = v.initial + ∫ s in v.left..t, v.composeField f s := by rfl

/-- Some iterate of the Picard map is a contraction. -/
theorem exists_contracting_iterate :
    ∃ (N : ℕ) (K : ℝ≥0), ContractingWith K v.next^[N] := by
  refine PDE.Analysis.ODE.exists_contractingWith_iterate_volterra ⟨v.left, left_mem_Icc.2 v.ordered⟩
    v.next v.composeField v.initial v.lip
    (fun f ↦ (v.continuous_composeField f).continuousOn.integrableOn_compact isCompact_Icc)
    v.next_apply ?_
  intro f g t
  simpa only [composeField, proj, projIcc_val, IccExtend_val, dist_eq_norm] using
    (v.lipschitz t t.property).norm_sub_le (f t) (g t)

end IntervalSystem

variable [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- For a continuous operator coefficient `A` on `[a, b]` and any forcing `g`, the maps
`x ↦ A t x + g t` share one Lipschitz constant. -/
theorem linear_uniform_lipschitz {a b : ℝ} (hab : a ≤ b)
    (A : ℝ → E →L[ℝ] E) (g : ℝ → E) (hA : ContinuousOn A (Icc a b)) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith L (fun x ↦ A t x + g t) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hC0 : 0 ≤ C := (norm_nonneg (A a)).trans (hC a ⟨le_rfl, hab⟩)
  refine ⟨⟨C, hC0⟩, fun t ht ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_add_right]
  exact ((A t).lipschitzWith.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right (hC t ht) dist_nonneg)

omit [CompleteSpace E] in
/-- Two solutions of `u' = A t u + g t` on `[a, b]` that agree at `a` agree on `[a, b]`. -/
theorem linear_solution_unique {a b : ℝ} (hab : a ≤ b)
    (A : ℝ → E →L[ℝ] E) (g : ℝ → E) (hA : ContinuousOn A (Icc a b))
    {u w : ℝ → E}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (A t (u t) + g t) t)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (A t (w t) + g t) t)
    (hinit : u a = w a) : EqOn u w (Icc a b) := by
  obtain ⟨L, hL⟩ := linear_uniform_lipschitz hab A g hA
  exact ODE_solution_unique_of_mem_Icc_right
    (s := fun _ ↦ Set.univ) (v := fun t x ↦ A t x + g t)
    (fun t ht ↦ (hL t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hu t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ ↦ Set.mem_univ _)
    (fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hw t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ ↦ Set.mem_univ _) hinit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The projected evolution operator `A_Φ` of (7.6) minus the damping `δ`: `-K + n (nᵀ K - n'ᵀ) /
|n|² - δ`. -/
@[expose] def projectedOperator (n n' : H) (K : H →L[ℝ] H) (δ : ℝ) : H →L[ℝ] H :=
  -K + (((innerSL ℝ n).comp K - innerSL ℝ n').smulRight ((⟪n, n⟫_ℝ)⁻¹ • n)) -
    δ • ContinuousLinearMap.id ℝ H

/-- The projected operator minus the projected forcing is the projected right side of the amplitude
equation: `A_Φ x - proj_{n^⊥} f = projectedRhs n n' x (K x) f δ`. -/
theorem projectedOperator_apply (n n' x f : H) (K : H →L[ℝ] H) (δ : ℝ) :
    projectedOperator n n' K δ x - TangentProjection.tangentProj n f =
      TangentProjection.projectedRhs n n' x (K x) f δ := by
  simp only [projectedOperator, sub_apply, add_apply,
    neg_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_apply,
    ContinuousLinearMap.id_apply, TangentProjection.projectedRhs, smul_smul]
  congr 3

variable [CompleteSpace H]

end

end NavierStokes.TangentODE
