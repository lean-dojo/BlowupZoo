/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Pullback along the oscillating graph

The linear graph `v ↦ (v, k⟪m, v⟫)` that carries the phase, the constant lifted direction
`v ↦ (κv, ⟪m, v⟫)`, and the chain rule relating them when `kκ = 1`. A pressure field whose
lifted derivatives are closed has a scalar potential on the graph.

## Main definitions

* `graphMap`, `liftedDirection`

## Main results

* `graph_fderiv`: the chain rule along the graph map.
* `exists_potential_of_symmetric_fderiv`: a smooth field with symmetric derivative is a gradient.
* `exists_graph_potential_of_lifted_closed`: the graph potential of a closed lifted field.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.GraphPullback

open InnerProductSpace Set
open scoped ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The linear graph carrying the oscillating phase. -/
@[expose] def graphMap (k : ℝ) (m : E) : E →L[ℝ] (E × ℝ) :=
  (ContinuousLinearMap.id ℝ E).prod (k • toDual ℝ E m)

/-- The constant lifted differential direction associated with a spatial vector. -/
@[expose] def liftedDirection (κ : ℝ) (m : E) : E →L[ℝ] (E × ℝ) :=
  (κ • ContinuousLinearMap.id ℝ E).prod (toDual ℝ E m)

/-- The graph map sends `v` to `(v, k⟪m, v⟫)`. -/
theorem graphMap_apply (k : ℝ) (m v : E) : graphMap k m v = (v, k * ⟪m, v⟫_ℝ) := by rfl

/-- The lifted direction of `v` is `(κv, ⟪m, v⟫)`. -/
theorem liftedDirection_apply (κ : ℝ) (m v : E) :
    liftedDirection κ m v = (κ • v, ⟪m, v⟫_ℝ) := by rfl

/-- When `kκ = 1` the graph map is `k` times the lifted direction. -/
private theorem graphMap_eq_smul_liftedDirection (k κ : ℝ) (hκ : k * κ = 1) (m v : E) :
    graphMap k m v = k • liftedDirection κ m v := by
  rw [graphMap_apply, liftedDirection_apply]
  ext <;> simp [smul_smul, hκ]

/-- Chain rule for a pullback along the graph map, written with the lifted direction. -/
theorem graph_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E × ℝ → F) (k κ : ℝ) (hκ : k * κ = 1) (m x v : E)
    (hf : DifferentiableAt ℝ f (graphMap k m x)) :
    fderiv ℝ (fun y ↦ f (graphMap k m y)) x v =
      k • fderiv ℝ f (graphMap k m x) (liftedDirection κ m v) := by
  have h : HasFDerivAt (fun y ↦ f (graphMap k m y))
      ((fderiv ℝ f (graphMap k m x)).comp (graphMap k m)) x :=
    hf.hasFDerivAt.comp x (graphMap k m).hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply,
      graphMap_eq_smul_liftedDirection k κ hκ m v, map_smul]

/-- A smooth vector field with symmetric derivative has a smooth scalar potential. -/
theorem exists_potential_of_symmetric_fderiv (v : E → E) (hv : ContDiff ℝ ∞ v)
    (hsymm : ∀ x a b, ⟪fderiv ℝ v x a, b⟫_ℝ = ⟪fderiv ℝ v x b, a⟫_ℝ) :
    ∃ p : E → ℝ, ContDiff ℝ ∞ p ∧ ∀ x, ∇ p x = v x := by
  let form : E → E →L[ℝ] ℝ := fun x ↦ toDual ℝ E (v x)
  have hω : ContDiff ℝ ∞ form := (toDual ℝ E).toContinuousLinearEquiv.contDiff.comp hv
  have hωd (x : E) : HasFDerivAt form
      ((toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ v x)) x :=
    (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
      ((hv.differentiable (by simp)) x).hasFDerivAt
  obtain ⟨p, hp⟩ :=
      (convex_univ : Convex ℝ (univ : Set E)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (hω.differentiable (by simp)).differentiableOn (fun x _ a b ↦ by
      rw [(hωd x).fderiv]
      change ⟪fderiv ℝ v x a, b⟫_ℝ = ⟪fderiv ℝ v x b, a⟫_ℝ
      exact hsymm x a b)
  have hp' (x : E) : HasFDerivAt p (form x) x := hp x (mem_univ _)
  have hpd : Differentiable ℝ p := fun x ↦ (hp' x).differentiableAt
  have hpf : fderiv ℝ p = form := funext (fun x ↦ (hp' x).fderiv)
  refine ⟨p, ?_, ?_⟩
  · rw [contDiff_infty_iff_fderiv]
    exact ⟨hpd, by rwa [hpf]⟩
  · intro x
    rw [gradient, (hp' x).fderiv]
    exact (toDual ℝ E).symm_apply_apply (v x)

/-- Closedness for the lifted derivatives becomes a scalar pressure potential on the graph. -/
theorem exists_graph_potential_of_lifted_closed (p : E × ℝ → E)
    (hp : ContDiff ℝ ∞ p) (k κ : ℝ) (hκ : k * κ = 1) (m : E)
    (hclosed : ∀ z a b,
      ⟪fderiv ℝ p z (liftedDirection κ m a), b⟫_ℝ =
        ⟪fderiv ℝ p z (liftedDirection κ m b), a⟫_ℝ) :
    ∃ q : E → ℝ, ContDiff ℝ ∞ q ∧
      ∀ x, ∇ q x = κ • p (graphMap k m x) := by
  let v : E → E := fun x ↦ κ • p (graphMap k m x)
  have hv : ContDiff ℝ ∞ v := (hp.comp (graphMap k m).contDiff).const_smul κ
  apply exists_potential_of_symmetric_fderiv v hv
  intro x a b
  have hg := (hp.differentiable (by simp)) (graphMap k m x)
  have hd : fderiv ℝ v x = κ • fderiv ℝ (fun y ↦ p (graphMap k m y)) x := by
    exact ((hg.comp x (graphMap k m).differentiableAt).hasFDerivAt.const_smul κ).fderiv
  rw [hd]
  simp only [smul_apply, real_inner_smul_left, graph_fderiv p k κ hκ m x a hg,
    graph_fderiv p k κ hκ m x b hg]
  rw [hclosed]

end Euler.GraphPullback

end
