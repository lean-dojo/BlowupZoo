/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Differentiable orbits of isometric actions

For an additive action of a parameter space by linear isometries, differentiability of an orbit at
zero gives differentiability everywhere, with derivative the translated derivative at zero. Orbits
and translated derivatives depend uniformly on the vector and the derivative. The spatial and
angular translations of the Sobolev spaces are actions of this kind.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.IsometricAction

open Filter
open scoped Topology

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An orbit differentiable at zero is differentiable at every parameter, with the translated
derivative. -/
theorem hasFDerivAt_all (τ : P → E →ₗᵢ[ℝ] E)
    (hadd : ∀ a b u, τ a (τ b u) = τ (a + b) u)
    (u : E) (D : P →L[ℝ] E) (h : HasFDerivAt (fun a ↦ τ a u) D 0) (a : P) :
    HasFDerivAt (fun b ↦ τ b u) ((τ a).toContinuousLinearMap.comp D) a := by
  have hs := (τ a).toContinuousLinearMap.hasFDerivAt.comp (0 : P) h
  have hs' : HasFDerivAt (fun b : P ↦ τ a (τ b u))
      ((τ a).toContinuousLinearMap.comp D) (a - a) := by
    simpa only [sub_self, Function.comp_def, LinearIsometry.coe_toContinuousLinearMap] using hs
  have hsub : HasFDerivAt (fun b : P ↦ b - a) (ContinuousLinearMap.id ℝ P) a := by fun_prop
  have hd := HasFDerivAt.comp (f := fun b : P ↦ b - a) a hs' hsub
  have he : (fun b : P ↦ τ a (τ (b - a) u)) = fun b : P ↦ τ b u := by cas
  simpa only [Function.comp_def, id_eq, sub_self, he, ContinuousLinearMap.comp_id] using hd

/-- Translated derivatives converge uniformly in the parameter when the derivatives converge. -/
private theorem derivatives_tendstoUniformly (τ : P → E →ₗᵢ[ℝ] E) {ι : Type*} {l : Filter ι}
    (D : ι → P →L[ℝ] E) (D₀ : P →L[ℝ] E) (hD : Tendsto D l (𝓝 D₀)) :
    TendstoUniformly (fun n a ↦ (τ a).toContinuousLinearMap.comp (D n))
      (fun a ↦ (τ a).toContinuousLinearMap.comp D₀) l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hD.eventually (Metric.ball_mem_nhds D₀ hε)] with n hn a
  have hb : dist ((τ a).toContinuousLinearMap.comp D₀)
      ((τ a).toContinuousLinearMap.comp (D n)) ≤ dist D₀ (D n) := by
    rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map] using (D₀ - D n).le_opNorm v
  exact hb.trans_lt (by simpa only [Metric.mem_ball, dist_comm] using hn)

/-- Derivatives of an isometric orbit form a closed operator. -/
theorem hasFDerivAt_limit (τ : P → E →ₗᵢ[ℝ] E)
    (hadd : ∀ a b u, τ a (τ b u) = τ (a + b) u) (hzero : ∀ u, τ 0 u = u)
    (u : ℕ → E) (D : ℕ → P →L[ℝ] E) (u₀ : E) (D₀ : P →L[ℝ] E)
    (h : ∀ n, HasFDerivAt (fun a ↦ τ a (u n)) (D n) 0)
    (hu : Tendsto u atTop (𝓝 u₀)) (hD : Tendsto D atTop (𝓝 D₀)) :
    HasFDerivAt (fun a ↦ τ a u₀) D₀ 0 := by
  have hh := hasFDerivAt_of_tendstoUniformly (derivatives_tendstoUniformly τ D D₀ hD)
    (fun n a ↦ hasFDerivAt_all τ hadd (u n) (D n) (h n) a)
    (fun a ↦ (τ a).continuous.continuousAt.tendsto.comp hu) (0 : P)
  have hz : (τ 0).toContinuousLinearMap.comp D₀ = D₀ := by
    ext a
    exact hzero (D₀ a)
  rwa [hz] at hh

end Euler.IsometricAction
