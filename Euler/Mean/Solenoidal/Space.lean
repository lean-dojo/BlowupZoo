/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Calculus.Spatial.Vector
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Gradient.Basic
import PDE.Analysis.Calculus.DivergenceTrace
public import PDE.Analysis.Integration.InnerProductByParts
import PDE.FDeriv.Operators
import Mathlib.Analysis.SpecialFunctions.Bernstein
import PDE.Analysis.Calculus.Gradient

/-!
# The solenoidal space for the mean inverse

Vector L² on ℝ³ with Lebesgue measure. The gradient space is the closure of gradients of
compactly supported smooth scalars, and the solenoidal space `L²σ` is its orthogonal complement.
Membership in `L²σ` is the weak divergence condition `∫ ∇φ · u = 0`. The Helmholtz projection
`Pσ` of (3.24) is the orthogonal projection onto `L²σ`, with kernel the gradient space.
Smoothness and support of gradients and the pairing `∫ ∇φ · u = -∫ φ div u` are LeanPDE's
`contDiff_top_gradient`, `HasCompactSupport.gradient` and
`integral_inner_gradient_eq_neg_integral_mul_divergence`.

## Main definitions

* `L2`: vector L² on ℝ³.
* `gradientSpace`: the closed gradient space.
* `solenoidalSpace`: the solenoidal space `L²σ`.
* `solenoidalProjection`: the Helmholtz projection `Pσ`.

## Main results

* `mem_solenoidal_iff`: `L²σ` is the weak divergence-free condition.
* `solenoidal_orthogonal`: the orthogonal complement of `L²σ` is the gradient space.
* `smooth_mem_solenoidal`: smooth divergence-free L² fields are in `L²σ`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanSolenoidal

open MeasureTheory InnerProductSpace EulerSmoothLimit
open scoped ContDiff ENNReal NNReal Gradient

/-- Vector L² on ℝ³. -/
abbrev L2 := MeasureTheory.Lp ℝ^3 2 (volume : Measure ℝ^3)

/-- The gradient of a smooth compactly supported scalar is in L². -/
theorem gradient_memLp {φ : ℝ^3 → ℝ}
    (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    MemLp (∇ φ) 2 (volume : Measure ℝ^3) :=
  (PDE.Analysis.contDiff_top_gradient hs).continuous.memLp_of_hasCompactSupport hc.gradient

/-- The gradient of a smooth compactly supported scalar, as an L² field. -/
def testGradient (φ : ℝ^3 → ℝ) (hc : HasCompactSupport φ)
    (hs : ContDiff ℝ ∞ φ) : L2 :=
  (gradient_memLp hc hs).toLp (∇ φ)

/-- The L² test gradient agrees almost everywhere with the gradient. -/
theorem testGradient_ae (φ : ℝ^3 → ℝ) (hc : HasCompactSupport φ)
    (hs : ContDiff ℝ ∞ φ) : testGradient φ hc hs =ᵐ[volume] ∇ φ :=
  (gradient_memLp hc hs).coeFn_toLp

/-- Gradients of smooth compactly supported scalars. -/
@[expose] def gradientGenerators : Set L2 :=
  {g | ∃ φ : ℝ^3 → ℝ, HasCompactSupport φ ∧ ContDiff ℝ ∞ φ ∧
    g =ᵐ[volume] ∇ φ}

/-- The gradient space, the closed span of the test gradients. -/
@[expose] def gradientSpace : Submodule ℝ L2 :=
  (Submodule.span ℝ gradientGenerators).topologicalClosure

/-- The gradient space is closed. -/
theorem gradientSpace_closed : IsClosed (gradientSpace : Set L2) :=
  (Submodule.span ℝ gradientGenerators).isClosed_topologicalClosure

/-- The gradient space is complete, being closed in `L²`. -/
instance : CompleteSpace gradientSpace := gradientSpace_closed.completeSpace_coe

/-- The solenoidal space `L²σ`, the orthogonal complement of the gradient space. -/
@[expose] def solenoidalSpace : Submodule ℝ L2 := gradientSpace.orthogonal

/-- The solenoidal space is complete, being closed in `L²`. -/
instance : CompleteSpace solenoidalSpace :=
  gradientSpace.isClosed_orthogonal.completeSpace_coe

/-- Test gradients lie in the gradient space. -/
theorem testGradient_mem (φ : ℝ^3 → ℝ) (hc : HasCompactSupport φ)
    (hs : ContDiff ℝ ∞ φ) : testGradient φ hc hs ∈ gradientSpace :=
  (Submodule.span ℝ gradientGenerators).le_topologicalClosure
    (Submodule.subset_span ⟨φ, hc, hs, testGradient_ae φ hc hs⟩)

/-- Solenoidal fields satisfy `∫ ∇φ · u = 0` for all test scalars. -/
theorem weak_divergence_test {u : L2} (hu : u ∈ solenoidalSpace)
    (φ : ℝ^3 → ℝ) (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    ∫ x, ⟪∇ φ x, u x⟫_ℝ = 0 := by
  have h := hu (testGradient φ hc hs) (testGradient_mem φ hc hs)
  rw [MeasureTheory.L2.inner_def] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [testGradient_ae φ hc hs] with x hx
  rw [hx]

/-- `u ∈ L²σ` if and only if `∫ ∇φ · u = 0` for every smooth compactly supported scalar `φ`. -/
theorem mem_solenoidal_iff (u : L2) : u ∈ solenoidalSpace ↔
    ∀ φ : ℝ^3 → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ →
      ∫ x, ⟪∇ φ x, u x⟫_ℝ = 0 := by
  constructor
  · exact fun hu ↦ weak_divergence_test hu
  · intro hu
    let K := (innerSL ℝ u).ker
    have hg : Submodule.span ℝ gradientGenerators ≤ K := by
      apply Submodule.span_le.2
      rintro g ⟨φ, hc, hs, hg⟩
      change ⟪u, g⟫_ℝ = 0
      rw [real_inner_comm, MeasureTheory.L2.inner_def]
      calc
        (∫ x, ⟪g x, u x⟫_ℝ) = ∫ x, ⟪∇ φ x, u x⟫_ℝ := by
          apply integral_congr_ae
          filter_upwards [hg] with x hx
          rw [hx]
        _ = 0 := hu φ hc hs
    have hclosure : gradientSpace ≤ K :=
      (Submodule.span ℝ gradientGenerators).topologicalClosure_minimal hg
        (innerSL ℝ u).isClosed_ker
    intro g hg
    rw [real_inner_comm]
    exact hclosure hg

/-- The Helmholtz projection `Pσ` onto `L²σ`. -/
@[expose] def solenoidalProjection : L2 →L[ℝ] L2 := solenoidalSpace.starProjection

/-- The Helmholtz projection lands in `L²σ`. -/
theorem solenoidalProjection_mem (u : L2) :
    solenoidalProjection u ∈ solenoidalSpace := solenoidalSpace.starProjection_apply_mem u

/-- The Helmholtz projection does not increase the norm. -/
theorem solenoidalProjection_apply_norm_le (u : L2) : ‖solenoidalProjection u‖ ≤ ‖u‖ :=
  solenoidalSpace.norm_starProjection_apply_le u

/-- The orthogonal complement of `L²σ` is the gradient space. -/
private theorem solenoidal_orthogonal : solenoidalSpace.orthogonal = gradientSpace :=
  gradientSpace.orthogonal_orthogonal

/-- `u - Pσ u` lies in the gradient space. -/
theorem sub_solenoidalProjection_mem_gradient (u : L2) :
    u - solenoidalProjection u ∈ gradientSpace := by
  rw [← solenoidal_orthogonal]
  exact solenoidalSpace.sub_starProjection_mem_orthogonal u

/-- `Pσ u = 0` exactly when `u` is in the gradient space. -/
theorem solenoidalProjection_eq_zero_iff (u : L2) :
    solenoidalProjection u = 0 ↔ u ∈ gradientSpace := by
  change u ∈ solenoidalSpace.starProjection.ker ↔ u ∈ gradientSpace
  rw [Submodule.ker_starProjection, solenoidal_orthogonal]

/-- Gradients are orthogonal to solenoidal fields. -/
theorem pressure_pairing_zero {p u : L2} (hp : p ∈ gradientSpace)
    (hu : u ∈ solenoidalSpace) : ⟪p, u⟫_ℝ = 0 := hu p hp

section ClassicalFields

open EulerVectorCalculus

/-- Classical integration by parts against a compact smooth test, on R³. -/
theorem gradient_test_integration_by_parts (u : ℝ^3 → ℝ^3)
    (hu : ContDiff ℝ ∞ u) (φ : ℝ^3 → ℝ)
    (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    (∫ x, ⟪∇ φ x, u x⟫_ℝ) = -∫ x, φ x * divergence u x := by
  rw [PDE.Analysis.integral_inner_gradient_eq_neg_integral_mul_divergence
    (hs.of_le (by simp)) (hu.of_le (by simp)) hc]
  simp only [PDE.Analysis.divergence_eq_trace_fderiv (hu.differentiable (by simp) _)]
  rfl

/-- A smooth divergence-free L² field lies in `L²σ`. -/
theorem smooth_mem_solenoidal (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u)
    (hLp : MemLp u 2 (volume : Measure ℝ^3))
    (hdiv : ∀ x, divergence u x = 0) : hLp.toLp u ∈ solenoidalSpace := by
  apply (mem_solenoidal_iff _).2
  intro φ hc hs
  calc
    (∫ x, ⟪∇ φ x, hLp.toLp u x⟫_ℝ) = ∫ x, ⟪∇ φ x, u x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [hLp.coeFn_toLp] with x hx
      rw [hx]
    _ = -∫ x, φ x * divergence u x := gradient_test_integration_by_parts u hu φ hc hs
    _ = 0 := by simp only [hdiv, mul_zero, integral_zero, neg_zero]

/-- A smooth L² curl lies in `L²σ`. -/
theorem curl_mem_solenoidal (ψ : Fin 3 → ℝ^3 → ℝ)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hLp : MemLp (curl ψ) 2 (volume : Measure ℝ^3)) :
    hLp.toLp (curl ψ) ∈ solenoidalSpace :=
  smooth_mem_solenoidal (curl ψ) (contDiff_curl ψ hψ) hLp (divergence_curl ψ hψ)

end ClassicalFields

end EulerMeanSolenoidal
