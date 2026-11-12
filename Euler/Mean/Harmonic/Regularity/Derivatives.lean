/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import PDE.FDeriv.Laplacian.Intrinsic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Derivatives of harmonic functions

Coordinate derivatives of a smooth harmonic function are harmonic on the same open set, because
partial derivatives commute with the Laplacian. That commutation is LeanPDE's
`InnerProductSpace.partialDeriv_laplacian`.

## Main results

* `partialDeriv_harmonic_on`: derivatives of harmonic functions are harmonic.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanHarmonic

open PDE (partialDeriv)
open InnerProductSpace Laplacian
open scoped ContDiff Topology

/-- Differentiating a harmonic function preserves harmonicity on the same open set. -/
theorem partialDeriv_harmonic_on (f : ℝ^3 → ℝ) (hf : ContDiff ℝ ∞ f)
    (U : Set ℝ^3) (hU : IsOpen U) (hh : ∀ x ∈ U, Δ f x = 0) (i : Fin 3) :
    ∀ x ∈ U, Δ (∂[i] f) x = 0 := by
  intro x hx
  rw [← InnerProductSpace.partialDeriv_laplacian i (hf.of_le (by simp))]
  have heq : Δ f =ᶠ[nhds x] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hh y hy
  unfold partialDeriv
  rw [heq.fderiv_eq]
  simp

end EulerMeanHarmonic
