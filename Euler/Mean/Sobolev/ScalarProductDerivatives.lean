/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Harmonic.Regularity.Laplacian

/-!
# Coordinate product rules

The second-order Leibniz rule for coordinate partial derivatives of scalar functions on ℝ³, used
for the localized harmonic function `η h`. It is assembled from LeanPDE's sum and product rules
for `partialDeriv`.

## Main results

* `secondPartial_mul`: the Leibniz rule for a pure second partial derivative.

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

open InnerProductSpace PDE
open scoped ContDiff

/-- Second-order Leibniz rule for a pure second partial derivative. -/
theorem secondPartial_mul (f g : ℝ^3 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : ℝ^3) :
    ∂[i] ∂[i] (f * g) x = g x * ∂[i] ∂[i] f x + 2 * ∂[i] f x * ∂[i] g x +
        f x * ∂[i] ∂[i] g x := by
  have hdf : ContDiff ℝ ∞ (fun y ↦ ∂[i] f y) := contDiff_top_partialDeriv hf
  have hdg : ContDiff ℝ ∞ (fun y ↦ ∂[i] g y) := contDiff_top_partialDeriv hg
  change ∂[i] (fun y ↦ ∂[i] (fun z ↦ f z * g z) y) x =
    g x * ∂[i] (fun y ↦ ∂[i] f y) x + 2 * ∂[i] f x * ∂[i] g x +
      f x * ∂[i] (fun y ↦ ∂[i] g y) x
  rw [partialDeriv_mul_of_contDiff i (hf.of_le (by simp)) (hg.of_le (by simp)),
    partialDeriv_add ((hdf.mul hg).differentiable (by simp) x)
      ((hf.mul hdg).differentiable (by simp) x),
    partialDeriv_mul (hdf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    partialDeriv_mul (hf.differentiable (by simp) x) (hdg.differentiable (by simp) x)]
  ring

/-- `(a + b + c)² ≤ 3 (a² + b² + c²)`. -/
theorem sq_add_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

end EulerMeanHarmonic
