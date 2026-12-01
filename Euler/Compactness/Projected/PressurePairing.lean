/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Scalar.ElementaryBounds
import PDE.FDeriv.PartialDeriv.Support

public import Euler.Mean.Solenoidal.WeakCurl

/-!
# Pressure cancellation against solenoidal tests

A smooth scalar pressure pairs to zero with a compactly supported smooth divergence-free vector
test. The pressure needs only smoothness: neither the pressure nor its gradient is assumed to be
square integrable. Smoothness of partial derivatives is LeanPDE's `contDiff_top_partialDeriv`.
`Euler.Analysis.Energy.Projected.EulerPairing` uses this to remove the pressure from the weak form
of the Euler equation for a solution in the Clay-type class `Euler.EulerExistenceAndSmoothnessR3`,
whose pressure is not known to be square integrable.

## Main results

* `Euler.ComparatorPressure.compact_vector_gradient_integration_by_parts`
* `Euler.ComparatorPressure.compact_solenoidal_pressure_pairing_zero`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

public section

noncomputable section

namespace Euler.ComparatorPressure

open PDE (partialDeriv)
open MeasureTheory InnerProductSpace EulerSmoothLimit Euler.MeanPressure
open scoped ContDiff Gradient
open PDE (contDiff_top_partialDeriv)

/-- Integration by parts with compact support on the vector test, rather than
on the scalar potential. -/
private theorem compact_vector_gradient_integration_by_parts (φ : ℝ^3 → ℝ^3)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (p : ℝ^3 → ℝ) (hp : ContDiff ℝ ∞ p) :
    (∫ x, ⟪φ x, ∇ p x⟫_ℝ) = -∫ x, p x * divergence φ x := by
  let φi (i : Fin 3) (x : ℝ^3) := φ x i
  have hφi (i : Fin 3) : ContDiff ℝ ∞ (φi i) :=
    (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).contDiff.comp hφ
  have hci (i : Fin 3) : HasCompactSupport (φi i) :=
    hc.comp_left (g := fun v : ℝ^3 ↦ v i) rfl
  have hi₁ (i : Fin 3) : Integrable (fun x ↦ ∂[i] p x * φi i x) :=
    ((contDiff_top_partialDeriv (i := i) hp).continuous.mul
      (hφi i).continuous).integrable_of_hasCompactSupport (hci i).mul_left
  have hi₂ (i : Fin 3) : Integrable (fun x ↦ p x * ∂[i] (φi i) x) :=
    (hp.continuous.mul
          (contDiff_top_partialDeriv (i := i) (hφi i)).continuous).integrable_of_hasCompactSupport
        ((hci i).partialDeriv i).mul_left
  have hibp (i : Fin 3) : (∫ x, ∂[i] p x * φi i x) = -∫ x, p x * ∂[i] (φi i) x :=
    scalar_test_ibp p (φi i) hp (hφi i) (hci i) i
  have hinner (x : ℝ^3) : ⟪φ x, ∇ p x⟫_ℝ =
      ∑ i : Fin 3, ∂[i] p x * φi i x := by
    rw [real_inner_comm, inner_gradient_left]
    have hre : ∑ i : Fin 3, φ x i • (EuclideanSpace.single i 1 : ℝ^3) = φ x := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (φ x)
    calc
      fderiv ℝ p x (φ x) =
          fderiv ℝ p x (∑ i : Fin 3, φ x i • EuclideanSpace.single i 1) :=
        congrArg (fderiv ℝ p x) hre.symm
      _ = ∑ i : Fin 3, ∂[i] p x * φi i x := by
        simp only [map_sum, map_smul, smul_eq_mul, partialDeriv, φi, mul_comm]
  have hdiv (x : ℝ^3) : p x * divergence φ x =
      ∑ i : Fin 3, p x * ∂[i] (φi i) x := by
    rw [divergence_eq_coordinate_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact (PDE.Analysis.fderiv_coordinate ((hφ.differentiable (by simp)).differentiableAt)
      i (EuclideanSpace.single i 1)).symm
  simp_rw [hinner, hdiv]
  rw [integral_finsetSum _ (fun i _ ↦ hi₁ i),
    integral_finsetSum _ (fun i _ ↦ hi₂ i)]
  simp only [hibp, Finset.sum_neg_distrib]

/-- Every smooth scalar pressure cancels against a compact smooth
divergence-free vector test. -/
theorem compact_solenoidal_pressure_pairing_zero (φ : ℝ^3 → ℝ^3)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hdiv : ∀ x, divergence φ x = 0)
    (p : ℝ^3 → ℝ) (hp : ContDiff ℝ ∞ p) :
    (∫ x, ⟪φ x, ∇ p x⟫_ℝ) = 0 := by
  rw [compact_vector_gradient_integration_by_parts φ hφ hc p hp]
  simp only [hdiv, mul_zero, integral_zero, neg_zero]

end Euler.ComparatorPressure
