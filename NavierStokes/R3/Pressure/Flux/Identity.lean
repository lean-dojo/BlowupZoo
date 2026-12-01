/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Pressure.Recovery.Tests.CompactTests
import NavierStokes.R3.Energy.Localized.Transport
import NavierStokes.R3.Pressure.Recovery.Tests.Functionals

/-!
# From scalar pressure-gradient identification to the cutoff pressure flux

Integration by parts turns an identification of every compact scalar
pressure-gradient pairing into a formula for the cutoff pressure flux
`∫ π w · ∇χ`, for divergence-free `w`.

## Main definitions

* `canonicalPressureLinear`: the sum of the canonical pressure pairings as a linear
  functional.

## Main results

* `pressure_flux_eq_of_gradient_identification`: the cutoff pressure flux from a scalar
  pressure-gradient identification.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the pressure flux from the equality of pressure gradients.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff BigOperators

namespace NavierStokesR3.PressureFluxIdentity

open ProblemStatement Comparison PressureRecovery HarmonicTestFunctionals
open NavierStokes.PeriodicUniqueness PDE

/-- The function `x ↦ Dχ(x)[w(x)]` is smooth. -/
theorem fluxFunction_smooth {χ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3}
    (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x : ℝ^3 ↦ fderiv ℝ χ x (w x)) :=
  (hχ.fderiv_right (m := ∞) (by simp)).clm_apply hw

/-- The function `x ↦ Dχ(x)[w(x)]` inherits compact support from `χ`. -/
theorem fluxFunction_hasCompactSupport {χ : ℝ^3 → ℝ}
    (hcχ : HasCompactSupport χ) (w : ℝ^3 → ℝ^3) :
    HasCompactSupport (fun x : ℝ^3 ↦ fderiv ℝ χ x (w x)) := by
  apply (hcχ.fderiv ℝ).mono
  intro x hx
  change fderiv ℝ χ x ≠ 0
  intro hzero
  apply hx
  simp only [hzero, _root_.zero_apply]

/-- The scalar compact test associated to one component of the weighted velocity. -/
def weightedComponent (χ : ℝ^3 → ℝ) (w : ℝ^3 → ℝ^3) (k : Fin 3) : ℝ^3 → ℝ :=
  fun x ↦ χ x * w x k

/-- The weighted component `χ wₖ` is smooth. -/
private theorem weightedComponent_smooth {χ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3}
    (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w) (k : Fin 3) :
    ContDiff ℝ ∞ (weightedComponent χ w k) :=
  hχ.mul (component_contDiff hw k)

/-- The weighted component `χ wₖ` inherits compact support from `χ`. -/
private theorem weightedComponent_hasCompactSupport {χ : ℝ^3 → ℝ}
    (hcχ : HasCompactSupport χ) (w : ℝ^3 → ℝ^3) (k : Fin 3) :
    HasCompactSupport (weightedComponent χ w k) := hcχ.mul_right

/-- For divergence-free `w`, `∑ₖ ∂ₖ(χ wₖ) = Dχ[w]`. -/
private theorem sum_partial_weightedComponent {χ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3}
    (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w)
    (hdiv : ∀ x : ℝ^3, (∑ k : Fin 3, ∂[k] w x k) = 0) (x : ℝ^3) :
    (∑ k : Fin 3, ∂[k] (weightedComponent χ w k) x) = fderiv ℝ χ x (w x) := by
  calc
    (∑ k : Fin 3, ∂[k] (weightedComponent χ w k) x) =
        ∑ k : Fin 3, ∂[k] (fun y ↦ χ y • w y) x k := by
      apply Finset.sum_congr rfl
      intro k _
      change ∂[k] (fun y ↦ (χ y • w y) k) x = _
      exact (partialDeriv_apply k k ((hχ.smul hw).differentiable (by simp) x)).symm
    _ = fderiv ℝ χ x (w x) := by
      simpa only [hdiv x, mul_zero, add_zero] using
        LocalizedDifferenceEnergy.divergence_weighted hχ hw x

/-- The sum of all canonical pressure pairings is a complex-linear functional. -/
def canonicalPressureLinear (g : Fin 3 → Fin 3 → ℝ^3 → ℝ)
    (hg : ∀ i j : Fin 3, Integrable (g i j)) : ComplexTest →ₗ[ℂ] ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, PressureFunctionals.pressurePairLinear i j (g i j) (hg i j)

/-- Evaluation of `canonicalPressureLinear`. -/
@[simp] private theorem canonicalPressureLinear_apply (g : Fin 3 → Fin 3 → ℝ^3 → ℝ)
    (hg : ∀ i j : Fin 3, Integrable (g i j)) (ψ : ComplexTest) :
    canonicalPressureLinear g hg ψ = ∑ i : Fin 3, ∑ j : Fin 3, pressurePair i j (g i j) ψ := by rfl

/-- Compact integration by parts turns the given scalar pressure-gradient
identification into the cutoff pressure flux. -/
theorem pressure_flux_eq_of_gradient_identification
    {π χ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3} {g : Fin 3 → Fin 3 → ℝ^3 → ℝ}
    (hπ : ContDiff ℝ ∞ π) (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w)
    (hcχ : HasCompactSupport χ) (hg : ∀ i j : Fin 3, Integrable (g i j))
    (hdiv : ∀ x : ℝ^3, (∑ k : Fin 3, ∂[k] w x k) = 0)
    (hgrad : ∀ (k : Fin 3) (ψ : ℝ^3 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
      (hcψ : HasCompactSupport ψ),
      (∫ x : ℝ^3, ∂[k] π x * ψ x) = -(∑ i : Fin 3, ∑ j : Fin 3,
          pressurePair i j (g i j) (partialCLM k (realTest ψ hψ hcψ))).re) :
    (∫ x : ℝ^3, π x * fderiv ℝ χ x (w x)) =
      (∑ i : Fin 3, ∑ j : Fin 3, pressurePair i j (g i j)
        (realTest (fun x : ℝ^3 ↦ fderiv ℝ χ x (w x))
          (fluxFunction_smooth hχ hw) (fluxFunction_hasCompactSupport hcχ w))).re := by
  let η : Fin 3 → ComplexTest := fun k ↦
    partialCLM k (realTest (weightedComponent χ w k)
      (weightedComponent_smooth hχ hw k) (weightedComponent_hasCompactSupport hcχ w k))
  let Q : ComplexTest →ₗ[ℂ] ℂ := canonicalPressureLinear g hg
  have hsum : (∑ k : Fin 3, η k) =
      realTest (fun x : ℝ^3 ↦ fderiv ℝ χ x (w x))
        (fluxFunction_smooth hχ hw) (fluxFunction_hasCompactSupport hcχ w) := by
    ext x
    simp only [η, sum_apply, partialCLM_realTest, realTest_apply]
    calc
      (∑ k : Fin 3, ((∂[k] (weightedComponent χ w k) x : ℝ) : ℂ)) =
          ((∑ k : Fin 3, ∂[k] (weightedComponent χ w k) x : ℝ) : ℂ) :=
        (map_sum Complex.ofRealCLM _ _).symm
      _ = (fderiv ℝ χ x (w x) : ℂ) :=
        congrArg Complex.ofReal (sum_partial_weightedComponent hχ hw hdiv x)
  have hint (k : Fin 3) :
      Integrable (fun x : ℝ^3 ↦ π x * ∂[k] (weightedComponent χ w k) x) :=
    ConservativeDifference.integrable_mul_test hπ.continuous
      (contDiff_top_partialDeriv (weightedComponent_smooth hχ hw k)).continuous
      ((weightedComponent_hasCompactSupport hcχ w k).partialDeriv k)
  have hscalar (k : Fin 3) :
      (∫ x : ℝ^3, π x * ∂[k] (weightedComponent χ w k) x) = (Q (η k)).re := by
    have hibp :
        (∫ x : ℝ^3, ∂[k] π x * weightedComponent χ w k x) =
          -(∫ x : ℝ^3, π x * ∂[k] (weightedComponent χ w k) x) := by
      simpa only [mul_comm] using PDE.Analysis.integral_mul_partialDeriv_eq_neg k
        ((weightedComponent_smooth hχ hw k).of_le (by simp))
        (hπ.of_le (by simp)) (weightedComponent_hasCompactSupport hcχ w k)
    have h := neg_injective (hibp.symm.trans (hgrad k (weightedComponent χ w k)
      (weightedComponent_smooth hχ hw k) (weightedComponent_hasCompactSupport hcχ w k)))
    simpa only [Q, η, canonicalPressureLinear_apply] using h
  calc
    (∫ x : ℝ^3, π x * fderiv ℝ χ x (w x)) =
        ∫ x : ℝ^3, ∑ k : Fin 3, π x * ∂[k] (weightedComponent χ w k) x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [← Finset.mul_sum, sum_partial_weightedComponent hχ hw hdiv x])
    _ = ∑ k : Fin 3, ∫ x : ℝ^3, π x * ∂[k] (weightedComponent χ w k) x :=
      integral_finsetSum _ (fun k _ ↦ hint k)
    _ = ∑ k : Fin 3, (Q (η k)).re := Finset.sum_congr rfl (fun k _ ↦ hscalar k)
    _ = (∑ k : Fin 3, Q (η k)).re :=
      (map_sum Complex.reCLM (fun k ↦ Q (η k)) Finset.univ).symm
    _ = (Q (∑ k : Fin 3, η k)).re :=
      congrArg Complex.re (map_sum Q η Finset.univ).symm
    _ = _ := by
      rw [hsum]
      exact congrArg Complex.re (canonicalPressureLinear_apply g hg _)

end NavierStokesR3.PressureFluxIdentity
