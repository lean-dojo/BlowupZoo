/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Riesz.SymbolRegularity
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Linearity and decay of Riesz test operators

The integrable Fourier multipliers defining the test operators respect complex
linear combinations. Their inverse Fourier integrals vanish at spatial infinity.

## Main definitions

* `rieszTestLinear`: the Riesz test operator as a complex linear map.

## Main results

* `rieszTest_tendsto_zero`: the Riesz test vanishes at infinity.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology BigOperators RealInnerProductSpace

namespace NavierStokesR3.RieszTestOperators

open ProblemStatement Comparison

/-- The Riesz test is additive. -/
theorem rieszTest_add (i j : Fin 3) (ψ φ : ComplexTest) :
    rieszTest i j (ψ + φ) = rieszTest i j ψ + rieszTest i j φ := by
  have hmul :
      (fun ξ : ℝ^3 ↦ (rieszSymbol i j ξ : ℂ) *
        (FourierTransform.fourierCLE ℂ ComplexTest (ψ + φ)) ξ) =
      (fun ξ : ℝ^3 ↦ (rieszSymbol i j ξ : ℂ) *
        (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ) +
      (fun ξ : ℝ^3 ↦ (rieszSymbol i j ξ : ℂ) *
        (FourierTransform.fourierCLE ℂ ComplexTest φ) ξ) := by
    funext ξ
    simp [mul_add]
  have hcont : Continuous (fun p : ℝ^3 × ℝ^3 ↦ (-innerₗ ℝ^3) p.1 p.2) := by
    change Continuous (fun p : ℝ^3 × ℝ^3 ↦ -⟪p.1, p.2⟫)
    exact (continuous_fst.inner continuous_snd).neg
  unfold rieszTest
  rw [hmul]
  exact VectorFourier.fourierIntegral_add Real.continuous_fourierChar hcont
    (integrable_rieszMultiplier i j ψ) (integrable_rieszMultiplier i j φ)

/-- The Riesz test is complex homogeneous. -/
theorem rieszTest_smul (i j : Fin 3) (c : ℂ) (ψ : ComplexTest) :
    rieszTest i j (c • ψ) = c • rieszTest i j ψ := by
  have hmul :
      (fun ξ : ℝ^3 ↦ (rieszSymbol i j ξ : ℂ) *
        (FourierTransform.fourierCLE ℂ ComplexTest (c • ψ)) ξ) =
      c • (fun ξ : ℝ^3 ↦ (rieszSymbol i j ξ : ℂ) *
        (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ) := by
    funext ξ
    simp [mul_left_comm]
  unfold rieszTest
  rw [hmul]
  exact VectorFourier.fourierIntegral_const_smul _ _ _ _ c

/-- The Riesz test operator as a complex linear map into ordinary functions. -/
def rieszTestLinear (i j : Fin 3) : ComplexTest →ₗ[ℂ] (ℝ^3 → ℂ) where
  toFun := rieszTest i j
  map_add' := rieszTest_add i j
  map_smul' := rieszTest_smul i j

/-- The Riesz test of a Schwartz function vanishes at infinity. -/
theorem rieszTest_tendsto_zero (i j : Fin 3) (ψ : ComplexTest) :
    Tendsto (rieszTest i j ψ) (cocompact ℝ^3) (𝓝 0) := by
  unfold rieszTest
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact tendsto_integral_exp_inner_smul_cocompact _

end NavierStokesR3.RieszTestOperators
