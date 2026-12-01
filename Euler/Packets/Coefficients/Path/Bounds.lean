/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Coefficients.Path.Smooth
public import Euler.Analysis.Parameters.Sobolev.Algebra.Coefficient

/-!
# Level bounds of the coefficient jet

The nodes of `coefficientJet P A hA s t` at depth `n` are coefficients whose sup bounds add up to
`boundLevel`. This level is at most the word sum of the orbit derivatives of order `n` at zero along
the four standard directions, independently of the height `s` and of `t`. Summing levels gives the
same comparison for the weighted blocks used by the H6 pressure estimate, and an analytic-type bound
`C·majorant Rc 0 n` on the orbit derivatives then yields the fixed-order Sobolev coefficient bound
with radius `sobolevCoefficientRadius (Fin 4) Rc`.

## Implementation notes

The `private local instance` declarations speed up instance search for the bounded-function
spaces.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1 and 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.CoefficientPath

open Set Finset ContinuousLinearMap Euler.MeanCoefficients Euler.CylinderSobolev
  Euler.JetProductBounds Euler.ParameterWordGevrey Euler.Gevrey
open scoped ContDiff BoundedContinuousFunction

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

omit [CompactSpace K] in
/-- The orbit at shift zero is the path itself. -/
private theorem translateCoefficientPath_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : C(K, ℝ^3 →ᵇ V)) : translateCoefficientPath A 0 = A := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  change A t (x+0) = A t x
  rw [add_zero]

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance

variable (P : ℝ) [Fact (0 < P)]
  (A : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
  (hA : ContDiff ℝ ∞ (translateCoefficientPath A))

/-- The depth-`n` level bound of the coefficient jet is at most the order-`n` word sum of the
orbit derivatives at zero. -/
private theorem coefficientJet_boundLevel_le_words (s n : ℕ) (t : K) :
    boundLevel P (coefficientJet P A hA s t) n ≤
      wordSum spatialDirection (translateCoefficientPath A) n 0 := by
  induction s generalizing A n with
  | zero =>
    cases n with
    | zero =>
      rw [wordSum_zero,translateCoefficientPath_zero]
      simp only [coefficientJet,boundLevel,smoothCoefficient]
      exact A.norm_coe_le_norm t
    | succ n =>
      simp only [coefficientJet,boundLevel]
      exact wordSum_nonneg _ _ _ _
  | succ s ih =>
    cases n with
    | zero =>
      rw [wordSum_zero,translateCoefficientPath_zero]
      simp only [coefficientJet,boundLevel,smoothCoefficient]
      exact A.norm_coe_le_norm t
    | succ n =>
      rw [wordSum_succ spatialDirection (translateCoefficientPath A) hA n 0]
      rw [coefficientJet, boundLevel.eq_def]
      apply sum_le_sum
      intro i _
      have hh := ih (orbitDerivativePath A (spatialDirection i))
        (orbitDerivativePath_orbit A hA (spatialDirection i)) n
      have he : translateCoefficientPath (orbitDerivativePath A (spatialDirection i)) =
          directional spatialDirection (translateCoefficientPath A) i :=
        funext (orbitDerivativePath_translation A hA (spatialDirection i))
      rw [he] at hh
      exact hh

/-- The H6 coefficient block of the jet is at most the corresponding word block of the orbit. -/
private theorem coefficientJet_block_le_words (s q n : ℕ) (t : K) :
    Euler.H6Pressure.coefficientBlock P (coefficientJet P A hA s t) q n ≤
      Euler.ParameterWordGevrey.coefficientBlock spatialDirection q
        (translateCoefficientPath A) n 0 := by
  change (2 : ℝ)^q*(∑ r ∈ range (q+1),boundLevel P (coefficientJet P A hA s t) (n+r)) ≤
    (2 : ℝ)^q*block spatialDirection q (translateCoefficientPath A) n 0
  rw [block_eq_sum_levels spatialDirection q (translateCoefficientPath A) hA n 0]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum (fun r _ ↦ coefficientJet_boundLevel_le_words P A hA s (n+r) t)) (by positivity)

/-- If every orbit derivative satisfies `‖Dⁿ(orbit)(x)‖ ≤ C·majorant Rc 0 n`, then each H6
coefficient block of order `q` at depth `n` is at most `amp(q, Rc, C)·majorant(4Rc, 0, n)`,
with the amplitude and radius of `sobolevCoefficientAmplitude`. -/
theorem coefficientJet_block_bound (s q : ℕ) (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath A) x‖ ≤ C * majorant Rc 0 n)
    (n : ℕ) (t : K) :
    Euler.H6Pressure.coefficientBlock P (coefficientJet P A hA s t) q n ≤
      sobolevCoefficientAmplitude (Fin 4) q Rc C *
        majorant (sobolevCoefficientRadius (Fin 4) Rc) 0 n :=
  (coefficientJet_block_le_words P A hA s q n t).trans
    (coefficientBlock_of_tensor_bound spatialDirection spatialDirection_norm_le q
      (translateCoefficientPath A) hA Rc C hRc hC hb n 0)

end Euler.CoefficientPath
