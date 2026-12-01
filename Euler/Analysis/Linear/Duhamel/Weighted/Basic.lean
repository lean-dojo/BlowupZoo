/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Linear.Duhamel.Operator
public import Euler.Analysis.Continuous.Time.Weight

/-!
# Duhamel operators in the source's time profile

The bounded Green operator in the normalized continuous-path space inherits
its constant directly from the relative homogeneous propagator bound. The
frozen-coefficient identity `weighted_frozen_solution` is exact; in the form
`frozenOperator_equation` it is differentiated for the quantitative parameter
estimates. No norm of the weighted primitive is used.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LinearDuhamel

open Set ContinuousLinearMap Euler.ContinuousTimeIntegral Euler.ContinuousTimeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0 : ℝ) T, E →L[ℝ] E)}

namespace Evolution

variable (U : Evolution T hT B) (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)

/-- The homogeneous data map, normalized by the profile. -/
@[expose] def weightedInitial : E →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  (normalize g hg).comp U.initialOperator

/-- The Green map for forcing measured in the source profile. -/
@[expose] def weightedForcing : C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  (normalize g hg).comp (U.forcingOperator.comp (weight g))

omit [CompleteSpace E] in
/-- The initial-data norm uses only the relative propagator constant. -/
theorem weightedInitial_norm (hg₀ : g ⟨0, le_rfl, hT⟩ = 1) (C : ℝ) (hC : 0 ≤ C)
    (hU : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ‖U.propagator t s‖ ≤ C * g t / g s) :
    ‖U.weightedInitial g hg‖ ≤ C := by
  apply opNorm_le_bound _ hC
  intro a₀
  apply normalize_norm_le g hg (U.initialOperator a₀) (C * ‖a₀‖) (mul_nonneg hC (norm_nonneg a₀))
  intro t
  exact (U.initialOperator_profile_bound a₀ g hg₀ C hU t).trans_eq (by ring)

/-- The Green-operator norm is interval length times the relative propagator
constant. Neither the maximum nor minimum of the profile appears. -/
theorem weightedForcing_norm (hg₀ : g ⟨0, le_rfl, hT⟩ = 1) (C : ℝ) (hC : 0 ≤ C)
    (hU : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ‖U.propagator t s‖ ≤ C * g t / g s) :
    ‖U.weightedForcing g hg‖ ≤ C * T := by
  apply opNorm_le_bound _ (mul_nonneg hC hT)
  intro f
  apply normalize_norm_le g hg (U.forcingOperator (weight g f)) (C * T * ‖f‖)
    (mul_nonneg (mul_nonneg hC hT) (norm_nonneg f))
  intro t
  have hp := U.forcingOperator_profile_bound (weight g f) g hg hg₀ C ‖f‖ hC hU
    (fun s ↦ (weight_pointwise_bound g (fun s ↦ (hg s).le) f s).trans_eq (mul_comm _ _)) t
  have ht := mul_le_mul_of_nonneg_right t.property.2
    (mul_nonneg (mul_nonneg hC (hg t).le) (norm_nonneg f))
  nlinarith

/-- The normalized constructed path, with normalized forcing as input. -/
@[expose] def weightedSolution (f : C(Icc (0 : ℝ) T, E)) (a₀ : E) : C(Icc (0 : ℝ) T, E) :=
  normalize g hg (U.solution (weight g f) a₀)

variable {D : C(Icc (0 : ℝ) T, E →L[ℝ] E)} (V : Evolution T hT D)

/-- Freezing the coefficient is an identity of constructed solutions. -/
private theorem frozen_solution (f : C(Icc (0 : ℝ) T, E)) (a₀ : E) :
    V.solution f a₀ = U.initialOperator a₀ +
      U.forcingOperator (f + multiplier (D - B) (V.solution f a₀)) := by
  rw [← U.solution_eq_operators]
  ext t
  apply U.solution_unique _ a₀ (V.solutionReal f a₀) _ (V.solution_initial f a₀) t
  intro s
  have hd := V.solution_derivative f a₀ s
  convert hd using 1
  change B s (V.solution f a₀ s) +
    (f s + (D s - B s) (V.solution f a₀ s)) = D s (V.solution f a₀ s) + f s
  rw [sub_apply]
  abel

/-- The exact frozen identity in the fixed profile-normalized path space. -/
theorem weighted_frozen_solution (f : C(Icc (0 : ℝ) T, E)) (a₀ : E) :
    V.weightedSolution g hg f a₀ = U.weightedInitial g hg a₀ +
      U.weightedForcing g hg (f + multiplier (D - B) (V.weightedSolution g hg f a₀)) := by
  have he := U.frozen_solution V (weight g f) a₀
  have hw : weight g (f + multiplier (D - B) (V.weightedSolution g hg f a₀)) =
      weight g f + multiplier (D - B) (V.solution (weight g f) a₀) := by
    rw [map_add, weight_multiplier]
    change _ + multiplier (D - B) (weight g (normalize g hg (V.solution (weight g f) a₀))) = _
    rw [weight_normalize]
  change normalize g hg (V.solution (weight g f) a₀) =
    normalize g hg (U.initialOperator a₀) +
      normalize g hg
          (U.forcingOperator (weight g (f + multiplier (D - B) (V.weightedSolution g hg f a₀))))
  rw [hw]
  simpa only [map_add] using congrArg (normalize g hg) he

end Evolution

end Euler.LinearDuhamel
