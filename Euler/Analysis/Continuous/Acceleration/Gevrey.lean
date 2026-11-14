/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Continuous.Gram.Acceleration
public import Euler.Analysis.Continuous.Gram.Path
public import Euler.Analysis.Continuous.Acceleration.Forcing
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Uniform-time regularity of the acceleration

The acceleration is the Gram inverse applied to the forcing `Q*(f - 2 Q₁ v)`. Its smoothness and
factorial bounds therefore follow from those of the Gram inverse and the forcing, including at the
endpoints of the time interval. In the mean inverse of §3.3 the velocity `v = z_t` solves `Q*Q v_t =
Q*(f - 2 Q₁ v)` with `Q = F` and `Q₁ = F_t`, and the transverse inverse of §3.4 has the same form.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.3 and 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2, 7 and 8.
-/

public section

noncomputable section

namespace Euler.ContinuousAccelerationGevrey

open Set ContinuousLinearMap Euler.ContinuousGramAcceleration Euler.ContinuousGramPath
  Euler.ContinuousAccelerationForcing
open scoped ContDiff

variable {P U E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c * ‖v‖ ^ 2 ≤ ‖Q x t v‖ ^ 2)
  (v : P → C(Icc (0 : ℝ) T, U)) (f : P → C(Icc (0 : ℝ) T, E))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The continuous acceleration is the continuous Gram solve. -/
theorem acceleration_eq_solve :
    (fun x ↦ accelerationPath T (Q x) (Q₁ x) c hc (hLower x) (v x) (f x)) =
      fun x ↦ solve T (Q x) c hc (hLower x) (forcing Q Q₁ f v x) := by rfl

/-- Uniform-time acceleration depends smoothly on the coefficients and data. -/
theorem acceleration_contDiff {n : ℕ∞ω}
    (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁)
    (hv : ContDiff ℝ n v) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ accelerationPath T (Q x) (Q₁ x) c hc (hLower x) (v x) (f x)) :=
  Eq.mpr (congrArg (fun g : P → C(Icc (0 : ℝ) T, U) ↦ ContDiff ℝ n g)
    (acceleration_eq_solve T Q Q₁ c hc hLower v f))
    (solve_contDiff T c hc Q hLower (forcing Q Q₁ f v) hQ
      (forcing_contDiff Q Q₁ f v hQ hQ₁ hf hv))

end Euler.ContinuousAccelerationGevrey
