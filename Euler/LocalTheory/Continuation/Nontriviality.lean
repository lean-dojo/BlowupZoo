/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Continuation.Basic

/-!
# Zero data have infinite lifespan

The zero field is a smooth Euler solution on every interval. So a maximal solution with
a finite lifespan, as in §6.3, must start from nonzero initial data.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal

/-- The identically zero unforced incompressible Euler solution on any
nonnegative closed time interval, with identically zero pressure force. -/
private def zeroEvolution (T : ℝ) (hT : 0 ≤ T) : Evolution T hT where
  velocity _ := zeroField
  pressureForce _ := zeroField
  velocity_continuous _ := continuous_const
  pressure_continuous _ := continuous_const
  solenoidal _ := by
    rw [toLp_zeroField]
    exact solenoidalSpace.zero_mem
  gradient _ := by
    rw [toLp_zeroField]
    exact gradientSpace.zero_mem
  time_law t _ht x := by
    change HasDerivAt (fun _r : ℝ ↦ (0 : ℝ^3))
      (-fderiv ℝ (fun _y : ℝ^3 ↦ (0 : ℝ^3)) x 0 - 0) t
    simpa only [fderiv_const_apply, zero_apply, neg_zero, sub_zero] using
      hasDerivAt_const t (0 : ℝ^3)

namespace FiniteLifespan

variable {A : SmoothL2Field ℝ^3}

/-- A finite maximal lifespan cannot have identically zero initial data. -/
theorem initial_nonzero (L : FiniteLifespan A) : A.field ≠ (0 : ℝ^3 → ℝ^3) := by
  intro hz
  apply L.no_endpoint
  refine ⟨L.duration_pos, zeroEvolution L.duration L.duration_pos.le, ?_⟩
  apply field_ext
  exact hz.symm

end FiniteLifespan
end EulerOrdinarySobolev
