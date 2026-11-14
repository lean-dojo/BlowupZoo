/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Packets.Regularity.Jets

/-!
# The contract of the mean packet solver

The mean solver used in §3.5 returns fields that do not depend on the angle, whose inverse-frame
velocity is divergence free, and whose initial velocity is supported in `{|ℓ x| ≤ 2}`. These are
the properties the packet recursion needs from `B_p`.

## Main results

* `meanSolve_angle_independent`: the mean solver outputs do not depend on the angle.
* `meanSolve_divergence`: the inverse-frame velocity is divergence free.
* `meanSolve_initial_support`: the initial velocity is supported in `{|ℓ x| ≤ 2}`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.MeanPacketProvider

open Set EulerSmoothLimit Euler.PacketProfileRecursion

variable (D : Data) (raw : VectorField) (h : Nonempty (Forcing D raw))

include h

/-- The velocity and pressure returned by the mean solver do not depend on the angle. -/
theorem meanSolve_angle_independent (t : ℝ) (x : ℝ^3) (θ η : ℝ) :
    (meanSolve D raw).1 (t,(x,θ)) = (meanSolve D raw).1 (t,(x,η)) ∧
      (meanSolve D raw).2 (t,(x,θ)) = (meanSolve D raw).2 (t,(x,η)) := by
  rw [meanSolve_of_admissible D raw h]
  exact ⟨(Classical.choice h).vector_angle_independent t x θ η,
    (Classical.choice h).scalar_angle_independent t x θ η⟩

/-- The inverse-frame velocity returned by the mean solver is divergence free. -/
theorem meanSolve_divergence (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    divergence (fun y ↦ D.inverseFrame (t,(y,θ)) ((meanSolve D raw).1 (t,(y,θ)))) x = 0 := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).inverse_vector_divergence t x θ

/-- The initial velocity returned by the mean solver is supported in `{|ℓ x| ≤ 2}`. -/
theorem meanSolve_initial_support (θ : ℝ) :
    tsupport (fun x ↦ (meanSolve D raw).1 (0,(x,θ))) ⊆ {x : ℝ^3 | ‖D.ℓ • x‖ ≤ 2} := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).initial_vector_support θ

end Euler.MeanPacketProvider
