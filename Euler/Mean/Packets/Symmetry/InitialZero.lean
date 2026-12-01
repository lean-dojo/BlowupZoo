/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Packets.Data.Contract

/-!
# Zero initial velocity without boundary coefficient

The localized initial condition of the mean inverse is `z_t(0) = L A z(0)` from (3.25). When the
boundary coefficient `L` is zero the initial velocity of the mean provider vanishes.

## Main results

* `meanSolve_zero_initial`: with `L = 0` the mean solver returns zero initial velocity.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section


namespace Euler.MeanPacketProvider

open Set MeasureTheory EulerMeanSolenoidal EulerMeanBoundary Euler.PacketProfileRecursion

namespace Forcing

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

/-- With `L = 0` the provider velocity vanishes at time zero. -/
private theorem vector_initial_zero (hL : D.L = 0) (x : ℝ^3) (θ : ℝ) :
    G.vector (0,(x,θ)) = 0 := by
  have h := G.initial_vector_ae θ
  have he : D.L • (boundaryOperator (scaledCutoff D.ℓ D.ℓ_pos))
      (G.solution.label 0 : L2) = 0 := by
    exact (congrArg (fun c : ℝ ↦ c • (boundaryOperator (scaledCutoff D.ℓ D.ℓ_pos))
      (G.solution.label 0 : L2)) hL).trans (zero_smul ℝ _)
  rw [he] at h
  have hz : (fun y ↦ G.vector (0,(y,θ))) =ᵐ[volume] (fun _ ↦ (0 : ℝ^3)) :=
    h.trans (Lp.coeFn_zero ℝ^3 2 volume)
  have hc : Continuous (fun y ↦ G.vector (0,(y,θ))) :=
    (G.vector_spatial_smooth 0).continuous.comp (continuous_id.prodMk continuous_const)
  exact congrFun (Measure.eq_of_ae_eq hz hc continuous_const) x

end Forcing

/-- With `L = 0` the mean solver returns zero initial velocity. -/
theorem meanSolve_zero_initial (D : Data) (hL : D.L = 0) (raw : VectorField)
    (h : Nonempty (Forcing D raw)) (x : ℝ^3) (θ : ℝ) :
    (meanSolve D raw).1 (0,(x,θ)) = 0 := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).vector_initial_zero hL x θ

end Euler.MeanPacketProvider
