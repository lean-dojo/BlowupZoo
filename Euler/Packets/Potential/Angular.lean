/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Field.Geometry.CrossProduct
public import Euler.Analysis.Cylinder.Angle.MeanZeroPrimitive

/-!
# The angular vector potential of a high coefficient

A high coefficient `A` is tangential to `m`, periodic in the angle and of
angle mean zero. Its vector potential `potential P m A` is the mean-zero
angle primitive of `potentialMultiplier m A`. At a single spatial label its
angle derivative is computed, it is periodic when `A` is, and the potential
of the zero field is zero.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketAngularPotential

open Euler.PacketCrossProduct Euler.AngleMeanZeroPrimitive
  MeasureTheory Set InnerProductSpace

/-- The angular vector potential: the mean-zero angle primitive of
`potentialMultiplier m A`. -/
@[expose] def potential (P : ℝ) (m : ℝ^3) (A : ℝ → ℝ^3) : ℝ → ℝ^3 :=
  primitive P (fun θ ↦ potentialMultiplier m (A θ))

/-- The angle derivative of the potential is the potential multiplier
applied to `A`. -/
theorem potential_hasDerivAt (P : ℝ) (m : ℝ^3) (A : ℝ → ℝ^3)
    (hA : Continuous A) (θ : ℝ) :
    HasDerivAt (potential P m A) (potentialMultiplier m (A θ)) θ :=
  primitive_hasDerivAt P _ ((potentialMultiplier m).continuous.comp hA) θ

/-- The potential is periodic when `A` is periodic with angle mean zero. -/
theorem potential_periodic (P : ℝ) (m : ℝ^3) (A : ℝ → ℝ^3)
    (hA : Continuous A) (hper : Function.Periodic A P)
    (hmean : ∫ θ in 0..P, A θ = 0) : Function.Periodic (potential P m A) P := by
  apply primitive_periodic P _ ((potentialMultiplier m).continuous.comp hA)
  · intro θ
    exact congrArg (potentialMultiplier m) (hper θ)
  · simp only [Function.comp_def]
    rw [(potentialMultiplier m).intervalIntegral_comp_comm (hA.intervalIntegrable 0 P),
      hmean, map_zero]

/-- The potential of the zero field is zero. -/
theorem potential_zero (P : ℝ) (m : ℝ^3) :
    potential P m (fun _ ↦ 0)=fun _ ↦ 0 := by
  funext θ
  simp [potential, primitive, rawPrimitive]

end Euler.PacketAngularPotential
