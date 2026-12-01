/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Potential.Angular
import Euler.Analysis.Cylinder.Angle.Primitive.Parity

/-!
# Parity of the vector potential

If the multiplier `m` is even and the transverse profile is jointly odd in
space and angle, then the vector potential is jointly even. The proof
reflects the angle primitive that defines the potential.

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

open Euler.PacketCrossProduct Euler.AngleMeanZeroPrimitive MeasureTheory

/-- If `m` is even and the profile `A` is jointly odd in `(x, θ)`, the
vector potential is jointly even. -/
theorem potential_joint_even (P : ℝ) (hP : P ≠ 0) (m : ℝ^3 → ℝ^3)
    (A : ℝ^3 → ℝ → ℝ^3) (hm : ∀ x, m (-x) = m x)
    (hA : ∀ x, Continuous (A x)) (hper : ∀ x, Function.Periodic (A x) P)
    (hmean : ∀ x, ∫ θ in 0..P, A x θ = 0)
    (hodd : ∀ x θ, A (-x) (-θ) = -A x θ) (x : ℝ^3) (θ : ℝ) :
    potential P (m (-x)) (A (-x)) (-θ)=potential P (m x) (A x) θ := by
  let f : ℝ → ℝ^3 := fun s ↦ potentialMultiplier (m x) (A x s)
  have hf : Continuous f := (potentialMultiplier (m x)).continuous.comp (hA x)
  have hp : Function.Periodic f P := fun s ↦ congrArg (potentialMultiplier (m x)) (hper x s)
  have hz : (∫ s in 0..P, f s)=0 := by
    change (∫ s in 0..P, potentialMultiplier (m x) (A x s))=0
    rw [(potentialMultiplier (m x)).intervalIntegral_comp_comm ((hA x).intervalIntegrable 0 P),
      hmean x, map_zero]
  have he : (fun s ↦ potentialMultiplier (m (-x)) (A (-x) s))=fun s ↦ -f (-s) := by
    funext s
    rw [hm]
    have ha : A (-x) s=-A x (-s) := by simpa only [neg_neg] using hodd x (-s)
    rw [ha, map_neg]
  change primitive P (fun s ↦ potentialMultiplier (m (-x)) (A (-x) s)) (-θ)=primitive P f θ
  rw [he, primitive_reflection P hP f hf hp hz]
  simp only [neg_neg]

end Euler.PacketAngularPotential
