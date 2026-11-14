/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Child.Time
public import Euler.Packets.Child.FieldBounds

/-!
# The L² child fields agree with the time-field child fields

`Euler.ChildParticleFieldBounds.Data` stores, at one time, the six parent and label fields as smooth
L² fields, and defines the child displacement, velocity and acceleration with Gevrey bounds.
`Euler.ChildParticleTime` defines the same three objects as smooth time fields. A `Representation`
states that at every time the six stored fields agree pointwise with six given time fields. Under
it the L² child displacement, velocity and acceleration agree pointwise with the time-field ones, so
the time-derivative statements `Euler.ChildParticleTime.displacement_time` and
`Euler.ChildParticleTime.velocity_time` apply to the L² child fields.

## Main definitions

* `Representation`: the stored L² fields agree with given time fields at every time.

## Main results

* `Representation.childDisplacement_field`, `Representation.childVelocity_field`,
  `Representation.childAcceleration_field`: the L² and time-field child fields agree pointwise.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section

namespace Euler.ChildParticleTime

open Set

variable {T : ℝ}

/-- At every time `t`, the six fields stored in `G t` agree pointwise with the time fields
`P, P₁, P₂` (parent displacement, velocity, acceleration) and `D, D₁, D₂` (label
displacement, velocity, acceleration). -/
structure Representation (G : Icc (0 : ℝ) T → Euler.ChildParticleFieldBounds.Data)
    (P P₁ P₂ D D₁ D₂ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 ℝ^3) : Prop where
  /-- At each time and point, the stored parent displacement agrees with P. -/
  parentDisplacement : ∀ t x, (G t).parentDisplacement.field x=P.field t x
  /-- At each time and point, the stored parent velocity agrees with P₁. -/
  parentVelocity : ∀ t x, (G t).parentVelocity.field x=P₁.field t x
  /-- At each time and point, the stored parent acceleration agrees with P₂. -/
  parentAcceleration : ∀ t x, (G t).parentAcceleration.field x=P₂.field t x
  /-- At each time and point, the stored label displacement agrees with D. -/
  displacement : ∀ t x, (G t).displacement.field x=D.field t x
  /-- At each time and point, the stored label velocity agrees with D₁. -/
  velocity : ∀ t x, (G t).velocity.field x=D₁.field t x
  /-- At each time and point, the stored label acceleration agrees with D₂. -/
  acceleration : ∀ t x, (G t).acceleration.field x=D₂.field t x

namespace Representation

variable {G : Icc (0 : ℝ) T → Euler.ChildParticleFieldBounds.Data}
  {P P₁ P₂ D D₁ D₂ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 ℝ^3}
  (H : Representation G P P₁ P₂ D D₁ D₂)

include H

/-- The L² child displacement agrees with the time-field child displacement. -/
theorem childDisplacement_field (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (G t).childDisplacement.field x=(Euler.ChildParticleTime.displacement P D).field t x := by
  rw [Euler.ChildParticleFieldBounds.Data.childDisplacement_apply,displacement_apply]
  simp only [Euler.ChildParticleFieldBounds.Data.inner,H.parentDisplacement,H.displacement]

/-- The L² child velocity agrees with the time-field child velocity. -/
theorem childVelocity_field (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (G t).childVelocity.field x=(Euler.ChildParticleTime.velocity P P₁ D D₁).field t x := by
  rw [Euler.ChildParticleFieldBounds.Data.childVelocity_apply,velocity_apply]
  have he : (G t).parentDisplacement.field = (P.field t : ℝ^3 → ℝ^3) :=
    funext (H.parentDisplacement t)
  simp only [Euler.ChildParticleFieldBounds.Data.inner,he,H.parentVelocity,H.displacement,
    H.velocity]

/-- The L² child acceleration agrees with the time-field child acceleration. -/
theorem childAcceleration_field (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (G t).childAcceleration.field x=(Euler.ChildParticleTime.acceleration P P₁ P₂ D D₁ D₂).field t
      x := by
  rw [Euler.ChildParticleFieldBounds.Data.childAcceleration_apply,acceleration_apply]
  have he : (G t).parentDisplacement.field = (P.field t : ℝ^3 → ℝ^3) :=
    funext (H.parentDisplacement t)
  have he₁ : (G t).parentVelocity.field = (P₁.field t : ℝ^3 → ℝ^3) :=
    funext (H.parentVelocity t)
  simp only [Euler.ChildParticleFieldBounds.Data.inner,he,he₁,
    H.parentAcceleration,H.displacement,H.velocity,H.acceleration]

end Representation
end Euler.ChildParticleTime
