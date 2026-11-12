/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Data.Normalized
public import Euler.Packets.Parent.Data.Restriction

/-!
# Inverses of the parent particle map

A `ParticleInverse` is a jointly continuous two-sided inverse of the particle map `X(t,·)`. Each
time slice of the particle map is smooth, and with an inverse it is a bijection. The file defines
the inverse in normalized labels and shows that inverses restrict to shorter time intervals and
pass to the child parent built from a packet.

## Main definitions

* `Euler.ParentPacketFrames.ParticleInverse`: a two-sided inverse of the parent particle map.
* `Euler.ParentPacketFrames.ParticleInverse.normalized`: the inverse of the normalized particle map.
* `Euler.ParentPacketFrames.ParticleInverse.restrictTime`,
  `Euler.ParentPacketFrames.ParticleInverse.child`: the inverse on `[0,S]` and for the child parent.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 17.1.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set MeasureTheory Euler.TimeIntervalRestriction Euler.GraphInvariantFlow
open scoped ContDiff

/-- A two-sided inverse of the parent particle map: `field t` inverts `A.position t` on both
sides and is jointly continuous in `(t,x)`. -/
structure ParticleInverse (A : Parent) where
  /-- The inverse `X(t,·)⁻¹` of the particle map at time `t`. -/
  field : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3
  /-- Applying the inverse particle map after the parent particle map returns the original
  label. -/
  left_inverse : ∀ t x, field t (A.position t x)=x
  /-- Applying the parent particle map after its inverse returns the original spatial point. -/
  right_inverse : ∀ t x, A.position t (field t x)=x
  /-- The inverse particle map is jointly continuous on [0,T] × ℝ³. -/
  continuous : Continuous (Function.uncurry field)

namespace Parent

variable (A : Parent)

/-- Each time slice of the particle map is smooth. -/
private theorem position_contDiff (t : Icc (0 : ℝ) A.T) : ContDiff ℝ ∞ (A.position t) :=
  contDiff_id.add (A.displacement.smooth t)

/-- Each time slice of the normalized particle map is smooth. -/
theorem packetPosition_contDiff (t : Icc (0 : ℝ) A.T) :
    ContDiff ℝ ∞ (fun x ↦ A.packetPosition (t,x)) := by
  have he : (fun x ↦ A.packetPosition (t,x)) =
      (fun x ↦ A.ell⁻¹ • A.position t (A.ell • x)) :=
    funext (A.packetPosition_apply t)
  rw [he]
  exact ((A.position_contDiff t).comp (contDiff_id.const_smul A.ell)).const_smul A.ell⁻¹

end Parent

namespace ParticleInverse

variable {A : Parent} (I : ParticleInverse A)

/-- At time zero the inverse is the identity, since the displacement vanishes there. -/
theorem field_initial (x : ℝ^3) : I.field A.zeroTime x=x := by
  have h := I.left_inverse A.zeroTime x
  simpa only [Parent.position, Parent.zeroTime, A.initial, add_zero] using h

/-- The inverse of the normalized particle map. -/
@[expose] def normalized (t : Icc (0 : ℝ) A.T) (x : ℝ^3) : ℝ^3 :=
  A.packetInverse I.field (t,x)

/-- The normalized inverse is a left inverse of the normalized particle map. -/
theorem normalized_left (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    I.normalized t (A.packetPosition (t,x))=x :=
  A.packetInverse_left I.field I.left_inverse (t,x)

/-- The normalized inverse is a right inverse of the normalized particle map. -/
theorem normalized_right (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.packetPosition (t,I.normalized t x)=x :=
  A.packetInverse_right I.field I.right_inverse (t,x)

/-- The normalized inverse is jointly continuous. -/
theorem normalized_continuous : Continuous (Function.uncurry I.normalized) :=
  (A.packetInverse_joint_continuous I.field I.continuous).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- The inverse of the parent restricted to `[0,S]`. -/
@[expose] def restrictTime (S : ℝ) (hS : 0 < S) (hST : S ≤ A.T) :
    ParticleInverse (A.restrictTime S hS hST) where
  field t := I.field (initialInclusion A.T S hST t)
  left_inverse t x := I.left_inverse (initialInclusion A.T S hST t) x
  right_inverse t x := I.right_inverse (initialInclusion A.T S hST t) x
  continuous := I.continuous.comp
    (((initialInclusion A.T S hST).continuous.comp continuous_fst).prodMk continuous_snd)

/-- The inverse of the child particle map, built from the parent inverse and the packet graph
flow. -/
def child {P : ℝ} [Fact (0 < P)] (G : Euler.PhysicalGraphFlowBounds.Data P A.T)
    (k : ℝ) (m : ℝ^3) (hgraph : ∀ t z, graphConstraint k m (G.A.field t z) = 0)
    (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1) :
    ParticleInverse (A.child G k m hgraph nextEll hnext hnext1) where
  field := A.childInverse G k m I.field
  left_inverse := A.childInverse_left G k m hgraph nextEll hnext hnext1 I.field I.left_inverse
  right_inverse := A.childInverse_right G k m hgraph nextEll hnext hnext1 I.field I.right_inverse
  continuous := A.childInverse_joint_continuous G k m I.field I.continuous

end ParticleInverse
end Euler.ParentPacketFrames
