/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Potential.Multiplier
public import Euler.Packets.Potential.Piola.Pair
import Euler.Analysis.Cylinder.Angle.Primitive.SpatialRegularity

/-!
# Smoothness of the covering vector potential

The vector potential on the covering space is an angle primitive of a smooth
integrand, so it is jointly smooth in the spatial label and the angle. Its
slow curl is then smooth too. With this, the Piola identity for the pair
`A + κ C` needs regularity hypotheses only on `A` and the transported normal,
not on the potential.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketPiola

open Euler.PacketCrossProduct Euler.AngleMeanZeroPrimitive Euler.LiftedGradientSpace Set
  MeasureTheory InnerProductSpace
open scoped ContDiff

/-- The covering potential is smooth when `m` is smooth and nonvanishing and
`A` is smooth. -/
theorem coveringPotential_contDiff (P : ℝ)
    (m : ℝ^3 → ℝ^3) (A : LiftTangent → ℝ^3)
    (hm : ContDiff ℝ ∞ m) (hnz : ∀ y, m y ≠ 0) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (coveringPotential P m A) := by
  exact primitive_joint_contDiff P
    (fun z : LiftTangent ↦ potentialMultiplier (m z.1) (A z))
    (((potentialMultiplier_contDiff m hm hnz).comp contDiff_fst).clm_apply hA)

end Euler.PacketPiola
