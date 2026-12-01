/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Primary.Regularity

/-!
# The zero-history primary

The primary of the first stage starts at time zero from the compact wave. It is the homogeneous
forward evolution of (3.9) with the prescribed initial field. It is tangent to the normal field,
has angular mean zero and a smooth pressure, and has the parity used by the recursion.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketForwardPrimary

open Set MeasureTheory Euler.PacketCylinderField Euler.PacketProfileRecursion
  Euler.TransversePacketProvider
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (Y : InitialData P D)

/-- The homogeneous forcing. -/
abbrev forcing : Forcing P D (0 : VectorField) := homogeneousForcing D
/-- The primary velocity. -/
abbrev vector : VectorField := (forcing D).vector Y
/-- The primary pressure. -/
abbrev scalar : ScalarField := (forcing D).scalar Y
/-- The time derivative of the primary velocity. -/
abbrev derivative : VectorField := (forcing D).vectorDerivative Y

/-- The primary solution. -/
abbrev solution : Solution P D 0 := (forcing D).solution Y

end Euler.PacketForwardPrimary
