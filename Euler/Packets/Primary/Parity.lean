/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Profile.Parity
public import Euler.Packets.Primary.Regularity

/-!
# Parity of the primary profile

The profile recursion of Proposition 3.1 tracks the parity of every coefficient under the joint
reflection `(x, θ) ↦ (-x, -θ)`. For a transverse solution with the joint parity, the primary
oscillation `A₁ = αχ₁v f_δ` of §3.5 and its curl corrector are odd, the mean vanishes, and the
pressure `π₁` is even. This starts the parity induction at grade one.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5 and Proposition 3.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 9 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} {raw : VectorField}

/-- The primary profile of a transverse solution with the joint parity has the parity required at
grade one. -/
theorem ProfileParity.primary {A : Euler.TransversePacketProvider.Solution P D raw}
    (hA : A.JointParity) (O : Operators) (hcorrector : O.curlCorrector = D.curlCorrector P) :
    ProfileParity D.T (primaryProfile O A.vector A.scalar) where
  high := hA.vector_odd
  mean := JointOdd.zero D.T
  corrector t x θ := by
    change O.curlCorrector A.vector (t, (-x, -θ)) = -O.curlCorrector A.vector (t, (x, θ))
    rw [hcorrector]
    exact hA.corrector_odd t x θ
  highPressure := hA.scalar_even
  meanPressure _ _ _ := rfl

end Euler.PacketCylinderField
