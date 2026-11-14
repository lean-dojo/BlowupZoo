/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Correction.Primitive.Bounds
public import Euler.Packets.Forward.Budgets.Coefficients

/-!
# Polynomial correction bounds for the source budgets

The correction step of §3.6 needs coefficient bounds (3.44) that are fixed powers of the packet size
`P`. When the radius and amplitudes of a joined or forward source budget are at most `X ≥ 1`, the
correction coefficients obey the primitive envelope at `X`. That envelope is in turn at most a fixed
constant times a fixed power of `X`. Only the budget's own coefficient bounds enter.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider.SourceBudget

open Euler.PacketCorrectionPrimitive

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} (L : SourceBudget D) {R : ℝ} (NB : Euler.TransversePacketJoin.NormalBudget D 6 R)
  (P : ℝ) [Fact (0 < P)]

/-- When the budget radii and amplitudes are at most `X ≥ 1`, the correction coefficients satisfy
the primitive envelope at `X`. -/
theorem correctionCoefficients_primitive_bound (X : ℝ) (hX : 1 ≤ X)
    (hLR : L.Rc ≤ X) (hNR : NB.Rc ≤ X) (hC0 : L.C₀ ≤ X)
    (hC1 : L.C₁ ≤ X) (hCI : NB.C ≤ X) :
    CorrectionBounds D P (L.correctionCoefficients NB P) (primitiveEnvelope P X) := by
  unfold correctionCoefficients
  apply correctionBudget_bounds
  · exact hX
  · exact max_le hLR hNR
  · exact hC0
  · exact hC1
  · exact hCI

end Euler.TransversePacketProvider.SourceBudget
