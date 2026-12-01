/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Primary.Bounds.Budget
public import Euler.Packets.Scales.Common.Radius

/-!
# Enlarging the radius for the primary

The extra primary guards are met by one explicit enlargement of the common external radius.
Source coefficients and profile costs do not change. The lower bound may include the
terminal-wave radius, before the recursive solve begins.

## Main definitions

* `Euler.TransversePacketPrimary.requiredRadius`: the enlarged common radius.
* `Euler.TransversePacketPrimary.enlargeForPrimary`: the joined budget at the enlarged radius.

## Main results

* `Euler.TransversePacketPrimary.budget_enlargeForPrimary`: the enlarged budget meets the primary
  guards.
* `Euler.TransversePacketPrimary.Budget.enlargeRadius`: enlarging the radius keeps the guards.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketPrimary

open Euler.TransversePacketProvider Euler.ParameterWordGevrey Euler.TransverseFixedSobolev
  Euler.TimeLpGramSobolev Euler.FixedEvolutionSobolev Euler.CylinderDirichlet.Coefficients
  Euler.SourceCylinderForwardSobolev Euler.LinearDuhamel

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T} {ι : Type*} [Fintype ι] {q : ℕ}
  (L : Euler.TransversePacketJoin.Budget D τ hτ hτT ι q)

/-- The radius needed by the weak history estimate. -/
@[expose] def weakRadius : ℝ :=
  2*blockCost ι q τ L.Rc L.C₀ L.C₁ (D.initial τ hτ hτT.le).frameLower
    (endpointForcingCost ι q τ L.Rc L.C₁)*(sobolevCoefficientRadius ι L.Rc+1)

/-- The radius needed by the uniform estimates. -/
@[expose] def uniformRadius : ℝ :=
  2*gramBlockCost ι q (D.initial τ hτ hτT.le).frameLower L.Rc L.C₀
    (accelerationBlockAmplitude ι q L.Rc L.C₀ L.C₁
          (endpointForcingCost ι q τ L.Rc L.C₁) (traceCost τ))*
      (sobolevCoefficientRadius ι L.Rc+1)

/-- The radius needed by the forward estimate. -/
@[expose] def forwardRadius : ℝ :=
  2*forwardSobolevCost ι q (D.T-τ) L.C (τ⁻¹+traceCost τ)
    (forcingCost ι q L.Ri L.C₀*0) (18*L.Ri*L.C₀*L.C₁) (4*L.Ri)*
      (sobolevCoefficientRadius ι (4*L.Ri)+1)

/-- The common radius enlarged for the three independent primary guards. The uniform
acceleration guard already implies the `L²` guard, so it contributes only one lower bound to
this maximum. -/
@[expose] def requiredRadius (extra : ℝ) : ℝ :=
  max extra (max L.R (max (weakRadius L) (max (uniformRadius L) (forwardRadius L))))

/-- The required radius is at least the budget radius. -/
theorem le_requiredRadius (extra : ℝ) : L.R ≤ requiredRadius L extra :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- The required radius is at least the extra lower bound. -/
theorem extra_le_requiredRadius (extra : ℝ) : extra ≤ requiredRadius L extra := le_max_left _ _

/-- The joined budget with radius enlarged to `requiredRadius`. -/
@[expose] def enlargeForPrimary (extra : ℝ) : Euler.TransversePacketJoin.Budget D τ hτ hτT ι q :=
  L.enlargeRadius (requiredRadius L extra) (le_requiredRadius L extra)

/-- The enlarged budget meets the primary guards. -/
theorem budget_enlargeForPrimary (extra : ℝ) : Budget (enlargeForPrimary L extra) where
  history_weak := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  history_uniform := le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  forward_radius := le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

namespace Budget

variable {L} (H : Budget L) (R' : ℝ) (hR : L.R ≤ R')

include H in
/-- Enlarging the radius preserves the primary guards. -/
theorem enlargeRadius : Budget (L.enlargeRadius R' hR) where
  history_weak := H.history_weak.trans hR
  history_uniform := H.history_uniform.trans hR
  forward_radius := H.forward_radius.trans hR

/-- Enlarging the radius does not change the velocity cost. -/
@[simp] theorem enlargeRadius_velocityCost : (H.enlargeRadius R' hR).velocityCost =
    H.velocityCost := by rfl

/-- Enlarging the radius does not change the derivative cost. -/
@[simp] theorem enlargeRadius_derivativeCost : (H.enlargeRadius R' hR).derivativeCost =
    H.derivativeCost := by rfl

end Budget
end Euler.TransversePacketPrimary
