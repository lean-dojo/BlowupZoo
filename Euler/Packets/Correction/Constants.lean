/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Finite.Bounds.CoarseBounds

/-!
# Source costs of the normalized packet

The correction of §3.6 is driven by the lifted velocity `z` and the transport coefficient
`b = (κz, m₀ · z)` of (3.42). Its size is bounded by `B₀ ≤ k^{-1/2}`, which follows from (3.44).
The costs `velocity` and `normal` bound the velocity and normal parts of `z` from the grade costs
at radius `R`. They combine into the drift cost `drift`, which enters with a factor `k⁻¹`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCorrectionConstants

open Euler.PacketCylinderField

/-- The velocity cost from the first two grades. -/
@[expose] def velocity (R H C : ℝ) : ℝ :=
  C*(fixedVelocityGradeCost R H 1+fixedVelocityGradeCost R H 2+1)

/-- The normal cost from the second grade. -/
@[expose] def normal (R H C : ℝ) : ℝ := C*(fixedVelocityGradeCost R H 2+2)

/-- The drift cost `2(3 · velocity + normal)`. -/
@[expose] def drift (R H C : ℝ) : ℝ := 2*(3*velocity R H C+normal R H C)

/-- The velocity cost is nonnegative. -/
theorem velocity_nonneg (R H C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    0 ≤ velocity R H C := by
  have h₁ := fixedVelocityGradeCost_nonneg R H hR 1
  have h₂ := fixedVelocityGradeCost_nonneg R H hR 2
  unfold velocity
  positivity

/-- The normal cost is nonnegative. -/
theorem normal_nonneg (R H C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    0 ≤ normal R H C := by
  have h₂ := fixedVelocityGradeCost_nonneg R H hR 2
  unfold normal
  positivity

/-- The drift cost is nonnegative. -/
theorem drift_nonneg (R H C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    0 ≤ drift R H C := by
  have hv := velocity_nonneg R H C hR hC
  have hn := normal_nonneg R H C hR hC
  unfold drift
  positivity

/-- The drift terms with factors `|k⁻¹|` and `1/k` combine to `drift/k`. -/
theorem drift_div_frequency (R H C k : ℝ) (hk : 0 < k) :
    2*(3*|k⁻¹| * velocity R H C+normal R H C/k) = drift R H C/k := by cas

end Euler.PacketCorrectionConstants
