/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Time.BudgetTimeChange
public import Euler.Packets.Primary.Regularity

/-!
# Profile budgets across equal time endpoints

Profile budgets and the growth profile of the scales transport along an equality `T = T'` of time
endpoints.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.ProfileBudget

open Set Euler.PacketProfileRecursion Euler.PacketTimeProfile

/-- A profile budget transports along an equality of time endpoints. -/
theorem changeTime {P T T' : ℝ} [Fact (0 < P)] {hT : 0 ≤ T} {support : Set ℝ^3}
    {a : Profile} {G : ProfileRegularity P T hT support a}
    {S : Scales (Icc (0 : ℝ) T)} {R : ℝ} {p : ℕ}
    (B : ProfileBudget G S R p) (h : T = T') (hT' : 0 ≤ T') :
    ProfileBudget (G.changeTime h hT') (S.changeTime h) R p := by
  subst T'
  exact B

end Euler.PacketCylinderField.ProfileBudget

namespace Euler.PacketTimeProfile.Scales

open Set Euler.PacketCylinderField

/-- The growth profile commutes with changing the time endpoint. -/
theorem growth_changeTime {T T' : ℝ} (S : Scales (Icc (0 : ℝ) T)) (h : T = T') :
    (S.changeTime h).growth = timeProfileChange S.growth h := by
  subst T'
  rfl

end Euler.PacketTimeProfile.Scales
