/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Time.BudgetTimeChange

/-!
# Grade profiles from one growth profile

One positive growth profile `g` and one amplitude `α > 0` determine all grade profiles: the high
profile of grade `p` is `α · meanScale H0 p · g`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set

/-- Changing the time endpoint commutes with scalar multiplication. -/
private theorem timeProfileChange_smul {T T' : ℝ} (g : C(Icc (0 : ℝ) T, ℝ)) (h : T = T') (c : ℝ) :
    timeProfileChange (c • g) h = c • timeProfileChange g h := by
  subst T'
  rfl

end Euler.PacketCylinderField

namespace Euler.PacketTimeProfile.Scales

open Set Euler.PacketCylinderField

/-- The high profile is a multiple of the growth profile. -/
private theorem high_eq_smul_growth {K : Type*} [TopologicalSpace K] (S : Scales K) (p : ℕ) :
    S.high p = meanScale S.H0 p • S.growth := by
  apply ContinuousMap.ext
  intro t
  change S.growth t*meanScale S.H0 p = meanScale S.H0 p*S.growth t
  exact mul_comm _ _

/-- The high profile after an endpoint change, when the growth profile is `α g`. -/
theorem high_timeProfile_eq {T T' : ℝ} (S : Scales (Icc (0 : ℝ) T))
    (h : T = T') (g : C(Icc (0 : ℝ) T', ℝ)) (α : ℝ)
    (hgrowth : timeProfileChange S.growth h = α • g) (p : ℕ) :
    timeProfileChange (S.high p) h = (α*meanScale S.H0 p) • g := by
  rw [high_eq_smul_growth, timeProfileChange_smul, hgrowth, smul_smul, mul_comm]

/-- The scales with growth profile `α g`. -/
@[expose] def ofTimeProfile {T T' : ℝ} (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    (h : T = T') (α : ℝ) (hα : 0 < α) : Scales (Icc (0 : ℝ) T') :=
  ofGrowth (α • timeProfileChange g h)
    (fun t ↦ mul_pos hα (timeProfileChange_pos g hg h t))

/-- The growth profile of `ofTimeProfile` is `α g`. -/
theorem ofTimeProfile_growth {T T' : ℝ} (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    (h : T = T') (α : ℝ) (hα : 0 < α) :
    timeProfileChange (ofTimeProfile g hg h α hα).growth h.symm = α • g := by
  change timeProfileChange (α • timeProfileChange g h) h.symm = α • g
  rw [timeProfileChange_smul, timeProfileChange_roundtrip]

/-- The grade factor `α · meanScale H0 p` is positive. -/
theorem gradeFactor_pos {K : Type*} [TopologicalSpace K] (S : Scales K)
    (α : ℝ) (hα : 0 < α) (p : ℕ) : 0 < α*meanScale S.H0 p :=
  mul_pos hα (meanScale_pos S.H0 S.H0_pos p)

end Euler.PacketTimeProfile.Scales
