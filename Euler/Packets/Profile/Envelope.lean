/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Profile.GevreyProfileChoice
public import Euler.Analysis.Time.Gluing.Elapsed.Weight

/-!
# The grade scale from the amplitude bound

The grade scale `H0` of the time profiles is controlled by any bound `B ≥ 1` on `α g`, the source
amplitude times its time profile. Neither `α⁻¹` nor a ratio of extreme values of `g` enters.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketTimeProfile.Scales

open Set

/-- The grade scale of a growth profile is at most any bound `B ≥ 1` on it. -/
private theorem ofGrowth_H0_le {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (g : C(K, ℝ)) (hg : ∀ t, 0 < g t) (B : ℝ) (hB : 1 ≤ B)
    (hbound : ∀ t, g t ≤ B) : (ofGrowth g hg).H0 ≤ B := by
  apply max_le hB
  apply (ContinuousMap.norm_le g (zero_le_one.trans hB)).2
  intro t
  simpa only [Real.norm_eq_abs, abs_of_pos (hg t)] using hbound t

/-- The grade scale of `α g` is at most any bound `B ≥ 1` on `α g`. -/
theorem ofTimeProfile_H0_le {T T' : ℝ} (g : C(Icc (0 : ℝ) T, ℝ))
    (hg : ∀ t, 0 < g t) (h : T = T') (α : ℝ) (hα : 0 < α)
    (B : ℝ) (hB : 1 ≤ B) (hbound : ∀ t, α * g t ≤ B) :
    (ofTimeProfile g hg h α hα).H0 ≤ B := by
  subst T'
  exact ofGrowth_H0_le (α • g) (fun t ↦ mul_pos hα (hg t)) B hB hbound

end Euler.PacketTimeProfile.Scales

namespace Euler.ElapsedTimePathGluing

open Set

/-- The extended time profile keeps the bound `α g ≤ B`. -/
theorem smul_profile_le (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
    (g : C(Icc (0 : ℝ) (S - τ), ℝ))
    (hg0 : g ⟨0, le_rfl, sub_nonneg.mpr hτS⟩ = 1)
    (α B : ℝ) (hα : α ≤ B) (hbound : ∀ t, α * g t ≤ B)
    (t : Icc (0 : ℝ) S) : α*profile S τ hτ0 hτS g hg0 t ≤ B := by
  by_cases ht : (t : ℝ) ≤ τ
  · rw [profile_left S τ hτ0 hτS g hg0 ⟨t, t.property.1, ht⟩, mul_one]
    exact hα
  · rw [profile_right S τ hτ0 hτS g hg0 ⟨t, (not_le.mp ht).le, t.property.2⟩]
    exact hbound _

end Euler.ElapsedTimePathGluing
