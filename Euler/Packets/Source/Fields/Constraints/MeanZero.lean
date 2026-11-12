/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Source.Fields.Regularity.Basic

/-!
# Angular mean and corrector identities for the source profiles

The transverse fields `A_p` of (3.33) have zero angular mean. Every high profile of the source
recursion is the velocity of a transverse solution, so it has zero mean over one period in `θ`.
At each grade `p ≥ 1` the corrector is the curl corrector `C_p = d × Q_p` of the high profile.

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

open Set MeasureTheory Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} (hT : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  (A : Euler.TransversePacketProvider.Solution P D 0)

include hT in
/-- Each high profile of the source recursion has zero integral over one period in `θ`. -/
theorem source_high_mean_zero (p : ℕ) (t : ℝ) (x : ℝ^3) :
    (∫ θ in (0 : ℝ)..P, (sourceProfiles M S A p).high (t, (x, θ))) = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [sourceProfiles, profiles_zero]
    exact intervalIntegral.integral_zero
  obtain ⟨_, B, h, -⟩ := sourceProfiles_high_solution M hT S A p hp
  rw [h]
  exact B.vector_mean_zero t x

/-- At each grade `p ≥ 1` the corrector of the source recursion is the curl corrector of its high
profile. -/
theorem source_corrector_eq (p : ℕ) (hp : 1 ≤ p) :
    (sourceProfiles M S A p).corrector = D.curlCorrector P (sourceProfiles M S A p).high := by
  obtain rfl | hp : p = 1 ∨ 2 ≤ p := by omega
  · simp only [sourceProfiles, profiles_one, primaryProfile]
    rfl
  exact profiles_corrector _ _ p hp

end Euler.PacketCylinderField
