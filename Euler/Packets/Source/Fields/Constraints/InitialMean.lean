/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Source.Profiles
import Euler.Mean.Packets.Symmetry.InitialZero

/-!
# Initial support of the source mean profiles

The mean inverse of §3.3 solves (3.19) with `supp B(0) ⊂ {|ℓy| ≤ 2}`. Every mean profile of the
source recursion therefore starts inside this ball. When the boundary coefficient `L` of (3.25)
vanishes, every mean profile starts from zero. Grades 0 and 1 have zero mean by construction and
higher grades inherit the property from the mean solve.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} (hT : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  (A : Euler.TransversePacketProvider.Solution P D 0)

include hT

/-- Each mean profile of the source recursion has initial support in `{‖ℓx‖ ≤ 2}`. -/
theorem source_mean_initial_support (p : ℕ) (θ : ℝ) :
    tsupport (fun x : ℝ^3 ↦ (sourceProfiles M S A p).mean (0, (x, θ))) ⊆
      {x : ℝ^3 | ‖M.ℓ • x‖ ≤ 2} := by
  obtain rfl | rfl | hp : p = 0 ∨ p = 1 ∨ 2 ≤ p := by omega
  · simp only [sourceProfiles, profiles_zero]
    change tsupport (fun _ : ℝ^3 ↦ (0 : ℝ^3)) ⊆ _
    simp
  · simp only [sourceProfiles, profiles_one]
    change tsupport (fun _ : ℝ^3 ↦ (0 : ℝ^3)) ⊆ _
    simp
  rw [show sourceProfiles M S A p = step _ p (sourceProfiles M S A) from profiles_eq_step _ _ p hp]
  exact Euler.MeanPacketProvider.meanSolve_initial_support M _ ⟨sourceMeanForcing M hT S A p hp⟩ θ

/-- When `L = 0`, each mean profile of the source recursion vanishes at time zero. -/
theorem source_mean_initial_zero (hL : M.L = 0) (p : ℕ) (x : ℝ^3) (θ : ℝ) :
    (sourceProfiles M S A p).mean (0, (x, θ)) = 0 := by
  obtain rfl | rfl | hp : p = 0 ∨ p = 1 ∨ 2 ≤ p := by omega
  · simp only [sourceProfiles, profiles_zero]
    rfl
  · simp only [sourceProfiles, profiles_one]
    rfl
  rw [show sourceProfiles M S A p = step _ p (sourceProfiles M S A) from profiles_eq_step _ _ p hp]
  exact Euler.MeanPacketProvider.meanSolve_zero_initial M hL _ ⟨sourceMeanForcing M hT S A p hp⟩ x θ

end Euler.PacketCylinderField
