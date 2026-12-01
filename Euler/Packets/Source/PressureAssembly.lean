/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Pressure.Mean.PressureGradient
public import Euler.Packets.Source.Profiles

/-!
# Pressure gradient witnesses of the source packet

The pressure Hessian estimate of §3.7 needs a lifted gradient for every pressure profile of the
expansion (3.34), and each grade of the source recursion has one. The high pressures come from the
transverse inverse (3.29) and the mean pressures from the mean inverse (3.21); grade zero and the
mean part of grade one are zero. Summing over grades gives a witness for the assembled pressure
`qᵃ`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 10.7 and 10.8.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketPointJets Euler.PacketProfileRecursion Euler.PacketPressure
  Euler.TransversePacketProvider

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (hTime : M.T = D.T) (S : Solver P D) (A : Solution P D 0) (κ : ℝ) (m : ℝ^3)

/-- The gradient witness of the high pressure at every grade: zero at grade zero, the pressure of
`A` at grade one and the pressure of the transverse solution above. -/
def sourceHighPressureWitness (p : ℕ) :
    GradientWitness P M.T κ m (sourceProfiles M S A p).highPressure := by
  by_cases hp0 : p = 0
  · subst p
    simp only [sourceProfiles, profiles_zero]
    exact GradientWitness.zero P M.T κ m
  by_cases hp1 : p = 1
  · subst p
    simp only [sourceProfiles, profiles_one, primaryProfile]
    exact (A.pressureWitness κ m).changeTime hTime.symm
  have hp : 2 ≤ p := by omega
  rw [(sourceProfiles_high_eq M hTime S A p hp).2]
  exact ((sourceHighSolution M hTime S A p hp).pressureWitness κ m).changeTime hTime.symm

/-- The gradient witness of the mean pressure at every grade: zero at grades zero and one and the
pressure of the mean solve above. -/
def sourceMeanPressureWitness (p : ℕ) :
    GradientWitness P M.T κ m (sourceProfiles M S A p).meanPressure := by
  by_cases hp0 : p = 0
  · subst p
    simp only [sourceProfiles, profiles_zero]
    exact GradientWitness.zero P M.T κ m
  by_cases hp1 : p = 1
  · subst p
    simp only [sourceProfiles, profiles_one, primaryProfile]
    exact GradientWitness.zero P M.T κ m
  have hp : 2 ≤ p := by omega
  rw [(sourceProfiles_mean_eq M hTime S A p hp).2]
  exact (sourceMeanSolution M hTime S A p hp).pressureGradientWitness P κ m

/-- The gradient witness of the assembled source pressure through grade `N` at parameter `r`. -/
def sourcePressureWitness (N : ℕ) (r : ℝ) :
    GradientWitness P M.T κ m (fieldSum (N+1) r (assembledPressure N (sourceProfiles M S A))) :=
  GradientWitness.evaluateFamily (N+1) r _ (GradientWitness.assembleFamily N _ _
    (fun i _ ↦ sourceMeanPressureWitness M hTime S A κ m i)
    (fun i _ ↦ sourceHighPressureWitness M hTime S A κ m i))

end Euler.PacketCylinderField
