/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Grades.Finite.Diagonal

public import Euler.Packets.Residual.Cancellation

/-!
# Grades zero and one of the recursion

The primary profile has only a high coefficient and pressure. With it, the residual coefficients
of grades zero and one vanish: grade zero because there are no terms, grade one because the
primary is transverse to `m`, so the fast advection of the primary against itself drops.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketProfileRecursion

open Euler.PacketPointJets Euler.FiniteGrades Euler.PacketResidual InnerProductSpace Finset

/-- The primary profile with high coefficient `A`, pressure `π`, and its corrector. -/
@[expose] def primaryProfile (O : Operators) (A : VectorField) (π : ScalarField) : Profile :=
  ⟨A, 0, O.curlCorrector A, π, 0⟩

/-- The assembled velocity jets vanish at grade zero. -/
theorem assembledJets_zero (O : Operators) (N : ℕ) (a : ℕ → Profile) (ha : a 0 = 0) (z : Domain) :
    assembledJets O N a z 0=0 := by
  unfold assembledJets
  apply assemble_zero
  rw [ha]
  simp [Euler.PacketPointJets.slicedJet_zero]

/-- The pressure jets vanish at grade zero. -/
theorem pressureJets_zero (N : ℕ) (a : ℕ → Profile) (ha : a 0 = 0) (z : Domain) :
    pressureJets N a z 0=0 := by
  unfold pressureJets
  apply assemble_zero
  rw [ha]
  simp [pressureJet_zero]

/-- The grade zero residual coefficient vanishes. -/
theorem recursiveGrade_zero (O : Operators) (primary : Profile) (N : ℕ) (z : Domain)
    (hqθ : ∀ i ≤ N, fastPressure (O.normal z) (pressureJet (profiles O primary i).meanPressure z) =
      0) :
    recursiveGrade O N (profiles O primary) z 0=0 := by
  have hv := assembledJets_zero O N (profiles O primary) (profiles_zero O primary) z
  have hq := pressureJets_zero N (profiles O primary) (profiles_zero O primary) z
  have hp : fastPressure (O.normal z) (pressureJets N (profiles O primary) z 1)=0 := by
    unfold pressureJets
    rw [assembled_fast_pressure N 0 (Nat.zero_le N) _ _ _ hqθ]
    simp [pressureJet_zero]
  exact coefficient_zero_grade N _ _ _ _ _ _ _ hv (by rw [hq, map_zero]) hp

/-- The grade one nonlinear coefficient vanishes for a transverse primary. -/
private theorem nonlinearGrade_one (M : ℕ) (hM : 2 ≤ M) (FInv : ℝ^3 →L[ℝ] ℝ^3) (m : ℝ^3)
    (u : ℕ → VectorJet) (hu0 : u 0 = 0) (htan : ⟪m, (u 1).1⟫_ℝ = 0) :
    nonlinearGrade M 1 FInv m u=0 := by
  unfold nonlinearGrade
  rw [convolution_eq_range M 1 (by omega), convolution_eq_range M 2 hM]
  have hfast := fastAdvection_tangent_left m (u 1) (u 1) htan
  simp [sum_range_succ, hu0, hfast, map_zero, LinearMap.zero_apply]

/-- The grade one residual coefficient vanishes for the primary profile. -/
theorem recursiveGrade_one (O : Operators) (A : VectorField) (π : ScalarField)
    (N : ℕ) (hN : 1 ≤ N) (z : Domain)
    (hqθ : ∀ i ≤ N, fastPressure (O.normal z)
      (pressureJet (profiles O (primaryProfile O A π) i).meanPressure z) = 0)
    (htan : ⟪O.normal z, A z⟫_ℝ = 0)
    (hlinear : linearPart (O.strain z) (slicedJet O.interval A z) +
      fastPressure (O.normal z) (pressureJet π z) = 0) :
    recursiveGrade O N (profiles O (primaryProfile O A π)) z 1=0 := by
  let a := profiles O (primaryProfile O A π)
  have ha : a 0=0 := profiles_zero O _
  have hmean : (a 1).mean=0 := by simp [a, primaryProfile]
  have hu1 : assembledJets O N a z 1=slicedJet O.interval A z := by
    rw [assembledJets_eq_velocityJet O N a ha z 1 hN, velocityJet_primary O a ha hmean z]
    simp [a, primaryProfile]
  have hnl : nonlinearGrade (N+1) 1 (O.inverseFrame z) (O.normal z) (assembledJets O N a z)=0 :=
    nonlinearGrade_one (N+1) (by omega) _ _ _ (assembledJets_zero O N a ha z)
      (by rw [hu1]; exact htan)
  have he : recursiveGrade O N a z 1=
      (linearPart (O.strain z) (slicedJet O.interval (a 1).high z)+
        fastPressure (O.normal z) (pressureJet (a 1).highPressure z))+
      (linearPart (O.strain z) (slicedJet O.interval (a 1).mean z)+
        slowPressure (O.inverseFrame z) (pressureJet (a 1).meanPressure z))+
      (linearPart (O.strain z) (slicedJet O.interval (a 0).corrector z)+
        slowPressure (O.inverseFrame z) (pressureJet (a 0).highPressure z))+
      nonlinearGrade (N+1) 1 (O.inverseFrame z) (O.normal z) (assembledJets O N a z) := by
    unfold recursiveGrade assembledJets pressureJets
    have h := coefficient_assembled N 1 le_rfl hN (linearPart (O.strain z))
      (slowPressure (O.inverseFrame z)) (fastPressure (O.normal z))
      (slowAdvection (O.inverseFrame z)) (fastAdvection (O.normal z))
      (fun i ↦ slicedJet O.interval (a i).high z) (fun i ↦ slicedJet O.interval (a i).mean z)
      (fun i ↦ slicedJet O.interval (a i).corrector z) (fun i ↦ pressureJet (a i).meanPressure z)
      (fun i ↦ pressureJet (a i).highPressure z) hqθ
    simpa only [Nat.sub_self, nonlinearGrade, add_assoc] using h
  change recursiveGrade O N a z 1=0
  rw [he, hnl]
  simpa only [a, profiles_one, profiles_zero, primaryProfile, zero_corrector, zero_highPressure,
    Euler.PacketPointJets.slicedJet_zero, pressureJet_zero, map_zero, add_zero,
        zero_add] using hlinear

end Euler.PacketProfileRecursion
