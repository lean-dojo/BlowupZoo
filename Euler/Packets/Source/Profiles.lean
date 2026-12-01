/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Profile.Step.Regularity
import Euler.Packets.Profile.Step.Parity
public import Euler.Packets.Primary.Parity
public import Euler.Packets.Source.Coefficients.Operators

/-!
# The source packet recursion is admissible

The profile recursion of §3.5 runs with the source mean inverse, a transverse solver `S` and the
primary profile of a homogeneous solution `A`. Strong induction on the grade applies the two
inverses at each step, so every profile carries regularity and locality witnesses, and the mean
and high forcings at every grade `p ≥ 2` are admissible inputs for the two inverses. If the data
are even and `S` and `A` have the joint parity, every profile has the reflection parity.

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

open Set Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} (hT : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  (A : Euler.TransversePacketProvider.Solution P D 0)

/-- The profiles of the source packet, recursively solved from the primary profile of `A`. -/
@[expose] def sourceProfiles : ℕ → Profile :=
  profiles (sourceOperators M S) (primaryProfile (sourceOperators M S) A.vector A.scalar)

include hT in
/-- Every source profile has regularity witnesses. -/
theorem sourceProfiles_regular (p : ℕ) :
    Nonempty (ProfileRegularity P M.T M.T_pos.le D.support (sourceProfiles M S A p)) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    obtain rfl | rfl | hp : p = 0 ∨ p = 1 ∨ 2 ≤ p := by omega
    · rw [sourceProfiles, profiles_zero]
      exact ⟨ProfileRegularity.zero P M.T M.T_pos.le D.support⟩
    · rw [sourceProfiles, profiles_one]
      exact ⟨((ProfileRegularity.primary A _ rfl).changeTime hT.symm M.T_pos.le)⟩
    · rw [sourceProfiles, profiles_eq_step _ _ p hp]
      exact ⟨ProfileRegularity.step M D hT S (sourceCoefficientData M S hT) rfl rfl rfl hp
        fun i hi ↦ Classical.choice (ih i hi)⟩

/-- A chosen regularity witness for each source profile. -/
def sourceProfileWitness (p : ℕ) :
    ProfileRegularity P M.T M.T_pos.le D.support (sourceProfiles M S A p) :=
  Classical.choice (sourceProfiles_regular M hT S A p)

/-- The mean forcing of the source packet at grade `p ≥ 2` is an admissible mean input. -/
def sourceMeanForcing (p : ℕ) (hp : 2 ≤ p) :
    Euler.MeanPacketProvider.Forcing M (meanForce (sourceOperators M S) p (sourceProfiles M S A)) :=
  let G := fun i (_ : i < p) ↦ sourceProfileWitness M hT S A i
  let W := G (p-1) (by omega)
  (ProfileRegularity.prefixFields G).meanForcing M (sourceCoefficientData M S hT) (by omega)
    W.correctorDerivative W.corrector_time W.pressure

/-- The high forcing of the source packet at grade `p ≥ 2` is an admissible transverse input. -/
private def sourceHighForcing (p : ℕ) (hp : 2 ≤ p) :
    Euler.TransversePacketProvider.Forcing P D
      (highForce (sourceOperators M S) p (sourceProfiles M S A)) :=
  let G := fun i (_ : i < p) ↦ sourceProfileWitness M hT S A i
  let W := G (p-1) (by omega)
  (ProfileRegularity.prefixFields G).highForcing M D hT (sourceCoefficientData M S hT) hp
    W.correctorDerivative W.corrector_time W.pressure rfl (ProfileRegularity.prefixLocality G)
    W.pressure_zero

/-- The solution of the transverse equation (3.29) that gives the high profile at grade `p ≥ 2`. -/
def sourceHighSolution (p : ℕ) (hp : 2 ≤ p) :
    Euler.TransversePacketProvider.Solution P D
      (highForce (sourceOperators M S) p (sourceProfiles M S A)) :=
  S.solve (Classical.choice ⟨sourceHighForcing M hT S A p hp⟩)

/-- At grade `p ≥ 2` the high profile and its pressure are those of `sourceHighSolution`. -/
theorem sourceProfiles_high_eq (p : ℕ) (hp : 2 ≤ p) :
    (sourceProfiles M S A p).high = (sourceHighSolution M hT S A p hp).vector ∧
      (sourceProfiles M S A p).highPressure = (sourceHighSolution M hT S A p hp).scalar := by
  rw [show sourceProfiles M S A p = step _ p (sourceProfiles M S A) from profiles_eq_step _ _ p hp]
  exact Prod.mk.inj (S.highSolve_of_admissible _)

/-- A chosen admissible mean input at grade `p ≥ 2`; its velocity and pressure solve the mean
equation (3.37) with the mean forcing. -/
def sourceMeanSolution (p : ℕ) (hp : 2 ≤ p) :
    Euler.MeanPacketProvider.Forcing M (meanForce (sourceOperators M S) p (sourceProfiles M S A)) :=
  Classical.choice ⟨sourceMeanForcing M hT S A p hp⟩

/-- At grade `p ≥ 2` the mean profile and its pressure are those of `sourceMeanSolution`. -/
theorem sourceProfiles_mean_eq (p : ℕ) (hp : 2 ≤ p) :
    (sourceProfiles M S A p).mean = (sourceMeanSolution M hT S A p hp).vector ∧
      (sourceProfiles M S A p).meanPressure = (sourceMeanSolution M hT S A p hp).scalar := by
  rw [show sourceProfiles M S A p = step _ p (sourceProfiles M S A) from profiles_eq_step _ _ p hp]
  exact Prod.mk.inj (Euler.MeanPacketProvider.meanSolve_of_admissible M _ _)

include hT in
/-- At every grade `p ≥ 1` the high profile and its pressure come from a transverse solution. -/
theorem sourceProfiles_high_solution (p : ℕ) (hp : 1 ≤ p) :
    ∃ raw, ∃ B : Euler.TransversePacketProvider.Solution P D raw,
      (sourceProfiles M S A p).high = B.vector ∧ (sourceProfiles M S A p).highPressure = B.scalar :=
        by
  obtain rfl | hp : p = 1 ∨ 2 ≤ p := by omega
  · exact ⟨0, A, by rw [sourceProfiles, profiles_one]; rfl,
      by rw [sourceProfiles, profiles_one]; rfl⟩
  · exact ⟨_, _, sourceProfiles_high_eq M hT S A p hp⟩

include hT in
/-- For even data, a parity preserving solver and a primary solution with the joint parity, every
source profile has the reflection parity. -/
theorem sourceProfiles_parity (eM : Euler.MeanPacketProvider.EvenData M)
    (hF : ∀ t x, D.F.field t (-x) = D.F.field t x) (hDM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (hS : S.PreservesParity) (hA : A.JointParity) (p : ℕ) :
    ProfileParity M.T (sourceProfiles M S A p) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    obtain rfl | rfl | hp : p = 0 ∨ p = 1 ∨ 2 ≤ p := by omega
    · rw [sourceProfiles, profiles_zero]
      exact ProfileParity.zero M.T
    · rw [sourceProfiles, profiles_one]
      exact (ProfileParity.primary hA _ rfl).changeTime hT.symm
    · rw [sourceProfiles, profiles_eq_step _ _ p hp]
      exact ProfileParity.step M D hT S (sourceCoefficientData M S hT) rfl rfl rfl
        (coefficientEven_sourceOperators M S hF hDM) eM hS hp
            (fun i _ ↦ sourceProfileWitness M hT S A i) ih

end Euler.PacketCylinderField
