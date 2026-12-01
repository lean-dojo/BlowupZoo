/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Grades.Finite.Diagonal

public import Euler.Packets.Profile.Recursion.Basic
public import Euler.Packets.Grades.Finite.Assembly
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The recursive forcing

For `2 ≤ p ≤ N` the forcing `fₚ` of (3.35) contains one undetermined term, `−(Bₚ·m)∂_θA₁`, and
(3.36) writes `fₚ = fₚ^known − (Bₚ·m)∂_θA₁`. The recursion solves the mean equation with forcing
`⟨fₚ^known⟩` and the oscillatory equation with the rest. The file checks that the two forcings
built by the recursion add up to the full coefficient forcing `fullForce`, and that the assembled
jets agree with the velocity jets of the profiles.

## Main definitions

* `assembledJets`: the jets of the assembled velocity coefficients.
* `fullForce`: the forcing `fₚ` of (3.35).

## Main results

* `assembledJets_eq_velocityJet`: the assembled jets are the velocity jets of the profiles.
* `knownForce_sub_interaction`: the splitting (3.36) of the forcing.
* `recursive_forces_sum`: the mean and oscillatory forcings add up to `fullForce`.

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

open Euler.PacketPointJets Euler.FiniteGrades InnerProductSpace

/-- The zero profile has zero oscillatory velocity. -/
@[simp] theorem zero_high : (0 : Profile).high=0 := by rfl
/-- The zero profile has zero mean coefficient. -/
@[simp] theorem zero_mean : (0 : Profile).mean=0 := by rfl
/-- The zero profile has zero divergence corrector. -/
@[simp] theorem zero_corrector : (0 : Profile).corrector=0 := by rfl
/-- The zero profile has zero pressure of the high coefficient. -/
@[simp] theorem zero_highPressure : (0 : Profile).highPressure=0 := by rfl
/-- The zero profile has zero pressure of the mean coefficient. -/
@[simp] theorem zero_meanPressure : (0 : Profile).meanPressure=0 := by rfl

/-- The jets of the assembled velocity coefficients `Vₚ` at a point. -/
@[expose]
def assembledJets (O : Operators) (N : ℕ) (a : ℕ → Profile) (z : Domain) : ℕ → VectorJet :=
  assemble N (fun i ↦ slicedJet O.interval (a i).high z+slicedJet O.interval (a i).mean z)
    (fun i ↦ slicedJet O.interval (a i).corrector z)

/-- For `i ≤ N`, the assembled jets agree with the velocity jets of the profiles. -/
theorem assembledJets_eq_velocityJet (O : Operators) (N : ℕ) (a : ℕ → Profile)
    (ha : a 0 = 0) (z : Domain) (i : ℕ) (hi : i ≤ N) :
    assembledJets O N a z i=velocityJet O.interval a z i := by
  by_cases hz : i=0
  · subst i
    unfold assembledJets
    rw [assemble_zero N _ _ (by rw [ha]; simp [slicedJet_zero])]
    simp [velocityJet]
  · unfold assembledJets
    rw [assemble_interior N i (by omega) hi]
    simp only [velocityJet, hz, ite_false]

/-- The first velocity jet is the jet of the primary oscillation `A₁`. -/
theorem velocityJet_primary (O : Operators) (a : ℕ → Profile) (ha : a 0 = 0)
    (hmean : (a 1).mean = 0) (z : Domain) :
    velocityJet O.interval a z 1=slicedJet O.interval (a 1).high z := by
  simp only [velocityJet, one_ne_zero, ite_false, hmean, Nat.sub_self, ha]
  simp [slicedJet_zero]

/-- The nonlinear grade `p` term does not depend on the truncation length once it exceeds `p`. -/
private theorem nonlinearGrade_cutoff (M K p : ℕ) (hM : p + 1 ≤ M) (hK : p + 1 ≤ K)
    (FInv : ℝ^3 →L[ℝ] ℝ^3) (m : ℝ^3) (u : ℕ → VectorJet) :
    nonlinearGrade M p FInv m u=nonlinearGrade K p FInv m u := by
  unfold nonlinearGrade
  rw [convolution_eq_range M p (by omega), convolution_eq_range K p (by omega),
    convolution_eq_range M (p+1) hM, convolution_eq_range K (p+1) hK]

/-- The grade `p` nonlinear term of the assembled jets is the known nonlinear term plus the
interaction `fastAdvection` of the new mean `Bₚ` with the primary `A₁`. -/
private theorem assembled_nonlinear_eq_known (O : Operators) (N p : ℕ) (hp : 2 ≤ p) (hpN : p ≤ N)
    (a : ℕ → Profile) (ha : a 0 = 0) (hmean : (a 1).mean = 0) (z : Domain)
    (hprimary : ⟪O.normal z, (a 1).high z⟫_ℝ = 0) (hhigh : ⟪O.normal z, (a p).high z⟫_ℝ = 0) :
    nonlinearGrade (N+1) p (O.inverseFrame z) (O.normal z) (assembledJets O N a z)=
      nonlinearGrade (p+1) p (O.inverseFrame z) (O.normal z) (knownJets O p a z)+
      fastAdvection (O.normal z) (slicedJet O.interval (a p).mean z)
        (slicedJet O.interval (a 1).high z) := by
  have h₀ : knownJets O p a z 0=0 := by
    simp [knownJets, history, velocityJet, show 0<p by omega]
  have h₁ : knownJets O p a z 1=slicedJet O.interval (a 1).high z := by
    simp only [knownJets, history, show 1<p by omega, ite_true]
    exact velocityJet_primary O a ha hmean z
  have hsame : ∀ i<p, assembledJets O N a z i=knownJets O p a z i := by
    intro i hi
    rw [assembledJets_eq_velocityJet O N a ha z i (by omega)]
    simp only [knownJets, history, hi, ite_true]
  have hnew : assembledJets O N a z p=knownJets O p a z p+
      (slicedJet O.interval (a p).high z+slicedJet O.interval (a p).mean z) := by
    unfold assembledJets
    rw [assemble_interior N p (by omega) hpN]
    simp only [knownJets, history, lt_irrefl, ite_false, ite_true]
    abel
  have h := nonlinearGrade_update (N+1) p hp (by omega) (O.inverseFrame z) (O.normal z)
    (knownJets O p a z) (assembledJets O N a z) (slicedJet O.interval (a p).high z)
    (slicedJet O.interval (a p).mean z) h₀ hsame hnew
    (by rw [h₁]; exact hprimary) hhigh
  rw [h, h₁, nonlinearGrade_cutoff (N+1) (p+1) p (by omega) le_rfl]

/-- The full coefficient forcing `fₚ` of (3.35) in grade `p`. -/
@[expose] def fullForce (O : Operators) (N p : ℕ) (a : ℕ → Profile) : VectorField :=
  fun z ↦ -(linearPart (O.strain z) (slicedJet O.interval (a (p-1)).corrector z)+
    slowPressure (O.inverseFrame z) (pressureJet (a (p-1)).highPressure z)+
    nonlinearGrade (N+1) p (O.inverseFrame z) (O.normal z) (assembledJets O N a z))

/-- The known forcing minus the interaction `(Bₚ·m)∂_θA₁` is the full forcing, as in (3.36). -/
private theorem knownForce_sub_interaction (O : Operators) (N p : ℕ) (hp : 2 ≤ p) (hpN : p ≤ N)
    (a : ℕ → Profile) (ha : a 0 = 0) (hmean : (a 1).mean = 0) (z : Domain)
    (hprimary : ⟪O.normal z, (a 1).high z⟫_ℝ = 0) (hhigh : ⟪O.normal z, (a p).high z⟫_ℝ = 0) :
    knownForce O p a z-fastAdvection (O.normal z) (slicedJet O.interval (a p).mean z)
      (slicedJet O.interval (a 1).high z)=fullForce O N p a z := by
  unfold knownForce fullForce
  rw [assembled_nonlinear_eq_known O N p hp hpN a ha hmean z hprimary hhigh]
  abel

/-- The mean and oscillatory forcings built by the recursion add up to the full forcing of
(3.35). -/
theorem recursive_forces_sum (O : Operators) (primary : Profile) (hmean : primary.mean = 0)
    (N p : ℕ) (hp : 2 ≤ p) (hpN : p ≤ N) (z : Domain)
    (hprimary : ⟪O.normal z, primary.high z⟫_ℝ = 0)
    (hhigh : ⟪O.normal z, (profiles O primary p).high z⟫_ℝ = 0) :
    meanForce O p (profiles O primary) z+highForce O p (profiles O primary) z=
      fullForce O N p (profiles O primary) z := by
  have hm : (profiles O primary 1).mean=0 := by rw [profiles_one, hmean]
  have ht : ⟪O.normal z, (profiles O primary 1).high z⟫_ℝ=0 := by cas
  have h := knownForce_sub_interaction O N p hp hpN (profiles O primary)
    (profiles_zero O primary) hm z ht hhigh
  unfold highForce
  rw [← profiles_mean O primary p hp]
  exact (by abel : meanForce O p (profiles O primary) z+
    (knownForce O p (profiles O primary) z-meanForce O p (profiles O primary) z-
      fastAdvection (O.normal z) (slicedJet O.interval (profiles O primary p).mean z)
        (slicedJet O.interval (profiles O primary 1).high z))=
      knownForce O p (profiles O primary) z-
      fastAdvection (O.normal z) (slicedJet O.interval (profiles O primary p).mean z)
        (slicedJet O.interval (profiles O primary 1).high z)).trans h

end Euler.PacketProfileRecursion
