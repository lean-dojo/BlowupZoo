/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Profile.RecursiveBase

/-!
# The residual of the recursive packet

When every grade `1 ≤ p ≤ N` of the expansion (3.34) is cancelled, the momentum residual of the
finite sum is the sum of its tail grades `N+1 ≤ n ≤ 2N+2`. This is the form used for the bound
(3.45) on the normalized residual. `recursive_residual_tail` states it for the profiles generated
from a primary oscillation `(A, π)`, under the two linear equations (3.37) and (3.38) solved at
each order.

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

open Euler.PacketPointJets InnerProductSpace Finset

/-- If the primary solves its linear equation and each order `2 ≤ p ≤ N` solves (3.37) and (3.38),
the sliced momentum residual of the finite packet equals its tail sum over grades
`N+1 ≤ n ≤ 2N+2`. -/
theorem recursive_residual_tail (O : Operators) (A : VectorField) (π : ScalarField)
    (N : ℕ) (hN : 1 ≤ N) (κ : ℝ) (hκ : κ ≠ 0) (z : Domain)
    (hA : ∀ i, SliceDifferentiable O.interval (profiles O (primaryProfile O A π) i).high z)
    (hB : ∀ i, SliceDifferentiable O.interval (profiles O (primaryProfile O A π) i).mean z)
    (hC : ∀ i, SliceDifferentiable O.interval (profiles O (primaryProfile O A π) i).corrector z)
    (hq : ∀ i, DifferentiableAt ℝ
      (fun y ↦ (profiles O (primaryProfile O A π) i).meanPressure (z.1, y)) z.2)
    (hπ : ∀ i, DifferentiableAt ℝ
      (fun y ↦ (profiles O (primaryProfile O A π) i).highPressure (z.1, y)) z.2)
    (hqθ : ∀ i ≤ N, fastPressure (O.normal z)
      (pressureJet (profiles O (primaryProfile O A π) i).meanPressure z) = 0)
    (htan : ⟪O.normal z, A z⟫_ℝ = 0)
    (hprimary : linearPart (O.strain z) (slicedJet O.interval A z) +
      fastPressure (O.normal z) (pressureJet π z) = 0)
    (hhigh : ∀ p, 2 ≤ p → p ≤ N →
      ⟪O.normal z, (profiles O (primaryProfile O A π) p).high z⟫_ℝ = 0)
    (hmeanEquation : ∀ p, 2 ≤ p → p ≤ N →
      linearPart (O.strain z) (slicedJet O.interval (profiles O (primaryProfile O A π) p).mean z) +
      slowPressure (O.inverseFrame z)
          (pressureJet (profiles O (primaryProfile O A π) p).meanPressure z) =
        meanForce O p (profiles O (primaryProfile O A π)) z)
    (hhighEquation : ∀ p, 2 ≤ p → p ≤ N →
      linearPart (O.strain z) (slicedJet O.interval (profiles O (primaryProfile O A π) p).high z) +
      fastPressure (O.normal z) (pressureJet (profiles O (primaryProfile O A π) p).highPressure z) =
        highForce O p (profiles O (primaryProfile O A π)) z) :
    slicedMomentumResidual O.interval κ (O.inverseFrame z) (O.strain z) (O.normal z)
      (fieldSum (N+1) κ (assembledVelocity N (profiles O (primaryProfile O A π))))
      (fieldSum (N+1) κ (assembledPressure N (profiles O (primaryProfile O A π)))) z=
      ∑ n ∈ Ico (N+1) (2*N+3), κ^n • recursiveGrade O N (profiles O (primaryProfile O A π)) z n :=
          by
  let a := profiles O (primaryProfile O A π)
  have hv : ∀ i, SliceDifferentiable O.interval (assembledVelocity N a i) z :=
    fun i ↦ sliceDifferentiable_assemble O.interval N i _ _ z
      (fun j _ ↦ (hA j).add (hB j)) (fun j _ ↦ hC j)
  have hp : ∀ i, DifferentiableAt ℝ (fun y ↦ assembledPressure N a i (z.1, y)) z.2 :=
    fun i ↦ spatialDifferentiable_assemble N i _ _ z (fun j _ ↦ hq j) (fun j _ ↦ hπ j)
  have hu0 : slicedJet O.interval (assembledVelocity N a 0) z=0 := by
    rw [slicedJet_assembledVelocity O N a z hA hB hC]
    exact assembledJets_zero O N a (profiles_zero O _) z
  have hp0 : fastPressure (O.normal z) (pressureJet (assembledPressure N a 0) z)=0 := by
    rw [pressureJet_assembledPressure N a z hq hπ, pressureJets_zero N a (profiles_zero O _) z,
      map_zero]
  have hc : ∀ n ≤ N,
      slicedMomentumGrade O.interval (N+1) (O.inverseFrame z) (O.strain z) (O.normal z)
        (assembledVelocity N a) (assembledPressure N a) z n=0 := by
    intro n hn
    rw [recursiveGrade_eq O N a z hA hB hC hq hπ]
    by_cases hn0 : n=0
    · subst n
      exact recursiveGrade_zero O _ N z hqθ
    by_cases hn1 : n=1
    · subst n
      exact recursiveGrade_one O A π N hN z hqθ htan hprimary
    · have hn2 : 2 ≤ n := by omega
      exact recursiveGrade_eq_zero O _ rfl N n hn2 hn z htan (hhigh n hn2 hn) hqθ
        (hmeanEquation n hn2 hn) (hhighEquation n hn2 hn)
  have h := slicedMomentum_fieldSum_tail O.interval N κ hκ (O.inverseFrame z) (O.strain z)
    (O.normal z) (assembledVelocity N a) (assembledPressure N a) z
    (fun i _ ↦ (hv i).1) (fun i _ ↦ (hv i).2) (fun i _ ↦ hp i) hu0 hp0 hc
  rw [h]
  apply sum_congr rfl
  intro n _
  rw [recursiveGrade_eq O N a z hA hB hC hq hπ]

end Euler.PacketProfileRecursion
