/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Pressure.Jet

/-!
# The sliced momentum residual

The packet fields are defined on the closed interval `[0,T]`, so time derivatives are taken
within the interval. `slicedMomentumResidual` is the momentum residual with these one-sided
derivatives and `slicedMomentumGrade` its coefficient of `κⁿ`.
`slicedMomentum_fieldSum_tail` shows that a finite sum whose low grades vanish has residual equal
to its tail sum over `N+1 ≤ n ≤ 2N+2`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketPointJets

open Euler.PacketResidual Finset Set

/-- The momentum residual `W_t + MW + slow and fast pressure + advection`, with time derivatives
within the set `s`. -/
@[expose] def slicedMomentumResidual (s : Set ℝ) (κ : ℝ) (FInv M : ℝ^3 →L[ℝ] ℝ^3) (m : ℝ^3)
    (u : Domain → ℝ^3) (p : Domain → ℝ) (z : Domain) : ℝ^3 :=
  linearPart M (slicedJet s u z)+slowPressure FInv (pressureJet p z)+
    κ⁻¹ • fastPressure m (pressureJet p z)+
    slowAdvection FInv (slicedJet s u z) (slicedJet s u z)+
    κ⁻¹ • fastAdvection m (slicedJet s u z) (slicedJet s u z)

/-- The coefficient of `κⁿ` in the sliced momentum residual of a finite expansion. -/
@[expose] def slicedMomentumGrade (s : Set ℝ) (N : ℕ) (FInv M : ℝ^3 →L[ℝ] ℝ^3) (m : ℝ^3)
    (u : ℕ → Domain → ℝ^3) (p : ℕ → Domain → ℝ) (z : Domain) (n : ℕ) : ℝ^3 :=
  coefficient N (linearPart M) (slowPressure FInv) (fastPressure m)
    (slowAdvection FInv) (fastAdvection m) (fun i ↦ slicedJet s (u i) z)
      (fun i ↦ pressureJet (p i) z) n

/-- If grades `0,…,N` of the expansion vanish, the residual of the finite sum is the sum of the tail
grades `N+1 ≤ n ≤ 2N+2`, for every set `s` of times. -/
theorem slicedMomentum_fieldSum_tail (s : Set ℝ) (N : ℕ) (κ : ℝ) (hκ : κ ≠ 0)
    (FInv M : ℝ^3 →L[ℝ] ℝ^3) (m : ℝ^3)
    (u : ℕ → Domain → ℝ^3) (p : ℕ → Domain → ℝ) (z : Domain)
    (hut : ∀ i ≤ N + 1, DifferentiableWithinAt ℝ (fun t ↦ u i (t, z.2)) s z.1)
    (hux : ∀ i ≤ N + 1, DifferentiableAt ℝ (fun y ↦ u i (z.1, y)) z.2)
    (hpx : ∀ i ≤ N + 1, DifferentiableAt ℝ (fun y ↦ p i (z.1, y)) z.2)
    (hu0 : slicedJet s (u 0) z = 0) (hp0 : fastPressure m (pressureJet (p 0) z) = 0)
    (hcancel : ∀ n ≤ N, slicedMomentumGrade s (N + 1) FInv M m u p z n = 0) :
    slicedMomentumResidual s κ FInv M m (fieldSum (N+1) κ u) (fieldSum (N+1) κ p) z=
      ∑ n ∈ Ico (N+1) (2*N+3), κ^n • slicedMomentumGrade s (N+1) FInv M m u p z n := by
  unfold slicedMomentumResidual
  rw [slicedJet_fieldSum s (N+1) κ u z hut hux,
    pressureJet_fieldSum (N+1) κ p z hpx]
  exact packet_residual_eq_tail N κ hκ (linearPart M) (slowPressure FInv) (fastPressure m)
    (slowAdvection FInv) (fastAdvection m) (fun i ↦ slicedJet s (u i) z)
      (fun i ↦ pressureJet (p i) z) hu0 hp0 hcancel

end Euler.PacketPointJets
