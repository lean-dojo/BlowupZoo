/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Amplification.Frame.Scaled.Velocity.Basic

/-!
# The scaled velocity system

The scaled velocity supplies the first two transport equations and the
scalar flux equation used in amplification. Only the first two rows of the
transport matrix matter, and the tangency constraint removes the third
scaled coordinate. The flux identity holds with one-sided derivatives at
the endpoints of packet paths as well as in the interior.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 and 3.2.
-/

public section

noncomputable section


namespace Euler.PacketMovingFrame

open Set Euler.PacketRay InnerProductSpace

/-- A harmless third-row extension of a two-row transport matrix. -/
def firstTwoRows (C : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if i = 0 then C 0 j else C 1 j

/-- The first velocity right-hand side only reads the first two rows of the
transport matrix. -/
private theorem velocityFirstRhs_firstTwoRows (A C : Fin 3 → Fin 3 → ℝ)
    (ε P Q N U V : ℝ) :
    velocityFirstRhs A (firstTwoRows C) ε P Q N U V =
      velocityFirstRhs A C ε P Q N U V := by rfl

/-- The second velocity right-hand side only reads the first two rows of the
transport matrix. -/
private theorem velocitySecondRhs_firstTwoRows (A C : Fin 3 → Fin 3 → ℝ)
    (ε P Q N U V : ℝ) :
    velocitySecondRhs A (firstTwoRows C) ε P Q N U V =
      velocitySecondRhs A C ε P Q N U V := by rfl

/-- The scalar error estimate needs no assumption on the physical third
transport row. -/
theorem velocity_rhs_error_firstTwo
    {A C : Fin 3 → Fin 3 → ℝ} {Θ e ε β P Q N P₀ Q₀ U V : ℝ}
    (hΘ : 1 ≤ Θ) (hε : 0 ≤ ε) (hεe : ε ≤ e)
    (hsmall : 10000 * e * Θ ^ 5 ≤ 1) (hβ : |β| ≤ 1)
    (hA : ∀ i j, |A i j - idealVelocityEntry β i j| ≤ 3 * e)
    (hC : ∀ j, |C 0 j - idealUnprojectedEntry 0 j| ≤ 5 * e ∧
      |C 1 j - idealUnprojectedEntry 1 j| ≤ 5 * e)
    (hP₀ : |P₀| ≤ Θ ^ 2) (hQ₀ : |Q₀| ≤ 2 * Θ ^ 2)
    (hP : |P - P₀| ≤ 800 * e * Θ ^ 5)
    (hQ : |Q - Q₀| ≤ 800 * e * Θ ^ 5)
    (hN : |N - 1| ≤ 800 * e * Θ ^ 5) :
    |velocityFirstRhs A C ε P Q N U V -
        (-2 * V + 2 * P₀ * ((P₀ + β) * V + Q₀ * U) / (1 + P₀ ^ 2))| +
      |velocitySecondRhs A C ε P Q N U V + U| ≤
        200000 * e * Θ ^ 12 * (|U| + |V|) := by
  have he : 0 ≤ e := by linarith
  have hC' : ∀ i j, |firstTwoRows C i j - idealUnprojectedEntry i j| ≤ 5 * e := by
    intro i j
    fin_cases i
    · simpa [firstTwoRows] using (hC j).1
    · simpa [firstTwoRows] using (hC j).2
    · simpa [firstTwoRows, idealUnprojectedEntry] using (hC j).2
  simpa only [velocityFirstRhs_firstTwoRows, velocitySecondRhs_firstTwoRows] using
    velocity_rhs_error hΘ hε hεe hsmall hβ hA hC' hP₀ hQ₀ hP hQ hN

/-- The tangency constraint removes the third scaled coordinate. -/
theorem scaledVelocity_firstTwo_hasDerivWithinAt (B M : ℝ^3 →L[ℝ] ℝ^3)
    {m v r w : ℝ → ℝ^3} {s₀ t₀ a ε τ : ℝ} {S U : Set ℝ}
    (ha : a ≠ 0) (hε : ε ≠ 0) (hs₀ : s₀ ≠ 0)
    (hmap : MapsTo (physicalTime t₀ a ε) U S)
    (hm : HasDerivWithinAt m (-B.adjoint (m (physicalTime t₀ a ε τ))) S (physicalTime t₀ a ε τ))
    (hv : HasDerivWithinAt v (-B (v (physicalTime t₀ a ε τ)) +
      (2 * ⟪m (physicalTime t₀ a ε τ), B (v (physicalTime t₀ a ε τ))⟫_ℝ /
        ‖m (physicalTime t₀ a ε τ)‖ ^ 2) • m (physicalTime t₀ a ε τ)) S (physicalTime t₀ a ε τ))
    (hw : HasDerivWithinAt w (-M (w (physicalTime t₀ a ε τ)) +
      (2 * ⟪r (physicalTime t₀ a ε τ), M (w (physicalTime t₀ a ε τ))⟫_ℝ /
        ‖r (physicalTime t₀ a ε τ)‖ ^ 2) • r (physicalTime t₀ a ε τ)) S (physicalTime t₀ a ε τ))
    (hm0 : m (physicalTime t₀ a ε τ) ≠ 0) (hv0 : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ), v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hr0 : r (physicalTime t₀ a ε τ) ≠ 0)
    (hrw : ⟪r (physicalTime t₀ a ε τ), w (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hN : scaledRay m v r s₀ t₀ a ε τ 2 ≠ 0) :
    let R := scaledRay m v r s₀ t₀ a ε τ
    let V := scaledVelocity m v w t₀ a ε τ
    let A := scaledAction M m v a ε (physicalTime t₀ a ε τ)
    let C := scaledTransport B M m v a ε (physicalTime t₀ a ε τ)
    HasDerivWithinAt (fun σ ↦ scaledVelocity m v w t₀ a ε σ 0)
      (velocityFirstRhs A C ε (R 0) (R 1) (R 2) (V 0) (V 1)) U τ ∧
    HasDerivWithinAt (fun σ ↦ scaledVelocity m v w t₀ a ε σ 1)
      (velocitySecondRhs A C ε (R 0) (R 1) (R 2) (V 0) (V 1)) U τ := by
  have hthird := thirdVelocity_of_pairing _ _ hN
    (scaled_pairing_zero m v r w hs₀ hε hm0 hv0 hmv hrw)
  constructor
  · have h := scaledVelocity_hasDerivWithinAt B M ha hε hs₀ hmap hm hv hw hm0 hv0 hmv hr0 0
    rw [scaledVelocityRhs_first _ _ _ _ _ hthird] at h
    exact h
  · have h := scaledVelocity_hasDerivWithinAt B M ha hε hs₀ hmap hm hv hw hm0 hv0 hmv hr0 1
    rw [scaledVelocityRhs_second _ _ _ _ _ hthird] at h
    exact h

end Euler.PacketMovingFrame
