/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Amplification.Frame.RaySystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith.Lemmas
import CAS.ExactTactic

/-!
# The algebra of the scaled velocity components

In §4.3 the frame components of the ray and the velocity are rescaled by
(4.16): `m/s₀ = (P, εQ, N)` and `v = (εU, V, εW)`. For the velocity this is finite-dimensional
algebra. The weights `velocityScale ε = (ε, 1, ε)` pair with `rayScale`, and `scaling_denominator`,
`scaling_flux` and `scaling_pairing` rewrite the pressure denominator, the pressure flux and the
transversality pairing in scaled components. `scaling_velocity_rate` then turns the moving frame
equation into `scaledVelocityRhs`, and transversality `PU + QV + NW = 0` eliminates the third
component, which gives the two scalar right sides used for the ideal system.

## Main definitions

* `velocityScale`: the velocity weights `(ε, 1, ε)`.
* `scaledVelocityRhs`: the right side of the scaled velocity equation.

## Main results

* `scaling_velocity_rate`: the moving frame equation in scaled components.
* `scaledVelocityRhs_first`, `scaledVelocityRhs_second`: the two scalar right sides after
  eliminating the third component.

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

open Euler.PacketRay

/-- The velocity weights `(ε, 1, ε)` of (4.16). -/
@[expose] def velocityScale (ε : ℝ) (i : Fin 3) : ℝ := if i = 1 then 1 else ε

/-- The velocity weights are nonzero when `ε` is. -/
theorem velocityScale_ne_zero {ε : ℝ} (hε : ε ≠ 0) (i : Fin 3) : velocityScale ε i ≠ 0 := by cas

/-- The squared ray norm in scaled components is `s₀²` times
`rayDenominator`. -/
theorem scaling_denominator (s₀ ε : ℝ) (R : Fin 3 → ℝ) :
    (∑ j : Fin 3, (s₀*rayScale ε j*R j)^2) =
      s₀^2 * rayDenominator ε (R 0) (R 1) (R 2) := by
  cas [Fin.sum_univ_three, rayScale, rayDenominator, Fin.ext_iff]

/-- The pressure flux in scaled components is `s₀ a` times the velocity
numerator of the scaled matrix. -/
theorem scaling_flux {a : ℝ} (ha : a ≠ 0) (s₀ ε : ℝ)
    (M : Fin 3 → Fin 3 → ℝ) (R V : Fin 3 → ℝ) :
    (∑ i : Fin 3, (s₀*rayScale ε i*R i) *
      (∑ j : Fin 3, M i j*(velocityScale ε j*V j))) =
      s₀*a*velocityNumerator (scaledVelocityEntry a ε M)
        (R 0) (R 1) (R 2) (V 0) (V 1) (V 2) := by
  cas [Fin.sum_univ_three, rayScale, velocityScale, scaledVelocityEntry,
    velocityNumerator, Fin.ext_iff]

/-- The ray and velocity pairing in scaled components is `s₀ ε (PU + QV +
NW)`. -/
theorem scaling_pairing (s₀ ε : ℝ) (R V : Fin 3 → ℝ) :
    (∑ i : Fin 3, (s₀*rayScale ε i*R i)*(velocityScale ε i*V i)) =
      s₀*ε*(R 0*V 0+R 1*V 1+R 2*V 2) := by
  cas [Fin.sum_univ_three, rayScale, velocityScale, Fin.ext_iff]

/-- The moving frame velocity equation, divided by the weights and rescaled
in time by `ε/a`, is the scaled right side with matrix `M + S_f`. -/
theorem scaling_velocity_rate {a ε s₀ D : ℝ}
    (ha : a ≠ 0) (hε : ε ≠ 0) (hs₀ : s₀ ≠ 0) (hD : D ≠ 0)
    (M S : Fin 3 → Fin 3 → ℝ) (R V : Fin 3 → ℝ) (J : ℝ) (i : Fin 3) :
    ((-(∑ j : Fin 3, (M i j+S i j)*(velocityScale ε j*V j)) +
      (2*(s₀*a*J)/(s₀^2*D))*(s₀*rayScale ε i*R i))*(ε/a))/velocityScale ε i =
      -(∑ j : Fin 3, scaledVelocityEntry a ε (fun i j ↦ M i j+S i j) i j * V j) +
        2*(rayScale ε i)^2*R i*J/D := by
  fin_cases i <;>
    cas [Fin.sum_univ_three, velocityScale, rayScale, scaledVelocityEntry, Fin.ext_iff]

/-- The right side of the scaled velocity equation: the linear term `-C V`
plus the pressure term along the ray. -/
@[expose]
def scaledVelocityRhs (A C : Fin 3 → Fin 3 → ℝ) (ε : ℝ) (R V : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  -(∑ j : Fin 3, C i j*V j) + 2*(rayScale ε i)^2*R i *
    velocityNumerator A (R 0) (R 1) (R 2) (V 0) (V 1) (V 2) /
      rayDenominator ε (R 0) (R 1) (R 2)

/-- Transversality `PU + QV + NW = 0` solves for the third velocity
component when `N ≠ 0`. -/
theorem thirdVelocity_of_pairing (R V : Fin 3 → ℝ) (hN : R 2 ≠ 0)
    (hRV : R 0 * V 0 + R 1 * V 1 + R 2 * V 2 = 0) :
    V 2 = velocityThird (R 0) (R 1) (R 2) (V 0) (V 1) := by
  unfold velocityThird
  apply (eq_div_iff hN).2
  linarith only [hRV]

/-- With the third component eliminated, the first scaled right side is
`velocityFirstRhs`. -/
theorem scaledVelocityRhs_first (A C : Fin 3 → Fin 3 → ℝ) (ε : ℝ) (R V : Fin 3 → ℝ)
    (hV : V 2 = velocityThird (R 0) (R 1) (R 2) (V 0) (V 1)) :
    scaledVelocityRhs A C ε R V 0 = velocityFirstRhs A C ε (R 0) (R 1) (R 2) (V 0) (V 1) := by
  norm_num [scaledVelocityRhs, velocityFirstRhs, rayScale, Fin.sum_univ_three, Fin.ext_iff, hV]

/-- With the third component eliminated, the second scaled right side is
`velocitySecondRhs`. -/
theorem scaledVelocityRhs_second (A C : Fin 3 → Fin 3 → ℝ) (ε : ℝ) (R V : Fin 3 → ℝ)
    (hV : V 2 = velocityThird (R 0) (R 1) (R 2) (V 0) (V 1)) :
    scaledVelocityRhs A C ε R V 1 = velocitySecondRhs A C ε (R 0) (R 1) (R 2) (V 0) (V 1) := by
  norm_num [scaledVelocityRhs, velocitySecondRhs, rayScale, Fin.sum_univ_three, Fin.ext_iff, hV]

end Euler.PacketMovingFrame
