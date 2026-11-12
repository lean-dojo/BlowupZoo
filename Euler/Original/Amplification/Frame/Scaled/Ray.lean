/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Mul
import CAS.ExactTactic

public import Euler.Original.Amplification.Frame.Moving.Ray

/-!
# The ray in scaled time and coordinates

The ray `r` of the moving frame solves `ṙ = -Mᵀ r`. Following (4.16), the
scaled time is `τ` with `t = t₀ + (ε/a)τ`, and each coordinate is divided
by `s₀` times its scale, which is `ε` in the second direction
and one in the other two. The scaled ray solves a linear system whose coefficient
matrix `scaledRayEntry` is built from the frame matrices of `M` and `B`,
both for two-sided and one-sided derivatives.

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

open Set Euler.PacketNormalizedPrimary Euler.PacketRay InnerProductSpace

/-- The physical time `t₀ + (ε/a) τ` at scaled time `τ`. -/
@[expose] def physicalTime (t₀ a ε τ : ℝ) : ℝ := t₀ + (ε/a)*τ

/-- The physical time has derivative `ε/a` in the scaled time. -/
theorem physicalTime_hasDerivAt (t₀ a ε τ : ℝ) :
    HasDerivAt (physicalTime t₀ a ε) (ε/a) τ := by cas

/-- The coordinate scales of the ray are nonzero when `ε` is. -/
theorem rayScale_ne_zero {ε : ℝ} (hε : ε ≠ 0) (i : Fin 3) : rayScale ε i ≠ 0 := by
  unfold rayScale
  split_ifs
  · exact hε
  · exact one_ne_zero

/-- The algebraic identity turning the physical ray equation, divided by the
scales, into the scaled coefficient matrix. -/
private theorem scaledRayRate_algebra {a ε s₀ : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) (hs₀ : s₀ ≠ 0)
    (M S : Fin 3 → Fin 3 → ℝ) (R : Fin 3 → ℝ) (i : Fin 3) :
    ((-(∑ j : Fin 3, (M j i-S j i)*R j))*(ε/a))/(s₀*rayScale ε i) =
      ∑ j : Fin 3, scaledRayEntry a ε M S i j*(R j/(s₀*rayScale ε j)) := by
  rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold scaledRayEntry
  field_simp [ha, hs₀, rayScale_ne_zero hε i, rayScale_ne_zero hε j]

/-- The moving ray in scaled time and coordinates: component `i` divided by
`s₀` times its coordinate scale. -/
@[expose] def scaledRay (m v r : ℝ → ℝ^3) (s₀ t₀ a ε τ : ℝ) (i : Fin 3) : ℝ :=
  movingRay m v r (physicalTime t₀ a ε τ) i / (s₀*rayScale ε i)

/-- The scaled ray equation for one-sided derivatives within a time set. -/
theorem scaledRay_hasDerivWithinAt (B M : ℝ^3 →L[ℝ] ℝ^3)
    {m v r : ℝ → ℝ^3} {s₀ t₀ a ε τ : ℝ} {S U : Set ℝ}
    (ha : a ≠ 0) (hε : ε ≠ 0) (hs₀ : s₀ ≠ 0)
    (hmap : MapsTo (physicalTime t₀ a ε) U S)
    (hm : HasDerivWithinAt m (-B.adjoint (m (physicalTime t₀ a ε τ))) S (physicalTime t₀ a ε τ))
    (hv : HasDerivWithinAt v (-B (v (physicalTime t₀ a ε τ)) +
      (2 * ⟪m (physicalTime t₀ a ε τ), B (v (physicalTime t₀ a ε τ))⟫_ℝ /
        ‖m (physicalTime t₀ a ε τ)‖ ^ 2) • m (physicalTime t₀ a ε τ)) S (physicalTime t₀ a ε τ))
    (hr : HasDerivWithinAt r (-M.adjoint (r (physicalTime t₀ a ε τ))) S (physicalTime t₀ a ε τ))
    (hm0 : m (physicalTime t₀ a ε τ) ≠ 0) (hv0 : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ), v (physicalTime t₀ a ε τ)⟫_ℝ = 0) (i : Fin 3) :
    HasDerivWithinAt (fun σ ↦ scaledRay m v r s₀ t₀ a ε σ i)
      (∑ j : Fin 3, scaledRayEntry a ε
        (frameMatrix M (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ))))
        (frameSkew
          (frameMatrix B (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ)))))
        i j * scaledRay m v r s₀ t₀ a ε τ j) U τ := by
  have h := ((movingRay_hasDerivWithinAt B M hm hv hr hm0 hv0 hmv i).comp τ
    (physicalTime_hasDerivAt t₀ a ε τ).hasDerivWithinAt hmap).div_const (s₀*rayScale ε i)
  rw [scaledRayRate_algebra ha hε hs₀] at h
  simpa only [scaledRay, Function.comp_def] using h

end Euler.PacketMovingFrame
