/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Amplification.Frame.Moving.Frame

/-!
# The ray in the moving frame

In the normalized moving frame of the normal `m` and velocity `v`, the physical ray equation
`ṙ = -Mᵀr` becomes `Ṙ = -(M - S)ᵀ R`, where `S = frameSkew` is the skew matrix built from the frame
matrix of `B`, so the frame rotation enters only through a skew matrix.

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

open Euler.PacketNormalizedPrimary InnerProductSpace ContinuousLinearMap

/-- Parseval in an orthonormal frame built from `p` and `q`. -/
theorem frame_inner_expand (p q : ℝ^3)
    (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (hpq : ⟪p, q⟫_ℝ = 0) (x y : ℝ^3) :
    (∑ j : Fin 3, ⟪frame p q j, x⟫_ℝ * ⟪frame p q j, y⟫_ℝ) = ⟪x, y⟫_ℝ := by
  have hb := (frameBasis p q hp hq hpq).sum_inner_mul_inner x y
  simp only [frameBasis_apply] at hb
  calc
    (∑ j : Fin 3, ⟪frame p q j, x⟫_ℝ * ⟪frame p q j, y⟫_ℝ) =
        ∑ j : Fin 3, ⟪x, frame p q j⟫_ℝ * ⟪frame p q j, y⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_comm x (frame p q j)]
    _ = _ := hb

/-- The rate of a frame component of the ray equals minus the frame matrix
of `M - S` applied to the frame coordinates, with `S = frameSkew` built from
the frame matrix of `B`. -/
theorem neg_inner_add_inner_frameRate_eq_sum (B M : ℝ^3 →L[ℝ] ℝ^3) (p q x : ℝ^3)
    (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (hpq : ⟪p, q⟫_ℝ = 0) (i : Fin 3) :
    -⟪M (frame p q i), x⟫_ℝ + ⟪frameRate B p q i, x⟫_ℝ =
      -(∑ j : Fin 3, (frameMatrix M p q j i -
        Euler.PacketRay.frameSkew (frameMatrix B p q) j i) * ⟪frame p q j, x⟫_ℝ) := by
  have hsk (j : Fin 3) : Euler.PacketRay.frameSkew (frameMatrix B p q) j i =
      ⟪frame p q j, frameRate B p q i⟫_ℝ := (frameRate_skew B p q hp hq hpq j i).symm
  simp_rw [hsk, frameMatrix, sub_mul, Finset.sum_sub_distrib]
  rw [frame_inner_expand p q hp hq hpq, frame_inner_expand p q hp hq hpq]
  ring

/-- The coordinates of the ray `r t` in the normalized moving frame of `m`
and `v`. -/
@[expose] def movingRay (m v r : ℝ → ℝ^3) (t : ℝ) (i : Fin 3) : ℝ :=
  ⟪normalizedFrame m v t i, r t⟫_ℝ

/-- The frame coordinates of the ray solve `Ṙ = -(M - S)ᵀ R`, with derivatives taken within a
set. -/
theorem movingRay_hasDerivWithinAt (B M : ℝ^3 →L[ℝ] ℝ^3)
    {m v r : ℝ → ℝ^3} {t : ℝ} {S : Set ℝ}
    (hm : HasDerivWithinAt m (-B.adjoint (m t)) S t)
    (hv : HasDerivWithinAt v (-B (v t) + (2 * ⟪m t, B (v t)⟫_ℝ / ‖m t‖ ^ 2) • m t) S t)
    (hr : HasDerivWithinAt r (-M.adjoint (r t)) S t)
    (hm0 : m t ≠ 0) (hv0 : v t ≠ 0) (hmv : ⟪m t, v t⟫_ℝ = 0) (i : Fin 3) :
    HasDerivWithinAt (fun s ↦ movingRay m v r s i)
      (-(∑ j : Fin 3, (frameMatrix M (unit (m t)) (unit (v t)) j i -
        Euler.PacketRay.frameSkew (frameMatrix B (unit (m t)) (unit (v t))) j i) *
          movingRay m v r t j)) S t := by
  have h := (normalizedFrame_hasDerivWithinAt B hm hv hm0 hv0 hmv i).inner ℝ hr
  have he := neg_inner_add_inner_frameRate_eq_sum B M (unit (m t)) (unit (v t)) (r t)
    (unit_inner_self hm0) (unit_inner_self hv0) (unit_inner_zero hmv) i
  simpa only [movingRay, normalizedFrame, inner_neg_right, adjoint_inner_right, he] using h

end Euler.PacketMovingFrame
