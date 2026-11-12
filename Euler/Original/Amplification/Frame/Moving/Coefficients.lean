/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Mul
import PDE.Analysis.InnerProductSpace.Calculus.Norm

public import Euler.Original.Amplification.Frame.Moving.Frame

/-!
# Frame coefficients of the parent gradient

In the orthonormal frame `(p, q, n)` built from the ray and the velocity,
the parent gradient `B + h q pᵀ + E` of (4.3) puts the shear `h` in the
single `(q, p)` entry (`frameMatrix_parent`). Every frame entry is at most
`‖B‖` in absolute value (`frameMatrix_abs_le`). The normalized ray and
velocity rates each have norm at most `‖B‖` (`rayRate_norm_le`,
`velocityRate_norm_le`), and the third frame vector moves at most twice as
fast. The time derivative of a frame entry is therefore at most
`‖Ḃ‖ + 4‖B‖²`. The primary shear `h = c|m||v|` obeys the logarithmic law
`ḣ = -(B_pp + B_qq) h`, which is where the rescaled shear of §4.3 comes
from.

## Main definitions

* `frameMatrixRate`: the time derivative of a frame matrix entry.
* `primaryShear`: the primary shear amplitude `c‖m‖‖v‖`.

## Main results

* `frameMatrix_parent`: the shear is the `(q, p)` entry of the parent gradient.
* `frameRate_norm_le`: the frame vectors move at rate at most `2‖B‖`.
* `frameMatrix_hasDerivWithinAt`: the frame entries have derivative `frameMatrixRate`.
* `frameMatrixRate_abs_le`: the frame entries move at rate at most `‖Ḃ‖ + 4‖B‖²`.
* `primaryShear_hasDerivWithinAt`: the logarithmic shear law `ḣ = -(B_pp + B_qq) h`.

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

open Set Euler.PacketNormalizedPrimary Euler.PacketCrossProduct
  Euler.PacketRay InnerProductSpace ContinuousLinearMap

/-- For unit vectors, `|⟪p, B q⟫| ≤ ‖B‖`. -/
private theorem abs_inner_map_le (B : ℝ^3 →L[ℝ] ℝ^3) {p q : ℝ^3}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : |⟪p, B q⟫_ℝ| ≤ ‖B‖ := by
  have h := (abs_real_inner_le_norm p (B q)).trans
    (mul_le_mul_of_nonneg_left (B.le_opNorm q) (norm_nonneg p))
  simpa only [hp, hq, mul_one, one_mul] using h

/-- Every entry of the frame matrix of `B` is at most `‖B‖`. -/
theorem frameMatrix_abs_le (B : ℝ^3 →L[ℝ] ℝ^3) (p q : ℝ^3)
    (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (hpq : ⟪p, q⟫_ℝ = 0)
    (i j : Fin 3) : |frameMatrix B p q i j| ≤ ‖B‖ :=
  abs_inner_map_le B ((frame_orthonormal p q hp hq hpq).norm_eq_one i)
    ((frame_orthonormal p q hp hq hpq).norm_eq_one j)

/-- The shear is the `(q,p)` entry of the parent gradient in the orthonormal frame. -/
theorem frameMatrix_parent (B E : ℝ^3 →L[ℝ] ℝ^3) (h : ℝ) (p q : ℝ^3)
    (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (hpq : ⟪p, q⟫_ℝ = 0) :
    frameMatrix (B + h • rankOne ℝ q p + E) p q =
      parentEntry (frameMatrix B p q) (frameMatrix E p q) h := by
  have horth := orthonormal_iff_ite.mp (frame_orthonormal p q hp hq hpq)
  have hi (i : Fin 3) : ⟪frame p q i, q⟫_ℝ = if i = 1 then 1 else 0 := by
    simpa only [frame, Matrix.cons_val_one, Matrix.cons_val_zero] using horth i 1
  have hj (j : Fin 3) : ⟪p, frame p q j⟫_ℝ = if 0 = j then 1 else 0 := by
    simpa only [frame, Matrix.cons_val_zero] using horth 0 j
  funext i j
  simp only [frameMatrix, add_apply, smul_apply, rankOne_apply, inner_add_right,
    real_inner_smul_right, hi, hj, parentEntry]
  fin_cases i <;> fin_cases j <;> norm_num
  ring

/-- The rate of the normalized ray is the projection of `-Bᵀp` orthogonal to
`p`, so its norm is at most `‖B‖`. -/
private theorem rayRate_norm_le (B : ℝ^3 →L[ℝ] ℝ^3) {p : ℝ^3} (hp : ‖p‖ = 1) :
    ‖rayRate B p‖ ≤ ‖B‖ := by
  have hB : ‖B.adjoint p‖ ≤ ‖B‖ := by
    simpa only [hp, mul_one, LinearIsometryEquiv.norm_map] using B.adjoint.le_opNorm p
  have hpp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hc : ⟪p, B.adjoint p⟫_ℝ = ⟪p, B p⟫_ℝ := by
    rw [adjoint_inner_right]
    exact real_inner_comm _ _
  have hsq : ‖rayRate B p‖^2 = ‖B.adjoint p‖^2 - ⟪p, B p⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    unfold rayRate
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right, hpp, real_inner_comm p (B.adjoint p), hc]
    ring
  have h2 : ‖rayRate B p‖^2 ≤ ‖B‖^2 := by
    rw [hsq]
    nlinarith only [sq_nonneg ⟪p, B p⟫_ℝ, pow_le_pow_left₀ (norm_nonneg _) hB 2]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- For orthonormal `p, q`, the rate of the normalized velocity has squared
norm `‖Bq‖² - ⟪q,Bq⟫²`, so its norm is at most `‖B‖`. -/
private theorem velocityRate_norm_le (B : ℝ^3 →L[ℝ] ℝ^3) {p q : ℝ^3}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫_ℝ = 0) : ‖velocityRate B p q‖ ≤ ‖B‖ := by
  have hB : ‖B q‖ ≤ ‖B‖ := B.unit_le_opNorm q hq.le
  have hpp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hqq : ⟪q, q⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have hqp : ⟪q, p⟫_ℝ = 0 := (real_inner_comm _ _).trans hpq
  have hsq : ‖velocityRate B p q‖^2 = ‖B q‖^2 - ⟪q, B q⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    unfold velocityRate
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right, hpp, hqq, hpq, hqp,
      real_inner_comm p (B q), real_inner_comm q (B q)]
    ring
  have h2 : ‖velocityRate B p q‖^2 ≤ ‖B‖^2 := by
    rw [hsq]
    nlinarith only [sq_nonneg ⟪q, B q⟫_ℝ, pow_le_pow_left₀ (norm_nonneg _) hB 2]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- Every vector of an orthonormal moving frame moves at rate at most
`2‖B‖`; the first two at most `‖B‖`. -/
private theorem frameRate_norm_le (B : ℝ^3 →L[ℝ] ℝ^3) (p q : ℝ^3)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫_ℝ = 0) (i : Fin 3) :
    ‖frameRate B p q i‖ ≤ 2*‖B‖ := by
  have hr := rayRate_norm_le B hp
  have hv := velocityRate_norm_le B hp hq hpq
  fin_cases i
  · change ‖rayRate B p‖ ≤ 2*‖B‖
    linarith only [hr, norm_nonneg B]
  · change ‖velocityRate B p q‖ ≤ 2*‖B‖
    linarith only [hv, norm_nonneg B]
  · change ‖cross (rayRate B p) q+cross p (velocityRate B p q)‖ ≤ 2*‖B‖
    have h := norm_add_le_of_le
      (cross_norm_le (rayRate B p) q) (cross_norm_le p (velocityRate B p q))
    simp only [hp, hq, mul_one, one_mul] at h
    linarith only [h, hr, hv]

/-- The time derivative of a frame matrix entry: frame motion on both sides
plus the entry of `Ḃ`. -/
def frameMatrixRate (B B₁ : ℝ^3 →L[ℝ] ℝ^3) (p q : ℝ^3) (i j : Fin 3) : ℝ :=
  ⟪frameRate B p q i, B (frame p q j)⟫_ℝ +
    ⟪frame p q i, B₁ (frame p q j)+B (frameRate B p q j)⟫_ℝ

/-- Along the ray and velocity equations, the frame matrix entries have
derivative `frameMatrixRate`. -/
theorem frameMatrix_hasDerivWithinAt {B : ℝ → ℝ^3 →L[ℝ] ℝ^3}
    {B₁ : ℝ^3 →L[ℝ] ℝ^3} {m v : ℝ → ℝ^3} {t : ℝ} {S : Set ℝ}
    (hB : HasDerivWithinAt B B₁ S t)
    (hm : HasDerivWithinAt m (-(B t).adjoint (m t)) S t)
    (hv : HasDerivWithinAt v (-(B t) (v t) +
      (2 * ⟪m t, (B t) (v t)⟫_ℝ / ‖m t‖ ^ 2) • m t) S t)
    (hm0 : m t ≠ 0) (hv0 : v t ≠ 0) (hmv : ⟪m t, v t⟫_ℝ = 0) (i j : Fin 3) :
    HasDerivWithinAt (fun s ↦ frameMatrix (B s) (unit (m s)) (unit (v s)) i j)
      (frameMatrixRate (B t) B₁ (unit (m t)) (unit (v t)) i j) S t := by
  have hi := normalizedFrame_hasDerivWithinAt (B t) hm hv hm0 hv0 hmv i
  have hj := normalizedFrame_hasDerivWithinAt (B t) hm hv hm0 hv0 hmv j
  exact (hi.inner ℝ (hB.clm_apply hj)).congr_deriv (add_comm _ _)

/-- The frame entries move at rate at most `‖Ḃ‖ + 4‖B‖²`. -/
theorem frameMatrixRate_abs_le (B B₁ : ℝ^3 →L[ℝ] ℝ^3) (p q : ℝ^3)
    (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (hpq : ⟪p, q⟫_ℝ = 0)
    (i j : Fin 3) : |frameMatrixRate B B₁ p q i j| ≤ ‖B₁‖+4*‖B‖^2 := by
  have hn := (frame_orthonormal p q hp hq hpq).norm_eq_one
  have hp' : ‖p‖ = 1 := by simpa only [frame, Matrix.cons_val_zero] using hn 0
  have hq' : ‖q‖ = 1 := by
    simpa only [frame, Matrix.cons_val_one, Matrix.cons_val_zero] using hn 1
  have hr := frameRate_norm_le B p q hp' hq' hpq i
  have hs := frameRate_norm_le B p q hp' hq' hpq j
  have hBj : ‖B (frame p q j)‖ ≤ ‖B‖ := B.unit_le_opNorm _ (hn j).le
  have hB₁j : ‖B₁ (frame p q j)‖ ≤ ‖B₁‖ := B₁.unit_le_opNorm _ (hn j).le
  have hBr := B.le_opNorm (frameRate B p q j)
  have h1 := (abs_real_inner_le_norm (frameRate B p q i) (B (frame p q j))).trans
    (mul_le_mul hr hBj (norm_nonneg _) (by positivity : 0 ≤ 2*‖B‖))
  have h2 := abs_real_inner_le_norm (frame p q i) (B₁ (frame p q j)+B (frameRate B p q j))
  rw [hn i, one_mul] at h2
  have h3 := norm_add_le (B₁ (frame p q j)) (B (frameRate B p q j))
  have h4 := mul_le_mul_of_nonneg_left hs (norm_nonneg B)
  have h5 := abs_add_le ⟪frameRate B p q i, B (frame p q j)⟫_ℝ
    ⟪frame p q i, B₁ (frame p q j)+B (frameRate B p q j)⟫_ℝ
  unfold frameMatrixRate
  nlinarith only [h1, h2, h3, h4, h5, hB₁j, hBr]

/-- The primary shear amplitude `c‖m‖‖v‖`. -/
@[expose] def primaryShear (c : ℝ) (m v : ℝ → ℝ^3) (t : ℝ) : ℝ := c*(‖m t‖*‖v t‖)

/-- The logarithmic shear law `ḣ = -(B_pp + B_qq) h` for the amplitude
`h = c‖m‖‖v‖`, when `m` and `v` solve the ray and velocity equations. -/
theorem primaryShear_hasDerivWithinAt (B : ℝ^3 →L[ℝ] ℝ^3) (c : ℝ)
    {m v : ℝ → ℝ^3} {t : ℝ} {S : Set ℝ}
    (hm : HasDerivWithinAt m (-B.adjoint (m t)) S t)
    (hv : HasDerivWithinAt v (-B (v t) + (2 * ⟪m t, B (v t)⟫_ℝ / ‖m t‖ ^ 2) • m t) S t)
    (hmv : ⟪m t, v t⟫_ℝ = 0) :
    HasDerivWithinAt (primaryShear c m v)
      (-(frameMatrix B (unit (m t)) (unit (v t)) 0 0+
        frameMatrix B (unit (m t)) (unit (v t)) 1 1)*primaryShear c m v t) S t := by
  -- A vector vanishing at `t` with zero derivative there has a norm with zero derivative.
  have hzero : ∀ {w : ℝ → ℝ^3}, HasDerivWithinAt w 0 S t → w t = 0 →
      HasDerivWithinAt (fun s ↦ ‖w s‖) 0 S t := by
    intro w hw hwt
    rw [hasDerivWithinAt_iff_isLittleO] at hw ⊢
    simpa [hwt] using hw.norm_left
  -- If `m t = 0` or `v t = 0`, the shear vanishes at `t` together with its derivative.
  by_cases hm0 : m t = 0
  · have hmn := hzero (by simpa [hm0] using hm) hm0
    obtain ⟨D, hD⟩ : ∃ D, HasDerivWithinAt (fun s ↦ ‖v s‖) D S t := by
      by_cases hv0 : v t = 0
      · exact ⟨0, hzero (by simpa [hv0] using hv) hv0⟩
      · exact ⟨_, PDE.Analysis.hasDerivWithinAt_norm_of_ne_zero hv hv0⟩
    convert! (hmn.mul hD).const_mul c using 1
    simp [primaryShear, hm0]
  by_cases hv0 : v t = 0
  · have hvn := hzero (by simpa [hv0] using hv) hv0
    convert! ((PDE.Analysis.hasDerivWithinAt_norm_of_ne_zero hm hm0).mul hvn).const_mul c using 1
    simp [primaryShear, hv0]
  have hmnorm := norm_ne_zero_iff.mpr hm0
  have hvnorm := norm_ne_zero_iff.mpr hv0
  have hmn : HasDerivWithinAt (fun s ↦ ‖m s‖)
      (-⟪unit (m t), B (unit (m t))⟫_ℝ*‖m t‖) S t := by
    apply (PDE.Analysis.hasDerivWithinAt_norm_of_ne_zero hm hm0).congr_deriv
    simp only [unit, inner_neg_right, adjoint_inner_right,
      real_inner_comm (B (m t)) (m t), map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp
  have hvn : HasDerivWithinAt (fun s ↦ ‖v s‖)
      (-⟪unit (v t), B (unit (v t))⟫_ℝ*‖v t‖) S t := by
    have hvm : ⟪v t, m t⟫_ℝ = 0 := (real_inner_comm _ _).trans hmv
    apply (PDE.Analysis.hasDerivWithinAt_norm_of_ne_zero hv hv0).congr_deriv
    simp only [unit, inner_add_right, inner_neg_right, real_inner_smul_right, hvm,
      mul_zero, add_zero, map_smul, real_inner_smul_left]
    field_simp
  convert! (hmn.mul hvn).const_mul c using 1
  dsimp [primaryShear, frameMatrix, frame]
  ring

/-- The logarithmic shear rate is at most `2‖B‖` times the shear. -/
theorem primaryShear_rate_bound (B : ℝ^3 →L[ℝ] ℝ^3) (c : ℝ)
    (m v : ℝ → ℝ^3) (t : ℝ) (hm0 : m t ≠ 0) (hv0 : v t ≠ 0)
    (hmv : ⟪m t, v t⟫_ℝ = 0) :
    |-(frameMatrix B (unit (m t)) (unit (v t)) 0 0+
      frameMatrix B (unit (m t)) (unit (v t)) 1 1)*primaryShear c m v t| ≤
        2*‖B‖*|primaryShear c m v t| := by
  have hp := unit_inner_self hm0
  have hq := unit_inner_self hv0
  have hpq := unit_inner_zero hmv
  have h0 := frameMatrix_abs_le B _ _ hp hq hpq 0 0
  have h1 := frameMatrix_abs_le B _ _ hp hq hpq 1 1
  rw [abs_mul, abs_neg]
  have hsum : |frameMatrix B (unit (m t)) (unit (v t)) 0 0+
      frameMatrix B (unit (m t)) (unit (v t)) 1 1| ≤ 2*‖B‖ := by grind
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

end Euler.PacketMovingFrame
