/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Calculus.ClosedIntervalDerivativeExtension
import Euler.Original.Amplification.Frame.CoefficientControl
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Euler.Original.Amplification.Frame.Moving.Coefficients
public import Euler.Original.Amplification.Frame.Scaled.Ray

/-!
# Scaled coefficient errors from physical derivative bounds

The rotating-frame argument of §4.3 compares the exact ray and velocity equations with the ideal
systems (4.17) and (4.20) and needs every scaled coefficient to differ from its ideal value by at
most a multiple of `e∗` of (4.5). `normalized_motion_errors_within` gives the motion estimates for
the normalized frame on a closed time interval, using one-sided derivatives only.
`physical_matrix_errors` derives the three coefficient-error bounds from bounds on the older
gradient `B`, its time derivative, and the error `E`, with the rotation of the normalized frame
absorbed in a fixed numerical loss.

## Main definitions

* `rescaledFrame`: the matrix of `B` in the normalized frame at the scaled time `τ`.
* `rescaledShear`: the primary shear `c·|m|·|v|` at the scaled time `τ`.

## Main results

* `normalized_motion_errors_within`: the motion estimates of the normalized frame on `[0, Θ]`.
* `physical_motion_errors`: the same estimates for the rescaled frame matrices and the primary
  shear, from physical bounds.
* `physical_matrix_errors`: the three scaled coefficient-error bounds.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 and 3.2.
-/

public section

section

/-! Normalized coefficient motion from one-sided time derivatives. -/

noncomputable section


namespace Euler.PacketMovingFrame

open Set Euler.PacketCoefficientControl Euler.ClosedIntervalDerivativeExtension

/-- The motion estimates for the normalized frame hold on the closed interval `[0, Θ]` from
one-sided derivatives, without extending the coefficient paths beyond it. -/
private theorem normalized_motion_errors_within
    {a ε Θ G d β : ℝ} {B E : ℝ → Fin 3 → Fin 3 → ℝ}
    {h h₁ b₁ k₁ : ℝ → ℝ}
    (ha : 1 / 2 ≤ a) (hε : 0 < ε) (hΘ : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hsmall : 16 * (ε * Θ * G ^ 2 + d) ≤ 1)
    (hB : ∀ t ∈ Icc 0 Θ, ∀ i j, |B t i j| ≤ G)
    (hE : ∀ t ∈ Icc 0 Θ, ∀ i j, |E t i j| ≤ d)
    (hb : ∀ t ∈ Icc 0 Θ, HasDerivWithinAt (fun s ↦ B s 0 1) (b₁ t) (Icc 0 Θ) t)
    (hk : ∀ t ∈ Icc 0 Θ, HasDerivWithinAt (fun s ↦ B s 2 1) (k₁ t) (Icc 0 Θ) t)
    (hbBound : ∀ t ∈ Icc 0 Θ, |b₁ t| ≤ 2 * ε * G ^ 2)
    (hkBound : ∀ t ∈ Icc 0 Θ, |k₁ t| ≤ 2 * ε * G ^ 2)
    (hShear : ∀ t ∈ Icc 0 Θ, HasDerivWithinAt h (h₁ t) (Icc 0 Θ) t)
    (hShearBound : ∀ t ∈ Icc 0 Θ, |h₁ t| ≤ (4 * ε * G) * |h t|)
    (hb0 : B 0 0 1 = a) (hk0 : B 0 2 1 = a * β) (hh0 : h 0 = a / ε ^ 2) :
    let e := 16 * (ε * Θ * G ^ 2 + d)
    ε ≤ e ∧ ∀ t ∈ Icc 0 Θ,
      (∀ i j, |ε * B t i j / a| ≤ e) ∧
      (∀ i j, |E t i j / a| ≤ e) ∧
      |ε ^ 2 * h t / a - 1| ≤ e ∧
      |B t 0 1 / a - 1| ≤ e ∧ |B t 2 1 / a - β| ≤ e := by
  have hΘ0 : 0 < Θ := by linarith
  have h0 : (0:ℝ) ∈ Icc 0 Θ := ⟨le_rfl, hΘ0.le⟩
  obtain ⟨b', hbeq, hbd⟩ := exists_extension hΘ0 hb
  obtain ⟨k', hkeq, hkd⟩ := exists_extension hΘ0 hk
  obtain ⟨h', hheq, hhd⟩ := exists_extension hΘ0 hShear
  let B' : ℝ → Fin 3 → Fin 3 → ℝ := fun t i j ↦
    if i = 0 ∧ j = 1 then b' t else if i = 2 ∧ j = 1 then k' t else B t i j
  have hBeq : ∀ t ∈ Icc 0 Θ, ∀ i j, B' t i j = B t i j := by
    intro t ht i j
    dsimp [B']
    split_ifs with hb hk
    · rcases hb with ⟨rfl, rfl⟩
      exact hbeq ht
    · rcases hk with ⟨rfl, rfl⟩
      exact hkeq ht
    · rfl
  have hB' : ∀ t ∈ Icc 0 Θ, ∀ i j, |B' t i j| ≤ G := by
    intro t ht i j
    rw [hBeq t ht]
    exact hB t ht i j
  have hb' : ∀ t ∈ Icc 0 Θ, HasDerivAt (fun s ↦ B' s 0 1) (b₁ t) t := by
    intro t ht
    simpa [B'] using hbd t ht
  have hk' : ∀ t ∈ Icc 0 Θ, HasDerivAt (fun s ↦ B' s 2 1) (k₁ t) t := by
    intro t ht
    simpa [B'] using hkd t ht
  have hh' : ∀ t ∈ Icc 0 Θ, |h₁ t| ≤ (4*ε*G)*|h' t| := by
    intro t ht
    rw [hheq ht]
    exact hShearBound t ht
  have hb0' : B' 0 0 1 = a := (hBeq 0 h0 0 1).trans hb0
  have hk0' : B' 0 2 1 = a*β := (hBeq 0 h0 2 1).trans hk0
  have hh0' : h' 0 = a/ε^2 := (hheq h0).trans hh0
  have herr := normalized_motion_errors ha hε hΘ hG hd hsmall hB' hE hb' hk'
    hbBound hkBound hhd hh' hb0' hk0' hh0'
  refine ⟨herr.1, ?_⟩
  intro t ht
  simpa only [hBeq t ht, hheq ht] using herr.2 t ht

end Euler.PacketMovingFrame

end

end

section

/-!
Physical operator bounds and the homogeneous primary imply the small scaled matrix errors
used in the ray and velocity propagation. The fixed numerical loss absorbs rotation of the
normalized frame.
-/

noncomputable section


namespace Euler.PacketMovingFrame

open Set Euler.PacketNormalizedPrimary Euler.PacketRay Euler.PacketCoefficientControl
  InnerProductSpace ContinuousLinearMap

/-- The matrix of `B` in the normalized frame `(m/|m|, v/|v|, ·)` at the physical time
`t₀+(ε/a)τ`. -/
@[expose] def rescaledFrame (B : ℝ → ℝ^3 →L[ℝ] ℝ^3) (m v : ℝ → ℝ^3)
    (t₀ a ε τ : ℝ) : Fin 3 → Fin 3 → ℝ :=
  frameMatrix (B (physicalTime t₀ a ε τ))
    (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ)))

/-- The primary shear `c·|m|·|v|` at the physical time `t₀+(ε/a)τ`. -/
@[expose] def rescaledShear (c : ℝ) (m v : ℝ → ℝ^3) (t₀ a ε τ : ℝ) : ℝ :=
  primaryShear c m v (physicalTime t₀ a ε τ)

/-- Physical bounds on `B` and its derivative and on the error `E`, with the ray and velocity
equations, give the normalized motion errors of the rescaled frame matrices of `B` and `E` and of
the primary shear on `[0, Θ]`. -/
theorem physical_motion_errors
    {B B₁ E : ℝ → ℝ^3 →L[ℝ] ℝ^3} {m v : ℝ → ℝ^3}
    {c t₀ a ε Θ G d β : ℝ} {S : Set ℝ}
    (ha : 1 / 2 ≤ a) (hε : 0 < ε) (hΘ : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hsmall : 16 * (ε * Θ * (4 * G) ^ 2 + d) ≤ 1)
    (hmap : MapsTo (physicalTime t₀ a ε) (Icc 0 Θ) S)
    (hBd : ∀ t ∈ S, HasDerivWithinAt B (B₁ t) S t)
    (hmd : ∀ t ∈ S, HasDerivWithinAt m (-(B t).adjoint (m t)) S t)
    (hvd : ∀ t ∈ S, HasDerivWithinAt v (-(B t) (v t) +
      (2 * ⟪m t, (B t) (v t)⟫_ℝ / ‖m t‖ ^ 2) • m t) S t)
    (hm0 : ∀ t ∈ S, m t ≠ 0) (hv0 : ∀ t ∈ S, v t ≠ 0)
    (hmv : ∀ t ∈ S, ⟪m t, v t⟫_ℝ = 0)
    (hB : ∀ t ∈ S, ‖B t‖ ≤ G) (hB₁ : ∀ t ∈ S, ‖B₁ t‖ ≤ G ^ 2)
    (hE : ∀ t ∈ S, ‖E t‖ ≤ d)
    (hb0 : rescaledFrame B m v t₀ a ε 0 0 1 = a)
    (hk0 : rescaledFrame B m v t₀ a ε 0 2 1 = a * β)
    (hh0 : rescaledShear c m v t₀ a ε 0 = a / ε ^ 2) :
    let e := 16*(ε*Θ*(4*G)^2+d)
    ε ≤ e ∧ ∀ τ ∈ Icc 0 Θ,
      (∀ i j, |ε * rescaledFrame B m v t₀ a ε τ i j / a| ≤ e) ∧
      (∀ i j, |rescaledFrame E m v t₀ a ε τ i j / a| ≤ e) ∧
      |ε ^ 2 * rescaledShear c m v t₀ a ε τ / a - 1| ≤ e ∧
      |rescaledFrame B m v t₀ a ε τ 0 1 / a - 1| ≤ e ∧
      |rescaledFrame B m v t₀ a ε τ 2 1 / a - β| ≤ e := by
  let Bf := rescaledFrame B m v t₀ a ε
  let Ef := rescaledFrame E m v t₀ a ε
  let Hf := rescaledShear c m v t₀ a ε
  let Df : ℝ → Fin 3 → Fin 3 → ℝ := fun τ i j ↦
    frameMatrixRate (B (physicalTime t₀ a ε τ)) (B₁ (physicalTime t₀ a ε τ))
      (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ))) i j*(ε/a)
  let H₁f : ℝ → ℝ := fun τ ↦ -(Bf τ 0 0+Bf τ 1 1)*Hf τ*(ε/a)
  have ha0 : 0 < a := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hscale : |ε/a| ≤ 2*ε := by
    rw [abs_div, abs_of_pos hε, abs_of_pos ha0, div_le_iff₀ ha0]
    nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr ha)]
  have hBF : ∀ τ ∈ Icc 0 Θ, ∀ i j, |Bf τ i j| ≤ 4*G := by
    intro τ hτ i j
    have ht := hmap hτ
    exact (frameMatrix_abs_le _ _ _ (unit_inner_self (hm0 _ ht))
      (unit_inner_self (hv0 _ ht)) (unit_inner_zero (hmv _ ht)) i j).trans
      ((hB _ ht).trans (by linarith))
  have hEF : ∀ τ ∈ Icc 0 Θ, ∀ i j, |Ef τ i j| ≤ d := by
    intro τ hτ i j
    have ht := hmap hτ
    exact (frameMatrix_abs_le _ _ _ (unit_inner_self (hm0 _ ht))
      (unit_inner_self (hv0 _ ht)) (unit_inner_zero (hmv _ ht)) i j).trans (hE _ ht)
  have hDF : ∀ τ ∈ Icc 0 Θ, ∀ i j,
      HasDerivWithinAt (fun s ↦ Bf s i j) (Df τ i j) (Icc 0 Θ) τ := by
    intro τ hτ i j
    have ht := hmap hτ
    exact (frameMatrix_hasDerivWithinAt (hBd _ ht) (hmd _ ht) (hvd _ ht)
      (hm0 _ ht) (hv0 _ ht) (hmv _ ht) i j).comp τ
        (physicalTime_hasDerivAt t₀ a ε τ).hasDerivWithinAt hmap
  have hDFbound : ∀ τ ∈ Icc 0 Θ, ∀ i j, |Df τ i j| ≤ 2*ε*(4*G)^2 := by
    intro τ hτ i j
    have ht := hmap hτ
    have hrate := frameMatrixRate_abs_le (B (physicalTime t₀ a ε τ))
      (B₁ (physicalTime t₀ a ε τ)) _ _ (unit_inner_self (hm0 _ ht))
      (unit_inner_self (hv0 _ ht)) (unit_inner_zero (hmv _ ht)) i j
    have hnormsq : ‖B (physicalTime t₀ a ε τ)‖^2 ≤ G^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hB _ ht) 2
    have hrate' : |frameMatrixRate (B (physicalTime t₀ a ε τ)) (B₁ (physicalTime t₀ a ε τ))
        (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ))) i j| ≤ 5*G^2 := by
      linarith only [hrate, hnormsq, hB₁ _ ht]
    dsimp [Df]
    rw [abs_mul]
    calc
      _ ≤ (5*G^2)*(2*ε) := mul_le_mul hrate' hscale (abs_nonneg _) (by positivity)
      _ ≤ 2*ε*(4*G)^2 := by nlinarith only [mul_nonneg hε.le (sq_nonneg G)]
  have hHF : ∀ τ ∈ Icc 0 Θ, HasDerivWithinAt Hf (H₁f τ) (Icc 0 Θ) τ := by
    intro τ hτ
    have ht := hmap hτ
    exact (primaryShear_hasDerivWithinAt (B (physicalTime t₀ a ε τ)) c (hmd _ ht)
      (hvd _ ht) (hmv _ ht)).comp τ
        (physicalTime_hasDerivAt t₀ a ε τ).hasDerivWithinAt hmap
  have hHFbound : ∀ τ ∈ Icc 0 Θ, |H₁f τ| ≤ (4*ε*(4*G))*|Hf τ| := by
    intro τ hτ
    have ht := hmap hτ
    have hrate := primaryShear_rate_bound (B (physicalTime t₀ a ε τ)) c m v _
      (hm0 _ ht) (hv0 _ ht) (hmv _ ht)
    have hrate' : |-(Bf τ 0 0+Bf τ 1 1)*Hf τ| ≤ 2*G*|Hf τ| := by
      exact hrate.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hB _ ht) (by norm_num)) (abs_nonneg _))
    dsimp [H₁f]
    rw [abs_mul]
    calc
      _ ≤ (2*G*|Hf τ|)*(2*ε) := mul_le_mul hrate' hscale (abs_nonneg _) (by positivity)
      _ ≤ (4*ε*(4*G))*|Hf τ| := by
        nlinarith only [mul_nonneg (mul_nonneg hε.le hG0) (abs_nonneg (Hf τ))]
  exact normalized_motion_errors_within ha hε hΘ (show 1 ≤ 4*G by linarith)
    hd hsmall hBF hEF (fun τ hτ ↦ hDF τ hτ 0 1) (fun τ hτ ↦ hDF τ hτ 2 1)
    (fun τ hτ ↦ hDFbound τ hτ 0 1) (fun τ hτ ↦ hDFbound τ hτ 2 1)
    hHF hHFbound hb0 hk0 hh0

/-- Physical bounds on `B`, its derivative and the error `E`, with the ray and velocity equations,
imply the three scaled coefficient-error bounds used in the ray and velocity propagation. -/
theorem physical_matrix_errors
    {B B₁ M E : ℝ → ℝ^3 →L[ℝ] ℝ^3} {m v : ℝ → ℝ^3}
    {c t₀ a ε Θ G d β : ℝ} {S : Set ℝ}
    (ha : 1 / 2 ≤ a) (hε : 0 < ε) (hΘ : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hsmall : 16 * (ε * Θ * (4 * G) ^ 2 + d) ≤ 1)
    (hmap : MapsTo (physicalTime t₀ a ε) (Icc 0 Θ) S)
    (hBd : ∀ t ∈ S, HasDerivWithinAt B (B₁ t) S t)
    (hmd : ∀ t ∈ S, HasDerivWithinAt m (-(B t).adjoint (m t)) S t)
    (hvd : ∀ t ∈ S, HasDerivWithinAt v (-(B t) (v t) +
      (2 * ⟪m t, (B t) (v t)⟫_ℝ / ‖m t‖ ^ 2) • m t) S t)
    (hm0 : ∀ t ∈ S, m t ≠ 0) (hv0 : ∀ t ∈ S, v t ≠ 0)
    (hmv : ∀ t ∈ S, ⟪m t, v t⟫_ℝ = 0)
    (hB : ∀ t ∈ S, ‖B t‖ ≤ G) (hB₁ : ∀ t ∈ S, ‖B₁ t‖ ≤ G ^ 2)
    (hE : ∀ t ∈ S, ‖E t‖ ≤ d)
    (hparent : ∀ t ∈ S, M t = B t +
      primaryShear c m v t • rankOne ℝ (unit (v t)) (unit (m t)) + E t)
    (hb0 : rescaledFrame B m v t₀ a ε 0 0 1 = a)
    (hk0 : rescaledFrame B m v t₀ a ε 0 2 1 = a * β)
    (hh0 : rescaledShear c m v t₀ a ε 0 = a / ε ^ 2) :
    let e := 16*(ε*Θ*(4*G)^2+d)
    ε ≤ e ∧ ∀ τ ∈ Icc 0 Θ,
      (∀ i j, |scaledRayEntry a ε (rescaledFrame M m v t₀ a ε τ)
        (frameSkew (rescaledFrame B m v t₀ a ε τ)) i j-idealRayEntry β i j| ≤ 4*e) ∧
      (∀ i j, |scaledVelocityEntry a ε (rescaledFrame M m v t₀ a ε τ) i j-
        idealVelocityEntry β i j| ≤ 3*e) ∧
      (∀ j, |scaledVelocityEntry a ε (fun i j ↦ rescaledFrame M m v t₀ a ε τ i j+
          frameSkew (rescaledFrame B m v t₀ a ε τ) i j) 0 j-idealUnprojectedEntry 0 j| ≤ 5*e ∧
        |scaledVelocityEntry a ε (fun i j ↦ rescaledFrame M m v t₀ a ε τ i j+
          frameSkew (rescaledFrame B m v t₀ a ε τ) i j) 1 j-idealUnprojectedEntry 1 j| ≤ 5*e) := by
  let Bf := rescaledFrame B m v t₀ a ε
  let Ef := rescaledFrame E m v t₀ a ε
  let Hf := rescaledShear c m v t₀ a ε
  have ha0 : 0 < a := by linarith
  have herr := physical_motion_errors ha hε hΘ hG hd hsmall hmap hBd hmd hvd hm0 hv0 hmv hB hB₁ hE
    hb0 hk0 hh0
  refine ⟨herr.1, ?_⟩
  intro τ hτ
  have ht := hmap hτ
  have hparent' : rescaledFrame M m v t₀ a ε τ = parentEntry (Bf τ) (Ef τ) (Hf τ) := by
    dsimp [rescaledFrame, Bf, Ef, Hf, rescaledShear]
    rw [hparent _ ht]
    exact frameMatrix_parent _ _ _ _ _ (unit_inner_self (hm0 _ ht))
      (unit_inner_self (hv0 _ ht)) (unit_inner_zero (hmv _ ht))
  rw [hparent']
  exact raw_frame_matrix_errors (ne_of_gt ha0) hε herr.1
    hsmall (herr.2 τ hτ).1 (herr.2 τ hτ).2.1 (herr.2 τ hτ).2.2.1
      (herr.2 τ hτ).2.2.2.1 (herr.2 τ hτ).2.2.2.2

end Euler.PacketMovingFrame

end

end
