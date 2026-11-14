/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Data.LabelData

/-!
# Label bounds at the physical scale

The label bounds of a parent are stated on normalized coordinates `x ↦ ℓ x`, the normalized labels
`y = a/ℓ` of §2.4 of the paper. Keeping the scale inside the Gevrey majorant, with radius
`scaledRadius = ℓ coefficientRadius K`, gives one factor `ℓ` for each normalized spatial
derivative. The factor `ℓ` per derivative is what the neighbouring-label estimates of the induction
consume.

## Main definitions

* `Euler.ParentPacketFrames.LabelData.scaledRadius`: the Gevrey radius `ℓ coefficientRadius K`.

## Main results

* `Euler.ParentPacketFrames.LabelData.frame_scaled_bound`, `first_scaled_bound`,
  `inverse_scaled_bound`, `strain_scaled_bound`, `curvature_scaled_bound`: the scaled bounds for
  the frame, first derivative field, inverse frame, strain and curvature of the parent. They come
  from the label bounds by precomposing with `y ↦ ℓ y`, which multiplies the Gevrey radius by `ℓ`.
* `Euler.ParentPacketFrames.LabelData.frame_norm_bound`: the frame is pointwise at most
  `frameAmplitude K`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 2.4.
-/

public section

noncomputable section

namespace Euler.OperatorGevreyCalculus

open Euler.Gevrey
open scoped ContDiff

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Precomposing with `y ↦ ℓ y` multiplies the Gevrey radius by `ℓ`. -/
private theorem scalar_precomp_bound (f : E → V) (hf : ContDiff ℝ ∞ f)
    (C R ell : ℝ) (hell : 0 ≤ ell)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * majorant R 0 n) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f (ell • y)) x‖ ≤ C*majorant (ell*R) 0 n := by
  rw [iteratedFDeriv_comp_const_smul ell (hf.of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hell n)]
  calc
    _ ≤ ell^n*(C*majorant R 0 n) := mul_le_mul_of_nonneg_left (hb n (ell • x)) (pow_nonneg hell n)
    _ = _ := by simp only [majorant,Nat.add_zero,mul_pow]; ring

end Euler.OperatorGevreyCalculus

namespace Euler.ParentPacketFrames.LabelData

open Set ContinuousLinearMap EulerLpTranslation Euler.PacketParentLabelBounds Euler.PacketCofactor
  Euler.Gevrey Euler.OperatorGevreyCalculus
open scoped ContDiff BoundedContinuousFunction

variable {G : Parent} (L : LabelData G)

/-- The Gevrey radius `ℓ coefficientRadius K` at the physical scale. -/
@[expose] def scaledRadius : ℝ := G.ell*coefficientRadius L.K

/-- The scaled radius is nonnegative. -/
theorem scaledRadius_nonneg : 0 ≤ L.scaledRadius :=
  mul_nonneg G.ell_pos.le (coefficientRadius_nonneg L.K)

/-- Scaled Gevrey bound for the gradient of a field with label bound `K`. -/
private theorem scaled_gradient_bound (A : SmoothL2Field ℝ^3) (hA : HasLabelBound L.K A)
    (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ A.field (G.ell • y)) x‖ ≤
      gradientAmplitude L.K*majorant L.scaledRadius 0 n := by
  apply scalar_precomp_bound (fderiv ℝ A.field) (A.smooth.fderiv_right (m := ∞) (by simp))
    (gradientAmplitude L.K) (coefficientRadius L.K) G.ell G.ell_pos.le
  intro j y
  have h := source_gradient_bound A.toLp A.translation_contDiff A.field A.smooth A.toLp_ae
    L.K (zero_le_one.trans L.K_one) hA (ContinuousLinearMap.id ℝ ℝ^3) norm_id_le j y
  simpa only [ContinuousLinearMap.id_apply] using h

/-- Scaled Gevrey bound for the frame, with amplitude `frameAmplitude K`. -/
theorem frame_scaled_bound (n : ℕ) (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (G.frame.field t : ℝ^3 → EndSpace) x‖ ≤
      frameAmplitude L.K*majorant L.scaledRadius 0 n := by
  have he : (G.frame.field t : ℝ^3 → EndSpace)=
      fun y ↦ ContinuousLinearMap.id ℝ ℝ^3+fderiv ℝ (L.displacement t).field (G.ell • y) :=
    funext (L.frame_match t)
  rw [he]
  apply scalar_precomp_bound
    (fun y ↦ ContinuousLinearMap.id ℝ ℝ^3+fderiv ℝ (L.displacement t).field y)
    (contDiff_const.add ((L.displacement t).smooth.fderiv_right (m := ∞) (by simp)))
    (frameAmplitude L.K) (coefficientRadius L.K) G.ell G.ell_pos.le
  intro j y
  have h := source_deformation_bound (L.displacement t).toLp (L.displacement t).translation_contDiff
    (L.displacement t).field (L.displacement t).smooth (L.displacement t).toLp_ae
    L.K (zero_le_one.trans L.K_one) (L.displacement_bound t)
    (ContinuousLinearMap.id ℝ ℝ^3) norm_id_le j y
  simpa only [ContinuousLinearMap.id_apply] using h

/-- The frame is pointwise at most `frameAmplitude K`: the order `0` case of `frame_scaled_bound`.
-/
theorem frame_norm_bound (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    ‖(G.frame.field t : ℝ^3 → EndSpace) x‖ ≤ frameAmplitude L.K := by
  have h := L.frame_scaled_bound 0 t x
  simpa only [norm_iteratedFDeriv_zero,majorant,Nat.zero_add,Nat.factorial_zero,
    Nat.cast_one,pow_zero,mul_one,one_pow] using h

/-- Scaled Gevrey bound for the first derivative field, with amplitude `gradientAmplitude K`. -/
theorem first_scaled_bound (n : ℕ) (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (G.first.field t : ℝ^3 → EndSpace) x‖ ≤
      gradientAmplitude L.K*majorant L.scaledRadius 0 n := by
  have he : (G.first.field t : ℝ^3 → EndSpace)=
      fun y ↦ fderiv ℝ (L.velocity t).field (G.ell • y) := funext (L.first_match t)
  rw [he]
  exact L.scaled_gradient_bound (L.velocity t) (L.velocity_bound t) n x

/-- Scaled Gevrey bound for the second derivative field, with amplitude `gradientAmplitude K`. -/
private theorem second_scaled_bound (n : ℕ) (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (G.second.field t : ℝ^3 → EndSpace) x‖ ≤
      gradientAmplitude L.K*majorant L.scaledRadius 0 n := by
  have he : (G.second.field t : ℝ^3 → EndSpace)=
      fun y ↦ fderiv ℝ (L.acceleration t).field (G.ell • y) := funext (L.second_match t)
  rw [he]
  exact L.scaled_gradient_bound (L.acceleration t) (L.acceleration_bound t) n x

/-- Scaled Gevrey bound for the inverse frame, with amplitude `9 frameAmplitude(K)²`. -/
theorem inverse_scaled_bound (n : ℕ) (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (G.inverse.field t : ℝ^3 → EndSpace) x‖ ≤
      (9*(frameAmplitude L.K)^2)*majorant L.scaledRadius 0 n :=
  coefficientInverse_bound G.frame G.inverse.field G.frame_det G.inverse_left
    L.scaledRadius (frameAmplitude L.K) L.scaledRadius_nonneg (frameAmplitude_nonneg L.K)
    L.frame_scaled_bound n t x

/-- Scaled Gevrey bound for the strain, with amplitude
`27 frameAmplitude(K)² gradientAmplitude(K)`. -/
theorem strain_scaled_bound (n : ℕ) (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (G.strain.field t : ℝ^3 → EndSpace) x‖ ≤
      (27*(frameAmplitude L.K)^2*gradientAmplitude L.K)*majorant L.scaledRadius 0 n :=
  coefficientStrain_bound G.frame G.first
    G.strain G.frame_det G.strain_equation L.scaledRadius
    (frameAmplitude L.K) (gradientAmplitude L.K) L.scaledRadius_nonneg
    (frameAmplitude_nonneg L.K) (gradientAmplitude_nonneg L.K)
    L.frame_scaled_bound L.first_scaled_bound n t x

/-- Scaled Gevrey bound for the curvature, with amplitude
`27 frameAmplitude(K)² gradientAmplitude(K)`. -/
theorem curvature_scaled_bound (n : ℕ) (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (G.curvature.field t : ℝ^3 → EndSpace) x‖ ≤
      (27*(frameAmplitude L.K)^2*gradientAmplitude L.K)*majorant L.scaledRadius 0 n :=
  coefficientCurvature_bound G.frame G.second
    G.curvature G.frame_det G.second_equation L.scaledRadius
    (frameAmplitude L.K) (gradientAmplitude L.K) L.scaledRadius_nonneg
    (frameAmplitude_nonneg L.K) (gradientAmplitude_nonneg L.K)
    L.frame_scaled_bound L.second_scaled_bound n t x

end Euler.ParentPacketFrames.LabelData
