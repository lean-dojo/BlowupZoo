/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Data.ScaledBounds

/-!
# Coefficient differences keep a factor ℓ

Between neighbouring labels the source coefficients of a parent differ by their label derivative,
and by the scaled label bounds each such derivative carries one factor `ℓ`. This is the factor
`ℓ_j` in the variation across the new packet support, in the geometric stability step of §5.5 of
the paper. The difference costs are each an amplitude times the coefficient radius, and the label
derivatives of the source normal and strain are bounded by these costs times `ℓ`.

## Main definitions

* `Euler.ParentPacketFrames.LabelData.frameDifferenceCost`, `firstDifferenceCost`,
  `normalDifferenceCost`, `strainDifferenceCost`: the difference costs of the frame, its first
  derivative, the normal and the strain.

## Main results

* `SmoothTimeField.derivative_norm_le_of_bound`: a pointwise bound on the first derivative bounds
  the sup norm of the derivative field.
* `Euler.ParentPacketFrames.LabelData.derivative_norm_le_scaled`: a first scaled label bound with
  amplitude `A` bounds the derivative field by `A` times the coefficient radius times `ℓ`.
* `Euler.ParentPacketFrames.LabelData.source_normal_derivative_norm`,
  `Euler.ParentPacketFrames.LabelData.source_strain_derivative_norm`: the label derivatives of the
  source normal and strain are at most the difference costs times `ℓ`.

## Implementation notes

The four `private local instance` declarations fix the normed structures used by
`derivative_norm_le_of_bound`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5.
-/

public section

noncomputable section

namespace SmoothTimeField

open Set
open scoped BoundedContinuousFunction

variable {J V : Type} [TopologicalSpace J] [CompactSpace J]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) := inferInstance

/-- A pointwise bound on the first derivative of a smooth time field bounds the sup norm of its
derivative field. -/
theorem derivative_norm_le_of_bound (A : SmoothTimeField J ℝ^3 V) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ t x, ‖iteratedFDeriv ℝ 1 (A.field t : ℝ^3 → V) x‖ ≤ C) :
    ‖A.derivative.field‖ ≤ C := by
  apply (ContinuousMap.norm_le _ hC).2
  intro t
  apply (BoundedContinuousFunction.norm_le hC).2
  intro x
  change ‖A.derivativeField t x‖ ≤ C
  rw [A.derivativeField_eq]
  simpa only [norm_iteratedFDeriv_one] using hb t x

end SmoothTimeField

namespace Euler.ParentPacketFrames.LabelData

open Set ContinuousLinearMap Euler.PacketParentLabelBounds Euler.Gevrey Euler.TransverseBoundedFrame
  Euler.TransverseFrameCoordinates Euler.TransversePacketProvider
open scoped BoundedContinuousFunction

variable {G : Parent} (L : LabelData G)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] referencePlane m) (S : Set ℝ^3) (hS : IsCompact S)

/-- The frame difference cost `frameAmplitude K coefficientRadius K`. -/
@[expose] def frameDifferenceCost : ℝ := frameAmplitude L.K*coefficientRadius L.K
/-- The first-derivative difference cost `gradientAmplitude K coefficientRadius K`. -/
@[expose] def firstDifferenceCost : ℝ := gradientAmplitude L.K*coefficientRadius L.K
/-- The normal difference cost `9 frameAmplitude(K)² coefficientRadius K`. -/
@[expose] def normalDifferenceCost : ℝ := 9*(frameAmplitude L.K)^2*coefficientRadius L.K
/-- The strain difference cost `27 frameAmplitude(K)² gradientAmplitude(K) coefficientRadius K`. -/
@[expose] def strainDifferenceCost : ℝ :=
  27*(frameAmplitude L.K)^2*gradientAmplitude L.K*coefficientRadius L.K

/-- The first scaled majorant is the coefficient radius times `ℓ`. -/
private theorem scaled_first_majorant (A : ℝ) :
    A*majorant L.scaledRadius 0 1=(A*coefficientRadius L.K)*G.ell := by
  norm_num [majorant,scaledRadius]
  ring

/-- A smooth time field whose first spatial derivative is at most `A * majorant L.scaledRadius 0 1`
at every point, with `0 ≤ A`, has a derivative field of norm at most
`A * coefficientRadius K * ℓ`. -/
theorem derivative_norm_le_scaled {J V : Type} [TopologicalSpace J] [CompactSpace J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F : SmoothTimeField J ℝ^3 V) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ t x, ‖iteratedFDeriv ℝ 1 (F.field t : ℝ^3 → V) x‖ ≤ A*majorant L.scaledRadius 0 1) :
    ‖F.derivative.field‖ ≤ A*coefficientRadius L.K*G.ell :=
  SmoothTimeField.derivative_norm_le_of_bound F _
    (mul_nonneg (mul_nonneg hA (coefficientRadius_nonneg L.K)) G.ell_pos.le)
    fun t x ↦ (hb t x).trans_eq (L.scaled_first_majorant A)

/-- The label derivative of the source normal is at most `normalDifferenceCost ℓ`. -/
theorem source_normal_derivative_norm :
    ‖(G.transverseData m hm R S hS).normal.derivative.field‖ ≤ L.normalDifferenceCost*G.ell := by
  unfold normalDifferenceCost
  refine L.derivative_norm_le_scaled _ (by positivity) fun t x ↦ ?_
  exact normalCoefficient_derivative_bound m G.inverse hm 1 _ (L.inverse_scaled_bound 1) t x

/-- The label derivative of the source strain is at most `strainDifferenceCost ℓ`. -/
theorem source_strain_derivative_norm :
    ‖(G.transverseData m hm R S hS).M.derivative.field‖ ≤ L.strainDifferenceCost*G.ell := by
  unfold strainDifferenceCost
  refine L.derivative_norm_le_scaled _
    (mul_nonneg (by positivity) (gradientAmplitude_nonneg L.K)) fun t x ↦ ?_
  exact L.strain_scaled_bound 1 t x

end Euler.ParentPacketFrames.LabelData
