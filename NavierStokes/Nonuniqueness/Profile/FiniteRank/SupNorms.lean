/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MapNorms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.CompactifiedField

/-!
# Pointwise bounds of a coordinate map

For fields `φⱼ` and capture vectors `qⱼ` with `‖∑ⱼ aⱼ qⱼ‖² ≤ |Zᵀ a|²`, a pointwise bound
`∑ₖ (∑ⱼ Zⱼₖ ⟪φⱼ(x), u⟫)² ≤ γ² |u|²` off the symmetry axis gives
`|∑ⱼ ⟪qⱼ, g⟫ φⱼ(x)| ≤ γ ‖g‖` almost everywhere (`ae_norm_representative_sum_inner_smul_le`).
Off the axis, at compactified radius `β = arctan (|x| / s)` and polar angle `θ`, the frame
components of a decaying field are `cos β · Uᵢ(β, θ)` (`inner_frame_cartesianVelocity`), so the
pointwise bound follows from a bound of the sum of the squared physical tables of the combined
fields (`EvenSup.pointwise_frozenEvenFields_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace Finset
open NavierStokes.Nonuniqueness.Ball NavierStokes.SpectralProfile PDE.Analysis
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open scoped RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 univ)

/-- Off the symmetry axis the frame components of a decaying field are the physical tables
`cos β · Uᵢ` at `(arctan (|x| / s), θ(x))`. -/
theorem DecayingCoefficients.inner_frame_cartesianVelocity {N K : ℕ}
    (B : DecayingCoefficients N K) (hs : 0 < B.scale) {x : ℝ^3} (hx : x ∉ symmetryAxis)
    (i : Fin 3) :
    ⟪frame (polarAngle x) (azimuthalAngle x) i, B.cartesianVelocity x⟫ =
      Real.cos (Real.arctan (‖x‖ / B.scale)) *
        (B.velocityTrig i).eval (Real.arctan (‖x‖ / B.scale)) (polarAngle x) := by
  have hx0 := ne_zero_of_notMem_symmetryAxis hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hβ : Real.arctan (‖x‖ / B.scale) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hr : B.scale * Real.tan (Real.arctan (‖x‖ / B.scale)) = ‖x‖ := by
    rw [Real.tan_arctan, mul_div_cancel₀ _ hs.ne']
  have hp := point_norm_polarAngle_azimuthalAngle hx0
  rw [show B.cartesianVelocity x = B.cartesianVelocity (point ‖x‖ (polarAngle x)
    (azimuthalAngle x)) by rw [hp]]
  rw [B.cartesianVelocity_point_eq_frameVector hn, inner_frame_frameVector, ← hr,
    compactifiedProfile_mul_tan _ hs.ne' hβ, hr]
  rfl

/-- **Pointwise bound of a coordinate map.** -/
theorem ae_norm_representative_sum_inner_smul_le {N K : ℕ}
    (F : Fin 19 → DecayingCoefficients N K) (hF : ∀ j, 0 < (F j).scale)
    (Z : Fin 19 → Fin 19 → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hq : ∀ a : Fin 19 → ℝ, ∑ i, ∑ j, evenCaptureGramIntegral i j /
      (evenCaptureEigenvalue i * evenCaptureEigenvalue j) * a i * a j ≤
        ∑ k, (∑ j, Z j k * a j) ^ 2)
    (hpt : ∀ x ∉ symmetryAxis, ∀ u : ℝ^3,
      ∑ k, (∑ j, Z j k * ⟪(F j).cartesianVelocity x, u⟫) ^ 2 ≤ γ ^ 2 * ‖u‖ ^ 2) (g : M) :
    ∀ᵐ x ∂volume, ‖Stationary.representative (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
      (F j).velocityH1 (hF j)) x‖ ≤ γ * ‖g‖ := by
  have hv : ∀ᵐ x ∂volume, ∀ j, Stationary.representative ((F j).velocityH1 (hF j)) x =
      (F j).cartesianVelocity x :=
    ae_all_iff.mpr fun j ↦ (F j).representative_velocityH1_ae (hF j)
  have haxis : ∀ᵐ x ∂volume, x ∉ symmetryAxis :=
    measure_eq_zero_iff_ae_notMem.mp volume_symmetryAxis
  filter_upwards [representative_sum_smul_ae univ (fun j ↦ ⟪evenCaptureCoordinates j, g⟫)
    (fun j ↦ (F j).velocityH1 (hF j)), hv, haxis] with x h1 h2 hx
  rw [h1]
  simp only [Finset.sum_apply, Pi.smul_apply, h2]
  set w : ℝ^3 := ∑ j, ⟪evenCaptureCoordinates j, g⟫ • (F j).cartesianVelocity x
  set b : Fin 19 → ℝ := fun j ↦ ⟪(F j).cartesianVelocity x, w⟫
  have hw : ‖w‖ ^ 2 = ⟪∑ j, b j • evenCaptureCoordinates j, g⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, sum_inner]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_left]
    ring
  have hb : ‖∑ j, b j • evenCaptureCoordinates j‖ ≤ γ * ‖w‖ := by
    have h := hq b
    rw [← norm_sum_smul_evenCaptureCoordinates_sq] at h
    have h' := h.trans (hpt x hx w)
    rw [← mul_pow] at h'
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h'
  have hcs : ‖w‖ ^ 2 ≤ γ * ‖w‖ * ‖g‖ := by
    rw [hw]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

end NavierStokes.Nonuniqueness.FiniteRank
