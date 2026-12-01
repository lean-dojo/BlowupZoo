/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Trig
public import NavierStokes.Nonuniqueness.Profile.CompactifiedVelocity

/-!
# Frame components of the operators on an odd finite-rank field

At a point of radius `s tan β`, `β ∈ (0, π/2)`, and polar angle `θ ∈ (0, π)`, the frame
components of the self-similar drift of an odd finite-rank field, of its transport by a
reconstructed profile with the same scale, of the transport of the profile by the field, and of
the gradient of its stored pressure, multiplied by `sin β / cos² β`, are the values of the
operator tables of `CompactifiedTrig` applied to the tables of the field and the profile. The
Cartesian field agrees with the field of its tables near such a point, so the derivatives
agree there. These operators need no quotient of the field's tables by `sin β`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical Set
open NavierStokes.SpectralProfile.CompactifiedTrig (drift convection pressureGradient)
open scoped RealInnerProductSpace Topology

namespace OddCoefficients

variable {M L N K Nβ Nθ : ℕ} (B : OddCoefficients M L)
  (A : NavierStokes.SpectralProfile.CandidateCoefficients N K)
  {β θ : ℝ}

/-- The point of radius `s tan β` and polar angle `θ ∈ (0, π)` is off the symmetry axis. -/
private theorem point_notMem (hs : 0 < B.scale) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    point (B.scale * Real.tan β) θ φ ∉ symmetryAxis :=
  point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ

/-- The weighted drift `-(φ + x·∇φ)/2` of the field in frame components. -/
theorem inner_frame_drift (hs : 0 < B.scale) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (h₁ : 2 * M + 3 + 2 ≤ Nβ) (h₂ : 2 * L ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k, (-(1 / 2) : ℝ) •
      (B.cartesianVelocity (point (B.scale * Real.tan β) θ φ) +
        fderiv ℝ B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)
          (point (B.scale * Real.tan β) θ φ))⟫ =
      (drift B.velocityTrig k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hu := B.cartesianVelocity_eventuallyEq (B.point_notMem hs hβ hθ φ)
  rw [hu.eq_of_nhds, hu.fderiv_eq]
  exact SpectralProfile.CompactifiedTrig.inner_frame_drift hs hβ hθ φ _ h₁ h₂ k

/-- The weighted transport `(Ū·∇)φ` of the field by a profile of the same scale in frame
components. -/
theorem inner_frame_stationaryTransport (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k, PDE.advectiveDerivative A.cartesianVelocity
      B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)⟫ =
      (convection B.scale A.velocityTrig B.velocityTrig k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hx := B.point_notMem hs hβ hθ φ
  have hu := B.cartesianVelocity_eventuallyEq hx
  have ha := A.cartesianVelocity_eventuallyEq hx
  rw [hA] at ha
  unfold PDE.advectiveDerivative
  rw [hu.fderiv_eq, ha.eq_of_nhds]
  exact SpectralProfile.CompactifiedTrig.inner_frame_convection hs hβ hθ φ
    A.velocityTrig_supported.swirl_coeff_cos_θ B.swirlTrig_coeff_cos_θ h₁ h₂ k

/-- The weighted transport `(φ·∇)Ū` of a profile of the same scale by the field in frame
components. -/
theorem inner_frame_transportStationary (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (h₁ : 2 * M + 3 + (2 * N + 1) + 3 ≤ Nβ) (h₂ : 2 * L + 2 * K + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k, PDE.advectiveDerivative B.cartesianVelocity
      A.cartesianVelocity (point (B.scale * Real.tan β) θ φ)⟫ =
      (convection B.scale B.velocityTrig A.velocityTrig k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hx := B.point_notMem hs hβ hθ φ
  have hu := B.cartesianVelocity_eventuallyEq hx
  have ha := A.cartesianVelocity_eventuallyEq hx
  rw [hA] at ha
  unfold PDE.advectiveDerivative
  rw [ha.fderiv_eq, hu.eq_of_nhds]
  exact SpectralProfile.CompactifiedTrig.inner_frame_convection hs hβ hθ φ
    B.swirlTrig_coeff_cos_θ A.velocityTrig_supported.swirl_coeff_cos_θ h₁ h₂ k

/-- The weighted gradient of the stored pressure in frame components. -/
theorem inner_frame_pressureGradient (hs : 0 < B.scale) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (h₁ : 2 * M + 3 + 2 ≤ Nβ) (h₂ : 2 * L ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
      _root_.gradient B.cartesianPressure (point (B.scale * Real.tan β) θ φ)⟫ =
      (pressureGradient B.scale B.pressureTrig k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hp := B.cartesianPressure_eventuallyEq (B.point_notMem hs hβ hθ φ)
  rw [hp.gradient_eq]
  exact SpectralProfile.CompactifiedTrig.inner_frame_pressureGradient hs hβ hθ φ _ h₁ h₂ k

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
