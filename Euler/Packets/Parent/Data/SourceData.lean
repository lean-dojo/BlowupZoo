/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Data.Frames
public import Euler.Packets.Source.Fields.Equations

/-!
# Source-provider data of a parent

The label fields of a parent build both records the packet providers read: the mean data `meanData`
and the transverse data `transverseData`. Their coefficient agreement, the inverse identities and
the time equations are proved from the parent. The low-order bounds are inputs, collected in
`LowBounds`: pointwise lower bounds on the initial strain in the core and the exterior, a pointwise
upper bound on the curvature, and a scalar smallness condition on the lifetime. These are the
quadratic-form bounds and the condition (3.11) of §3.2 (ii) in the paper. Later stages discharge
these bounds. The history data of the transverse provider uses the curvature as its potential, with
smallness following from `small`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set ContinuousLinearMap InnerProductSpace Euler.MeanCoefficients EulerMeanHarmonic
  Euler.VolterraConvolution Euler.TransverseFrameCoordinates
open scoped ContDiff BoundedContinuousFunction

/-- The scalar low-order guards of a parent: strain lower bounds `Be` outside and `Bc` inside
radius `r`, a curvature bound `K`, and the smallness of the lifetime. -/
structure LowBounds (G : Parent) where
  /-- The lower bound `-Be` on the initial strain outside radius `r`. -/
  Be : ℝ
  /-- The lower bound `-Bc` on the initial strain inside radius `r`. -/
  Bc : ℝ
  /-- The coefficient of the displacement boundary term, at least `C₁ Bc`. -/
  L : ℝ
  /-- The radius separating the core from the exterior, at most `1/4`. -/
  r : ℝ
  /-- The upper bound on the curvature quadratic form. -/
  K : ℝ
  /-- The exterior initial-strain loss Be is nonnegative. -/
  Be_nonneg : 0 ≤ Be
  /-- The core initial-strain loss Bc is nonnegative. -/
  Bc_nonneg : 0 ≤ Bc
  /-- The displacement-boundary coefficient L is at least boundaryLocalizationC1*Bc. -/
  L_lower : boundaryLocalizationC1*Bc ≤ L
  /-- The core/exterior separation radius r is nonnegative. -/
  r_nonneg : 0 ≤ r
  /-- The separation radius r is at most 1/4. -/
  r_le_quarter : r ≤ 1/4
  /-- The upper curvature quadratic-form bound K is nonnegative. -/
  K_nonneg : 0 ≤ K
  /-- Outside the rescaled core, ‖ℓx‖ ≥ r, the initial-strain quadratic form is bounded below by
  -Be‖v‖². -/
  exterior_lower : ∀ x, r ≤ ‖G.ell • x‖ → ∀ v : ℝ^3,
    -Be*‖v‖^2 ≤ ⟪G.initialStrain.field x v,v⟫_ℝ
  /-- Inside the rescaled core, ‖ℓx‖ < r, the initial-strain quadratic form is bounded below by
  -Bc‖v‖². -/
  core_lower : ∀ x, ‖G.ell • x‖ < r → ∀ v : ℝ^3,
    -Bc*‖v‖^2 ≤ ⟪G.initialStrain.field x v,v⟫_ℝ
  /-- At every time and label, the curvature quadratic form is at most K‖v‖². -/
  curvature_upper : ∀ t x v, ⟪G.curvature.field t x v,v⟫_ℝ ≤ K*‖v‖^2
  /-- The combined lifespan loss K T²/2 + Be T + boundaryLocalizationC2 Bc r³ T is at most 1/2. -/
  small : K*(G.T^2/2)+Be*G.T+boundaryLocalizationC2*Bc*r^3*G.T ≤ 1/2

namespace Parent

variable (G : Parent)

/-- The extended frame has the extended first derivative as its time derivative on the lifetime. -/
theorem frame_within (t : ℝ) (ht : t ∈ Icc (0 : ℝ) G.T) (x : ℝ^3) :
    HasDerivWithinAt (fun s ↦ extendPath G.T G.T_pos.le G.frame.field s x)
      (extendPath G.T G.T_pos.le G.first.field t x) (Icc (0 : ℝ) G.T) t := by
  simpa only [extendPath,SmoothTimeField.realField,projIcc_of_mem G.T_pos.le ht]
    using G.frame_time ⟨t,ht⟩ x

/-- The extended first derivative has the extended second derivative as its time derivative. -/
theorem first_within (t : ℝ) (ht : t ∈ Icc (0 : ℝ) G.T) (x : ℝ^3) :
    HasDerivWithinAt (fun s ↦ extendPath G.T G.T_pos.le G.first.field s x)
      (extendPath G.T G.T_pos.le G.second.field t x) (Icc (0 : ℝ) G.T) t := by
  simpa only [extendPath,SmoothTimeField.realField,projIcc_of_mem G.T_pos.le ht]
    using G.first_time ⟨t,ht⟩ x

/-- The mean packet provider data of a parent under its low-order guards. -/
@[expose] def meanData (H : LowBounds G) : Euler.MeanPacketProvider.Data where
  T := G.T
  T_pos := G.T_pos
  ℓ := G.ell
  ℓ_pos := G.ell_pos
  ℓ_le_one := G.ell_le_one
  F := G.frame
  F₁ := G.first
  F₂ := G.second
  M := G.strain
  H := G.curvature
  FInv := G.inverse.field
  M0 := G.initialStrain
  Be := H.Be
  Bc := H.Bc
  L := H.L
  r := H.r
  K := H.K
  Be_nonneg := H.Be_nonneg
  Bc_nonneg := H.Bc_nonneg
  L_lower := H.L_lower
  r_nonneg := H.r_nonneg
  r_le_quarter := H.r_le_quarter
  K_nonneg := H.K_nonneg
  exterior_lower := H.exterior_lower
  core_lower := H.core_lower
  inverse_left := G.inverse_left
  inverse_right := G.inverse_right
  inverse_initial := G.inverse_initial
  derivative_initial _ := rfl
  frame_time := G.frame_within
  derivative_time := G.first_within
  second_equation := G.second_equation
  strain_equation := G.strain_equation
  curvature_upper := H.curvature_upper
  small := H.small

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S)

/-- The transverse packet provider data of a parent on the support `S`. -/
@[expose] def transverseData : Euler.TransversePacketProvider.Data U where
  T := G.T
  T_pos := G.T_pos
  support := S
  support_compact := hS
  m₀ := m
  m₀_unit := hm
  R := R
  F := G.frame
  F₁ := G.first
  FInv := G.inverse
  M := G.strain
  inverse_left := G.inverse_left
  inverse_right := G.inverse_right
  frame_time := G.frame_within
  strain_equation := G.strain_equation

/-- The mean and transverse data share their source coefficients. -/
theorem sourceAgreement (H : LowBounds G) :
    Euler.PacketCylinderField.SourceCoefficientAgreement (G.meanData H)
    (G.transverseData m hm R S hS) where
  inverse t x := by
    change G.inverse.field t x = G.inverse.field ((G.transverseData m hm R S hS).clamp t) x
    exact congrArg (fun s ↦ G.inverse.field s x)
      ((G.transverseData m hm R S hS).clamp_coe t).symm
  strain t x := by
    change G.strain.field t x = G.strain.field ((G.transverseData m hm R S hS).clamp t) x
    exact congrArg (fun s ↦ G.strain.field s x)
      ((G.transverseData m hm R S hS).clamp_coe t).symm

/-- The curvature bound is small over the lifetime: `K T²/2 ≤ 1/2`. -/
theorem history_small (H : LowBounds G) : H.K*(G.T^2/2) ≤ 1/2 := by
  have hB := mul_nonneg H.Be_nonneg G.T_pos.le
  have hR := mul_nonneg (mul_nonneg (mul_nonneg boundaryLocalizationC2_nonneg H.Bc_nonneg)
    (pow_nonneg H.r_nonneg 3)) G.T_pos.le
  linarith [H.small]

/-- The history data of the transverse provider, with the curvature as potential. -/
@[expose] def historyData (H : LowBounds G) :
    Euler.TransversePacketProvider.HistoryData (G.transverseData m hm R S hS) where
  H := G.curvature
  jacobi t ht x := by
    have h := G.first_within t ht x
    convert h using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro v
      change -(G.curvature.field (projIcc 0 G.T G.T_pos.le t) x
        (G.frame.field (projIcc 0 G.T G.T_pos.le t) x v)) =
          G.second.field (projIcc 0 G.T G.T_pos.le t) x v
      rw [projIcc_of_mem G.T_pos.le ht]
      exact (G.second_equation ⟨t,ht⟩ x v).symm
    · rfl
  potential := H.K
  potential_nonneg := H.K_nonneg
  potential_bound := H.curvature_upper
  small := G.history_small H

end Parent
end Euler.ParentPacketFrames
