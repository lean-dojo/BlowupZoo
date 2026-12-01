/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Packets.History.Bounds
import Euler.Analysis.Time.Gluing.Elapsed.Weight
public import Euler.Transverse.Source.Cylinder.Derivative.Bounds

/-!
# Forward estimates for the packet paths

The input bound is on the forcing divided by the profile `g`. The weighted Duhamel identities
identify the result with the unweighted solution of (3.30) and its time derivative divided by
`g`. No derivative or extremum of `g` enters.

## Main definitions

* `SourceBudget`: the source-only part of a radius budget.

## Main results

* `Forcing.source_velocity_normalized_bound`: the forward velocity divided by `g`.
* `Forcing.source_derivative_normalized_bound`: its time derivative divided by `g`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider.Forcing

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.PacketProfileRecursion Euler.Gevrey Euler.ParameterWordGevrey
  Euler.ContinuousTimeWeight Euler.SourceCylinderForwardSobolev Euler.SourceCylinderEquation
  Euler.SourceCylinderTimeBounds Euler.SourceForwardCoefficient Euler.LinearFundamentalExistence
  Euler.TimeLpGramGevrey Euler.LinearDuhamel
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (ℝ^3 →ᵇ U →L[ℝ] U) := inferInstance

variable
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)
  (g : C(Icc (0 : ℝ) D.T, ℝ)) (hg : ∀ t, 0 < g t)
  {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω) (hsub : D.support ⊆ Ω)
  (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))
  (hg0 : g ⟨0, le_rfl, D.T_pos.le⟩ = 1)
  (C A Cf Rc C₀ C₁ Ri R : ℝ)
  (hC : 0 ≤ C) (hA : 0 ≤ A) (hCf : 0 ≤ Cf) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
  (hRi : 2 * gramCost D.frameLower C₀ 1 * (Rc + 1) ≤ Ri)
  (hbF : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤
        C₀ * majorant Rc 0 n)
  (hbF₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤
        C₁ * majorant Rc 0 n)
  (hRforcing : sobolevCoefficientRadius ι (4 * Ri) ≤ R)
  (hR : 2 *
        forwardSobolevCost ι q D.T C A (forcingCost ι q Ri C₀ * Cf) (18 * Ri * C₀ * C₁) (4 * Ri) *
    (sobolevCoefficientRadius ι (4 * Ri) + 1) ≤ R)
  (hH3 : ∀ t s : Icc (0 : ℝ) D.T, s ≤ t → ∀ x : ℝ^3, ‖x‖ ≤ (1 / 2 : ℝ) →
    ‖((fundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) D.T D.T_pos.le
        (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos
                D.frame_lower)).forward t x).comp
      ((fundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) D.T D.T_pos.le
        (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos
                D.frame_lower)).backward s x)‖ ≤ C * g t / g s)
  (d : ℕ)
  (hforce : ∀ n, block directions q (fun a ↦ pathTranslate P a
    (normalize g hg (includePath P D.support D.support_measurable G.path))) n 0 ≤
        Cf * majorant R d n)
  (hinitial : ∀ n, block directions q
    (fun a ↦ translate P a (I.value : CylinderL2 P U)) n 0 ≤ A * majorant R d n)

include hdir hΩ hΩo hsub hΩball hg0 hC hA hCf hRc hC₀ hC₁ hRi hbF hbF₁ hRforcing
    hR hH3 hforce hinitial

/-- Block bound for the forward packet velocity divided by `g`, at the input radius. -/
theorem source_velocity_normalized_bound
    (hRframe : sobolevCoefficientRadius ι Rc ≤ R) (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize g hg (includePath P D.support D.support_measurable (G.velocityPath I)))) n 0 ≤
        (3*sobolevCoefficientAmplitude ι q Rc C₀)*majorant R (d+1) n := by
  have he := normalized_full_velocity_eq P D.support D.support_measurable D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower g hg
    (normalize g hg G.path) I.value
  rw [weight_normalize] at he
  change block directions q (fun a ↦ pathTranslate P a
    (normalize g hg (includePath P D.support D.support_measurable
      (velocity P D.support D.support_measurable D.T D.T_pos.le
        D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value)))) n
            0 ≤ _
  rw [he]
  exact physical_forward_block_bound P D.T D.T_pos.le D.support D.support_measurable
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower g hg
    (normalize g hg G.path) I.value directions hdir q Ω hΩ D.support_compact hΩo hsub hΩball hg0
    (normalize_orbit_contDiff P g hg
      (includePath P D.support D.support_measurable G.path) G.path_orbit) I.orbit
    C A Cf Rc C₀ C₁ Ri R
    hC hA hCf hRc hC₀ hC₁ hRi
    (fun j ↦ D.frame_spatial_bound j _ (hbF j))
    (fun j ↦ D.frameDerivative_spatial_bound j _ (hbF₁ j))
    hRforcing hRframe hR hH3 d hforce hinitial n

/-- Block bound for `A_t / g`, the time derivative of the unweighted solution divided by `g`
(not the time derivative of `A / g`). -/
theorem source_derivative_normalized_bound (hRone : 1 ≤ R) (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize g hg (includePath P D.support D.support_measurable (G.derivativePath I)))) n 0 ≤
        physicalCost ι q Ri C₀ C₁ Cf 1*majorant R (d+1) n := by
  have he := normalized_full_velocityDerivative_eq P D.support D.support_measurable D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    (normalize g hg G.path) I.value g hg
  rw [weight_normalize] at he
  change block directions q (fun a ↦ pathTranslate P a
    (normalize g hg (includePath P D.support D.support_measurable
      (velocityDerivative P D.support D.support_measurable D.T D.T_pos.le
        D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value)))) n
            0 ≤ _
  rw [he]
  exact derivative_forward_block_bound P D.T D.T_pos.le D.support D.support_measurable
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower g hg
    (normalize g hg G.path) I.value directions hdir q Ω hΩ D.support_compact hΩo hsub hΩball hg0
    (normalize_orbit_contDiff P g hg
      (includePath P D.support D.support_measurable G.path) G.path_orbit) I.orbit
    C A Cf Rc C₀ C₁ Ri R
    hC hA hCf hRc hC₀ hC₁ hRi
    (fun j ↦ D.frame_spatial_bound j _ (hbF j))
    (fun j ↦ D.frameDerivative_spatial_bound j _ (hbF₁ j))
    hRforcing hR hH3 d hforce hinitial hRone n

end Euler.TransversePacketProvider.Forcing

namespace Euler.TransversePacketProvider

open Euler.Gevrey

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The part of a radius budget that depends only on the source data: an open neighborhood of the
support inside the half ball and the frame bounds of §3.2 (i). The forward budget from time zero
and the joined budget both extend it. -/
structure SourceBudget (D : Data U) where
  /-- An open neighborhood of the support inside the ball `‖x‖ ≤ 1/2`. -/
  neighborhood : Set ℝ^3
  /-- The selected neighborhood of the packet support is measurable. -/
  neighborhood_measurable : MeasurableSet neighborhood
  /-- The selected neighborhood of the packet support is open. -/
  neighborhood_open : IsOpen neighborhood
  /-- The packet support lies inside the selected neighborhood. -/
  support_subset : D.support ⊆ neighborhood
  /-- Every point of the support neighborhood has norm at most 1/2. -/
  neighborhood_halfball : ∀ x ∈ neighborhood, ‖x‖ ≤ (1/2 : ℝ)
  /-- The radius in the derivative bounds of `F` and `F_t`. -/
  Rc : ℝ
  /-- The constant in the derivative bounds of `F`. -/
  C₀ : ℝ
  /-- The constant in the derivative bounds of `F_t`. -/
  C₁ : ℝ
  /-- The frame derivative radius Rc is nonnegative. -/
  Rc_nonneg : 0 ≤ Rc
  /-- The frame derivative amplitude C₀ is nonnegative. -/
  C₀_nonneg : 0 ≤ C₀
  /-- The frame time-derivative amplitude C₁ is nonnegative. -/
  C₁_nonneg : 0 ≤ C₁
  /-- Every order-n spatial derivative of the deformation F is at most C₀*Rc^n*(n!)², uniformly
  in time and space. -/
  frame_bound : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤
    C₀*majorant Rc 0 n
  /-- Every order-n spatial derivative of the deformation time derivative F₁ is at most
  C₁*Rc^n*(n!)², uniformly in time and space. -/
  frameDerivative_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.F₁.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C₁*majorant Rc 0 n

end Euler.TransversePacketProvider
