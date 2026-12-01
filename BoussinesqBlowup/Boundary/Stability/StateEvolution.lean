/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.SolutionTransport
public import BoussinesqBlowup.Boundary.FiniteRank.NearField
public import PDE.Analysis.Calculus.SmoothFamilyEvolution
import PDE.Analysis.Calculus.PartialRegularity
import PDE.FDeriv.Calculus

/-!
# The time derivatives of the state of an admissible history

## Motivation

The perturbation has the components `(ω, θ_x, θ_y)`, but a classical solution gives time
derivatives of `ω` and `θ` only. Do `θ_x` and `θ_y` have time derivatives, and does the
perturbation solve the perturbation system? This module proves both along an admissible history
(step 3 of the outline, the energy: the equation from which the equation of `W₁` is derived;
question `bb-steps`).

## The idea

The classical class of the rescaled equations has jointly `C¹` vorticity and temperature, so the
time derivative of the gradient `(θ_x, θ_y)` is not part of it. Along an admissible history it
follows from the temperature equation: the tendency `c_θ θ - (c_l x + u)·∇θ`, written with the
extended velocity of the vorticity (`IncompressibleFlow.extendedVelocity`, equal to the half-plane
velocity on the closed half-plane), is a smooth family of order one on every open interval of
positive times of the life span, and differentiating `θ(s) = θ(r) + ∫ᵣˢ tendency` in space gives
`∂ₜ∂ₖθ = ∂ₖ(tendency)` on the open upper half-plane (`IsSmoothFamilyOn.hasDerivAt_fderiv`).

With these time derivatives the perturbation `W = (ω - ω̄, θ_x - θ̄_x, θ_y - θ̄_y)` solves the
perturbation system `∂ₜW = F̄ + 𝓛W + 𝓝(W)` (Part I (2.17)-(2.21)), by the algebra of
`Stability/Linearization.lean` and `c_l(t) = c̄_l`.

## Main results

* `IsAdmissibleHistory.hasDerivAt_partialDeriv_temperature`: `∂ₜ∂ₖθ = ∂ₖ(c_θ θ - V·∇θ)` at every
  positive time of the life span and every point of the open upper half-plane (all admissible
  histories).
* `IsAdmissibleHistory.continuousOn_totalState`,
  `IsAdmissibleHistory.exists_hasFDerivAt_totalState`: the components of the total state
  `(ω, θ_x, θ_y)` are jointly continuous, and jointly differentiable in space and time at
  positive times on the open upper half-plane (all admissible histories).
* `IsAdmissibleHistory.hasDerivAt_perturbation`: the perturbation system
  `∂ₜW = F̄ + 𝓛W + 𝓝(W)` along an admissible history at positive times, on the open upper
  half-plane (all admissible histories, with `P.Spec`).

## Relations

The perturbation system from the time derivatives of the temperature gradient is
`FrozenProfile.Spec.hasDerivAt_perturbation_of_hasDerivAt_partialDeriv`
(`Stability/Linearization.lean`). The regularity of the slices and `c_l(t) = c̄_l` are from
`Stability/SplitState.lean`, the identification of the velocity from
`Stability/SolutionTransport.lean`, and the total state from `FiniteRank/NearField.lean`. Smooth
families and the extended velocity are of PDEAtlas.

`Stability/SplitEvolution.lean` uses `IsAdmissibleHistory.hasDerivAt_perturbation` and the
regularity of the total state for the equation of `W₁` along a split, and
`Stability/RemainderTendency.lean` uses the time derivative of the temperature gradient.

## What stays open

Nothing in this module beyond its hypotheses: an admissible history and, for the perturbation
system, `P.Spec`. The statements are for positive times and points of the open upper half-plane.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (2.17)-(2.21).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter IncompressibleFlow PDE.Analysis
open HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞}
  {sol : VorticityStreamFields} {cl cω cθ : ℝ → ℝ}

/-- The temperature tendency `c_θ θ - (c_l x + u)·∇θ` with the extended velocity of the
vorticity, defined on the whole plane. -/
private def extendedTendency (sol : VorticityStreamFields) (cl cθ : ℝ → ℝ) (s : ℝ) (x : ℝ^2) :
    ℝ :=
  cθ s * sol.temperature x s -
    fderiv ℝ (fun y ↦ sol.temperature y s) x
      (cl s • x + extendedVelocity 1 (fun y ↦ sol.vorticity y s) x)

/-- An open interval of positive times below a time of the life span lies in the life span. -/
private theorem Ioo_subset_lifeSpan' {t₀ : ℝ} (ht₀ : t₀ ∈ lifeSpan T) :
    Ioo 0 t₀ ⊆ lifeSpan T :=
  Ioo_subset_Icc_self.trans (Icc_subset_lifeSpan ht₀)

namespace IsAdmissibleHistory

variable (h : IsAdmissibleHistory P k α ω₀ θ₀ T sol cl cω cθ)
include h

/-- The temperature rate `c_θ = c_l + 2 c_ω` is continuous on the life span. -/
theorem continuousOn_temperatureRate : ContinuousOn cθ (lifeSpan T) :=
  (h.solution.spatialRate_continuousOn.add
    (continuousOn_const.mul h.solution.vorticityRate_continuousOn)).congr fun t ht ↦
      (h.solution.normalization t ht).temperature_rate_eq

/-- The temperature is a smooth family of order two on the life span. -/
theorem isSmoothFamilyOn_temperature :
    IsSmoothFamilyOn 2 (fun s x ↦ sol.temperature x s) (lifeSpan T) :=
  isSmoothFamilyOn_of_continuousOn_iteratedFDeriv
    (fun r hr ↦ (h.contDiff_temperature hr).of_le (by norm_num))
    fun j hj ↦ h.jets.temperature j (by omega)

/-- The extended temperature tendency is a smooth family of order one on `(0, t₀)`. -/
private theorem isSmoothFamilyOn_extendedTendency {t₀ : ℝ} (ht₀ : t₀ ∈ lifeSpan T)
    (h0 : 0 < t₀) : IsSmoothFamilyOn 1 (extendedTendency sol cl cθ) (Ioo 0 t₀) := by
  obtain ⟨R, B, M, hω⟩ := h.exists_isVorticityHistory ht₀ h0
  have hJ := Ioo_subset_lifeSpan' ht₀
  have hθ := h.isSmoothFamilyOn_temperature
  have hDθ : IsSmoothFamilyOn 1 (fun r p ↦ fderiv ℝ (fun x ↦ sol.temperature x r) p)
      (lifeSpan T) := (isSmoothFamilyOn_succ_iff.mp hθ).2.2
  have hC := hω.isC1FieldOn (by norm_num) (by norm_num)
  have hE : IsSmoothFamilyOn 1 (fun r ↦ extendedVelocity 1 (fun y ↦ sol.vorticity y r))
      (Icc 0 t₀) :=
    (isSmoothFamilyOn_succ_iff (m := 0)).mpr ⟨fun r hr x ↦ (hC.hasFDerivAt r hr x).differentiableAt,
      hC.continuousOn, isSmoothFamilyOn_zero_iff.mpr hC.continuousOn_deriv⟩
  have hV : IsSmoothFamilyOn 1
      (fun r p ↦ cl r • p + extendedVelocity 1 (fun y ↦ sol.vorticity y r) p) (Ioo 0 t₀) :=
    (isSmoothFamilyOn_id.smul_continuousOn (h.solution.spatialRate_continuousOn.mono hJ)).add
      (hE.mono_set Ioo_subset_Icc_self)
  have hB := (hDθ.mono_set hJ).bilinear (ContinuousLinearMap.id ℝ (ℝ^2 →L[ℝ] ℝ)) hV
  have hc := ((hθ.mono (n := 1) (by norm_num)).mono_set hJ).smul_continuousOn
    (h.continuousOn_temperatureRate.mono hJ)
  exact (hc.sub hB).congr fun r _ ↦ rfl

/-- On the open upper half-plane the time derivative of the temperature is the extended
tendency. -/
private theorem hasDerivAt_temperature_extendedTendency {s : ℝ} (hs : s ∈ lifeSpan T) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) :
    HasDerivAt (fun ρ ↦ sol.temperature y ρ) (extendedTendency sol cl cθ s y) s := by
  have hd := h.solution.regularity.temperature_differentiableAt_time (x := y) hs
  have he := h.solution.equations.2 hs hy
  have hv : rescaledTransportVelocity sol cl y s =
      cl s • y + extendedVelocity 1 (fun y ↦ sol.vorticity y s) y := by
    rw [rescaledTransportVelocity, extendedVelocity_of_nonneg 1 _ (le_of_lt hy),
      ← h.planarStreamVelocity_eq hs (le_of_lt hy)]
    rfl
  rw [PDE.advectiveDerivative, hv] at he
  refine hd.hasDerivAt.congr_deriv ?_
  rw [extendedTendency]
  linarith

/-- On the open upper half-plane the extended tendency is the tendency of the rescaled
temperature equation. -/
private theorem extendedTendency_eventuallyEq {s : ℝ} (hs : s ∈ lifeSpan T) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) :
    extendedTendency sol cl cθ s =ᶠ[𝓝 x] rescaledTemperatureTendency (cl s) (cθ s)
      (fun y ↦ sol.temperature y s) (fun y ↦ sol.streamFunction y s) := by
  filter_upwards [isOpen_upperHalfPlane.mem_nhds hx] with y hy
  rw [extendedTendency, rescaledTemperatureTendency, PDE.advectiveDerivative,
    extendedVelocity_of_nonneg 1 _ (le_of_lt hy), ← h.planarStreamVelocity_eq hs (le_of_lt hy)]

/-- The time derivative of the temperature gradient as the gradient of the extended
tendency. -/
private theorem hasDerivAt_partialDeriv_temperature_extended {t₀ : ℝ} (ht₀ : t₀ ∈ lifeSpan T)
    {t : ℝ} (ht : t ∈ Ioo 0 t₀) {x : ℝ^2} (hx : x ∈ upperHalfPlane) (i : Fin 2) :
    HasDerivAt (fun s ↦ (∂[i] fun y ↦ sol.temperature y s) x)
      ((∂[i] (extendedTendency sol cl cθ t)) x) t := by
  have h0 : 0 < t₀ := ht.1.trans ht.2
  have hJ := Ioo_subset_lifeSpan' ht₀
  have hD := IsSmoothFamilyOn.hasDerivAt_fderiv isOpen_Ioo isOpen_upperHalfPlane
    (fun s hs ↦ (h.contDiff_temperature (hJ hs)).differentiable (by norm_num))
    (h.isSmoothFamilyOn_extendedTendency ht₀ h0)
    (fun s hs y hy ↦ h.hasDerivAt_temperature_extendedTendency (hJ hs) hy) ht hx
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
    ).comp_hasDerivAt t hD

/-- **The time derivative of the temperature gradient**: at every positive time `t` of the life
span and every point of the open upper half-plane, `∂ₜ∂ₖθ = ∂ₖ(c_θ θ - (c_l x + u)·∇θ)`. The
components `η = θ_x` and `ξ = θ_y` of the perturbation get their time derivatives from it. Proof:
the tendency with the extended velocity is a smooth family of order one, so the time derivative
commutes with the spatial derivative; near the point it is the tendency of the equation. -/
theorem hasDerivAt_partialDeriv_temperature {t₀ : ℝ} (ht₀ : t₀ ∈ lifeSpan T) {t : ℝ}
    (ht : t ∈ Ioo 0 t₀) {x : ℝ^2} (hx : x ∈ upperHalfPlane) (i : Fin 2) :
    HasDerivAt (fun s ↦ (∂[i] fun y ↦ sol.temperature y s) x)
      ((∂[i] (rescaledTemperatureTendency (cl t) (cθ t) (fun y ↦ sol.temperature y t)
        (fun y ↦ sol.streamFunction y t))) x) t := by
  rw [← ((h.extendedTendency_eventuallyEq (Ioo_subset_lifeSpan' ht₀ ht) hx).partialDeriv
    i).eq_of_nhds]
  exact h.hasDerivAt_partialDeriv_temperature_extended ht₀ ht hx i

/-- The derivatives of the temperature slices form a smooth family of order one. -/
private theorem isSmoothFamilyOn_partialDeriv_temperature (i : Fin 2) :
    IsSmoothFamilyOn 1 (fun r p ↦ (∂[i] fun y ↦ sol.temperature y r) p) (lifeSpan T) :=
  ((isSmoothFamilyOn_succ_iff.mp h.isSmoothFamilyOn_temperature).2.2.clm_comp
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))).congr fun _ _ ↦ rfl

/-- **The components of the total state are jointly continuous** on `ℝ² × [0, T)`. -/
theorem continuousOn_totalState (j : Fin 3) :
    ContinuousOn (fun q : ℝ^2 × ℝ ↦ (totalState sol q.2).component j q.1)
      (univ ×ˢ lifeSpan T) := by
  have hswap : MapsTo (fun q : ℝ^2 × ℝ ↦ (q.2, q.1)) (univ ×ˢ lifeSpan T)
      (lifeSpan T ×ˢ univ) := fun q hq ↦ ⟨hq.2, mem_univ _⟩
  have hc : ∀ i : Fin 2, ContinuousOn
      (fun q : ℝ^2 × ℝ ↦ (∂[i] fun y ↦ sol.temperature y q.2) q.1) (univ ×ˢ lifeSpan T) :=
    fun i ↦ (h.isSmoothFamilyOn_partialDeriv_temperature i).continuousOn.comp
      (continuous_snd.prodMk continuous_fst).continuousOn hswap
  fin_cases j
  · exact h.solution.regularity.vorticity_contDiffOn.continuousOn
  · exact hc 0
  · exact hc 1

/-- **The components of the total state are jointly differentiable** at every point of the open
upper half-plane and every time `t ∈ (0, t₀)`, `t₀` in the life span. -/
theorem exists_hasFDerivAt_totalState {t₀ : ℝ} (ht₀ : t₀ ∈ lifeSpan T) {t : ℝ}
    (ht : t ∈ Ioo 0 t₀) {x : ℝ^2} (hx : x ∈ upperHalfPlane) (j : Fin 3) :
    ∃ L : ℝ^2 × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun q : ℝ^2 × ℝ ↦ (totalState sol q.2).component j q.1) L (x, t) := by
  have h0 : 0 < t₀ := ht.1.trans ht.2
  have hJ := Ioo_subset_lifeSpan' ht₀
  have hS : IsOpen (upperHalfPlane ×ˢ Ioo 0 t₀) := isOpen_upperHalfPlane.prod isOpen_Ioo
  have hxt : ((x, t) : ℝ^2 × ℝ) ∈ upperHalfPlane ×ˢ Ioo 0 t₀ := ⟨hx, ht⟩
  have hswap : MapsTo (fun q : ℝ^2 × ℝ ↦ (q.2, q.1)) (upperHalfPlane ×ˢ Ioo 0 t₀)
      (Ioo 0 t₀ ×ˢ univ) := fun q hq ↦ ⟨hq.2, mem_univ _⟩
  have hgrad (i : Fin 2) : ∃ L : ℝ^2 × ℝ →L[ℝ] ℝ, HasFDerivAt
      (fun q : ℝ^2 × ℝ ↦ (∂[i] fun y ↦ sol.temperature y q.2) q.1) L (x, t) := by
    have hF := (isSmoothFamilyOn_succ_iff (m := 0)).mp
      ((h.isSmoothFamilyOn_partialDeriv_temperature i).mono_set hJ)
    have hG := (isSmoothFamilyOn_succ_iff (m := 0)).mp
      (h.isSmoothFamilyOn_extendedTendency ht₀ h0)
    have hD₁ : ContinuousOn (fun q : ℝ^2 × ℝ ↦
        fderiv ℝ (fun p ↦ (∂[i] fun y ↦ sol.temperature y q.2) p) q.1)
        (upperHalfPlane ×ˢ Ioo 0 t₀) :=
      (isSmoothFamilyOn_zero_iff.mp hF.2.2).comp
        (continuous_snd.prodMk continuous_fst).continuousOn hswap
    have hG₁ : ContinuousOn (fun q : ℝ^2 × ℝ ↦ (∂[i] (extendedTendency sol cl cθ q.2)) q.1)
        (upperHalfPlane ×ˢ Ioo 0 t₀) :=
      ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
          (isSmoothFamilyOn_zero_iff.mp hG.2.2)).comp
            (continuous_snd.prodMk continuous_fst).continuousOn hswap
    have hD₂ : ContinuousOn (fun q : ℝ^2 × ℝ ↦
        (∂[i] (extendedTendency sol cl cθ q.2)) q.1 • (1 : ℝ →L[ℝ] ℝ))
        (upperHalfPlane ×ˢ Ioo 0 t₀) := hG₁.smul continuousOn_const
    refine ⟨_, PDE.Analysis.hasFDerivAt_of_partial_derivatives hS hD₁ hD₂ (fun q hq ↦ ?_)
      (fun q hq ↦ ?_) hxt⟩
    · have hc3 : ContDiff ℝ 3 (∂[i] fun y ↦ sol.temperature y q.2) :=
        (h.contDiff_temperature (hJ hq.2)).partialDeriv i
      exact ((hc3.differentiable (by norm_num)) q.1).hasFDerivAt
    · have hd := (h.hasDerivAt_partialDeriv_temperature_extended ht₀ hq.2 hq.1 i).hasFDerivAt
      refine hd.congr_fderiv ?_
      ext
      simp
  fin_cases j
  · have hU : univ ×ˢ lifeSpan T ∈ 𝓝 ((x, t) : ℝ^2 × ℝ) :=
      prod_mem_nhds univ_mem (mem_of_superset (isOpen_Ioo.mem_nhds ht) hJ)
    exact ⟨_, ((h.solution.regularity.vorticity_contDiffOn.contDiffAt hU).differentiableAt
      (by norm_num)).hasFDerivAt⟩
  · exact hgrad 0
  · exact hgrad 1

/-- **The perturbation system along an admissible history**: at every time `t ∈ (0, t₀)` with
`t₀` in the life span and every point of the open upper half-plane,
`∂_t W = F̄ + 𝓛W + 𝓝(W)`. The equation of `W₁` along a split is derived from it. Proof:
`FrozenProfile.Spec.hasDerivAt_perturbation_of_hasDerivAt_partialDeriv` with the time derivatives
of the temperature gradient and `c_l(t) = c̄_l`. -/
theorem hasDerivAt_perturbation (hP : P.Spec) {t₀ : ℝ} (ht₀ : t₀ ∈ lifeSpan T) {t : ℝ}
    (ht : t ∈ Ioo 0 t₀) {x : ℝ^2} (hx : x ∈ upperHalfPlane) (j : Fin 3) :
    HasDerivAt (fun s ↦ (perturbation P sol s).component j x)
      ((P.residual + P.linearizedOperator (perturbation P sol t) (perturbationStream P sol t) +
        nonlinearTerm (perturbation P sol t) (perturbationStream P sol t)).component j x) t := by
  have hJ := Ioo_subset_lifeSpan' ht₀
  have htL := hJ ht
  have hψ := h.solution.regularity.streamFunction_spatial_contDiff htL
  have hcl := h.spatialRate_eq hP htL
  obtain ⟨hcω, hcθ⟩ := hP.vorticityRate_eq_add_streamStrain (h.solution.normalization t htL) hcl hψ
  have hnear : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun y ↦ sol.temperature y s) x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (h.contDiff_temperature (hJ hs)).differentiable (by norm_num) x
  exact hP.hasDerivAt_perturbation_of_hasDerivAt_partialDeriv (h.solution.equations.1 htL) hcl
    hcω hcθ ((h.contDiff_vorticity htL).of_le (by norm_num)).contDiffOn
    ((h.contDiff_temperature htL).of_le (by norm_num)).contDiffOn hψ.contDiffOn hx
    (h.solution.regularity.vorticity_differentiableAt_time htL) hnear
    (fun i ↦ h.hasDerivAt_partialDeriv_temperature ht₀ ht hx i) j

end IsAdmissibleHistory

end Boussinesq.BoundaryBlowup
