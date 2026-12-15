/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.Inverse
import Upstream.PDEAtlas.Fluid.Boussinesq.InverseChart
public import PDE.Fluid.Boussinesq.HalfPlane.Solution
import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.Dilation
import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.ClockUniqueness

/-!
# Undoing a dynamic rescaling keeps the class of the half-plane uniqueness theorem

## Motivation

Is the physical solution obtained by undoing a dynamic rescaling a solution in the class where
the half-plane Boussinesq system has forward uniqueness, with the Green stream function and
supports bounded on compact time intervals? (step 1 and step 6 of the outline; question
`bb-steps`)

## The idea

The reconstructed fields at the physical time `t(σ)` are the rescaled fields at `σ` with the
amplitudes and the dilation undone. The Green potential commutes with dilations
(`GreenFunction.halfSpaceGreenPotential_comp_smul`) and with constant factors, so a Green stream
function stays one. On a compact interval `[t(σ_a), t(σ_b)]` of physical times the spatial scale
is bounded on `[σ_a, σ_b]`, so a disc that holds the rescaled supports on `[σ_a, σ_b]` holds the
physical supports after a dilation by that bound.

## Main results

* `isSolutionOn_reconstructedFields`: for continuous rates and a set `J` of rescaled times, the
  reconstruction of fields with the Green stream function and supports bounded on compact
  intervals of `J` is in the class `HalfPlane.IsSolutionOn` on `t(J)`, once it is classical
  there.
* `hasBoundedSupportOn_reflectTimeZero`: the reflection across `τ = 0` keeps bounded supports
  on a set of nonnegative times.
* `image_Ico_physicalTime_ofRates`: the clock of `ofRates l₀ c_l c_ω` with a continuous `c_ω`
  maps `[0, q)` onto `[0, t(q))`.
* `hasClassicalVorticityStreamRegularityOn_reconstructedFields`: for continuous rates, if the
  rescaled vorticity and temperature are `C¹` within `ℝ² × U` and jointly differentiable at its
  points and the stream functions at the times of `U` are `C²`, the reconstruction has classical
  regularity on the physical times `t(U)`, with no equation used;
  `differentiableAt_reconstructedFields_vorticity` and
  `differentiableAt_reconstructedFields_temperature` give the joint differentiability.

## Relations

The reconstruction `reconstructedFields`, its classical regularity for smooth rescaled fields and
the reflection `VorticityStreamFields.reflectTimeZero` are of PDEAtlas
(`DynamicRescaling/Inverse.lean`), and so is the class `HalfPlane.IsSolutionOn` with its
uniqueness theorems. `WellPosedness/Uniqueness.lean` uses `isSolutionOn_reconstructedFields` for
the uniqueness of the rescaled solutions, and `Blowup/Physical.lean` for the uniqueness of the
blowup solution of Theorem 1. `EulerBlowup/Boundary/Normalization/Uniqueness.lean` uses the clock
image and the classical regularity for the uniqueness of the rescaled solution of Theorem 5.

## What stays open

Nothing in this module. Its results import only PDEAtlas and belong next to
`isClassicalVorticityStreamSolutionOn_reconstructedFields` there.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace Boussinesq.BoundaryBlowup

open DynamicRescalingData

set_option linter.missingDocs true

/-- The reflection across `τ = 0` keeps supports bounded on compact intervals of a set of
nonnegative times, since it changes no field at a nonnegative time. -/
theorem hasBoundedSupportOn_reflectTimeZero {F : VorticityStreamFields} {J : Set ℝ}
    (hJ : J ⊆ Ici 0) (h : HalfPlane.HasBoundedSupportOn F J) :
    HalfPlane.HasBoundedSupportOn F.reflectTimeZero J := by
  intro a b hab
  obtain ⟨M, hM⟩ := h a b hab
  refine ⟨M, fun t ht x hx hxM ↦ ?_⟩
  rw [F.reflectTimeZero_vorticity (hJ (hab ht)), F.reflectTimeZero_temperature (hJ (hab ht))]
  exact hM t ht x hx hxM

/-- **Undoing a dynamic rescaling with continuous rates keeps the class of the half-plane
uniqueness theorem.** Let `R` have on a set `J` of rescaled times the Green stream function on
the closed half-plane and supports bounded on compact intervals of `J`, and let its
reconstruction under `ofRates l₀ c_l c_ω` be classical on the physical times `t(J)`. Then the
reconstruction is in the class `HalfPlane.IsSolutionOn` on `t(J)`. Proof: at `t(σ)` the
reconstruction is `R` at `σ` with the amplitudes and the dilation undone, and the Green potential
commutes with both; a compact interval of `t(J)` is the image of a compact interval of `J`, on
which the spatial scale is bounded. -/
theorem isSolutionOn_reconstructedFields {l₀ : ℝ} (hl₀ : 0 < l₀) {cl cω : ℝ → ℝ}
    (hcl : Continuous cl) (hcω : Continuous cω) {R : VorticityStreamFields} {J : Set ℝ}
    (hclass : IsClassicalVorticityStreamSolutionOn (reconstructedFields (ofRates l₀ cl cω) R)
      ((ofRates l₀ cl cω).physicalTime '' J))
    (hstream : ∀ σ ∈ J, ∀ x : ℝ^2, 0 ≤ x 1 → R.streamFunction x σ =
      GreenFunction.halfSpaceGreenPotential (fun y ↦ R.vorticity y σ) x)
    (hsupport : HalfPlane.HasBoundedSupportOn R J) :
    HalfPlane.IsSolutionOn (reconstructedFields (ofRates l₀ cl cω) R)
      ((ofRates l₀ cl cω).physicalTime '' J) := by
  set D := ofRates l₀ cl cω with hD
  have hinv (σ : ℝ) : D.rescaledTime (D.physicalTime σ) = σ :=
    rescaledTime_ofRates_physicalTime cl hcω σ
  have hmono : StrictMono D.physicalTime := physicalTime_ofRates_strictMono cl hcω
  have hL (σ : ℝ) : 0 < D.spatialScale σ := spatialScale_ofRates_pos hl₀ cl cω σ
  have hLx {σ : ℝ} {x : ℝ^2} (hx : 0 ≤ x 1) : 0 ≤ ((D.spatialScale σ)⁻¹ • x) 1 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_pos.2 (hL σ)).le hx
  have hω (σ : ℝ) (y : ℝ^2) : (reconstructedFields D R).vorticity y (D.physicalTime σ) =
      (D.vorticityScale σ)⁻¹ * R.vorticity ((D.spatialScale σ)⁻¹ • y) σ := by
    simp only [reconstructedFields, hinv]
  have hθ (σ : ℝ) (y : ℝ^2) : (reconstructedFields D R).temperature y (D.physicalTime σ) =
      (D.temperatureScale σ)⁻¹ * R.temperature ((D.spatialScale σ)⁻¹ • y) σ := by
    simp only [reconstructedFields, hinv]
  have hψ (σ : ℝ) (y : ℝ^2) : (reconstructedFields D R).streamFunction y (D.physicalTime σ) =
      D.spatialScale σ ^ 2 / D.vorticityScale σ *
        R.streamFunction ((D.spatialScale σ)⁻¹ • y) σ := by
    simp only [reconstructedFields, hinv]
  refine ⟨hclass, ?_, fun a b hab ↦ ?_⟩
  · rintro s ⟨σ, hσ, rfl⟩ x hx
    have hcm (c : ℝ) (g : ℝ^2 → ℝ) (z : ℝ^2) :
        GreenFunction.halfSpaceGreenPotential (fun y ↦ c * g y) z =
          c * GreenFunction.halfSpaceGreenPotential g z := by
      simp only [GreenFunction.halfSpaceGreenPotential, ← integral_const_mul]
      congr 1
      funext y
      ring
    have hdil := GreenFunction.halfSpaceGreenPotential_comp_smul (inv_pos.2 (hL σ))
      (fun z ↦ R.vorticity z σ) x
    have hGx := hstream σ hσ _ (hLx (σ := σ) hx)
    beta_reduce at hdil hGx
    rw [hψ, hGx, funext (hω σ), hcm, hdil, inv_pow, inv_inv]
    ring
  · rcases lt_or_ge b a with hba | hab'
    · exact ⟨0, fun t ht ↦ absurd (ht.1.trans ht.2) (not_le.2 hba)⟩
    obtain ⟨σa, -, ha⟩ := hab ⟨le_rfl, hab'⟩
    obtain ⟨σb, -, hb⟩ := hab ⟨hab', le_rfl⟩
    have hIcc {σ : ℝ} (hσ : D.physicalTime σ ∈ Icc a b) : σ ∈ Icc σa σb :=
      ⟨hmono.le_iff_le.1 (by rw [ha]; exact hσ.1), hmono.le_iff_le.1 (by rw [hb]; exact hσ.2)⟩
    have hsub : Icc σa σb ⊆ J := by
      intro σ hσ
      obtain ⟨τ, hτ, hτσ⟩ := hab (show D.physicalTime σ ∈ Icc a b from
        ⟨by rw [← ha]; exact hmono.monotone hσ.1, by rw [← hb]; exact hmono.monotone hσ.2⟩)
      exact hmono.injective hτσ ▸ hτ
    obtain ⟨R₀, hR₀⟩ := hsupport σa σb hsub
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((contDiff_spatialScale_ofRates cω hcl).continuous.continuousOn (s := Icc σa σb))
    refine ⟨M * max R₀ 0, fun s hs x hx hxR ↦ ?_⟩
    obtain ⟨σ, -, rfl⟩ := hab hs
    have hσ := hIcc hs
    have hLM : D.spatialScale σ ≤ M := by
      have := hM σ hσ
      rw [Real.norm_of_nonneg (hL σ).le] at this
      exact this
    have hfar : R₀ < ‖(D.spatialScale σ)⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hL σ)).le, lt_inv_mul_iff₀ (hL σ)]
      calc D.spatialScale σ * R₀ ≤ D.spatialScale σ * max R₀ 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (hL σ).le
        _ ≤ M * max R₀ 0 := mul_le_mul_of_nonneg_right hLM (le_max_right _ _)
        _ < ‖x‖ := hxR
    obtain ⟨h1, h2⟩ := hR₀ σ hσ _ (hLx hx) hfar
    rw [hω, hθ, h1, h2, mul_zero, mul_zero]
    exact ⟨rfl, rfl⟩

/-- The clock of `ofRates l₀ c_l c_ω` with a continuous `c_ω` maps `[0, q)` onto `[0, t(q))`. -/
theorem image_Ico_physicalTime_ofRates {l₀ : ℝ} {cl cω : ℝ → ℝ} (hcω : Continuous cω) {q : ℝ}
    (hq : 0 ≤ q) :
    (ofRates l₀ cl cω).physicalTime '' Ico 0 q = Ico 0 ((ofRates l₀ cl cω).physicalTime q) := by
  have hmono := physicalTime_ofRates_strictMono (l₀ := l₀) cl hcω
  have h0 : (ofRates l₀ cl cω).physicalTime 0 = 0 := physicalTime_ofRates_zero _ _ _
  ext t
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨h0 ▸ hmono.monotone hσ.1, hmono hσ.2⟩
  · intro ht
    obtain ⟨σ, hσ, hTσ⟩ := mem_range_physicalTime_ofRates (l₀ := l₀) (cl := cl) hcω hq
      ⟨ht.1, ht.2.le⟩
    refine ⟨σ, ⟨hσ.1, lt_of_le_of_ne hσ.2 fun h ↦ ?_⟩, hTσ⟩
    rw [h] at hTσ
    exact lt_irrefl _ (hTσ ▸ ht.2)

/-! ### Regularity of the reconstruction -/

section Regularity

open Function

variable {l₀ : ℝ} {cl cω : ℝ → ℝ}

open DynamicRescalingData.InverseChart

/-- The reconstructed vorticity is jointly differentiable at `(y, t(τ))` when the rescaled
vorticity is jointly differentiable at `(C_l(τ)⁻¹ y, τ)`, for continuous rates and `l₀ > 0`. -/
theorem differentiableAt_reconstructedFields_vorticity (hl₀ : 0 < l₀) (hcl : Continuous cl)
    (hcω : Continuous cω) {R : VorticityStreamFields} {y : ℝ^2} {τ : ℝ}
    (hf : DifferentiableAt ℝ (uncurry R.vorticity)
      (((ofRates l₀ cl cω).spatialScale τ)⁻¹ • y, τ)) :
    DifferentiableAt ℝ (uncurry (reconstructedFields (ofRates l₀ cl cω) R).vorticity)
      (y, (ofRates l₀ cl cω).physicalTime τ) :=
  differentiableAt_undo hl₀ hcl hcω (contDiff_vorticityScale_ofRates (l₀ := l₀) cl hcω)
    (fun τ ↦ (vorticityScale_ofRates_pos cl cω τ).ne') hf

/-- The reconstructed temperature is jointly differentiable at `(y, t(τ))` when the rescaled
temperature is jointly differentiable at `(C_l(τ)⁻¹ y, τ)`, for continuous rates and `l₀ > 0`. -/
theorem differentiableAt_reconstructedFields_temperature (hl₀ : 0 < l₀) (hcl : Continuous cl)
    (hcω : Continuous cω) {R : VorticityStreamFields} {y : ℝ^2} {τ : ℝ}
    (hf : DifferentiableAt ℝ (uncurry R.temperature)
      (((ofRates l₀ cl cω).spatialScale τ)⁻¹ • y, τ)) :
    DifferentiableAt ℝ (uncurry (reconstructedFields (ofRates l₀ cl cω) R).temperature)
      (y, (ofRates l₀ cl cω).physicalTime τ) :=
  differentiableAt_undo hl₀ hcl hcω (contDiff_temperatureScale_ofRates (l₀ := l₀) hcl hcω)
    (fun τ ↦ (temperatureScale_ofRates_pos hl₀ cl cω τ).ne') hf

/-- **Undoing a dynamic rescaling keeps classical regularity.** For continuous rates and
`l₀ > 0`, if the vorticity and the temperature of `R` are `C¹` within `ℝ² × U` and jointly
differentiable at every point of `ℝ² × U`, and its stream functions at the times of `U` are `C²`,
then the reconstruction has classical regularity on the physical times `t(U)`. No equation is
used: the reconstruction of a solution of another system (the Euler system near the wall) is
regular as well. -/
theorem hasClassicalVorticityStreamRegularityOn_reconstructedFields (hl₀ : 0 < l₀)
    (hcl : Continuous cl) (hcω : Continuous cω) {R : VorticityStreamFields} {U : Set ℝ}
    (hω : ContDiffOn ℝ 1 (uncurry R.vorticity) (univ ×ˢ U))
    (hθ : ContDiffOn ℝ 1 (uncurry R.temperature) (univ ×ˢ U))
    (hωAt : ∀ τ ∈ U, ∀ x, DifferentiableAt ℝ (uncurry R.vorticity) (x, τ))
    (hθAt : ∀ τ ∈ U, ∀ x, DifferentiableAt ℝ (uncurry R.temperature) (x, τ))
    (hψ : ∀ τ ∈ U, ContDiff ℝ 2 (fun x ↦ R.streamFunction x τ)) :
    HasClassicalVorticityStreamRegularityOn (reconstructedFields (ofRates l₀ cl cω) R)
      ((ofRates l₀ cl cω).physicalTime '' U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact contDiffOn_undo hl₀ hcl hcω (contDiff_vorticityScale_ofRates (l₀ := l₀) cl hcω)
      (fun τ ↦ (vorticityScale_ofRates_pos cl cω τ).ne') hω
  · exact contDiffOn_undo hl₀ hcl hcω (contDiff_temperatureScale_ofRates (l₀ := l₀) hcl hcω)
      (fun τ ↦ (temperatureScale_ofRates_pos hl₀ cl cω τ).ne') hθ
  · rintro y _ ⟨τ, hτ, rfl⟩
    exact (differentiableAt_reconstructedFields_vorticity hl₀ hcl hcω (hωAt τ hτ _)).comp _
      (by fun_prop)
  · rintro y _ ⟨τ, hτ, rfl⟩
    exact (differentiableAt_reconstructedFields_temperature hl₀ hcl hcω (hθAt τ hτ _)).comp _
      (by fun_prop)
  · rintro _ ⟨τ, hτ, rfl⟩
    simp only [reconstructedFields, rescaledTime_ofRates_physicalTime cl hcω]
    exact contDiff_const.mul ((hψ τ hτ).comp (contDiff_const_smul _))

end Regularity

end Boussinesq.BoundaryBlowup
