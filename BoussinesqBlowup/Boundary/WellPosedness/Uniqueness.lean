/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.WellPosedness.Existence
public import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.Inverse
public import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.ClockUniqueness
import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.Dilation

/-!
# Uniqueness for the well-posedness interface, and the interface itself

## Motivation

Is the solution of the dynamic rescaling equations with the normalization (2.9) determined by
its data, although its scaling rates are part of the unknown? (step 1 of the outline, the local
theory; question `bb-steps`)

## The idea

A solution `sol` of the normalized class on `[0, T)` with continuous rates `c_l`, `c_ω` undoes its
dynamic rescaling on `[0, q] ⊂ [0, T)`: with the rates extended from `[0, q]` to the line by
constants (`clampedRescaling`) and the fields reflected across `τ = 0`, the reconstructed physical
fields (`reconstruction`) are a solution of the half-plane system on `[0, t(q))` in the class of
`Boussinesq.HalfPlane.IsSolutionOn` (Green stream function, bounded supports), with the initial
data of `sol`. The normalization (2.9) expresses the rates through the origin jets of the
physical solution, `c_l = C_ω a(t)` and `c_ω = C_ω b(t)`.

For two solutions with the same data, forward uniqueness of the half-plane system makes the
physical solutions agree on the closed half-plane up to the smaller physical end time, so their
origin jets and the functions `a`, `b` agree there; the clocks then agree
(`DynamicRescalingData.eqOn_physicalTime_vorticityScale_ofRates`), hence also the dilation rates,
the spatial scales and the rescaled solutions. With the existence theorem of
`WellPosedness/Existence.lean` this proves `WellPosedness`.

Uniqueness holds across regularity classes (`C^{k,α}` against `C^{k',α'}`, `k, k' ≥ 2`), so a
solution agrees on the closed half-plane with the solutions of every higher order from the same
data; its slices are then smooth there.

## Main results

* `clampedRescaling`, `reconstruction`: the rescaling with the rates of a solution on `[0, q]`
  extended by constants, and the physical fields reconstructed with it (definitions).
* `isSolutionOn_reconstruction`, `hasDataAt_reconstruction`: the reconstruction is a solution of
  the half-plane system on `[0, t(q))` with the data of `sol` (all solutions of the normalized
  class that are admissible of order `k ≥ 2`).
* `rates_reconstruction`: `c_l = C_ω a(t)` and `c_ω = C_ω b(t)` on `[0, q]`.
* `physicalRates_eq_of_eqOn`: fields that agree on the closed half-plane at a time have the same
  normalization rates at that time.
* `eq_of_normalizedRescaledSolutionOn`: two admissible solutions of the normalized class with the
  same data agree on the closed upper half-plane at every common time (all orders `k, k' ≥ 2`).
* `wellPosedness`: `WellPosedness` holds.
* `contDiffOn_slices_of_forall_admissible`: if the data have solutions of every order on a life
  span at least `T`, every solution on `[0, T)` from these data has slices smooth on the closed
  upper half-plane.

## Relations

`WellPosedness` is stated in `Interfaces/WellPosedness.lean`; existence is
`exists_normalizedSolution` of `WellPosedness/Existence.lean`. The half-plane system, its forward
uniqueness (`HalfPlane.IsSolutionOn.eq_of_hasDataAt`), the dynamic rescaling and its inverse are
of PDEAtlas. The identification of the stream function is
`IsHalfPlaneStream.eqOn_halfSpaceGreenPotential` (`Stream/HalfPlaneStream.lean`).

`Stability/FiniteRankStability.lean` uses `wellPosedness` in step 1 of the outline, and
`Blowup/FiniteTime.lean` uses `contDiffOn_slices_of_forall_admissible` for the smoothness of the
blowup solution.

## What stays open

Nothing in this module. The interface does not state continuous dependence on the data, nor
that the life span is maximal.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory PDE.Common IncompressibleFlow
open scoped ENNReal NNReal Topology

open PDE (contDiff_const_mul_comp_smul partialDeriv_eq_of_eqOn_halfSpace
  partialDeriv_partialDeriv_eq_of_eqOn_halfSpace)

namespace Boussinesq.BoundaryBlowup

open HalfPlane (lifeSpan continuationIntegral)
open DynamicRescalingData

set_option linter.missingDocs true

/-- The dynamic rescaling with the rates of a solution on `[0, q]`, extended to the line by their
values at the ends of `[0, q]`. -/
def clampedRescaling (cl cω : ℝ → ℝ) (q : ℝ) : DynamicRescalingData :=
  ofRates 1 (fun σ ↦ cl (max 0 (min σ q))) (fun σ ↦ cω (max 0 (min σ q)))

/-- The physical fields of a rescaled solution on `[0, q]`: the reconstruction under
`clampedRescaling` of the fields reflected across `τ = 0`. -/
def reconstruction (sol : VorticityStreamFields) (cl cω : ℝ → ℝ) (q : ℝ) : VorticityStreamFields :=
  reconstructedFields (clampedRescaling cl cω q) sol.reflectTimeZero

/-- For `q ≥ 0` the clamped time `max 0 (min σ q)` lies in `[0, q]`. -/
theorem clamp_mem {q : ℝ} (hq : 0 ≤ q) (σ : ℝ) : max 0 (min σ q) ∈ Icc 0 q :=
  ⟨le_max_left _ _, max_le hq (min_le_right _ _)⟩

/-- Clamping does not change a time of `[0, q]`. -/
theorem clamp_eq {q σ : ℝ} (hσ : σ ∈ Icc 0 q) : max 0 (min σ q) = σ := by
  rw [min_eq_left hσ.2, max_eq_right hσ.1]

/-- Rates continuous on `[0, q]` extend to continuous rates on the line. -/
theorem continuous_clamp {c : ℝ → ℝ} {q : ℝ} (hq : 0 ≤ q) (hc : ContinuousOn c (Icc 0 q)) :
    Continuous (fun σ ↦ c (max 0 (min σ q))) :=
  hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) (clamp_mem hq)

section Reconstruction

variable {k : ℕ} {α : ℝ≥0} {sol : VorticityStreamFields} {cl cω cθ : ℝ → ℝ} {T : ℝ≥0∞}
  {q : ℝ} (hsol : IsNormalizedRescaledSolutionOn sol cl cω cθ (lifeSpan T)) (hq : 0 < q)
  (hqT : q ∈ lifeSpan T)
include hsol hq hqT

/-- The clamped dilation rate is continuous. -/
theorem continuous_clampedSpatialRate : Continuous (fun σ ↦ cl (max 0 (min σ q))) :=
  continuous_clamp hq.le (hsol.spatialRate_continuousOn.mono (HalfPlane.Icc_subset_lifeSpan hqT))

/-- The clamped vorticity rate is continuous. -/
theorem continuous_clampedVorticityRate : Continuous (fun σ ↦ cω (max 0 (min σ q))) :=
  continuous_clamp hq.le
    (hsol.vorticityRate_continuousOn.mono (HalfPlane.Icc_subset_lifeSpan hqT))

/-- The clock of the clamped rescaling maps `[0, q)` onto `[0, t(q))`. -/
theorem physicalTime_clampedRescaling_image :
    (clampedRescaling cl cω q).physicalTime '' Ico 0 q =
      Ico 0 ((clampedRescaling cl cω q).physicalTime q) := by
  have hcω := continuous_clampedVorticityRate hsol hq hqT
  have hmono := physicalTime_ofRates_strictMono (l₀ := 1) (fun σ ↦ cl (max 0 (min σ q))) hcω
  have h0 : (clampedRescaling cl cω q).physicalTime 0 = 0 := physicalTime_ofRates_zero _ _ _
  ext t
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨h0 ▸ hmono.monotone hσ.1, hmono hσ.2⟩
  · intro ht
    obtain ⟨σ, hσ, hTσ⟩ := mem_range_physicalTime_ofRates (l₀ := 1) hcω hq.le ⟨ht.1, ht.2.le⟩
    refine ⟨σ, ⟨hσ.1, lt_of_le_of_ne hσ.2 fun h ↦ ?_⟩, hTσ⟩
    rw [h] at hTσ
    exact (lt_irrefl _ (hTσ ▸ ht.2))

/-- **The reconstruction is classical.** -/
theorem isClassical_reconstruction :
    IsClassicalVorticityStreamSolutionOn (reconstruction sol cl cω q)
      (Ico 0 ((clampedRescaling cl cω q).physicalTime q)) := by
  rw [← physicalTime_clampedRescaling_image hsol hq hqT]
  have hsub : Ico 0 q ⊆ lifeSpan T :=
    Ico_subset_Icc_self.trans (HalfPlane.Icc_subset_lifeSpan hqT)
  have hreg := hsol.regularity
  have hω1 : ContDiffOn ℝ 1 (Function.uncurry sol.vorticity) (univ ×ˢ Ico 0 q) :=
    hreg.vorticity_contDiffOn.mono (prod_mono subset_rfl hsub)
  have hθ1 : ContDiffOn ℝ 1 (Function.uncurry sol.temperature) (univ ×ˢ Ico 0 q) :=
    hreg.temperature_contDiffOn.mono (prod_mono subset_rfl hsub)
  have hωd := hω1.differentiableOn (by norm_num)
  have hθd := hθ1.differentiableOn (by norm_num)
  have hslice {f : ℝ^2 → ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) :
      (fun y ↦ PDE.Analysis.reflectTimeZero f y τ) = fun y ↦ f y τ :=
    funext fun _ ↦ PDE.Analysis.reflectTimeZero_of_nonneg f hτ
  have hcl {τ : ℝ} (hτ : τ ∈ Ico 0 q) : cl (max 0 (min τ q)) = cl τ := by
    rw [clamp_eq ⟨hτ.1, hτ.2.le⟩]
  have hcw {τ : ℝ} (hτ : τ ∈ Ico 0 q) : cω (max 0 (min τ q)) = cω τ := by
    rw [clamp_eq ⟨hτ.1, hτ.2.le⟩]
  have hV {τ : ℝ} (hτ : τ ∈ Ico 0 q) :
      (fun y ↦ rescaledTransportVelocity sol.reflectTimeZero
        (fun σ ↦ cl (max 0 (min σ q))) y τ) = fun y ↦ rescaledTransportVelocity sol cl y τ := by
    funext y
    simp only [rescaledTransportVelocity, hcl hτ]
    rfl
  refine isClassicalVorticityStreamSolutionOn_reconstructedFields one_pos
    (continuous_clampedSpatialRate hsol hq hqT) (continuous_clampedVorticityRate hsol hq hqT)
    (hω1.congr fun p hp ↦ PDE.Analysis.reflectTimeZero_of_nonneg _ hp.2.1)
    (hθ1.congr fun p hp ↦ PDE.Analysis.reflectTimeZero_of_nonneg _ hp.2.1)
    (fun τ hτ x ↦ PDE.Analysis.differentiableAt_reflectTimeZero_of_Ico hωd hτ)
    (fun τ hτ x ↦ PDE.Analysis.differentiableAt_reflectTimeZero_of_Ico hθd hτ)
    (fun τ hτ ↦ hreg.streamFunction_spatial_contDiff (hsub hτ)) ⟨fun τ hτ x hx ↦ ?_,
      fun τ hτ x hx ↦ ?_⟩ (fun x τ hx hτ ↦ ?_) fun x₁ τ hτ ↦ ?_
  · have heq := hsol.equations.1 (hsub hτ) hx
    change deriv (PDE.Analysis.reflectTimeZero sol.vorticity x) τ +
      PDE.advectiveDerivative (fun y ↦ rescaledTransportVelocity sol.reflectTimeZero
        (fun σ ↦ cl (max 0 (min σ q))) y τ)
        (fun y ↦ PDE.Analysis.reflectTimeZero sol.vorticity y τ) x =
      cω (max 0 (min τ q)) * PDE.Analysis.reflectTimeZero sol.vorticity x τ +
        (∂[(0 : Fin 2)] (fun y ↦ PDE.Analysis.reflectTimeZero sol.temperature y τ)) x
    rw [PDE.Analysis.deriv_reflectTimeZero hτ.1
      (hreg.vorticity_differentiableAt_time (hsub hτ)), hV hτ, hslice hτ.1, hslice hτ.1,
      PDE.Analysis.reflectTimeZero_of_nonneg _ hτ.1, hcw hτ]
    exact heq
  · have heq := hsol.equations.2 (hsub hτ) hx
    have hθr := (hsol.normalization τ (hsub hτ)).temperature_rate_eq
    change deriv (PDE.Analysis.reflectTimeZero sol.temperature x) τ +
      PDE.advectiveDerivative (fun y ↦ rescaledTransportVelocity sol.reflectTimeZero
        (fun σ ↦ cl (max 0 (min σ q))) y τ)
        (fun y ↦ PDE.Analysis.reflectTimeZero sol.temperature y τ) x =
      (cl (max 0 (min τ q)) + 2 * cω (max 0 (min τ q))) *
        PDE.Analysis.reflectTimeZero sol.temperature x τ
    rw [PDE.Analysis.deriv_reflectTimeZero hτ.1
      (hreg.temperature_differentiableAt_time (hsub hτ)), hV hτ, hslice hτ.1,
      PDE.Analysis.reflectTimeZero_of_nonneg _ hτ.1, hcl hτ, hcw hτ, ← hθr]
    exact heq
  · change -PDE.laplacian (fun y ↦ sol.streamFunction y τ) x =
      PDE.Analysis.reflectTimeZero sol.vorticity x τ
    rw [PDE.Analysis.reflectTimeZero_of_nonneg _ hτ.1]
    exact (hsol.stream τ (hsub hτ)).poisson x hx
  · exact (hsol.stream τ (hsub hτ)).boundary x₁

/-- The inverse clock of the clamped rescaling. -/
theorem rescaledTime_clampedRescaling (σ : ℝ) :
    (clampedRescaling cl cω q).rescaledTime ((clampedRescaling cl cω q).physicalTime σ) = σ :=
  rescaledTime_ofRates_physicalTime _ (continuous_clampedVorticityRate hsol hq hqT) σ

/-- The spatial scale of the clamped rescaling is continuous. -/
theorem continuous_spatialScale_clampedRescaling :
    Continuous (clampedRescaling cl cω q).spatialScale :=
  (contDiff_spatialScale_ofRates _ (continuous_clampedSpatialRate hsol hq hqT)).continuous

/-- The reconstructed vorticity at the physical time of `σ ≥ 0` is the rescaled vorticity at `σ`
with the amplitude and the dilation undone. -/
theorem reconstruction_vorticity {σ : ℝ} (hσ : 0 ≤ σ) (y : ℝ^2) :
    (reconstruction sol cl cω q).vorticity y ((clampedRescaling cl cω q).physicalTime σ) =
      ((clampedRescaling cl cω q).vorticityScale σ)⁻¹ *
        sol.vorticity (((clampedRescaling cl cω q).spatialScale σ)⁻¹ • y) σ := by
  simp only [reconstruction, reconstructedFields, rescaledTime_clampedRescaling hsol hq hqT σ,
    sol.reflectTimeZero_vorticity hσ]

/-- The reconstructed temperature at the physical time of `σ ≥ 0`. -/
theorem reconstruction_temperature {σ : ℝ} (hσ : 0 ≤ σ) (y : ℝ^2) :
    (reconstruction sol cl cω q).temperature y ((clampedRescaling cl cω q).physicalTime σ) =
      ((clampedRescaling cl cω q).temperatureScale σ)⁻¹ *
        sol.temperature (((clampedRescaling cl cω q).spatialScale σ)⁻¹ • y) σ := by
  simp only [reconstruction, reconstructedFields, rescaledTime_clampedRescaling hsol hq hqT σ,
    sol.reflectTimeZero_temperature hσ]

/-- The reconstructed stream function at the physical time of `σ`. -/
theorem reconstruction_streamFunction (σ : ℝ) (y : ℝ^2) :
    (reconstruction sol cl cω q).streamFunction y ((clampedRescaling cl cω q).physicalTime σ) =
      (clampedRescaling cl cω q).spatialScale σ ^ 2 / (clampedRescaling cl cω q).vorticityScale σ *
        sol.streamFunction (((clampedRescaling cl cω q).spatialScale σ)⁻¹ • y) σ := by
  simp only [reconstruction, reconstructedFields, rescaledTime_clampedRescaling hsol hq hqT σ]
  rfl

/-- **The reconstruction is a solution of the half-plane system** in the class of
`Boussinesq.HalfPlane.IsSolutionOn` on `[0, t(q))`: classical, with the Green stream function
on the closed half-plane and supports bounded uniformly in time. Uniqueness of the rescaled
solutions is reduced to that of the physical system through it. Proof: undoing a dynamic
rescaling gives a classical solution; the stream function is a dilation of a half-plane stream
function, hence the Green stream function; the supports are dilations of bounded supports with
scales bounded on `[0, q]`. -/
theorem isSolutionOn_reconstruction (hk : 2 ≤ k)
    (hadm : ∀ t ∈ lifeSpan T, IsAdmissibleAt k α sol t) :
    HalfPlane.IsSolutionOn (reconstruction sol cl cω q)
      (Ico 0 ((clampedRescaling cl cω q).physicalTime q)) := by
  have himage := physicalTime_clampedRescaling_image hsol hq hqT
  have hsub : Ico 0 q ⊆ lifeSpan T :=
    Ico_subset_Icc_self.trans (HalfPlane.Icc_subset_lifeSpan hqT)
  have hL (σ : ℝ) : 0 < (clampedRescaling cl cω q).spatialScale σ :=
    spatialScale_ofRates_pos one_pos _ _ σ
  have hLx {σ : ℝ} {x : ℝ^2} (hx : 0 ≤ x 1) :
      0 ≤ (((clampedRescaling cl cω q).spatialScale σ)⁻¹ • x) 1 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_pos.2 (hL σ)).le hx
  refine ⟨isClassical_reconstruction hsol hq hqT, fun s hs x hx ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [← himage] at hs
    obtain ⟨σ, hσ, rfl⟩ := hs
    have hadmσ := hadm σ (hsub hσ)
    have hG := (hsol.stream σ (hsub hσ)).eqOn_halfSpaceGreenPotential
      (hadmσ.vorticity_holder.1.of_le (by exact_mod_cast (show 2 ≤ k by omega)))
      hadmσ.vorticity_compact hadmσ.symmetric.vorticity_odd
    have hω : (fun y ↦ (reconstruction sol cl cω q).vorticity y
        ((clampedRescaling cl cω q).physicalTime σ)) = fun y ↦
          ((clampedRescaling cl cω q).vorticityScale σ)⁻¹ *
            sol.vorticity (((clampedRescaling cl cω q).spatialScale σ)⁻¹ • y) σ :=
      funext (reconstruction_vorticity hsol hq hqT hσ.1)
    have hcm (c : ℝ) (g : ℝ^2 → ℝ) (z : ℝ^2) :
        GreenFunction.halfSpaceGreenPotential (fun y ↦ c * g y) z =
          c * GreenFunction.halfSpaceGreenPotential g z := by
      simp only [GreenFunction.halfSpaceGreenPotential, ← integral_const_mul]
      congr 1
      funext y
      ring
    have hdil := GreenFunction.halfSpaceGreenPotential_comp_smul (inv_pos.2 (hL σ))
      (fun z ↦ sol.vorticity z σ) x
    have hGx := hG (hLx (σ := σ) hx)
    beta_reduce at hdil hGx
    rw [reconstruction_streamFunction hsol hq hqT, hGx, hω, hcm, hdil, inv_pow, inv_inv]
    ring
  · obtain ⟨R₀, hR₀⟩ := hsol.support 0 q (HalfPlane.Icc_subset_lifeSpan hqT)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_spatialScale_clampedRescaling hsol hq hqT).continuousOn (s := Icc 0 q))
    refine ⟨M * max R₀ 0, fun s hs x hx hxR ↦ ?_⟩
    have hs' := hab hs
    rw [← himage] at hs'
    obtain ⟨σ, hσ, rfl⟩ := hs'
    have hLM : (clampedRescaling cl cω q).spatialScale σ ≤ M := by
      have := hM σ (Ico_subset_Icc_self hσ)
      rw [Real.norm_of_nonneg (hL σ).le] at this
      exact this
    have hfar : R₀ < ‖((clampedRescaling cl cω q).spatialScale σ)⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hL σ)).le, lt_inv_mul_iff₀ (hL σ)]
      calc (clampedRescaling cl cω q).spatialScale σ * R₀
          ≤ (clampedRescaling cl cω q).spatialScale σ * max R₀ 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (hL σ).le
        _ ≤ M * max R₀ 0 := mul_le_mul_of_nonneg_right hLM (le_max_right _ _)
        _ < ‖x‖ := hxR
    obtain ⟨h1, h2⟩ := hR₀ σ (Ico_subset_Icc_self hσ) _ (hLx hx) hfar
    rw [reconstruction_vorticity hsol hq hqT hσ.1, reconstruction_temperature hsol hq hqT hσ.1,
      h1, h2, mul_zero, mul_zero]
    exact ⟨rfl, rfl⟩

/-- The reconstruction starts from the data of the rescaled solution. -/
theorem hasDataAt_reconstruction {ω₀ θ₀ : ℝ^2 → ℝ} (hd : HasInitialData sol ω₀ θ₀) :
    HalfPlane.HasDataAt (reconstruction sol cl cω q) 0 ω₀ θ₀ := by
  intro x hx
  have hcω := continuous_clampedVorticityRate hsol hq hqT
  have h1 := reconstructedFields_vorticity_zero (l₀ := 1) (cl := fun σ ↦ cl (max 0 (min σ q)))
    hcω sol.reflectTimeZero x
  have h2 := reconstructedFields_temperature_zero (l₀ := 1) (cl := fun σ ↦ cl (max 0 (min σ q)))
    hcω sol.reflectTimeZero x
  simp only [inv_one, one_smul, one_mul] at h1 h2
  change (reconstructedFields (ofRates 1 _ _) sol.reflectTimeZero).vorticity x 0 = ω₀ x ∧
    (reconstructedFields (ofRates 1 _ _) sol.reflectTimeZero).temperature x 0 = θ₀ x
  rw [h1, h2, sol.reflectTimeZero_vorticity le_rfl, sol.reflectTimeZero_temperature le_rfl]
  exact hd x hx

/-- The clock of the clamped rescaling is strictly increasing. -/
theorem strictMono_physicalTime_clampedRescaling :
    StrictMono (clampedRescaling cl cω q).physicalTime :=
  physicalTime_ofRates_strictMono _ (continuous_clampedVorticityRate hsol hq hqT)

/-- The reconstructed vorticity slices at the physical times of `[0, q]` are `C¹`. -/
theorem contDiff_reconstruction_vorticity {σ : ℝ} (hσ : σ ∈ Icc 0 q) :
    ContDiff ℝ 1 (fun y ↦ (reconstruction sol cl cω q).vorticity y
      ((clampedRescaling cl cω q).physicalTime σ)) := by
  rw [funext (reconstruction_vorticity hsol hq hqT hσ.1)]
  exact contDiff_const_mul_comp_smul
    (hsol.regularity.vorticity_spatial_contDiff (HalfPlane.Icc_subset_lifeSpan hqT hσ)) _ _

/-- The reconstructed temperature slices at the physical times of `[0, q]` are `C²`. -/
theorem contDiff_reconstruction_temperature (hk : 2 ≤ k)
    (hadm : ∀ t ∈ lifeSpan T, IsAdmissibleAt k α sol t) {σ : ℝ} (hσ : σ ∈ Icc 0 q) :
    ContDiff ℝ 2 (fun y ↦ (reconstruction sol cl cω q).temperature y
      ((clampedRescaling cl cω q).physicalTime σ)) := by
  rw [funext (reconstruction_temperature hsol hq hqT hσ.1)]
  exact contDiff_const_mul_comp_smul
    ((hadm σ (HalfPlane.Icc_subset_lifeSpan hqT hσ)).temperature_holder.1.of_le
      (by exact_mod_cast (show 2 ≤ k + 1 by omega))) _ _

/-- The reconstructed stream function slices at the physical times of `[0, q]` are `C²`. -/
theorem contDiff_reconstruction_streamFunction {σ : ℝ} (hσ : σ ∈ Icc 0 q) :
    ContDiff ℝ 2 (fun y ↦ (reconstruction sol cl cω q).streamFunction y
      ((clampedRescaling cl cω q).physicalTime σ)) := by
  rw [funext (reconstruction_streamFunction hsol hq hqT σ)]
  exact contDiff_const_mul_comp_smul
    (hsol.regularity.streamFunction_spatial_contDiff (HalfPlane.Icc_subset_lifeSpan hqT hσ)) _ _

/-- **The rates of the rescaled solution are the normalization rates of its reconstruction**:
`c_l(σ) = C_ω(σ) a(t(σ))` and `c_ω(σ) = C_ω(σ) b(t(σ))` on `[0, q]`, with
`a = 2 θ_xx(0)/ω_x(0)` and `b = θ_xx(0)/ω_x(0) + u_x(0)` of the reconstruction. So the rates are
functions of the physical solution. Proof: the normalization (2.9) of the rescaled solution,
written with the origin jets of the reconstruction. -/
theorem rates_reconstruction (hk : 2 ≤ k) (hadm : ∀ t ∈ lifeSpan T, IsAdmissibleAt k α sol t)
    {σ : ℝ} (hσ : σ ∈ Icc 0 q) :
    cl σ = (clampedRescaling cl cω q).vorticityScale σ *
        physicalSpatialRate (reconstruction sol cl cω q)
          ((clampedRescaling cl cω q).physicalTime σ) ∧
      cω σ = (clampedRescaling cl cω q).vorticityScale σ *
        physicalVorticityRate (reconstruction sol cl cω q)
          ((clampedRescaling cl cω q).physicalTime σ) := by
  have hσT : σ ∈ lifeSpan T := HalfPlane.Icc_subset_lifeSpan hqT hσ
  have hcl := continuous_clampedSpatialRate hsol hq hqT
  have hcω := continuous_clampedVorticityRate hsol hq hqT
  have hn := hsol.normalization σ hσT
  have hR : dynamicallyRescaledFields (clampedRescaling cl cω q) (reconstruction sol cl cω q) =
      sol.reflectTimeZero :=
    dynamicallyRescaledFields_reconstructedFields one_pos hcω sol.reflectTimeZero
  have e1 : vorticityXAtOrigin sol.reflectTimeZero σ = vorticityXAtOrigin sol σ := by
    simp only [vorticityXAtOrigin, sol.reflectTimeZero_vorticity hσ.1]
  have e2 : temperatureXXAtOrigin sol.reflectTimeZero σ = temperatureXXAtOrigin sol σ := by
    simp only [temperatureXXAtOrigin, sol.reflectTimeZero_temperature hσ.1]
  have e3 : tangentialVelocityXAtOrigin sol.reflectTimeZero σ = tangentialVelocityXAtOrigin sol σ :=
    rfl
  have hn' : SatisfiesRescalingNormalizationAt
      (dynamicallyRescaledFields (clampedRescaling cl cω q) (reconstruction sol cl cω q))
      cl cω cθ σ := by
    rw [hR]
    exact
      { vorticity_x_at_origin_ne_zero := e1 ▸ hn.vorticity_x_at_origin_ne_zero
        spatial_rate_eq := by rw [e1, e2]; exact hn.spatial_rate_eq
        vorticity_rate_eq := by rw [e3]; exact hn.vorticity_rate_eq
        temperature_rate_eq := hn.temperature_rate_eq }
  refine rates_eq_of_normalization _ _ σ hn' (vorticityScale_ofRates_pos _ _ σ).ne'
    (spatialScale_ofRates_pos one_pos _ _ σ).ne'
    (satisfiesDynamicRescalingLawsAt_ofRates one_pos hcl hcω σ).sourceScale_eq
    ((contDiff_reconstruction_vorticity hsol hq hqT hσ).differentiable (by norm_num) 0)
    (contDiff_reconstruction_temperature hsol hq hqT hk hadm hσ)
    (contDiff_reconstruction_streamFunction hsol hq hqT hσ)

/-- The slices of the reconstruction at the physical times `[0, t(q))`: `C¹` vorticity, `C²`
temperature and `C²` stream function. -/
theorem contDiff_reconstruction (hk : 2 ≤ k) (hadm : ∀ t ∈ lifeSpan T, IsAdmissibleAt k α sol t)
    {s : ℝ} (hs : s ∈ Ico 0 ((clampedRescaling cl cω q).physicalTime q)) :
    ContDiff ℝ 1 (fun y ↦ (reconstruction sol cl cω q).vorticity y s) ∧
      ContDiff ℝ 2 (fun y ↦ (reconstruction sol cl cω q).temperature y s) ∧
      ContDiff ℝ 2 (fun y ↦ (reconstruction sol cl cω q).streamFunction y s) := by
  rw [← physicalTime_clampedRescaling_image hsol hq hqT] at hs
  obtain ⟨σ, hσ, rfl⟩ := hs
  exact ⟨contDiff_reconstruction_vorticity hsol hq hqT (Ico_subset_Icc_self hσ),
    contDiff_reconstruction_temperature hsol hq hqT hk hadm (Ico_subset_Icc_self hσ),
    contDiff_reconstruction_streamFunction hsol hq hqT (Ico_subset_Icc_self hσ)⟩

end Reconstruction

/-- Two fields whose vorticity, temperature and stream function agree on the closed half-plane at
time `s`, with `C¹` vorticity and `C²` temperature and stream function slices, have the same
normalization rates `2 θ_xx(0)/ω_x(0)` and `θ_xx(0)/ω_x(0) + u_x(0)` at `s`. -/
theorem physicalRates_eq_of_eqOn {P P' : VorticityStreamFields} {s : ℝ}
    (hP : ContDiff ℝ 1 (fun y ↦ P.vorticity y s) ∧ ContDiff ℝ 2 (fun y ↦ P.temperature y s) ∧
      ContDiff ℝ 2 (fun y ↦ P.streamFunction y s))
    (hP' : ContDiff ℝ 1 (fun y ↦ P'.vorticity y s) ∧ ContDiff ℝ 2 (fun y ↦ P'.temperature y s) ∧
      ContDiff ℝ 2 (fun y ↦ P'.streamFunction y s))
    (heq : ∀ y : ℝ^2, 0 ≤ y 1 → P.vorticity y s = P'.vorticity y s ∧
      P.temperature y s = P'.temperature y s ∧ P.streamFunction y s = P'.streamFunction y s) :
    physicalSpatialRate P s = physicalSpatialRate P' s ∧
      physicalVorticityRate P s = physicalVorticityRate P' s := by
  have h0 : (0 : ℝ) ≤ (0 : ℝ^2) 1 := le_of_eq (by simp)
  have e1 : vorticityXAtOrigin P s = vorticityXAtOrigin P' s :=
    partialDeriv_eq_of_eqOn_halfSpace 0 1 h0 (hP.1.differentiable (by norm_num) 0)
      (hP'.1.differentiable (by norm_num) 0) fun y hy ↦ (heq y hy).1
  have e2 : temperatureXXAtOrigin P s = temperatureXXAtOrigin P' s :=
    partialDeriv_partialDeriv_eq_of_eqOn_halfSpace 0 0 1 h0 hP.2.1 hP'.2.1
      fun y hy ↦ (heq y hy).2.1
  have e3 : tangentialVelocityXAtOrigin P s = tangentialVelocityXAtOrigin P' s := by
    rw [tangentialVelocityXAtOrigin_eq, tangentialVelocityXAtOrigin_eq,
      partialDeriv_partialDeriv_eq_of_eqOn_halfSpace 0 1 1 h0 hP.2.2 hP'.2.2
        fun y hy ↦ (heq y hy).2.2]
  simp only [physicalSpatialRate, physicalVorticityRate, e1, e2, e3, and_self]

/-- **Uniqueness of admissible solutions of the normalized class.** Two solutions of the
normalized rescaled system with continuous rates and supports bounded uniformly on compact time
intervals, admissible at every time (in possibly different classes `C^{k,α}`, `C^{k',α'}`,
`k, k' ≥ 2`), with the same data agree on the closed upper half-plane at every common time.
Proof: the two reconstructions solve the half-plane system with the same data, so they agree up
to the smaller physical end time; their normalization rates agree, so the clocks, the rates and
the scales of the two rescalings agree on `[0, q]`; undoing the rescaling at `t` gives the
claim. -/
theorem eq_of_normalizedRescaledSolutionOn {k k' : ℕ} {α α' : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ}
    {T T' : ℝ≥0∞} {sol sol' : VorticityStreamFields} {cl cω cθ cl' cω' cθ' : ℝ → ℝ}
    (hk : 2 ≤ k) (hk' : 2 ≤ k') (hsol : IsNormalizedRescaledSolutionOn sol cl cω cθ (lifeSpan T))
    (hd : HasInitialData sol ω₀ θ₀) (hadm : ∀ t ∈ lifeSpan T, IsAdmissibleAt k α sol t)
    (hsol' : IsNormalizedRescaledSolutionOn sol' cl' cω' cθ' (lifeSpan T'))
    (hd' : HasInitialData sol' ω₀ θ₀) (hadm' : ∀ t ∈ lifeSpan T', IsAdmissibleAt k' α' sol' t) :
    ∀ t ∈ lifeSpan (min T T'), ∀ x : ℝ^2, 0 ≤ x 1 →
      sol.vorticity x t = sol'.vorticity x t ∧ sol.temperature x t = sol'.temperature x t := by
  intro t ht x hx
  obtain ⟨q, hq0, htq, hqm⟩ := ENNReal.lt_iff_exists_real_btwn.1 ht.2
  have htq' : t < q := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1).1 htq
  have hq : 0 < q := ht.1.trans_lt htq'
  have hqT : q ∈ lifeSpan T := ⟨hq0, hqm.trans_le (min_le_left _ _)⟩
  have hqT' : q ∈ lifeSpan T' := ⟨hq0, hqm.trans_le (min_le_right _ _)⟩
  set D := clampedRescaling cl cω q with hD
  set D' := clampedRescaling cl' cω' q with hD'
  set P := reconstruction sol cl cω q with hP
  set P' := reconstruction sol' cl' cω' q with hP'
  have hS := isSolutionOn_reconstruction hsol hq hqT hk hadm
  have hS' := isSolutionOn_reconstruction hsol' hq hqT' hk' hadm'
  have hmono := strictMono_physicalTime_clampedRescaling hsol hq hqT
  have hmono' := strictMono_physicalTime_clampedRescaling hsol' hq hqT'
  have hT0 : D.physicalTime 0 = 0 := physicalTime_ofRates_zero _ _ _
  have hT0' : D'.physicalTime 0 = 0 := physicalTime_ofRates_zero _ _ _
  set m := min (D.physicalTime q) (D'.physicalTime q) with hm
  have hm0 : 0 < m := lt_min (hT0 ▸ hmono hq) (hT0' ▸ hmono' hq)
  -- the physical solutions agree up to `m`
  have hIm : Ico 0 m ⊆ Ico 0 (D.physicalTime q) := Ico_subset_Ico_right (min_le_left _ _)
  have hIm' : Ico 0 m ⊆ Ico 0 (D'.physicalTime q) := Ico_subset_Ico_right (min_le_right _ _)
  have hdata : ∀ y : ℝ^2, 0 ≤ y 1 →
      P.vorticity y 0 = P'.vorticity y 0 ∧ P.temperature y 0 = P'.temperature y 0 := by
    intro y hy
    obtain ⟨a1, a2⟩ := hasDataAt_reconstruction hsol hq hqT hd y hy
    obtain ⟨b1, b2⟩ := hasDataAt_reconstruction hsol' hq hqT' hd' y hy
    exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
  have hagree : ∀ s ∈ Ico 0 m, ∀ y : ℝ^2, 0 ≤ y 1 →
      P.vorticity y s = P'.vorticity y s ∧ P.temperature y s = P'.temperature y s :=
    fun s hs y hy ↦ (hS.mono hIm).eq_of_hasDataAt (hS'.mono hIm') ordConnected_Ico ⟨le_rfl, hm0⟩
      hdata hs hs.1 hy
  have heq : ∀ s ∈ Ico 0 m, ∀ y : ℝ^2, 0 ≤ y 1 → P.vorticity y s = P'.vorticity y s ∧
      P.temperature y s = P'.temperature y s ∧ P.streamFunction y s = P'.streamFunction y s := by
    intro s hs y hy
    refine ⟨(hagree s hs y hy).1, (hagree s hs y hy).2, ?_⟩
    rw [hS.stream s (hIm hs) y hy, hS'.stream s (hIm' hs) y hy,
      GreenFunction.halfSpaceGreenPotential_congr fun z hz ↦ (hagree s hs z (le_of_lt hz)).1]
  have hrate : ∀ s ∈ Ico 0 m, physicalSpatialRate P s = physicalSpatialRate P' s ∧
      physicalVorticityRate P s = physicalVorticityRate P' s := fun s hs ↦
    physicalRates_eq_of_eqOn (contDiff_reconstruction hsol hq hqT hk hadm (hIm hs))
      (contDiff_reconstruction hsol' hq hqT' hk' hadm' (hIm' hs)) (heq s hs)
  -- the clocks agree on `[0, q]`
  have hr : ∀ σ ∈ Icc 0 q, cl σ = D.vorticityScale σ * physicalSpatialRate P (D.physicalTime σ) ∧
      cω σ = D.vorticityScale σ * physicalVorticityRate P (D.physicalTime σ) :=
    fun σ hσ ↦ rates_reconstruction hsol hq hqT hk hadm hσ
  have hr' : ∀ σ ∈ Icc 0 q,
      cl' σ = D'.vorticityScale σ * physicalSpatialRate P' (D'.physicalTime σ) ∧
        cω' σ = D'.vorticityScale σ * physicalVorticityRate P' (D'.physicalTime σ) :=
    fun σ hσ ↦ rates_reconstruction hsol' hq hqT' hk' hadm' hσ
  have hclock : ∀ σ ∈ Icc 0 q,
      D.physicalTime σ = D'.physicalTime σ ∧ D.vorticityScale σ = D'.vorticityScale σ :=
    eqOn_physicalTime_vorticityScale_ofRates
    (continuous_clampedVorticityRate hsol hq hqT) (continuous_clampedVorticityRate hsol' hq hqT')
    hq (β₁ := physicalVorticityRate P) (β₂ := physicalVorticityRate P')
    (fun σ hσ ↦ by rw [clamp_eq hσ]; exact (hr σ hσ).2)
    (fun σ hσ ↦ by rw [clamp_eq hσ]; exact (hr' σ hσ).2) fun s hs ↦ (hrate s hs).2
  -- the rates agree on `[0, q)`, hence on `[0, q]`
  have hmem {σ : ℝ} (hσ : σ ∈ Ico 0 q) : D.physicalTime σ ∈ Ico 0 m := by
    refine ⟨hT0 ▸ hmono.monotone hσ.1, lt_min (hmono hσ.2) ?_⟩
    rw [(hclock σ (Ico_subset_Icc_self hσ)).1]
    exact hmono' hσ.2
  have hrates : EqOn cl cl' (Ico 0 q) ∧ EqOn cω cω' (Ico 0 q) := by
    refine ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
    · rw [(hr σ (Ico_subset_Icc_self hσ)).1, (hr' σ (Ico_subset_Icc_self hσ)).1,
        ← (hclock σ (Ico_subset_Icc_self hσ)).1, ← (hclock σ (Ico_subset_Icc_self hσ)).2,
        (hrate _ (hmem hσ)).1]
    · rw [(hr σ (Ico_subset_Icc_self hσ)).2, (hr' σ (Ico_subset_Icc_self hσ)).2,
        ← (hclock σ (Ico_subset_Icc_self hσ)).1, ← (hclock σ (Ico_subset_Icc_self hσ)).2,
        (hrate _ (hmem hσ)).2]
  have hcl : ContinuousOn cl (Icc 0 q) :=
    hsol.spatialRate_continuousOn.mono (HalfPlane.Icc_subset_lifeSpan hqT)
  have hcl' : ContinuousOn cl' (Icc 0 q) :=
    hsol'.spatialRate_continuousOn.mono (HalfPlane.Icc_subset_lifeSpan hqT')
  have hcw : ContinuousOn cω (Icc 0 q) :=
    hsol.vorticityRate_continuousOn.mono (HalfPlane.Icc_subset_lifeSpan hqT)
  have hcw' : ContinuousOn cω' (Icc 0 q) :=
    hsol'.vorticityRate_continuousOn.mono (HalfPlane.Icc_subset_lifeSpan hqT')
  have hclosure : Icc 0 q ⊆ closure (Ico 0 q) := by rw [closure_Ico hq.ne]
  have hl := hrates.1.of_subset_closure hcl hcl' Ico_subset_Icc_self hclosure
  have hw := hrates.2.of_subset_closure hcw hcw' Ico_subset_Icc_self hclosure
  have hDD : D' = D := by
    simp only [hD, hD', clampedRescaling]
    congr 1 <;> funext σ
    · exact (hl (clamp_mem hq.le σ)).symm
    · exact (hw (clamp_mem hq.le σ)).symm
  -- undo the rescaling at `t`
  have htI : t ∈ Ico 0 q := ⟨ht.1, htq'⟩
  have hL : 0 < D.spatialScale t := spatialScale_ofRates_pos one_pos _ _ t
  have hC : 0 < D.vorticityScale t := vorticityScale_ofRates_pos _ _ t
  have hCθ : 0 < D.temperatureScale t := temperatureScale_ofRates_pos one_pos _ _ t
  have hLx : 0 ≤ (D.spatialScale t • x) 1 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hL.le hx
  have hcancel : (D.spatialScale t)⁻¹ • D.spatialScale t • x = x := by
    rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  obtain ⟨e1, e2, -⟩ := heq _ (hmem htI) _ hLx
  have a1 : P.vorticity (D.spatialScale t • x) (D.physicalTime t) =
      (D.vorticityScale t)⁻¹ * sol.vorticity ((D.spatialScale t)⁻¹ • D.spatialScale t • x) t :=
    reconstruction_vorticity hsol hq hqT ht.1 _
  have a2 : P.temperature (D.spatialScale t • x) (D.physicalTime t) =
      (D.temperatureScale t)⁻¹ * sol.temperature ((D.spatialScale t)⁻¹ • D.spatialScale t • x) t :=
    reconstruction_temperature hsol hq hqT ht.1 _
  have b1 : P'.vorticity (D.spatialScale t • x) (D'.physicalTime t) =
      (D'.vorticityScale t)⁻¹ * sol'.vorticity ((D'.spatialScale t)⁻¹ • D.spatialScale t • x) t :=
    reconstruction_vorticity hsol' hq hqT' ht.1 _
  have b2 : P'.temperature (D.spatialScale t • x) (D'.physicalTime t) =
      (D'.temperatureScale t)⁻¹ *
        sol'.temperature ((D'.spatialScale t)⁻¹ • D.spatialScale t • x) t :=
    reconstruction_temperature hsol' hq hqT' ht.1 _
  rw [hDD, hcancel] at b1 b2
  rw [hcancel] at a1 a2
  rw [a1, b1] at e1
  rw [a2, b2] at e2
  exact ⟨mul_left_cancel₀ (inv_ne_zero hC.ne') e1, mul_left_cancel₀ (inv_ne_zero hCθ.ne') e2⟩

/-- **`WellPosedness` holds**: existence from the maximal solution of the half-plane system
(`exists_normalizedSolution`), uniqueness by undoing the rescaling
(`eq_of_normalizedRescaledSolutionOn`). This is the theorem of step 1 of the outline. -/
theorem wellPosedness : WellPosedness where
  exists_solution := exists_normalizedSolution
  unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk _ _ hsol hd hadm hsol' hd' hadm' :=
    eq_of_normalizedRescaledSolutionOn (by omega) (by omega) hsol hd hadm hsol' hd' hadm'

open scoped ContDiff in
/-- **One solution with smooth slices.** If the data have, for every order `n`, a solution of the
normalized class on a life span at least `T` that is admissible of some order `k ≥ n`, then every
solution of the normalized class on `[0, T)` from these data that is admissible of an order
`k₀ ≥ 2` has slices smooth on the closed upper half-plane: it agrees there with the solutions of
every order. The blowup statement asks for a smooth solution. Proof: uniqueness across
regularity classes (`eq_of_normalizedRescaledSolutionOn`). -/
theorem contDiffOn_slices_of_forall_admissible {k₀ : ℕ} {α₀ : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ}
    {T : ℝ≥0∞} {sol : VorticityStreamFields} {cl cω cθ : ℝ → ℝ} (hk₀ : 2 ≤ k₀)
    (hsol : IsNormalizedRescaledSolutionOn sol cl cω cθ (lifeSpan T))
    (hd : HasInitialData sol ω₀ θ₀) (hadm : ∀ t ∈ lifeSpan T, IsAdmissibleAt k₀ α₀ sol t)
    (hall : ∀ n : ℕ, ∃ (k : ℕ) (α : ℝ≥0) (T' : ℝ≥0∞) (sol' : VorticityStreamFields)
      (cl' cω' cθ' : ℝ → ℝ), n ≤ k ∧ T ≤ T' ∧
        IsNormalizedRescaledSolutionOn sol' cl' cω' cθ' (lifeSpan T') ∧
        HasInitialData sol' ω₀ θ₀ ∧ ∀ t ∈ lifeSpan T', IsAdmissibleAt k α sol' t) :
    ∀ t ∈ lifeSpan T, ContDiffOn ℝ ∞ (fun x ↦ sol.vorticity x t) {x | 0 ≤ x 1} ∧
      ContDiffOn ℝ ∞ (fun x ↦ sol.temperature x t) {x | 0 ≤ x 1} := by
  intro t ht
  rw [contDiffOn_infty, contDiffOn_infty, ← forall_and]
  intro n
  obtain ⟨k, α, T', sol', cl', cω', cθ', hnk, hTT', hsol', hd', hadm'⟩ := hall (n + 2)
  have htT' : t ∈ lifeSpan T' := HalfPlane.lifeSpan_mono hTT' ht
  have heq := eq_of_normalizedRescaledSolutionOn hk₀ (by omega) hsol hd hadm hsol' hd' hadm' t
    (by rwa [min_eq_left hTT'])
  have hadmt := hadm' t htT'
  refine ⟨(hadmt.vorticity_holder.1.of_le (by exact_mod_cast (show n ≤ k by omega))).contDiffOn
      |>.congr fun x hx ↦ (heq x hx).1,
    (hadmt.temperature_holder.1.of_le (by exact_mod_cast (show n ≤ k + 1 by omega))).contDiffOn
      |>.congr fun x hx ↦ (heq x hx).2⟩

end Boussinesq.BoundaryBlowup
