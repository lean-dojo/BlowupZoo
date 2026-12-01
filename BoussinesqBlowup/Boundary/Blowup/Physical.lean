/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Statements
public import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.Inverse

/-!
# From the rescaled bounds to physical blowup

## Motivation

Why does a solution of the rescaled equations that exists for all rescaled times and stays near
the profile give a solution of the physical equations that blows up in finite time? (step 6 of
the outline, blowup; question `bb-steps`)

## The idea

Chen and Hou, Part I, p. 93, conclude the blowup from the stability estimates by "a standard
rescaling argument": the bound `|c̄_ω - c_ω(τ)| < 100 E_*` of Theorems 3 and 4 gives
`c_ω(τ) ≤ c̄_ω + 100 E_* < 0`, so `C_ω(τ) = exp ∫₀^τ c_ω` decays exponentially, the physical
lifetime `T = ∫₀^∞ C_ω` is finite, and the bound `‖ω(τ) - ω̄‖_∞ < 200 E_*` gives
`‖ω_phys(t)‖_∞ = C_ω(τ)⁻¹ ‖ω(τ)‖_∞ ≥ C_ω(τ)⁻¹ (‖ω̄‖_∞ - 200 E_*) → ∞` as `t → T⁻`.

`blowup_of_rescaled_bounds` is this argument for a normalized rescaled solution on `[0, ∞)`
(`IsNormalizedRescaledSolutionOn`) that stays near the profile: with the rates
`c_l ≡ c̄_l` and `c_ω(max τ 0)` (`blowupRescaling`), the physical fields
`reconstructedFields (blowupRescaling P cω) sol.reflectTimeZero` are a classical solution of the
physical system on `[0, T)` with the same initial data, and their vorticity blows up. The
reflection across `τ = 0` only supplies the two-sided time derivatives at `t = 0` that the
classical solution predicate asks for; at `t ≥ 0` the physical fields are those of `sol`.

`finiteTimeBlowup_of_rescaled` states the result as `FiniteTimeBlowup`, from smooth compactly
supported symmetric data, smooth slices of the rescaled solution and square integrable rescaled
velocities. The continuity of `c_ω` on `[0, ∞)` that the clock needs is part of the normalized
rescaled solution predicate.

## Main results

* `blowupRescaling`: the rescaling with the rates `c̄_l` and `c_ω(max τ 0)` (definition).
* `supNormOn_sub_le_of_staysNearProfile`, `supNormOn_le_of_staysNearProfile`:
  `‖ω̄‖ - 200 E_* ≤ ‖ω(t)‖ ≤ ‖ω̄‖ + 200 E_*` on the upper half-plane (all solutions that stay
  near the profile at `t`).
* `blowup_of_rescaled_bounds`: the lifetime `T` is positive, the reconstructed fields are a
  classical solution on `[0, T)` with the initial values of `sol`, and the sup norm of their
  vorticity tends to infinity as `t → T⁻` (all normalized rescaled solutions on `[0, ∞)` with
  `c_l ≡ c̄_l` that stay near the profile, when `c̄_ω + 100 E_* < 0` and `‖ω̄‖_∞ > 200 E_*`).
* `finiteTimeBlowup_of_rescaled`: `FiniteTimeBlowup` from such a solution with smooth slices and
  square integrable velocities, for smooth compactly supported symmetric data.

## Relations

`IsNormalizedRescaledSolutionOn`, `StaysNearProfile` and `FiniteTimeBlowup` are defined in
`Interfaces/Statements.lean`. The dynamic rescaling, its clock, its lifetime and the
reconstruction of the physical fields (`Boussinesq.DynamicRescalingData`, `reconstructedFields`)
are of PDEAtlas.

`Blowup/FiniteTime.lean` applies `finiteTimeBlowup_of_rescaled` to the solution of Theorem 4.

## What stays open

The two inequalities `c̄_ω + 100 E_* < 0` and `‖ω̄‖_∞ > 200 E_*` are hypotheses of the theorems
of this module; in `Blowup/FiniteTime.lean` they come from the bundle. The blowup time `T` is
not computed.
-/

@[expose] public section

noncomputable section

namespace Boussinesq.BoundaryBlowup

open Filter MeasureTheory Set IncompressibleFlow
open Boussinesq.DynamicRescalingData
open scoped ENNReal Topology ContDiff

set_option linter.missingDocs true

/-- The rescaling of the blowup argument: the constant dilation rate `c̄_l` of the profile and the
vorticity rate `c_ω(max τ 0)`, which agrees with `c_ω` on `[0, ∞)` and is continuous on `ℝ` when
`c_ω` is continuous on `[0, ∞)`. -/
def blowupRescaling (P : FrozenProfile) (cω : ℝ → ℝ) : DynamicRescalingData :=
  ofRates 1 (fun _ ↦ P.spatialRate) (fun τ ↦ cω (max τ 0))

/-- A bounded perturbation leaves the profile's vorticity norm, up to the bound, in the solution:
`‖ω(t)‖ ≥ ‖ω̄‖ - 200 E_*` on the upper half-plane. -/
theorem supNormOn_sub_le_of_staysNearProfile {P : FrozenProfile} {sol : VorticityStreamFields}
    {cω : ℝ → ℝ} {t : ℝ} (h : StaysNearProfile P sol cω t) :
    supNormOn upperHalfPlane P.vorticity - ENNReal.ofReal (200 * energyThreshold) ≤
      supNormOn upperHalfPlane (fun x ↦ sol.vorticity x t) := by
  rw [tsub_le_iff_right]
  refine iSup₂_le fun x hx ↦ ?_
  have hpert : ‖sol.vorticity x t - P.vorticity x‖ₑ ≤ ENNReal.ofReal (200 * energyThreshold) :=
    (le_iSup₂_of_le (f := fun x (_ : x ∈ upperHalfPlane) ↦
      ‖(perturbation P sol t).omega x‖ₑ) x hx le_rfl).trans h.vorticity_lt.le
  calc ‖P.vorticity x‖ₑ
      = ‖sol.vorticity x t - (sol.vorticity x t - P.vorticity x)‖ₑ := by rw [sub_sub_cancel]
    _ ≤ ‖sol.vorticity x t‖ₑ + ‖sol.vorticity x t - P.vorticity x‖ₑ := eNorm_sub_le
    _ ≤ supNormOn upperHalfPlane (fun x ↦ sol.vorticity x t) +
        ENNReal.ofReal (200 * energyThreshold) :=
      add_le_add (le_iSup₂_of_le (f := fun x (_ : x ∈ upperHalfPlane) ↦
        ‖sol.vorticity x t‖ₑ) x hx le_rfl) hpert

/-- A bounded perturbation of a bounded profile is bounded: `‖ω(t)‖ ≤ ‖ω̄‖ + 200 E_*`. -/
theorem supNormOn_le_of_staysNearProfile {P : FrozenProfile} {sol : VorticityStreamFields}
    {cω : ℝ → ℝ} {t : ℝ} (h : StaysNearProfile P sol cω t) :
    supNormOn upperHalfPlane (fun x ↦ sol.vorticity x t) ≤
      supNormOn upperHalfPlane P.vorticity + ENNReal.ofReal (200 * energyThreshold) := by
  refine iSup₂_le fun x hx ↦ ?_
  have hpert : ‖sol.vorticity x t - P.vorticity x‖ₑ ≤ ENNReal.ofReal (200 * energyThreshold) :=
    (le_iSup₂_of_le (f := fun x (_ : x ∈ upperHalfPlane) ↦
      ‖(perturbation P sol t).omega x‖ₑ) x hx le_rfl).trans h.vorticity_lt.le
  calc ‖sol.vorticity x t‖ₑ
      = ‖P.vorticity x + (sol.vorticity x t - P.vorticity x)‖ₑ := by rw [add_sub_cancel]
    _ ≤ ‖P.vorticity x‖ₑ + ‖sol.vorticity x t - P.vorticity x‖ₑ := eNorm_add_le _ _
    _ ≤ _ := add_le_add (le_iSup₂_of_le (f := fun x (_ : x ∈ upperHalfPlane) ↦
        ‖P.vorticity x‖ₑ) x hx le_rfl) hpert

section Blowup

variable {P : FrozenProfile} {sol : VorticityStreamFields} {cl cω cθ : ℝ → ℝ}

private theorem continuous_max_rate (hcω : ContinuousOn cω (Ici 0)) :
    Continuous fun τ ↦ cω (max τ 0) :=
  hcω.comp_continuous (continuous_id.max continuous_const) fun τ ↦ le_max_right τ 0

private theorem max_rate_le (hnear : ∀ t, 0 ≤ t → StaysNearProfile P sol cω t) :
    ∀ τ ∈ Ici (0 : ℝ), cω (max τ 0) ≤ -(-(P.vorticityRate + 100 * (energyThreshold : ℝ))) := by
  intro τ hτ
  rw [max_eq_left (show (0 : ℝ) ≤ τ from hτ), neg_neg]
  have := (abs_lt.1 (hnear τ hτ).vorticityRate_lt).1
  linarith

/-- The rescaled time of a physical time in `[0, T)` is nonnegative. -/
theorem rescaledTime_blowupRescaling_nonneg (hcω : ContinuousOn cω (Ici 0))
    (hnear : ∀ t, 0 ≤ t → StaysNearProfile P sol cω t)
    (hrate : P.vorticityRate + 100 * (energyThreshold : ℝ) < 0) {t : ℝ}
    (ht : t ∈ Ico 0 (blowupRescaling P cω).lifetime) :
    0 ≤ (blowupRescaling P cω).rescaledTime t := by
  unfold blowupRescaling at ht
  rw [← physicalTime_ofRates_image_Ici (l₀ := 1) (cl := fun _ ↦ P.spatialRate)
    (continuous_max_rate hcω) (neg_pos.2 hrate) (max_rate_le hnear)] at ht
  obtain ⟨τ, hτ, rfl⟩ := ht
  rw [blowupRescaling, rescaledTime_ofRates_physicalTime _ (continuous_max_rate hcω)]
  exact hτ

/-- **Part I, p. 93: the rescaled bounds give finite-time blowup.** Let `sol` be a normalized
rescaled solution on `[0, ∞)` with `c_l ≡ c̄_l` that stays near the profile
(`StaysNearProfile`), and suppose `c̄_ω + 100 E_* < 0` and `‖ω̄‖_∞ > 200 E_*`. With the rescaling
`blowupRescaling P cω` and its lifetime `T = ∫₀^∞ C_ω`:
`0 < T`, the reconstructed fields are a classical solution of the physical system on `[0, T)` with
the initial values of `sol`, their vorticity is at least `C_ω(τ)⁻¹ (‖ω̄‖_∞ - 200 E_*)` at
`τ = t⁻¹(t)`, and its sup norm tends to infinity as `t → T⁻`. Proof: the rate `c_ω` is at most
`c̄_ω + 100 E_* < 0`, so the clock maps `[0, ∞)` onto `[0, T)` with `T` finite and
`C_ω(τ)⁻¹ → ∞`; undoing the rescaling gives a classical solution; the sup norm of the physical
vorticity is `C_ω(τ)⁻¹` times that of the rescaled one, which is at least `‖ω̄‖ - 200 E_* > 0`. -/
theorem blowup_of_rescaled_bounds (hsol : IsNormalizedRescaledSolutionOn sol cl cω cθ (Ici 0))
    (hcl : ∀ t, 0 ≤ t → cl t = P.spatialRate)
    (hnear : ∀ t, 0 ≤ t → StaysNearProfile P sol cω t)
    (hrate : P.vorticityRate + 100 * (energyThreshold : ℝ) < 0)
    (hprofile : ENNReal.ofReal (200 * energyThreshold) < supNormOn upperHalfPlane P.vorticity) :
    0 < (blowupRescaling P cω).lifetime ∧
      IsClassicalVorticityStreamSolutionOn
        (reconstructedFields (blowupRescaling P cω) sol.reflectTimeZero)
        (Ico 0 (blowupRescaling P cω).lifetime) ∧
      (∀ x, (reconstructedFields (blowupRescaling P cω) sol.reflectTimeZero).vorticity x 0 =
          sol.vorticity x 0 ∧
        (reconstructedFields (blowupRescaling P cω) sol.reflectTimeZero).temperature x 0 =
          sol.temperature x 0) ∧
      (∀ t ∈ Ico 0 (blowupRescaling P cω).lifetime,
        ENNReal.ofReal ((blowupRescaling P cω).vorticityScale
            ((blowupRescaling P cω).rescaledTime t))⁻¹ *
          (supNormOn upperHalfPlane P.vorticity - ENNReal.ofReal (200 * energyThreshold)) ≤
        supNormOn upperHalfPlane (fun x ↦
          (reconstructedFields (blowupRescaling P cω) sol.reflectTimeZero).vorticity x t)) ∧
      Tendsto (fun t ↦ supNormOn upperHalfPlane (fun x ↦
          (reconstructedFields (blowupRescaling P cω) sol.reflectTimeZero).vorticity x t))
        (𝓝[<] (blowupRescaling P cω).lifetime) (𝓝 ⊤) := by
  have hcω : ContinuousOn cω (Ici 0) := hsol.vorticityRate_continuousOn
  have hcω' := continuous_max_rate hcω
  have hγ : 0 < -(P.vorticityRate + 100 * (energyThreshold : ℝ)) := neg_pos.2 hrate
  have hle := max_rate_le hnear
  have himage := physicalTime_ofRates_image_Ici (l₀ := 1) (cl := fun _ ↦ P.spatialRate) hcω' hγ hle
  set data := blowupRescaling P cω with hdata
  have hT : 0 < data.lifetime := lifetime_ofRates_pos (l₀ := 1) hcω' hγ hle
  -- the rescaled system with the extended rates
  have hequations : SatisfiesRescaledScalarEquationsOn sol (fun _ ↦ P.spatialRate)
      (fun τ ↦ cω (max τ 0)) (fun τ ↦ P.spatialRate + 2 * cω (max τ 0)) upperHalfPlane
      (Ici 0) := by
    refine hsol.equations.congr_rates fun τ hτ ↦ ?_
    have hτ' : max τ 0 = τ := max_eq_left hτ
    refine ⟨hcl τ hτ, by rw [hτ'], ?_⟩
    rw [hτ', (hsol.normalization τ hτ).temperature_rate_eq, hcl τ hτ]
  have hpoisson : SatisfiesStreamFunctionEquationOn sol (Ici 0) :=
    fun x τ hx hτ ↦ (hsol.stream τ hτ).poisson x hx
  have hboundary : HasZeroStreamFunctionBoundaryOn sol (Ici 0) :=
    fun x₁ τ hτ ↦ (hsol.stream τ hτ).boundary x₁
  have hsolution := isClassicalVorticityStreamSolutionOn_reconstructedFields_reflectTimeZero
    one_pos continuous_const hcω' hsol.regularity hequations hpoisson hboundary
  rw [himage] at hsolution
  have hσ {t : ℝ} (ht : t ∈ Ico 0 data.lifetime) : 0 ≤ data.rescaledTime t :=
    rescaledTime_blowupRescaling_nonneg hcω hnear hrate ht
  have hnorm {t : ℝ} (ht : t ∈ Ico 0 data.lifetime) :
      supNormOn upperHalfPlane (fun x ↦
          (reconstructedFields data sol.reflectTimeZero).vorticity x t) =
        ENNReal.ofReal (data.vorticityScale (data.rescaledTime t))⁻¹ *
          supNormOn upperHalfPlane (fun x ↦ sol.vorticity x (data.rescaledTime t)) := by
    unfold supNormOn
    simp_rw [reconstructedFields_reflectTimeZero_vorticity data sol (hσ ht)]
    exact iSup_reconstructedFields_vorticity data sol t (vorticityScale_ofRates_pos _ _ _)
      (spatialScale_ofRates_pos one_pos _ _ _)
  have hlower : ∀ t ∈ Ico 0 data.lifetime,
      ENNReal.ofReal (data.vorticityScale (data.rescaledTime t))⁻¹ *
          (supNormOn upperHalfPlane P.vorticity - ENNReal.ofReal (200 * energyThreshold)) ≤
        supNormOn upperHalfPlane (fun x ↦
          (reconstructedFields data sol.reflectTimeZero).vorticity x t) := by
    intro t ht
    rw [hnorm ht]
    exact mul_le_mul_right (supNormOn_sub_le_of_staysNearProfile (hnear _ (hσ ht))) _
  refine ⟨hT, hsolution, fun x ↦ ?_, hlower, ?_⟩
  · have h₁ := reconstructedFields_vorticity_zero (l₀ := 1) (cl := fun _ ↦ P.spatialRate) hcω'
      sol.reflectTimeZero x
    have h₂ := reconstructedFields_temperature_zero (l₀ := 1) (cl := fun _ ↦ P.spatialRate) hcω'
      sol.reflectTimeZero x
    simp only [inv_one, one_smul, one_mul] at h₁ h₂
    exact ⟨h₁.trans (sol.reflectTimeZero_vorticity le_rfl x),
      h₂.trans (sol.reflectTimeZero_temperature le_rfl x)⟩
  · have hκ : supNormOn upperHalfPlane P.vorticity - ENNReal.ofReal (200 * energyThreshold) ≠ 0 :=
      (tsub_pos_of_lt hprofile).ne'
    have hamp := tendsto_inv_vorticityScale_rescaledTime_ofRates
      (l₀ := 1) (cl := fun _ ↦ P.spatialRate) hcω' hγ hle
    have hgrow : Tendsto (fun t ↦ ENNReal.ofReal (data.vorticityScale (data.rescaledTime t))⁻¹ *
        (supNormOn upperHalfPlane P.vorticity - ENNReal.ofReal (200 * energyThreshold)))
        (𝓝[<] data.lifetime) (𝓝 ⊤) := by
      have h := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal_atTop.comp hamp)
        (b := supNormOn upperHalfPlane P.vorticity - ENNReal.ofReal (200 * energyThreshold))
        (Or.inl ENNReal.top_ne_zero)
      rwa [ENNReal.top_mul hκ] at h
    refine tendsto_nhds_top_mono hgrow ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact hlower t ⟨ht.1.le, ht.2⟩

/-- **Finite-time blowup from the rescaled stability statement.** If smooth compactly supported
symmetric data `(ω₀, θ₀)` have a normalized rescaled solution on `[0, ∞)` as in
`blowup_of_rescaled_bounds`, with smooth slices on the closed upper half-plane and square
integrable velocities at every rescaled time, then `FiniteTimeBlowup` holds. Proof:
`blowup_of_rescaled_bounds` gives the physical solution and the divergence of its vorticity. At
each physical time its fields are dilations with amplitudes of those of the rescaled solution,
so the velocity is square integrable and the slices are smooth; the vorticity is bounded because
the rescaled one is within `200 E_*` of the profile, which is bounded. -/
theorem finiteTimeBlowup_of_rescaled {ω₀ θ₀ : ℝ^2 → ℝ} (hω₀ : ContDiff ℝ ∞ ω₀)
    (hθ₀ : ContDiff ℝ ∞ θ₀) (hω₀c : HasCompactSupport ω₀) (hθ₀c : HasCompactSupport θ₀)
    (hsym : IsSymmetricData ω₀ θ₀)
    (hsol : IsNormalizedRescaledSolutionOn sol cl cω cθ (Ici 0)) (hinit : HasInitialData sol ω₀ θ₀)
    (hcl : ∀ t, 0 ≤ t → cl t = P.spatialRate)
    (hnear : ∀ t, 0 ≤ t → StaysNearProfile P sol cω t)
    (hsmooth : ∀ t, 0 ≤ t → ContDiffOn ℝ ∞ (fun x ↦ sol.vorticity x t) {x | 0 ≤ x 1} ∧
      ContDiffOn ℝ ∞ (fun x ↦ sol.temperature x t) {x | 0 ≤ x 1})
    (henergy : ∀ t, 0 ≤ t →
      MemLp (fun x ↦ vorticityStreamVelocity sol x t) 2 (volume.restrict upperHalfPlane))
    (hrate : P.vorticityRate + 100 * (energyThreshold : ℝ) < 0)
    (hprofile : ENNReal.ofReal (200 * energyThreshold) < supNormOn upperHalfPlane P.vorticity) :
    FiniteTimeBlowup := by
  have hcω : ContinuousOn cω (Ici 0) := hsol.vorticityRate_continuousOn
  -- the profile vorticity is bounded: the data are, and the solution starts near the profile
  have hbounded : supNormOn upperHalfPlane P.vorticity < ⊤ := by
    obtain ⟨B, hB⟩ := hω₀.continuous.bounded_above_of_compact_support hω₀c
    have h0 : supNormOn upperHalfPlane (fun x ↦ sol.vorticity x 0) ≤ ENNReal.ofReal B := by
      refine iSup₂_le fun x hx ↦ ?_
      change ‖sol.vorticity x 0‖ₑ ≤ _
      rw [(hinit x (le_of_lt (show (0 : ℝ) < x 1 from hx))).1, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hB x)
    have h2 : supNormOn upperHalfPlane P.vorticity ≤
        ENNReal.ofReal B + ENNReal.ofReal (200 * energyThreshold) :=
      tsub_le_iff_right.1 ((supNormOn_sub_le_of_staysNearProfile (hnear 0 le_rfl)).trans h0)
    exact h2.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  -- the physical solution on `[0, T)` and the divergence of its vorticity
  obtain ⟨hT, hsolution, hzero, -, htendsto⟩ :=
    blowup_of_rescaled_bounds hsol hcl hnear hrate hprofile
  set data := blowupRescaling P cω with hdata
  have hσ {t : ℝ} (ht : t ∈ Ico 0 data.lifetime) : 0 ≤ data.rescaledTime t :=
    rescaledTime_blowupRescaling_nonneg hcω hnear hrate ht
  have hL (t : ℝ) : 0 < data.spatialScale (data.rescaledTime t) :=
    spatialScale_ofRates_pos one_pos _ _ _
  have hslice {t : ℝ} (ht : t ∈ Ico 0 data.lifetime) :
      (fun x ↦ sol.reflectTimeZero.vorticity x (data.rescaledTime t)) =
          (fun x ↦ sol.vorticity x (data.rescaledTime t)) ∧
        (fun x ↦ sol.reflectTimeZero.temperature x (data.rescaledTime t)) =
          (fun x ↦ sol.temperature x (data.rescaledTime t)) :=
    ⟨funext fun x ↦ sol.reflectTimeZero_vorticity (hσ ht) x,
      funext fun x ↦ sol.reflectTimeZero_temperature (hσ ht) x⟩
  -- the data, and at each physical time: finite energy, bounded vorticity, smooth slices
  refine ⟨ω₀, θ₀, hω₀, hθ₀, hω₀c, hθ₀c, hsym, data.lifetime, hT,
    reconstructedFields data sol.reflectTimeZero, hsolution, fun x hx ↦ ?_, fun t ht ↦ ?_,
    htendsto⟩
  · rw [(hzero x).1, (hzero x).2]
    exact hinit x hx
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact memLp_vorticityStreamVelocity_reconstructedFields data sol.reflectTimeZero t (hL t)
        (hsol.regularity.streamFunction_spatial_contDiff (hσ ht)) (henergy _ (hσ ht))
    · have hnorm : supNormOn upperHalfPlane (fun x ↦
          (reconstructedFields data sol.reflectTimeZero).vorticity x t) =
            ENNReal.ofReal (data.vorticityScale (data.rescaledTime t))⁻¹ *
              supNormOn upperHalfPlane (fun x ↦ sol.vorticity x (data.rescaledTime t)) := by
        unfold supNormOn
        simp_rw [reconstructedFields_reflectTimeZero_vorticity data sol (hσ ht)]
        exact iSup_reconstructedFields_vorticity data sol t (vorticityScale_ofRates_pos _ _ _)
          (hL t)
      rw [hnorm]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((supNormOn_le_of_staysNearProfile (hnear _ (hσ ht))).trans_lt
          (ENNReal.add_lt_top.2 ⟨hbounded, ENNReal.ofReal_lt_top⟩))
    · refine contDiffOn_reconstructedFields_vorticity data _ t (hL t) ?_
      rw [(hslice ht).1]
      exact (hsmooth _ (hσ ht)).1
    · refine contDiffOn_reconstructedFields_temperature data _ t (hL t) ?_
      rw [(hslice ht).2]
      exact (hsmooth _ (hσ ht)).2

end Blowup

end Boussinesq.BoundaryBlowup
