/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Statements
public import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.Inverse
import BoussinesqBlowup.Boundary.WellPosedness.Reconstruction
import PDE.Fluid.Boussinesq.HalfPlane.Uniqueness

/-!
# From the rescaled bounds to physical blowup

## Motivation

For the inviscid, unforced 2D Boussinesq equations in the upper half-plane, why does a solution
that stays near the profile for all rescaled times blow up in finite physical time? (step 6 of
the outline, blowup; question `bb-steps`)

## The idea

Chen and Hou, Part I, p. 93, conclude the blowup from the stability estimates by "a standard
rescaling argument": the bound `|c̄_ω - c_ω(τ)| < 100 E_*` of Theorems 3 and 4 gives
`c_ω(τ) ≤ c̄_ω + 100 E_* < 0`, so `C_ω(τ) = exp ∫₀^τ c_ω` decays exponentially, the physical
lifetime `T = ∫₀^∞ C_ω` is finite. A fixed positive lower bound `κ` on the rescaled vorticity gives
`‖ω_phys(t)‖_∞ ≥ C_ω(τ)⁻¹ κ → ∞` as `t → T⁻`. Closeness to the profile also gives the old
quantitative lower estimate, whether or not `‖ω̄‖_∞ - 200 E_*` is positive.

`blowup_of_rescaled_bounds` is this argument for a normalized rescaled solution on `[0, ∞)`
(`IsNormalizedRescaledSolutionOn`) that stays near the profile: with the rates
`c_l ≡ c̄_l` and `c_ω(max τ 0)` (`blowupRescaling`), the physical fields
`reconstructedFields (blowupRescaling P cω) sol.reflectTimeZero` are a classical solution of the
physical system on `[0, T)` with the same initial data, and their vorticity blows up. The
reflection across `τ = 0` only supplies the two-sided time derivatives at `t = 0` that the
classical solution predicate asks for; at `t ≥ 0` the physical fields are those of `sol`.

`blowsUpNearProfile_of_rescaled` states the result as `BlowsUpNearProfile`, the blowup of
Theorem 1 from one datum, from data with a continuous compactly supported vorticity, smooth
slices of the rescaled solution, square integrable rescaled velocities and the Green stream
function of the rescaled vorticity. The physical solution then has the Green stream function and
supports bounded on compact intervals of times (`isSolutionOn_reconstructedFields`), so it is in
the class of the half-plane uniqueness theorem `HalfPlane.IsSolutionOn.eq_of_hasDataAt`, and it is
the only solution of that class from its data (`isUniqueSolution_of_isSolutionOn`). Its nearly
self-similar part is the rescaling `blowupRescaling P cω` itself: it has the laws of the dynamic
rescaling, its clock maps `[0, ∞)` onto `[0, T)`, and it rescales the physical solution back to
`sol.reflectTimeZero`, which at `τ ≥ 0` has the normalization and the closeness to the profile of
`sol` (`normalizationAt_reflectTimeZero`, `StaysNearProfile.reflectTimeZero`). The continuity of
`c_ω` on `[0, ∞)` that the clock needs is part of the normalized rescaled solution predicate.

## Main results

* `blowupRescaling`: the rescaling with the rates `c̄_l` and `c_ω(max τ 0)` (definition).
* `supNormOn_sub_le_of_staysNearProfile`, `supNormOn_le_of_staysNearProfile`:
  `‖ω̄‖ - 200 E_* ≤ ‖ω(t)‖ ≤ ‖ω̄‖ + 200 E_*` on the upper half-plane (all solutions that stay
  near the profile at `t`).
* `blowup_of_rescaled_bounds`: the lifetime `T` is positive, the reconstructed fields are a
  classical solution on `[0, T)` with the initial values of `sol`, and the sup norm of their
  vorticity tends to infinity as `t → T⁻` (all normalized rescaled solutions on `[0, ∞)` with
  `c_l ≡ c̄_l` that stay near the profile, when `c̄_ω + 100 E_* < 0` and `‖ω̄‖_∞ > 200 E_*`).
* `StaysNearProfile.reflectTimeZero`, `normalizationAt_reflectTimeZero`: the closeness to the
  profile and the normalization (2.9) pass to the fields reflected across `τ = 0`, at `τ ≥ 0`
  (all fields).
* `isUniqueSolution_of_isSolutionOn`: a solution of the class `HalfPlane.IsSolutionOn` on
  `[0, T)` is the only one of the class from its data (`IsUniqueSolution`).
* `blowsUpNearProfile_of_rescaled`: `BlowsUpNearProfile P ω₀ θ₀` from such a solution with
  smooth slices, square integrable velocities and the Green stream function, for data with a
  continuous compactly supported vorticity.

## Relations

`IsNormalizedRescaledSolutionOn`, `StaysNearProfile` and `BlowsUpNearProfile` are defined in
`Interfaces/Statements.lean`. The dynamic rescaling, its laws, its clock, its lifetime and the
reconstruction of the physical fields (`Boussinesq.DynamicRescalingData`,
`satisfiesDynamicRescalingLawsAt_ofRates`, `reconstructedFields`,
`dynamicallyRescaledFields_reconstructedFields`) are of PDEAtlas, and so are the class
`HalfPlane.IsSolutionOn` and its uniqueness theorem. `isSolutionOn_reconstructedFields` is in
`WellPosedness/Reconstruction.lean`.

`Blowup/FiniteTime.lean` applies `blowsUpNearProfile_of_floor` to the solution of Theorem 4
from every datum of Theorem 1.

## What stays open

The negative rate margin is an input. A large profile height is sufficient but unnecessary:
`Blowup/InteriorFloor.lean` gives a positive observation for the solution without a height
receipt. The blowup time `T` is not computed.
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

/-- **A solution of the class of the half-plane uniqueness theorem is the only one from its
data** (`IsUniqueSolution`): a solution on `[0, T)` with the Green stream function and supports
bounded on compact intervals of times agrees on the closed upper half-plane with every solution of
the class on a life span `[0, T')` from the same data, at every common time. Proof: forward
uniqueness of the half-plane system (`HalfPlane.IsSolutionOn.eq_of_hasDataAt`) on the common
times `[0, T) ∩ [0, T')`. -/
theorem isUniqueSolution_of_isSolutionOn {sol : VorticityStreamFields} {T : ℝ}
    {ω₀ θ₀ : ℝ^2 → ℝ} (hsol : HalfPlane.IsSolutionOn sol (Ico 0 T))
    (hinit : HasInitialData sol ω₀ θ₀) : IsUniqueSolution sol T ω₀ θ₀ := by
  intro T' sol' hsol' hinit' t ht htT x hx
  have h0 : (0 : ℝ) ∈ Ico 0 T ∩ HalfPlane.lifeSpan T' :=
    ⟨⟨le_rfl, ht.1.trans_lt htT⟩, le_rfl, (ENNReal.ofReal_le_ofReal ht.1).trans_lt ht.2⟩
  exact (hsol'.mono inter_subset_right).eq_of_hasDataAt (hsol.mono inter_subset_left)
    (ordConnected_Ico.inter (HalfPlane.ordConnected_lifeSpan T')) h0
    (fun y hy ↦ ⟨(hinit' y hy).1.trans (hinit y hy).1.symm,
      (hinit' y hy).2.trans (hinit y hy).2.symm⟩) ⟨⟨ht.1, htT⟩, ht⟩ ht.1 hx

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

/-- One positive lower bound for the rescaled vorticity, valid for all forward times. -/
def HasVorticityFloor (sol : VorticityStreamFields) : Prop :=
  ∃ height : ℝ≥0∞, height ≠ 0 ∧ ∀ t, 0 ≤ t →
    height ≤ supNormOn upperHalfPlane (fun x ↦ sol.vorticity x t)

/-- The printed height test gives a uniform floor by subtracting the stability error. -/
theorem hasVorticityFloor_of_profile
    (hnear : ∀ t, 0 ≤ t → StaysNearProfile P sol cω t)
    (hprofile : ENNReal.ofReal (200 * energyThreshold) < supNormOn upperHalfPlane P.vorticity) :
    HasVorticityFloor sol :=
  ⟨_, (tsub_pos_of_lt hprofile).ne', fun t ht ↦ supNormOn_sub_le_of_staysNearProfile (hnear t ht)⟩

/-- A positive observation at a fixed point gives a lower bound for the rescaled sup norm. -/
theorem hasVorticityFloor_of_point {point : ℝ^2} (hp : point ∈ upperHalfPlane) {height : ℝ}
    (positive : 0 < height) (lower : ∀ t, 0 ≤ t → height ≤ |sol.vorticity point t|) :
    HasVorticityFloor sol := by
  refine ⟨ENNReal.ofReal height, (ENNReal.ofReal_pos.2 positive).ne', fun t ht ↦ ?_⟩
  exact (ENNReal.ofReal_le_ofReal (lower t ht)).trans <| by
    rw [← Real.eNorm_eq_ofReal_abs]
    exact le_iSup₂ (f := fun x (_ : x ∈ upperHalfPlane) ↦ ‖sol.vorticity x t‖ₑ) point hp

/-- The physical conclusions of reconstruction: the clock endpoint, equations, initial values,
the quantitative lower bound from stability, and divergence of the vorticity norm. -/
def HasPhysicalBlowupBounds (P : FrozenProfile) (sol : VorticityStreamFields) (cω : ℝ → ℝ) : Prop :=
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
        (𝓝[<] (blowupRescaling P cω).lifetime) (𝓝 ⊤)

/-- Any uniform positive rescaled vorticity floor diverges under the inverse physical amplitude.
Stability still gives the original quantitative estimate, whether or not it is strictly positive. -/
theorem blowup_of_vorticityFloor (hsol : IsNormalizedRescaledSolutionOn sol cl cω cθ (Ici 0))
    (hcl : ∀ t, 0 ≤ t → cl t = P.spatialRate)
    (hnear : ∀ t, 0 ≤ t → StaysNearProfile P sol cω t)
    (hrate : P.vorticityRate + 100 * (energyThreshold : ℝ) < 0)
    (floor : HasVorticityFloor sol) : HasPhysicalBlowupBounds P sol cω := by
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
  · obtain ⟨height, nonzero, lower⟩ := floor
    have hamp := tendsto_inv_vorticityScale_rescaledTime_ofRates
      (l₀ := 1) (cl := fun _ ↦ P.spatialRate) hcω' hγ hle
    have hgrow : Tendsto (fun t ↦ ENNReal.ofReal (data.vorticityScale (data.rescaledTime t))⁻¹ *
        height)
        (𝓝[<] data.lifetime) (𝓝 ⊤) := by
      have h := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal_atTop.comp hamp)
        (b := height)
        (Or.inl ENNReal.top_ne_zero)
      rwa [ENNReal.top_mul nonzero] at h
    refine tendsto_nhds_top_mono hgrow ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    have ht' : t ∈ Ico 0 data.lifetime := ⟨ht.1.le, ht.2⟩
    rw [hnorm ht']
    exact mul_le_mul_right (lower _ (hσ ht')) _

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
    HasPhysicalBlowupBounds P sol cω :=
  blowup_of_vorticityFloor hsol hcl hnear hrate (hasVorticityFloor_of_profile hnear hprofile)

/-- At a time `τ ≥ 0` the fields reflected across `τ = 0` stay near the profile where the fields
do, with a vorticity rate that agrees at `τ`: the reflected vorticity and temperature at `τ` are
those of the fields, and the stream function is not reflected. -/
theorem StaysNearProfile.reflectTimeZero {cω' : ℝ → ℝ} {τ : ℝ} (h : StaysNearProfile P sol cω τ)
    (hτ : 0 ≤ τ) (hc : cω' τ = cω τ) : StaysNearProfile P sol.reflectTimeZero cω' τ := by
  have hW : perturbation P sol.reflectTimeZero τ = perturbation P sol τ := by
    simp only [perturbation, sol.reflectTimeZero_vorticity hτ, sol.reflectTimeZero_temperature hτ]
  refine ⟨?_, ?_, ?_, h.strain_lt, ?_⟩
  · rw [hW]; exact h.vorticity_lt
  · rw [hW]; exact h.eta_lt
  · rw [hW]; exact h.xi_lt
  · rw [hc]; exact h.vorticityRate_lt

/-- At a time `τ ≥ 0` the fields reflected across `τ = 0` satisfy the normalization (2.9) where
the fields do, with rates that agree at `τ`: the reflected slices at `τ` are the slices of the
fields, and the stream function is not reflected. -/
theorem normalizationAt_reflectTimeZero {cl' cω' cθ' : ℝ → ℝ} {τ : ℝ}
    (h : SatisfiesRescalingNormalizationAt sol cl cω cθ τ) (hτ : 0 ≤ τ) (hl : cl' τ = cl τ)
    (hω : cω' τ = cω τ) (hθ : cθ' τ = cθ τ) :
    SatisfiesRescalingNormalizationAt sol.reflectTimeZero cl' cω' cθ' τ := by
  have hv : vorticityXAtOrigin sol.reflectTimeZero τ = vorticityXAtOrigin sol τ := by
    simp only [vorticityXAtOrigin, sol.reflectTimeZero_vorticity hτ]
  have ht : temperatureXXAtOrigin sol.reflectTimeZero τ = temperatureXXAtOrigin sol τ := by
    simp only [temperatureXXAtOrigin, sol.reflectTimeZero_temperature hτ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv]; exact h.vorticity_x_at_origin_ne_zero
  · rw [hl, hv, ht]; exact h.spatial_rate_eq
  · rw [hω, hl]; exact h.vorticity_rate_eq
  · rw [hθ, hl, hω]; exact h.temperature_rate_eq

private theorem physicalSlices_of_rescaled {ω₀ θ₀ : ℝ^2 → ℝ} (hω₀ : Continuous ω₀)
    (hω₀c : HasCompactSupport ω₀)
    (hsol : IsNormalizedRescaledSolutionOn sol cl cω cθ (Ici 0)) (hinit : HasInitialData sol ω₀ θ₀)
    (hnear : ∀ t, 0 ≤ t → StaysNearProfile P sol cω t)
    (hsmooth : ∀ t, 0 ≤ t → ContDiffOn ℝ ∞ (fun x ↦ sol.vorticity x t) {x | 0 ≤ x 1} ∧
      ContDiffOn ℝ ∞ (fun x ↦ sol.temperature x t) {x | 0 ≤ x 1})
    (henergy : ∀ t, 0 ≤ t →
      MemLp (fun x ↦ vorticityStreamVelocity sol x t) 2 (volume.restrict upperHalfPlane))
    (hrate : P.vorticityRate + 100 * (energyThreshold : ℝ) < 0) :
    let data := blowupRescaling P cω
    let fields := reconstructedFields data sol.reflectTimeZero
    ∀ t ∈ Ico 0 data.lifetime,
      MemLp (fun x ↦ vorticityStreamVelocity fields x t) 2 (volume.restrict upperHalfPlane) ∧
      supNormOn upperHalfPlane (fun x ↦ fields.vorticity x t) < ⊤ ∧
      ContDiffOn ℝ ∞ (fun x ↦ fields.vorticity x t) {x | 0 ≤ x 1} ∧
      ContDiffOn ℝ ∞ (fun x ↦ fields.temperature x t) {x | 0 ≤ x 1} := by
  have hcω := hsol.vorticityRate_continuousOn
  -- the profile vorticity is bounded: the data are, and the solution starts near the profile
  have hbounded : supNormOn upperHalfPlane P.vorticity < ⊤ := by
    obtain ⟨B, hB⟩ := hω₀.bounded_above_of_compact_support hω₀c
    have h0 : supNormOn upperHalfPlane (fun x ↦ sol.vorticity x 0) ≤ ENNReal.ofReal B := by
      refine iSup₂_le fun x hx ↦ ?_
      change ‖sol.vorticity x 0‖ₑ ≤ _
      rw [(hinit x (le_of_lt (show (0 : ℝ) < x 1 from hx))).1, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hB x)
    have h2 : supNormOn upperHalfPlane P.vorticity ≤
        ENNReal.ofReal B + ENNReal.ofReal (200 * energyThreshold) :=
      tsub_le_iff_right.1 ((supNormOn_sub_le_of_staysNearProfile (hnear 0 le_rfl)).trans h0)
    exact h2.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  let data := blowupRescaling P cω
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
  change ∀ t ∈ Ico 0 data.lifetime, _
  intro t ht
  refine ⟨?_, ?_, ?_, ?_⟩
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

/-- **Part I, Theorem 1 from the rescaled stability statement: the blowup near the profile.** If
data `(ω₀, θ₀)` with a continuous compactly supported vorticity have a normalized rescaled solution
on `[0, ∞)` as in `blowup_of_rescaled_bounds`, with smooth slices on the closed upper half-plane,
square integrable velocities and the Green stream function of the vorticity at every rescaled
time, then the solution from `(ω₀, θ₀)` blows up near the profile (`BlowsUpNearProfile`). Proof:
`blowup_of_rescaled_bounds` gives the physical solution and the divergence of its vorticity. At
each physical time its fields are dilations with amplitudes of those of the rescaled solution, so
the velocity is square integrable, the slices are smooth, the stream function is the Green
potential of the vorticity and the supports stay bounded on compact intervals of times
(`isSolutionOn_reconstructedFields`); so the solution is the only one of its class
(`isUniqueSolution_of_isSolutionOn`). The vorticity is bounded because the rescaled one is within
`200 E_*` of the profile, which is bounded. The rescaling `blowupRescaling P cω` has the laws of
the dynamic rescaling, its
clock maps `[0, ∞)` onto `[0, T)`, and it rescales the physical solution back to the reflected
rescaled solution, which agrees with `sol` at `τ ≥ 0`: so the normalization and the closeness to
the profile of `sol` are those of the rescaled physical solution. -/
theorem blowsUpNearProfile_of_floor {ω₀ θ₀ : ℝ^2 → ℝ} (hω₀ : Continuous ω₀)
    (hω₀c : HasCompactSupport ω₀)
    (hsol : IsNormalizedRescaledSolutionOn sol cl cω cθ (Ici 0)) (hinit : HasInitialData sol ω₀ θ₀)
    (hcl : ∀ t, 0 ≤ t → cl t = P.spatialRate)
    (hnear : ∀ t, 0 ≤ t → StaysNearProfile P sol cω t)
    (hsmooth : ∀ t, 0 ≤ t → ContDiffOn ℝ ∞ (fun x ↦ sol.vorticity x t) {x | 0 ≤ x 1} ∧
      ContDiffOn ℝ ∞ (fun x ↦ sol.temperature x t) {x | 0 ≤ x 1})
    (henergy : ∀ t, 0 ≤ t →
      MemLp (fun x ↦ vorticityStreamVelocity sol x t) 2 (volume.restrict upperHalfPlane))
    (hgreen : ∀ t, 0 ≤ t → ∀ x : ℝ^2, 0 ≤ x 1 → sol.streamFunction x t =
      GreenFunction.halfSpaceGreenPotential (fun y ↦ sol.vorticity y t) x)
    (hrate : P.vorticityRate + 100 * (energyThreshold : ℝ) < 0)
    (floor : HasVorticityFloor sol) :
    BlowsUpNearProfile P ω₀ θ₀ := by
  have hcω : ContinuousOn cω (Ici 0) := hsol.vorticityRate_continuousOn
  have hcω' := continuous_max_rate hcω
  -- the physical solution on `[0, T)` and the divergence of its vorticity
  obtain ⟨hT, hsolution, hzero, -, htendsto⟩ :=
    blowup_of_vorticityFloor hsol hcl hnear hrate floor
  set data := blowupRescaling P cω with hdata
  -- rescaling the physical solution gives back the reflected rescaled solution
  have hR : dynamicallyRescaledFields data (reconstructedFields data sol.reflectTimeZero) =
      sol.reflectTimeZero :=
    dynamicallyRescaledFields_reconstructedFields one_pos hcω' _
  have himage : data.physicalTime '' Ici 0 = Ico 0 data.lifetime :=
    physicalTime_ofRates_image_Ici (l₀ := 1) (cl := fun _ ↦ P.spatialRate) hcω' (neg_pos.2 hrate)
      (max_rate_le hnear)
  -- the class of the half-plane uniqueness theorem: Green stream function, bounded supports
  have hphys : HalfPlane.IsSolutionOn (reconstructedFields data sol.reflectTimeZero)
      (Ico 0 data.lifetime) := by
    rw [← himage] at hsolution ⊢
    exact isSolutionOn_reconstructedFields (l₀ := 1) (cl := fun _ ↦ P.spatialRate) one_pos
      continuous_const hcω' hsolution
      (fun σ hσ x hx ↦ by rw [funext (sol.reflectTimeZero_vorticity hσ)]; exact hgreen σ hσ x hx)
      (hasBoundedSupportOn_reflectTimeZero subset_rfl hsol.support)
  have hdata : HasInitialData (reconstructedFields data sol.reflectTimeZero) ω₀ θ₀ := by
    intro x hx
    rw [(hzero x).1, (hzero x).2]
    exact hinit x hx
  -- at each physical time: finite energy, bounded vorticity, smooth slices; at each rescaled
  -- time: the laws of the rescaling, the normalization and the closeness to the profile
  refine ⟨data.lifetime, hT, reconstructedFields data sol.reflectTimeZero, hphys, hdata,
    isUniqueSolution_of_isSolutionOn hphys hdata,
    physicalSlices_of_rescaled hω₀ hω₀c hsol hinit hnear hsmooth henergy hrate, htendsto, data,
    himage, fun τ hτ ↦ ?_⟩
  have hmax : max τ 0 = τ := max_eq_left hτ
  have hω : data.vorticityRate τ = cω τ := by
    change cω (max τ 0) = cω τ
    rw [hmax]
  rw [hR]
  refine ⟨satisfiesDynamicRescalingLawsAt_ofRates one_pos continuous_const hcω' τ,
    normalizationAt_reflectTimeZero (hsol.normalization τ hτ) hτ (hcl τ hτ).symm hω ?_, rfl,
    (hnear τ hτ).reflectTimeZero hτ hω⟩
  rw [(hsol.normalization τ hτ).temperature_rate_eq, hcl τ hτ]
  change P.spatialRate + 2 * cω (max τ 0) = P.spatialRate + 2 * cω τ
  rw [hmax]

/-- The numerical profile-height test supplies a floor for physical blowup. -/
theorem blowsUpNearProfile_of_rescaled {ω₀ θ₀ : ℝ^2 → ℝ} (hω₀ : Continuous ω₀)
    (hω₀c : HasCompactSupport ω₀)
    (hsol : IsNormalizedRescaledSolutionOn sol cl cω cθ (Ici 0)) (hinit : HasInitialData sol ω₀ θ₀)
    (hcl : ∀ t, 0 ≤ t → cl t = P.spatialRate)
    (hnear : ∀ t, 0 ≤ t → StaysNearProfile P sol cω t)
    (hsmooth : ∀ t, 0 ≤ t → ContDiffOn ℝ ∞ (fun x ↦ sol.vorticity x t) {x | 0 ≤ x 1} ∧
      ContDiffOn ℝ ∞ (fun x ↦ sol.temperature x t) {x | 0 ≤ x 1})
    (henergy : ∀ t, 0 ≤ t →
      MemLp (fun x ↦ vorticityStreamVelocity sol x t) 2 (volume.restrict upperHalfPlane))
    (hgreen : ∀ t, 0 ≤ t → ∀ x : ℝ^2, 0 ≤ x 1 → sol.streamFunction x t =
      GreenFunction.halfSpaceGreenPotential (fun y ↦ sol.vorticity y t) x)
    (hrate : P.vorticityRate + 100 * (energyThreshold : ℝ) < 0)
    (hprofile : ENNReal.ofReal (200 * energyThreshold) < supNormOn upperHalfPlane P.vorticity) :
    BlowsUpNearProfile P ω₀ θ₀ :=
  blowsUpNearProfile_of_floor hω₀ hω₀c hsol hinit hcl hnear hsmooth henergy hgreen hrate
    (hasVorticityFloor_of_profile hnear hprofile)

/-- The profile-height test gives one physical blowup without a uniqueness hypothesis. -/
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
  obtain ⟨hT, hsolution, hzero, -, htend⟩ := blowup_of_rescaled_bounds hsol hcl hnear hrate hprofile
  refine ⟨ω₀, θ₀, hω₀, hθ₀, hω₀c, hθ₀c, hsym, _, hT, _, hsolution, ?_,
    physicalSlices_of_rescaled hω₀.continuous hω₀c hsol hinit hnear hsmooth henergy hrate, htend⟩
  intro x hx
  rw [(hzero x).1, (hzero x).2]
  exact hinit x hx

end Blowup

end Boussinesq.BoundaryBlowup
