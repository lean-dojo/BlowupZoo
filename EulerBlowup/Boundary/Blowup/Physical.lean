/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.GlobalSolution
public import EulerBlowup.Boundary.Stability.TruncatedProfile
public import EulerBlowup.Boundary.Blowup.LiftSolution
public import EulerBlowup.Boundary.Blowup.Descent
public import EulerBlowup.Boundary.Blowup.Energy
public import EulerBlowup.Boundary.Stability.ProfileStream
public import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.Clock

/-!
# From the global solution to physical blowup

## Motivation

The closing argument gives a solution that is global in rescaled time and stays near the
truncated profile. Why does the corresponding physical solution live only for a finite time, and
why is its vorticity unbounded at that time? (step 6 of the Euler outline, question `bb-steps`)

## The idea

Chen and Hou, Part I, Section 6.5, pass from the nonlinear stability of the rescaled Euler system
to finite-time blowup "following the argument in [chen2019finite2]". For the global solution
`IsGlobalWallSolution` of the closing argument the proof is the following.

On `[0, ∞)` the dilation rate is `c̄_l` and the vorticity rate satisfies
`c_ω ≤ c̄_ω + 100 E_* < 0`. The normalized rescaling agrees with the rescaling
`ofRates C₀ c̄_l c_ω(max · 0)` of the clock (`IsWallNormalizationSetting.eqOn_ofRates`), whose
amplitude `C_ω = exp ∫ c_ω` is integrable on `(0, ∞)`: the lifetime `T = ∫₀^∞ C_ω` is finite and
positive, the clock maps `[0, ∞)` onto `[0, T)` inside the life span of the physical solution,
and `C_ω(t⁻¹(t))⁻¹ → ∞` as `t → T⁻`. At the fixed interior observation the rescaled vorticity has
magnitude at least `κ > 0`, so the physical vorticity at `C_l(τ) x` is at least `κ / C_ω(τ)`
and tends to infinity (`IsGlobalWallSolution.blowup_of_observation`). The lift to the cylinder
(`exists_axisymmetricFields`) turns this into blowup in the cylinder (`BlowsUpInCylinder`): the
angular vorticity at the physical point `(r, z) = (1 - y, x)` is `r` times the vorticity of the
wall system, with `r ≥ 7/8` there, and the square of the angular momentum `r u^θ` is the
temperature; the velocity has finite energy at every time of `[0, T)`, and on the closed cell of
(6.12) the normalized rescaling, with clock onto `[0, T)`, is the rescaling (6.10) of the lifted
fields (vorticity, temperature and stream function), which stays near the truncated profile
with the bounds of Theorem 5 (`blowsUpInCylinder_of_isGlobalWallSolution`). The lifted solution
has its supports below `1/16` about the wall point and an angular vorticity odd in `z`, and it is
the only solution with these two properties from the lifted data
(`IsClassicalAxisymmetricSolutionOn.isUniqueCylinderSolution`, `Descent.lean`).

## Main results

* `wallBlowupClock P Q J C₀` (definition): the clock `ofRates C₀ c̄_l c_ω(max · 0)`.
* `IsGlobalWallSolution.eq_wallBlowupClock`: the normalized rescaling is this clock on `[0, ∞)`
  (**all** global solutions near the wall).
* `IsGlobalWallSolution.spatialScale_le`: for `c̄_l ≥ 0` the spatial scale is at most `C₀` at the
  nonnegative rescaled times.
* `IsGlobalWallSolution.blowup`: if `c̄_ω + 100 E_* < 0`, `c̄_l ≥ 0`, `C₀ ν ≤ 1/16` and `x` is a
  point with `|x| < ν` and `|ω̄(x)| > 200 E_*`, there is `T > 0` with `[0, T)` in the life span
  of the physical solution, the clock maps `[0, ∞)` onto `[0, T)`, along the points `C_l(τ(t)) x`
  the physical vorticity is at least
  `C_ω(τ(t))⁻¹ (|ω̄(x)| - 200 E_*)`, and it tends to infinity as `t → T⁻` (all global solutions
  near the wall, cutoffs and such points).
* `blowsUpInCylinder_of_isGlobalWallSolution`: `BlowsUpInCylinder` from the interior observation
  and `P.Spec`, for a physical solution with slices of order `k ≥ 9` from smooth physical data
  `(ω_p, a_p²)` with the symmetries, supported in the disk of radius `1/16`, with
  `a_p(C₀ y) = √C₀ a₀(y)`; its solution in the cylinder is unique in the class of
  `IsUniqueCylinderSolution`.

## Relations

The class `IsGlobalWallSolution` is defined in `Stability/GlobalSolution.lean` and produced by
the closing argument (`exists_closing_of_certificates`, `Stability/Closing.lean`). The rescaling
`wallRescaling` and its laws are in `Normalization/Rescaling.lean`, the identification with a
clock `IsWallNormalizationSetting.eqOn_ofRates` in `Normalization/Existence.lean`, and the facts
on the clock `ofRates` (finite lifetime, image of `[0, ∞)`, growth of the amplitude) in PDEAtlas.
The lift `exists_axisymmetricFields` is in `LiftSolution.lean`, the finite energy
`IsClassicalAxisymmetricSolutionOn.hasFiniteEnergy` in `Energy.lean`, the bounds at every time
`IsGlobalWallSolution.staysNearTruncatedProfile` in `Stability/GlobalSolution.lean`, the rescaled
stream of the truncated profile in `Stability/ProfileStream.lean`, and the statement
`BlowsUpInCylinder` in `Interfaces/Statements.lean`.

`stableCylinderBlowup_of_certificates` (`FiniteTime.lean`) applies
`blowsUpInCylinder_of_isGlobalWallSolution` to the solution of the closing argument, with the
point `x` and the negativity of the rate taken from the numerical bounds. The Boussinesq
counterpart is `Boussinesq.BoundaryBlowup.blowsUpNearProfile_of_rescaled`
(`BoussinesqBlowup/Boundary/Blowup/Physical.lean`).

## What stays open

Nothing in this module. The global solution, the inequality `c̄_ω + 100 E_* < 0` and the point
`x` are hypotheses here. The blowup time `T` is the lifetime of the clock; it is not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Section 6.5.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup Boussinesq.DynamicRescalingData
open Boussinesq.HalfPlane (lifeSpan)
open scoped ENNReal NNReal Topology ContDiff

set_option linter.missingDocs true

/-- The clock of the blowup argument: `ofRates C₀` with the constant dilation rate `c̄_l` of the
profile and the vorticity rate `c_ω(max τ 0)` of the normalized rescaling. -/
def wallBlowupClock (P : FrozenProfile) (Q : VorticityStreamFields) (J : Set ℝ) (C₀ : ℝ) :
    DynamicRescalingData :=
  ofRates C₀ (fun _ ↦ P.spatialRate) (fun τ ↦ (wallRescaling Q J C₀).vorticityRate (max τ 0))

namespace IsGlobalWallSolution

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν C₀ : ℝ} {ω₀ θ₀ : ℝ^2 → ℝ}
  {Q : VorticityStreamFields} {v : ℝ → ℝ^2 → ℝ^2} {Tp : ℝ≥0∞} {J : Set ℝ}
  (h : IsGlobalWallSolution P χ ν C₀ ω₀ θ₀ Q v Tp J)
include h

/-- The vorticity rate `c_ω(max τ 0)` is continuous on the line. -/
theorem continuous_vorticityRate_max :
    Continuous fun τ ↦ (wallRescaling Q J C₀).vorticityRate (max τ 0) :=
  ((h.setting.continuousOn_vorticityRate (C₀ := C₀)).mono
    fun σ (hσ : σ ∈ Ici (0 : ℝ)) ↦ h.global σ (mem_Ici.1 hσ)).comp_continuous
    (continuous_id.max continuous_const) fun τ ↦ mem_Ici.2 (le_max_right τ 0)

/-- The normalized rescaling is the blowup clock at the nonnegative rescaled times. -/
theorem eq_wallBlowupClock {σ : ℝ} (hσ : 0 ≤ σ) :
    (wallRescaling Q J C₀).physicalTime σ = (wallBlowupClock P Q J C₀).physicalTime σ ∧
      (wallRescaling Q J C₀).vorticityScale σ = (wallBlowupClock P Q J C₀).vorticityScale σ ∧
      (wallRescaling Q J C₀).spatialScale σ = (wallBlowupClock P Q J C₀).spatialScale σ := by
  have hq : Icc 0 σ ⊆ wallRescaledTimes Q J := fun s hs ↦ h.global s hs.1
  have := h.setting.eqOn_ofRates h.scale_pos (cl := fun _ ↦ P.spatialRate)
    (cω := fun τ ↦ (wallRescaling Q J C₀).vorticityRate (max τ 0)) continuous_const
    h.continuous_vorticityRate_max hq (fun s hs ↦ (h.spatialRate s hs.1).symm)
    (fun s hs ↦ by simp only [max_eq_left hs.1]) σ ⟨hσ, le_rfl⟩
  exact ⟨this.1, this.2.1, this.2.2.1⟩

/-- For `c̄_l ≥ 0` the spatial scale is at most `C₀` at the nonnegative rescaled times. -/
theorem spatialScale_le (hcl : 0 ≤ P.spatialRate) {σ : ℝ} (hσ : 0 ≤ σ) :
    (wallRescaling Q J C₀).spatialScale σ ≤ C₀ := by
  rw [(h.eq_wallBlowupClock hσ).2.2, wallBlowupClock, ofRates_spatialScale,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have : Real.exp (-(σ * P.spatialRate)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  nlinarith [h.scale_pos, Real.exp_pos (-(σ * P.spatialRate))]

/-- The reciprocal vorticity scale turns any fixed positive interior observation of the
rescaled solution into physical blowup. Its size may depend on the solution. -/
theorem blowup_of_observation (hcl : 0 ≤ P.spatialRate) (hC₀ν : C₀ * ν ≤ 1 / 16)
    (hrate : P.vorticityRate + 100 * (energyThreshold : ℝ) < 0) {x : ℝ^2} (hx : 0 < x 1)
    (hxν : ‖x‖ < ν) {κ : ℝ} (hκpos : 0 < κ)
    (floor : ∀ σ ≥ 0, κ ≤ |(wallRescaledSolution Q J C₀).vorticity x σ|) :
    ∃ T : ℝ, 0 < T ∧ ENNReal.ofReal T ≤ Tp ∧ (∀ t ∈ Ico 0 T, t ∈ lifeSpan Tp) ∧
      (wallRescaling Q J C₀).physicalTime '' Ici 0 = Ico 0 T ∧
      ∃ τ : ℝ → ℝ, (∀ t ∈ Ico 0 T, 0 ≤ τ t ∧ (wallRescaling Q J C₀).physicalTime (τ t) = t ∧
        0 < ((wallRescaling Q J C₀).spatialScale (τ t) • x) 1 ∧
        ‖(wallRescaling Q J C₀).spatialScale (τ t) • x‖ < 1 / 8 ∧
        ((wallRescaling Q J C₀).vorticityScale (τ t))⁻¹ * κ ≤
          |Q.vorticity ((wallRescaling Q J C₀).spatialScale (τ t) • x) t|) ∧
      Tendsto (fun t ↦ |Q.vorticity ((wallRescaling Q J C₀).spatialScale (τ t) • x) t|)
        (𝓝[<] T) atTop := by
  set D := wallRescaling Q J C₀ with hD
  set B := wallBlowupClock P Q J C₀ with hB
  have hC₀ := h.scale_pos
  have hcω := h.continuous_vorticityRate_max
  set γ : ℝ := -(P.vorticityRate + 100 * (energyThreshold : ℝ)) with hγdef
  have hγ : 0 < γ := by linarith
  have hle : ∀ τ ∈ Ici (0 : ℝ), D.vorticityRate (max τ 0) ≤ -γ := fun τ hτ ↦ by
    rw [max_eq_left (show (0 : ℝ) ≤ τ from hτ)]
    have := (abs_lt.1 (h.vorticityRate τ hτ)).2
    linarith
  set T := B.lifetime with hT
  have hTpos : 0 < T := lifetime_ofRates_pos hcω hγ hle
  have himage : B.physicalTime '' Ici 0 = Ico 0 T := physicalTime_ofRates_image_Ici hcω hγ hle
  -- the rescaled time of a physical time of `[0, T)`
  have hrt : ∀ t ∈ Ico 0 T, 0 ≤ B.rescaledTime t ∧ B.physicalTime (B.rescaledTime t) = t := by
    intro t ht
    rw [← himage] at ht
    obtain ⟨σ, hσ, rfl⟩ := ht
    rw [hB, wallBlowupClock, rescaledTime_ofRates_physicalTime _ hcω]
    exact ⟨hσ, rfl⟩
  have hDt : ∀ t ∈ Ico 0 T, D.physicalTime (B.rescaledTime t) = t := fun t ht ↦ by
    rw [(h.eq_wallBlowupClock (hrt t ht).1).1]
    exact (hrt t ht).2
  have hlife : ∀ t ∈ Ico 0 T, t ∈ lifeSpan Tp := fun t ht ↦ by
    rw [← hDt t ht]
    exact h.setting.physicalTime_mem_lifeSpan (C₀ := C₀) (h.global _ (hrt t ht).1) (hrt t ht).1
  have hTTp : ENNReal.ofReal T ≤ Tp := by
    by_contra hlt
    push Not at hlt
    have hne : Tp ≠ ⊤ := ne_top_of_lt hlt
    have hs : Tp.toReal < T := by
      rw [← ENNReal.ofReal_toReal hne] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hTpos).1 hlt
    have := (hlife Tp.toReal ⟨ENNReal.toReal_nonneg, hs⟩).2
    rw [ENNReal.ofReal_toReal hne] at this
    exact lt_irrefl _ this
  -- the lower bound along the points `C_l(τ(t)) x`
  have hpoint : ∀ t ∈ Ico 0 T, 0 < (D.spatialScale (B.rescaledTime t) • x) 1 ∧
      ‖D.spatialScale (B.rescaledTime t) • x‖ < 1 / 8 ∧
      (D.vorticityScale (B.rescaledTime t))⁻¹ * κ ≤
        |Q.vorticity (D.spatialScale (B.rescaledTime t) • x) t| := by
    intro t ht
    set σ := B.rescaledTime t with hσdef
    have hσ : 0 ≤ σ := (hrt t ht).1
    have hlaws := h.setting.satisfiesDynamicRescalingLawsAt h.scale_pos (h.global σ hσ)
    have hL : 0 < D.spatialScale σ := hlaws.spatialScale_pos
    have hω : 0 < D.vorticityScale σ := DynamicRescalingData.physicalVorticityScale_pos _ _
    have hLC := h.spatialScale_le hcl hσ
    have hLx : D.spatialScale σ * ‖x‖ < 1 / 16 := by
      have : D.spatialScale σ * ‖x‖ ≤ C₀ * ‖x‖ :=
        mul_le_mul_of_nonneg_right hLC (norm_nonneg x)
      have : C₀ * ‖x‖ < C₀ * ν := mul_lt_mul_of_pos_left hxν hC₀
      linarith
    have hy1 : 0 < (D.spatialScale σ • x) 1 := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact mul_pos hL hx
    have hyn : ‖D.spatialScale σ • x‖ < 1 / 8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
      linarith
    have hrep : (wallRescaledSolution Q J C₀).vorticity x σ =
        D.vorticityScale σ * Q.vorticity (D.spatialScale σ • x) t := by
      change D.vorticityScale σ * Q.reflectTimeZero.vorticity (D.spatialScale σ • x)
        (D.physicalTime σ) = _
      rw [hDt t ht, Q.reflectTimeZero_vorticity ht.1]
    have hlow := floor σ hσ
    rw [hrep, abs_mul, abs_of_pos hω] at hlow
    refine ⟨hy1, hyn, ?_⟩
    rw [inv_mul_le_iff₀ hω]
    exact hlow
  have hDimage : D.physicalTime '' Ici 0 = Ico 0 T := by
    rw [← himage]
    exact image_congr fun σ hσ ↦ (h.eq_wallBlowupClock hσ).1
  refine ⟨T, hTpos, hTTp, hlife, hDimage, B.rescaledTime, fun t ht ↦ ⟨(hrt t ht).1, hDt t ht,
    (hpoint t ht).1, (hpoint t ht).2.1, (hpoint t ht).2.2⟩, ?_⟩
  -- the growth of the amplitude
  have hamp := tendsto_inv_vorticityScale_rescaledTime_ofRates (l₀ := C₀)
    (cl := fun _ ↦ P.spatialRate) hcω hγ hle
  have hgrow : Tendsto (fun t ↦ (B.vorticityScale (B.rescaledTime t))⁻¹ * κ) (𝓝[<] T) atTop :=
    hamp.atTop_mul_const hκpos
  refine tendsto_atTop_mono' _ ?_ hgrow
  filter_upwards [Ioo_mem_nhdsLT hTpos] with t ht
  have htI : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  rw [← (h.eq_wallBlowupClock (hrt t htI).1).2.1]
  exact (hpoint t htI).2.2

/-- **The physical vorticity blows up at the finite lifetime of the clock** (Part I, Section 6.5).
Let `c̄_ω + 100 E_* < 0`, `c̄_l ≥ 0`, `C₀ ν ≤ 1/16`, and let `x` be a point of the upper half-plane
with `|x| < ν` and `|ω̄(x)| > 200 E_*`. There are `T > 0` with `[0, T)` in the life span of the
physical solution, and rescaled times `τ(t) ≥ 0` with `t(τ(t)) = t`, such that along the points
`C_l(τ(t)) x` (in the half-disk of radius `1/8`) the physical vorticity is at least
`C_ω(τ(t))⁻¹ (|ω̄(x)| - 200 E_*)` and tends to infinity as `t → T⁻`. -/
theorem blowup (hχ : IsTruncationCutoff χ) (hcl : 0 ≤ P.spatialRate) (hC₀ν : C₀ * ν ≤ 1 / 16)
    (hrate : P.vorticityRate + 100 * (energyThreshold : ℝ) < 0) {x : ℝ^2} (hx : 0 < x 1)
    (hxν : ‖x‖ < ν) (hxp : 200 * (energyThreshold : ℝ) < |P.vorticity x|) :
    ∃ T : ℝ, 0 < T ∧ ENNReal.ofReal T ≤ Tp ∧ (∀ t ∈ Ico 0 T, t ∈ lifeSpan Tp) ∧
      (wallRescaling Q J C₀).physicalTime '' Ici 0 = Ico 0 T ∧
      ∃ τ : ℝ → ℝ, (∀ t ∈ Ico 0 T, 0 ≤ τ t ∧ (wallRescaling Q J C₀).physicalTime (τ t) = t ∧
        0 < ((wallRescaling Q J C₀).spatialScale (τ t) • x) 1 ∧
        ‖(wallRescaling Q J C₀).spatialScale (τ t) • x‖ < 1 / 8 ∧
        ((wallRescaling Q J C₀).vorticityScale (τ t))⁻¹ *
            (|P.vorticity x| - 200 * energyThreshold) ≤
          |Q.vorticity ((wallRescaling Q J C₀).spatialScale (τ t) • x) t|) ∧
      Tendsto (fun t ↦ |Q.vorticity ((wallRescaling Q J C₀).spatialScale (τ t) • x) t|)
        (𝓝[<] T) atTop := by
  apply h.blowup_of_observation hcl hC₀ν hrate hx hxν (sub_pos.mpr hxp)
  intro σ hσ
  set D := wallRescaling Q J C₀
  have hL : 0 < D.spatialScale σ :=
    (h.setting.satisfiesDynamicRescalingLawsAt h.scale_pos (h.global σ hσ)).spatialScale_pos
  have hLx : D.spatialScale σ * ‖x‖ < 1 / 16 := by
    have := mul_le_mul_of_nonneg_right (h.spatialScale_le hcl hσ) (norm_nonneg x)
    linarith [mul_lt_mul_of_pos_left hxν h.scale_pos]
  have h0' : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le (p := 2) x 0
  have h1' : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le (p := 2) x 1
  have hxL : ‖x‖ < 1 / D.spatialScale σ := by
    rw [lt_div_iff₀ hL]
    linarith
  have hdom : x ∈ rescaledDomain (D.spatialScale σ) :=
    ⟨h0'.trans_lt hxL, hx, ((le_abs_self (x 1)).trans h1').trans_lt hxL⟩
  have hsup := h.vorticity σ hσ
  have hnear : |(wallRescaledSolution Q J C₀).vorticity x σ - (truncatedProfile P χ ν).1 x| <
      200 * energyThreshold := by
    have h1 : ‖(wallRescaledSolution Q J C₀).vorticity x σ - (truncatedProfile P χ ν).1 x‖ₑ ≤
        supNormOn (rescaledDomain (D.spatialScale σ))
          (fun x ↦ (wallRescaledSolution Q J C₀).vorticity x σ -
            (truncatedProfile P χ ν).1 x) :=
      le_iSup₂_of_le (f := fun y (_ : y ∈ rescaledDomain (D.spatialScale σ)) ↦
        ‖(wallRescaledSolution Q J C₀).vorticity y σ - (truncatedProfile P χ ν).1 y‖ₑ) x hdom
        le_rfl
    have h2 := h1.trans_lt hsup
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff (by norm_num [energyThreshold])]
      at h2
    exact h2
  rw [truncatedProfile_fst_eq hχ ((norm_nonneg _).trans_lt hxν) hxν.le] at hnear
  have htri := abs_sub_abs_le_abs_sub (P.vorticity x)
    ((wallRescaledSolution Q J C₀).vorticity x σ)
  rw [abs_sub_comm] at htri
  linarith

end IsGlobalWallSolution

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν C₀ : ℝ} {ω₀ θ₀ a₀ : ℝ^2 → ℝ}
  {Q : VorticityStreamFields} {v : ℝ → ℝ^2 → ℝ^2} {Tp : ℝ≥0∞} {J : Set ℝ}

/-- A point of the closed cell `|x| ≤ C⁻¹`, `0 ≤ y ≤ C⁻¹` dilated by `C > 0` lies in the closed
cell of scale `1`. -/
private theorem smul_mem_closedRescaledCell {C : ℝ} (hC : 0 < C) {x : ℝ^2} (h0 : |x 0| ≤ 1 / C)
    (h1 : 0 ≤ x 1) (h2 : x 1 ≤ 1 / C) : C • x ∈ closedRescaledCell 1 := by
  have hCC : C * (1 / C) = 1 := mul_one_div_cancel hC.ne'
  simp only [closedRescaledCell, Set.mem_ofPred_eq, div_one, PiLp.smul_apply, smul_eq_mul,
    abs_mul, abs_of_pos hC]
  refine ⟨?_, mul_nonneg hC.le h1, ?_⟩
  · calc C * |x 0| ≤ C * (1 / C) := mul_le_mul_of_nonneg_left h0 hC.le
      _ = 1 := hCC
  · calc C * x 1 ≤ C * (1 / C) := mul_le_mul_of_nonneg_left h2 hC.le
      _ = 1 := hCC

private theorem tendsto_supNorm_of_wallObservation {F : AxisymmetricFields} {T : ℝ}
    (hT : 0 < T) (y : ℝ → ℝ^2)
    (hpos : ∀ t ∈ Ico 0 T, 0 < y t 1) (hnorm : ∀ t ∈ Ico 0 T, ‖y t‖ < 1 / 8)
    (hrel : ∀ t ∈ Ico 0 T, ∀ x ∈ closedRescaledCell 1,
      F.vorticity (physicalPoint 1 x) t = (1 - x 1) * Q.vorticity x t)
    (htend : Tendsto (fun t ↦ |Q.vorticity (y t) t|) (𝓝[<] T) atTop) :
    Tendsto (fun t ↦ supNormOn meridian (fun p ↦ F.vorticity p t)) (𝓝[<] T) (𝓝 ⊤) := by
  have hgrow : Tendsto (fun t ↦ ENNReal.ofReal (7 / 8 * |Q.vorticity (y t) t|)) (𝓝[<] T)
      (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (htend.const_mul_atTop (by norm_num))
  refine tendsto_nhds_top_mono hgrow ?_
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  have htI : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  have hy0 : 0 < y t 1 := hpos t htI
  have hyn' : ‖y t‖ < 1 / 8 := hnorm t htI
  have hy1' : y t 1 ≤ ‖y t‖ := by
    have : |y t 1| ≤ ‖y t‖ := by simpa using PiLp.norm_apply_le (p := 2) (y t) 1
    exact (le_abs_self _).trans this
  have hmem : physicalPoint 1 (y t) ∈ meridian := by
    change 0 < 1 - 1 * y t 1 ∧ 1 - 1 * y t 1 < 1
    constructor <;> linarith
  have hcell : y t ∈ closedRescaledCell 1 := by
    have : |y t 0| ≤ ‖y t‖ := by simpa using PiLp.norm_apply_le (p := 2) (y t) 0
    simp only [closedRescaledCell, Set.mem_ofPred_eq, div_one]
    exact ⟨by linarith, hy0.le, by linarith⟩
  have hval := hrel t htI (y t) hcell
  calc ENNReal.ofReal (7 / 8 * |Q.vorticity (y t) t|)
      ≤ ENNReal.ofReal |F.vorticity (physicalPoint 1 (y t)) t| := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hval, abs_mul, abs_of_pos (show (0 : ℝ) < 1 - y t 1 by linarith)]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = ‖F.vorticity (physicalPoint 1 (y t)) t‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
    _ ≤ supNormOn meridian (fun p ↦ F.vorticity p t) :=
        le_iSup₂_of_le (f := fun p (_ : p ∈ meridian) ↦ ‖F.vorticity p t‖ₑ) _ hmem le_rfl

/-- One cylindrical blowup from a wall observation and smooth supported physical data. -/
theorem finiteTimeBlowup_of_isGlobalWallSolution (h : IsGlobalWallSolution P χ ν C₀ ω₀ θ₀ Q v Tp J)
    (hχ : IsTruncationCutoff χ) (hcl : 0 ≤ P.spatialRate) (hC₀ν : C₀ * ν ≤ 1 / 16)
    (hrate : P.vorticityRate + 100 * (energyThreshold : ℝ) < 0) {x : ℝ^2} (hx : 0 < x 1)
    (hxν : ‖x‖ < ν) (hxp : 200 * (energyThreshold : ℝ) < |P.vorticity x|)
    {k : ℕ} {α : ℝ≥0} (hk : 9 ≤ k) (hslices : HasWallSlicesOn k α Q Tp)
    {ωp ap : ℝ^2 → ℝ} (hωp : ContDiff ℝ ∞ ωp) (hap : ContDiff ℝ ∞ ap)
    (hωpodd : ∀ y, ωp (PDE.Common.coordinateReflection 0 y) = -ωp y)
    (hapeven : ∀ y, ap (PDE.Common.coordinateReflection 0 y) = ap y)
    (hsupp : ∀ y : ℝ^2, 1 / 16 ≤ ‖y‖ → ωp y = 0 ∧ ap y = 0)
    (hinit : ∀ y : ℝ^2, 0 ≤ y 1 → Q.vorticity y 0 = ωp y ∧ Q.temperature y 0 = ap y ^ 2) :
    FiniteTimeBlowup := by
  obtain ⟨T, hT, -, hlife, -, τ, hτ, htend⟩ := h.blowup hχ hcl hC₀ν hrate hx hxν hxp
  have hTp : 0 < Tp := by
    have := (hlife 0 ⟨le_rfl, hT⟩).2
    rwa [ENNReal.ofReal_zero] at this
  obtain ⟨F, u₀, ω₀', hF, hcs, hao, hu₀, hω₀, heven, hodd, hper, hsupp', hinit', hrel, -⟩ :=
    exists_axisymmetricFields hk h.setting.solution hslices h.setting.particle hTp hωp hap
      hωpodd hapeven hsupp hinit
  have hFT := hF.mono fun t ht ↦ hlife t ht
  have hcsT := hcs.mono fun t ht ↦ hlife t ht
  have haoT := hao.mono fun t ht ↦ hlife t ht
  refine ⟨u₀, ω₀', hu₀, hω₀, heven, hodd, hper, fun p hp hr ↦ hsupp' p hp (by linarith), T, hT,
    F, hFT, hinit', ?_, hcsT, haoT, hFT.isUniqueCylinderSolution hcsT haoT hinit'⟩
  exact tendsto_supNorm_of_wallObservation hT _ (fun t ht ↦ (hτ t ht).2.2.1)
    (fun t ht ↦ (hτ t ht).2.2.2.1) (fun t ht ↦ hrel t (hlife t ht)) htend

/-- **Nearly self-similar blowup from a global rescaled solution** (Part I, Section 6.5) for
the inviscid, unforced 3D axisymmetric Euler equations with swirl in a periodic cylinder with a
solid wall. Under the hypotheses of `IsGlobalWallSolution.blowup`, for a
profile with `P.Spec` and a physical solution with slices of class `C^{k,α}`, `k ≥ 9`, from smooth
physical data `(ω_p, a_p²)`, odd and even in `x` and supported in the disk of radius `1/16`, with
`a_p(C₀ y) = √C₀ a₀(y)` and `ω_p(C₀ y) = ω₀(y)`, the data `(ω₀, a₀²)` blow up in the cylinder
(`BlowsUpInCylinder`): the lift to the cylinder is a classical solution on `[0, T)` from smooth
data near the wall whose angular momentum is `a_p` and whose angular vorticity is `r ω_p`, its
velocity has finite energy, its angular vorticity is unbounded as `t → T⁻`, and on the closed
rescaled cell of (6.12) it is the normalized rescaling of the wall solution (vorticity,
temperature and stream function), which satisfies the bounds of Theorem 5 at every rescaled time.

This is the step from rescaled to physical variables of the blowup theorem. Proof:
`IsGlobalWallSolution.blowup` gives the time `T`, the clock onto `[0, T)` and the growth of the
vorticity of the wall system along the points `C_l(τ(t)) x`; `exists_axisymmetricFields` lifts
the solution to the cylinder, where the angular vorticity at the corresponding point is `r ≥ 7/8`
times that vorticity and the square of the angular momentum is the temperature; the energy is
`IsClassicalAxisymmetricSolutionOn.hasFiniteEnergy`, the bounds
`IsGlobalWallSolution.staysNearTruncatedProfile`, the control and the uniqueness of the rescaled
solution `IsGlobalWallSolution.hasWallControlOn` and
`IsGlobalWallSolution.isUniqueWallRescaledSolution`, the class and the uniqueness of the solution
in the cylinder `liftFields_hasCylinderSupportsOn`, `liftFields_isAxiallyOddOn` (through
`exists_axisymmetricFields`) and `IsClassicalAxisymmetricSolutionOn.isUniqueCylinderSolution`
(`Descent.lean`), and a rescaled stream of the truncated profile
exists since `8 C₀ ν ≤ 1/2` (`exists_isRescaledStream_truncatedProfile`). -/
theorem blowsUpInCylinder_of_isGlobalWallSolution
    (h : IsGlobalWallSolution P χ ν C₀ ω₀ (fun x ↦ a₀ x ^ 2) Q v Tp J) (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) (hcl : 0 ≤ P.spatialRate) (hC₀ν : C₀ * ν ≤ 1 / 16)
    (hrate : P.vorticityRate + 100 * (energyThreshold : ℝ) < 0) {x : ℝ^2} (hx : 0 < x 1)
    (hxν : ‖x‖ < ν) {κ : ℝ} (hκpos : 0 < κ)
    (floor : ∀ σ ≥ 0, κ ≤ |(wallRescaledSolution Q J C₀).vorticity x σ|)
    {k : ℕ} {α : ℝ≥0} (hk : 9 ≤ k) (hslices : HasWallSlicesOn k α Q Tp)
    {ωp ap : ℝ^2 → ℝ} (hωp : ContDiff ℝ ∞ ωp) (hap : ContDiff ℝ ∞ ap)
    (hωpodd : ∀ y, ωp (PDE.Common.coordinateReflection 0 y) = -ωp y)
    (hapeven : ∀ y, ap (PDE.Common.coordinateReflection 0 y) = ap y)
    (hsupp : ∀ y : ℝ^2, 1 / 16 ≤ ‖y‖ → ωp y = 0 ∧ ap y = 0)
    (hinit : ∀ y : ℝ^2, 0 ≤ y 1 → Q.vorticity y 0 = ωp y ∧ Q.temperature y 0 = ap y ^ 2)
    (hap₀ : ∀ y, ap (C₀ • y) = √C₀ * a₀ y) (hωp₀ : ∀ y, ωp (C₀ • y) = ω₀ y) :
    BlowsUpInCylinder P χ ν C₀ ω₀ a₀ := by
  obtain ⟨T, hT, -, hlife, himage, τ, hτ, htend⟩ :=
    h.blowup_of_observation hcl hC₀ν hrate hx hxν hκpos floor
  have hTp : 0 < Tp := by
    have := (hlife 0 ⟨le_rfl, hT⟩).2
    rwa [ENNReal.ofReal_zero] at this
  obtain ⟨F, u₀, ω₀', hF, hcs, hao, hu₀, hω₀, heven, hodd, hper, hsupp', hinit', hrel, hθrel,
      hψrel, hu₀rel⟩ :=
    exists_axisymmetricFields hk h.setting.solution hslices h.setting.particle hTp hωp hap
      hωpodd hapeven hsupp hinit
  have hFT := hF.mono fun t ht ↦ hlife t ht
  have hcsT := hcs.mono fun t ht ↦ hlife t ht
  have haoT := hao.mono fun t ht ↦ hlife t ht
  set D := wallRescaling Q J C₀ with hD
  have hC₀ := h.scale_pos
  have hν : 0 < ν := lt_of_le_of_lt (norm_nonneg x) hxν
  refine ⟨u₀, ω₀', hu₀, hω₀, heven, hodd, hper, hsupp', ?_, T, hT, F, hFT, hinit',
    fun t ht ↦ hFT.hasFiniteEnergy ht, ?_, hcsT, haoT,
    hFT.isUniqueCylinderSolution hcsT haoT hinit', D, wallRescaledSolution Q J C₀, himage,
    (h.setting.isRescaledSolutionOn hC₀).mono fun σ (hσ : σ ∈ Ici (0 : ℝ)) ↦
      ⟨h.global σ hσ, hσ⟩, h.hasWallControlOn, h.isUniqueWallRescaledSolution,
    h.setting.spatialScale_zero C₀, h.initial,
    exists_isRescaledStream_truncatedProfile hP hχ hν hC₀ (by linarith),
    fun σ hσ ↦ ⟨h.setting.satisfiesDynamicRescalingLawsAt hC₀ (h.global σ hσ), ?_, ?_, ?_,
      h.staysNearTruncatedProfile hσ⟩⟩
  · -- at `(1 - C₀ y, C₀ x)` the angular momentum of the data is `√C₀ a₀`, the vorticity `r ω₀`
    intro y hy0 hy hy1
    have hcell := smul_mem_closedRescaledCell hC₀ hy0 hy hy1
    have hpt : physicalPoint 1 (C₀ • y) = WithLp.toLp 2 ![radius C₀ y, C₀ * y 0] := by
      simp [physicalPoint, radius]
    have hr : radius C₀ y = 1 - (C₀ • y) 1 := by simp [radius]
    rw [← hpt, hr]
    exact ⟨by rw [(hu₀rel _ hcell).1, hap₀], by rw [(hu₀rel _ hcell).2, hωp₀]⟩
  · exact tendsto_supNorm_of_wallObservation hT _ (fun t ht ↦ (hτ t ht).2.2.1)
      (fun t ht ↦ (hτ t ht).2.2.2.1) (fun t ht ↦ hrel t (hlife t ht)) htend
  · -- on the closed cell the angular vorticity is `r C_ω⁻¹` times the rescaled vorticity
    intro y hy0 hy hy1
    have htI : D.physicalTime σ ∈ Ico 0 T := himage ▸ mem_image_of_mem _ hσ
    have hω : 0 < D.vorticityScale σ := DynamicRescalingData.physicalVorticityScale_pos _ _
    have hcell : D.spatialScale σ • y ∈ closedRescaledCell 1 := smul_mem_closedRescaledCell
      (h.setting.satisfiesDynamicRescalingLawsAt hC₀ (h.global σ hσ)).spatialScale_pos hy0 hy hy1
    have hpt : physicalPoint 1 (D.spatialScale σ • y) =
        WithLp.toLp 2 ![radius (D.spatialScale σ) y, D.spatialScale σ * y 0] := by
      simp [physicalPoint, radius]
    have hrep : (wallRescaledSolution Q J C₀).vorticity y σ =
        D.vorticityScale σ * Q.vorticity (D.spatialScale σ • y) (D.physicalTime σ) := by
      change D.vorticityScale σ * Q.reflectTimeZero.vorticity (D.spatialScale σ • y)
        (D.physicalTime σ) = _
      rw [Q.reflectTimeZero_vorticity htI.1]
    rw [← hpt, hrel _ (hlife _ htI) _ hcell, hrep, mul_assoc, inv_mul_cancel_left₀ hω.ne']
    simp [radius]
  · -- on the closed cell the rescaled temperature is `C_θ (r u^θ)²`
    intro y hy0 hy hy1
    have htI : D.physicalTime σ ∈ Ico 0 T := himage ▸ mem_image_of_mem _ hσ
    have hcell : D.spatialScale σ • y ∈ closedRescaledCell 1 := smul_mem_closedRescaledCell
      (h.setting.satisfiesDynamicRescalingLawsAt hC₀ (h.global σ hσ)).spatialScale_pos hy0 hy hy1
    have hpt : physicalPoint 1 (D.spatialScale σ • y) =
        WithLp.toLp 2 ![radius (D.spatialScale σ) y, D.spatialScale σ * y 0] := by
      simp [physicalPoint, radius]
    have hrep : (wallRescaledSolution Q J C₀).temperature y σ =
        D.temperatureScale σ * Q.temperature (D.spatialScale σ • y) (D.physicalTime σ) := by
      change D.temperatureScale σ * Q.reflectTimeZero.temperature (D.spatialScale σ • y)
        (D.physicalTime σ) = _
      rw [Q.reflectTimeZero_temperature htI.1]
    rw [← hpt, hrep, hθrel _ (hlife _ htI) _ hcell]
  · -- on the closed cell the rescaled stream function is `C_ω C_l⁻²` times the physical one
    intro y hy0 hy hy1
    have htI : D.physicalTime σ ∈ Ico 0 T := himage ▸ mem_image_of_mem _ hσ
    have hcell : D.spatialScale σ • y ∈ closedRescaledCell 1 := smul_mem_closedRescaledCell
      (h.setting.satisfiesDynamicRescalingLawsAt hC₀ (h.global σ hσ)).spatialScale_pos hy0 hy hy1
    have hpt : physicalPoint 1 (D.spatialScale σ • y) =
        WithLp.toLp 2 ![radius (D.spatialScale σ) y, D.spatialScale σ * y 0] := by
      simp [physicalPoint, radius]
    change D.vorticityScale σ / D.spatialScale σ ^ 2 *
      Q.streamFunction (D.spatialScale σ • y) (D.physicalTime σ) = _
    rw [hψrel _ (hlife _ htI) _ hcell, hpt]

end Euler.BoundaryBlowup
