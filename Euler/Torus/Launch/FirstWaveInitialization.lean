/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/FirstWaveInitialization.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.Existence
public import Euler.Torus.Amplification.MovingCoordinateWaveVector
public import Euler.Torus.Flow.CoordinateDirection
public import Euler.Torus.Flow.TransportedPhase
public import Euler.Torus.Launch.StationaryShear
public import Euler.Torus.Phase.WaveProfile
import Core.Geometry.LineReflection
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The first wave at the origin of the stationary shear: Lemma 6.1

The first wave solves the two wave equations over `B_s`, the gradient of the stationary shear at the
origin. `TorusEuler.FirstWaveOrigin` records it on `[0, T]`, with a wave vector from `freq • e₀`, a
perpendicular amplitude from a positive multiple of `e₁` and `max ‖𝐚(t)‖ = freq^(-3/4)`, and
`TorusEuler.firstWaveOrigin_exists` gives one for every `s`, `T ≥ 0` and `freq > 0`. For `freq > 0`,
`|s| ≤ 1` and `T ‖B_s‖ ≤ 1/8`, `FirstWaveOrigin.weighted_forward` and
`FirstWaveOrigin.first_coupling_lower` prove the two conditions, a growth bound and `ν(t) ≥ π`, that
`Euler.Torus.Amplification.LocalizedAmplitudeComparison` uses.

## Motivation

Which wave starts the construction, and why does it satisfy the two conditions that the
expansion asks of a wave at the origin? Subsection 6.1 of the paper launches the first wave over
the stationary shear `U₀` of (6.1). Its wave vector starts as `λ e₁`, its seed at the origin
starts in the direction `e₂` and is scaled so that `max |𝐚(t, 0)| = λ^(-3/4)` on `[0, T]`, and
there is no switch, see (6.3). Lemma 6.1 says that for `T |B_s| ≤ 1/8` this wave satisfies the
two conditions (5.5) for every `D ≥ 2`, and that its strength at time zero lies between
`λ^(1/4)/2` and `λ^(1/4)`. This module defines the first wave at the origin and proves the
statements of Lemma 6.1 and the couplings (6.4). They are the hypotheses of the expansion at the
first step, and they give the shear and the frame in which the second wave is amplified.

## The idea

Lean numbers the coordinates from zero, so the wave vector starts as `λ e₀` and the seed in the
direction `e₁`. The origin is a fixed particle of the shear and the gradient there is the
constant matrix `B_s`. So the wave at the origin solves the two wave equations (2.1) over `B_s`:
`κ' = -B_sᵀ κ` and `𝐚' = -B_s 𝐚 + 2 κ (κ·B_s 𝐚) / |κ|²`. A solution exists by the existence
theorem for linear equations. It is multiplied by a positive constant so that the maximum of
`|𝐚|` over `[0, T]`, which is attained, equals `λ^(-3/4)`. The amplitude equation is
`𝐛' = -(Id - 2P_κ) B_s 𝐛`, and `Id - 2P_κ` is a reflection, which keeps the norm
(`Core.norm_lineReflection`). Hence `|𝐛'| ≤ |B_s| |𝐛|`, and every
solution grows by at most the factor `exp(|B_s| (v - u))` between the times `u ≤ v`. The seed is
perpendicular to `κ`, which gives `|(log |𝐚|)'| ≤ |B_s|` and a bound from below as well. The
quotient of a solution by the seed therefore grows by at most `exp(2 T |B_s|) ≤ 2`, which is the
first condition for every `D ≥ 2`. The same estimate between time zero and the time of the
maximum gives the strength. At time zero the frame of the wave is the coordinate frame, so the
couplings are entries of `B_s`: `ν = 2π` and `η = 2π s`. The frame vectors `E₁` and `E₂` move
with speed at most `|B_s|` by Lemma 2.2, so `ν(t) ≥ 2π - 2 t |B_s|² ≥ π`, since `|B_s| ≤ 4π`.

## Main results

* **definition** `TorusEuler.FirstWaveOrigin`: the first wave at the origin for the parameters
  `s`, `T` and `freq`: a wave vector and an amplitude that solve the two wave equations over
  `B_s` on `[0, T]`, start from `freq · e₀` and from a positive multiple of `e₁`, stay nonzero
  and perpendicular, with `|𝐚(t)| ≤ freq^(-3/4)` on `[0, T]` and equality at some time.
* **construction** `TorusEuler.firstWaveOrigin_exists`: for every real `s`, every `T ≥ 0` and
  every `freq > 0` such a wave exists.
* **family** `TorusEuler.FirstWaveOrigin.weighted_forward`: the first condition of (5.5). If
  `freq > 0`, `T ‖B_s‖ ≤ 1/8` and `D ≥ 2`, then every solution `𝐛` on `[0, T]` of the amplitude
  equation along the wave vector satisfies `|𝐛(v)|/γ(v) ≤ D |𝐛(u)|/γ(u)` for `0 ≤ u ≤ v ≤ T`,
  with `γ(t) = freq^(3/4) |𝐚(t)|`.
* **family** `TorusEuler.FirstWaveOrigin.first_coupling_lower`: if `freq > 0`, `|s| ≤ 1` and
  `T ‖B_s‖ ≤ 1/8`, then the first coupling satisfies `ν(t) ≥ π` on `[0, T]`. This gives the
  second condition of (5.5) for every `D ≥ 2`.
* **family** `TorusEuler.FirstWaveOrigin.initial_strength`: if `freq > 0` and `T ‖B_s‖ ≤ 1/8`,
  the strength `|κ(0)| |𝐚(0)|` lies between `freq^(1/4)/2` and `freq^(1/4)`.
* **family** `TorusEuler.FirstWaveOrigin.initial_couplings`: for `freq > 0`, at time zero the
  couplings of `B_s` in the frame of the wave are `ν = 2π` and `η = 2π s`, which is (6.4).
* **definition** `TorusEuler.firstWaveTransportedCovector`: the wave vector at every label,
  `κ(t, a) = (Id - t cos(2π a₁) B_s)ᵀ (freq · e₀)`.
* **family** `TorusEuler.hasDerivAt_firstWaveTransportedCovector` and
  `TorusEuler.FirstWaveOrigin.covector_eq_transported`: at every label this vector solves
  `κ' = -Mᵀ κ` with `M = cos(2π a₁) B_s`, and at the origin it is the wave vector of the record
  on `[0, T]`.

## Relations

Existence is `affineWave_exists_Icc` (`Euler.Torus.Affine.Existence`) and uniqueness is
`linearODE_unique_of_mem` (`Euler.Torus.Affine.LinearFlow`). The frame `(E₁, E₂, E₃)` of a wave
and the entries of a matrix in it are `MovingWaveVector.frame` and `MovingWaveVector.entry`
(`Euler.Torus.Amplification.MovingCoordinateWaveVector`); `ν` is the entry `(0, 1)` and `η` the
entry `(2, 1)`. The frame equations of Lemma 2.2 are `hasDerivWithinAt_movingFrame`
(`Euler.Torus.Affine.MovingFrame`). The shear and `B_s` are in
`Euler.Torus.Launch.StationaryShear`.

`paperLemma61_firstWave` and `paperLemma61_exists_firstWave`
(`Euler.Torus.Paper.ParameterAndLaunchStatements`) state Lemma 6.1 in the form of the paper and
are corollaries of the four theorems on `FirstWaveOrigin` above.
`FirstWaveOrigin.localized_center_estimates`
(`Euler.Torus.Amplification.LocalizedAmplitudeComparison`) and
`LocalizedAmplitude.firstWave_centerWaveOn` (`Euler.Torus.Amplification.LocalizedSeed`) put the
two conditions into the record `CenterWaveOn` that the expansion uses.
`Euler.Torus.Launch.FirstWaveLocalized` gives the seed at all labels in closed form, and
`Euler.Torus.Launch.FirstWaveHierarchyInput` the gradient at the origin. The induction selects
the first wave in `InductiveFirstWaveSelection` (`Euler.Torus.Induction.FirstWaveSelection`).

## What stays open

The hypothesis `T ‖B_s‖ ≤ 1/8` is not discharged here: `firstWave_stationaryShear_window_small`
(`Euler.Torus.Launch.FirstWaveHierarchyInput`) derives it from the schedule. The record is about
the wave at the origin only; the seed at the other labels, the envelope and the profile are in
the modules named above. Two hypotheses are weaker than in the paper: the first condition is
proved for every solution of the amplitude equation, perpendicular to `κ` or not, and the bound
`ν ≥ π` needs `|s| ≤ 1` and not `s > 0`.
-/

@[expose] public section

open Set ContinuousLinearMap
open scoped InnerProductSpace

namespace TorusEuler

noncomputable section

/-- The first-wave covector at a material label is the transpose of the
inverse stationary-shear deformation applied to the prescribed covector:
`κ(t, a) = (Id - t cos(2π a₁) B_s)ᵀ (freq · e₀)`, by the second formula of (6.2). It is the
gradient in space of the phase `k·a` carried by the flow of the shear, for `k = freq · e₀`. The
profiles of the first wave at all labels are written with it. -/
def firstWaveTransportedCovector (s freq t : ℝ) (a : Vec3) : Vec3 :=
  (ContinuousLinearMap.id ℝ Vec3 -
    (t * Real.cos (2 * Real.pi * a 1)) • stationaryShearGradient s).adjoint
      (freq • coordinateDirection 0)

/-- At time zero the wave vector of the first wave is `freq · e₀` at every label. -/
theorem firstWaveTransportedCovector_zero (s freq : ℝ) (a : Vec3) :
    firstWaveTransportedCovector s freq 0 a = freq • EuclideanSpace.single 0 1 := by
  simp [firstWaveTransportedCovector, coordinateDirection]

/-- The shear gradient seen by each moving label is independent of time. -/
theorem firstWave_shearGradient_onTrajectory (s t : ℝ) (a : Vec3) :
    fderiv ℝ (stationaryShear s) (stationaryShearFlow s t a) =
      Real.cos (2 * Real.pi * a 1) • stationaryShearGradient s := by
  rw [(hasFDerivAt_stationaryShear s (stationaryShearFlow s t a)).fderiv,
    stationaryShearFlow_second]

/-- In each material label the covector solves the affine wave equation
with the stationary, label-dependent shear gradient: for all real `s`, `freq`, `t` and every
label `a`, `∂ₜκ(t, a) = -M(a)ᵀ κ(t, a)` with `M(a) = cos(2π a₁) B_s`. This is the first wave
equation along the path of the particle `a`; at the origin it identifies `κ` with the wave
vector of `FirstWaveOrigin`. The proof uses `B_s² = 0`, so that `κ` is affine in `t`. -/
theorem hasDerivAt_firstWaveTransportedCovector (s freq t : ℝ) (a : Vec3) :
    HasDerivAt (fun u => firstWaveTransportedCovector s freq u a)
      (-((Real.cos (2 * Real.pi * a 1) • stationaryShearGradient s).adjoint
        (firstWaveTransportedCovector s freq t a))) t := by
  let B := stationaryShearGradient s
  let c := Real.cos (2 * Real.pi * a 1)
  let k₀ : Vec3 := freq • coordinateDirection 0
  let k₁ := B.adjoint k₀
  have hB : B.adjoint.comp B.adjoint = 0 := by
    rw [← adjoint_comp, stationaryShearGradient_sq s, map_zero]
  have hk : B.adjoint k₁ = 0 := by
    simpa only [comp_apply, zero_apply] using DFunLike.congr_fun hB k₀
  have hEq (u : ℝ) : firstWaveTransportedCovector s freq u a = k₀ - (u * c) • k₁ := by
    change (ContinuousLinearMap.id ℝ Vec3 - (u * c) • B).adjoint k₀ = _
    simp only [map_sub, map_smul, sub_apply, smul_apply, adjoint_id, id_apply, k₁]
  have hfun : (fun u => firstWaveTransportedCovector s freq u a) = fun u => k₀ - (u * c) • k₁ :=
    funext hEq
  rw [hfun, hEq t]
  have hd : HasDerivAt (fun u : ℝ => k₀ - (u * c) • k₁) (-(c • k₁)) t := by
    simpa only [id_eq, one_mul] using
      ((((hasDerivAt_id t).mul_const c).smul_const k₁).const_sub k₀)
  exact hd.congr_deriv (by
    change -(c • k₁) = -((c • B).adjoint (k₀ - (t * c) • k₁))
    rw [map_smul, smul_apply, map_sub, B.adjoint.map_smul (t * c) k₁, hk, smul_zero, sub_zero])

/-- The seed of (6.3) at the origin. Its initial direction is unchanged
by the transverse projection, and it is normalized by the attained
maximum of its length over the closed slab. The record holds a wave vector `covector` and an
amplitude `amplitude` on `[0, T]` that solve the two wave equations over the constant matrix
`B_s`, with `covector 0 = freq · e₀` and `amplitude 0 = scale · e₁`, `scale > 0`. Both stay
nonzero and perpendicular, and `‖amplitude t‖ ≤ freq ^ (-3/4)` with equality at some time of
`[0, T]`. This is the first wave of Subsection 6.1 of the paper at the origin, in the
coordinates of Lean; Lemma 6.1 is a statement about every such record. -/
structure FirstWaveOrigin (s T freq : ℝ) where
  covector : ℝ → Vec3
  amplitude : ℝ → Vec3
  scale : ℝ
  scale_pos : 0 < scale
  covector_initial : covector 0 = freq • EuclideanSpace.single 0 1
  amplitude_initial : amplitude 0 = scale • EuclideanSpace.single 1 1
  covector_equation : ∀ t ∈ Icc 0 T,
    HasDerivWithinAt covector (-((stationaryShearGradient s).adjoint (covector t))) (Icc 0 T) t
  amplitude_equation : ∀ t ∈ Icc 0 T,
    HasDerivWithinAt amplitude
      (affineWaveAmplitudeOperator (stationaryShearGradient s) (covector t) (amplitude t))
      (Icc 0 T) t
  transverse : ∀ t ∈ Icc 0 T, covector t ≠ 0 ∧ amplitude t ≠ 0 ∧ ⟪covector t, amplitude t⟫_ℝ = 0
  norm_le_peak : ∀ t ∈ Icc 0 T, ‖amplitude t‖ ≤ freq ^ (-(3 / 4) : ℝ)
  attains_peak : ∃ t ∈ Icc 0 T, ‖amplitude t‖ = freq ^ (-(3 / 4) : ℝ)

/-- The first-wave seed exists on the whole prescribed interval, with
the exact maximum `λ^(-3/4)` from (6.3): for every real `s`, every `T ≥ 0` and every `freq > 0`
there is a record `FirstWaveOrigin s T freq`. So Lemma 6.1 is not a statement about an empty
class, and the induction can select a first wave. The proof solves the two wave equations over
`B_s` from `freq · e₀` and `e₁`, and multiplies the amplitude by a positive constant so that its
maximum over `[0, T]`, which is attained and positive, becomes `freq ^ (-3/4)`. -/
theorem firstWaveOrigin_exists {s T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) :
    Nonempty (FirstWaveOrigin s T freq) := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hk₀ : freq • coordinateDirection 0 ≠ 0 := smul_ne_zero hf.ne' (coordinateDirection_ne_zero 0)
  have ha₀ : coordinateDirection 1 ≠ 0 := coordinateDirection_ne_zero 1
  have hperp₀ : ⟪freq • coordinateDirection 0, coordinateDirection 1⟫_ℝ = 0 := by
    simp [coordinateDirection, real_inner_smul_left, EuclideanSpace.inner_single_left]
  obtain ⟨k, a, hk₀', ha₀', hk, ha, htrans⟩ :=
    affineWave_exists_Icc (D := fun _ => stationaryShearGradient s)
      h0T continuousOn_const hk₀ ha₀ hperp₀
  have hnormc : ContinuousOn (fun t => ‖a t‖) (Icc 0 T) :=
    (HasDerivWithinAt.continuousOn ha).norm
  obtain ⟨tmax, htmax, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0T⟩ hnormc
  have hM : 0 < ‖a tmax‖ := norm_pos_iff.mpr (htrans tmax htmax).2.1
  let c : ℝ := freq ^ (-(3 / 4) : ℝ) / ‖a tmax‖
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos hf _) hM
  have hpeak (t : ℝ) : ‖c • a t‖ = c * ‖a t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hcm : c * ‖a tmax‖ = freq ^ (-(3 / 4) : ℝ) := div_mul_cancel₀ _ hM.ne'
  refine ⟨⟨k, fun t => c • a t, c, hc, hk₀', by rw [ha₀', coordinateDirection], hk, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht
    have h := (ha t ht).const_smul c
    rw [← affineWaveAmplitudeOperator_apply, ← map_smul] at h
    exact h
  · intro t ht
    obtain ⟨hkt, hat, hka⟩ := htrans t ht
    exact ⟨hkt, smul_ne_zero hc.ne' hat, by rw [real_inner_smul_right, hka, mul_zero]⟩
  · intro t ht
    rw [hpeak, ← hcm]
    exact mul_le_mul_of_nonneg_left (hmax ht) hc.le
  · exact ⟨tmax, htmax, (hpeak tmax).trans hcm⟩

/-- The ODE covector used in the central seed is the actual transported
covector of the initial phase on the whole window: for `T ≥ 0` the wave vector of a record
`FirstWaveOrigin` equals `firstWaveTransportedCovector s freq t 0` for `t ∈ [0, T]`. So the wave
at the origin is the restriction of the wave at all labels. Both solve the same linear equation
with the same value at time zero, and solutions are unique. -/
theorem FirstWaveOrigin.covector_eq_transported {s T freq : ℝ} (w : FirstWaveOrigin s T freq)
    (hT : 0 ≤ T) :
    EqOn w.covector (fun t => firstWaveTransportedCovector s freq t 0) (Icc 0 T) := by
  apply linearODE_unique_of_mem (A := fun _ => -((stationaryShearGradient s).adjoint))
    ordConnected_Icc (left_mem_Icc.mpr hT) continuousOn_const
  · intro t ht
    simpa only [neg_apply] using w.covector_equation t ht
  · intro t _
    simpa only [PiLp.zero_apply, mul_zero, Real.cos_zero, one_smul, neg_apply] using
      (hasDerivAt_firstWaveTransportedCovector s freq t 0).hasDerivWithinAt (s := Icc 0 T)
  · rw [w.covector_initial, firstWaveTransportedCovector_zero]

private theorem affineAmplitude_norm_upper {B : Vec3 →L[ℝ] Vec3} {k b : ℝ → Vec3}
    {T u v : ℝ} (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) (huv : u ≤ v)
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (affineWaveAmplitudeOperator B (k t) (b t))
      (Icc 0 T) t) :
    ‖b v‖ ≤ ‖b u‖ * Real.exp (‖B‖ * (v - u)) := by
  have hsub : Icc u v ⊆ Icc 0 T := Icc_subset_Icc hu.1 hv.2
  have hd (t : ℝ) (ht : t ∈ Icc u v) :
      HasDerivWithinAt b (affineWaveAmplitudeOperator B (k t) (b t)) (Icc u v) t :=
    (hb t (hsub ht)).mono hsub
  rw [← gronwallBound_ε0]
  apply norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivWithinAt.continuousOn hd)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    le_rfl _ v (right_mem_Icc.mpr huv)
  intro t _
  rw [add_zero, affineWaveAmplitudeOperator_apply, Core.norm_lineReflection]
  exact B.le_opNorm (b t)

private theorem hasDerivWithinAt_log_amplitude_norm {B : Vec3 →L[ℝ] Vec3} {k a : ℝ → Vec3}
    {J : Set ℝ} {t : ℝ} (ha₀ : a t ≠ 0) (hka : ⟪k t, a t⟫_ℝ = 0)
    (ha : HasDerivWithinAt a (affineWaveAmplitudeOperator B (k t) (a t)) J t) :
    HasDerivWithinAt (fun u => Real.log ‖a u‖) (-⟪a t, B (a t)⟫_ℝ / ‖a t‖ ^ 2) J t := by
  rw [affineWaveAmplitudeOperator_apply] at ha
  have hsq : HasDerivWithinAt (fun u => ‖a u‖ ^ 2) (-2 * ⟪a t, B (a t)⟫_ℝ) J t := by
    refine ha.norm_sq.congr_deriv ?_
    rw [inner_add_right, inner_neg_right, real_inner_smul_right,
      show ⟪a t, k t⟫_ℝ = 0 from (real_inner_comm (k t) (a t)).trans hka, mul_zero, add_zero]
    ring
  have hform : (fun u => (1 / 2 : ℝ) * Real.log (‖a u‖ ^ 2)) = (fun u => Real.log ‖a u‖) := by
    funext u
    rw [Real.log_pow]
    ring
  rw [← hform]
  exact ((hsq.log (pow_ne_zero _ (norm_ne_zero_iff.mpr ha₀))).const_mul _).congr_deriv (by ring)

private theorem abs_amplitude_log_rate_le (B : Vec3 →L[ℝ] Vec3) {a : Vec3} (ha : a ≠ 0) :
    |-⟪a, B a⟫_ℝ / ‖a‖ ^ 2| ≤ ‖B‖ := by
  have hA : 0 < ‖a‖ ^ 2 := by
    exact pow_pos (norm_pos_iff.mpr ha) _
  rw [abs_div, abs_neg, abs_of_pos hA]
  apply (div_le_iff₀ hA).mpr
  calc
    |⟪a, B a⟫_ℝ| ≤ ‖a‖ * ‖B a‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖a‖ * (‖B‖ * ‖a‖) := mul_le_mul_of_nonneg_left (B.le_opNorm a) (norm_nonneg _)
    _ = ‖B‖ * ‖a‖ ^ 2 := by ring

private theorem affineAmplitude_norm_lower {B : Vec3 →L[ℝ] Vec3} {k a : ℝ → Vec3}
    {T u v : ℝ} (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) (huv : u ≤ v)
    (ha : ∀ t ∈ Icc 0 T, HasDerivWithinAt a (affineWaveAmplitudeOperator B (k t) (a t))
      (Icc 0 T) t) (htrans : ∀ t ∈ Icc 0 T, a t ≠ 0 ∧ ⟪k t, a t⟫_ℝ = 0) :
    ‖a u‖ * Real.exp (-‖B‖ * (v - u)) ≤ ‖a v‖ := by
  have hsub : Icc u v ⊆ Icc 0 T := Icc_subset_Icc hu.1 hv.2
  have hd (t : ℝ) (ht : t ∈ Icc u v) :
      HasDerivWithinAt (fun x => Real.log ‖a x‖) (-⟪a t, B (a t)⟫_ℝ / ‖a t‖ ^ 2)
        (Icc u v) t :=
    (hasDerivWithinAt_log_amplitude_norm (htrans t (hsub ht)).1 (htrans t (hsub ht)).2
      (ha t (hsub ht))).mono hsub
  have hdle (t : ℝ) (ht : t ∈ Ico u v) :
      ‖-⟪a t, B (a t)⟫_ℝ / ‖a t‖ ^ 2‖ ≤ ‖B‖ :=
    Real.norm_eq_abs _ ▸ abs_amplitude_log_rate_le B (htrans t (hsub (Ico_subset_Icc_self ht))).1
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hdle v (right_mem_Icc.mpr huv)
  rw [Real.norm_eq_abs] at h
  have hlog : Real.log ‖a u‖ + (-‖B‖ * (v - u)) ≤ Real.log ‖a v‖ := by
    linarith only [(abs_le.mp h).1]
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_add, Real.exp_log (norm_pos_iff.mpr (htrans u hu).1),
    Real.exp_log (norm_pos_iff.mpr (htrans v hv).1)] at hexp
  exact hexp

private theorem exp_le_two_of_small {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 1 / 4) :
    Real.exp x ≤ 2 := by
  have h := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg hx₀]; linarith)
  rw [abs_of_nonneg hx₀] at h
  linarith only [(abs_le.mp h).2, hx]

/-- The weighted forward estimate at the origin, for any solution of the
linear amplitude equation and any start time in the closed slab. Let `w` be a first wave at the
origin with `freq > 0` and `T * ‖B_s‖ ≤ 1 / 8`, let `D ≥ 2`, and let `b` solve the amplitude
equation along the wave vector of `w` on `[0, T]`. Then `‖b v‖ / γ v ≤ D * (‖b u‖ / γ u)` for
`0 ≤ u ≤ v ≤ T`, where `γ t = freq ^ (3/4) * ‖w.amplitude t‖`. This is the first condition of
(5.5) for the first wave, the first half of Lemma 6.1; `b` need not be perpendicular to the wave
vector. The proof: `b` grows by at most `exp(‖B_s‖ (v - u))` and the seed decreases by at most
the inverse factor, and `exp(2 T ‖B_s‖) ≤ 2`. -/
theorem FirstWaveOrigin.weighted_forward {s T freq : ℝ} (w : FirstWaveOrigin s T freq)
    (hf : 0 < freq) (hsmall : T * ‖stationaryShearGradient s‖ ≤ 1 / 8)
    {D u v : ℝ} (hD : 2 ≤ D) (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) (huv : u ≤ v)
    {b : ℝ → Vec3} (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b
      (affineWaveAmplitudeOperator (stationaryShearGradient s) (w.covector t) (b t)) (Icc 0 T) t) :
    let γ (t : ℝ) := freq ^ (3 / 4 : ℝ) * ‖w.amplitude t‖
    ‖b v‖ / γ v ≤ D * (‖b u‖ / γ u) := by
  let γ (t : ℝ) := freq ^ (3 / 4 : ℝ) * ‖w.amplitude t‖
  let L := ‖stationaryShearGradient s‖ * (v - u)
  have hL₀ : 0 ≤ L := mul_nonneg (norm_nonneg _) (sub_nonneg.mpr huv)
  have hL : L ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_left (show v - u ≤ T by linarith [hu.1, hv.2])
      (norm_nonneg (stationaryShearGradient s))
    dsimp only [L]
    linarith only [h, hsmall]
  have hγ t (ht : t ∈ Icc 0 T) : 0 < γ t :=
    mul_pos (Real.rpow_pos_of_pos hf _) (norm_pos_iff.mpr (w.transverse t ht).2.1)
  -- the seed decreases by at most the factor `exp (-L)` between the times `u` and `v`
  have hLow := affineAmplitude_norm_lower hu hv huv w.amplitude_equation
    (fun t ht => (w.transverse t ht).2)
  have hγLow : γ u * Real.exp (-L) ≤ γ v := by
    unfold γ L
    rw [mul_assoc, ← neg_mul]
    exact mul_le_mul_of_nonneg_left hLow (Real.rpow_nonneg hf.le _)
  -- since `exp (2 * L) ≤ 2 ≤ D`, the weight satisfies `γ u * exp L ≤ D * γ v`
  have hγL : γ u * Real.exp L ≤ D * γ v := by
    have hEq : Real.exp L = Real.exp (-L) * Real.exp (2 * L) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = (γ u * Real.exp (-L)) * Real.exp (2 * L) := by
        simpa only [mul_assoc] using congrArg (fun x : ℝ => γ u * x) hEq
      _ ≤ γ v * Real.exp (2 * L) := mul_le_mul_of_nonneg_right hγLow (Real.exp_pos _).le
      _ ≤ γ v * D := mul_le_mul_of_nonneg_left
        ((exp_le_two_of_small (by linarith) (by linarith)).trans hD) (hγ v hv).le
      _ = _ := mul_comm _ _
  -- the solution `b` grows by at most the factor `exp L`
  change ‖b v‖ / γ v ≤ D * (‖b u‖ / γ u)
  apply (div_le_iff₀ (hγ v hv)).mpr
  calc
    ‖b v‖ ≤ ‖b u‖ * Real.exp L := affineAmplitude_norm_upper hu hv huv hb
    _ = (‖b u‖ / γ u) * (γ u * Real.exp L) := by
      rw [← mul_assoc, div_mul_cancel₀ _ (hγ u hu).ne']
    _ ≤ (‖b u‖ / γ u) * (D * γ v) :=
      mul_le_mul_of_nonneg_left hγL (div_nonneg (norm_nonneg _) (hγ u hu).le)
    _ = _ := by ring

/-- The strength of the first wave at activation lies between half the
prescribed scale and that scale, as in Lemma 6.1: for a first wave at the origin with `freq > 0`
and `T * ‖B_s‖ ≤ 1 / 8`, `freq ^ (1/4) / 2 ≤ ‖κ(0)‖ * ‖𝐚(0)‖ ≤ freq ^ (1/4)`. This strength is the
size of the shear `𝐚(0) ⊗ κ(0)` that amplifies the second wave, which starts at time zero. The
proof: `‖κ(0)‖ = freq`, the amplitude is at most `freq ^ (-3/4)`, and between time zero and the
time of its maximum it grows by at most the factor `exp(T ‖B_s‖) ≤ 2`. -/
theorem FirstWaveOrigin.initial_strength {s T freq : ℝ} (w : FirstWaveOrigin s T freq)
    (hf : 0 < freq) (hsmall : T * ‖stationaryShearGradient s‖ ≤ 1 / 8) :
    freq ^ (1 / 4 : ℝ) / 2 ≤ ‖w.covector 0‖ * ‖w.amplitude 0‖ ∧
      ‖w.covector 0‖ * ‖w.amplitude 0‖ ≤ freq ^ (1 / 4 : ℝ) := by
  obtain ⟨tmax, htmax, hmax⟩ := w.attains_peak
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, htmax.1.trans htmax.2⟩
  let L := ‖stationaryShearGradient s‖ * tmax
  have hL₀ : 0 ≤ L := mul_nonneg (norm_nonneg _) htmax.1
  have hL : L ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_left htmax.2 (norm_nonneg (stationaryShearGradient s))
    dsimp only [L]
    linarith only [h, hsmall]
  have hx := affineAmplitude_norm_upper h0T htmax htmax.1 w.amplitude_equation
  rw [sub_zero, hmax] at hx
  have hLower : freq ^ (-(3 / 4) : ℝ) / 2 ≤ ‖w.amplitude 0‖ := by
    linarith only [hx, mul_le_mul_of_nonneg_left (exp_le_two_of_small hL₀ hL)
      (norm_nonneg (w.amplitude 0))]
  have hcov : ‖w.covector 0‖ = freq := by
    rw [show w.covector 0 = freq • coordinateDirection 0 from w.covector_initial, norm_smul,
      Real.norm_eq_abs, abs_of_pos hf, norm_coordinateDirection, mul_one]
  have hfPow : freq * freq ^ (-(3 / 4) : ℝ) = freq ^ (1 / 4 : ℝ) := by
    nth_rw 1 [← Real.rpow_one freq]
    rw [← Real.rpow_add hf]
    norm_num
  rw [hcov, ← hfPow]
  exact ⟨by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hLower hf.le,
    mul_le_mul_of_nonneg_left (w.norm_le_peak 0 h0T) hf.le⟩

open MovingWaveVector in
/-- At activation the preceding frame is the coordinate frame, and its
two shear couplings are exactly (6.4): for a first wave at the origin with `freq > 0`, the
entries of `B_s` in the frame of the wave at time zero are `ν = E₁·B_s E₂ = 2π` and
`η = E₃·B_s E₂ = 2π s`. Their ratio `s` is the ratio of the couplings with which the second wave
starts. The frame at time zero is `(e₀, e₁, e₂)` because the wave vector and the amplitude start
as positive multiples of `e₀` and `e₁`. -/
theorem FirstWaveOrigin.initial_couplings {s T freq : ℝ} (w : FirstWaveOrigin s T freq)
    (hf : 0 < freq) :
    entry (frame w.covector w.amplitude 0) (stationaryShearGradient s) 0 1 = 2 * Real.pi ∧
      entry (frame w.covector w.amplitude 0) (stationaryShearGradient s) 2 1 = 2 * Real.pi * s := by
  have hcross : cross3 (coordinateDirection 0) (coordinateDirection 1) = coordinateDirection 2 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [cross3, cross_apply, coordinateDirection, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  -- the initial data, read as multiples of the coordinate directions
  have hk : w.covector 0 = freq • coordinateDirection 0 := w.covector_initial
  have ha : w.amplitude 0 = w.scale • coordinateDirection 1 := w.amplitude_initial
  have hframe : frame w.covector w.amplitude 0 =
      ![coordinateDirection 0, coordinateDirection 1, coordinateDirection 2] := by
    simp only [frame, hk, ha, NormedSpace.normalize_smul_of_pos hf,
      NormedSpace.normalize_smul_of_pos w.scale_pos,
      NormedSpace.normalize_eq_self_of_norm_eq_one (norm_coordinateDirection 0),
      NormedSpace.normalize_eq_self_of_norm_eq_one (norm_coordinateDirection 1), hcross]
  rw [hframe]
  simpa only [entry, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, coordinateDirection, EuclideanSpace.inner_single_left,
    map_one, one_mul] using stationaryShearGradient_couplings s

private theorem norm_signed_two_axes_le {x y z : Vec3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_ℝ = 0) {a b : ℝ}
    (ha : a ^ 2 = ⟪x, z⟫_ℝ ^ 2) (hb : b ^ 2 = ⟪y, z⟫_ℝ ^ 2) :
    ‖a • x + b • y‖ ≤ ‖z‖ := by
  have hyx : ⟪y, x⟫_ℝ = 0 := (real_inner_comm x y).trans hxy
  have hnorm (p q : ℝ) : ‖p • x + q • y‖ ^ 2 = p ^ 2 + q ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hxy, hyx, norm_smul, hx, hy, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  let Z := ⟪x, z⟫_ℝ • x + ⟪y, z⟫_ℝ • y
  have hself : ‖Z‖ ^ 2 = ⟪Z, z⟫_ℝ := by
    unfold Z
    rw [hnorm, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have hZ : ‖Z‖ ≤ ‖z‖ := by
    by_cases hh : ‖Z‖ = 0
    · rw [hh]
      exact norm_nonneg _
    have hpos : 0 < ‖Z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh)
    have hineq := (le_abs_self _).trans (abs_real_inner_le_norm Z z)
    rw [← hself] at hineq
    exact (mul_le_mul_iff_right₀ hpos).mp (by simpa only [pow_two, mul_comm] using hineq)
  have heq : ‖a • x + b • y‖ ^ 2 = ‖Z‖ ^ 2 := by
    unfold Z
    rw [hnorm, hnorm, ha, hb]
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq).trans_le hZ

private theorem trace_stationaryShearGradient (s : ℝ) :
    LinearMap.trace ℝ Vec3 (stationaryShearGradient s).toLinearMap = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, stationaryShearGradient,
    seedCovector, seedDirection, Fin.sum_univ_three]

open MovingWaveVector in
/-- The coupling remains at least `π` throughout the first-wave window.
The frame derivatives each have norm at most the shear norm. Let `w` be a first wave at the
origin with `freq > 0`, `|s| ≤ 1` and `T * ‖B_s‖ ≤ 1 / 8`. Then the first coupling
`ν(t) = E₁(t)·B_s E₂(t)` of `B_s` in the frame of the wave is at least `π` for every `t ∈ [0, T]`.
Since `π ≥ D⁻¹` for `D ≥ 2`, this is the second condition of (5.5), the second half of
Lemma 6.1; it keeps the pressure coefficient of the first wave positive. The proof: by the frame
equations of Lemma 2.2 the vectors `E₁` and `E₂` move with speed at most `‖B_s‖`, so
`|ν(t) - 2π| ≤ 2 t ‖B_s‖² ≤ ‖B_s‖ / 4 ≤ π`. -/
theorem FirstWaveOrigin.first_coupling_lower {s T freq : ℝ} (w : FirstWaveOrigin s T freq)
    (hf : 0 < freq) (hs : |s| ≤ 1) (hsmall : T * ‖stationaryShearGradient s‖ ≤ 1 / 8)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Real.pi ≤ entry (frame w.covector w.amplitude t) (stationaryShearGradient s) 0 1 := by
  let B := stationaryShearGradient s
  let e := frame w.covector w.amplitude
  let ν (u : ℝ) := entry (e u) B 0 1
  let η (u : ℝ) := entry (e u) B 2 1
  let χ (u : ℝ) := entry (e u) B 0 2
  let d₁ (u : ℝ) := (-ν u) • e u 1 - χ u • e u 2
  let d₂ (u : ℝ) := ν u • e u 0 - η u • e u 2
  -- the frame is orthonormal, and `d₁`, `d₂` are the derivatives of its first two vectors
  have hFrame (u : ℝ) (hu : u ∈ Icc 0 T) : Orthonormal ℝ (e u) := by
    obtain ⟨hk, ha, hka⟩ := w.transverse u hu
    exact orthonormal_movingFrame hk ha hka
  have hDeriv (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivWithinAt (fun x => e x 0) (d₁ u) (Icc 0 T) u ∧
      HasDerivWithinAt (fun x => e x 1) (d₂ u) (Icc 0 T) u := by
    obtain ⟨hk, ha, hka⟩ := w.transverse u hu
    have hA := w.amplitude_equation u hu
    rw [affineWaveAmplitudeOperator_apply] at hA
    have h := hasDerivWithinAt_movingFrame hu B (trace_stationaryShearGradient s)
      hk ha hka (w.covector_equation u hu) hA
    exact ⟨h.1, h.2.1⟩
  -- both derivatives have norm at most `‖B‖`
  have hDerivNorm (u : ℝ) (hu : u ∈ Icc 0 T) : ‖d₁ u‖ ≤ ‖B‖ ∧ ‖d₂ u‖ ≤ ‖B‖ := by
    have he := hFrame u hu
    have hν : ⟪e u 1, B.adjoint (e u 0)⟫_ℝ = ν u :=
      (B.adjoint_inner_right _ _).trans (real_inner_comm _ _)
    have hχ : ⟪e u 2, B.adjoint (e u 0)⟫_ℝ = χ u :=
      (B.adjoint_inner_right _ _).trans (real_inner_comm _ _)
    constructor
    · calc
        ‖d₁ u‖ ≤ ‖B.adjoint (e u 0)‖ := by
          unfold d₁
          rw [sub_eq_add_neg, ← neg_smul]
          exact norm_signed_two_axes_le (he.norm_eq_one 1) (he.norm_eq_one 2)
            (he.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2))
            (by rw [hν]; ring) (by rw [hχ]; ring)
        _ ≤ ‖B‖ := by
          simpa only [LinearIsometryEquiv.norm_map, he.norm_eq_one 0, mul_one] using
            B.adjoint.le_opNorm (e u 0)
    · calc
        ‖d₂ u‖ ≤ ‖B (e u 1)‖ := by
          unfold d₂
          rw [sub_eq_add_neg, ← neg_smul]
          exact norm_signed_two_axes_le (he.norm_eq_one 0) (he.norm_eq_one 2)
            (he.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2))
            rfl (by change (-η u) ^ 2 = (η u) ^ 2; ring)
        _ ≤ ‖B‖ := by simpa only [he.norm_eq_one 1, mul_one] using B.le_opNorm (e u 1)
  -- so the coupling `ν` has a derivative of size at most `2 ‖B‖²`
  let dν (u : ℝ) := ⟪e u 0, B (d₂ u)⟫_ℝ + ⟪d₁ u, B (e u 1)⟫_ℝ
  have hDν (u : ℝ) (hu : u ∈ Icc 0 T) : HasDerivWithinAt ν (dν u) (Icc 0 T) u :=
    ((hDeriv u hu).1).inner ℝ (B.hasFDerivAt.comp_hasDerivWithinAt u (hDeriv u hu).2)
  have hDνle (u : ℝ) (hu : u ∈ Icc 0 T) : ‖dν u‖ ≤ 2 * ‖B‖ ^ 2 := by
    have he := hFrame u hu
    have h₁ : |⟪e u 0, B (d₂ u)⟫_ℝ| ≤ ‖B‖ ^ 2 := by
      have h := abs_real_inner_le_norm (e u 0) (B (d₂ u))
      rw [he.norm_eq_one 0, one_mul] at h
      rw [pow_two]
      exact h.trans ((B.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hDerivNorm u hu).2 (norm_nonneg _)))
    have h₂ : |⟪d₁ u, B (e u 1)⟫_ℝ| ≤ ‖B‖ ^ 2 := by
      have h := abs_real_inner_le_norm (d₁ u) (B (e u 1))
      have hB : ‖B (e u 1)‖ ≤ ‖B‖ := by
        simpa only [he.norm_eq_one 1, mul_one] using B.le_opNorm (e u 1)
      rw [pow_two]
      exact h.trans (mul_le_mul (hDerivNorm u hu).1 hB (norm_nonneg _) (norm_nonneg _))
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith only [h₁, h₂])
  -- integrate from time zero, where `ν = 2π`
  have hdiff := norm_image_sub_le_of_norm_deriv_le_segment' hDν
    (fun u hu => hDνle u (Ico_subset_Icc_self hu)) t ht
  rw [Real.norm_eq_abs, sub_zero] at hdiff
  have hsmall' : 2 * ‖B‖ ^ 2 * t ≤ ‖B‖ / 4 := by
    have h := mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ 2 * ‖B‖ ^ 2 by positivity)
    have hb := mul_le_mul_of_nonneg_right hsmall (norm_nonneg B)
    change T * ‖B‖ * ‖B‖ ≤ 1 / 8 * ‖B‖ at hb
    nlinarith only [h, hb]
  have hmax : ‖B‖ / 4 ≤ Real.pi := by linarith [norm_stationaryShearGradient_le hs]
  have hinit : ν 0 = 2 * Real.pi := (w.initial_couplings hf).1
  change Real.pi ≤ ν t
  linarith only [(abs_le.mp (hdiff.trans (hsmall'.trans hmax))).1, hinit]

end
end TorusEuler
