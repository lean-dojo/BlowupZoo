/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.ProfileFactors.Signs
public import DeGregorio.Stability.SpatialEnergy
public import PDE.Analysis.MeasureTheory.Lp.WeightedL2.Domain

/-!
# Nonlocal spatial domains from finite energy

Fixed multiplier bounds give the two nonlocal interaction factors and the
reserve-weighted perturbation. An absolute damping bound also bounds the reserve,
since the interior interaction coefficient is nonnegative, so no
perturbation-dependent integrability certificate is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio.LinearStability Profiles

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "D[" c "]" =>
  dampingCoefficient c c u₀ (deriv u₀) φ (deriv φ)
local notation "R[" c "]" =>
  interactionReserve 10 c c u₀ (deriv u₀) (deriv f₀)
    originCutoff rightCutoff φ (deriv φ)
local notation "W[" c "]" => (fun x ↦ R[c] x * φ x)
local notation "n₀" => VelocityMoments.numerators 10 (deriv f₀) originCutoff rightCutoff φ

/-- The weight is positive on the open support. -/
theorem energyWeight_pos {x : ℝ} (hx : x ∈ Ioo 0 10) : 0 < φ x :=
  _root_.DeGregorio.LinearStability.energyWeight_pos
    (singularKernel_neg hx) (profileCombination_exactSlopes_neg hx)

/-- Measurability includes the totalized endpoint values of the singular weight. -/
theorem measurable_energyWeight : Measurable φ :=
  _root_.DeGregorio.LinearStability.measurable_energyWeight
    (contDiff_originCutoff (n := 1)).continuous.measurable
    (contDiff_rightCutoff (n := 1)).continuous.measurable
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable
    (measurable_deriv f₀)

/-- Fixed coefficient and six-vector conditions for the nonlocal estimate. -/
structure NonlocalCertificate (cBar : ℝ) where
  /-- Bound for the squared origin interaction multiplier. -/
  originBound : ℝ
  /-- Bound for the squared right endpoint interaction multiplier. -/
  endpointBound : ℝ
  /-- Absolute bound for the fixed damping coefficient. -/
  dampingBound : ℝ
  /-- Weighted origin multiplier certificate. -/
  origin_bound : ∀ x ∈ Ioo 0 10,
    (x ^ 3 * deriv f₀ x * originCutoff x) ^ 2 * φ x ≤ originBound
  /-- Weighted right endpoint multiplier certificate. -/
  endpoint_bound : ∀ x ∈ Ioo 0 10,
    ((x - 10) ^ 2 * deriv f₀ x * rightCutoff x) ^ 2 * φ x ≤ endpointBound
  /-- A fixed damping bound gives both damping and reserve integrability. -/
  damping_bound : ∀ x ∈ Ioo 0 10, |D[cBar] x| ≤ dampingBound
  /-- The nonlocal reserve is nonnegative throughout the open support. -/
  reserve_nonneg : ∀ x ∈ Ioo 0 10, 0 ≤ R[cBar] x
  /-- Its product with the weight is positive almost everywhere. -/
  weight_pos : ∀ᵐ x ∂volume.restrict (Ioo 0 10), 0 < W[cBar] x
  /-- All six normalized fixed numerator vectors belong to L². -/
  vectors : ∀ i, MemLp (fun x ↦ n₀ i x / √(W[cBar] x)) 2 (volume.restrict (Ioo 0 10))
  /-- Fourth-power trace bound for the nonlocal six-vector matrix. -/
  trace_lt : Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 10))
    (W[cBar]) n₀ momentPairSwap ^ 4) < 16

/-- The four perturbation-dependent nonlocal memberships follow from finite
vorticity energy. This implication also applies to time-vorticity slices. -/
theorem NonlocalCertificate.domains {cBar : ℝ} {q : ℝ → ℝ}
    (cert : NonlocalCertificate cBar)
    (hq : AEStronglyMeasurable q (volume.restrict (Ioo 0 10)))
    (henergy : IntegrableOn (fun x ↦ q x ^ 2 * φ x) (Ioo 0 10)) :
    MemLp (fun x ↦ x ^ 3 * deriv f₀ x * originCutoff x * φ x * q x)
      2 (volume.restrict (Ioo 0 10)) ∧
    MemLp (fun x ↦ (x - 10) ^ 2 * deriv f₀ x * rightCutoff x * φ x * q x)
      2 (volume.restrict (Ioo 0 10)) ∧
    MemLp (fun x ↦ q x * √(W[cBar] x)) 2 (volume.restrict (Ioo 0 10)) ∧
    IntegrableOn (fun x ↦ D[cBar] x * q x ^ 2 * φ x) (Ioo 0 10) := by
  have hφae : 0 ≤ᵐ[volume.restrict (Ioo 0 10)] φ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ (energyWeight_pos hx).le
  have hG0 := memLp_mul_weight_of_integrable_weighted_sq
    (((measurable_id.pow_const 3).mul (measurable_deriv f₀)).mul
      (contDiff_originCutoff (n := 1)).continuous.measurable).aestronglyMeasurable
    hq hφae
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ cert.origin_bound x hx) henergy
  have hG1 := memLp_mul_weight_of_integrable_weighted_sq
    ((((measurable_id.sub_const 10).pow_const 2).mul (measurable_deriv f₀)).mul
      (contDiff_rightCutoff (n := 1)).continuous.measurable).aestronglyMeasurable
    hq hφae
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ cert.endpoint_bound x hx) henergy
  have hDm : Measurable (D[cBar]) := by
    have hu := (contDiff_one_interpolatedVelocity exactSlopes).continuous.measurable
    have hw := measurable_energyWeight
    unfold dampingCoefficient transportWeightDerivative transportProfile
    fun_prop
  have hAm : Measurable
      (interiorInteractionCoefficient 10 (deriv f₀) originCutoff rightCutoff φ) := by
    have ho := (contDiff_originCutoff (n := 1)).continuous.measurable
    have hr := (contDiff_rightCutoff (n := 1)).continuous.measurable
    have hw := measurable_energyWeight
    unfold interiorInteractionCoefficient
    fun_prop
  have hRm : Measurable (R[cBar]) := (hDm.neg.sub hAm).sub_const (3 / 10)
  have hRb : ∀ x ∈ Ioo 0 10, R[cBar] x ≤ cert.dampingBound := by
    intro x hx
    have ha := interiorInteractionCoefficient_nonneg (L := 10)
      (omegaBarX := deriv f₀) (chiOrigin := originCutoff) (chiRight := rightCutoff)
      (energyWeight_pos hx).le
    have hb := cert.damping_bound x hx
    have hd := neg_le_abs (D[cBar] x)
    change -D[cBar] x - _ - 3 / 10 ≤ _
    linarith
  have hqW := memLp_mul_sqrt_reserve_of_integrable_weighted_sq
    hRm.aestronglyMeasurable measurable_energyWeight.aestronglyMeasurable hq hφae
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ cert.reserve_nonneg x hx)
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hRb x hx) henergy
  refine ⟨hG0, hG1, hqW, ?_⟩
  have hb : ∀ᵐ x ∂volume.restrict (Ioo 0 10), ‖D[cBar] x‖ ≤ cert.dampingBound :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ cert.damping_bound x hx
  simpa only [IntegrableOn, mul_assoc] using henergy.bdd_mul hDm.aestronglyMeasurable hb

end DeGregorio.Stability.EvolvedSpatial
