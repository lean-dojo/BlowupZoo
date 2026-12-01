/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Integral.NonnegativeSum
public import PDE.Analysis.MeasureTheory.Lp.WeightedL2.Domain
public import DeGregorio.Stability.EnergyEstimate
public import DeGregorio.Stability.SmoothInitialization
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Bochner energy of smooth compact odd initial data

The lower-integral error delivered by endpoint flattening and relative mollification
controls `weightedEnergySquared`, with its coefficient `μ = 1/50`. Finiteness
proves integrability of both energy densities and the weighted `L²` hypotheses
of `weightedEnergyProduction_le`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff

namespace DeGregorio.Stability

open _root_.DeGregorio.LinearStability PDE.Analysis.Calculus
open DeGregorio.Certificates

variable {chiOrigin chiRight f q : ℝ → ℝ}

local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) chiOrigin chiRight f (deriv f)
local notation "ψ" => derivativeEnergyWeight 10 f

/-- The two Bochner integrability statements underlying the paper's energy. -/
structure WeightedEnergyIntegrable (chiOrigin chiRight f q : ℝ → ℝ) : Prop where
  /-- Integrability of the vorticity energy density. -/
  vorticity : IntegrableOn (fun x ↦ q x ^ 2 *
    energyWeight 10 (1 / 200) (1 / 250) chiOrigin chiRight f (deriv f) x) (Ioo 0 10)
  /-- Integrability of the derivative energy density. -/
  derivative : IntegrableOn (fun x ↦ deriv q x ^ 2 *
    derivativeEnergyWeight 10 f x) (Ioo 0 10)

/-- Finite nonnegative lower-integral error forces both energy summands to be integrable. -/
theorem weightedEnergyIntegrable_of_singularWeightedH1Error_ne_top
    (hchiOrigin : Measurable chiOrigin) (hchiRight : Measurable chiRight)
    (hf : Measurable f) (hq : Measurable q)
    (hfneg : ∀ x ∈ Ioo 0 10, f x < 0)
    (hdenneg : ∀ x ∈ Ioo 0 10,
      profileCombination 10 chiOrigin chiRight f (deriv f) x < 0)
    (hfinite : singularWeightedH1Error φ ψ q 10 ≠ (∞ : ℝ≥0∞)) :
    WeightedEnergyIntegrable chiOrigin chiRight f q := by
  have hw := measurable_energyWeight (L := 10) (e := 1 / 200) (f := 1 / 250)
    hchiOrigin hchiRight hf (measurable_deriv f)
  have hv := measurable_derivativeEnergyWeight (L := 10) hf
  have hqm := ((hq.pow_const 2).mul hw).aestronglyMeasurable
    (μ := volume.restrict (Ioo 0 10))
  have hqdm := (((measurable_deriv q).pow_const 2).mul hv).aestronglyMeasurable
    (μ := volume.restrict (Ioo 0 10))
  have hq0 : 0 ≤ᵐ[volume.restrict (Ioo 0 10)] fun x ↦ q x ^ 2 * φ x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
      mul_nonneg (sq_nonneg _) (energyWeight_nonneg hdenneg x hx)
  have hqd0 : 0 ≤ᵐ[volume.restrict (Ioo 0 10)] fun x ↦ deriv q x ^ 2 * ψ x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
      mul_nonneg (sq_nonneg _) (derivativeEnergyWeight_nonneg hfneg x hx)
  exact ⟨integrable_left_of_lintegral_ofReal_add_ne_top hqm hqdm hq0 hqd0 hfinite,
    integrable_right_of_lintegral_ofReal_add_ne_top hqm hqdm hq0 hqd0 hfinite⟩

/-- The first square-root weighted `L²` input of `weightedEnergyProduction_le`. -/
theorem WeightedEnergyIntegrable.memLp_vorticity
    (henergy : WeightedEnergyIntegrable chiOrigin chiRight f q)
    (hchiOrigin : Measurable chiOrigin) (hchiRight : Measurable chiRight)
    (hf : Measurable f) (hq : Measurable q)
    (hdenneg : ∀ x ∈ Ioo 0 10,
      profileCombination 10 chiOrigin chiRight f (deriv f) x < 0) :
    MemLp (fun x ↦ q x * √(φ x)) 2 (volume.restrict (Ioo 0 10)) := by
  apply memLp_mul_sqrt_of_integrable_weighted_sq_ae hq.aestronglyMeasurable
    (measurable_energyWeight hchiOrigin hchiRight hf
      (measurable_deriv f)).aestronglyMeasurable _ henergy.vorticity
  exact (ae_restrict_mem measurableSet_Ioo).mono (energyWeight_nonneg hdenneg)

/-- The derivative square-root weighted `L²` input of `weightedEnergyProduction_le`. -/
theorem WeightedEnergyIntegrable.memLp_derivative
    (henergy : WeightedEnergyIntegrable chiOrigin chiRight f q)
    (hf : Measurable f) (hfneg : ∀ x ∈ Ioo 0 10, f x < 0) :
    MemLp (fun x ↦ deriv q x * √(ψ x)) 2 (volume.restrict (Ioo 0 10)) := by
  apply memLp_mul_sqrt_of_integrable_weighted_sq_ae (measurable_deriv q).aestronglyMeasurable
    (measurable_derivativeEnergyWeight hf).aestronglyMeasurable _ henergy.derivative
  exact (ae_restrict_mem measurableSet_Ioo).mono (derivativeEnergyWeight_nonneg hfneg)

/-- The `μ = 1/50` Bochner energy is smaller than every strict upper bound on
the unscaled lower-integral error. -/
theorem weightedEnergySquared_lt_of_singularWeightedH1Error_lt
    (hchiOrigin : Measurable chiOrigin) (hchiRight : Measurable chiRight)
    (hf : Measurable f) (hq : Measurable q)
    (hfneg : ∀ x ∈ Ioo 0 10, f x < 0)
    (hdenneg : ∀ x ∈ Ioo 0 10,
      profileCombination 10 chiOrigin chiRight f (deriv f) x < 0)
    {ε : ℝ} (hsmall : singularWeightedH1Error φ ψ q 10 < ENNReal.ofReal ε) :
    weightedEnergySquared chiOrigin chiRight f q < ε := by
  have hw := measurable_energyWeight (L := 10) (e := 1 / 200) (f := 1 / 250)
    hchiOrigin hchiRight hf (measurable_deriv f)
  have hv := measurable_derivativeEnergyWeight (L := 10) hf
  unfold weightedEnergySquared weightedEnergy
  apply integral_add_mul_lt_of_lintegral_ofReal_add_lt
    ((hq.pow_const 2).mul hw).aestronglyMeasurable
    (((measurable_deriv q).pow_const 2).mul hv).aestronglyMeasurable
    _ _ (by norm_num [energyMix]) hsmall
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
      mul_nonneg (sq_nonneg _) (energyWeight_nonneg hdenneg x hx)
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
      mul_nonneg (sq_nonneg _) (derivativeEnergyWeight_nonneg hfneg x hx)

end DeGregorio.Stability
