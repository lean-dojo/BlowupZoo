/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.WeightedTraces
public import DeGregorio.Stability.Refined.FiniteEnergyDomain

/-!
# The derivative domain at evolved times

Finite paper energy and a normalized local C² jet give all twenty fields of the
refined derivative domain. Finite endpoint limits of `x² A` replace preservation
of an initializer germ. The other hypotheses concern fixed coefficients and the
six-vector reserve certificate.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped NNReal Topology

namespace DeGregorio.LinearStability.Refined

/-- Construct the evolved spatial domain from finite energy and weighted profile traces.
The normalized origin jet is a single derivative value, not a zero germ. -/
theorem derivativeDomain_of_weighted_energy_and_weighted_traces
    {L a0 aL CD CKX : ℝ} {f u omega omegaX A AX B D2 phi K KX : ℝ → ℝ}
    {kf kw : ℝ≥0}
    (hL : 0 < L) (hf : LipschitzWith kf f) (hf0 : f 0 = 0) (hfL : f L = 0)
    (hfneg : ∀ x ∈ Ioo 0 L, f x < 0)
    (homega : LipschitzWith kw omega) (hc : HasCompactSupport omega)
    (hodd : Function.Odd omega) (hzeroL : omega L = 0)
    (hregular : ContDiffAt ℝ 2 omega 0) (hd0 : deriv omega 0 = 0)
    (hderiv : ∀ x ∈ Ioo 0 L, HasDerivAt omega (omegaX x) x)
    (homegaX : Measurable omegaX)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0)
    (hA : Measurable A) (hAX : Measurable AX) (hB : Measurable B)
    (hD : Measurable D2) (hphim : Measurable phi) (hKm : Measurable KX)
    (hAc : ContinuousOn A (Ioo 0 L)) (hAr : Tendsto A (𝓝[<] L) (𝓝 aL))
    (ha0 : Tendsto (fun x ↦ x ^ 2 * A x) (𝓝[>] 0) (𝓝 a0))
    (hK : Continuous K)
    (hDbound : ∀ x ∈ Ioo 0 L, |D2 x| ≤ CD)
    (hKbound : ∀ x ∈ Ioo 0 L, |KX x| ≤ CKX)
    (hphi : ∀ x ∈ Ioo 0 L, 0 ≤ phi x)
    (hcompare : ∀ x ∈ Ioo 0 L,
      |B x - K x| ≤ (1 / 10 : ℝ) * √(phi x) * √(derivativeEnergyWeight L f x))
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < boundaryWeight L A AX phi x)
    (hn : ∀ i, MemLp (fun x ↦ numerators L A AX i x / √(boundaryWeight L A AX phi x))
      2 (volume.restrict (Ioo 0 L)))
    (hE0 : IntegrableOn (fun x ↦ omega x ^ 2 * phi x) (Ioo 0 L))
    (hE1 : IntegrableOn
      (fun x ↦ omegaX x ^ 2 * derivativeEnergyWeight L f x) (Ioo 0 L)) :
    DerivativeDomain L u omega omegaX A AX B D2 phi (derivativeEnergyWeight L f) K KX := by
  have hquot := memLp_div_id_of_derivativeEnergy hf hf0 hfL hfneg
    homegaX.aestronglyMeasurable hE1
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt
  have hT : Continuous (transportProfile (-u L / L) u) := by
    unfold transportProfile
    fun_prop
  apply derivativeDomain_of_weighted_energy hL hf hf0 hfL hfneg homega hc hodd hzeroL
    hregular hd0 hderiv homegaX hu hu0 hA hAX hB hD hphim hKm hK hDbound hKbound
    hphi hcompare hW hn
    (integrable_velocity_raw_of_weighted_traces hL hu hu0 hA hAc ha0 hAr hquot)
    (tendsto_velocity_flux_of_weighted_trace (hu 0) hu0
      (by simpa only [hd0] using (hregular.differentiableAt (by norm_num)).hasDerivAt)
      hodd.map_zero ha0) _ hE0 hE1
  simpa only [hzeroL, mul_zero] using
    (((hT.tendsto L).mono_left nhdsWithin_le_nhds).mul hAr).mul
      ((homega.continuous.tendsto L).mono_left nhdsWithin_le_nhds)

end DeGregorio.LinearStability.Refined
