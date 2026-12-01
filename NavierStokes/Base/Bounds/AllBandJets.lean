/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Bounds.RadialJets

/-!
# Base-field jet bounds on every dyadic band

The slow base of Section 5.5 is evaluated in the dyadic charts of Section 6.1, where the
radial, axial and temporal variables are rescaled by `Q ^ (1 / 2)`, `Q ^ D` and `Q`. The
scalar Borel sums, the normalized stream factor and the reduced radial component have
polynomial jets on every band of scale `Q ≤ 1`, uniformly in the band, and the physical
radial coefficient has an all-order `Q ^ h` envelope. For the fixed final
aligned base these give the chart estimates used by the oscillatory construction.

## Main results

* `scaled_sum_polynomial`: a scalar Borel sum has polynomial chart jets on every band.
* `radial_envelope`: the radial coefficient has jets bounded by `Q ^ h` on every band.
* `slowBase_estimates`: the band estimates for the final aligned slow base.
* `slowBase_radial_envelope`: the `Q ^ h` envelope for the radial velocity of that base.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: the dyadic charts (6.1); Section 7.1: the chart base velocity, whose radial component
  `b` is `O(ε)` in every fixed slow derivative by (5.42).
-/

open NavierStokes.PhaseCalculus (Slow)
open NavierStokes.SlowBorelBase (Chart)

noncomputable section

namespace NavierStokes.AllBandBaseJets

open Set Filter Function BaseChartJets PhaseJetBounds PrimaryPulseBounds
open scoped ContDiff Topology BigOperators

open BaseRadialJets

/-- A scalar Borel sum with admissible scales has polynomial chart jets on every band of scale
at most one. -/
private theorem scaled_sum_polynomial {ι : Type*} {D : Domain ι Slow}
    {a : ℕ → ℕ} {h r M qlo qhi lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hqlo : 0 < qlo) (hlo : 0 < lo)
    (H : GeometryBounds D h r M qlo qhi lo hi)
    {f : ℕ → SlowBorelBase.Inner → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (ha : SlowBorelBase.AdmissibleScales h f (SlowBorelBase.innerBox lo hi) a)
    (Q : ι → ℝ) (hQ : ∀ i, 0 < Q i) (hQ1 : ∀ i, Q i ≤ 1) :
    PolynomialJets (unitScale D) (fun i p ↦
      SlowBorelBase.slowSum a h f (SlowBorelBase.scaleMap (Q i) (normalizedCoordinates h p))) := by
  let err : Chart → ℝ := fun y ↦ SlowBorelBase.slowSum a h f y - f 0 y.2
  have hs : ContDiffOn ℝ ∞ err sumRegion := by
    intro y hy
    exact ((SlowBorelBase.slowSum_smoothAt ha.strictMono hf h hy.1).sub
      ((hf 0).contDiffAt.comp y contDiffAt_snd)).contDiffWithinAt
  have he := normalized_error_envelope hh hqlo hlo Q hQ err hs (qhi := qhi)
    (fun j ↦ normalized_correction_bound hh hf (SlowBorelBase.innerBox_isCompact lo hi) ha j)
  have hc := normalizedCoordinates_polynomial hh hh1 hqlo H
  have hmap (i : ι) (p : Slow) (hp : p ∈ (unitScale D).carrier i) :
      normalizedCoordinates h p ∈ innerRegion qlo qhi lo hi := by
    exact ⟨H.q_range i p hp, H.x_range i p hp,
      abs_lt.mp (normalizedCoordinates_eta hh hh1 (H.time i p hp))⟩
  have hec := he.comp hc (fun _ ↦ rfl) hmap
  have hlead : PolynomialJets (unitScale D) (fun _ p ↦ f 0 (normalizedCoordinates h p).2) := by
    apply (hc.clm (ContinuousLinearMap.snd ℝ ℝ SlowBorelBase.Inner)).compact_comp isOpen_univ
      (hf 0).contDiffOn (SlowBorelBase.innerBox_isCompact lo hi) (subset_univ _)
    intro i p hp
    have heta := abs_lt.mp (normalizedCoordinates_eta hh hh1 (H.time i p hp))
    exact ⟨⟨(H.x_range i p hp).1.le, (H.x_range i p hp).2.le⟩, heta.1.le, heta.2.le⟩
  have hep := hec.to_polynomial (fun i _ _ ↦
    Real.rpow_le_one (hQ i).le (hQ1 i) (show 0 ≤ 2 * h by linarith))
  apply (hep.add hlead).congr
  intro i p _
  simp only [err, Function.comp_apply, SlowBorelBase.scaleMap_apply, sub_add_cancel]

/-- The normalized stream factor has polynomial jets on every band of scale at most one. -/
private theorem normalizedStream_polynomial {ι : Type*} {D : Domain ι Slow}
    {a : ℕ → ℕ} {h C r M qlo qhi lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hr : 0 < r) (hM : 1 ≤ M)
    (hqlo : 0 < qlo) (hlo : 0 < lo)
    (H : GeometryBounds D h r M qlo qhi lo hi)
    {d : SlowBorelBase.Coefficients} (hd : SlowBorelBase.SmoothCoefficients d)
    (ha : SlowBorelBase.AdmissibleScales h (SlowBorelBase.coefficientBundle C d)
      (SlowBorelBase.innerBox lo hi) a)
    (Q : ι → ℝ) (hQ : ∀ i, 0 < Q i) (hQ1 : ∀ i, Q i ≤ 1) :
    PolynomialJets (unitScale D) (fun i ↦ normalizedStream a h d (Q i)) := by
  have hs := scaled_sum_polynomial hh hh1 hqlo hlo H (averageSequence_smooth hd)
    (averageSequence_admissible hd ha) Q hQ hQ1
  exact (geometry_factors_polynomial hh hh1 hr hM hqlo H).2.mul hs

/-- The reduced radial component has polynomial jets on every band of scale at most one. -/
theorem reducedRadial_polynomial {ι : Type*} {D : Domain ι Slow}
    {a : ℕ → ℕ} {h C r M qlo qhi lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hr : 0 < r) (hM : 1 ≤ M)
    (hqlo : 0 < qlo) (hlo : 0 < lo)
    (H : GeometryBounds D h r M qlo qhi lo hi)
    {d : SlowBorelBase.Coefficients} (hd : SlowBorelBase.SmoothCoefficients d)
    (ha : SlowBorelBase.AdmissibleScales h (SlowBorelBase.coefficientBundle C d)
      (SlowBorelBase.innerBox lo hi) a)
    (Q : ι → ℝ) (hQ : ∀ i, 0 < Q i) (hQ1 : ∀ i, Q i ≤ 1) :
    PolynomialJets (unitScale D) (fun i ↦ reducedRadial a h d (Q i)) := by
  have hs := normalizedStream_polynomial hh hh1 hr hM hqlo hlo H hd ha Q hQ hQ1
  have hR : PolynomialJets (unitScale D) (fun _ p ↦ p.1) := by
    have hb : ∀ i, ∀ p ∈ (unitScale D).carrier i,
        ‖(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p + 0‖ ≤ M * (unitScale D).scale i ^ 0 := by
      intro i p hp
      simpa only [ContinuousLinearMap.coe_fst', add_zero, pow_zero, mul_one] using
        (norm_fst_le p).trans (H.bounded i p hp)
    simpa only [ContinuousLinearMap.coe_fst', add_zero] using
      (PolynomialJets.affine (D := unitScale D) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
        (fun _ ↦ 0) (m := 0) hM hb)
  exact (hR.div_const 2).neg.mul (hs.directional (0, (1, 0)))

/-- The physical radial coefficient has an all-order `Q ^ h` envelope, uniformly in the band
and the label. -/
private theorem radial_envelope {ι : Type*} {D : Domain ι Slow}
    {a : ℕ → ℕ} {h C r M qlo qhi lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hr : 0 < r) (hM : 1 ≤ M)
    (hqlo : 0 < qlo) (hlo : 0 < lo)
    (H : GeometryBounds D h r M qlo qhi lo hi)
    {d : SlowBorelBase.Coefficients} (hd : SlowBorelBase.SmoothCoefficients d)
    (ha : SlowBorelBase.AdmissibleScales h (SlowBorelBase.coefficientBundle C d)
      (SlowBorelBase.innerBox lo hi) a)
    (Q : ι → ℝ) (hQ : ∀ i, 0 < Q i) (hQ1 : ∀ i, Q i ≤ 1) :
    EnvelopeJets (unitScale D) (fun i _ ↦ Q i ^ h) (fun i ↦ radial a h C d (Q i)) := by
  have hp := reducedRadial_polynomial hh hh1 hr hM hqlo hlo H hd ha Q hQ hQ1
  have hw := scalar_envelope D (fun i ↦ Q i ^ h) (fun i ↦ (Real.rpow_pos_of_pos (hQ i) h).le)
  apply (hw.smul_polynomial hp).congr
  intro i p hp
  simpa only [smul_eq_mul] using (radial_eq ha.strictMono hh hh1 (hQ i) hd (H.time i p hp)).symm

section FinalBase

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- The scales of the final aligned base give the tangential band estimates on every band of
scale at most one. -/
theorem slowBase_estimates {ι : Type*} {D : Domain ι Slow}
    (upper : ℝ) (B : ℕ) {r M qlo qhi lo hi : ℝ}
    (hr : 0 < r) (hM : 1 ≤ M) (hqlo : 0 < qlo) (hlo : 0 < lo)
    (hhi : hi ≤ AnnularSlowBase.boxRadius W upper)
    (hgeom : GeometryBounds D F.data.h r M qlo qhi lo hi)
    (Q : ι → ℝ) (hQ : ∀ i, 0 < Q i) (hQ1 : ∀ i, Q i ≤ 1) :
    Estimates D Q (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
      (AnnularSlowBase.coefficients H v) :=
  BaseChartJets.band_estimates F.data.h_pos F.data.h_lt_half hr hM hqlo hlo hgeom
    (AnnularSlowBase.coefficients_smooth H v)
    (AnnularSlowBase.scales_admissible_on H v upper B hlo.le hhi) Q hQ hQ1

/-- With the same scales, the radial velocity of the final aligned base, rescaled by
`Q ^ A`, has jets bounded by `Q ^ h` on every band. -/
theorem slowBase_radial_envelope {ι : Type*} {D : Domain ι Slow}
    (upper : ℝ) (B : ℕ) {r M qlo qhi lo hi : ℝ}
    (hr : 0 < r) (hM : 1 ≤ M) (hqlo : 0 < qlo) (hlo : 0 < lo)
    (hhi : hi ≤ AnnularSlowBase.boxRadius W upper)
    (hgeom : GeometryBounds D F.data.h r M qlo qhi lo hi)
    (Q : ι → ℝ) (hQ : ∀ i, 0 < Q i) (hQ1 : ∀ i, Q i ≤ 1) :
    EnvelopeJets (unitScale D) (fun i _ ↦ Q i ^ F.data.h) (fun i p ↦
      Q i ^ CoordinateAlgebra.A F.data.h *
        AnnularSlowBase.velocity H v upper B (bandPoint F.data.h (Q i) p) 0) :=
  radial_envelope F.data.h_pos F.data.h_lt_half hr hM hqlo hlo hgeom
    (AnnularSlowBase.coefficients_smooth H v)
    (AnnularSlowBase.scales_admissible_on H v upper B hlo.le hhi) Q hQ hQ1

end FinalBase

end NavierStokes.AllBandBaseJets
