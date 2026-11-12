/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Cycle.Parameters
import NavierStokes.Original.Actual.Carrier.Geometry
import NavierStokes.Original.Waves.Particular.ScalarParticularSupport
import NavierStokes.Original.Actual.Carrier.Transport
import NavierStokes.Original.Actual.Initial.CoreSupport
import NavierStokes.Original.Actual.Waves.ParticularRegularity

/-!
# Support of the finite signed-wave assembly

A correction cycle adds a particular block and two signed increments (tangent and curl) to the
current block of each label. All four share the primary slots, physical windows and absolute
auxiliary coordinate, and all vanish off the closed label carrier
`SelectedInitialization.labelCarrier l n`. For the signed pieces this follows from the native
mask and cutoff product, and on the refined carrier `SelectedCoreSupport.refinedCarrier`, which
adds the radial and dyadic constraints, from the target and mask factors
(`refined_signed_common_zero`, `refined_signed_inputSupport`). For the particular piece, a closed
incoming carrier that factors through slow coordinates is preserved by the particular solve. Input
support together with the vanishing zero mode gives supported oscillations. The section
`ComputedFamily` packages the cycle into `SignedMeanGain.Assembly`, with the quantitative wave
bounds as hypotheses.

## Main definitions

* `label`: the slot label of a cycle label.
* `refinedSlowCore`: the slow core of the refined carrier.
* `family`: the signed family of the cycle.
* `assembly`: the geometric assembly of the cycle on the fixed slots.

## Main results

* `refined_signed_inputSupport`: the exact signed block and its Gaussian error are supported in
  the refined carrier.
* `cycle_particular_inputSupport`, `cycle_refined_particular_inputSupport`: the particular blocks
  keep the label and refined carriers of the stored blocks.
* `supportedOscillations_blocks`, `particular_supported_of_inputSupport`: the stored and the
  particular blocks have supported oscillations.
* `assembly_supports`: the support predicates consumed by mean composition.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.2: the solution keeps the slow, transverse and shell supports of its source;
  Proposition 9.3(i): the harmonic coefficients are supported in the source supports `Ωγ`.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.SelectedCycleAssembly

open Set Function Filter WeightedClasses CorrectionState CorrectionStep CorrectionInitialization
open scoped ContDiff Topology BigOperators

/-- The slot label of `l`, the map used by the primary covariance. -/
noncomputable def label {B N0 : ℕ} (_n : ℕ) (l : Index B N0) : SlotColoring.Label :=
  SelectedPrimaryCovariance.signedLabelOf l

/-- Blocks with input support on the label carriers and no zero mode have supported
oscillations: off the carrier every harmonic coefficient of the velocity vanishes. -/
private theorem supported_of_inputSupport {B N0 : ℕ}
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (b : Index B N0 → HarmonicBlock Point)
    (G A : Index B N0 → HarmonicResidual.BlockCoefficients Point)
    (hs : ∀ l,
      HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
        (SelectedInitialization.labelCarrier l) (b l) (G l) (A l))
    (hzero : ∀ l, HarmonicWaveInteraction.ZeroMode (b l)) :
    LabelSumBounds.SupportedOscillations SelectedPrimary.slots label
      SelectedPrimaryCovariance.physicalWindow SelectedPrimaryCovariance.absoluteAuxiliary
      SelectedInitialization.geometry.strip.domain (fun l ↦ (b l).oscillation) := by
  intro l n x hx θ i hn
  have hc : x ∈ SelectedInitialization.labelCarrier l n := by
    by_contra hc
    exact hn (SelectedCycleParameters.field_zero_of_support ((b l).velocity n i)
      ((hs l).velocity n i)
      (hzero l n i) _ _ _ (SelectedInitialization.geometry.strip_subset hx) hc θ)
  exact ⟨SelectedCarrierGeometry.labelCarrier_window hN (l.2, l.1) n hx hc,
    SelectedCarrierGeometry.labelCarrier_liftedSupport (l.2, l.1) n hc⟩

section SignedSupport

variable {B N0 : ℕ}

/-- Off the label carrier, either the signed cutoff or the slow mask vanishes on a
neighborhood. -/
private theorem signed_cutoff_or_mask_germ (l : Index B N0) (n : ℕ)
    (k : TorusInverse.Frequency) {x : Point × ℝ}
    (hx : x.1 ∉ SelectedInitialization.labelCarrier l n) :
    (SelectedSignedStageControls.cutoff l k n =ᶠ[𝓝 x] fun _ ↦ 0) ∨
    (SelectedSignedStageControls.mask l k n =ᶠ[𝓝 x] fun _ ↦ 0) := by
  by_cases hs : (SelectedSignedStageControls.nativePoint l n k x).1 ∈
      SelectedGaussianCoverage.slowMaskCore SelectedPrimary.certificate SelectedPrimary.modulation
        (SelectedPrimary.choice B N0).prepared l.1
  · left
    refine PeriodizedWaveBounds.zero_germ_of_support
      ((SelectedGaussianCoverage.sourceCell_compact SelectedPrimary.slots.radius
        ((SelectedPrimary.phases B N0 0).L l.1) 1).isClosed.preimage
          (SelectedSignedStageControls.nativePoint_smooth l n k).continuous.snd)
      (fun y hy ↦ ?_) fun hz ↦ hx ⟨k, hs, hz⟩
    -- A nonzero signed cutoff places the native transverse point in the Gaussian source cell
    -- `[-r, r] × [L/6, 5L/6]`.
    let z := SelectedSignedStageControls.nativePoint l n k y
    have ht : PartitionedCovariance.cutoff SelectedPrimary.slots.radius z.2.1 ≠ 0 := by
      intro hz
      exact hy (by change PartitionedCovariance.cutoff _ _ * _ = 0; rw [hz, zero_mul])
    have hg : SelectedPrimary.gaussian l.1 z ≠ 0 := by
      intro hz
      exact hy (by change _ * SelectedPrimary.gaussian l.1 z = 0; rw [hz, mul_zero])
    have htrans : z.2.1 ∈ Ioo (-SelectedPrimary.slots.radius) SelectedPrimary.slots.radius := by
      rw [← PartitionedCovariance.cutoff_support SelectedPrimary.slots.radius_pos]
      exact ht
    have hga : |z.2.2 / ((SelectedPrimary.phases B N0 0).L l.1) - 1 / 2| < 1 / 3 :=
      lt_of_not_ge (fun h ↦ hg (GaussianTailFlat.profile_zero h))
    have hL := (SelectedPrimary.phases B N0 0).L_pos l.1
    have hlo : (1 / 6 : ℝ) ≤ z.2.2 / ((SelectedPrimary.phases B N0 0).L l.1) := by grind
    have hhi : z.2.2 / ((SelectedPrimary.phases B N0 0).L l.1) ≤ 5 / 6 := by grind
    refine ⟨⟨htrans.1.le, htrans.2.le⟩, ?_, ?_⟩
    · change ((SelectedPrimary.phases B N0 0).L l.1 / 1) / 6 ≤ z.2.2
      simpa only [div_eq_mul_inv, inv_one, mul_one, one_mul, mul_comm] using
        (le_div_iff₀ hL).mp hlo
    · change z.2.2 ≤ 5 * ((SelectedPrimary.phases B N0 0).L l.1 / 1) / 6
      simpa only [div_eq_mul_inv, inv_one, mul_one, one_mul, mul_comm, mul_assoc,
        mul_left_comm] using (div_le_iff₀ hL).mp hhi
  · right
    exact PeriodizedWaveBounds.zero_germ_of_support
      ((SelectedGaussianCoverage.slowMaskCore_closed SelectedPrimary.certificate
        SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared l.1).preimage
          (SelectedSignedStageControls.nativePoint_smooth l n k).continuous.fst)
      (fun y hy ↦ SelectedPrimary.spatialMask_native_support l.1
        (SelectedSignedStageControls.nativePoint l n k y).1 hy) hs

/-- If near `x` every signed copy has a vanishing cutoff or a vanishing mask, the corrected
amplitude, common pressure and Gaussian error of the signed copy vanish near `x`. -/
private theorem signed_zero_germs_of_native (l : Index B N0) (s : StripData Point)
    (request : ℕ → Point × ℝ → Vec2) (n : ℕ) {x : Point × ℝ}
    (hk : ∀ k, (SelectedSignedStageControls.cutoff l k n =ᶠ[𝓝 x] fun _ ↦ 0) ∨
      (SelectedSignedStageControls.mask l k n =ᶠ[𝓝 x] fun _ ↦ 0)) :
    let a := (SelectedSignedStageControls.parameters l).copyData s request
    ((a.commonCorrected (HarmonicWaveInteraction.productStrip s)
      (SelectedSignedStageControls.parameters l).directions).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    (a.common.pressure n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    (a.globalGaussian (SelectedSignedStageControls.parameters l).directions n =ᶠ[𝓝 x]
      fun _ ↦ 0) := by
  dsimp only
  apply LabelSupportPreservation.common_zero_germs_of_native _ (SelectedSignedStageControls.cells l)
    (SelectedSignedStageControls.cutoff_support l) _ _
  · exact Filter.Eventually.of_forall (fun _ ↦ rfl)
  · intro k _
    refine (hk k).imp id fun hm ↦ ⟨?_, ?_⟩
    · filter_upwards [hm] with y hy
      exact ((SelectedSignedStageControls.parameters l).raw_zero_of_mask request n k y hy).1
    · filter_upwards [hm] with y hy
      exact ((SelectedSignedStageControls.parameters l).raw_zero_of_mask request n k y hy).2

variable (l : Index B N0) (s : StripData Point) (request : ℕ → Point × ℝ → Vec2)
  (n : ℕ) {x : Point × ℝ}

/-- Off the refined carrier, either every signed copy has a vanishing cutoff or a vanishing mask
near `x` (off the label carrier, or outside the dyadic band), or every raw signed amplitude and
pressure vanishes at `x` (outside the radial window). -/
private theorem refined_signed_germ_or_raw_zero
    (hx : x.1 ∈ SelectedInitialization.geometry.domain)
    (hn : x.1 ∉ SelectedCoreSupport.refinedCarrier l n) :
    (∀ k, (SelectedSignedStageControls.cutoff l k n =ᶠ[𝓝 x] fun _ ↦ 0) ∨
      (SelectedSignedStageControls.mask l k n =ᶠ[𝓝 x] fun _ ↦ 0)) ∨
    ∀ k, ((SelectedSignedStageControls.parameters l).copyData s request).amplitude n k x = 0 ∧
      ((SelectedSignedStageControls.parameters l).copyData s request).pressure n k x = 0 := by
  by_cases hb : x.1 ∈ SelectedInitialization.labelCarrier l n
  · have hfull : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion :=
      ⟨hx, mem_univ _⟩
    by_cases hr : SelectedCoreSupport.radialRatio x.1 ∈
        Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
    · have hq : SelectedCoreSupport.nativeQ l n x.1 ∉ Icc (1 / 2 : ℝ) 2 := fun hq ↦
        hn (SelectedCoreSupport.mem_refinedCarrier_of_mem l n hx.1 hb hr hq)
      exact Or.inl fun k ↦
        Or.inr (SelectedWaveRegularityData.mask_zero_germ_outside_band l n k hfull hq)
    · exact Or.inr fun k ↦ SelectedWaveRegularityData.signed_raw_zero_outside l s request n k
        hfull (fun ho ↦ hr ⟨ho.1.le, ho.2.le⟩)
  · exact Or.inl fun k ↦ signed_cutoff_or_mask_germ l n k hb

/-- Off the refined carrier, each localized signed copy has zero amplitude and pressure,
for any request: off the label carrier the cutoff or the mask vanishes, and inside it the
radial window and the dyadic band are factors of the target and the mask. -/
private theorem refined_signed_localized_zero (k : TorusInverse.Frequency)
    (hx : x.1 ∈ SelectedInitialization.geometry.domain)
    (hn : x.1 ∉ SelectedCoreSupport.refinedCarrier l n) :
    (((SelectedSignedStageControls.parameters l).copyData s request).localized k).amplitude
        n x = 0 ∧
    (((SelectedSignedStageControls.parameters l).copyData s request).localized k).pressure
        n x = 0 := by
  rcases refined_signed_germ_or_raw_zero l s request n hx hn with hk | hz
  · rcases hk k with hc | hm
    · have hz :=
        ((SelectedSignedStageControls.parameters l).copyData s request).localized_zero_germs hc
      exact ⟨hz.1.self_of_nhds, hz.2.self_of_nhds⟩
    · have hz :=
        (SelectedSignedStageControls.parameters l).localized_zero_of_mask (s := s) request hm
      exact ⟨hz.1.self_of_nhds, hz.2.self_of_nhds⟩
  · constructor
    · change SelectedSignedStageControls.cutoff l k n x •
        ((SelectedSignedStageControls.parameters l).copyData s request).amplitude n k x = 0
      rw [(hz k).1, smul_zero]
    · change (SelectedSignedStageControls.cutoff l k n x : ℂ) *
        ((SelectedSignedStageControls.parameters l).copyData s request).pressure n k x = 0
      rw [(hz k).2, mul_zero]

/-- Off the refined carrier, the common signed amplitude and pressure vanish. -/
theorem refined_signed_common_zero
    (hx : x.1 ∈ SelectedInitialization.geometry.domain)
    (hn : x.1 ∉ SelectedCoreSupport.refinedCarrier l n) :
    ((SelectedSignedStageControls.parameters l).copyData s request).common.amplitude n x = 0 ∧
    ((SelectedSignedStageControls.parameters l).copyData s request).common.pressure n x = 0 := by
  constructor
  · change (∑' k, _) = 0
    calc
      _ = ∑' _k : TorusInverse.Frequency, (0 : Fin 3 → ℂ) :=
        tsum_congr (fun k ↦ (refined_signed_localized_zero l s request n k hx hn).1)
      _ = 0 := tsum_zero
  · change (∑' k, _) = 0
    calc
      _ = ∑' _k : TorusInverse.Frequency, (0 : ℂ) :=
        tsum_congr (fun k ↦ (refined_signed_localized_zero l s request n k hx hn).2)
      _ = 0 := tsum_zero

/-- Off the refined carrier, the common signed amplitude, its curl correction and the
common pressure vanish on a neighborhood. -/
private theorem refined_signed_common_zero_germs
    (hx : x.1 ∈ SelectedInitialization.geometry.domain)
    (hn : x.1 ∉ SelectedCoreSupport.refinedCarrier l n) :
    let a := (SelectedSignedStageControls.parameters l).copyData s request
    ((a.commonCorrected (HarmonicWaveInteraction.productStrip s)
      (SelectedSignedStageControls.parameters l).directions).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    (a.common.pressure n =ᶠ[𝓝 x] fun _ ↦ 0) := by
  let a := (SelectedSignedStageControls.parameters l).copyData s request
  have hd : ∀ᶠ y : Point × ℝ in 𝓝 x, y.1 ∈ SelectedInitialization.geometry.domain :=
    (SelectedInitialization.geometry.domain_open.preimage continuous_fst).mem_nhds hx
  have hk : ∀ᶠ y : Point × ℝ in 𝓝 x, y.1 ∉ SelectedCoreSupport.refinedCarrier l n :=
    ((SelectedCoreSupport.refinedCarrier_closed l n).preimage continuous_fst).isOpen_compl.mem_nhds
      hn
  have ha : a.common.amplitude n =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hd, hk] with y hy hny
    exact (refined_signed_common_zero l s request n hy hny).1
  have hp : a.common.pressure n =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hd, hk] with y hy hny
    exact (refined_signed_common_zero l s request n hy hny).2
  refine ⟨?_, hp⟩
  have he := ParticularWaveAssembly.realizedCoefficient_germ ha
    (a.background.frequency n) (a.background.radius n)
    ((SelectedSignedStageControls.parameters l).directions.radialField n)
    (fun _ ↦ (SelectedSignedStageControls.parameters l).directions.angular)
    ((SelectedSignedStageControls.parameters l).directions.axialField
      (HarmonicWaveInteraction.productStrip s) n)
    (a.background.phase n)
  simp only [PeriodizedWaveBounds.realizedCoefficient_zero] at he
  exact he

/-- The exact signed block and its Gaussian error are supported in the refined carrier,
for every request. -/
theorem refined_signed_inputSupport :
    HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedCoreSupport.refinedCarrier l)
      ((SelectedSignedStageControls.parameters l).exactBlock s request)
      ((SelectedSignedStageControls.parameters l).gaussianBlock s request).velocity 0 := by
  apply LabelSupportPreservation.blockOfCoefficients_inputSupport
  · intro n x hx hn
    exact (refined_signed_common_zero_germs l s request n (x := (x, 0)) hx hn).1.self_of_nhds
  · intro n x hx hn
    exact (refined_signed_common_zero l s request n (x := (x, 0)) hx hn).2
  · -- Off the refined carrier, the signed Gaussian error vanishes.
    intro n x hx hn
    rcases refined_signed_germ_or_raw_zero l s request n (x := (x, 0)) hx hn with hk | hz
    · exact (signed_zero_germs_of_native l s request n hk).2.2.self_of_nhds
    · replace hz := fun k ↦ (hz k).1
      simp only [PeriodizedWaveBounds.CopyData.globalGaussian,
        PeriodizedWaveBounds.CopyData.globalTail, PeriodizedWaveBounds.copySum,
        PeriodizedWaveBounds.CopyData.localTail, PeriodizedSignedParameters.copyData] at *
      simp only [hz, smul_zero, tsum_zero, add_zero]

/-- A block built from coefficients whose amplitude and pressure vanish on `U` off `K`
has input support `(U, K)` with zero Gaussian and alias errors. -/
private theorem block_inputSupport_of_zero
    (a : LinearWaveBounds.WaveCoefficients (Point × ℝ)) (kp : ℕ → ℤ)
    {U : Set Point} {K : ℕ → Set Point}
    (hv : ∀ n x, x ∈ U → x ∉ K n → a.amplitude n (x, 0) = 0)
    (hp : ∀ n x, x ∈ U → x ∉ K n → a.pressure n (x, 0) = 0) :
    HarmonicSourceSupport.InputSupportOn U K (SignedWaveUpdate.blockOfCoefficients a kp) 0 0 := by
  have hh := LabelSupportPreservation.blockOfCoefficients_inputSupport a kp
    (g := fun _ _ ↦ 0) hv hp (fun _ _ _ _ ↦ rfl)
  refine ⟨hh.velocity, hh.pressure, ?_, ?_⟩ <;> intro n i j _ x _ _ <;>
    simp [HarmonicResidual.realCoefficients_apply]

/-- The signed tangent block is supported in the label carrier. -/
private theorem tangent_inputSupport :
    HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedInitialization.labelCarrier l)
      ((SelectedSignedStageControls.parameters l).tangentBlock s request) 0 0 := by
  apply block_inputSupport_of_zero
  · intro n x hx hn
    exact (refined_signed_common_zero l s request n (x := (x, 0)) hx
      fun h ↦ hn (SelectedCoreSupport.refinedCarrier_subset_broad l n h)).1
  · intro n x hx hn
    exact (refined_signed_common_zero l s request n (x := (x, 0)) hx
      fun h ↦ hn (SelectedCoreSupport.refinedCarrier_subset_broad l n h)).2

/-- The signed curl block, exact minus tangent, is supported in the label carrier. -/
private theorem curl_inputSupport :
    HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedInitialization.labelCarrier l)
      ((SelectedSignedStageControls.parameters l).curlBlock s request) 0 0 := by
  have ha : HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedInitialization.labelCarrier l)
      ((SelectedSignedStageControls.parameters l).exactBlock s request) 0 0 := by
    apply block_inputSupport_of_zero
    · intro n x hx hn
      exact (refined_signed_common_zero_germs l s request n (x := (x, 0)) hx
        fun h ↦ hn (SelectedCoreSupport.refinedCarrier_subset_broad l n h)).1.self_of_nhds
    · intro n x hx hn
      exact (refined_signed_common_zero l s request n (x := (x, 0)) hx
        fun h ↦ hn (SelectedCoreSupport.refinedCarrier_subset_broad l n h)).2
  have hb := tangent_inputSupport l s request
  refine ⟨?_, ?_, ha.gaussian, ha.aliasError⟩
  · intro n i
    change HarmonicSourceSupport.NonzeroSupportedOn _ _
      (HarmonicResidual.realCoefficients (_ - _))
    rw [HarmonicResidual.realCoefficients_sub]
    exact (ha.velocity n i).sub (hb.velocity n i)
  · intro n
    change HarmonicSourceSupport.NonzeroSupportedOn _ _
      (HarmonicResidual.realCoefficients (_ - _))
    rw [HarmonicResidual.realCoefficients_sub]
    exact (ha.pressure n).sub (hb.pressure n)

/-- The signed tangent block has no zero mode. -/
private theorem tangent_zeroMode :
    HarmonicWaveInteraction.ZeroMode
      ((SelectedSignedStageControls.parameters l).tangentBlock s request) :=
  (SignedWaveUpdate.coefficientBlock_zero_coefficient _ _ _ _ _).1

/-- The signed curl block has no zero mode. -/
private theorem curl_zeroMode :
    HarmonicWaveInteraction.ZeroMode
      ((SelectedSignedStageControls.parameters l).curlBlock s request) := by
  intro n i
  change ((SelectedSignedStageControls.parameters l).exactBlock s request).velocity n i 0 -
    ((SelectedSignedStageControls.parameters l).tangentBlock s request).velocity n i 0 = 0
  rw [PeriodizedSignedParameters.exactBlock_zero, tangent_zeroMode, sub_self]

end SignedSupport

section SupportReindex

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Input support transfers along a linear isometry `e : D ≃ E` whenever `e` maps `V`
into `U` and pulls `K` back into `T`. -/
private theorem inputSupport_reindex_on (e : D ≃ₗᵢ[ℝ] E)
    {U : Set E} {K : ℕ → Set E} {V : Set D} {T : ℕ → Set D}
    {b : HarmonicBlock E} {G A : HarmonicResidual.BlockCoefficients E}
    (hs : HarmonicSourceSupport.InputSupportOn U K b G A)
    (hU : ∀ z ∈ V, e z ∈ U)
    (hK : ∀ n z, z ∈ V → e z ∈ K n → z ∈ T n) :
    HarmonicSourceSupport.InputSupportOn V T (StateReindex.block e b)
      (StateReindex.blockCoefficients e G) (StateReindex.blockCoefficients e A) := by
  have hm {c : HarmonicFields.Coefficients E} {n : ℕ}
      (hc : HarmonicSourceSupport.NonzeroSupportedOn U (K n) c) :
      HarmonicSourceSupport.NonzeroSupportedOn V (T n) (StateReindex.coefficients e c) := by
    intro j hj z hz hn
    exact hc j hj (e z) (hU z hz) (fun hk ↦ hn (hK n z hz hk))
  constructor
  · intro n i
    change HarmonicSourceSupport.NonzeroSupportedOn V (T n)
      (HarmonicResidual.realCoefficients (StateReindex.coefficients e (b.velocity n i)))
    rw [StateReindex.realCoefficients_pull]
    exact hm (hs.velocity n i)
  · intro n
    change HarmonicSourceSupport.NonzeroSupportedOn V (T n)
      (HarmonicResidual.realCoefficients (StateReindex.coefficients e (b.pressure n)))
    rw [StateReindex.realCoefficients_pull]
    exact hm (hs.pressure n)
  · intro n i
    change HarmonicSourceSupport.NonzeroSupportedOn V (T n)
      (HarmonicResidual.realCoefficients (StateReindex.coefficients e (G n i)))
    rw [StateReindex.realCoefficients_pull]
    exact hm (hs.gaussian n i)
  · intro n i
    change HarmonicSourceSupport.NonzeroSupportedOn V (T n)
      (HarmonicResidual.realCoefficients (StateReindex.coefficients e (A n i)))
    rw [StateReindex.realCoefficients_pull]
    exact hm (hs.aliasError n i)

end SupportReindex

section CanonicalParticular

variable {B N0 : ℕ} (l : Index B N0)

/-- The canonical particular copy data are the scalar particular data on the transported
cell geometry. -/
private theorem canonical_copyData_eq_scalar
    (c : Context (CycleSlow × Plane)) (u : State (CycleSlow × Plane))
    (b : HarmonicBlock (CycleSlow × Plane))
    (G A : HarmonicResidual.BlockCoefficients (CycleSlow × Plane)) (j : ℤ) :
    let p := SelectedParticularStageControls.canonicalParameters (l.2, l.1)
    p.copyData c u b G A j =
      ScalarParticularSupport.scalarData (ParticularWaveAssembly.residualCarrier p.background b j)
        (fun n ↦ ParticularWaveAssembly.angleTangent (p.tangent j n))
        (ParticularWaveAssembly.sourceFamily c u b G A j)
        (SelectedCarrierTransport.geometry l) (fun _ ↦ SelectedPrimary.slots.radius)
        (fun _ ↦ SelectedCarrierTransport.referenceLength l) (SelectedCarrierTransport.clock l)
        (fun _ ↦ SelectedPrimary.slots.radius_pos)
        (fun _ ↦ SelectedCarrierTransport.referenceLength_pos l)
        (SelectedCarrierTransport.clock_pos l) := by
  dsimp only
  unfold ParticularParameters.copyData ScalarParticularSupport.scalarData
    PeriodizedWaveBounds.complexCopyData ParticularWaveBounds.complexCopyCoefficients
  congr 1
  funext n k z
  exact congrFun (SelectedCarrierTransport.canonical_cutoff l n)
    ((SelectedCarrierTransport.geometry l n).coordinates k z.2)

/-- The native cells of the canonical particular solver for label `l`. -/
noncomputable def particularCells :
    PeriodizedWaveBounds.Cells ((CycleSlow × ℝ) × Plane) TorusInverse.Frequency :=
  ScalarParticularSupport.scalarCells (SelectedCarrierTransport.geometry l)
    (fun _ ↦ SelectedPrimary.slots.radius) (fun _ ↦ SelectedCarrierTransport.referenceLength l)
    (SelectedCarrierTransport.clock l) (SelectedCarrierTransport.geometry_outer_injective l)

end CanonicalParticular

section FactorizedCarrier

variable {B N0 : ℕ} (l : Index B N0)
    (K : ℕ → Set Point) (slowCarrier : ℕ → Set CycleSlow)
    (hK : ∀ n, IsClosed (K n))
    (hfactor : ∀ n p, p ∈ SelectedCarrierTransport.parameterDomain → ∀ Y,
      SelectedCarrierTransport.associatedPoint p Y ∈ K n ↔
        (p, Y) ∈ SelectedGaussianCoverage.sourceRegion (slowCarrier n)
          (SelectedCarrierTransport.geometry l n) SelectedPrimary.slots.radius
          (SelectedCarrierTransport.referenceLength l) (SelectedCarrierTransport.clock l n))
    (c : Context Point) (u : State Point) (b : HarmonicBlock Point)
    (G A : HarmonicResidual.BlockCoefficients Point)
    (hs : HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain K b G A)

include hK hfactor hs

/-- A closed incoming carrier with slow-coordinate factors supplies the
whole-path source germs, including additional refined slow constraints. -/
private theorem source_zero_germ_of_factorization (j : ℤ) (n : ℕ)
    {z : (CycleSlow × ℝ) × Plane}
    (hz : z.1.1 ∈ SelectedCarrierTransport.parameterDomain)
    (hn : (z.1.1, z.2) ∉ SelectedGaussianCoverage.sourceRegion (slowCarrier n)
      (SelectedCarrierTransport.geometry l n) SelectedPrimary.slots.radius
      (SelectedCarrierTransport.referenceLength l) (SelectedCarrierTransport.clock l n)) :
    ParticularWaveAssembly.sourceFamily (StateReindex.context cycleAssoc.symm c)
      (StateReindex.state cycleAssoc.symm u) (StateReindex.block cycleAssoc.symm b)
      (StateReindex.blockCoefficients cycleAssoc.symm G)
        (StateReindex.blockCoefficients cycleAssoc.symm A)
      j n =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have hass : HarmonicSourceSupport.InputSupportOn
      (SelectedCarrierTransport.parameterDomain ×ˢ Set.univ)
      (fun n ↦ cycleAssoc.symm ⁻¹' K n)
      (StateReindex.block cycleAssoc.symm b) (StateReindex.blockCoefficients cycleAssoc.symm G)
      (StateReindex.blockCoefficients cycleAssoc.symm A) :=
    inputSupport_reindex_on cycleAssoc.symm hs (fun _ hx ↦ hx.1) (fun _ _ _ hx ↦ hx)
  apply SelectedGaussianCoverage.sourceFamily_zero_germ _ _ _ _ _
    ((show IsOpen SelectedCarrierTransport.parameterDomain from
      SelectedPrimary.standardRegion.isOpen.preimage continuous_snd).prod isOpen_univ)
    (fun n ↦ (hK n).preimage cycleAssoc.symm.continuous) hass j n ⟨hz, mem_univ _⟩
  intro hk
  exact hn ((hfactor n z.1.1 hz z.2).mp hk)

/-- Inside a native cell and off the factored source region, either the cutoff vanishes
nearby, or amplitude, pressure and source all vanish nearby. The source germ is needed by
the linear cancellation identity. -/
private theorem native_zero_alternative_of_factorization (j : ℤ) (n : ℕ)
    (k : TorusInverse.Frequency) {z : (CycleSlow × ℝ) × Plane}
    (hz : z.1.1 ∈ SelectedCarrierTransport.parameterDomain)
    (hk : z ∈ (particularCells l).carrier n k)
    (hn : (z.1.1, z.2) ∉ SelectedGaussianCoverage.sourceRegion (slowCarrier n)
      (SelectedCarrierTransport.geometry l n) SelectedPrimary.slots.radius
      (SelectedCarrierTransport.referenceLength l) (SelectedCarrierTransport.clock l n)) :
    let a := (SelectedParticularStageControls.canonicalParameters (l.2, l.1)).copyData
      (StateReindex.context cycleAssoc.symm c) (StateReindex.state cycleAssoc.symm u)
      (StateReindex.block cycleAssoc.symm b) (StateReindex.blockCoefficients cycleAssoc.symm G)
      (StateReindex.blockCoefficients cycleAssoc.symm A) j
    (a.cutoff n k =ᶠ[𝓝 z] fun _ ↦ 0) ∨
      ((a.amplitude n k =ᶠ[𝓝 z] fun _ ↦ 0) ∧
       (a.pressure n k =ᶠ[𝓝 z] fun _ ↦ 0) ∧
       (a.source n =ᶠ[𝓝 z] fun _ ↦ 0)) := by
  dsimp only
  rw [canonical_copyData_eq_scalar]
  have ha := ScalarParticularSupport.scalarData_native_zero_alternative
    (ParticularWaveAssembly.residualCarrier
      (SelectedParticularStageControls.canonicalParameters (l.2, l.1)).background
      (StateReindex.block cycleAssoc.symm b) j)
    (fun n ↦ ParticularWaveAssembly.angleTangent
      ((SelectedParticularStageControls.canonicalParameters (l.2, l.1)).tangent j n))
    (ParticularWaveAssembly.sourceFamily (StateReindex.context cycleAssoc.symm c)
      (StateReindex.state cycleAssoc.symm u) (StateReindex.block cycleAssoc.symm b)
      (StateReindex.blockCoefficients cycleAssoc.symm G)
      (StateReindex.blockCoefficients cycleAssoc.symm A) j)
    (SelectedCarrierTransport.geometry l) (fun _ ↦ SelectedPrimary.slots.radius)
    (fun _ ↦ SelectedCarrierTransport.referenceLength l) (SelectedCarrierTransport.clock l)
    (fun _ ↦ SelectedPrimary.slots.radius_pos)
    (fun _ ↦ SelectedCarrierTransport.referenceLength_pos l) (SelectedCarrierTransport.clock_pos l)
    (SelectedCarrierTransport.geometry_outer_injective l) SelectedCarrierTransport.parameterDomain
    slowCarrier (fun n z hz hn ↦ source_zero_germ_of_factorization l K slowCarrier hK hfactor
      c u b G A hs j n hz hn) n k hz hk hn
  rcases ha with ha | ⟨ha, hp⟩
  · exact Or.inl ha
  · exact Or.inr ⟨ha, hp, source_zero_germ_of_factorization l K slowCarrier hK hfactor
      c u b G A hs j n hz hn⟩

/-- Off the factored source region, the common particular amplitude vanishes on a
neighborhood. -/
private theorem common_raw_zero_germ_of_factorization (j : ℤ) (n : ℕ)
    {z : (CycleSlow × ℝ) × Plane}
    (hz : z.1.1 ∈ SelectedCarrierTransport.parameterDomain)
    (hn : (z.1.1, z.2) ∉ SelectedGaussianCoverage.sourceRegion (slowCarrier n)
      (SelectedCarrierTransport.geometry l n) SelectedPrimary.slots.radius
      (SelectedCarrierTransport.referenceLength l) (SelectedCarrierTransport.clock l n)) :
    let a := (SelectedParticularStageControls.canonicalParameters (l.2, l.1)).copyData
      (StateReindex.context cycleAssoc.symm c) (StateReindex.state cycleAssoc.symm u)
      (StateReindex.block cycleAssoc.symm b) (StateReindex.blockCoefficients cycleAssoc.symm G)
      (StateReindex.blockCoefficients cycleAssoc.symm A) j
    a.common.amplitude n =ᶠ[𝓝 z] fun _ ↦ 0 := by
  classical
  let a := (SelectedParticularStageControls.canonicalParameters (l.2, l.1)).copyData
    (StateReindex.context cycleAssoc.symm c) (StateReindex.state cycleAssoc.symm u)
    (StateReindex.block cycleAssoc.symm b) (StateReindex.blockCoefficients cycleAssoc.symm G)
    (StateReindex.blockCoefficients cycleAssoc.symm A) j
  have hsupp : ∀ n k, support (a.cutoff n k) ⊆ (particularCells l).carrier n k := by
    intro n k
    unfold a
    rw [canonical_copyData_eq_scalar]
    exact ScalarParticularSupport.scalarData_cutoff_support _ _ _ _ _ _ _ _ _ _
      (SelectedCarrierTransport.geometry_outer_injective l) n k
  by_cases hcell : ∃ k, z ∈ (particularCells l).carrier n k
  · obtain ⟨k, hk⟩ := hcell
    have hg := a.common_amplitude_germ (particularCells l) hsupp n hk
    rcases native_zero_alternative_of_factorization l K slowCarrier hK hfactor c u b G A hs
      j n k hz hk hn with hcut | ⟨ha, _, _⟩
    · exact hg.trans (a.localized_zero_germs hcut).1
    · apply hg.trans
      filter_upwards [ha] with y hy
      change a.cutoff n k y • a.amplitude n k y = 0
      rw [hy, smul_zero]
  · exact (a.common_zero_germs (particularCells l) hsupp (not_exists.mp hcell)).1

/-- Off the factored source region, the corrected amplitude, common pressure and
Gaussian error of the particular copy vanish on a neighborhood. -/
private theorem copy_zero_germs_of_factorization (j : ℤ)
    (s : StripData ((CycleSlow × ℝ) × Plane))
    (d : LinearWaveBounds.GraphDirections ((CycleSlow × ℝ) × Plane))
    (n : ℕ) {z : (CycleSlow × ℝ) × Plane}
    (hz : z.1.1 ∈ SelectedCarrierTransport.parameterDomain)
    (hn : (z.1.1, z.2) ∉ SelectedGaussianCoverage.sourceRegion (slowCarrier n)
      (SelectedCarrierTransport.geometry l n) SelectedPrimary.slots.radius
      (SelectedCarrierTransport.referenceLength l) (SelectedCarrierTransport.clock l n)) :
    let a := (SelectedParticularStageControls.canonicalParameters (l.2, l.1)).copyData
      (StateReindex.context cycleAssoc.symm c) (StateReindex.state cycleAssoc.symm u)
      (StateReindex.block cycleAssoc.symm b) (StateReindex.blockCoefficients cycleAssoc.symm G)
      (StateReindex.blockCoefficients cycleAssoc.symm A) j
    ((a.commonCorrected s d).amplitude n =ᶠ[𝓝 z] fun _ ↦ 0) ∧
    (a.common.pressure n =ᶠ[𝓝 z] fun _ ↦ 0) ∧
    (a.globalGaussian d n =ᶠ[𝓝 z] fun _ ↦ 0) := by
  dsimp only
  rw [canonical_copyData_eq_scalar]
  exact ScalarParticularSupport.scalarData_zero_germs _ _ _ _ _ _ _ _ _ _
    (SelectedCarrierTransport.geometry_outer_injective l) SelectedCarrierTransport.parameterDomain
    slowCarrier (fun n z hz hn ↦ source_zero_germ_of_factorization l K slowCarrier hK hfactor
      c u b G A hs j n hz hn) s d n hz hn

/-- In associated coordinates, the particular update and its Gaussian error are
supported in the factored source region. -/
private theorem associated_update_inputSupport (s : StripData (CycleSlow × Plane)) (N : ℕ) :
    let p := SelectedParticularStageControls.canonicalParameters (l.2, l.1)
    HarmonicSourceSupport.InputSupportOn (SelectedCarrierTransport.parameterDomain ×ˢ Set.univ)
      (fun n ↦ SelectedGaussianCoverage.sourceRegion (slowCarrier n)
        (SelectedCarrierTransport.geometry l n) SelectedPrimary.slots.radius
        (SelectedCarrierTransport.referenceLength l) (SelectedCarrierTransport.clock l n))
      (p.updateBlock s (StateReindex.context cycleAssoc.symm c)
        (StateReindex.state cycleAssoc.symm u)
        (StateReindex.block cycleAssoc.symm b) (StateReindex.blockCoefficients cycleAssoc.symm G)
        (StateReindex.blockCoefficients cycleAssoc.symm A) N)
      (p.gaussianBlock (StateReindex.context cycleAssoc.symm c)
        (StateReindex.state cycleAssoc.symm u)
        (StateReindex.block cycleAssoc.symm b) (StateReindex.blockCoefficients cycleAssoc.symm G)
        (StateReindex.blockCoefficients cycleAssoc.symm A) N).velocity 0 := by
  have h j n (x : CycleSlow × Plane) (hx : x ∈ SelectedCarrierTransport.parameterDomain ×ˢ univ)
      hn :=
    copy_zero_germs_of_factorization l K slowCarrier hK hfactor c u b G A hs j
      (UniformBlockBounds.nativeStrip s)
      (SelectedParticularStageControls.canonicalParameters (l.2, l.1)).directions n
      (z := ((x.1, 0), x.2)) hx.1 hn
  dsimp only
  exact LabelSupportPreservation.assembledBlock_inputSupport _ _ _ _
    (fun j _ n x hx hn ↦ (h j n x hx hn).1.self_of_nhds)
    (fun j _ n x hx hn ↦ (h j n x hx hn).2.1.self_of_nhds)
    (fun j _ n x hx hn ↦ (h j n x hx hn).2.2.self_of_nhds)

/-- The particular update and its Gaussian error are supported in any closed incoming
carrier `K` that factors through slow coordinates. -/
private theorem particular_inputSupport_of_factorization (s : StripData Point) (N : ℕ) :
    let p := SelectedParticularStageControls.canonicalParameters (l.2, l.1)
    HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain K
      (StateReindex.block cycleAssoc
        (p.updateBlock (ParticularWaveBounds.reindexStrip cycleAssoc.symm s)
          (StateReindex.context cycleAssoc.symm c) (StateReindex.state cycleAssoc.symm u)
          (StateReindex.block cycleAssoc.symm b) (StateReindex.blockCoefficients cycleAssoc.symm G)
          (StateReindex.blockCoefficients cycleAssoc.symm A) N))
      (StateReindex.block cycleAssoc
        (p.gaussianBlock (StateReindex.context cycleAssoc.symm c)
          (StateReindex.state cycleAssoc.symm u)
          (StateReindex.block cycleAssoc.symm b) (StateReindex.blockCoefficients cycleAssoc.symm G)
          (StateReindex.blockCoefficients cycleAssoc.symm A) N)).velocity 0 := by
  have hass := associated_update_inputSupport l K slowCarrier hK hfactor c u b G A hs
    (ParticularWaveBounds.reindexStrip cycleAssoc.symm s) N
  have hout := inputSupport_reindex_on cycleAssoc hass
    (V := SelectedInitialization.geometry.domain) (T := K)
    (fun z hz ↦ ⟨hz, mem_univ _⟩)
    (fun n z hz hk ↦ (hfactor n (cycleAssoc z).1 hz (cycleAssoc z).2).mpr hk)
  refine ⟨hout.velocity, hout.pressure, hout.gaussian, ?_⟩
  intro n i j _ z _ _
  simp [HarmonicResidual.realCoefficients_apply]

end FactorizedCarrier

section ConcreteCarriers

variable {B N0 : ℕ}

/-- The slow core of the refined carrier: the active slow core cut down by the radial
window and the dyadic band `q ∈ [1/2, 2]`. -/
noncomputable def refinedSlowCore (l : Index B N0) (n : ℕ) : Set CycleSlow :=
  SelectedCarrierTransport.activeSlowCore l n ∩ {p |
    SelectedCoreSupport.radialRatio (SelectedCarrierTransport.associatedPoint p 0) ∈
      Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ∧
    SelectedCoreSupport.nativeQ l n (SelectedCarrierTransport.associatedPoint p 0) ∈
      Icc (1/2 : ℝ) 2}

/-- The refined carrier factors through `refinedSlowCore` in associated coordinates. -/
private theorem refined_carrier_factorization (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : Index B N0) (n : ℕ) (p : CycleSlow)
    (hp : p ∈ SelectedCarrierTransport.parameterDomain) (Y : Plane) :
    SelectedCarrierTransport.associatedPoint p Y ∈ SelectedCoreSupport.refinedCarrier l n ↔
      (p, Y) ∈ SelectedGaussianCoverage.sourceRegion (refinedSlowCore l n)
        (SelectedCarrierTransport.geometry l n) SelectedPrimary.slots.radius
        (SelectedCarrierTransport.referenceLength l) (SelectedCarrierTransport.clock l n) := by
  have hb : SelectedCarrierTransport.associatedPoint p Y ∈ SelectedInitialization.labelCarrier l n ↔
      (p, Y) ∈ SelectedCarrierTransport.canonicalSourceRegion l n :=
    SelectedCarrierTransport.labelCarrier_iff_canonicalSourceRegion hN l n hp Y
  rw [SelectedCoreSupport.mem_refinedCarrier_iff l n (show 0 < p.2.1 from hp.1), hb]
  have hr : SelectedCoreSupport.radialRatio (SelectedCarrierTransport.associatedPoint p Y) =
      SelectedCoreSupport.radialRatio (SelectedCarrierTransport.associatedPoint p 0) := rfl
  have hq : SelectedCoreSupport.nativeQ l n (SelectedCarrierTransport.associatedPoint p Y) =
      SelectedCoreSupport.nativeQ l n (SelectedCarrierTransport.associatedPoint p 0) := rfl
  rw [hr, hq]
  simp only [SelectedCarrierTransport.canonicalSourceRegion, SelectedGaussianCoverage.sourceRegion,
    refinedSlowCore, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]
  tauto

/-- The particular blocks of a cycle are supported in the label carriers when the
stored blocks are. -/
theorem cycle_particular_inputSupport (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (x : CycleState (Index B N0)) (c : Context Point)
    (hs : ∀ l, HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedInitialization.labelCarrier l) (x.coefficients.blocks l)
      (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l)) (l : Index B N0) :
    HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedInitialization.labelCarrier l)
      ((SelectedCycleParameters.fixedParameters B N0).particularBlock x.coefficients c x.state l)
      ((SelectedCycleParameters.fixedParameters B N0).particularGaussianBlock x.coefficients c
          x.state l).velocity 0 :=
  particular_inputSupport_of_factorization l (SelectedInitialization.labelCarrier l)
    (SelectedCarrierTransport.activeSlowCore l) (SelectedInitialization.labelCarrier_closed l)
    (fun n _p hp Y ↦ SelectedCarrierTransport.labelCarrier_iff_canonicalSourceRegion hN l n hp Y)
    c x.state (x.coefficients.blocks l) (x.coefficients.gaussian l)
    (x.coefficients.aliasCoefficients l)
    (hs l) SelectedInitialization.geometry.strip x.coefficients.residualBand

/-- The particular blocks of a cycle are supported in the refined carriers when the
stored blocks are. -/
theorem cycle_refined_particular_inputSupport (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (x : CycleState (Index B N0)) (c : Context Point)
    (hs : ∀ l, HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedCoreSupport.refinedCarrier l) (x.coefficients.blocks l)
      (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l)) (l : Index B N0) :
    HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedCoreSupport.refinedCarrier l)
      ((SelectedCycleParameters.fixedParameters B N0).particularBlock x.coefficients c x.state l)
      ((SelectedCycleParameters.fixedParameters B N0).particularGaussianBlock x.coefficients c
          x.state l).velocity 0 :=
  particular_inputSupport_of_factorization l (SelectedCoreSupport.refinedCarrier l)
    (refinedSlowCore l) (SelectedCoreSupport.refinedCarrier_closed l)
    (refined_carrier_factorization hN l)
    c x.state (x.coefficients.blocks l) (x.coefficients.gaussian l)
    (x.coefficients.aliasCoefficients l)
    (hs l) SelectedInitialization.geometry.strip x.coefficients.residualBand

/-- Off the refined carrier, the four common particular fields (amplitude, corrected
amplitude, pressure and Gaussian error) vanish on a neighborhood. The uncorrected amplitude
is used by the edge continuation. -/
theorem refined_particular_zero_germs (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : Index B N0) (c : Context Point) (u : State Point) (b : HarmonicBlock Point)
    (G A : HarmonicResidual.BlockCoefficients Point)
    (hs : HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedCoreSupport.refinedCarrier l) b G A)
    (j : ℤ) (s : StripData ((CycleSlow × ℝ) × Plane))
    (n : ℕ) {z : (CycleSlow × ℝ) × Plane}
    (hz : z.1.1 ∈ SelectedCarrierTransport.parameterDomain)
    (hn : SelectedCarrierTransport.associatedPoint z.1.1 z.2 ∉
      SelectedCoreSupport.refinedCarrier l n) :
    let p := SelectedParticularStageControls.canonicalParameters (l.2, l.1)
    let a := p.copyData (StateReindex.context cycleAssoc.symm c)
      (StateReindex.state cycleAssoc.symm u)
      (StateReindex.block cycleAssoc.symm b) (StateReindex.blockCoefficients cycleAssoc.symm G)
      (StateReindex.blockCoefficients cycleAssoc.symm A) j
    (a.common.amplitude n =ᶠ[𝓝 z] fun _ ↦ 0) ∧
    ((a.commonCorrected s p.directions).amplitude n =ᶠ[𝓝 z] fun _ ↦ 0) ∧
    (a.common.pressure n =ᶠ[𝓝 z] fun _ ↦ 0) ∧
    (a.globalGaussian p.directions n =ᶠ[𝓝 z] fun _ ↦ 0) := by
  have hns : (z.1.1, z.2) ∉ SelectedGaussianCoverage.sourceRegion (refinedSlowCore l n)
      (SelectedCarrierTransport.geometry l n) SelectedPrimary.slots.radius
      (SelectedCarrierTransport.referenceLength l) (SelectedCarrierTransport.clock l n) := by
    intro hh
    exact hn ((refined_carrier_factorization hN l n z.1.1 hz z.2).mpr hh)
  exact ⟨common_raw_zero_germ_of_factorization l (SelectedCoreSupport.refinedCarrier l)
      (refinedSlowCore l) (SelectedCoreSupport.refinedCarrier_closed l)
      (refined_carrier_factorization hN l) c u b G A hs j n hz hns,
    copy_zero_germs_of_factorization l (SelectedCoreSupport.refinedCarrier l)
      (refinedSlowCore l) (SelectedCoreSupport.refinedCarrier_closed l)
      (refined_carrier_factorization hN l) c u b G A hs j s
      (SelectedParticularStageControls.canonicalParameters (l.2, l.1)).directions n hz hns⟩

end ConcreteCarriers

section ComputedFamily

variable {B N0 : ℕ} {σ κ : ℝ}
    {P : Index B N0 → ℕ → Point → ℝ}
    {carrier : Index B N0 → ℕ → Set Point}
    (x : CycleState (Index B N0))
    (H : CycleAnalyticInvariant SelectedInitialization.geometry (SelectedPrimary.commonContext B)
      SelectedInitialization.tangentBlock P carrier σ x)
    (hσ : 1 / 5 ≤ σ)
    (hpart : ∀ i j,
      LabelSumBounds.UniformWaveClass SelectedInitialization.geometry.strip P (1 / 2 + σ)
      (fun l n z ↦ ((SelectedCycleParameters.fixedParameters B N0).particularBlock x.coefficients
        (SelectedPrimary.commonContext B) x.state l).velocity n i j z))
    (htangent : ∀ i j,
      LabelSumBounds.UniformWaveClass SelectedInitialization.geometry.strip P (1 / 2 + σ - κ)
      (fun l n z ↦ ((SelectedCycleParameters.fixedParameters B N0).signedTangent x.coefficients
        (SelectedPrimary.commonContext B) x.state l).velocity n i j z))
    (hcurl : ∀ i j,
      LabelSumBounds.UniformWaveClass SelectedInitialization.geometry.strip P (1 + σ - 2 * κ)
      (fun l n z ↦ ((SelectedCycleParameters.fixedParameters B N0).signedCurl x.coefficients
        (SelectedPrimary.commonContext B) x.state l).velocity n i j z))
    (hP0 : ∀ l n z, z ∈ SelectedInitialization.geometry.strip.domain → 0 ≤ P l n z)
    (hP1 : ∀ l n z, z ∈ SelectedInitialization.geometry.strip.domain → P l n z ≤ 1)

/-- The signed family of the cycle built from the current coefficients and the fixed
primary choice. -/
noncomputable def family :
    LabelSumBounds.SignedFamily SelectedInitialization.geometry.strip P
      (1 / 2) (17 / 25) (1 / 2 + σ - κ) (1 + σ - 2 * κ) :=
  (SelectedCycleParameters.fixedParameters B N0).signedFamily x.coefficients
    (SelectedPrimary.commonContext B) x.state SelectedInitialization.tangentBlock P hσ 1
    (fun _ ↦ PrimaryHarmonics.block_band _ _ _) H.bands H.carrier
      (SelectedCycleParameters.invariant_fixedParameters_signed_carrier H)
    H.wave H.difference hpart htangent hcurl hP0 hP1 H.angular

/-- Input support is monotone in the carrier. -/
theorem inputSupport_mono {U : Set Point} {K T : ℕ → Set Point}
    {b : HarmonicBlock Point} {G A : HarmonicResidual.BlockCoefficients Point}
    (hs : HarmonicSourceSupport.InputSupportOn U K b G A) (hKT : ∀ n, K n ⊆ T n) :
    HarmonicSourceSupport.InputSupportOn U T b G A := by
  have hm {c : HarmonicFields.Coefficients Point} {n : ℕ}
      (hc : HarmonicSourceSupport.NonzeroSupportedOn U (K n) c) :
      HarmonicSourceSupport.NonzeroSupportedOn U (T n) c := by
    intro j hj z hz hn
    exact hc j hj z hz (fun hk ↦ hn (hKT n hk))
  exact ⟨fun n i ↦ hm (hs.velocity n i), fun n ↦ hm (hs.pressure n),
    fun n i ↦ hm (hs.gaussian n i), fun n i ↦ hm (hs.aliasError n i)⟩

include H in
/-- Under the cycle invariant, the stored blocks have supported oscillations. -/
theorem supportedOscillations_blocks (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (hcarrier : ∀ l n, carrier l n ⊆ SelectedInitialization.labelCarrier l n) :
    LabelSumBounds.SupportedOscillations SelectedPrimary.slots label
      SelectedPrimaryCovariance.physicalWindow SelectedPrimaryCovariance.absoluteAuxiliary
      SelectedInitialization.geometry.strip.domain
      (fun l ↦ (x.coefficients.blocks l).oscillation) :=
  supported_of_inputSupport hN _ x.coefficients.gaussian x.coefficients.aliasCoefficients
    (fun l ↦ inputSupport_mono (H.inputSupport l) (hcarrier l)) H.zeroVelocity

variable (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (hcarrier : ∀ l n, carrier l n ⊆ SelectedInitialization.labelCarrier l n)
    (hpartSupport : ∀ l, HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedInitialization.labelCarrier l)
      ((SelectedCycleParameters.fixedParameters B N0).particularBlock x.coefficients
        (SelectedPrimary.commonContext B) x.state l)
      ((SelectedCycleParameters.fixedParameters B N0).particularGaussianBlock x.coefficients
        (SelectedPrimary.commonContext B) x.state l).velocity 0)

include hN hpartSupport in
/-- Supported particular blocks have supported oscillations. -/
theorem particular_supported_of_inputSupport :
    LabelSumBounds.SupportedOscillations SelectedPrimary.slots label
      SelectedPrimaryCovariance.physicalWindow SelectedPrimaryCovariance.absoluteAuxiliary
      SelectedInitialization.geometry.strip.domain
      (fun l ↦ ((SelectedCycleParameters.fixedParameters B N0).particularBlock x.coefficients
        (SelectedPrimary.commonContext B) x.state l).oscillation) :=
  supported_of_inputSupport hN _ _ (fun _ ↦ 0) hpartSupport
    (fun l ↦ (SelectedCycleParameters.fixedParameters B N0).particularBlock_zero
      x.coefficients (SelectedPrimary.commonContext B) x.state l)

/-- The geometric assembly of the cycle on the fixed slots and the current finite label set.
The particular support comes from transporting the incoming support through the particular
solve. -/
noncomputable def assembly :
    SignedMeanGain.Assembly (family x H hσ hpart htangent hcurl hP0 hP1) where
  width := CoordinateAlgebra.D SelectedPrimary.h
  exponent := SelectedPrimary.h
  vr := SelectedPrimary.radialVector
  vt := SelectedPrimary.temporalVector
  slots := SelectedPrimary.slots
  labels := x.coefficients.labels
  label := label
  injective _ := SelectedPrimaryCovariance.signedLabelOf_injective.injOn
  level _ l _ := l.1.val.property.1
  window := SelectedPrimaryCovariance.physicalWindow
  window_continuous := SelectedPrimaryCovariance.physicalWindow_continuousOn
  auxiliary := SelectedPrimaryCovariance.absoluteAuxiliary
  primary_support := by
    intro l n x hx θ i hn
    apply SelectedPrimaryCovariance.piece_support l n x hx θ
    apply subset_closure
    intro hz
    change (((SelectedInitialization.primaryPiece l).coefficients.withCutoff
      (SelectedInitialization.primaryPiece l).cutoff).amplitude n (x, θ)) = 0 at hz
    apply hn
    change (SelectedInitialization.tangentBlock l).oscillation n (x, θ) i = 0
    rw [SelectedInitialization.tangentBlock_represents]
    change ((HarmonicCalculus.vectorMode _ _ _ _ i).re) = 0
    simp only [HarmonicCalculus.vectorMode, HarmonicCalculus.mode, hz, Pi.zero_apply,
      zero_mul, Complex.zero_re]
  old_support := by
    have hs := (supportedOscillations_blocks x H hN hcarrier).add
      (particular_supported_of_inputSupport x hN
        (cycle_particular_inputSupport hN x (SelectedPrimary.commonContext B)
          (fun l ↦ inputSupport_mono (H.inputSupport l) (hcarrier l))))
    intro l n z hz θ i hn
    apply hs l n z hz θ i
    change (HarmonicWaveInteraction.addBlock (x.coefficients.blocks l)
      ((SelectedCycleParameters.fixedParameters B N0).particularBlock x.coefficients
        (SelectedPrimary.commonContext B) x.state l)).oscillation n (z, θ) i ≠ 0 at hn
    have hcar := (SelectedCycleParameters.fixedParameters B N0).particular_carrier
      x.coefficients (SelectedPrimary.commonContext B) x.state l
    rwa [LabelSumBounds.addBlock_oscillation _ _
      ⟨hcar.frequency, hcar.phase, hcar.angular⟩] at hn
  tangent_support := supported_of_inputSupport hN _ (fun _ ↦ 0) (fun _ ↦ 0)
    (fun l ↦ tangent_inputSupport l _ _) (fun l ↦ tangent_zeroMode l _ _)
  curl_support := supported_of_inputSupport hN _ (fun _ ↦ 0) (fun _ ↦ 0)
    (fun l ↦ curl_inputSupport l _ _) (fun l ↦ curl_zeroMode l _ _)

/-- The two additional support predicates consumed by mean composition
come from the same assembly and the same finite labels. -/
theorem assembly_supports :
    let a := assembly x H hσ hpart htangent hcurl hP0 hP1 hN hcarrier
    a.labels = x.coefficients.labels ∧
    LabelSumBounds.SupportedOscillations a.slots a.label a.window a.auxiliary
      SelectedInitialization.geometry.strip.domain
      (fun l ↦ (x.coefficients.blocks l).oscillation) ∧
    LabelSumBounds.SupportedOscillations a.slots a.label a.window a.auxiliary
      SelectedInitialization.geometry.strip.domain
      (fun l ↦ ((SelectedCycleParameters.fixedParameters B N0).particularBlock x.coefficients
        (SelectedPrimary.commonContext B) x.state l).oscillation) := by
  exact ⟨rfl, supportedOscillations_blocks x H hN hcarrier,
    particular_supported_of_inputSupport x hN
      (cycle_particular_inputSupport hN x (SelectedPrimary.commonContext B)
        (fun l ↦ inputSupport_mono (H.inputSupport l) (hcarrier l)))⟩

end ComputedFamily

end NavierStokes.SelectedCycleAssembly
