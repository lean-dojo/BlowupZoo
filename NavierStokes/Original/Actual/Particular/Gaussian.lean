/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Particular.Coherence.StageControls
import NavierStokes.Original.Iteration.Localization.GaussianCoverage

/-!
# The Gaussian error of the particular update

The particular solve of step (i) of Proposition 9.6 keeps the Gaussian cutoff of its source, and the
fast derivative falling on that cutoff produces an excluded Gaussian error (Section 7.4). The error
has every power of decay with edge factor `sqrt(ζ)`, uniformly in the original label and band. The
native estimates of the Volterra solves, transferred back to the original label and band in
`raw_jets`, are combined with the Gaussian decay `exp(-c (θ - 1/2)² L)` of the envelope on the
analytic patch, where `L ≥ ℓ S_n` is the transported clock length. The uncovered part of the source
vanishes, so it needs no estimate.

## Main definitions

* `transportedLength`, `gaussianLength`: the transported clock length and its lower cut.
* `theta`: the normalized clock variable of a native point.
* `gaussianRate`: the Gaussian decay rate of the prepared primary choice.

## Main results

* `envelope_gaussian`: the Gaussian decay of the envelope on the control patch.
* `globalGaussian_all_gains`: the Gaussian error has all gains with edge factor `sqrt(ζ)`.
* `gaussianBlock_all_gains`: the same bound for the finite harmonic block.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.4: the cutoff residual (7.40), with the factor `S∗^C e^{−cS∗}` and physical derivatives
  `O(q^N)` for every `N`.
-/

noncomputable section

namespace NavierStokes.SelectedParticularGaussian

open Set Function Filter WeightedClasses
open CorrectionState CorrectionStep CommonCoverSolve TorusInverse
open SelectedParticularStageControls CorrectionInitialization
open scoped ContDiff Topology


variable {B N0 : ℕ}

/-- The source strip of the angle strip over the slow strip. -/
noncomputable def nativeStrip : StripData Native :=
  CommonCoverClass.sourceStrip (SelectedParticularControl.angleStrip slowStrip)

/-- The band scale control of the native strip for Gaussian flatness, with power `h`. -/
private noncomputable def bandScales : GaussianTailFlat.BandScaleControl nativeStrip where
  power := SelectedPrimary.h
  epsilon_eq := fun _ ↦ rfl

/-- The fast coefficient of the common context is bounded on the native strip. -/
private theorem fast_bound : BandBound nativeStrip 0 (directions (B := B)).fastScale :=
  (CommonBaseContext.context_operator_bounds SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.upper B SelectedPrimary.standardRegion
    (CommonWindow.index_le_native SelectedPrimary.h)).fastCoefficient

/-! The clock bounds are imposed only on active pairs. -/

/-- The two-sided bound on the clock ratio of an active pair. -/
noncomputable def clockUpper : ℝ :=
  SelectedSignedGeometry.powerBound (CoordinateAlgebra.A SelectedPrimary.h + 1 / 2)

/-- The clock bound is positive. -/
private theorem clockUpper_pos : 0 < clockUpper :=
  zero_lt_one.trans_le (SelectedSignedGeometry.powerBound_one _)

/-- For an active pair, the clock lies between `1 / clockUpper` and `clockUpper`. -/
private theorem clock_bounds {l : Label B N0} {n : ℕ} (ha : Active l n) :
    1 / clockUpper ≤ SelectedCarrierTransportBase.clock (supportLabel l) n ∧
      SelectedCarrierTransportBase.clock (supportLabel l) n ≤ clockUpper := by
  have hd := CommonWindow.distance ha.2
  exact ⟨SelectedSignedGeometry.dyadic_ratioPower_lower hd.1 hd.2 _,
    SelectedSignedGeometry.dyadic_ratioPower_le hd.1 hd.2 _⟩

/-- The clock length of a label transported to band `n`: its reference length divided by the
clock. -/
noncomputable def transportedLength (l : Label B N0) (n : ℕ) : ℝ :=
  SelectedCarrierTransportBase.referenceLength (supportLabel l) /
    SelectedCarrierTransportBase.clock (supportLabel l) n

/-- The transported length is positive. -/
private theorem transportedLength_pos (l : Label B N0) (n : ℕ) : 0 < transportedLength l n :=
  div_pos (SelectedCarrierTransportBase.referenceLength_pos (supportLabel l))
    (SelectedCarrierTransportBase.clock_pos (supportLabel l) n)

/-- The lower bound for the transported length per unit slow scale. -/
noncomputable def lengthLower : ℝ := SelectedInitialExcluded.gaussianLengthLower / clockUpper

/-- The length lower bound is positive. -/
private theorem lengthLower_pos : 0 < lengthLower :=
  div_pos SelectedInitialExcluded.gaussianLengthLower_pos clockUpper_pos

/-- For an active pair, the transported length is at least `lengthLower · S_n`. -/
private theorem transportedLength_lower {l : Label B N0} {n : ℕ} (ha : Active l n) :
    lengthLower * ChartScales.S n ≤ transportedLength l n := by
  have href : SelectedInitialExcluded.gaussianLengthLower * ChartScales.S n ≤
      SelectedCarrierTransportBase.referenceLength (supportLabel l) := by
    simpa only [SelectedCarrierTransportBase.referenceLength, supportLabel,
      SelectedPrimary.length_sign] using SelectedInitialExcluded.gaussianLength_near l n ha
  calc
    _ = (SelectedInitialExcluded.gaussianLengthLower * ChartScales.S n) / clockUpper := by cas
    _ ≤ SelectedCarrierTransportBase.referenceLength (supportLabel l) / clockUpper :=
      div_le_div_of_nonneg_right href clockUpper_pos.le
    _ ≤ transportedLength l n :=
      div_le_div_of_nonneg_left
        (SelectedCarrierTransportBase.referenceLength_pos (supportLabel l)).le
        (SelectedCarrierTransportBase.clock_pos (supportLabel l) n) (clock_bounds ha).2

/-- The clock length used for the Gaussian estimate: the transported length raised to at least
`lengthLower · S_n`. It equals the transported length on active pairs, where the analytic patch is
used, and only makes the bookkeeping total elsewhere. -/
noncomputable def gaussianLength (l : Label B N0) (n : ℕ) : ℝ :=
  max (transportedLength l n) (lengthLower * ChartScales.S n)

/-- On active pairs the Gaussian length is the transported length. -/
private theorem gaussianLength_eq {l : Label B N0} {n : ℕ} (ha : Active l n) :
    gaussianLength l n = transportedLength l n := max_eq_left (transportedLength_lower ha)

/-- The normalized clock variable of a native point in copy `k`. -/
noncomputable def theta (l : Label B N0) (n : ℕ) (k : Frequency) (z : Native) : ℝ :=
  ((SelectedCarrierTransportBase.geometry (supportLabel l) n).coordinates k z.2).2 /
    transportedLength l n

/-- The Gaussian decay rate of the prepared primary choice, divided by the clock bound. -/
noncomputable def gaussianRate (B N0 : ℕ) : ℝ :=
  SelectedGaussianCoverage.gaussianRate (SelectedPrimary.choice B N0).prepared.M⁻¹
    (SelectedPrimary.choice B N0).prepared.u / clockUpper

/-- The Gaussian decay rate is positive. -/
private theorem gaussianRate_pos (B N0 : ℕ) : 0 < gaussianRate B N0 :=
  div_pos (SelectedGaussianCoverage.prepared_gaussian_rate_pos SelectedPrimary.certificate
    SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared) clockUpper_pos

/-! Envelope and cutoff values on the analytic patch. -/

/-- On the control patch, the native envelope is at most `exp(-c (θ - 1/2)² L)`. -/
private theorem envelope_gaussian (l : Label B N0) (n : ℕ) (k : Frequency) {z : Native}
    (hz : z ∈ controlPatch l n k) :
    nativeEnvelope l n z ≤ Real.exp (-gaussianRate B N0 * (theta l n k z - 1 / 2) ^ 2 *
      gaussianLength l n) := by
  let e : ℕ → ActivePair B N0 := fun _ ↦ ⟨(l,n),hz.1⟩
  have hp : z ∈ selectedPatch e () 0 k := selected_controlPatch e () 0 k ▸ hz
  have hw : nativeEnvelope l n z = selectedPulseEnvelope e () 0
      ((selectedGeometry e () 0).coordinates k z.2).2 :=
    (selected_envelope_eq e 0 (z.1.1,z.2)).symm.trans (selectedWeight_eq e () 0 k hp)
  rw [hw, gaussianLength_eq hz.1]
  have hl : ∀ u q, (SelectedPrimary.choice B N0).prepared.M⁻¹ ≤
      (selectedConstruction e).lam (u,q) := fun _ _ ↦
    SelectedGaussianCoverage.prepared_lambda_lower SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared
      SelectedPrimary.slots.radius_pos l.1 l.2
  have hb := SelectedGaussianCoverage.envelope_uniform_bound
    (selectedConstruction e) (selectedClock e)
   
    (SelectedPrimary.choice B N0).prepared.u_pos hl (selectedConstruction_u e) () 0
    (show ((selectedGeometry e () 0).coordinates k z.2).2 ∈
      Icc 0 (ScaledParticularControl.length (selectedConstruction e) (selectedClock e) () 0)
      from ⟨hz.2.1.2.2.1.le, hz.2.1.2.2.2.le⟩)
  have hr : SelectedGaussianCoverage.gaussianRate (SelectedPrimary.choice B N0).prepared.M⁻¹
      (SelectedPrimary.choice B N0).prepared.u * (selectedClock e).lower = gaussianRate B N0 := by
    change _ * (1 / clockUpper) = _ / clockUpper
    ring
  have ht : SelectedGaussianCoverage.theta (selectedConstruction e) (selectedClock e) () 0
      ((selectedGeometry e () 0).coordinates k z.2).2 = theta l n k z := by
    rw [SelectedGaussianCoverage.theta_eq]
    rfl
  have hlen : ScaledParticularControl.length (selectedConstruction e) (selectedClock e) () 0 =
      transportedLength l n := rfl
  simp only [hr, ht, hlen] at hb
  exact hb

/-- Where the normalized clock variable is within `1/5` of `1/2`, the cutoff is identically one near
the point. -/
private theorem cutoff_central (x : CycleState (Label B N0)) (l : Label B N0) (j : ℤ)
    (n : ℕ) (k : Frequency) {z : Native} (hz : z ∈ controlPatch l n k)
    (hm : |theta l n k z - 1 / 2| < 1 / 5) :
    (data x l j).cutoff n k =ᶠ[𝓝 z] fun _ ↦ 1 := by
  rw [data_scalar_eq x l j]
  have hrect : (SelectedCarrierTransportBase.geometry (supportLabel l) n).coordinates k z.2 ∈
      WaveEnvelopeTransport.rectangle SelectedPrimary.slots.radius (transportedLength l n) :=
    ⟨hz.2.2,hz.2.1.2.2.1.le,hz.2.1.2.2.2.le⟩
  exact (SelectedGaussianCoverage.nativeCutoff_central_germ SelectedPrimary.slots.radius_pos
    (SelectedCarrierTransportBase.referenceLength_pos (supportLabel l))
    (SelectedCarrierTransportBase.clock_pos (supportLabel l) n) hrect hm).comp_tendsto
      (((SelectedCarrierTransportBase.geometry (supportLabel l) n).coordinates_contDiff
        k).continuous.comp continuous_snd).continuousAt

/-! The uncovered source is zero; it is not estimated without its edge weight. -/

/-- On the carrier cells but outside the control patch, either the cutoff or the amplitude vanishes
near the point, and the source does too. -/
private theorem outside_alternative (x : CycleState (Label B N0)) (hs : InputSupport x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : Label B N0) (j : ℤ) (n : ℕ) (k : Frequency) {z : Native}
    (hz : z ∈ nativeStrip.domain) (hk : z ∈ (carrierCells l).carrier n k)
    (hn : z ∉ controlPatch l n k) :
    (((data x l j).cutoff n k =ᶠ[𝓝 z] fun _ ↦ 0) ∧
      ((data x l j).source n =ᶠ[𝓝 z] fun _ ↦ 0)) ∨
    (((data x l j).amplitude n k =ᶠ[𝓝 z] fun _ ↦ 0) ∧
      ((data x l j).source n =ᶠ[𝓝 z] fun _ ↦ 0)) := by
  have hnot : (z.1.1,z.2) ∉ SelectedCarrierTransportBase.canonicalSourceRegion (supportLabel l) n :=
    fun hreg ↦ hn (sourceRegion_mem_controlPatch hN l n k hz hk hreg)
  have hf := currentSource_zero_germ x hs hN l j n (native_parameter_domain hz) hnot
  rcases data_control_alternative x hs hN l j n k hz hk with hc | hcut | ⟨ha,_,hf'⟩
  · exact (hn hc).elim
  · exact Or.inl ⟨hcut,hf⟩
  · exact Or.inr ⟨ha,hf'⟩

/-- The source has all gains on the complement of the carrier cells; there it vanishes. -/
private theorem source_complement (x : CycleState (Label B N0)) (hs : InputSupport x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℤ) (β : ℝ) :
    LocalizedGaussianBounds.UniformComplementJets nativeStrip
      (fun _ _ z ↦ Real.sqrt (nativeStrip.zeta z)) β
      (fun l ↦ (carrierCells l).carrier) (fun l ↦ (data x l j).source) := by
  apply LocalizedGaussianBounds.UniformComplementJets.of_zero_germs
  intro l n z hz hn
  apply currentSource_zero_germ x hs hN l j n (native_parameter_domain hz)
  intro hreg
  obtain ⟨k,hk⟩ := mem_iUnion.mp hreg.2
  exact hn k (SelectedGaussianCoverage.sourceCell_subset_outer SelectedPrimary.slots.radius_pos
    (SelectedCarrierTransportBase.referenceLength_pos (supportLabel l))
    (SelectedCarrierTransportBase.clock_pos (supportLabel l) n) hk)

/-- The Gaussian error of the particular update has every power of decay with edge factor `sqrt(ζ)`,
with constants chosen before the original label and band. The hypotheses concern the incoming source
and its support, never the solved error. -/
theorem globalGaussian_all_gains (x : CycleState (Label B N0))
    (hfrequency : ∀ l n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier SelectedPrimary.h n)
    (hs : InputSupport x) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    {α : ℝ} (j : ℤ) (hj : j ≠ 0)
    (H : LabelSumBounds.UniformWaveClass nativeStrip nativeEnvelope α (currentSource x j))
    (β : ℝ) :
    LabelSumBounds.UniformClass nativeStrip (fun _ _ z ↦ Real.sqrt (nativeStrip.zeta z)) β
      (fun l ↦ (data x l j).globalGaussian (directions (B := B))) := by
  apply SelectedGaussianCoverage.uniform_globalGaussian_weighted_from_supported_native
    (fun l ↦ data x l j) carrierCells (data_cutoff_support x · j)
    (directions (B := B)) controlPatch
    (fun l n z _ ↦ envelope_nonneg l n (z.1.1,z.2))
    (cutoff_jets x j) fast_bound (raw_jets x hfrequency j hj H).1
    (uniform_to_local H controlPatch) bandScales theta gaussianLength
    (fun l n ↦ (transportedLength_pos l n).trans_le (le_max_left _ _))
    lengthLower lengthLower_pos (fun _ _ ↦ le_max_right _ _) (gaussianRate_pos B N0)
    (fun l n k z _ hz ↦ envelope_gaussian l n k hz)
    (fun l n k z _ hz hm ↦ Or.inl (cutoff_central x l j n k hz hm))
    (fun l n k z hz hk hn ↦ outside_alternative x hs hN l j n k hz hk hn)
    β (source_complement x hs hN j β)

/-- The finite harmonic Gaussian block has the same weighted all-power bound. The modal sum changes
the constant but not its uniformity in the original label and band. -/
theorem gaussianBlock_all_gains (x : CycleState (Label B N0))
    (hfrequency : ∀ l n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier SelectedPrimary.h n)
    (hs : InputSupport x) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    {α : ℝ} (N : ℕ)
    (H : ∀ j ∈ ParticularWaveAssembly.modes N,
      LabelSumBounds.UniformWaveClass nativeStrip nativeEnvelope α (currentSource x j))
    (β : ℝ) (i : Fin 3) (m : ℤ) :
    LabelSumBounds.UniformClass associatedStrip (fun _ _ z ↦ Real.sqrt (associatedStrip.zeta z)) β
      (fun l n z ↦ ((parameters x l).gaussianBlock (assembly x l).context (assembly x l).state
        (assembly x l).carrierBlock (assembly x l).gaussianInput (assembly x l).aliasInput
        N).velocity n i m z) := by
  have hh := UniformBlockBounds.native_assembledBlock_original_uniform
    (s := associatedStrip)
    (w := fun (_ : Label B N0) (_ : ℕ) z ↦ Real.sqrt (nativeStrip.zeta z))
    (α := β) (γ := β) N
    (fun l ↦ (assembly x l).carrierBlock.frequency)
    (fun l ↦ (assembly x l).carrierBlock.phase)
    (fun l ↦ (assembly x l).carrierBlock.angularFrequency)
    (v := fun l j ↦ (data x l j).globalGaussian (directions (B := B)))
    (p := fun _ _ _ _ ↦ (0 : ℂ))
    (fun _ _ _ _ ↦ Real.sqrt_nonneg _)
    (fun j hj ↦ globalGaussian_all_gains x hfrequency hs hN j
      ((ParticularWaveAssembly.mem_modes N j).mp hj).1 (H j hj) β)
    (fun _ _ ↦ LabelSumBounds.UniformClass.zero (fun _ _ _ _ ↦ Real.sqrt_nonneg _))
  exact hh.1 i m

end NavierStokes.SelectedParticularGaussian
