/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Actual
import NavierStokes.Robustness.PhysicalOscillation
import Questions.NavierStokes

/-!
# The residual of every stage oscillates in the angle

## Motivation

Questions `force` (Hou's second question) and `truncation` (Hou's fourth question): where does
the blowup need the force, and what is left of the force when the construction is cut off after
finitely many steps? If the correction iteration is stopped after `J` cycles, the field of
stage `J` solves the equations up to a residual, and this residual is the force that the field
needs. This module asks: can that force be axisymmetric, or vanish, in the late bands? It
cannot. In every large band the radial component of the residual differs between two angles
by at least a Gaussian in the band number, with one constant for all stages. The thought
experiments of the site are `truncate-cycles` (keep `N` correction cycles) and `no-force`.

## The idea

Every wave is switched on and off by a cutoff in its own time. Where the cutoff switches, the
wave no longer solves its equation, and the error, the derivative of the cutoff times the uncut
wave, is kept in the residual. It oscillates in the angle with the frequency of the wave, and
at stage zero it is bounded below by a Gaussian in the band number, because the uncut wave is.
The part of the residual that comes from the base flow does not depend on the angle and cancels
in the difference between two angles. Besides the stored error, the residual of a stage
contains, on the carrier of a wave, a block that the correction cycles make smaller, and each
cycle adds the cutoff errors of its own waves to the stored error. The block and the added
errors are smaller than the error of stage zero by a positive power of the small parameter of
the band, provided that one keeps the envelope of the wave in the bounds. The library drops the
envelope and bounds these terms by powers of the band scale, which is of no use against a main
term that is smaller than every such power. So this module proves the bounds again with the
envelope kept. At suitable points of every large band the main term then wins at every stage,
with the constant of stage zero.

This module bounds from below the oscillation in the angle of the residual of the field of
every stage `J` of the correction iteration: the partial sum of the stages `0, …, J`, without
the cutoffs of the stage sum. Stage zero is the base flow with the primary waves and the initial
mean corrections. One constant `C` serves all stages. Of the two constants only the band
threshold may depend on the stage. The bound is proved on the lifted chart and at space-time
points.
`ResidualOscillation` supplies the decomposition of the chart residual, the Gaussian cutoff
error of stage zero from below and the comparison of scales at good points;
`PhysicalOscillation` supplies good points that are graph points of space-time points.

For a cycle state with the invariant whose base error does not depend on the angle, at a chart
point of the strip in the carrier of an active label, the difference of the chart residual at two
angles is the difference of the residual block of that label plus the difference of its Gaussian
cutoff error (`ResidualOscillation.fullResidual_sub_label`).
A correction cycle adds to the Gaussian coefficients of a label the Gaussian parts of its
particular solve and of its signed waves, each of the form `(1 - ψ) f + ψ' t` of (7.40), with
`f = 0` for the signed waves. They stay in the Gaussian coefficients of every later stage
(`CycleParameters.nextCoefficients`). The library records these two parts in the classes of
every order with the edge weight `√ζ` alone: it trades the envelope of the label for powers of
the band scale. That bound is of no use here, because the main term is only known to be at
least `exp (-C n²)`, and it lies below every power of the band scale.

The new estimate keeps the envelope. For a cycle that starts from a state of accuracy `σ`, both
Gaussian parts lie in a wave class with the envelope of the label: of order `1/2 + σ` for the
particular solve (`particularGaussian_wave`), and of order `α - 1/2` for the signed waves when
the mean residuals are of order `α` (`signed_gaussianBlock_wave_of_state`); with
`α = 1 + σ - κ` after the particular solve this is `1/2 + σ - κ`, a combination that is made
only inside the proof of `gaussianIncrement_wave`. The proofs use the library's own local bounds
for the amplitudes of the two solves and stop before its step that trades the envelope
(`uniform_globalGaussian_wave`). So the Gaussian coefficient of stage `J` is that of stage zero
plus an increment bounded by `C_J εₙ^(3/5) growthᵏ √ζ P_l`, with the same envelope
(`gaussianIncrement_wave`). The residual block of stage `J` has a bound of the same form
(`ResidualOscillation.exists_source_majorant`). At a good point the Gaussian coefficient of
stage zero is at least a multiple of `εₙ^(1/2) P / n²` with `P` the envelope. At good points of
large bands (how large depends on `J`) the two upper bounds are below this lower bound, and the
lower bound of stage zero holds at stage `J` with the same constant.

## Main results

The results are for the construction with a budget `B` and a threshold `N0` above the geometric
threshold; the selected construction is one case.

* **definition** `NavierStokes.StageOscillation.stage`: `stage B N0 J` is the cycle state of
  stage `J`.
* **definition** `NavierStokes.StageOscillation.gaussianIncrement`: `gaussianIncrement B N0 J l`
  are the Gaussian coefficients that the cycles before stage `J` add.
* **definition** `NavierStokes.StageOscillation.velocity`,
  `NavierStokes.StageOscillation.pressure`: `velocity B N0 hN J`, `pressure B N0 hN J` are the
  field of stage `J`.
* **general lemma** `NavierStokes.StageOscillation.uniform_globalGaussian_wave`: the global Gaussian
  error of a family of copy data lies in the uniform wave class of its amplitudes and sources, with
  their envelope.
* **family** `NavierStokes.StageOscillation.particularGaussian_wave`,
  `NavierStokes.StageOscillation.signed_gaussianBlock_wave_of_state`: the Gaussian parts of the
  particular solve (cycle state with the invariant) and of the signed waves (state with primitive
  data that the pressure reconstruction fixes, mean residuals of order `α`), with the envelope of
  the label.
* **construction** `NavierStokes.StageOscillation.gaussianIncrement_wave`: at every stage the
  Gaussian increment lies in the uniform wave class of order `1/2 + 1/10` with the envelope of
  the label (above the geometric threshold; the constants depend on the stage). This is an
  upper bound.
* **construction** `NavierStokes.StageOscillation.exists_stage_oscillation_ge`: at every stage,
  twice the modulus of the Gaussian coefficient of stage zero, minus an error of order
  `εₙ^(3/5)` with the envelope, is at most the difference of the chart residual at two suitable
  angles.
* **construction** `NavierStokes.StageOscillation.exists_stage_goodPoint_oscillation_ge`,
  `NavierStokes.StageOscillation.exists_chart_oscillation_ge`: the lower bound `exp (-C n²)` for
  the difference of the radial component of the chart residual of every stage at two angles,
  at good points, hence at a chart point of every large band, on the lifted chart; the constant
  is `ResidualOscillation.boundConstant B N0 M`, whatever the stage
  (`ResidualOscillation.exists_goodPoint_oscillation_ge_of_majorant`).
* **construction** `NavierStokes.StageOscillation.stateRealization_stage`,
  `NavierStokes.StageOscillation.fullResidual_graph`,
  `NavierStokes.StageOscillation.fullResidual_point`: the chart identity for the field of stage
  `J`.
* **construction** `NavierStokes.StageOscillation.exists_physical_oscillation_ge`,
  `NavierStokes.StageOscillation.selected_physical_oscillation_ge`: above the geometric
  threshold there is `C ≥ 1` such that for every stage `J` there is `N` such that for every band
  `n ≥ N` there are `t < 1`, `r > 0` and angles `θ ≠ θ'` with
  `exp (-C n²) ≤ Q_n^(2A + 1/2) (R_J(t, r, θ, 0) · e_r(θ) - R_J(t, r, θ', 0) · e_r(θ'))`, where
  `R_J` is the Navier–Stokes residual of the field of stage `J`, at viscosity one, `Q_n = 2^(-n)`
  and `2A + 1/2 = 3/2 + 2h`. The second theorem is the first at the selected budget and
  threshold.
* **construction** `NavierStokes.StageOscillation.exists_physical_oscillation_near`: the same
  with the slow time `(1 - t) / Q_n` of the point within `μ` of a prescribed `T₀ ∈ (1/2, 2)`,
  for every `μ > 0`, with one constant `C` for all stages, all `T₀` and all `μ`.
  `exists_physical_oscillation_ge` is the case `T₀ = 1`.

## Relations

* Uses, from this folder: the decomposition
  `NavierStokes.ResidualOscillation.fullResidual_sub_label` of the chart residual, the bound
  `NavierStokes.ResidualOscillation.exists_source_majorant` for the residual block, the
  comparison of scales at good points
  `NavierStokes.ResidualOscillation.exists_goodPoint_oscillation_ge_of_majorant`, and the good
  points `NavierStokes.PhysicalOscillation.exists_goodPoint_graph_near` over space-time points.
  Behind them are `NavierStokes.GaussianError.norm_nativeGaussian_zero_ge` and
  `NavierStokes.SeedLowerBound.radialPrimary_ge_envelope`. From the default library: the
  invariant of the cycle states and the local bounds named under Implementation notes.
* Inside the module: `selected_physical_oscillation_ge` is `exists_physical_oscillation_ge` at
  the selected budget and threshold. `exists_physical_oscillation_ge` is
  `exists_physical_oscillation_near` at the slow time `T₀ = 1`.
  `exists_physical_oscillation_near` follows from `exists_point_oscillation_ge_of_goodPoint`,
  which follows from `exists_stage_goodPoint_oscillation_ge` and `fullResidual_point`.
  `exists_chart_oscillation_ge` also follows from `exists_stage_goodPoint_oscillation_ge`, which
  follows from `exists_stage_oscillation_ge`. That theorem combines `gaussianIncrement_wave`
  (through `exists_increment_majorant`) with the bound for the residual block.
  `gaussianIncrement_wave` follows from `particularGaussian_wave` and
  `signed_gaussianBlock_wave_of_state`.
* Used later: `NavierStokes.StageWindow.exists_schedule_force_lower` and
  `NavierStokesR3.exists_gapped_flow_force_not_gevrey` turn `exists_physical_oscillation_ge`
  into a lower bound for the force of a flow whose schedule waits between stages.
  `NavierStokes.GappedFlow.exists_oscillation_of_gaps` uses
  `exists_physical_oscillation_near` for schedules with a ratio `γ > 2` above stage thresholds, and
  `NavierStokes.TruncatedFlow.exists_oscillates_of_band` uses `exists_physical_oscillation_ge`
  for the stage sum cut after `J` correction cycles.
  `NavierStokes.ForceCurl.exists_remainder_curl_le` uses `gaussianIncrement_wave`.

## What stays open

* All results are about the fields of the finite stages, at viscosity one. Nothing is proved
  here about a summed field or about a force. The summed field is the field of stage `J` only
  where every cutoff of the stage sum is zero or one; `NavierStokes.StageWindow` builds a
  schedule of cutoff scales for which this happens on whole bands.
* The band from which the bound holds may depend on the stage and is not computed. Nothing
  bounds it in terms of the stage. The constant `C` is not computed either.
* The lower bound `exp (-C n²)` is for the radial component only. Good points are shown to exist
  only on the plane `z = 0`: in large bands one near each prescribed slow time, with one radius
  and one pair of angles; elsewhere the bound holds only if the graph point is a good point.
* The order `1/2 + 1/10` of the increment is a convenient common value. The proof gives order
  `1/2 + σ_j - κ` for the cycle that starts at stage `j`, with `σ_j = 1/5 + j/10`.

## Implementation notes

Stage zero is the case `J = 0`: `stage B N0 0` is the initial cycle state, and
`velocity B N0 hN 0`, `pressure B N0 hN 0` are the first uncut partial sums.

This file may not change the default library. It uses these lemmas of that library: `fast_bound`
and `outside_alternative` of `NavierStokes.Actual.Particular.Gaussian`,
`localGaussian_wave_jets` and `localGaussian_zero_outside_phaseCell` of
`NavierStokes.Actual.Signed.Native.Gaussian.Basic`, and `stateRealization` of
`NavierStokes.Actual.Cycle.ResidualBounds`. Seven theorems follow library proofs:
`uniform_globalGaussian_wave`, `particular_globalGaussian_wave`,
`particular_gaussianBlock_associated_wave`, `particularGaussian_wave`,
`signed_globalGaussian_wave`, `signed_gaussianBlock_wave` and
`signed_gaussianBlock_wave_of_state` follow the proofs of
`SelectedGaussianCoverage.uniform_globalGaussian_weighted_from_supported_native`,
`SelectedParticularGaussian.globalGaussian_all_gains`, `gaussianBlock_all_gains`, the private
`SelectedParticularCycleData.gaussian_bounds`, `SelectedSignedGaussian.globalGaussian_all_gains`
with the private `localGaussian_all_gains`, the private `gaussianBlock_jets`, and
`gaussianBlock_jets_of_state`, without the step
`SelectedGaussianCoverage.indexed_gaussian_weighted_all_gains` that trades the envelope. The
clean form is to state those lemmas of the library with the envelope and to derive the `√ζ`
versions from them.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.4: the cutoff residual (7.40); Proposition 9.3: the residual decomposition (9.3);
  Definition 9.4: the state at stage `j`, with `σ_j = 1/5 + j/10` in (9.8); Proposition 9.5: the
  state at stage zero; Proposition 9.6: the correction cycle.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)
open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.StageOscillation

open Set Function Filter WeightedClasses CorrectionState CorrectionStep CorrectionInitialization
open scoped Topology ContDiff BigOperators

/-! ## The global Gaussian error in the wave class -/

section General

open PeriodizedWaveBounds LocalizedWaveBounds HarmonicCalculus

variable {X I Label : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The global Gaussian error keeps the envelope.** For a family of copy data whose cutoffs
are supported in the cells and have jets in the unweighted local class of order zero on patches
`C` (bounded by powers of the growth factor), whose amplitudes and sources lie in the local wave
class of order `α` with an envelope `W ≥ 0` on these patches, and whose fast scale is bounded,
the global Gaussian errors lie in the uniform wave class of order `α` with the same envelope,
provided that near every point of a cell outside
its patch the source vanishes together with the cutoff or with the amplitude, and that the
source has the complement bounds of the same class. This is
`SelectedGaussianCoverage.uniform_globalGaussian_weighted_from_supported_native` without the step
that trades the envelope for powers of the band scale.

Why it matters: the main term of this module is smaller than every power of the band scale, so
an error can be compared with it only if its bound keeps the envelope.
Proof idea: the local cutoff errors lie in the local wave class with the envelope and vanish
outside the patches; the global class follows from the local one and the complement bounds. -/
theorem uniform_globalGaussian_wave
    (a : Label → CopyData X I) (K : Label → Cells X I)
    (hs : ∀ l n i, support ((a l).cutoff n i) ⊆ (K l).carrier n i)
    {s : StripData X} (d : LinearWaveBounds.GraphDirections X) (C : Label → ℕ → I → Set X)
    {W : Label → ℕ → X → ℝ} {α : ℝ}
    (hWnonneg : ∀ l n x, x ∈ s.domain → 0 ≤ W l n x)
    (hψ : UniformLocalJets s (fun _ _ _ ↦ 1) 0 C (fun l ↦ (a l).cutoff))
    (hfast : BandBound s 0 d.fastScale)
    (hu : UniformLocalJets s (fun l n x ↦ Real.sqrt (s.zeta x) * W l n x) α C
      (fun l ↦ (a l).amplitude))
    (hf : UniformLocalJets s (fun l n x ↦ Real.sqrt (s.zeta x) * W l n x) α C
      (fun l n _ ↦ (a l).source n))
    (houtside : ∀ l n i x, x ∈ s.domain → x ∈ (K l).carrier n i → x ∉ C l n i →
      (((a l).cutoff n i =ᶠ[𝓝 x] fun _ ↦ 0) ∧ ((a l).source n =ᶠ[𝓝 x] fun _ ↦ 0)) ∨
        (((a l).amplitude n i =ᶠ[𝓝 x] fun _ ↦ 0) ∧ ((a l).source n =ᶠ[𝓝 x] fun _ ↦ 0)))
    (hcomplement : LocalizedGaussianBounds.UniformComplementJets s
      (fun l n x ↦ Real.sqrt (s.zeta x) * W l n x) α (fun l ↦ (K l).carrier)
      (fun l ↦ (a l).source)) :
    LabelSumBounds.UniformWaveClass s W α (fun l ↦ (a l).globalGaussian d) := by
  have hw l n x hx := mul_nonneg (Real.sqrt_nonneg (s.zeta x)) (hWnonneg l n x hx)
  have he : LocalWave s (fun n (li : Label × I) ↦ C li.1 n li.2)
      (fun n li x ↦ W li.1 n x) α (fun n li ↦ (a li.1).localGaussian d n li.2) :=
    LocalizedGaussianBounds.indexedCutoffError_wave_class d
      (LocalClass.of_uniformLocalJets (fun _ _ _ _ ↦ zero_le_one) hψ) hfast
      (LocalClass.of_uniformLocalJets hw hu) (LocalClass.of_uniformLocalJets hw hf)
  have hlarge : LocalClass s (fun n (li : Label × I) ↦ (K li.1).carrier n li.2)
      (fun n li x ↦ Real.sqrt (s.zeta x) * W li.1 n x) α
      (fun n li ↦ (a li.1).localGaussian d n li.2) := by
    apply he.enlarge
    intro n li x hx hi
    by_cases hh : x ∈ C li.1 n li.2
    · exact Or.inl hh
    · exact Or.inr (LocalizedGaussianBounds.localGaussian_zero_of_inactive (a li.1) d
        (houtside li.1 n li.2 x hx hi hh))
  exact LocalizedGaussianBounds.uniform_globalGaussian_class_with_complement a K hs d
    hw hlarge.to_uniformLocalJets hcomplement

end General

/-! ## The particular solve -/

section Particular

open CommonCoverSolve TorusInverse SelectedParticularStageControls

variable {B N0 : ℕ}

open NavierStokes.SelectedParticularGaussian (fast_bound outside_alternative)

/-- The Gaussian error of the particular solve of harmonic `j ≠ 0`, in native coordinates, lies
in the uniform wave class of the order `α` of its source, with the native envelope. Premises:
blocks with the carrier frequency, the input support of the state, the geometric threshold, and
the source of harmonic `j` in the wave class of order `α` with the native envelope. The proof
follows `SelectedParticularGaussian.globalGaussian_all_gains` of the library. -/
theorem particular_globalGaussian_wave (x : CycleState (Label B N0))
    (hfrequency : ∀ l n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier SelectedPrimary.h n)
    (hs : InputSupport x) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    {α : ℝ} (j : ℤ) (hj : j ≠ 0)
    (H : LabelSumBounds.UniformWaveClass SelectedParticularGaussian.nativeStrip nativeEnvelope α
      (currentSource x j)) :
    LabelSumBounds.UniformWaveClass SelectedParticularGaussian.nativeStrip nativeEnvelope α
      (fun l ↦ (data x l j).globalGaussian (directions (B := B))) := by
  refine uniform_globalGaussian_wave (fun l ↦ data x l j) carrierCells
    (data_cutoff_support x · j) (directions (B := B)) controlPatch
    (fun l n z _ ↦ envelope_nonneg l n (z.1.1, z.2))
    (cutoff_jets x j) fast_bound (raw_jets x hfrequency j hj H).1
    (uniform_to_local H controlPatch)
    (fun l n k z hz hk hn ↦ outside_alternative x hs hN l j n k hz hk hn) ?_
  apply LocalizedGaussianBounds.UniformComplementJets.of_zero_germs
  intro l n z hz hn
  apply currentSource_zero_germ x hs hN l j n (native_parameter_domain hz)
  intro hreg
  obtain ⟨k, hk⟩ := mem_iUnion.mp hreg.2
  exact hn k (SelectedGaussianCoverage.sourceCell_subset_outer SelectedPrimary.slots.radius_pos
    (SelectedCarrierTransportBase.referenceLength_pos (supportLabel l))
    (SelectedCarrierTransportBase.clock_pos (supportLabel l) n) hk)

/-- The Gaussian part of the particular block, summed over the harmonics up to `N`, in
associated coordinates: its coefficients lie in the uniform wave class of the order `α` of the
sources, with the envelope of the label, under the premises of `particular_globalGaussian_wave`
for every harmonic. The proof follows `gaussianBlock_all_gains` of the library. -/
theorem particular_gaussianBlock_associated_wave (x : CycleState (Label B N0))
    (hfrequency : ∀ l n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier SelectedPrimary.h n)
    (hs : InputSupport x) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    {α : ℝ} (N : ℕ)
    (H : ∀ j ∈ ParticularWaveAssembly.modes N,
      LabelSumBounds.UniformWaveClass SelectedParticularGaussian.nativeStrip nativeEnvelope α
        (currentSource x j))
    (i : Fin 3) (m : ℤ) :
    LabelSumBounds.UniformWaveClass associatedStrip envelope α
      (fun l n z ↦ ((parameters x l).gaussianBlock (assembly x l).context (assembly x l).state
        (assembly x l).carrierBlock (assembly x l).gaussianInput (assembly x l).aliasInput
        N).velocity n i m z) := by
  have hw : ∀ (l : Label B N0) (n : ℕ) (z : Native),
      z ∈ (UniformBlockBounds.nativeStrip associatedStrip).domain →
      0 ≤ Real.sqrt (SelectedParticularGaussian.nativeStrip.zeta z) * nativeEnvelope l n z :=
    fun l n z _ ↦ mul_nonneg (Real.sqrt_nonneg _) (envelope_nonneg l n (z.1.1, z.2))
  have hh := UniformBlockBounds.native_assembledBlock_original_uniform
    (s := associatedStrip)
    (w := fun (l : Label B N0) (n : ℕ) z ↦
      Real.sqrt (SelectedParticularGaussian.nativeStrip.zeta z) * nativeEnvelope l n z)
    (α := α) (γ := α) N
    (fun l ↦ (assembly x l).carrierBlock.frequency)
    (fun l ↦ (assembly x l).carrierBlock.phase)
    (fun l ↦ (assembly x l).carrierBlock.angularFrequency)
    (v := fun l j ↦ (data x l j).globalGaussian (directions (B := B)))
    (p := fun _ _ _ _ ↦ (0 : ℂ))
    hw
    (fun j hj ↦ particular_globalGaussian_wave x hfrequency hs hN j
      ((ParticularWaveAssembly.mem_modes N j).mp hj).1 (H j hj))
    (fun _ _ ↦ LabelSumBounds.UniformClass.zero hw)
  exact hh.1 i m

end Particular

section ParticularCycle

variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)}

/-- **The Gaussian error of the particular solve keeps the envelope.** For a cycle state with
the invariant on the refined carriers (`SelectedParticularCycleData.Invariant`) at accuracy `σ`,
above the geometric threshold, the coefficients of the Gaussian
part of the particular block lie in the uniform wave class of order `1/2 + σ` with the envelope
of the label. The library records them in the classes of every order without the envelope.

Why it matters: this is one of the two parts that a correction cycle adds to the stored cutoff
error of a label.
Proof idea: `particular_gaussianBlock_associated_wave` in associated coordinates, moved back to
the coordinates of the strip. -/
theorem particularGaussian_wave (H : SelectedParticularCycleData.Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (i : Fin 3) (m : ℤ) :
    LabelSumBounds.UniformWaveClass SelectedInitialMean.strip SelectedInitialization.envelope
      (1 / 2 + σ)
      (fun l n z ↦ (SelectedParticularCycleData.gaussianBlock x l).velocity n i m z) := by
  have hg := particular_gaussianBlock_associated_wave _
    (fun l ↦ SelectedCycleParameters.current_frequency x (l.2, l.1) (H.carrier (l.2, l.1)))
    (SelectedParticularCycleData.native_inputSupport H) hN x.coefficients.residualBand
    (fun j hj ↦ SelectedParticularCycleData.native_source_class H j
      ((ParticularWaveAssembly.mem_modes _ _).mp hj).1) i m
  have hh := (MeanBoundsReindex.uniformClass_return (s := SelectedInitialMean.strip)
    (w := fun (l : SelectedParticularStageControls.Label B N0) n z ↦
      Real.sqrt (SelectedInitialMean.strip.zeta z) *
        SelectedParticularStageControls.meanEnvelope l n z) cycleAssoc hg).reindex
    (fun l : Index B N0 ↦ (l.2, l.1))
  apply hh.congr
  intro l n z _
  rw [SelectedParticularStageControls.parameters_eq_canonical _ _
    (SelectedCycleParameters.current_frequency x l (H.carrier l))]
  rfl

end ParticularCycle

/-! ## The signed stage -/

section Signed

open SelectedSignedStageControls

variable {B N0 : ℕ}

open NavierStokes.SelectedSignedGaussian (localGaussian_wave_jets
  localGaussian_zero_outside_phaseCell)

/-- The periodized Gaussian coefficient of the signed copy family lies in the uniform wave class
of order `σ + 1/2` with the full envelope, for a request with jets of order `σ`. -/
theorem signed_globalGaussian_wave {σ : ℝ} {request : ℕ → FullPoint → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) σ (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) :
    LabelSumBounds.UniformWaveClass fullStrip (envelope (B := B) (N0 := N0)) (σ + 1 / 2)
      (SelectedSignedGaussian.globalGaussian request) := by
  have hw : ∀ (l : SignedLabel B N0) n x, x ∈ fullStrip.domain →
      0 ≤ Real.sqrt (fullStrip.zeta x) * envelope l n x :=
    fun l n x _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (SelectedPrimaryBounds.fullEnvelope_nonneg (l.2, l.1) n x)
  have hlarge : LocalizedWaveBounds.LocalClass fullStrip
      (fun n (i : SignedLabel B N0 × Frequency) ↦ (cells i.1).carrier n i.2)
      (fun n i x ↦ Real.sqrt (fullStrip.zeta x) * envelope i.1 n x) (σ + 1 / 2)
      (fun n i ↦ SelectedSignedGaussian.localGaussian request i.1 n i.2) := by
    apply (localGaussian_wave_jets hR).enlarge
    intro n i x hx _
    by_cases hc : x ∈ phaseCell i.1 n i.2
    · exact Or.inl hc
    · exact Or.inr (localGaussian_zero_outside_phaseCell request i.1 n i.2 hx hc)
  have hf : LocalizedGaussianBounds.UniformComplementJets fullStrip
      (fun (l : SignedLabel B N0) n x ↦ Real.sqrt (fullStrip.zeta x) * envelope l n x)
      (σ + 1 / 2) (fun l : SignedLabel B N0 ↦ (cells l).carrier)
      (fun l ↦ (copies request l).source) :=
    LocalizedGaussianBounds.UniformComplementJets.of_zero_germs fullStrip _ _ _ _
      (fun _ _ _ _ _ ↦ Filter.Eventually.of_forall (fun _ ↦ rfl))
  exact LocalizedGaussianBounds.uniform_globalGaussian_class_with_complement
    (copies request) cells (fun l n k ↦ cutoff_support l n k) (directions B)
    hw hlarge.to_uniformLocalJets hf

/-- The coefficients of the signed Gaussian block lie in the uniform wave class of order
`σ + 1/2` with the mean envelope of the label, for a request with jets of order `σ`. -/
theorem signed_gaussianBlock_wave {σ : ℝ} {request : ℕ → FullPoint → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) σ (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) (i : Fin 3) (j : ℤ) :
    LabelSumBounds.UniformWaveClass SelectedPrimaryBounds.strip
      (fun l : SignedLabel B N0 ↦ SelectedPrimaryBounds.meanEnvelope (l.2, l.1)) (σ + 1 / 2)
      (fun l : SignedLabel B N0 ↦ fun n x ↦
        ((parameters l).gaussianBlock SelectedPrimaryBounds.strip request).velocity n i j x) := by
  have hg : LabelSumBounds.UniformClass
      (HarmonicWaveInteraction.productStrip SelectedPrimaryBounds.strip)
      (fun (l : SignedLabel B N0) (n : ℕ) (x : FullPoint) ↦
        Real.sqrt (SelectedPrimaryBounds.strip.zeta x.1) *
          SelectedPrimaryBounds.meanEnvelope (l.2, l.1) n x.1) (σ + 1 / 2)
      (SelectedSignedGaussian.globalGaussian request) := signed_globalGaussian_wave hR
  have hs := UniformBlockBounds.uniform_slice
    (s := SelectedPrimaryBounds.strip)
    (w := fun (l : SignedLabel B N0) (n : ℕ) (x : Point) ↦
      Real.sqrt (SelectedPrimaryBounds.strip.zeta x) *
        SelectedPrimaryBounds.meanEnvelope (l.2, l.1) n x) hg
  have hi := hs.map (ContinuousLinearMap.proj i)
  exact UniformBlockBounds.pair_uniform hi 1 j

/-- `signed_gaussianBlock_wave` for the request built from the mean residuals of a state: for a
geometry on the strip of the construction and a state with primitive data that the pressure
reconstruction fixes, if the angular and the axial mean residual have order `α`, the
coefficients of the signed Gaussian block lie in the uniform wave class of order `α - 1/2` with
the mean envelope of the label.

Why it matters: this is the other part that a correction cycle adds to the stored cutoff error
of a label. After the particular solve the mean residuals have order `α = 1 + σ - κ`.
Proof idea: the request built from the mean residuals has jets of order `α - 1`, and
`signed_gaussianBlock_wave` gains `1/2`. -/
theorem signed_gaussianBlock_wave_of_state (G : SignedMeanGain.Geometry)
    (hs : G.strip = SelectedPrimaryBounds.strip)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point) (α : ℝ)
    (H : MeanStateRegularity.PrimitiveData G.region G.patch.a G.patch.b c u)
    (hfixed : VariableGaugeMean.reconstructState G.gauge c u = u)
    (hθ : MeanClass G.strip α (u.thetaResidual c))
    (hz : MeanClass G.strip α (u.axialResidual c)) (i : Fin 3) (j : ℤ) :
    LabelSumBounds.UniformWaveClass SelectedPrimaryBounds.strip
      (fun l : SignedLabel B N0 ↦ SelectedPrimaryBounds.meanEnvelope (l.2, l.1)) (α - 1 + 1 / 2)
      (fun l : SignedLabel B N0 ↦ fun n x ↦
        ((parameters l).gaussianBlock SelectedPrimaryBounds.strip
          (LocalSignedRequest.fullRequest G.strip G.patch G.coord c u)).velocity n i j x) := by
  have hr := fullRequest_jets_from_residuals G c u α H hfixed hθ hz
    (phaseCell (B := B) (N0 := N0))
  have hr' : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) (α - 1) (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ LocalSignedRequest.fullRequest G.strip G.patch G.coord c u n x q) := by
    simp only [hs] at hr ⊢
    exact hr
  exact signed_gaussianBlock_wave hr' i j

end Signed

/-! ## The stages of the selected iteration -/

section Stages

open SelectedCycleResidualBounds (Invariant source modes mem_modes)
open SelectedInitialization (labelCarrier)
open ResidualOscillation

variable {B N0 : ℕ}

/-- The cycle state of stage `J` of the correction iteration with budget `B` and threshold
`N0`: stage zero is the initialized state, and each further stage applies one cycle with the
fixed cycle parameters. -/
abbrev stage (B N0 J : ℕ) : CycleState (Index B N0) :=
  SelectedCandidateConstruction.cycle B N0 J

/-- Above the geometric threshold every stage satisfies the invariant with the label carriers,
at accuracy `sigma J = 1/5 + J/10`. -/
theorem stage_invariant (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ) :
    Invariant (SelectedIterationLedger.sigma J) (stage B N0 J) :=
  SelectedCyclePreservation.broad_invariant (SelectedCyclePreservation.state_invariant B N0 hN J)

/-- Every stage has the active labels of stage zero. -/
theorem stage_labels (B N0 J : ℕ) :
    (stage B N0 J).coefficients.labels =
      (SelectedInitialization.initialCycleState B N0).coefficients.labels := by
  induction J with
  | zero => rfl
  | succ J ih => exact ih

/-- Every stage has the base error of stage zero. -/
theorem stage_base (B N0 J : ℕ) :
    (stage B N0 J).state.errors.base = SelectedInitialMean.baseError B := by
  induction J with
  | zero => exact (SelectedInitialization.initialState_error_components B N0).1
  | succ J ih =>
    exact ((SelectedCycleParameters.fixedParameters B N0).next_base_error _ _ _).trans ih

/-- On the strip the base error of every stage does not depend on the angle. -/
theorem stage_base_angle (B N0 J : ℕ) (n : ℕ) (p : Point)
    (hp : p ∈ SelectedInitialization.geometry.strip.domain) (θ : ℝ) (i : Fin 3) :
    (stage B N0 J).state.errors.base n (p, θ) i = (stage B N0 J).state.errors.base n (p, 0) i := by
  have h : (stage B N0 J).state.errors.base =
      (SelectedInitialization.initialCycleState B N0).state.errors.base :=
    (stage_base B N0 J).trans (stage_base B N0 0).symm
  rw [h]
  exact initial_base_angle B N0 n p hp θ i

/-- The block of a label has the frequency, the phase and the angular frequency of its primary
block at every stage. -/
theorem stage_carrier (B N0 J : ℕ) (l : Index B N0) :
    ((stage B N0 J).coefficients.blocks l).frequency =
        (SelectedInitialization.primaryBlock l).frequency ∧
      ((stage B N0 J).coefficients.blocks l).phase =
        (SelectedInitialization.primaryBlock l).phase ∧
      ((stage B N0 J).coefficients.blocks l).angularFrequency =
        (SelectedInitialization.primaryBlock l).angularFrequency := by
  induction J with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ J ih => exact ih

/-- The Gaussian coefficients that the cycles before stage `J` add to those of stage zero: zero
at stage zero, and each cycle adds the Gaussian parts of its particular solve and of its signed
waves. -/
def gaussianIncrement (B N0 : ℕ) :
    ℕ → Index B N0 → HarmonicResidual.BlockCoefficients Point
  | 0 => fun _ ↦ 0
  | J + 1 => fun l ↦ gaussianIncrement B N0 J l +
      ((SelectedCycleParameters.fixedParameters B N0).particularGaussianBlock
        (stage B N0 J).coefficients (SelectedPrimary.commonContext B)
        (stage B N0 J).state l).velocity +
      ((SelectedCycleParameters.fixedParameters B N0).signedGaussianBlock
        (stage B N0 J).coefficients (SelectedPrimary.commonContext B)
        (stage B N0 J).state l).velocity

/-- The Gaussian coefficients of stage `J` are those of stage zero plus the increment. -/
theorem stage_gaussian (B N0 J : ℕ) (l : Index B N0) :
    (stage B N0 J).coefficients.gaussian l =
      (SelectedInitialization.initialCycleState B N0).coefficients.gaussian l +
        gaussianIncrement B N0 J l := by
  induction J with
  | zero => exact (add_zero _).symm
  | succ J ih =>
    change (stage B N0 J).coefficients.gaussian l + _ + _ = _
    rw [ih]
    simp only [gaussianIncrement]
    abel

/-- **The Gaussian coefficients added after stage zero keep the envelope.** Above the geometric
threshold, at every stage `J` the coefficients of the Gaussian increment lie in the uniform wave
class of order `1/2 + 1/10` with the envelope of the label. The constants depend on `J`. The
increment is the sum of the cutoff errors that the `J` correction cycles before stage `J` add
to the stored error of the label. This is an upper bound.

Why it matters: the added cutoff errors carry the envelope of the label and a higher power of
the small parameter than the cutoff error of stage zero. So in large bands they stay below it,
and the lower bound of stage zero passes to every stage.
Proof idea: induction on the stage. Each cycle adds the Gaussian part of its particular solve,
of order `1/2 + σ_J` (`particularGaussian_wave`), and of its signed waves, of order
`1/2 + σ_J - κ` (`signed_gaussianBlock_wave_of_state`). Both orders are at least `1/2 + 1/10`. -/
@[answers force : construction]
theorem gaussianIncrement_wave (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ)
    (i : Fin 3) (m : ℤ) :
    LabelSumBounds.UniformWaveClass SelectedInitialization.geometry.strip
      SelectedInitialization.envelope (1 / 2 + 1 / 10)
      (fun l n z ↦ gaussianIncrement B N0 J l n i m z) := by
  induction J with
  | zero =>
    exact (LabelSumBounds.UniformClass.zero (fun l n z _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (SelectedInitialization.envelope_nonneg l n z))).congr (fun l n z _ ↦ rfl)
  | succ J ih =>
    have hσ := SelectedIterationLedger.sigma_admissible J
    have hκ := ChartScales.kappa_small
    have hp : LabelSumBounds.UniformWaveClass SelectedInitialization.geometry.strip
        SelectedInitialization.envelope (1 / 2 + 1 / 10)
        (fun l n z ↦ ((SelectedCycleParameters.fixedParameters B N0).particularGaussianBlock
          (stage B N0 J).coefficients (SelectedPrimary.commonContext B)
          (stage B N0 J).state l).velocity n i m z) :=
      (particularGaussian_wave (SelectedCyclePreservation.state_invariant B N0 hN J) hN
        i m).mono_exponent (by linarith)
    have first := SelectedParticularMeanGain.postParticular_gain
      (SelectedCyclePreservation.state_invariant B N0 hN J)
      (SelectedCyclePreservation.state_particularInputs B N0 hN J) hσ
    have hs : LabelSumBounds.UniformWaveClass SelectedInitialization.geometry.strip
        SelectedInitialization.envelope (1 / 2 + 1 / 10)
        (fun l n z ↦ ((SelectedCycleParameters.fixedParameters B N0).signedGaussianBlock
          (stage B N0 J).coefficients (SelectedPrimary.commonContext B)
          (stage B N0 J).state l).velocity n i m z) :=
      (signed_gaussianBlock_wave_of_state (B := B) (N0 := N0) SelectedInitialization.geometry
        rfl (SelectedPrimary.commonContext B)
        (SelectedParticularMeanGain.postParticular (SelectedCyclePreservation.state B N0 J))
        (1 + SelectedIterationLedger.sigma J - ChartScales.kappa) first.primitive
        first.reconstructed first.theta first.axial i m).mono_exponent (by linarith)
    exact ((ih.add hp).add hs).congr (fun l n z _ ↦ rfl)

/-! ## The chart residual of a later stage -/

/-- The coefficient field is additive in the coefficients. -/
theorem coefficientField_add (b : HarmonicBlock Point)
    (a d : HarmonicResidual.BlockCoefficients Point) (n : ℕ) (x : Point × ℝ) (i : Fin 3) :
    coefficientField b (a + d) n x i = coefficientField b a n x i +
      (HarmonicFields.field (d n i) (b.frequency n) (b.phase n) (b.angularFrequency n) x).re := by
  simp only [coefficientField, Pi.add_apply, HarmonicFields.field, HarmonicFields.evaluate_add,
    Complex.add_re]

/-- The coefficient field depends on the block through its frequency, phase and angular
frequency only. -/
theorem coefficientField_congr {b b' : HarmonicBlock Point} (hf : b.frequency = b'.frequency)
    (hp : b.phase = b'.phase) (ha : b.angularFrequency = b'.angularFrequency)
    (a : HarmonicResidual.BlockCoefficients Point) :
    coefficientField b a = coefficientField b' a := by
  unfold coefficientField
  rw [hf, hp, ha]

/-- The sum of two majorants with the same nonnegative weight and the same exponent, with
constants `C₁, C₂ ≥ 0`, is at most the majorant with constant `C₁ + C₂` and degree `k₁ + k₂`. -/
theorem majorant_add_le {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (s : StripData D)
    (w : ℕ → D → ℝ) (α : ℝ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (k₁ k₂ n : ℕ) (x : D)
    (hw : 0 ≤ w n x) :
    majorant s w α C₁ k₁ n x + majorant s w α C₂ k₂ n x ≤
      majorant s w α (C₁ + C₂) (k₁ + k₂) n x := by
  have h1 := majorant_mono_degree s w α hC₁ (Nat.le_add_right k₁ k₂) n x hw
  have h2 := majorant_mono_degree s w α hC₂ (Nat.le_add_left k₂ k₁) n x hw
  have h3 : majorant s w α (C₁ + C₂) (k₁ + k₂) n x =
      majorant s w α C₁ (k₁ + k₂) n x + majorant s w α C₂ (k₁ + k₂) n x := by
    unfold majorant
    ring
  linarith

/-- The Gaussian increment of stage `J` has its harmonics in the residual bands of stage `J`
and of stage zero. -/
theorem gaussianIncrement_support (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (J : ℕ) (l : Index B N0) (n : ℕ) (i : Fin 3) :
    (gaussianIncrement B N0 J l n i).support ⊆
      modes (max (stage B N0 J).coefficients.residualBand
        (stage B N0 0).coefficients.residualBand) := by
  have h := congrFun (congrFun (stage_gaussian B N0 J l) n) i
  have hD : gaussianIncrement B N0 J l n i =
      (stage B N0 J).coefficients.gaussian l n i -
        (SelectedInitialization.initialCycleState B N0).coefficients.gaussian l n i := by
    rw [h]
    simp only [Pi.add_apply, add_sub_cancel_left]
  intro j hj
  rw [hD] at hj
  rcases Finset.mem_union.mp (Finsupp.support_sub hj) with h1 | h1
  · exact mem_modes (((stage_invariant hN J).bands.gaussian l n i j h1).trans (le_max_left _ _))
  · exact mem_modes (((stage_invariant hN 0).bands.gaussian l n i j h1).trans (le_max_right _ _))

/-- **The Gaussian increment in the wave class, uniformly in the angle.** Above the geometric
threshold, for every stage `J` there are `C ≥ 0` and `k` such that, for every label `l`, band
`n`, chart point `p` of the strip, carrier `(κ, Φ, kp)`, angle `θ` and component `i`, the field
of the Gaussian increment of `l` is at most `C εₙ^(1/2 + 1/10) growthₙ(p)ᵏ √(ζ p) P_l n p` in
modulus, with `P_l` the envelope of the label. -/
theorem exists_increment_majorant (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (l : Index B N0) (n : ℕ) (p : Point),
      p ∈ SelectedInitialization.geometry.strip.domain →
      ∀ (κ : ℝ) (Φ : Point → ℝ) (kp : ℤ) (θ : ℝ) (i : Fin 3),
      |(HarmonicFields.field (gaussianIncrement B N0 J l n i) κ Φ kp (p, θ)).re| ≤
        WeightedClasses.majorant SelectedInitialization.geometry.strip
          (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
            SelectedInitialization.envelope l n p) (1 / 2 + 1 / 10) C k n p := by
  classical
  -- a majorant for each component and each harmonic, from the wave class of the increment
  have hb : ∀ (i : Fin 3) (j : ℤ), ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (l : Index B N0) (n : ℕ)
      (p : Point), p ∈ SelectedInitialization.geometry.strip.domain →
      ‖gaussianIncrement B N0 J l n i j p‖ ≤
        WeightedClasses.majorant SelectedInitialization.geometry.strip
          (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
            SelectedInitialization.envelope l n p) (1 / 2 + 1 / 10) C k n p := by
    intro i j
    obtain ⟨C, hC, k, hk⟩ := (gaussianIncrement_wave (B := B) hN J i j).bounds 0
    refine ⟨C, hC, k, fun l n p hp ↦ ?_⟩
    have h := hk l n p hp 0 le_rfl
    rwa [norm_iteratedFDeriv_zero] at h
  choose C hC k hk using hb
  set M := max (stage B N0 J).coefficients.residualBand
    (stage B N0 0).coefficients.residualBand with hM
  -- the constants and the degrees are summed over the components and the harmonics up to `M`
  refine ⟨∑ i : Fin 3, ∑ j ∈ modes M, C i j,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC i j,
    ∑ i : Fin 3, ∑ j ∈ modes M, k i j, fun l n p hp κ Φ kp θ i ↦ ?_⟩
  set s := SelectedInitialization.geometry.strip with hs
  set w : ℝ := Real.sqrt (s.zeta p) * SelectedInitialization.envelope l n p with hw
  have hw0 : 0 ≤ w :=
    mul_nonneg (Real.sqrt_nonneg _) (SelectedInitialization.envelope_nonneg l n p)
  have hε : 0 < s.epsilon n ^ ((1 : ℝ) / 2 + 1 / 10) := Real.rpow_pos_of_pos (s.epsilon_pos n) _
  have hg : 1 ≤ s.growth n p := s.one_le_growth n p
  have hterm : ∀ j ∈ modes M, ‖gaussianIncrement B N0 J l n i j p‖ ≤
      C i j * s.epsilon n ^ ((1 : ℝ) / 2 + 1 / 10) *
        s.growth n p ^ (∑ i : Fin 3, ∑ j ∈ modes M, k i j) * w := by
    intro j hj
    have hkle : k i j ≤ ∑ i : Fin 3, ∑ j ∈ modes M, k i j :=
      (Finset.single_le_sum (f := fun j ↦ k i j) (fun _ _ ↦ Nat.zero_le _) hj).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ j ∈ modes M, k i j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i))
    refine (hk i j l n p hp).trans ?_
    unfold WeightedClasses.majorant
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hg hkle) (mul_nonneg (hC i j) hε.le)) hw0
  have hCi : ∑ j ∈ modes M, C i j ≤ ∑ i : Fin 3, ∑ j ∈ modes M, C i j :=
    Finset.single_le_sum (f := fun i ↦ ∑ j ∈ modes M, C i j)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC i j) (Finset.mem_univ i)
  calc
    |(HarmonicFields.field (gaussianIncrement B N0 J l n i) κ Φ kp (p, θ)).re| ≤
        ‖HarmonicFields.field (gaussianIncrement B N0 J l n i) κ Φ kp (p, θ)‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ∑ j ∈ modes M, ‖gaussianIncrement B N0 J l n i j p‖ :=
      norm_field_le _ _ _ _ (gaussianIncrement_support hN J l n i) p θ
    _ ≤ ∑ j ∈ modes M, C i j * s.epsilon n ^ ((1 : ℝ) / 2 + 1 / 10) *
        s.growth n p ^ (∑ i : Fin 3, ∑ j ∈ modes M, k i j) * w := Finset.sum_le_sum hterm
    _ = (∑ j ∈ modes M, C i j) * s.epsilon n ^ ((1 : ℝ) / 2 + 1 / 10) *
        s.growth n p ^ (∑ i : Fin 3, ∑ j ∈ modes M, k i j) * w := by
      simp only [Finset.sum_mul]
    _ ≤ (∑ i : Fin 3, ∑ j ∈ modes M, C i j) * s.epsilon n ^ ((1 : ℝ) / 2 + 1 / 10) *
        s.growth n p ^ (∑ i : Fin 3, ∑ j ∈ modes M, k i j) * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCi hε.le) (pow_nonneg (s.growth_nonneg n p) _)) hw0

/-- **The angular oscillation of the chart residual of stage `J`.** Above the geometric
threshold, for every stage `J` there are `C ≥ 0` and `k` such that, at every chart point `p` of
the strip in the carrier of a label `l` that is active in band `n` and for every component `i`,
there are angles `θ`, `θ'` with
`2 ‖E_i‖ - 2 C εₙ^(3/5) growthₙ(p)ᵏ √(ζ p) P_l n p ≤ R_J (p, θ) i - R_J (p, θ') i`, where `R_J`
is the chart residual of the stage-`J` state, `E = gaussianCoefficient l n p` the Gaussian
coefficient of stage zero and `P_l` the envelope of the label. The constants depend on `J`.

Why it matters: it reduces the oscillation of the residual of stage `J` to the Gaussian
coefficient of stage zero, up to an error that carries the envelope of the label.
Proof idea: on the carrier of the label the difference of the residual at two angles is the
difference of the residual block plus that of the Gaussian cutoff error
(`ResidualOscillation.fullResidual_sub_label`). The angles are chosen so that the error of
stage zero contributes twice its modulus; the block and the increment are bounded by their
majorants. -/
theorem exists_stage_oscillation_ge (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (n : ℕ) (l : Index B N0),
      l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n →
      ∀ p : Point, p ∈ SelectedInitialization.geometry.strip.domain → p ∈ labelCarrier l n →
      ∀ i : Fin 3, ∃ θ θ' : ℝ,
        2 * ‖gaussianCoefficient l n p i‖ -
            2 * WeightedClasses.majorant SelectedInitialization.geometry.strip
              (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
                SelectedInitialization.envelope l n p) (1 / 2 + 1 / 10) C k n p ≤
          LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B)
              (stage B N0 J).state n (p, θ) i -
            LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B)
              (stage B N0 J).state n (p, θ') i := by
  have H := stage_invariant (B := B) hN J
  obtain ⟨C₁, hC₁, k₁, hk₁⟩ := exists_source_majorant H
  obtain ⟨C₂, hC₂, k₂, hk₂⟩ := exists_increment_majorant (B := B) hN J
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, k₁ + k₂, fun n l hl p hp hc i ↦ ?_⟩
  -- two angles at which the Gaussian error of stage zero is its modulus and minus its modulus
  obtain ⟨θ, θ', h1, h2⟩ := exists_angles (gaussianCoefficient l n p i)
    ((SelectedInitialization.primaryPiece l).coefficients.frequency n *
      SelectedInitialMean.phase l n p) (SelectedInitialMean.angularMode_ne_zero l n)
  refine ⟨θ, θ', ?_⟩
  have hl' : l ∈ (stage B N0 J).coefficients.labels n := by
    rw [stage_labels]
    exact hl
  obtain ⟨hf, hph, ha⟩ := stage_carrier B N0 J l
  -- the Gaussian field of stage `J` is that of stage zero plus the field of the increment
  have hfield : ∀ ϑ : ℝ, coefficientField ((stage B N0 J).coefficients.blocks l)
      ((stage B N0 J).coefficients.gaussian l) n (p, ϑ) i =
      (SelectedInitialization.gaussianBlock l).oscillation n (p, ϑ) i +
        (HarmonicFields.field (gaussianIncrement B N0 J l n i)
          ((SelectedInitialization.primaryBlock l).frequency n)
          ((SelectedInitialization.primaryBlock l).phase n)
          ((SelectedInitialization.primaryBlock l).angularFrequency n) (p, ϑ)).re := by
    intro ϑ
    rw [coefficientField_congr hf hph ha, stage_gaussian, coefficientField_add]
    rfl
  -- the difference of the residual: the residual block plus the Gaussian field, at both angles
  rw [fullResidual_sub_label H hN (stage_base_angle B N0 J) hl' hp hc θ θ' i, hfield θ,
    hfield θ', gaussianBlock_oscillation, gaussianBlock_oscillation, h1, h2]
  -- the block and the increment are bounded by their majorants at both angles
  have hs1 := abs_le.1 (hk₁ l n p hp θ i)
  have hs2 := abs_le.1 (hk₁ l n p hp θ' i)
  have hd1 := abs_le.1 (hk₂ l n p hp ((SelectedInitialization.primaryBlock l).frequency n)
    ((SelectedInitialization.primaryBlock l).phase n)
    ((SelectedInitialization.primaryBlock l).angularFrequency n) θ i)
  have hd2 := abs_le.1 (hk₂ l n p hp ((SelectedInitialization.primaryBlock l).frequency n)
    ((SelectedInitialization.primaryBlock l).phase n)
    ((SelectedInitialization.primaryBlock l).angularFrequency n) θ' i)
  have hw0 : 0 ≤ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
      SelectedInitialization.envelope l n p :=
    mul_nonneg (Real.sqrt_nonneg _) (SelectedInitialization.envelope_nonneg l n p)
  have hσ := SelectedIterationLedger.sigma_admissible J
  have hanti := majorant_anti_exponent (s := SelectedInitialization.geometry.strip)
    (w := fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
      SelectedInitialization.envelope l n p) hC₁
    (show (1 : ℝ) / 2 + 1 / 10 ≤ 1 / 2 + SelectedIterationLedger.sigma J by linarith) k₁ n
    (x := p) hw0
  have hadd := majorant_add_le SelectedInitialization.geometry.strip
    (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
      SelectedInitialization.envelope l n p) (1 / 2 + 1 / 10) hC₁ hC₂ k₁ k₂ n p hw0
  linarith [hs1.1, hs1.2, hs2.1, hs2.2, hd1.1, hd1.2, hd2.1, hd2.2]

/-- **The oscillation of the chart residual of stage `J` at every good point of a large band.**
Above the geometric threshold, for every `M > 0` and every stage `J` there is `N` such that, for
every band `n ≥ N` and every chart point `p`, label `l` and lattice copy `k` with
`GoodPoint B N0 M n l p k`, there are angles `θ`, `θ'` with
`exp (-C n²) ≤ R_J (p, θ) 0 - R_J (p, θ') 0`, where `R_J` is the chart residual of the stage-`J`
state in band `n` and `C = boundConstant B N0 M` is the same for all stages. The threshold `N`
may depend on `J`. The torus coordinate of `p` is free: this is a statement on the lifted
chart.

Why it matters: at good points the lower bound is `exp (-C n²)` with the constant of stage zero.
Proof idea: `exists_stage_oscillation_ge` and the comparison of scales at good points
(`ResidualOscillation.exists_goodPoint_oscillation_ge_of_majorant`), with the gain `1/10` in the
exponent of the small parameter. -/
theorem exists_stage_goodPoint_oscillation_ge
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {M : ℝ} (hM : 0 < M) (J : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (l : Index B N0) (p : Point) (k : TorusInverse.Frequency),
      GoodPoint B N0 M n l p k → ∃ θ θ' : ℝ,
        Real.exp (-(boundConstant B N0 M * (n : ℝ) ^ 2)) ≤
          LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B)
              (stage B N0 J).state n (p, θ) 0 -
            LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B)
              (stage B N0 J).state n (p, θ') 0 := by
  obtain ⟨C, hC, k, h⟩ := exists_stage_oscillation_ge (B := B) hN J
  exact exists_goodPoint_oscillation_ge_of_majorant hM (by norm_num : (0 : ℝ) < 1 / 10) hC k
    (fun n l hl p hp hc ↦ h n l hl p hp hc 0)

/-- **The chart residual of every stage oscillates in the angle.** Above the geometric
threshold there is one constant `C ≥ 1` such that for every stage `J` there is `N` such that for
every band `n ≥ N` there are a chart point `p` of the strip and angles `θ`, `θ'` with
`exp (-C n²) ≤ R_J (p, θ) 0 - R_J (p, θ') 0`. Here `R_J` is the normalized chart residual of the
stage-`J` state in the chart of band `n` and `0` is the radial component. The torus coordinate
of `p` is free: this is a statement on the lifted chart. `exists_physical_oscillation_ge` is the
statement at space-time points. The constant `C` does not depend on the stage; `N` may, and
neither is computed.

Why it matters: it is the statement on the lifted chart, before the passage to space-time
points.
Proof idea: good points exist in every large band (`PhysicalOscillation.exists_goodPoint_graph`),
and `exists_stage_goodPoint_oscillation_ge` applies at them. -/
theorem exists_chart_oscillation_ge (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ J : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ p ∈ SelectedInitialization.geometry.strip.domain, ∃ θ θ' : ℝ,
        Real.exp (-(C * (n : ℝ) ^ 2)) ≤
          LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B)
              (stage B N0 J).state n (p, θ) 0 -
            LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B)
              (stage B N0 J).state n (p, θ') 0 := by
  obtain ⟨M, hM, N₁, hgood⟩ := PhysicalOscillation.exists_goodPoint_graph B N0
  refine ⟨boundConstant B N0 M, one_le_boundConstant B N0 M, fun J ↦ ?_⟩
  obtain ⟨N₂, h⟩ := exists_stage_goodPoint_oscillation_ge (B := B) (N0 := N0) hN hM J
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨_, _, l, k, _, _, hg⟩ := hgood n (le_of_max_le_left hn)
  obtain ⟨θ, θ', hb⟩ := h n (le_of_max_le_right hn) l _ k hg
  exact ⟨_, hg.strip, θ, θ', hb⟩

end Stages

/-! ## The residual of the stage-`J` field at physical points -/

section Physical

open ProblemStatement
open PhysicalResidualJetBounds (Cylinder polarGraph residual residualDegree)
open CurrentPhysicalModeGerms (commonGap)
open SelectedCycleResidualBounds (source)
open PhysicalOscillation (point radialComponent)
open ResidualOscillation (GoodPoint boundConstant one_le_boundConstant)

open NavierStokes.SelectedCycleResidualBounds.Invariant (stateRealization)

variable {B N0 : ℕ}

/-- The velocity of stage `J` of the construction with budget `B` and threshold `N0`: the curl
of the sum of the potential stages `0, …, J` plus the sum of the direct stages `0, …, J`, without
the cutoffs of the stage sum. It is the velocity of the cycle state of stage `J` in the sense
of `SelectedCandidateAssembly.physicalData`: on the band graphs over the native polar domain
from the residual band on; outside the active annulus, for `q` below the scale of the residual
band, it is the base velocity. -/
abbrev velocity (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ) :
    VelocityField :=
  MixedDiagonalResidual.uncutVelocity (SelectedCandidateAssembly.potentialStages B N0 hN)
    (SelectedCandidateAssembly.directStages B N0 hN) J

/-- The pressure of stage `J`: the sum of the pressure stages `0, …, J`, without the cutoffs of
the stage sum. -/
abbrev pressure (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ) :
    PressureField :=
  DiagonalJetBounds.uncutPrefix (SelectedCandidateAssembly.pressureStages B N0 hN) (J + 1)

/-- The cycle state of stage `J` is realized by the velocity and the pressure of stage `J` on
the native polar domain, from the residual band on.

Why it matters: it links the cycle state of stage `J` with fields on space-time, so that
statements about the chart residual become statements about the Navier–Stokes residual.
Proof idea: the `stateRealization` of the library for a state with the invariant, with the
physical data of the stage. -/
theorem stateRealization_stage (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ) :
    PhysicalResidualJetBounds.StateRealization SelectedPrimary.h
      (SelectedCandidateConstruction.residualBand B N0) commonGap
      SelectedPolarCoverage.nativeDomain (SelectedPrimary.commonContext B)
      (stage B N0 J).state
      (SelectedCycleResidualBounds.bandBasePressure B) (velocity B N0 hN J)
      (pressure B N0 hN J) :=
  stateRealization (stage_invariant hN J)
    SelectedPolarCoverage.nativeDomain_open (fun _ hz ↦ hz.1.2) (fun _ hz ↦ hz.1.1)
    (stage_base B N0 J) (SelectedCandidateAssembly.physicalData B N0 hN J)

/-- **The chart residual of stage `J` along the graph is the normalized physical residual in
cylindrical components.** Above the geometric threshold, let `n` be a band from the residual
band on, `j` a polar chart and `w` a space-time point before the singular time whose scaled
horizontal position lies in the domain of the chart and whose polar graph point lies in the
native domain. Then component `i` of the chart residual of the stage-`J` state at the graph
point of `w` and the chart angle `θ` of `w` is `Q_n^(2A + 1/2)` times component `i` of the
Navier–Stokes residual of the stage-`J` field at `w`, rotated by `-θ` about the axis.

Why it matters: it turns the chart residual into the Navier–Stokes residual of the stage field.
Proof idea: the chart identity of `stateRealization_stage`, with the frame rotated back. -/
theorem fullResidual_graph (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ)
    {n : ℕ} (hn : SelectedCandidateConstruction.residualBand B N0 ≤ n) (j : PolarCharts.Index)
    {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hj : PhysicalGraphBounds.scaledRadial n w ∈
      PolarCharts.chartDomain SelectedPolarCoverage.inner j)
    (hU : polarGraph SelectedPolarCoverage.inner SelectedPrimary.h j n (commonGap n) w ∈
      SelectedPolarCoverage.nativeDomain) (i : Fin 3) :
    LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B)
        (stage B N0 J).state n
        (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) w,
          ResidualPolarGraph.angle SelectedPolarCoverage.inner j n w) i =
      ChartScales.Q n ^ residualDegree SelectedPrimary.h *
        CylindricalResidual.frame (-(ResidualPolarGraph.angle SelectedPolarCoverage.inner j n w))
          (residual (velocity B N0 hN J) (pressure B N0 hN J) w) i := by
  have hid := (stateRealization_stage (B := B) hN J).chartIdentity
    SelectedPolarCoverage.inner_pos n hn j w hw hj hU
  have hpg := PhysicalResidualJetBounds.polarGraph_eq_meanGraph SelectedPolarCoverage.inner_pos
    SelectedPrimary.h j n (commonGap n) hj
  have hQ := ChartScales.Q_pos n
  rw [hid, ← hpg]
  unfold PhysicalResidualJetBounds.cartesianPull PhysicalResidualJetBounds.rotationBase
  change _ = _ * CylindricalResidual.frame
    (-(ResidualPolarGraph.angle SelectedPolarCoverage.inner j n w))
    (ChartScales.Q n ^ (-residualDegree SelectedPrimary.h) •
      CylindricalResidual.frame (ResidualPolarGraph.angle SelectedPolarCoverage.inner j n w)
        (PhysicalResidualJetBounds.vectorMap _)) i
  rw [map_smul, CylindricalResidual.frame_inverse, PiLp.smul_apply, smul_eq_mul, ← mul_assoc,
    ← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero, one_mul]
  fin_cases i <;> simp [PhysicalResidualJetBounds.vectorMap, coordinateVector]

/-- **The chart residual of stage `J` is `2π`-periodic in the angle on the carrier of a label.**
Above the geometric threshold, at a chart point `p` of the strip in the carrier of a label that
is active in band `n`, the chart residual of the stage-`J` state at `(p, θ + 2π m)` equals its
value at `(p, θ)`, for every integer `m`. -/
theorem fullResidual_add_int_mul (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ)
    {n : ℕ} {l : Index B N0}
    (hl : l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n) {p : Point}
    (hp : p ∈ SelectedInitialization.geometry.strip.domain)
    (hc : p ∈ SelectedInitialization.labelCarrier l n) (θ : ℝ) (m : ℤ) (i : Fin 3) :
    LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B)
        (stage B N0 J).state n (p, θ + m * (2 * Real.pi)) i =
      LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B)
        (stage B N0 J).state n (p, θ) i := by
  have hl' : l ∈ (stage B N0 J).coefficients.labels n := by
    rw [stage_labels]
    exact hl
  have h := ResidualOscillation.fullResidual_sub_label (stage_invariant hN J) hN
    (stage_base_angle B N0 J) hl' hp hc (θ + m * (2 * Real.pi)) θ i
  have h1 := PhysicalOscillation.oscillation_add_int_mul (source (stage B N0 J) l) n p θ m i
  have h2 : coefficientField ((stage B N0 J).coefficients.blocks l)
      ((stage B N0 J).coefficients.gaussian l) n (p, θ + m * (2 * Real.pi)) i =
      coefficientField ((stage B N0 J).coefficients.blocks l)
        ((stage B N0 J).coefficients.gaussian l) n (p, θ) i :=
    congrArg Complex.re ((HarmonicFields.field_angular_periodic _ _ _ _ p).int_mul m θ)
  rw [h1, h2, sub_self, sub_self, add_zero] at h
  exact sub_eq_zero.1 h

/-- **The chart residual of stage `J` at a physical point.** Above the geometric threshold, let
`n` be a band from the residual band on and `(t, r, z)` with `t < 1`, `r > 0` such that the
graph point `p` of the physical points `point t r θ z` lies in the strip and in the carrier of a
label that is active in band `n`. Then, for every angle `θ` and every component `i`, the chart
residual of the stage-`J` state at `(p, θ)` is `Q_n^(2A + 1/2)` times component `i` of the
Navier–Stokes residual of the stage-`J` field at `point t r θ z`, rotated by `-θ` about the
axis.

Why it matters: the identity holds for every angle at a fixed time, radius and height, which is
what a difference between two angles needs.
Proof idea: `fullResidual_graph` in a polar chart that contains the point, and the periodicity
in the angle (`fullResidual_add_int_mul`). -/
theorem fullResidual_point (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ)
    {n : ℕ} (hn : SelectedCandidateConstruction.residualBand B N0 ≤ n) {l : Index B N0}
    (hl : l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n)
    {t r z : ℝ} (ht : t < 1) (hr : 0 < r)
    (hp : PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 z) ∈
      SelectedInitialization.geometry.strip.domain)
    (hc : PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 z) ∈
      SelectedInitialization.labelCarrier l n) (θ : ℝ) (i : Fin 3) :
    LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B)
        (stage B N0 J).state n
        (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 z), θ) i =
      ChartScales.Q n ^ residualDegree SelectedPrimary.h *
        CylindricalResidual.frame (-θ)
          (residual (velocity B N0 hN J) (pressure B N0 hN J) (point t r θ z)) i := by
  have hg : PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r θ z) =
      PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 z) := by
    rw [PhysicalOscillation.graph_point n _ hr θ z, PhysicalOscillation.graph_point n _ hr 0 z]
  have hρ : PrimaryTargetBounds.leftRadius SelectedPrimary.nominal / 2 <
      ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r := by
    have h1 := PhysicalOscillation.half_leftRadius_lt hp
    rwa [PhysicalOscillation.graph_point n _ hr 0 z] at h1
  have hρ0 : 0 < ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r :=
    mul_pos (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _) hr
  -- a polar chart whose domain contains the scaled horizontal position
  obtain ⟨j, hj'⟩ := PolarCharts.exists_rotate_fst_ge
    (a := SelectedPolarCoverage.inner)
    (p := PhysicalGraphBounds.scaledRadial n (point t r θ z)) (by
      have h2 := PolarCharts.radius_le_two_norm
        (PhysicalGraphBounds.scaledRadial n (point t r θ z))
      rw [PhysicalOscillation.scaledRadial_point, PolarCharts.radius_polar, abs_of_pos hρ0,
        ← PhysicalOscillation.scaledRadial_point n t r θ z] at h2
      unfold SelectedPolarCoverage.inner
      linarith)
  have hj : PhysicalGraphBounds.scaledRadial n (point t r θ z) ∈
      PolarCharts.chartDomain SelectedPolarCoverage.inner j := by
    change SelectedPolarCoverage.inner / 4 < _
    linarith [SelectedPolarCoverage.inner_pos]
  have hw : point t r θ z ∈ PhysicalWaveSum.preterminal := ht
  have hU : polarGraph SelectedPolarCoverage.inner SelectedPrimary.h j n (commonGap n)
      (point t r θ z) ∈ SelectedPolarCoverage.nativeDomain := by
    rw [PhysicalResidualJetBounds.polarGraph_eq_meanGraph SelectedPolarCoverage.inner_pos
      SelectedPrimary.h j n (commonGap n) hj, hg]
    refine ⟨⟨SelectedInitialization.geometry.strip_subset hp, ?_⟩, mem_univ _⟩
    change 0 < (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n)
      (point t r 0 z)).1
    rw [PhysicalOscillation.graph_point n _ hr 0 z]
    exact hρ0
  obtain ⟨m, hm⟩ := PhysicalOscillation.angle_point j hr hj
  have hfull := fullResidual_graph hN J hn j hw hj hU i
  rw [hm, hg, fullResidual_add_int_mul hN J hl hp hc,
    PhysicalOscillation.frame_neg_add_int_mul] at hfull
  exact hfull

/-- **The oscillation of the residual of stage `J` at physical points over a good chart
point.** Above the geometric threshold, for every `M > 0` and every stage `J` there is `N` such
that, for every band `n ≥ N` and every `(t, r, z)` with `t < 1`, `r > 0` whose graph point `p`
is a good point with constant `M` for some label and lattice copy, there are angles `θ`, `θ'`
with `exp (-C n²) ≤ Q_n^(2A + 1/2) (R_J(t, r, θ, z) · e_r(θ) - R_J(t, r, θ', z) · e_r(θ'))`,
where `R_J` is the Navier–Stokes residual of the stage-`J` field and `C = boundConstant B N0 M`
does not depend on `J`. -/
theorem exists_point_oscillation_ge_of_goodPoint
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {M : ℝ} (hM : 0 < M) (J : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t r z : ℝ, t < 1 → 0 < r →
      ∀ (l : Index B N0) (k : TorusInverse.Frequency),
      GoodPoint B N0 M n l
        (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 z)) k →
      ∃ θ θ' : ℝ, Real.exp (-(boundConstant B N0 M * (n : ℝ) ^ 2)) ≤
        ChartScales.Q n ^ residualDegree SelectedPrimary.h *
          (radialComponent θ
              (residual (velocity B N0 hN J) (pressure B N0 hN J) (point t r θ z)) -
            radialComponent θ'
              (residual (velocity B N0 hN J) (pressure B N0 hN J) (point t r θ' z))) := by
  obtain ⟨N, h⟩ := exists_stage_goodPoint_oscillation_ge (B := B) (N0 := N0) hN hM J
  refine ⟨max N (SelectedCandidateConstruction.residualBand B N0),
    fun n hn t r z ht hr l k hg ↦ ?_⟩
  obtain ⟨θ, θ', hb⟩ := h n (le_of_max_le_left hn) l _ k hg
  refine ⟨θ, θ', ?_⟩
  rw [fullResidual_point hN J (le_of_max_le_right hn) hg.active ht hr hg.strip hg.carrier θ 0,
    fullResidual_point hN J (le_of_max_le_right hn) hg.active ht hr hg.strip hg.carrier θ' 0,
    PhysicalOscillation.frame_neg_apply_zero, PhysicalOscillation.frame_neg_apply_zero,
    ← mul_sub] at hb
  exact hb

/-- **The residual of every stage oscillates in the angle near a prescribed slow time.** Let
`R_J(t, r, θ, z)` be the Navier–Stokes residual, at viscosity one, of the uncut stage-`J` field
of the construction with budget `B` and threshold `N0` (`velocity`, `pressure`), at the
space-time point with time `t` and cylindrical coordinates `(r, θ, z)`. Above the geometric
threshold there is one constant `C ≥ 1` such that for every
`T₀ ∈ (1/2, 2)`, every `μ > 0` and every stage `J` there is `N` such that for every band `n ≥ N`
there are a time `t < 1`, a radius `r > 0` and two different angles `θ`, `θ'` with
`|(1 - t) / Q_n - T₀| ≤ μ` and
`exp (-C n²) ≤ Q_n^(2A + 1/2) (R_J(t, r, θ, 0) · e_r(θ) - R_J(t, r, θ', 0) · e_r(θ'))`.
The two points lie on the plane `z = 0` at the scale of band `n`: `(1 - t) / Q_n ∈ (1/2, 2)` and
the profile radius `Q_n^(-1/2) r / √((1 - t) / Q_n)` lies strictly between the two edge radii.
The bound is for the radial component. The constant `C` does not depend on the stage, on `T₀`
or on `μ`; the threshold `N` may, and neither is computed.

Why it matters: the point can be placed near any slow time of the band. The schedules with gaps
need this (`NavierStokes.GappedFlow.exists_oscillation_of_gaps`).
Proof idea: good points over space-time points near the slow time `T₀`
(`PhysicalOscillation.exists_goodPoint_graph_near`) and
`exists_point_oscillation_ge_of_goodPoint`. The two angles differ because the bound is
positive. -/
theorem exists_physical_oscillation_near
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T₀ ∈ Ioo (1 / 2 : ℝ) 2, ∀ μ : ℝ, 0 < μ → ∀ J : ℕ, ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → ∃ t r θ θ' : ℝ, t < 1 ∧ 0 < r ∧ θ ≠ θ' ∧
        |(1 - t) / ChartScales.Q n - T₀| ≤ μ ∧
        (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 ∧
        ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r / Real.sqrt ((1 - t) / ChartScales.Q n) ∈
          Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
            (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ∧
        Real.exp (-(C * (n : ℝ) ^ 2)) ≤
          ChartScales.Q n ^ residualDegree SelectedPrimary.h *
            (radialComponent θ
                (residual (velocity B N0 hN J)
                  (pressure B N0 hN J) (point t r θ 0)) -
              radialComponent θ'
                (residual (velocity B N0 hN J)
                  (pressure B N0 hN J) (point t r θ' 0))) := by
  obtain ⟨M, hM, hgood⟩ := PhysicalOscillation.exists_goodPoint_graph_near B N0
  refine ⟨boundConstant B N0 M,
    one_le_boundConstant B N0 M, fun T₀ hT₀ μ hμ J ↦ ?_⟩
  obtain ⟨N₁, hgood⟩ := hgood T₀ hT₀ μ hμ
  obtain ⟨N₂, hosc⟩ :=
    exists_point_oscillation_ge_of_goodPoint (B := B) (N0 := N0) hN hM J
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨t, r, l, k, ht, hr, hnear, hg⟩ := hgood n (le_of_max_le_left hn)
  obtain ⟨θ, θ', hb⟩ := hosc n (le_of_max_le_right hn) t r 0 ht hr l k hg
  obtain ⟨hT, hρ⟩ := (PhysicalOscillation.graph_point_mem_strip_iff n hr ht).1 hg.strip
  refine ⟨t, r, θ, θ', ht, hr, ?_, hnear, hT, hρ, hb⟩
  rintro rfl
  rw [sub_self, mul_zero] at hb
  exact absurd hb (not_le.2 (Real.exp_pos _))

/-- **The residual of every stage oscillates in the angle at physical points.** Let
`u_J = velocity B N0 hN J`, `p_J = pressure B N0 hN J` be the velocity and the pressure of stage
`J` of the construction with budget `B` and threshold `N0` (the partial sums of the stages
`0, …, J`, without the cutoffs of the stage sum), and `R_J(t, r, θ, z)` the Navier–Stokes
residual `∂ₜu_J + (u_J · ∇)u_J - Δu_J + ∇p_J` at the space-time point with time `t` and
cylindrical coordinates `(r, θ, z)`. Above the geometric threshold there is one constant
`C ≥ 1` such that for every stage `J` there is `N` such that for every band `n ≥ N` there are a
time `t < 1`, a radius `r > 0` and two different angles `θ`, `θ'` with
`exp (-C n²) ≤ Q_n^(2A + 1/2) (R_J(t, r, θ, 0) · e_r(θ) - R_J(t, r, θ', 0) · e_r(θ'))`.
The two points lie on the plane `z = 0` at the scale of band `n`: `(1 - t) / Q_n ∈ (1/2, 2)`
and the profile radius `Q_n^(-1/2) r / √((1 - t) / Q_n)` lies strictly between the two edge
radii. The bound is for the radial component. The constant `C` does not depend on the stage;
the threshold `N` may, and neither is computed. This is `exists_physical_oscillation_near` at
the slow time `T₀ = 1`, without the statement on the slow time.

Why it matters: the residual of the field of a stage is the force that this field needs. In
every large band it is not axisymmetric and does not vanish, so stopping the correction
iteration after finitely many cycles does not remove it. The lower bound is smaller than every
power of `Q_n`. The statement is for the uncut stage fields of the construction, at viscosity
one, and not for a summed field or a force. -/
@[answers force truncation : construction]
theorem exists_physical_oscillation_ge
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ J : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ t r θ θ' : ℝ,
      t < 1 ∧ 0 < r ∧ θ ≠ θ' ∧
      (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 ∧
      ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r / Real.sqrt ((1 - t) / ChartScales.Q n) ∈
        Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ∧
      Real.exp (-(C * (n : ℝ) ^ 2)) ≤
        ChartScales.Q n ^ residualDegree SelectedPrimary.h *
          (radialComponent θ
              (residual (velocity B N0 hN J) (pressure B N0 hN J) (point t r θ 0)) -
            radialComponent θ'
              (residual (velocity B N0 hN J) (pressure B N0 hN J) (point t r θ' 0))) := by
  obtain ⟨C, hC, h⟩ := exists_physical_oscillation_near (B := B) hN
  refine ⟨C, hC, fun J ↦ ?_⟩
  obtain ⟨N, hN'⟩ := h 1 ⟨by norm_num, by norm_num⟩ 1 one_pos J
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨t, r, θ, θ', ht, hr, hθ, -, hT, hρ, hb⟩ := hN' n hn
  exact ⟨t, r, θ, θ', ht, hr, hθ, hT, hρ, hb⟩

open SelectedCandidateConstruction in
/-- **Every stage of the selected construction.** At the budget and the threshold of the
construction behind Theorem 1.1 the hypothesis of `exists_physical_oscillation_ge` holds: there
is `C ≥ 1` such that for every stage `J` there is `N` such that for every band `n ≥ N` there are
a time `t < 1`, a radius `r > 0` and two different angles `θ`, `θ'` with
`exp (-C n²) ≤ Q_n^(2A + 1/2) (R_J(t, r, θ, 0) · e_r(θ) - R_J(t, r, θ', 0) · e_r(θ'))`,
where `R_J` is the Navier–Stokes residual of the stage-`J` field of that construction, at points
of the plane `z = 0` at the scale of band `n`. This is a statement about the fields of the
finite stages: nothing is proved here about the summed field or the force, and `C`, `N` are not
computed.

Why it matters: these are the stages of the construction behind Theorem 1.1.
Proof idea: `exists_physical_oscillation_ge`; the selected threshold is above the geometric
threshold (`selectedThreshold_geometry`). -/
@[answers force : construction]
theorem selected_physical_oscillation_ge :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ J : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ t r θ θ' : ℝ,
      t < 1 ∧ 0 < r ∧ θ ≠ θ' ∧
      (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 ∧
      ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r / Real.sqrt ((1 - t) / ChartScales.Q n) ∈
        Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ∧
      Real.exp (-(C * (n : ℝ) ^ 2)) ≤
        ChartScales.Q n ^ residualDegree SelectedPrimary.h *
          (radialComponent θ (residual
              (velocity selectedBudget selectedThreshold selectedThreshold_geometry J)
              (pressure selectedBudget selectedThreshold selectedThreshold_geometry J)
              (point t r θ 0)) -
            radialComponent θ' (residual
              (velocity selectedBudget selectedThreshold selectedThreshold_geometry J)
              (pressure selectedBudget selectedThreshold selectedThreshold_geometry J)
              (point t r θ' 0))) :=
  exists_physical_oscillation_ge selectedThreshold_geometry

end Physical

end NavierStokes.StageOscillation
