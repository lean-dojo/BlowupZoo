/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.Native.Bounds.StageControls
import NavierStokes.Actual.Waves.RegularityData
import NavierStokes.Actual.Initial.Excluded
import NavierStokes.Iteration.Uniform.BlockBounds

/-!
# Gaussian cutoff errors of the signed correction

The native cutoff of a signed copy is the product of a transverse cutoff and the Gaussian cutoff
in the native clock. The transverse factor has zero fast derivative, so the Gaussian error is the
fast derivative of the Gaussian cutoff times the amplitude. It vanishes on the central plateau
`|t - 1/2| < 1/5` and outside the phase cell. Elsewhere the Gaussian decay of the envelope beats
every power of `ε`, with the square-root edge weight retained. These are the cutoff errors of
Lemma 7.7, which enter the residual as in Section 9.2.

## Main definitions

* `localGaussian`: the local Gaussian error of one copy.
* `globalGaussian`: the periodized Gaussian coefficient of the signed copy family.

## Main results

* `localGaussian_zero_plateau`, `localGaussian_zero_outside_phaseCell`: the local error
  vanishes on the central plateau and outside the phase cell.
* `globalGaussian_all_gains`: the periodized Gaussian coefficient lies in the weighted class
  at every exponent.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.4: the cutoff residual (7.40), zero where `ψ = 1` on `|v − Ls/2| ≤ Ls/5` and `O(q^N)`
  for every `N`; Section 9.2: the pulse-cutoff tails in the flat term.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.SelectedSignedGaussian

open Set Function Filter WeightedClasses CorrectionInitialization
open SelectedSignedStageControls
open scoped ContDiff Topology BigOperators

variable {B N0 : ℕ}

/-- The local Gaussian error of copy `k` of the signed copy family. -/
noncomputable def localGaussian (request : ℕ → FullPoint → Vec2)
    (l : SignedLabel B N0) (n : ℕ) (k : Frequency) : FullPoint → HarmonicCalculus.ComplexVector :=
  (copies request l).localGaussian (directions B) n k

/-- The local Gaussian error is the fast derivative of the cutoff times the amplitude. -/
private theorem localGaussian_formula (request : ℕ → FullPoint → Vec2)
    (l : SignedLabel B N0) (n : ℕ) (k : Frequency) (x : FullPoint) :
    localGaussian request l n k x =
      (directions B).fastDerivative (cutoff l k) n x • (copies request l).amplitude n k x := by
  unfold localGaussian
  rw [PeriodizedWaveBounds.CopyData.localGaussian_eq]
  change _ + (1 - cutoff l k n x) • (0 : HarmonicCalculus.ComplexVector) = _
  simp only [smul_zero, add_zero]
  rfl

/-- The transverse factor of the native cutoff, a function of the auxiliary coordinate. -/
noncomputable def transverse (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : FullPoint) : ℝ :=
  PartitionedCovariance.cutoff SelectedPrimary.slots.radius (nativePoint l n k x).2.1

/-- The transverse factor has zero fast derivative. Only the native clock changes along the fast
direction. -/
private theorem transverse_fast_zero (l : SignedLabel B N0) (n : ℕ) (k : Frequency)
    (x : FullPoint) :
    (directions B).fastDerivative (transverse l k) n x = 0 := by
  have hd : HasDerivAt (fun _ : ℝ ↦
      PartitionedCovariance.cutoff SelectedPrimary.slots.radius (nativePoint l n k x).2.1)
      0 (nativePoint l n k x).2.2 := hasDerivAt_const _ _
  have h := SelectedPrimaryDynamics.along_copy l.2 l.1 n k
    (fun y ↦ PartitionedCovariance.cutoff SelectedPrimary.slots.radius y.2.1) hd
    (((SquaredPartition.gridMask_smooth SelectedPrimary.slots.radius 0).comp
      (nativePoint_smooth l n k).snd.fst).differentiable (by simp)).differentiableAt
  simp only [smul_zero] at h
  exact h

/-- The local Gaussian error vanishes near every point of the central plateau `|t - 1/2| < 1/5`,
even where the transverse factor lies strictly between zero and one. -/
private theorem localGaussian_zero_plateau (request : ℕ → FullPoint → Vec2)
    (l : SignedLabel B N0) (n : ℕ) (k : Frequency) {x : FullPoint}
    (hm : |nativeTime l n k x - 1 / 2| < 1 / 5) :
    localGaussian request l n k =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hg := (GaussianTailFlat.profile_eventually_one hm).comp_tendsto
    (nativeTime_smooth l n k).continuous.continuousAt.tendsto
  have hc : cutoff l k n =ᶠ[𝓝 x] transverse l k n := by
    filter_upwards [hg] with y hy
    change GaussianTailFlat.profile (nativeTime l n k y) = 1 at hy
    change transverse l k n y * GaussianTailFlat.profile (nativeTime l n k y) = transverse l k n y
    rw [hy, mul_one]
  have hd := ParticularWaveAssembly.along_germ hc ((directions B).fastField n)
  filter_upwards [hd] with y hy
  rw [localGaussian_formula]
  change HarmonicCalculus.along ((directions B).fastField n) (cutoff l k n) y • _ = 0
  rw [hy]
  change (directions B).fastDerivative (transverse l k) n y • _ = 0
  rw [transverse_fast_zero, zero_smul]

/-- The local Gaussian error vanishes near every point of the strip outside the phase cell. -/
theorem localGaussian_zero_outside_phaseCell (request : ℕ → FullPoint → Vec2)
    (l : SignedLabel B N0) (n : ℕ) (k : Frequency) {x : FullPoint}
    (hx : x ∈ fullStrip.domain) (hc : x ∉ phaseCell l n k) :
    localGaussian request l n k =ᶠ[𝓝 x] fun _ ↦ 0 := by
  rcases SelectedWaveRegularityData.signed_phaseCell_or_zero l n k hx with h | h | h
  · exact (hc h).elim
  · exact LocalizedGaussianBounds.localGaussian_zero_of_cutoff_source (copies request l)
      (directions B) h (.of_forall fun _ ↦ rfl)
  · exact (copies request l).localGaussian_zero_of_fields (directions B)
      (h.mono fun y hy ↦ ((parameters l).raw_zero_of_mask request n k y hy).1)
      (.of_forall fun _ ↦ rfl)

/-- Band scale control with power `h`. -/
private noncomputable def bandScales : GaussianTailFlat.BandScaleControl fullStrip where
  power := SelectedPrimary.h
  epsilon_eq := fun _ ↦ rfl

/-- On the phase cell, the envelope is bounded by the Gaussian in the native clock. -/
private theorem envelope_gaussian (l : SignedLabel B N0) (n : ℕ) (k : Frequency)
    {x : FullPoint} (hc : x ∈ phaseCell l n k) :
    envelope l n x ≤ Real.exp (-SelectedInitialExcluded.gaussianRate B N0 *
      (nativeTime l n k x - 1 / 2)^2 * SelectedInitialExcluded.gaussianLength (l.2,l.1) n) := by
  have he : envelope l n x = SelectedPrimaryBounds.pulseEnvelope (l.2,l.1)
      (SelectedPrimaryBounds.fullCopy (l.2,l.1) n k x).2.2 :=
    SelectedPrimaryBounds.envelope_copy (l.2,l.1) n k hc.1.2.2.1
  rw [he, SelectedInitialExcluded.gaussianLength_eq (l.2,l.1) n hc.1.1]
  have hh := SelectedInitialExcluded.nativeEnvelope_gaussian (l.2,l.1) hc.1.2.2.1.2
  simp only [nativeTime, nativePoint_eq_fullCopy l n k hc.1.1] at hh ⊢
  exact hh

/-! ## Uniform Gaussian absorption with the edge weight retained -/

/-- If every component of the request has uniform local jets of order `σ` with weight `ζ` on the
phase cells, the local Gaussian errors lie in the local wave class of order `σ + 1/2` on the
phase cells, with the envelope of the label. -/
theorem localGaussian_wave_jets {σ : ℝ}
    {request : ℕ → FullPoint → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) σ (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) :
    LocalizedWaveBounds.LocalWave fullStrip
      (fun n (i : SignedLabel B N0 × Frequency) ↦ phaseCell i.1 n i.2)
      (fun n i x ↦ envelope i.1 n x) (σ + 1 / 2)
      (fun n i ↦ localGaussian request i.1 n i.2) := by
  have hw : ∀ l n x, x ∈ fullStrip.domain →
      0 ≤ Real.sqrt (fullStrip.zeta x) * envelope (B := B) (N0 := N0) l n x :=
    fun l n x _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (SelectedPrimaryBounds.fullEnvelope_nonneg (l.2,l.1) n x)
  have hu := LocalizedWaveBounds.LocalClass.of_uniformLocalJets hw
    (raw_coefficients_jets hR).1
  have hψ := LocalizedWaveBounds.LocalClass.of_uniformLocalJets
    (fun _ _ _ _ ↦ zero_le_one) (cutoff_local_jets (B := B) (N0 := N0))
  have hf : LocalizedWaveBounds.LocalWave fullStrip
      (fun n (i : SignedLabel B N0 × Frequency) ↦ phaseCell i.1 n i.2)
      (fun n i x ↦ envelope i.1 n x) (σ + 1 / 2)
      (fun _ _ (_ : FullPoint) ↦ (0 : HarmonicCalculus.ComplexVector)) :=
    LocalizedWaveBounds.LocalClass.zero (fun n i x hx ↦ hw i.1 n x hx)
  have hfast : BandBound fullStrip 0 (directions B).fastScale :=
    (SelectedPrimaryBounds.local_inputs (B := B) (N0 := N0)).fast_scale
  exact LocalizedGaussianBounds.indexedCutoffError_wave_class (directions B) hψ hfast hu hf

/-- All joint jets of the local Gaussian error have every `ε` exponent, with exactly the square-root
edge weight. -/
private theorem localGaussian_all_gains {σ : ℝ}
    {request : ℕ → FullPoint → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) σ (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) (β : ℝ) :
    PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ Real.sqrt (fullStrip.zeta x)) β
      (fun l : SignedLabel B N0 ↦ (cells l).carrier)
      (fun l n k ↦ localGaussian request l n k) := by
  have hflat := SelectedGaussianCoverage.indexed_gaussian_weighted_all_gains
    (localGaussian_wave_jets hR) bandScales
    (fun n i x ↦ nativeTime i.1 n i.2 x)
    (fun n i ↦ SelectedInitialExcluded.gaussianLength (i.1.2,i.1.1) n)
    (fun n i ↦ SelectedInitialExcluded.gaussianLength_pos (i.1.2,i.1.1) n)
    SelectedInitialExcluded.gaussianLengthLower SelectedInitialExcluded.gaussianLengthLower_pos
    (fun _ _ ↦ le_max_right _ _) (SelectedInitialExcluded.gaussianRate_pos B N0)
    (fun n i _ _ hi ↦ envelope_gaussian i.1 n i.2 hi)
    (fun n i _ _ _ hm ↦ localGaussian_zero_plateau request i.1 n i.2 hm) β
  have hlarge : LocalizedWaveBounds.LocalClass fullStrip
      (fun n (i : SignedLabel B N0 × Frequency) ↦ (cells i.1).carrier n i.2)
      (fun _ _ x ↦ Real.sqrt (fullStrip.zeta x)) β
      (fun n i ↦ localGaussian request i.1 n i.2) := by
    apply hflat.enlarge
    intro n i x hx _
    by_cases hc : x ∈ phaseCell i.1 n i.2
    · exact Or.inl hc
    · exact Or.inr (localGaussian_zero_outside_phaseCell request i.1 n i.2 hx hc)
  exact hlarge.to_uniformLocalJets

/-- The periodized Gaussian coefficient of the signed copy family. -/
noncomputable def globalGaussian (request : ℕ → FullPoint → Vec2)
    (l : SignedLabel B N0) : ℕ → FullPoint → HarmonicCalculus.ComplexVector :=
  (copies request l).globalGaussian (directions B)

/-- The periodized Gaussian coefficient, including its source complement, lies in the weighted class
at every exponent. The signed source is identically zero. -/
theorem globalGaussian_all_gains {σ : ℝ}
    {request : ℕ → FullPoint → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) σ (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) (β : ℝ) :
    LabelSumBounds.UniformClass fullStrip
      (fun _ _ x ↦ Real.sqrt (fullStrip.zeta x)) β
      (globalGaussian (B := B) (N0 := N0) request) := by
  have hf : LocalizedGaussianBounds.UniformComplementJets fullStrip
      (fun _ _ x ↦ Real.sqrt (fullStrip.zeta x)) β
      (fun l : SignedLabel B N0 ↦ (cells l).carrier)
      (fun l ↦ (copies request l).source) :=
    LocalizedGaussianBounds.UniformComplementJets.of_zero_germs fullStrip _ β _ _
      (fun _ _ _ _ _ ↦ Filter.Eventually.of_forall (fun _ ↦ rfl))
  exact LocalizedGaussianBounds.uniform_globalGaussian_class_with_complement
    (copies request) cells (fun l n k ↦ cutoff_support l n k) (directions B)
    (fun _ _ _ _ ↦ Real.sqrt_nonneg _) (localGaussian_all_gains hR β) hf

/-- The signed Gaussian block has the Fourier-coefficient class required by
`CorrectionAnalyticStep.WaveData`. -/
private theorem gaussianBlock_jets {σ : ℝ}
    {request : ℕ → FullPoint → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) σ (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) (β : ℝ) (i : Fin 3) (j : ℤ) :
    LabelSumBounds.UniformClass SelectedPrimaryBounds.strip
      (fun _ _ x ↦ Real.sqrt (SelectedPrimaryBounds.strip.zeta x)) β
      (fun l : SignedLabel B N0 ↦ fun n x ↦
        ((parameters l).gaussianBlock SelectedPrimaryBounds.strip request).velocity n i j x) := by
  have hg : LabelSumBounds.UniformClass
      (HarmonicWaveInteraction.productStrip SelectedPrimaryBounds.strip)
      (fun (_ : SignedLabel B N0) (_ : ℕ) (x : FullPoint) ↦
        Real.sqrt (SelectedPrimaryBounds.strip.zeta x.1)) β
      (globalGaussian request) := globalGaussian_all_gains hR β
  have hs := UniformBlockBounds.uniform_slice
    (s := SelectedPrimaryBounds.strip)
    (w := fun (_ : SignedLabel B N0) (_ : ℕ) (x : Point) ↦
      Real.sqrt (SelectedPrimaryBounds.strip.zeta x)) hg
  have hi := hs.map (ContinuousLinearMap.proj i)
  exact UniformBlockBounds.pair_uniform hi 1 j

/-- `gaussianBlock_jets` for the request built from the measured residuals of the current state. No
signed Gaussian output estimate is an input. -/
theorem gaussianBlock_jets_of_state (G : SignedMeanGain.Geometry)
    (hs : G.strip = SelectedPrimaryBounds.strip)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point) (α : ℝ)
    (H : MeanStateRegularity.PrimitiveData G.region G.patch.a G.patch.b c u)
    (hfixed : VariableGaugeMean.reconstructState G.gauge c u = u)
    (hθ : MeanClass G.strip α (u.thetaResidual c))
    (hz : MeanClass G.strip α (u.axialResidual c)) (β : ℝ) (i : Fin 3) (j : ℤ) :
    LabelSumBounds.UniformClass SelectedPrimaryBounds.strip
      (fun _ _ x ↦ Real.sqrt (SelectedPrimaryBounds.strip.zeta x)) β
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
  exact gaussianBlock_jets hr' β i j

end NavierStokes.SelectedSignedGaussian
