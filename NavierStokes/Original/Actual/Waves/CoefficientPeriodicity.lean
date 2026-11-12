/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Waves.ParticularRegularity
import NavierStokes.Original.Actual.Cycle.Parameters

/-!
# Deck translations of the wave-block coefficients

A deck shift `pointDeck k` translates the plane coordinate by the lattice vector `k ∈ ℤ²`. The
signed and particular blocks of a cycle are finite harmonic sums of conjugate pairs of native
modes, read off along the section `x ↦ (x, 0)` of the native parameter space. Translation
invariance of each native mode therefore passes to every Fourier coefficient of the assembled
block (`assembled_velocity_translation`, `assembled_pressure_translation`).

## Main results

* `signed_coefficients`: the signed-block coefficients are deck invariant, with no extra
  hypothesis.
* `particular_coefficients`: the particular-block coefficients are deck invariant when the
  particular sources are periodic on the full native parameter fibers
  (`NativeSourcesPeriodic`).
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.TorusInverse (Frequency)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.SelectedWaveCoefficientPeriodicity

open Set Function Filter CorrectionState CorrectionStep
open SelectedWaveRegularity
open scoped BigOperators Topology ContDiff

/-- A point together with the extra native parameter. -/
abbrev FullPoint := Point × ℝ

/-- Translation by the lattice vector `k ∈ ℤ²` in the plane factor, fixing the other coordinates. -/
noncomputable def pointDeck (k : Frequency) : Point :=
  (0, (0, TorusAverages.latticePoint k))

/-- The section `x ↦ (x, 0)` pushed into the native parameter space by the particular chart. -/
noncomputable def nativeSection (x : Point) : SelectedWaveRegularity.ParticularSpace :=
  SelectedWaveRegularity.particularChart (x, 0)

/-- A function invariant under the full deck shift on the full domain restricts along the section to
a `pointDeck k`-invariant function. -/
private theorem fullSection_translation {E : Type} {k : Frequency} {f : FullPoint → E}
    (hf : TranslationOn (SelectedWaveRegularity.fullDomain
      CorrectionInitialization.SelectedPrimary.standardRegion) (SelectedWaveRegularity.deckShift k)
        f) :
    TranslationOn SelectedInitialization.geometry.domain (pointDeck k) (fun x ↦ f (x, 0)) := by
  intro x hx
  have hd : (x + pointDeck k, (0 : ℝ)) = (x, 0) + SelectedWaveRegularity.deckShift k := by
    change _ = (x + pointDeck k, 0 + 0)
    rw [add_zero]
  change f (x + pointDeck k, 0) = f (x, 0)
  rw [hd]
  exact hf (x, 0) ⟨hx, mem_univ _⟩

/-- A function invariant under the charted deck shift on the native domain restricts along the
native section to a `pointDeck k`-invariant function. -/
private theorem nativeSection_translation {E : Type} {k : Frequency}
    {f : SelectedWaveRegularity.ParticularSpace → E}
    (hf : TranslationOn (SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      CorrectionInitialization.SelectedPrimary.standardRegion)
      (SelectedWaveRegularity.particularChart (SelectedWaveRegularity.deckShift k)) f) :
    TranslationOn SelectedInitialization.geometry.domain (pointDeck k)
      (fun x ↦ f (nativeSection x)) := by
  intro x hx
  have hd : (x + pointDeck k, (0 : ℝ)) = (x, 0) + SelectedWaveRegularity.deckShift k := by
    change _ = (x + pointDeck k, 0 + 0)
    rw [add_zero]
  change f (SelectedWaveRegularity.particularChart (x + pointDeck k, 0)) = f (nativeSection x)
  rw [hd, map_add]
  refine hf (nativeSection x) ?_
  change SelectedWaveRegularity.particularChart.symm
    (SelectedWaveRegularity.particularChart (x, 0)) ∈ SelectedWaveRegularity.fullDomain
      CorrectionInitialization.SelectedPrimary.standardRegion
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact ⟨hx, mem_univ _⟩

section FiniteAssembly

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Ω : Set D} {shift : D}

omit [NormedSpace ℝ D] in
/-- If every mode velocity of a finite harmonic assembly is translation invariant, so is each
Fourier coefficient of the assembled velocity. -/
private theorem assembled_velocity_translation {E : Type} (e : D → E) (N : ℕ) (frequency : ℕ → ℝ)
    (phase : ℕ → E → ℝ) (angular : ℕ → ℤ)
    (v : ℤ → ℕ → E → HarmonicCalculus.ComplexVector) (p : ℤ → ℕ → E → ℂ)
    (n : ℕ) (hv : ∀ j ∈ ParticularWaveAssembly.modes N,
      TranslationOn Ω shift (fun x ↦ v j n (e x)))
    (i : Fin 3) (m : ℤ) :
    TranslationOn Ω shift
      (fun x ↦ (ParticularWaveAssembly.assembledBlock N frequency phase angular v p).velocity
        n i m (e x)) := by
  intro x hx
  simp only [ParticularWaveAssembly.assembledBlock, ErrorHarmonics.sumBlock,
    ParticularWaveAssembly.modeBlock]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  have he := congrFun (hv j hj x hx) i
  simp only [ParticularWaveAssembly.pair_apply, he]

omit [NormedSpace ℝ D] in
/-- If every mode pressure of a finite harmonic assembly is translation invariant, so is each
Fourier coefficient of the assembled pressure. -/
private theorem assembled_pressure_translation {E : Type} (e : D → E) (N : ℕ) (frequency : ℕ → ℝ)
    (phase : ℕ → E → ℝ) (angular : ℕ → ℤ)
    (v : ℤ → ℕ → E → HarmonicCalculus.ComplexVector) (p : ℤ → ℕ → E → ℂ)
    (n : ℕ) (hp : ∀ j ∈ ParticularWaveAssembly.modes N,
      TranslationOn Ω shift (fun x ↦ p j n (e x)))
    (m : ℤ) :
    TranslationOn Ω shift
      (fun x ↦ (ParticularWaveAssembly.assembledBlock N frequency phase angular v p).pressure
        n m (e x)) := by
  intro x hx
  simp only [ParticularWaveAssembly.assembledBlock, ErrorHarmonics.sumBlock,
    ParticularWaveAssembly.modeBlock]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [ParticularWaveAssembly.pair_apply, hp j hj x hx]

end FiniteAssembly

variable {B N0 : ℕ}

/-- The particular copy data of label `l` and harmonic `j` for the fixed cycle parameters. -/
noncomputable def particularData (v : CycleCoefficients (Index B N0))
    (c : Context Point) (u : State Point) (l : Index B N0) (j : ℤ) :=
  SelectedWaveRegularity.particularCopyData (SelectedCycleParameters.fixedParameters B N0) v c u l j

/-- Every particular source in the residual band of `v` is periodic at each point of the
native parameter domain, band `n`. -/
noncomputable def NativeSourcesPeriodic (v : CycleCoefficients (Index B N0))
    (c : Context Point) (u : State Point) (l : Index B N0) (n : ℕ) : Prop :=
  ∀ j ∈ ParticularWaveAssembly.modes v.residualBand,
    ∀ z, z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      CorrectionInitialization.SelectedPrimary.standardRegion →
      CommonCoverSolve.PeriodicAt ((particularData v c u l j).source n) z.1

/-- On an ordered band, every Fourier coefficient of the particular block and of its
Gaussian block is invariant under the deck shift, given periodic native sources. -/
theorem particular_coefficients (v : CycleCoefficients (Index B N0))
    (c : Context Point) (u : State Point) (l : Index B N0) (n : ℕ)
    (hn : SelectedWaveRegularityData.Ordered l n) (k : Frequency)
    (hc : LabelSumBounds.SameCarrier (v.blocks l) (SelectedInitialization.tangentBlock l))
    (hsource : NativeSourcesPeriodic v c u l n) :
    (∀ i m, TranslationOn SelectedInitialization.geometry.domain (pointDeck k)
      (((SelectedCycleParameters.fixedParameters B N0).particularBlock v c u l).velocity n i m)) ∧
    (∀ m, TranslationOn SelectedInitialization.geometry.domain (pointDeck k)
      (((SelectedCycleParameters.fixedParameters B N0).particularBlock v c u l).pressure n m)) ∧
    (∀ i m, TranslationOn SelectedInitialization.geometry.domain (pointDeck k)
      (((SelectedCycleParameters.fixedParameters B N0).particularGaussianBlock v c u l).velocity
        n i m)) := by
  -- The background phase of each particular copy is that of the particular stage controls.
  have hphase (j : ℤ) : (particularData v c u l j).background.phase =
      (SelectedParticularStageControls.background (l.2, l.1)).phase := by
    funext n z
    change (v.blocks l).phase n (cycleAssoc.symm (z.1.1, z.2)) +
      ((v.blocks l).angularFrequency n : ℝ) / (v.blocks l).frequency n * z.1.2 = _
    rw [← hc.phase, ← hc.angular, ← hc.frequency]
    change (CorrectionInitialization.SelectedPrimary.chartCoefficients l.2 l.1).phase n
        ((z.1.1.1, (z.1.1.2, z.2)), 0) +
      (PrimaryGeometryAssembly.angularMode CorrectionInitialization.SelectedPrimary.certificate
        CorrectionInitialization.SelectedPrimary.modulation
        (CorrectionInitialization.SelectedPrimary.choice B N0).prepared l.2 l.1 : ℝ) /
        (ChartScales.carrier CorrectionInitialization.SelectedPrimary.h n : ℝ) * z.1.2 =
      (CorrectionInitialization.SelectedPrimary.chartCoefficients l.2 l.1).phase n
        ((z.1.1.1, (z.1.1.2, z.2)), z.1.2)
    simp only [CorrectionInitialization.SelectedPrimary.chartCoefficients,
      CorrectionInitialization.SelectedPrimary.absolutePhase, mul_zero, zero_add]
    ring
  have ht (j : ℤ) (hj : j ∈ ParticularWaveAssembly.modes v.residualBand) :=
    SelectedWaveRegularityData.particular_coefficient_translations (l.2, l.1)
      (StateReindex.context cycleAssoc.symm c) (StateReindex.state cycleAssoc.symm u)
      (StateReindex.block cycleAssoc.symm (v.blocks l))
      (StateReindex.blockCoefficients cycleAssoc.symm (v.gaussian l))
      (StateReindex.blockCoefficients cycleAssoc.symm (v.aliasCoefficients l)) j
      (hphase j) n hn k (hsource j hj)
  refine ⟨?_, ?_, ?_⟩
  · intro i m
    apply assembled_velocity_translation (fun x ↦ cycleAssoc x)
    intro j hj
    exact nativeSection_translation (ht j hj).2.1
  · intro m
    apply assembled_pressure_translation (fun x ↦ cycleAssoc x)
    intro j hj
    exact nativeSection_translation (ht j hj).2.2.1
  · intro i m
    apply assembled_velocity_translation (fun x ↦ cycleAssoc x)
    intro j hj
    exact nativeSection_translation (ht j hj).2.2.2

/-- On an ordered band, every Fourier coefficient of the signed block and of its Gaussian
block is invariant under the deck shift. The periods come from the native signed
request itself. -/
theorem signed_coefficients (v : CycleCoefficients (Index B N0))
    (c : Context Point) (u : State Point) (l : Index B N0) (n : ℕ)
    (hn : SelectedWaveRegularityData.Ordered l n) (k : Frequency) :
    (∀ i m, TranslationOn SelectedInitialization.geometry.domain (pointDeck k)
      (((SelectedCycleParameters.fixedParameters B N0).signedBlock v c u l).velocity n i m)) ∧
    (∀ m, TranslationOn SelectedInitialization.geometry.domain (pointDeck k)
      (((SelectedCycleParameters.fixedParameters B N0).signedBlock v c u l).pressure n m)) ∧
    (∀ i m, TranslationOn SelectedInitialization.geometry.domain (pointDeck k)
      (((SelectedCycleParameters.fixedParameters B N0).signedGaussianBlock v c u l).velocity
        n i m)) := by
  have ht := SelectedWaveRegularityData.signed_coefficient_translations l
    SelectedInitialization.geometry.patch SelectedInitialization.geometry.coord c
    ((SelectedCycleParameters.fixedParameters B N0).afterParticular v c u) n hn k
  -- Translation invariance of a mode passes to each coefficient of its conjugate pair.
  have hpair {f : Point → ℂ} (hf : TranslationOn SelectedInitialization.geometry.domain
      (pointDeck k) f) (m : ℤ) :
      TranslationOn SelectedInitialization.geometry.domain (pointDeck k)
        (ErrorHarmonics.conjugatePair 1 f m) := fun x hx ↦ by
    simp only [ParticularWaveAssembly.pair_apply, hf x hx]
  refine ⟨?_, ?_, ?_⟩
  · intro i m
    exact hpair ((fullSection_translation ht.2.1).component i) m
  · exact hpair (fullSection_translation ht.2.2.1)
  · intro i m
    exact hpair ((fullSection_translation ht.2.2.2).component i) m

end NavierStokes.SelectedWaveCoefficientPeriodicity
