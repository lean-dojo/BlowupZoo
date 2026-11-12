/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Cycle.Parameters
import NavierStokes.Original.Actual.Waves.ParticularRegularity
import NavierStokes.Original.Actual.Initial.SeedPeriodicity
import NavierStokes.Original.Actual.Waves.CoefficientPeriodicity

/-!
# Torus periodicity of the stored correction coefficients

The total velocity is periodic in the torus variable, but that does not force each stored
harmonic coefficient to be. `Periodic x` asks that the velocity, pressure and Gaussian
coefficients of every label be invariant under the deck translations `pointDeck k` on the
ordered bands. Translation invariance of coefficients (`CoefficientsTranslation`) is
closed under the algebra and the differential operators of the harmonic residual
(`FrameTranslation.nonlinearResidual`), so the residual source inherits it.

## Main definitions

* `CoefficientsTranslation`: invariance of harmonic coefficients under a translation.
* `FrameTranslation`: invariance of a frame under a translation.
* `Periodic`: torus periodicity of the stored coefficients of a cycle state.

## Main results

* `residualSource_translation`, `source_ordered`: the residual source is translation
  invariant.
* `periodic_initialCycleState`: the initialized cycle state is periodic.
* `periodic_step`: one correction cycle preserves periodicity.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.SelectedCyclePeriodicity

open Set Function Filter CorrectionState CorrectionStep CorrectionInitialization
open HarmonicFields HarmonicResidual
open SelectedWaveRegularity
open SelectedWaveCoefficientPeriodicity (pointDeck)
open scoped Topology ContDiff BigOperators ComplexConjugate

/-! ## Translation calculus for finite harmonic coefficients -/

section TranslationCalculus

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Every harmonic coefficient of `a` is invariant under translation by `v` on `U`. -/
def CoefficientsTranslation (U : Set D) (v : D) (a : HarmonicFields.Coefficients D) : Prop :=
  ∀ j, TranslationOn U v (a j)

namespace CoefficientsTranslation

variable {U : Set D} {v : D} {a b : HarmonicFields.Coefficients D}

omit [NormedSpace ℝ D] in
/-- The zero family is translation invariant. -/
theorem zero : CoefficientsTranslation U v (0 : HarmonicFields.Coefficients D) :=
  fun _ ↦ TranslationOn.const 0

omit [NormedSpace ℝ D] in
/-- Sums of translation-invariant families are translation invariant. -/
theorem add (ha : CoefficientsTranslation U v a) (hb : CoefficientsTranslation U v b) :
    CoefficientsTranslation U v (a + b) :=
  fun j ↦ (ha j).map₂ (hb j) (· + ·)

omit [NormedSpace ℝ D] in
/-- Negation preserves translation invariance. -/
theorem neg (ha : CoefficientsTranslation U v a) :
    CoefficientsTranslation U v (-a) := fun j ↦ (ha j).map Neg.neg

omit [NormedSpace ℝ D] in
/-- Differences preserve translation invariance. -/
theorem sub (ha : CoefficientsTranslation U v a) (hb : CoefficientsTranslation U v b) :
    CoefficientsTranslation U v (a - b) :=
  fun j ↦ (ha j).map₂ (hb j) (· - ·)

omit [NormedSpace ℝ D] in
/-- Convolution products preserve translation invariance. -/
theorem mul (ha : CoefficientsTranslation U v a) (hb : CoefficientsTranslation U v b) :
    CoefficientsTranslation U v (a * b) := by
  intro j x hx
  simp only [HarmonicFields.convolution_apply]
  apply Finset.sum_congr rfl
  intro m _
  rw [ha m x hx, hb (j - m) x hx]

omit [NormedSpace ℝ D] in
/-- A constant-mode family with translation-invariant value is translation invariant. -/
theorem constant {f : D → ℂ} (hf : TranslationOn U v f) :
    CoefficientsTranslation U v (constantCoefficient f) := by
  classical
  intro j x hx
  simp only [constantCoefficient, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_apply]
  split_ifs <;> simp only [hf x hx, Pi.zero_apply]

/-- Differentiation along an invariant vector field, with invariant phase, preserves
translation invariance. -/
private theorem differentiate (ha : CoefficientsTranslation U v a) (hU : IsOpen U)
    {V : D → D} {Φ : D → ℝ} (hV : TranslationOn U v V)
    (hΦ : TranslationOn U v Φ) (k : ℝ) :
    CoefficientsTranslation U v (HarmonicFields.differentiate V k Φ a) := by
  intro j x hx
  simp only [HarmonicFields.differentiate_apply, derivativeCoefficient,
    (ha j).along hV hU x hx, hΦ.along hV hU x hx, ha j x hx]

omit [NormedSpace ℝ D] in
/-- Angular differentiation preserves translation invariance. -/
theorem angular (ha : CoefficientsTranslation U v a) (k : ℤ) :
    CoefficientsTranslation U v (angularDifferentiate k a) := by
  intro j x hx
  simp only [angularDifferentiate_apply, ha j x hx]

omit [NormedSpace ℝ D] in
/-- The real projection preserves translation invariance. -/
private theorem realProjection (ha : CoefficientsTranslation U v a) :
    CoefficientsTranslation U v (realCoefficients a) := by
  intro j x hx
  simp only [realCoefficients_apply, ha j x hx, ha (-j) x hx]

omit [NormedSpace ℝ D] in
/-- Dropping the zero mode preserves translation invariance. -/
private theorem nonconstant (ha : CoefficientsTranslation U v a) :
    CoefficientsTranslation U v (HarmonicResidual.nonconstant a) := by
  rw [nonconstant_eq_sub]
  exact ha.sub (constant (ha 0))

end CoefficientsTranslation

/-- Every entry of the frame `g` is invariant under translation by `v` on `U`. -/
structure FrameTranslation (U : Set D) (v : D) (g : Frame D) : Prop where
  /-- The radius is invariant. -/
  radius : TranslationOn U v g.radius
  /-- The radial direction is invariant. -/
  radial : TranslationOn U v g.radial
  /-- The axial direction is invariant. -/
  axial : TranslationOn U v g.axial
  /-- The time direction is invariant. -/
  time : TranslationOn U v g.time

namespace FrameTranslation

variable {U : Set D} {v : D} {g : Frame D}
  (hg : FrameTranslation U v g) (hU : IsOpen U)
  {Φ : D → ℝ} (hΦ : TranslationOn U v Φ) (k : ℝ) (kp : ℤ)

include hg hU hΦ in
/-- The scalar Laplacian of the harmonic residual preserves translation invariance. -/
private theorem scalarLaplacian {a : HarmonicFields.Coefficients D}
    (ha : CoefficientsTranslation U v a) :
    CoefficientsTranslation U v (HarmonicResidual.scalarLaplacian g k Φ kp a) := by
  have hr := ha.differentiate hU hg.radial hΦ k
  exact ((hr.differentiate hU hg.radial hΦ k).add
    ((CoefficientsTranslation.constant (hg.radius.map (fun R ↦ ((R⁻¹ : ℝ) : ℂ)))).mul hr)).add
    ((CoefficientsTranslation.constant (hg.radius.map (fun R ↦ (((R ^ 2)⁻¹ : ℝ) : ℂ)))).mul
      ((ha.angular kp).angular kp)) |>.add
    ((ha.differentiate hU hg.axial hΦ k).differentiate hU hg.axial hΦ k)

omit [NormedSpace ℝ D] in
/-- The rotation of a vector of invariant families is invariant. -/
theorem rotate {a : VectorCoefficients D}
    (ha : ∀ i, CoefficientsTranslation U v (a i)) :
    ∀ i, CoefficientsTranslation U v (HarmonicResidual.rotate a i) := by
  intro i
  fin_cases i
  · exact (ha 1).neg
  · exact ha 0
  · exact CoefficientsTranslation.zero

include hg hU hΦ in
/-- The vector Laplacian preserves translation invariance. -/
private theorem vectorLaplacian {a : VectorCoefficients D}
    (ha : ∀ i, CoefficientsTranslation U v (a i)) :
    ∀ i, CoefficientsTranslation U v (HarmonicResidual.vectorLaplacian g k Φ kp a i) := by
  intro i
  exact (hg.scalarLaplacian hU hΦ k kp (ha i)).add
    ((CoefficientsTranslation.constant (hg.radius.map (fun R ↦ (((R ^ 2)⁻¹ : ℝ) : ℂ)))).mul
      (((CoefficientsTranslation.constant (TranslationOn.const (2 : ℂ))).mul
        (rotate (fun i ↦ (ha i).angular kp) i)).add (rotate (rotate ha) i)))

include hg hU hΦ in
/-- The transport term preserves translation invariance. -/
private theorem transport {a b : VectorCoefficients D}
    (ha : ∀ i, CoefficientsTranslation U v (a i))
    (hb : ∀ i, CoefficientsTranslation U v (b i)) :
    ∀ i, CoefficientsTranslation U v (HarmonicResidual.transport g k Φ kp a b i) := by
  intro i
  exact (((ha 0).mul ((hb i).differentiate hU hg.radial hΦ k)).add
    (((ha 1).mul (CoefficientsTranslation.constant (hg.radius.map (fun R ↦ (R : ℂ)⁻¹)))).mul
      (((hb i).angular kp).add (rotate hb i)))).add
    ((ha 2).mul ((hb i).differentiate hU hg.axial hΦ k))

include hg hU hΦ in
/-- The gradient preserves translation invariance. -/
private theorem gradient {p : HarmonicFields.Coefficients D}
    (hp : CoefficientsTranslation U v p) :
    ∀ i, CoefficientsTranslation U v (HarmonicResidual.gradient g k Φ kp p i) := by
  intro i
  fin_cases i
  · exact hp.differentiate hU hg.radial hΦ k
  · exact (CoefficientsTranslation.constant (hg.radius.map (fun R ↦ ((R⁻¹ : ℝ) : ℂ)))).mul
      (hp.angular kp)
  · exact hp.differentiate hU hg.axial hΦ k

include hg hU hΦ in
/-- The linearized residual preserves translation invariance. -/
private theorem linearResidual {B a : VectorCoefficients D} {p : HarmonicFields.Coefficients D}
    (hB : ∀ i, CoefficientsTranslation U v (B i))
    (ha : ∀ i, CoefficientsTranslation U v (a i)) (hp : CoefficientsTranslation U v p) :
    ∀ i, CoefficientsTranslation U v (HarmonicResidual.linearResidual g k Φ kp B a p i) := by
  intro i
  exact ((((ha i).differentiate hU hg.time hΦ k).add (hg.transport hU hΦ k kp hB ha i)).add
    (hg.transport hU hΦ k kp ha hB i) |>.add (hg.gradient hU hΦ k kp hp i)).sub
    ((CoefficientsTranslation.constant (TranslationOn.const (g.viscosity : ℂ))).mul
      (hg.vectorLaplacian hU hΦ k kp ha i))

include hg hU hΦ in
/-- The nonlinear residual preserves translation invariance. -/
private theorem nonlinearResidual {B a : VectorCoefficients D} {p : HarmonicFields.Coefficients D}
    (hB : ∀ i, CoefficientsTranslation U v (B i))
    (ha : ∀ i, CoefficientsTranslation U v (a i)) (hp : CoefficientsTranslation U v p) :
    ∀ i, CoefficientsTranslation U v (HarmonicResidual.nonlinearResidual g k Φ kp B a p i) :=
  fun i ↦ (hg.linearResidual hU hΦ k kp hB ha hp i).add (hg.transport hU hΦ k kp ha ha i)

end FrameTranslation

/-- The residual source, including the Gaussian and alias error inputs, is invariant under
a translation whenever its frame, base, mean, phase and coefficients are. -/
private theorem residualSource_translation {U : Set D} {v : D} (hU : IsOpen U)
    (c : Context D) (u : State D) (b : HarmonicBlock D)
    (G A : HarmonicResidual.BlockCoefficients D) (n : ℕ)
    (hg : FrameTranslation U v (contextFrame c n))
    (hB : TranslationOn U v (contextBase c n))
    (hM : TranslationOn U v (stateMean u n))
    (hΦ : TranslationOn U v (b.phase n))
    (hv : ∀ i, CoefficientsTranslation U v (b.velocity n i))
    (hp : CoefficientsTranslation U v (b.pressure n))
    (hG : ∀ i, CoefficientsTranslation U v (G n i))
    (hA : ∀ i, CoefficientsTranslation U v (A n i)) (j : ℤ) :
    TranslationOn U v (ParticularWaveAssembly.residualSource c u b G A j n) := by
  have hBM : ∀ i,
      CoefficientsTranslation U v (constantVector (contextBase c n + stateMean u n) i) :=
    fun i ↦ CoefficientsTranslation.constant ((hB.component i).map₂ (hM.component i) (· + ·))
  have hr := hg.nonlinearResidual hU hΦ (b.frequency n) (b.angularFrequency n)
    hBM (fun i ↦ (hv i).realProjection) hp.realProjection
  intro z hz
  funext i
  exact (((hr i).sub (hG i)).sub (hA i)).realProjection.nonconstant j z hz

end TranslationCalculus

/-! ## The periodicity invariant -/

/-- The stored velocity, pressure and Gaussian coefficients of every label are invariant
under all deck translations on the ordered bands. -/
structure Periodic {B N0 : ℕ} (x : CycleState (Index B N0)) : Prop where
  /-- Velocity coefficients are periodic on ordered bands. -/
  velocity : ∀ l n, SelectedWaveRegularityData.Ordered l n → ∀ k i,
    CoefficientsTranslation SelectedInitialization.geometry.domain (pointDeck k)
      ((x.coefficients.blocks l).velocity n i)
  /-- Pressure coefficients are periodic on ordered bands. -/
  pressure : ∀ l n, SelectedWaveRegularityData.Ordered l n → ∀ k,
    CoefficientsTranslation SelectedInitialization.geometry.domain (pointDeck k)
      ((x.coefficients.blocks l).pressure n)
  /-- Gaussian error coefficients are periodic on ordered bands. -/
  gaussian : ∀ l n, SelectedWaveRegularityData.Ordered l n → ∀ k i,
    CoefficientsTranslation SelectedInitialization.geometry.domain (pointDeck k)
      (x.coefficients.gaussian l n i)

/-- The initialized cycle state is periodic. -/
theorem periodic_initialCycleState (B N0 : ℕ) : Periodic
    (SelectedInitialization.initialCycleState B N0) where
  velocity l n hn k i j z _ :=
    SelectedSeedPeriodicity.primary_velocity_periodic l n hn i j k z
  pressure l n hn k j z _ :=
    SelectedSeedPeriodicity.primary_pressure_periodic l n hn j k z
  gaussian l n hn k i j z _ :=
    SelectedSeedPeriodicity.gaussian_velocity_periodic l n hn i j k z

/-! ## The source in the coordinates of the particular solver -/

/-- The particular copies of label `l` and mode `j`, built in associated coordinates. -/
noncomputable def copies {B N0 : ℕ} (x : CycleState (Index B N0))
    (l : Index B N0) (j : ℤ) :=
  SelectedWaveRegularityData.particularCopies (l.2, l.1)
    (StateReindex.context cycleAssoc.symm (SelectedPrimary.commonContext B))
    (StateReindex.state cycleAssoc.symm x.state)
    (StateReindex.block cycleAssoc.symm (x.coefficients.blocks l))
    (StateReindex.blockCoefficients cycleAssoc.symm (x.coefficients.gaussian l))
    (StateReindex.blockCoefficients cycleAssoc.symm (x.coefficients.aliasCoefficients l)) j

/-- The source of the particular copies is the residual source read back in physical
coordinates. -/
private theorem copies_source {B N0 : ℕ} (x : CycleState (Index B N0))
    (l : Index B N0) (j : ℤ) (n : ℕ) (z : SelectedWaveRegularity.ParticularSpace) :
    (copies x l j).source n z =
      ParticularWaveAssembly.residualSource (SelectedPrimary.commonContext B) x.state
        (x.coefficients.blocks l) (x.coefficients.gaussian l)
        (x.coefficients.aliasCoefficients l) j n
        (SelectedWaveRegularity.particularChart.symm z).1 := by
  change ParticularWaveAssembly.residualSource
    (StateReindex.context cycleAssoc.symm (SelectedPrimary.commonContext B))
    (StateReindex.state cycleAssoc.symm x.state)
    (StateReindex.block cycleAssoc.symm (x.coefficients.blocks l))
    (StateReindex.blockCoefficients cycleAssoc.symm (x.coefficients.gaussian l))
    (StateReindex.blockCoefficients cycleAssoc.symm (x.coefficients.aliasCoefficients l))
      j n (z.1.1, z.2) = _
  unfold ParticularWaveAssembly.residualSource
  rw [StateReindex.residualBlock_pull]
  rfl

section CurrentSource

variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)}
  {P : Index B N0 → ℕ → Point → ℝ} {S : Index B N0 → ℕ → Set Point}
  (H : CycleAnalyticInvariant SelectedInitialization.geometry (SelectedPrimary.commonContext B)
    SelectedInitialization.tangentBlock P S σ x)

include H in
/-- On an ordered band, every residual source coefficient of a periodic state is invariant
under the deck translations. -/
private theorem source_ordered (h : Periodic x) (l : Index B N0) (n : ℕ)
    (hn : SelectedWaveRegularityData.Ordered l n) (j : ℤ) (k : TorusInverse.Frequency) :
    TranslationOn SelectedInitialization.geometry.domain (pointDeck k)
      (ParticularWaveAssembly.residualSource (SelectedPrimary.commonContext B) x.state
        (x.coefficients.blocks l) (x.coefficients.gaussian l)
        (x.coefficients.aliasCoefficients l) j n) := by
  refine residualSource_translation SelectedInitialization.geometry.domain_open
    (SelectedPrimary.commonContext B) x.state (x.coefficients.blocks l)
    (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l) n ?_ ?_ ?_ ?_
    (h.velocity l n hn k) (h.pressure l n hn k) (h.gaussian l n hn k) ?_ j
  · -- The common context frame is invariant.
      constructor
      · intro z _
        change (z + pointDeck k).1 = z.1
        simp only [pointDeck, Prod.add_def, add_zero]
      · intro z _
        change _ + (_ * RadialPullback.radialJacobian _ (z + pointDeck k).1) • _ = _
        simp only [pointDeck, Prod.add_def, add_zero]
        rfl
      · exact TranslationOn.const _
      · exact TranslationOn.const _
  · -- The common context base is invariant.
      intro z _
      simp only [contextBase, SelectedPrimary.commonContext, CommonBaseContext.context,
        BaseContextAssembly.nativeContext, BaseContextAssembly.context, BaseContextAssembly.base,
        BaseContextAssembly.radialBase, BaseContextAssembly.frequencyBase,
        BaseContextAssembly.axialBase,
        BaseContextAssembly.physicalPoint, BaseContextAssembly.slowCoordinates_apply,
        pointDeck, Prod.add_def, add_zero]
  · -- The mean of the state is invariant.
      intro z hz
      have hr := H.primitives.mean.radial.periodic n z.1 z.2.1 hz z.2.2 k
      have ha := H.primitives.mean.angular.periodic n z.1 z.2.1 hz z.2.2 k
      have hz' := H.primitives.mean.axial.periodic n z.1 z.2.1 hz z.2.2 k
      dsimp only at hr ha hz'
      have hd : z + pointDeck k = (z.1, (z.2.1, z.2.2 + TorusAverages.latticePoint k)) := by
        simp only [pointDeck, Prod.add_def, add_zero]
      simp only [stateMean, hd, TorusAverages.latticePoint]
      rw [hr, ha, hz']
  · -- The phase of the stored block is invariant.
      rw [← (H.carrier l).phase]
      intro z _
      change (SelectedPrimary.chartCoefficients l.2 l.1).phase n (z + pointDeck k, 0) =
        (SelectedPrimary.chartCoefficients l.2 l.1).phase n (z, 0)
      simpa only [SelectedPrimaryCoherence.chartDeck, pointDeck, Prod.add_def, add_zero] using
        SelectedPrimaryCoherence.chart_phase_periodic l.2 l.1 n hn k (z, 0)
  · intro i
    rw [H.aliasCoefficients l]
    exact CoefficientsTranslation.zero

/-- A residual source invariant under the deck translations gives a periodic source of the
particular copies. -/
private theorem copies_source_periodicAt {l : Index B N0} {j : ℤ} {n : ℕ}
    (hs : ∀ k, TranslationOn SelectedInitialization.geometry.domain (pointDeck k)
      (ParticularWaveAssembly.residualSource (SelectedPrimary.commonContext B) x.state
        (x.coefficients.blocks l) (x.coefficients.gaussian l)
        (x.coefficients.aliasCoefficients l) j n))
    (z : SelectedWaveRegularity.ParticularSpace)
    (hz : z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion) :
    CommonCoverSolve.PeriodicAt ((copies x l j).source n) z.1 := by
  intro Y k
  rw [copies_source, copies_source]
  have hh := hs k (z.1.1.1, (z.1.1.2, Y)) hz.1
  simp only [pointDeck, Prod.add_def, add_zero] at hh
  exact hh

include H in
/-- The source periodicity required by the particular-copy solver, on all bands. On
unordered bands the source vanishes by hypothesis `hzero`. -/
theorem copies_source_periodic (h : Periodic x)
    (hzero : ∀ l n, ¬SelectedWaveRegularityData.Ordered l n → ∀ j z,
      z ∈ SelectedInitialization.geometry.domain →
      ParticularWaveAssembly.residualSource (SelectedPrimary.commonContext B) x.state
        (x.coefficients.blocks l) (x.coefficients.gaussian l)
        (x.coefficients.aliasCoefficients l) j n z = 0)
    (l : Index B N0) (j : ℤ) (n : ℕ) (z : SelectedWaveRegularity.ParticularSpace)
    (hz : z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion) :
    CommonCoverSolve.PeriodicAt ((copies x l j).source n) z.1 := by
  refine copies_source_periodicAt (fun k ↦ ?_) z hz
  by_cases hn : SelectedWaveRegularityData.Ordered l n
  · exact source_ordered H h l n hn j k
  · intro y hy
    have hd : y + pointDeck k ∈ SelectedInitialization.geometry.domain := by
      change (y + pointDeck k).2.1 ∈ SelectedPrimary.standardRegion.carrier
      simp only [pointDeck, Prod.add_def, add_zero]
      exact hy
    rw [hzero l n hn j (y + pointDeck k) hd, hzero l n hn j y hy]

include H in
/-- One correction cycle preserves periodicity. The source periodicity needed by both
wave constructions is derived from the incoming coefficients. -/
theorem periodic_step (h : Periodic x) :
    Periodic (x.step (SelectedCycleParameters.fixedParameters B N0)
      (SelectedPrimary.commonContext B)) := by
  have hp (l : Index B N0) n (hn : SelectedWaveRegularityData.Ordered l n) k :=
    SelectedWaveCoefficientPeriodicity.particular_coefficients x.coefficients
      (SelectedPrimary.commonContext B) x.state l n hn k (H.carrier l)
      (fun j _ z hz ↦ copies_source_periodicAt (fun k ↦ source_ordered H h l n hn j k) z hz)
  have hs (l : Index B N0) n (hn : SelectedWaveRegularityData.Ordered l n) k :=
    SelectedWaveCoefficientPeriodicity.signed_coefficients x.coefficients
      (SelectedPrimary.commonContext B) x.state l n hn k
  -- The mean and alias updates do not touch the stored coefficients.
  exact
    { velocity := fun l n hn k i ↦ ((h.velocity l n hn k i).add ((hp l n hn k).1 i)).add
        ((hs l n hn k).1 i)
      pressure := fun l n hn k ↦ ((h.pressure l n hn k).add (hp l n hn k).2.1).add
        (hs l n hn k).2.1
      gaussian := fun l n hn k i ↦ ((h.gaussian l n hn k i).add ((hp l n hn k).2.2 i)).add
        ((hs l n hn k).2.2 i) }

end CurrentSource

end NavierStokes.SelectedCyclePeriodicity
