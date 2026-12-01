/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Construction
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# The angular mean equation along the correction cycle

The azimuthal mean equation is the first row of (8.3) in Section 8.1, and the correction cycle
is that of Proposition 9.6 (Section 9.3). Each cycle step keeps the stored oscillation
divergence free, periodic and of zero angular mean, and the angular mean identity passes to the
next state. The analytic inputs are regularity of the harmonic coefficients and of the stream
reconstructions, collected in `StepData`; incompressibility and the mean identity are
conclusions. The first section states the angular data of a state over a set and derives the
local hypotheses of the nonlinear angular-mean identity from them; the initialized state of
Proposition 9.5 and every cycle step use it.

## Main definitions

* `SelectedInitialMeanEquation.AngularData`: the angular regularity of the oscillating fields
  and errors of a state over a set.
* `BlockData`: regularity of the harmonic coefficients.
* `StepData`: the regularity inputs of one cycle step.

## Main results

* `SelectedInitialMeanEquation.meanHypotheses_of_primitive`: the local hypotheses of the
  nonlinear angular-mean identity from the primitive data and the angular data.
* `next_meanHypotheses`: a cycle step preserves the mean hypotheses.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 8.1: the first row of (8.3); Definition 9.4 and Proposition 9.6: divergence-free
  corrections and `⟨w⟩_θ = 0` in (9.7).
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.SelectedInitialMeanEquation

open Set Function Filter HarmonicCalculus
open CorrectionState CorrectionStep MeanIncrementBounds
open scoped Topology ContDiff BigOperators

/-- Points of the lifted plane carrying the mean fields. -/
abbrev Point := PressureStream.Lift Plane
/-- Points of the lifted plane together with the angle `θ`. -/
abbrev Full := Point × ℝ

/-! ## A local mean-equation interface -/

/-- Angular regularity of the oscillating fields and errors of a state over a set `V`: smoothness,
periodicity and zero angular mean of the oscillating velocity and pressure, and angular continuity
of the base and total errors. The mean coefficients and their pressure come separately from the
primitive invariant. -/
structure AngularData (V : Set Point) (u : State Point) : Prop where
  /-- Each oscillating velocity component is smooth on the cylinder over `V`. -/
  velocity_smooth : ∀ n i, ContDiffOn ℝ ∞ (fun p ↦ u.oscillation n p i)
    (HarmonicResidual.liftDomain V)
  /-- The oscillating pressure is smooth on the cylinder over `V`. -/
  pressure_smooth : ∀ n, ContDiffOn ℝ ∞ (u.oscillatoryPressure n)
    (HarmonicResidual.liftDomain V)
  /-- Each oscillating velocity component is `2π`-periodic in the angle over `V`. -/
  velocity_periodic : ∀ n i, LiftedMeanResidual.PeriodicOn V (fun p ↦ u.oscillation n p i)
  /-- The oscillating pressure is `2π`-periodic in the angle over `V`. -/
  pressure_periodic : ∀ n, LiftedMeanResidual.PeriodicOn V (u.oscillatoryPressure n)
  /-- The oscillating velocity has zero angular mean over `V`. -/
  velocity_mean_zero : ∀ n x, x ∈ V → ∀ i,
    angularAverage (fun k p ↦ u.oscillation k p i) n x = 0
  /-- The oscillating pressure has zero angular mean over `V`. -/
  pressure_mean_zero : ∀ n x, x ∈ V → angularAverage u.oscillatoryPressure n x = 0
  /-- The base error is continuous along every angular fiber over `V`. -/
  base_error_continuous : ∀ n x, x ∈ V → ∀ i,
    Continuous (fun θ : ℝ ↦ u.errors.base n (x, θ) i)
  /-- The total retained error is continuous along every angular fiber over `V`. -/
  excluded_continuous : ∀ n x, x ∈ V → ∀ i,
    Continuous (fun θ : ℝ ↦ u.errors.total n (x, θ) i)

/-- Under the primitive data and smooth oscillations, each total velocity component is smooth on the
cylinder over `V`. -/
theorem totalVelocity_smooth_of_primitive {coord a b : ℝ}
    {U : LocalSignedRequest.SlowRegion coord} {c : Context Point} {u : State Point}
    (HP : MeanStateRegularity.PrimitiveData U a b c u)
    {V : Set Point} (hsub : V ⊆ LocalRankDefect.positiveDomain U.carrier)
    (hw : ∀ n i, ContDiffOn ℝ ∞ (fun p ↦ u.oscillation n p i)
      (HarmonicResidual.liftDomain V)) (n : ℕ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun p ↦ u.totalVelocity c n p i) (HarmonicResidual.liftDomain V) := by
  have hs : V ⊆ PhysicalMeanDomain.slowDomain U.carrier := fun _ hx ↦ (hsub hx).2
  have hb := LiftedMeanResidual.liftScalar_smooth (LiftedMeanResidual.tripleVector_smooth
    (GaugeDebtIncrement.smoothTriple_mono HP.base.smooth hsub) n i)
  have hm := LiftedMeanResidual.liftScalar_smooth (LiftedMeanResidual.tripleVector_smooth
    (GaugeDebtIncrement.smoothTriple_mono HP.mean.regular.smooth hs) n i)
  rw [LiftedMeanResidual.totalVelocity_eq]
  exact hb.add (hm.add (hw n i))

/-- The local hypotheses of the nonlinear angular-mean identity follow from the primitive data, the
angular regularity `AngularData`, a divergence-free base and a divergence-free oscillation. -/
theorem meanHypotheses_of_primitive {coord : ℝ} {U : LocalSignedRequest.SlowRegion coord}
    {g : VariableGaugeMean.GaugeData Plane} {c : Context Point} {u : State Point}
    (HP : MeanStateRegularity.PrimitiveData U g.radial.inner g.radial.outer c u)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength coord)
    (hfixed : (VariableGaugeMean.reconstructState g c u).pressure = u.pressure)
    {V : Set Point} (hV : IsOpen V) (hsub : V ⊆ LocalRankDefect.positiveDomain U.carrier)
    (HA : AngularData V u)
    (hbase : ∀ n p, p ∈ HarmonicResidual.liftDomain V →
      LiftedMeanResidual.realDivergence (LiftedMeanResidual.liftScalar c.operators.radius)
        (LiftedMeanResidual.radialDirection c n) HarmonicResidual.angularDirection
        (LiftedMeanResidual.axialDirection c n) (LiftedMeanResidual.baseLift c n) p = 0)
    (hdiv : ∀ n p, p ∈ HarmonicResidual.liftDomain V → fullDivergence c u n p = 0) :
    LiftedMeanResidual.MeanHypotheses V c u := by
  have hs : V ⊆ PhysicalMeanDomain.slowDomain U.carrier := fun _ hx ↦ (hsub hx).2
  refine ⟨hV, ?_, ?_, HP.operators.regular.radialProfile.mono hsub,
    GaugeDebtIncrement.smoothTriple_mono HP.base.smooth hsub,
    GaugeDebtIncrement.smoothTriple_mono HP.mean.regular.smooth hs,
    fun n ↦ ((HP.pressure ha hd hell hfixed).smooth n).mono hs,
    HA.velocity_smooth, HA.pressure_smooth, HA.velocity_periodic, HA.pressure_periodic,
    HA.velocity_mean_zero, HA.pressure_mean_zero, hbase, hdiv,
    HA.base_error_continuous, HA.excluded_continuous⟩
  · rw [HP.operators.regular.radius_eq]
    exact contDiffOn_fst
  · intro x hx
    rw [HP.operators.regular.radius_eq]
    exact (hsub hx).1.ne'

section LocalMeanStages

variable {coord : ℝ} {U : LocalSignedRequest.SlowRegion coord}
    {g : VariableGaugeMean.GaugeData Plane} {c : Context Point} {u : State Point}

/-- The temporal mean increment (8.20) is divergence-free in the mean on the carrier. -/
private theorem temporalIncrement_meanDivergence_zero_local
    (HP : MeanStateRegularity.PrimitiveData U g.radial.inner g.radial.outer c u)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength coord)
    (hfixed : (VariableGaugeMean.reconstructState g c u).pressure = u.pressure)
    (htime : ℝ) (index : ℕ → ℕ) (axial slowTime : Plane × Plane)
    (temporal : Plane)
    (hcompat : c.operators = graphOperators g.radial c.operators.epsilon c.operators.fastCoefficient
      axial slowTime temporal)
    (n : ℕ) {x : Point} (hx : x.2.1 ∈ U.carrier) (hr : x.1 ≠ 0) :
    meanDivergence c (VariableGaugeMean.temporalIncrementState g htime index axial c u) n x =
        0 := by
  rw [meanDivergence_eq_graph g.radial c.operators.epsilon c.operators.fastCoefficient
    axial slowTime temporal c hcompat]
  have hz := HP.axial_reconstructed ha hd hell hfixed
  exact VariableGaugeMean.temporalIncrementState_divergence_zero U g ha hd hell c u
    htime index axial n (hz.smooth n) (hz.periodic n) (hz.supported n) hx hr

/-- The rank increment of the five-equation correction (8.25) is divergence-free in the mean on the
carrier. -/
private theorem rankIncrement_meanDivergence_zero_local {r : RankData Plane}
    (hg : LocalRankDefect.RankGeometry g r U.carrier c u)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength coord)
    (axial slowTime : Plane × Plane) (temporal : Plane)
    (hcompat : c.operators = graphOperators g.radial c.operators.epsilon c.operators.fastCoefficient
      axial slowTime temporal)
    (n : ℕ) {x : Point} (hx : x.2.1 ∈ U.carrier) (hr : x.1 ≠ 0) :
    meanDivergence c (VariableGaugeMean.rankIncrementState g r axial c u) n x = 0 := by
  rw [meanDivergence_eq_graph g.radial c.operators.epsilon c.operators.fastCoefficient
    axial slowTime temporal c hcompat]
  have hf := MeanStageRegularity.rankDesired_moving hg hell
  simpa only [VariableGaugeMean.rankIncrementState, VariableGaugeMean.rankPotential, hell] using
    VariableGaugeMean.stream_divergence_zero U hg.primitive_inner_pos g.radial.inner_lt_outer
      hg.exponent_pos (g.radial.frequency n) g.radial.radialDirection
        (c.operators.epsilon n • axial)
      (hf.smooth n) (hf.supported n) hx hr

/-- The temporal mean update leaves the full divergence of the state unchanged. -/
theorem temporalStage_fullDivergence_local
    (HP : MeanStateRegularity.PrimitiveData U g.radial.inner g.radial.outer c u)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength coord)
    (hfixed : (VariableGaugeMean.reconstructState g c u).pressure = u.pressure)
    (htime : ℝ) (index : ℕ → ℕ) (axial slowTime : Plane × Plane)
    (temporal : Plane)
    (hcompat : c.operators = graphOperators g.radial c.operators.epsilon c.operators.fastCoefficient
      axial slowTime temporal)
    (n : ℕ) {x : Point} (hx : x.2.1 ∈ U.carrier) (hr : x.1 ≠ 0) (θ : ℝ)
    (hu : ∀ i, DifferentiableAt ℝ (fun y ↦ u.totalVelocity c n y i) (x, θ)) :
    fullDivergence c (VariableGaugeMean.temporalStageState g htime index axial c u) n (x, θ) =
      fullDivergence c u n (x, θ) := by
  change fullDivergence c (u.addIncrement
    (VariableGaugeMean.temporalIncrementState g htime index axial c u) 0 0 0
      ⟨0, 0, VariableGaugeMean.temporalAliasState g htime index c u⟩) n (x, θ) = _
  rw [meanAddition_fullDivergence (PhysicalMeanDomain.slowDomain_open U.isOpen) c u _ _ _ _
    (MeanStageRegularity.temporalIncrement_moving HP ha hd hell hfixed htime index
      axial).regular.smooth
    n hx θ hu, temporalIncrement_meanDivergence_zero_local HP ha hd hell hfixed
      htime index axial slowTime temporal hcompat n hx hr, add_zero]

/-- The rank update leaves the full divergence of the state unchanged. -/
theorem rankStage_fullDivergence_local {r : RankData Plane}
    (hg : LocalRankDefect.RankGeometry g r U.carrier c u)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength coord)
    (axial slowTime : Plane × Plane) (temporal : Plane)
    (hcompat : c.operators = graphOperators g.radial c.operators.epsilon c.operators.fastCoefficient
      axial slowTime temporal)
    (n : ℕ) {x : Point} (hx : x.2.1 ∈ U.carrier) (hr : x.1 ≠ 0) (θ : ℝ)
    (hu : ∀ i, DifferentiableAt ℝ (fun y ↦ u.totalVelocity c n y i) (x, θ)) :
    fullDivergence c (VariableGaugeMean.rankStageState g r axial c u) n (x, θ) =
      fullDivergence c u n (x, θ) := by
  change fullDivergence c (u.addIncrement
    (VariableGaugeMean.rankIncrementState g r axial c u) 0 0 0 ExcludedErrors.zero) n (x, θ) = _
  rw [meanAddition_fullDivergence (PhysicalMeanDomain.slowDomain_open U.isOpen) c u _ _ _ _
    (MeanStageRegularity.rankIncrement_moving hg hell axial).regular.smooth n hx θ hu,
    rankIncrement_meanDivergence_zero_local hg hell axial slowTime temporal hcompat n hx hr,
    add_zero]

end LocalMeanStages

end NavierStokes.SelectedInitialMeanEquation

namespace NavierStokes.CycleMeanEquation

open Set Function Filter MeasureTheory
open CorrectionState CorrectionStep MeanIncrementBounds
open HarmonicCalculus HarmonicFields HarmonicMeanInteraction HarmonicWaveInteraction
open scoped Topology ContDiff BigOperators

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Local regularity of the finite harmonic coefficients. -/
structure BlockData (V : Set D) (b : HarmonicBlock D) : Prop where
  /-- Every band phase is smooth on the region. -/
  phase : ∀ n, ContDiffOn ℝ ∞ (b.phase n) V
  /-- Every velocity coefficient of every band is smooth on the region. -/
  velocity : ∀ n i, HarmonicResidual.SmoothCoefficients V (b.velocity n i)
  /-- Every band pressure coefficient is smooth on the region. -/
  pressure : ∀ n, HarmonicResidual.SmoothCoefficients V (b.pressure n)

/-- Each oscillation component of a regular harmonic block is smooth on the cylinder. -/
theorem BlockData.oscillation {V : Set D} {b : HarmonicBlock D} (H : BlockData V b)
    (n : ℕ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun x ↦ b.oscillation n x i) (HarmonicResidual.liftDomain V) :=
  Complex.reCLM.contDiff.comp_contDiffOn
    (HarmonicResidual.field_smoothOn (H.velocity n i) (H.phase n) _ _)

/-- The oscillatory pressure of a regular harmonic block is smooth on the cylinder. -/
theorem BlockData.oscillatoryPressure {V : Set D} {b : HarmonicBlock D} (H : BlockData V b)
    (n : ℕ) : ContDiffOn ℝ ∞ (b.oscillatoryPressure n) (HarmonicResidual.liftDomain V) :=
  Complex.reCLM.contDiff.comp_contDiffOn
    (HarmonicResidual.field_smoothOn (H.pressure n) (H.phase n) _ _)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Each oscillation component of a harmonic block is periodic in the angle. -/
private theorem block_oscillation_periodic (V : Set D) (b : HarmonicBlock D) (n : ℕ) (i : Fin 3) :
    LiftedMeanResidual.PeriodicOn V (fun x ↦ b.oscillation n x i) := by
  intro x _ θ
  exact congrArg Complex.re (field_angular_periodic (b.velocity n i) (b.frequency n)
    (b.phase n) (b.angularFrequency n) x θ)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The oscillatory pressure of a harmonic block is periodic in the angle. -/
private theorem block_pressure_periodic (V : Set D) (b : HarmonicBlock D) (n : ℕ) :
    LiftedMeanResidual.PeriodicOn V (b.oscillatoryPressure n) := by
  intro x _ θ
  exact congrArg Complex.re (field_angular_periodic (b.pressure n) (b.frequency n)
    (b.phase n) (b.angularFrequency n) x θ)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The oscillatory pressure of a harmonic block is continuous in the angle. -/
private theorem block_pressure_continuous (b : HarmonicBlock D) (n : ℕ) (x : D) :
    Continuous (fun θ ↦ b.oscillatoryPressure n (x, θ)) :=
  Complex.continuous_re.comp (field_angular_continuous (b.pressure n) (b.frequency n)
    (b.phase n) (b.angularFrequency n) x)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- A harmonic block with no zero mode and nonzero angular frequencies has pressure of zero angular
mean. -/
private theorem block_pressure_mean_zero (b : HarmonicBlock D)
    (hz : ∀ n, b.pressure n 0 = 0) (hk : ∀ n, b.angularFrequency n ≠ 0)
    (n : ℕ) (x : D) : angularAverage b.oscillatoryPressure n x = 0 := by
  change HarmonicResidual.realAngularMean (fun θ ↦
    (field (b.pressure n) (b.frequency n) (b.phase n) (b.angularFrequency n) (x, θ)).re) = 0
  rw [HarmonicResidual.realAngularMean_field _ _ _ (hk n), hz]
  rfl

/-- The real and complex cylindrical divergence operators agree on
the real-valued components, including their Fréchet derivatives. -/
private theorem ofReal_realDivergence (R : D × ℝ → ℝ) (Vr Vθ Vz : D × ℝ → D × ℝ)
    {v : D × ℝ → Fin 3 → ℝ} {x : D × ℝ}
    (hv : ∀ i, DifferentiableAt ℝ (fun y ↦ v y i) x) :
    (LiftedMeanResidual.realDivergence R Vr Vθ Vz v x : ℂ) =
      cylindricalDivergence R Vr Vθ Vz (fun y i ↦ (v y i : ℂ)) x := by
  have hd (V : D × ℝ → D × ℝ) (i : Fin 3) :
      along V (fun y ↦ (v y i : ℂ)) x = ((along V (fun y ↦ v y i) x : ℝ) : ℂ) := by
    exact LinearWaveResidual.along_map Complex.ofRealCLM V (hv i)
  simp only [LiftedMeanResidual.realDivergence, cylindricalDivergence, hd, Complex.ofReal_add,
    Complex.ofReal_div, Complex.real_smul]
  push_cast
  ring

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The single mode of the zero harmonic vanishes. -/
private theorem singleMode_zero {b : HarmonicBlock D} (hz : ZeroMode b) (n : ℕ) :
    singleMode b 0 n = 0 := by
  have he := amplitude_zero hz n
  ext x i
  simp only [singleMode, HarmonicResidual.vectorField, field, evaluate_single]
  change amplitude b 0 n x.1 i * _ = 0
  rw [he]
  simp

/-- A regular harmonic block with no zero mode, nonzero angular frequencies and solenoidal modes
has divergence-free oscillation. -/
private theorem block_divergence_zero {s : WeightedClasses.StripData D} {c : Context D}
    {b : HarmonicBlock D} (H : BlockData s.domain b) (hz : ZeroMode b)
    (hk : ∀ n, b.angularFrequency n ≠ 0) (hs : ModeSolenoidal s c b)
    (n : ℕ) {x : D × ℝ} (hx : x ∈ HarmonicResidual.liftDomain s.domain) :
    LiftedMeanResidual.realDivergence (LiftedMeanResidual.liftScalar c.operators.radius)
      (LiftedMeanResidual.radialDirection c n) HarmonicResidual.angularDirection
      (LiftedMeanResidual.axialDirection c n) (b.oscillation n) x = 0 := by
  let g := HarmonicResidual.contextFrame c n
  have hreg (i : Fin 3) : HarmonicResidual.SmoothCoefficients s.domain (blockAmplitude b n i) :=
    (H.velocity n i).realCoefficients
  have hsingle (j : ℤ) (θ : ℝ) :
      cylindricalDivergence (fun y ↦ g.radius y.1) (HarmonicResidual.liftDirection g.radial)
        HarmonicResidual.angularDirection (HarmonicResidual.liftDirection g.axial)
        (singleMode b j n) (x.1, θ) = 0 := by
    by_cases hj : j = 0
    · subst j
      rw [singleMode_zero hz n]
      simp [cylindricalDivergence, along]
    · exact hs j hj n (x.1, θ) hx.1
  have hc (j : ℤ) : divergenceCoefficients g (b.frequency n) (b.phase n)
      (b.angularFrequency n) (blockAmplitude b n) j x.1 = 0 := by
    have hfield : ∀ θ, field
        (AddMonoidAlgebra.single j (divergenceCoefficients g (b.frequency n) (b.phase n)
          (b.angularFrequency n) (blockAmplitude b n) j))
        (b.frequency n) (b.phase n) (b.angularFrequency n) (x.1, θ) =
        field 0 (b.frequency n) (b.phase n) (b.angularFrequency n) (x.1, θ) := by
      intro θ
      rw [← divergenceCoefficients_single, field_divergenceCoefficients s.isOpen_domain g
        (b.frequency n) (H.phase n) (b.angularFrequency n)
        (fun i ↦ AddMonoidAlgebra.single j (blockAmplitude b n i j))
        (fun i ↦ smoothCoefficients_single (hreg i j) j) (show (x.1, θ) ∈
          HarmonicResidual.liftDomain s.domain from ⟨hx.1, mem_univ θ⟩),
        HarmonicResidual.field_zero]
      exact hsingle j θ
    have he := coefficient_eq_of_field_eq_at _ 0 (b.frequency n) (b.phase n) (hk n) j x.1 hfield
    simpa only [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero, Finsupp.single_eq_same,
      Finsupp.zero_apply, Pi.zero_apply] using he
  have hfield : HarmonicResidual.vectorField (blockAmplitude b n)
      (b.frequency n) (b.phase n) (b.angularFrequency n) =
      fun y i ↦ (b.oscillation n y i : ℂ) := by
    ext y i
    exact HarmonicResidual.field_realCoefficients _ _ _ _ _
  have hdiv := field_divergenceCoefficients s.isOpen_domain g (b.frequency n) (H.phase n)
    (b.angularFrequency n) (blockAmplitude b n) hreg hx
  rw [hfield, WaveStateRegularity.field_eq_zero_of_coefficients _ _ _ _ _ hc] at hdiv
  apply Complex.ofReal_eq_zero.mp
  rw [ofReal_realDivergence _ _ _ _ (fun i ↦
    ((H.oscillation n i).contDiffAt ((HarmonicResidual.liftDomain_open
      s.isOpen_domain).mem_nhds hx)).differentiableAt
      (by simp))]
  exact hdiv.symm

/-- The real divergence of a finite sum of fields is the sum of the divergences. -/
private theorem realDivergence_sum {ι : Type} (J : Finset ι)
    (R : D × ℝ → ℝ) (Vr Vθ Vz : D × ℝ → D × ℝ)
    (v : ι → D × ℝ → Fin 3 → ℝ) {x : D × ℝ}
    (hv : ∀ j ∈ J, ∀ i, DifferentiableAt ℝ (fun y ↦ v j y i) x) :
    LiftedMeanResidual.realDivergence R Vr Vθ Vz (fun y i ↦ ∑ j ∈ J, v j y i) x =
      ∑ j ∈ J, LiftedMeanResidual.realDivergence R Vr Vθ Vz (v j) x := by
  simp only [LiftedMeanResidual.realDivergence,
    ParticularWaveAssembly.along_finset_sum J Vr _ (fun j hj ↦ hv j hj 0),
    ParticularWaveAssembly.along_finset_sum J Vθ _ (fun j hj ↦ hv j hj 1),
    ParticularWaveAssembly.along_finset_sum J Vz _ (fun j hj ↦ hv j hj 2),
    Finset.sum_div, Finset.sum_add_distrib]

/-- A finite sum of solenoidal harmonic blocks is divergence free on the cylinder. -/
private theorem fieldSum_divergence_zero {ι : Type} {s : WeightedClasses.StripData D}
    {c : Context D} (labels : ℕ → Finset ι) (b : ι → HarmonicBlock D)
    (H : ∀ l, BlockData s.domain (b l)) (hz : ∀ l, ZeroMode (b l))
    (hk : ∀ l n, (b l).angularFrequency n ≠ 0) (hs : ∀ l, ModeSolenoidal s c (b l))
    (n : ℕ) {x : D × ℝ} (hx : x ∈ HarmonicResidual.liftDomain s.domain) :
    LiftedMeanResidual.realDivergence (LiftedMeanResidual.liftScalar c.operators.radius)
      (LiftedMeanResidual.radialDirection c n) HarmonicResidual.angularDirection
      (LiftedMeanResidual.axialDirection c n)
      (LabelSumBounds.fieldSum labels (fun l ↦ (b l).oscillation) n) x = 0 := by
  change LiftedMeanResidual.realDivergence _ _ _ _ (fun y i ↦ ∑ l ∈ labels n,
    (b l).oscillation n y i) x = 0
  rw [realDivergence_sum _ _ _ _ _ _ (fun l _ i ↦
    (((H l).oscillation n i).contDiffAt
      ((HarmonicResidual.liftDomain_open s.isOpen_domain).mem_nhds hx)).differentiableAt (by simp))]
  exact Finset.sum_eq_zero (fun l _ ↦ block_divergence_zero (H l) (hz l) (hk l) (hs l) n hx)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- A finite sum of harmonic block pressures has zero angular mean. -/
private theorem pressureSum_mean_zero {ι : Type} (labels : ℕ → Finset ι) (b : ι → HarmonicBlock D)
    (hz : ∀ l n, (b l).pressure n 0 = 0) (hk : ∀ l n, (b l).angularFrequency n ≠ 0)
    (n : ℕ) (x : D) :
    angularAverage (fun n y ↦ ∑ l ∈ labels n, (b l).oscillatoryPressure n y) n x = 0 := by
  change HarmonicResidual.realAngularMean (fun θ ↦
    ∑ l ∈ labels n, (b l).oscillatoryPressure n (x, θ)) = 0
  rw [HarmonicResidual.realAngularMean_sum (labels n) _
    (fun l _ ↦ block_pressure_continuous (b l) n x)]
  exact Finset.sum_eq_zero (fun l _ ↦ block_pressure_mean_zero (b l) (hz l) (hk l) n x)

/-- Regularity of the current state, the two waves and the primitive stream construction for one
cycle step. -/
structure StepData {ι : Type} {coord : ℝ} (U : LocalSignedRequest.SlowRegion coord)
    (p : CycleParameters ι) (v : CycleCoefficients ι) (c : Context Point)
      (u : State Point) : Prop where
  /-- The inner radius of the primitive gauge annulus is positive. -/
  inner_pos : 0 < p.gauge.radial.inner
  /-- The radial gauge exponent is positive. -/
  exponent_pos : 0 < p.gauge.radial.exponent
  /-- The primitive gauge length agrees with the fixed slow-chart length. -/
  length : ∀ n, p.gauge.length n = VariableGaugeMean.qLength coord
  /-- The strip domain lies in the positive radial physical domain. -/
  domain : p.strip.domain ⊆ LocalRankDefect.positiveDomain U.carrier
  /-- The starting state satisfies the primitive mean regularity conditions. -/
  primitive : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer c u
  /-- Every particular-wave covariance increment is a smooth periodic moving field. -/
  particular_covariance : ∀ i j, GaugeMomentBalances.MovingField U
    p.gauge.radial.inner p.gauge.radial.outer
    (SignedMeanGain.covarianceIncrement u.oscillation (p.particularVelocity v c u) i j)
  /-- Every signed-wave covariance increment is a smooth periodic moving field. -/
  signed_covariance : ∀ i j, GaugeMomentBalances.MovingField U
    p.gauge.radial.inner p.gauge.radial.outer
    (SignedMeanGain.covarianceIncrement (p.afterParticular v c u).oscillation
      (p.signedVelocity v c u) i j)
  /-- The starting state and context satisfy the local rank-correction geometry. -/
  rank : LocalRankDefect.RankGeometry p.gauge p.rank U.carrier c u
  /-- The mean operators admit the prescribed graph-coordinate representation. -/
  operators : ∃ slowTime : Plane × Plane, ∃ temporal : Plane,
    c.operators = graphOperators p.gauge.radial c.operators.epsilon c.operators.fastCoefficient
      p.axial slowTime temporal
  /-- Every particular harmonic block has smooth phase and coefficients. -/
  particular_regular : ∀ l, BlockData p.strip.domain (p.particularBlock v c u l)
  /-- Every signed harmonic block has smooth phase and coefficients. -/
  signed_regular : ∀ l, BlockData p.strip.domain (p.signedBlock v c u l)
  /-- Every particular harmonic block is modewise divergence-free. -/
  particular_solenoidal : ∀ l, ModeSolenoidal p.strip c (p.particularBlock v c u l)
  /-- Every signed harmonic block is modewise divergence-free. -/
  signed_solenoidal : ∀ l, ModeSolenoidal p.strip c (p.signedBlock v c u l)
  /-- Every angular carrier frequency is nonzero. -/
  angular : ∀ l n, (v.blocks l).angularFrequency n ≠ 0
  /-- Each signed block has the same carrier as its input block. -/
  signed_carrier : ∀ l, LabelSumBounds.SameCarrier (v.blocks l) (p.signedBlock v c u l)

/-- The particular wave block has no zero pressure mode. -/
private theorem particular_pressure_zero {ι : Type} (p : CycleParameters ι)
    (v : CycleCoefficients ι) (c : Context Point) (u : State Point) (l : ι) (n : ℕ) :
    (p.particularBlock v c u l).pressure n 0 = 0 := by
  ext x
  exact congrFun ((ParticularWaveAssembly.assembledBlock_zero _ _ _ _ _ _).2 n) (cycleAssoc x)

/-- The gauge wave stage adds the divergence of the new wave `w` to the full divergence. -/
private theorem gaugeWaveStage_divergence (g : VariableGaugeMean.GaugeData Plane)
    (c : Context Point) (u : State Point) (w : Oscillation Point) (q : OscillatoryScalar Point)
    (e : ExcludedErrors Point) (n : ℕ) (x : Point × ℝ)
    (hu : ∀ i, DifferentiableAt ℝ (fun y ↦ u.totalVelocity c n y i) x)
    (hw : ∀ i, DifferentiableAt ℝ (fun y ↦ w n y i) x) :
    fullDivergence c (gaugeWaveStage g c u w q e) n x = fullDivergence c u n x +
      LiftedMeanResidual.realDivergence (LiftedMeanResidual.liftScalar c.operators.radius)
        (LiftedMeanResidual.radialDirection c n) HarmonicResidual.angularDirection
        (LiftedMeanResidual.axialDirection c n) (w n) x := by
  have hz : meanLift (zeroTriple : Triple Point) = 0 := by
    ext n y i
    fin_cases i <;> rfl
  have hi (i : Fin 3) : DifferentiableAt ℝ
      (fun y ↦ meanLift (zeroTriple : Triple Point) n y i + w n y i) x := by
    simpa only [hz, Pi.zero_apply, zero_add] using hw i
  have he := fullDivergence_update c u zeroTriple 0 w q e n x hu hi
  change fullDivergence c (u.addIncrement zeroTriple 0 w q e) n x = _
  simp only [hz, Pi.zero_apply, zero_add] at he
  exact he

/-- The excluded errors of the next state are the old ones plus the two Gaussian errors and the new
axisymmetric remainders. -/
private theorem next_errors_total {ι : Type} (p : CycleParameters ι) (v : CycleCoefficients ι)
    (c : Context Point) (u : State Point) :
    (p.next v c u).errors.total = u.errors.total + p.particularGaussian v c u +
      p.signedGaussian v c u + (fun n x ↦ p.nextAxisymmetricAlias v c u 0 n x.1) := by
  unfold ExcludedErrors.total
  rw [p.next_base_error, p.next_gaussian_error, p.next_alias_lift]
  ext n x i
  simp only [Pi.add_apply]
  ring

namespace StepData

variable {ι : Type} {coord : ℝ} {U : LocalSignedRequest.SlowRegion coord}
    {p : CycleParameters ι} {v : CycleCoefficients ι} {c : Context Point} {u : State Point}
    (H : StepData U p v c u)

include H

/-- The signed wave block has nonzero angular frequencies. -/
theorem signed_angular (l : ι) (n : ℕ) :
    (p.signedBlock v c u l).angularFrequency n ≠ 0 := by
  rw [(H.signed_carrier l).angular]
  exact H.angular l n

/-- The particular wave velocity is smooth on the cylinder. -/
theorem particular_smooth (n : ℕ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun x ↦ p.particularVelocity v c u n x i)
      (HarmonicResidual.liftDomain p.strip.domain) :=
  ContDiffOn.sum (fun l _ ↦ (H.particular_regular l).oscillation n i)

/-- The signed wave velocity is smooth on the cylinder. -/
private theorem signed_smooth (n : ℕ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun x ↦ p.signedVelocity v c u n x i)
      (HarmonicResidual.liftDomain p.strip.domain) :=
  ContDiffOn.sum (fun l _ ↦ (H.signed_regular l).oscillation n i)

omit H in
/-- The next oscillation is periodic in the angle when the current one is. -/
theorem next_oscillation_periodic
    (hu : ∀ n i, LiftedMeanResidual.PeriodicOn p.strip.domain (fun x ↦ u.oscillation n x i))
    (n : ℕ) (i : Fin 3) :
    LiftedMeanResidual.PeriodicOn p.strip.domain (fun x ↦ (p.next v c u).oscillation n x i) := by
  rw [p.next_oscillation]
  intro x hx θ
  change u.oscillation n (x, θ + _) i + (∑ l ∈ v.labels n,
    (p.particularBlock v c u l).oscillation n (x, θ + _) i) + (∑ l ∈ v.labels n,
    (p.signedBlock v c u l).oscillation n (x, θ + _) i) = _
  have hux := hu n i x hx θ
  change u.oscillation n (x, θ + LiftedMeanResidual.period) i = u.oscillation n (x, θ) i at hux
  rw [hux]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl (fun l _ ↦ block_oscillation_periodic _ _ n i x hx θ)
  · exact Finset.sum_congr rfl (fun l _ ↦ block_oscillation_periodic _ _ n i x hx θ)

omit H in
/-- The next oscillatory pressure is periodic in the angle when the current one is. -/
private theorem next_pressure_periodic
    (hu : ∀ n, LiftedMeanResidual.PeriodicOn p.strip.domain (u.oscillatoryPressure n)) (n : ℕ) :
    LiftedMeanResidual.PeriodicOn p.strip.domain ((p.next v c u).oscillatoryPressure n) := by
  rw [p.next_oscillatoryPressure]
  intro x hx θ
  change u.oscillatoryPressure n (x, θ + _) + (∑ l ∈ v.labels n,
    (p.particularBlock v c u l).oscillatoryPressure n (x, θ + _)) + (∑ l ∈ v.labels n,
    (p.signedBlock v c u l).oscillatoryPressure n (x, θ + _)) = _
  rw [hu n x hx θ]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl (fun l _ ↦ block_pressure_periodic _ _ n x hx θ)
  · exact Finset.sum_congr rfl (fun l _ ↦ block_pressure_periodic _ _ n x hx θ)

/-- The next oscillation has zero angular mean when the current one does. -/
private theorem next_oscillation_mean_zero
    (hu : ∀ n i, ContDiffOn ℝ ∞ (fun x ↦ u.oscillation n x i)
      (HarmonicResidual.liftDomain p.strip.domain))
    (hz : ∀ n x, x ∈ p.strip.domain → ∀ i,
      angularAverage (fun k y ↦ u.oscillation k y i) n x = 0)
    (n : ℕ) {x : Point} (hx : x ∈ p.strip.domain) (i : Fin 3) :
    angularAverage (fun k y ↦ (p.next v c u).oscillation k y i) n x = 0 := by
  have huc := Core.ParameterIntegral.continuous_slice (hu n i).continuousOn hx
  have hpc : Continuous (fun θ ↦ p.particularVelocity v c u n (x, θ) i) :=
    LabelSumBounds.fieldSum_angularContinuous v.labels
    (fun l ↦ (p.particularBlock v c u l).oscillation)
      (fun _ ↦ LabelSumBounds.block_angularContinuous _) n x i
  have hsc : Continuous (fun θ ↦ p.signedVelocity v c u n (x, θ) i) :=
    LabelSumBounds.fieldSum_angularContinuous v.labels
    (fun l ↦ (p.signedBlock v c u l).oscillation)
      (fun _ ↦ LabelSumBounds.block_angularContinuous _) n x i
  have hpz : angularMeanVector (p.particularVelocity v c u) n x i = 0 :=
    congrFun (congrFun (congrFun (fieldSum_angularMean_zero v.labels
    (p.particularBlock v c u) (p.particularBlock_zero v c u) H.angular) n) x) i
  have hsz : angularMeanVector (p.signedVelocity v c u) n x i = 0 :=
    congrFun (congrFun (congrFun (fieldSum_angularMean_zero v.labels
    (p.signedBlock v c u) (fun l ↦ (p.signed l).exactBlock_zero _ _) H.signed_angular) n) x) i
  rw [p.next_oscillation]
  change HarmonicResidual.realAngularMean (fun θ ↦
    (u.oscillation n (x, θ) i + p.particularVelocity v c u n (x, θ) i) +
      p.signedVelocity v c u n (x, θ) i) = 0
  rw [HarmonicResidual.realAngularMean_add (huc.fun_add hpc) hsc,
    HarmonicResidual.realAngularMean_add huc hpc]
  change angularAverage (fun k y ↦ u.oscillation k y i) n x +
    angularMeanVector (p.particularVelocity v c u) n x i +
    angularMeanVector (p.signedVelocity v c u) n x i = 0
  rw [hz n x hx i, hpz, hsz]
  norm_num

/-- The next oscillatory pressure has zero angular mean when the current one does. -/
private theorem next_pressure_mean_zero
    (hu : ∀ n, ContDiffOn ℝ ∞ (u.oscillatoryPressure n)
      (HarmonicResidual.liftDomain p.strip.domain))
    (hz : ∀ n x, x ∈ p.strip.domain → angularAverage u.oscillatoryPressure n x = 0)
    (n : ℕ) {x : Point} (hx : x ∈ p.strip.domain) :
    angularAverage (p.next v c u).oscillatoryPressure n x = 0 := by
  have huc := Core.ParameterIntegral.continuous_slice (hu n).continuousOn hx
  have hpc : Continuous (fun θ ↦ p.particularPressure v c u n (x, θ)) :=
    continuous_finsetSum (v.labels n) (fun l _ ↦
    block_pressure_continuous (p.particularBlock v c u l) n x)
  have hsc : Continuous (fun θ ↦ p.signedPressure v c u n (x, θ)) :=
    continuous_finsetSum (v.labels n) (fun l _ ↦
    block_pressure_continuous (p.signedBlock v c u l) n x)
  rw [p.next_oscillatoryPressure]
  change HarmonicResidual.realAngularMean (fun θ ↦
    (u.oscillatoryPressure n (x, θ) + p.particularPressure v c u n (x, θ)) +
      p.signedPressure v c u n (x, θ)) = 0
  rw [HarmonicResidual.realAngularMean_add (huc.fun_add hpc) hsc,
    HarmonicResidual.realAngularMean_add huc hpc]
  change angularAverage u.oscillatoryPressure n x +
    angularAverage (p.particularPressure v c u) n x +
    angularAverage (p.signedPressure v c u) n x = 0
  have hpz : angularAverage (p.particularPressure v c u) n x = 0 :=
    pressureSum_mean_zero v.labels (p.particularBlock v c u)
      (particular_pressure_zero p v c u) H.angular n x
  have hsz : angularAverage (p.signedPressure v c u) n x = 0 :=
    pressureSum_mean_zero v.labels (p.signedBlock v c u)
      (fun l n ↦ (p.signed l).exactBlock_pressure_zero p.strip (p.signedRequest v c u) n)
      H.signed_angular n x
  rw [hz n x hx, hpz, hsz]
  norm_num

omit H in
/-- The next excluded error is continuous in the angle when the current one is. -/
private theorem next_excluded_continuous
    (hu : ∀ n x, x ∈ p.strip.domain → ∀ i,
      Continuous (fun θ ↦ u.errors.total n (x, θ) i))
    (n : ℕ) {x : Point} (hx : x ∈ p.strip.domain) (i : Fin 3) :
    Continuous (fun θ ↦ (p.next v c u).errors.total n (x, θ) i) := by
  rw [next_errors_total]
  have hs := p.gaussianIncrement_angularContinuous v c u
  change Continuous (fun θ ↦ ((u.errors.total n (x, θ) i + p.particularGaussian v c u n (x, θ) i) +
    p.signedGaussian v c u n (x, θ) i) + p.nextAxisymmetricAlias v c u 0 n x i)
  exact (((hu n x hx i).add (hs.1 n x i)).add (hs.2 n x i)).add continuous_const

/-- The angular data pass from the current state to the next one. -/
private theorem next_angularData (HA : SelectedInitialMeanEquation.AngularData p.strip.domain u) :
    SelectedInitialMeanEquation.AngularData p.strip.domain (p.next v c u) := by
  refine ⟨fun n i ↦ ?_, fun n ↦ ?_,
    next_oscillation_periodic HA.velocity_periodic,
    next_pressure_periodic HA.pressure_periodic,
    fun n x hx i ↦ H.next_oscillation_mean_zero HA.velocity_smooth HA.velocity_mean_zero n hx i,
    fun n x hx ↦ H.next_pressure_mean_zero HA.pressure_smooth HA.pressure_mean_zero n hx,
    ?_, fun n x hx i ↦ next_excluded_continuous HA.excluded_continuous n hx i⟩
  · rw [p.next_oscillation]
    exact ((HA.velocity_smooth n i).add (H.particular_smooth n i)).add (H.signed_smooth n i)
  · rw [p.next_oscillatoryPressure]
    exact ((HA.pressure_smooth n).add
      (ContDiffOn.sum fun l _ ↦ (H.particular_regular l).oscillatoryPressure n)).add
      (ContDiffOn.sum fun l _ ↦ (H.signed_regular l).oscillatoryPressure n)
  · intro n x hx i
    rw [p.next_base_error]
    exact HA.base_error_continuous n x hx i

/-- A cycle step leaves the full divergence unchanged: each wave is divergence free and both
mean increments are stream reconstructions. -/
private theorem next_fullDivergence
    (hu : ∀ n i, ContDiffOn ℝ ∞ (fun x ↦ u.oscillation n x i)
      (HarmonicResidual.liftDomain p.strip.domain))
    (n : ℕ) {x : Point × ℝ} (hx : x ∈ HarmonicResidual.liftDomain p.strip.domain) :
    fullDivergence c (p.next v c u) n x = fullDivergence c u n x := by
  obtain ⟨slowTime, temporal, hop⟩ := H.operators
  have HP₁ : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer
      c (p.afterParticular v c u) :=
    H.primitive.waveStage p.gauge (p.particularVelocity v c u) (p.particularPressure v c u)
      (p.particularGaussian v c u) H.particular_covariance
  have HP₂ : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer
      c (p.afterSigned v c u) :=
    HP₁.waveStage p.gauge (p.signedVelocity v c u) (p.signedPressure v c u)
      (p.signedGaussian v c u) H.signed_covariance
  have hs₁ (k : ℕ) (i : Fin 3) : ContDiffOn ℝ ∞
      (fun y ↦ (p.afterParticular v c u).oscillation k y i)
      (HarmonicResidual.liftDomain p.strip.domain) :=
    (hu k i).add (H.particular_smooth k i)
  have hs₂ (k : ℕ) (i : Fin 3) : ContDiffOn ℝ ∞
      (fun y ↦ (p.afterSigned v c u).oscillation k y i)
      (HarmonicResidual.liftDomain p.strip.domain) :=
    (hs₁ k i).add (H.signed_smooth k i)
  have HPt : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer
      c (p.afterTemporal v c u) :=
    MeanStageRegularity.temporalStage_primitive HP₂ H.inner_pos H.exponent_pos H.length rfl
      p.timeExponent p.commonIndex p.axial
  have hst (k : ℕ) (i : Fin 3) : ContDiffOn ℝ ∞
      (fun y ↦ (p.afterTemporal v c u).oscillation k y i)
      (HarmonicResidual.liftDomain p.strip.domain) := by
    simpa only [CycleParameters.afterTemporal, VariableGaugeMean.temporalStageState,
      VariableGaugeMean.reconstructState, State.addIncrement, Pi.add_apply, Pi.zero_apply, add_zero]
      using hs₂ k i
  have hgt := MeanStageRegularity.rankGeometry_of_primitiveData HPt H.inner_pos
    p.gauge.radial.inner_lt_outer H.rank
  have hnhds := (HarmonicResidual.liftDomain_open p.strip.isOpen_domain).mem_nhds hx
  have du₀ (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ u.totalVelocity c n y i) x :=
    ((SelectedInitialMeanEquation.totalVelocity_smooth_of_primitive H.primitive H.domain hu
      n i).contDiffAt
      hnhds).differentiableAt (by simp)
  have du₁ (i : Fin 3) : DifferentiableAt ℝ
      (fun y ↦ (p.afterParticular v c u).totalVelocity c n y i) x :=
    ((SelectedInitialMeanEquation.totalVelocity_smooth_of_primitive HP₁ H.domain hs₁ n i).contDiffAt
      hnhds).differentiableAt (by simp)
  have du₂ (i : Fin 3) : DifferentiableAt ℝ
      (fun y ↦ (p.afterSigned v c u).totalVelocity c n y i) x :=
    ((SelectedInitialMeanEquation.totalVelocity_smooth_of_primitive HP₂ H.domain hs₂ n i).contDiffAt
      hnhds).differentiableAt (by simp)
  have dut (i : Fin 3) : DifferentiableAt ℝ
      (fun y ↦ (p.afterTemporal v c u).totalVelocity c n y i) x :=
    ((SelectedInitialMeanEquation.totalVelocity_smooth_of_primitive HPt H.domain hst n i).contDiffAt
      hnhds).differentiableAt (by simp)
  have hw₁ := (gaugeWaveStage_divergence p.gauge c u (p.particularVelocity v c u)
    (p.particularPressure v c u) ⟨0, p.particularGaussian v c u, 0⟩ n x du₀
    (fun i ↦ ((H.particular_smooth n i).contDiffAt hnhds).differentiableAt (by simp))).trans
    (congrArg (fullDivergence c u n x + ·) (fieldSum_divergence_zero v.labels
      (p.particularBlock v c u) H.particular_regular (p.particularBlock_zero v c u) H.angular
      H.particular_solenoidal n hx))
  have hw₂ := (gaugeWaveStage_divergence p.gauge c (p.afterParticular v c u)
    (p.signedVelocity v c u) (p.signedPressure v c u) ⟨0, p.signedGaussian v c u, 0⟩ n x du₁
    (fun i ↦ ((H.signed_smooth n i).contDiffAt hnhds).differentiableAt (by simp))).trans
    (congrArg (fullDivergence c (p.afterParticular v c u) n x + ·) (fieldSum_divergence_zero
      v.labels (p.signedBlock v c u) H.signed_regular
      (fun l ↦ (p.signed l).exactBlock_zero p.strip (p.signedRequest v c u))
      H.signed_angular H.signed_solenoidal n hx))
  rw [add_zero] at hw₁ hw₂
  have ht := SelectedInitialMeanEquation.temporalStage_fullDivergence_local HP₂ H.inner_pos
    H.exponent_pos H.length rfl p.timeExponent p.commonIndex p.axial slowTime temporal hop
    n (H.domain hx.1).2 (H.domain hx.1).1.ne' x.2 du₂
  have hr := SelectedInitialMeanEquation.rankStage_fullDivergence_local hgt H.length
    p.axial slowTime temporal hop n (H.domain hx.1).2 (H.domain hx.1).1.ne' x.2 dut
  exact hr.trans (ht.trans (hw₂.trans hw₁))

/-- A cycle step preserves `MeanHypotheses`. -/
theorem next_meanHypotheses (HM : LiftedMeanResidual.MeanHypotheses p.strip.domain c u) :
    LiftedMeanResidual.MeanHypotheses p.strip.domain c (p.next v c u) := by
  have HP := p.next_primitive v c u U H.inner_pos H.exponent_pos H.length H.primitive
    H.particular_covariance H.signed_covariance H.rank
  apply SelectedInitialMeanEquation.meanHypotheses_of_primitive HP.1 H.inner_pos H.exponent_pos
    H.length (p.next_reconstructed v c u) p.strip.isOpen_domain H.domain
    (H.next_angularData ⟨HM.oscillation_smooth, HM.oscillatoryPressure_smooth,
      HM.oscillation_periodic, HM.oscillatoryPressure_periodic, HM.oscillation_mean_zero,
      HM.oscillatoryPressure_mean_zero, HM.base_error_continuous, HM.excluded_continuous⟩)
    HM.base_divergence
  intro n x hx
  exact (H.next_fullDivergence HM.oscillation_smooth n hx).trans (HM.total_divergence n x hx)

end StepData

end NavierStokes.CycleMeanEquation
