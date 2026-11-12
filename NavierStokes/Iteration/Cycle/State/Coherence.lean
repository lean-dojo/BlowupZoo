/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Correction.Construction
import NavierStokes.Mean.Gauge.Balance.StateCoherence
import NavierStokes.Iteration.Cycle.TemporalStateCoherence
import NavierStokes.Iteration.Cycle.Rank.StateCoherence
import NavierStokes.Mean.Stage.Regularity

/-!
# Full-fiber coherence through the correction recurrence

Section 8.7 of the paper verifies that the corrections agree between charts
through (8.4), (8.23) and Lemma 6.2. The check carries through one cycle
`CorrectionStep.CycleState.step`: two band charts related by `bandChartEquiv`
stay related after pressure reconstruction, the temporal inverse, the rank
repair and the wave stages. What is compared is the physical state, that is
the mean velocity, the mean pressure and the velocity oscillation, from which
every later source is computed, together with the harmonic blocks of the
labels. The excluded errors of a state are not compared. All comparisons keep
every radial, free auxiliary and angular variable. `Geometry` fixes the
physical parameters, and `Realizes` identifies the cycle parameters with it.

## Main definitions

* `Geometry`: the fixed physical parameters of the recurrence.
* `Realizes`: the cycle parameters and context agree with a geometry.
* `LabelWavesOn`: the wave laws of the labels.
* `CycleInputOn`: the band laws of the inputs of one cycle, its state and its wave insertions.
* `CycleTransport`: the state bands of the intermediate stages.

## Main results

* `cycle_transport`: the wave laws of one cycle give its transport bands.
* `block_fields_next`: the wave laws relate the harmonic blocks of the next coefficients.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 8.7: the agreement between charts through (8.4), (8.23) and Lemma 6.2.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.CycleStateCoherence

open Set Function Filter CorrectionState CorrectionStep MeanIncrementBounds
open PhysicalResidualNaturality GaugeStateCoherence
open scoped Topology ContDiff BigOperators

/-- Fixed physical geometry of the recurrence. The radial exponent, gauge
and normalized rank coefficients are constructed from these parameters. -/
structure Geometry where
  /-- The time exponent. -/
  h : ℝ
  /-- The inner radius of the similarity gauge. -/
  inner : ℝ
  /-- The outer radius of the similarity gauge. -/
  outer : ℝ
  /-- The frequency parameter of the gauge's radial frequency. -/
  frequency : ℝ
  /-- The amplitude parameter of the shaped rank coefficient. -/
  rankAmplitude : ℝ
  /-- The parameter `lambda` of the rank data. -/
  rankShape : ℝ
  /-- The inner radius of the rank data. -/
  rankInner : ℝ
  /-- The outer radius of the rank data. -/
  rankOuter : ℝ
  /-- The inner radius of the common-base operators. -/
  operatorInner : ℝ
  /-- The outer radius of the common-base operators. -/
  operatorOuter : ℝ
  /-- The common index of every band. -/
  index : ℕ → ℕ
  /-- The temporal scaling exponent is positive. -/
  h_pos : 0 < h
  /-- The temporal scaling exponent is smaller than one half. -/
  h_lt_half : h < 1 / 2
  /-- The inner patch radius is positive. -/
  inner_pos : 0 < inner
  /-- The inner patch radius is strictly smaller than the outer radius. -/
  inner_lt_outer : inner < outer
  /-- The operator annulus has strictly ordered endpoints. -/
  operator_lt : operatorInner < operatorOuter

/-- The similarity gauge of the geometry, with radial exponent fixed by `h`. -/
noncomputable def Geometry.gauge (G : Geometry) : VariableGaugeMean.GaugeData Plane :=
  VariableGaugeMean.similarityGauge G.h (ChartScales.radialExponent G.h)
    G.inner G.outer G.frequency G.inner_lt_outer G.index

/-- The normalized rank data of the geometry. -/
noncomputable def Geometry.rank (G : Geometry) : CorrectionState.RankData Plane :=
  RankStateBounds.normalizedData (2 * G.h) (CoordinateAlgebra.A G.h)
    G.rankAmplitude G.rankShape G.rankInner G.rankOuter

/-- The common-base operators of the geometry. -/
noncomputable def Geometry.operators (G : Geometry) : MeanIncrementBounds.Operators Point :=
  CommonBaseContext.operators G.h G.index G.operatorInner G.operatorOuter G.operator_lt

/-- The cycle parameters `p` and the context `c` realize the geometry `G`: gauge, rank
coefficient, time exponent, index, axial data and operators are those of `G`. -/
structure Realizes {ι : Type} (G : Geometry) (p : CycleParameters ι)
    (c : Context Point) : Prop where
  /-- The cycle gauge is the one prescribed by the geometry. -/
  gauge : p.gauge = G.gauge
  /-- The cycle rank state is the one prescribed by the geometry. -/
  rank : p.rank = G.rank
  /-- The cycle time exponent is the geometric scaling exponent. -/
  timeExponent : p.timeExponent = G.h
  /-- The cycle uses the geometric common-index sequence. -/
  index : p.commonIndex = G.index
  /-- The cycle axial field is the constant unit axial field. -/
  axial : p.axial = ((0, 1), 0)
  /-- The equation uses the operators supplied by the geometry. -/
  operators : c.operators = G.operators

/-- Two states in bands `n` and `m` agree under the band chart equivalence on the slow domain over
`V`. -/
def StateBand (G : Geometry) (V : Set Plane) (n m k : ℕ) (u : State Point) : Prop :=
  StateOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv G.h n m k)
    (bandVelocityScale G.h n m) u u n m

/-- Two contexts in bands `n` and `m` agree under the band chart equivalence on the slow domain over
`V`. -/
def ContextBand (G : Geometry) (V : Set Plane) (n m k : ℕ) (c : Context Point) : Prop :=
  ContextOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv G.h n m k)
    (bandVelocityScale G.h n m) (bandScale n m) c c n m

/-! ## Finite label sums without equality of the two active sets -/

/-- Primitive wave transport with the velocity, pressure and excluded
Gaussian terms in their respective physical units. -/
structure WaveOn {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set D) (e : D ≃L[ℝ] E) (c l : ℝ)
    (w : Oscillation D) (p : OscillatoryScalar D) (g : Oscillation D)
    (wr : Oscillation E) (pr : OscillatoryScalar E) (gr : Oscillation E) (n m : ℕ) : Prop where
  /-- The velocity transports by the chart map with multiplier `c`. -/
  velocity : ∀ x ∈ U, ∀ theta i, w n (x, theta) i = c * wr m (e x, theta) i
  /-- The pressure transports by the chart map with multiplier `c²`. -/
  pressure : ∀ x ∈ U, ∀ theta, p n (x, theta) = (c * c) * pr m (e x, theta)
  /-- The Gaussian input transports by the chart map with multiplier `c² l`. -/
  gaussian : ∀ x ∈ U, ∀ theta i, g n (x, theta) i = (c * c * l) * gr m (e x, theta) i

/-- Wave laws for every label, with the velocity of each label vanishing on `U` in the bands
where the label is not active. The two bands may have different active sets. -/
structure LabelWavesOn {ι : Type} (U : Set Point) (e : Point ≃L[ℝ] Point) (c l : ℝ)
    (labels : ℕ → Finset ι) (b g : ι → HarmonicBlock Point) (n m : ℕ) : Prop where
  /-- Every label obeys the velocity, pressure and Gaussian transport laws. -/
  wave : ∀ i, WaveOn U e c l (b i).oscillation (b i).oscillatoryPressure (g i).oscillation
    (b i).oscillation (b i).oscillatoryPressure (g i).oscillation n m
  /-- Labels absent in the source band have zero velocity on the source domain. -/
  left_zero : ∀ i, i ∉ labels n → ∀ x ∈ U, ∀ theta, (b i).oscillation n (x, theta) = 0
  /-- Labels absent in the target band have zero velocity on the mapped domain. -/
  right_zero : ∀ i, i ∉ labels m → ∀ x ∈ U, ∀ theta, (b i).oscillation m (e x, theta) = 0

/-- The label sums of related harmonic blocks have related velocities. -/
theorem LabelWavesOn.sum {ι : Type} {U : Set Point} {e : Point ≃L[ℝ] Point} {c l : ℝ}
    {labels : ℕ → Finset ι} {b g : ι → HarmonicBlock Point} {n m : ℕ}
    (H : LabelWavesOn U e c l labels b g n m) (x : Point) (hx : x ∈ U) (theta : ℝ) (j : Fin 3) :
    LabelSumBounds.fieldSum labels (fun i ↦ (b i).oscillation) n (x, theta) j =
      c * LabelSumBounds.fieldSum labels (fun i ↦ (b i).oscillation) m (e x, theta) j := by
  have he (i : ι) := (H.wave i).velocity x hx theta j
  change ∑ i ∈ labels n, (b i).oscillation n (x, theta) j =
    c * ∑ i ∈ labels m, (b i).oscillation m (e x, theta) j
  rw [Finset.mul_sum]
  refine Finset.sum_congr_of_eq_on_inter (fun i _ hi ↦ ?_) (fun i _ hi ↦ ?_) (fun i _ _ ↦ he i)
  · rw [he i, show (b i).oscillation m (e x, theta) j = 0 from
      congrFun (H.right_zero i hi x hx theta) j, mul_zero]
  · exact (he i).symm.trans (congrFun (H.left_zero i hi x hx theta) j)

/-! ## All analytic source data come from the incoming primitive fields -/

/-- Primitive state data give the regularity of the debt used by the rank coherence. -/
theorem debtRegular_of_primitive {coord a b : ℝ} {U : LocalSignedRequest.SlowRegion coord}
    {c : Context Point} {u : State Point}
    (H : MeanStateRegularity.PrimitiveData U a b c u) (ha : 0 < a) (hab : a < b) (n : ℕ) :
    RankStateCoherence.DebtRegular U.carrier c u n := by
  have hR := H.source ha hab
  have hT := (H.angular_flux ha hab).axial
  have hZ := (H.axial_flux ha hab).axial
  exact ⟨hR.smooth n, hT.smooth n, hZ.smooth n, hR.periodic n, hT.periodic n, hZ.periodic n⟩

namespace Realizes

variable {ι : Type} {G : Geometry} {p : CycleParameters ι} {c : Context Point}

/-- The realized gauge has positive inner radius. -/
theorem inner_pos (R : Realizes G p c) : 0 < p.gauge.radial.inner := by
  rw [R.gauge]
  exact G.inner_pos

/-- The realized gauge has positive radial exponent. -/
theorem exponent_pos (R : Realizes G p c) : 0 < p.gauge.radial.exponent := by
  rw [R.gauge]
  exact ChartScales.radialExponent_pos G.h G.h_pos.le

/-- The realized gauge length is `qLength (2h)` at every band. -/
theorem length (R : Realizes G p c) (n : ℕ) :
    p.gauge.length n = VariableGaugeMean.qLength (2 * G.h) := by
  rw [R.gauge]
  rfl

/-- The realized gauges in bands `n` and `m` agree under the band rescaling. -/
theorem gauge_on (R : Realizes G p c) {V : Set Plane} (n m k : ℕ)
    (hi : G.index n + k = G.index m) (htime : ∀ s ∈ V, 0 < s.1) :
    GaugeOn V (bandScale n m) (bandSlowEquiv G.h n m).toContinuousLinearMap k
      p.gauge p.gauge n m := by
  rw [R.gauge]
  exact similarityGaugeOn G.h_pos G.h_lt_half (ChartScales.radialExponent G.h)
    G.inner G.outer G.frequency G.inner_lt_outer G.index n m k hi htime

/-- The realized axial direction transports to the rescaled axial direction of band `m`. -/
private theorem axial_on (R : Realizes G p c) (n m k : ℕ) :
    ((bandSlowEquiv G.h n m).toContinuousLinearMap.prodMap (TemporalMeanUpdate.coverMap k))
      (c.operators.epsilon n • p.axial) =
        bandScale n m • (c.operators.epsilon m • p.axial) := by
  rw [R.operators, R.axial]
  exact TemporalStateCoherence.band_axial_transport G.h n m k

/-- The realized clocks of bands `n` and `m` differ by the band velocity and length scales. -/
private theorem clock_on (R : Realizes G p c) (n m k : ℕ)
    (hi : G.index n + k = G.index m) :
    TemporalStateCoherence.clock p.timeExponent n (p.commonIndex n) * ChartScales.Tg ^ k =
      (bandVelocityScale G.h n m * bandScale n m) *
        TemporalStateCoherence.clock p.timeExponent m (p.commonIndex m) := by
  rw [R.timeExponent, R.index]
  exact TemporalStateCoherence.clock_band_transport G.h n m (G.index n) (G.index m) k hi

/-- The realized rank data of bands `n` and `m` are related by `RankOn`. -/
theorem rank_on (R : Realizes G p c) {V : Set Plane} (n m : ℕ)
    (htime : ∀ s ∈ V, 0 < s.1) :
    RankStateCoherence.RankOn V (bandSlowEquiv G.h n m) (bandScale n m)
      (bandVelocityScale G.h n m) p.rank p.rank n m := by
  rw [R.rank]
  exact RankStateCoherence.normalized_rank_on G.h_pos G.h_lt_half
    G.rankAmplitude G.rankShape G.rankInner G.rankOuter n m htime

end Realizes

/-- Primitive regularity data after the particular, signed, temporal and rank stages, together
with the rank geometry. -/
structure StagePrimitives {ι : Type} (G : Geometry) (p : CycleParameters ι)
    (v : CycleCoefficients ι) (c : Context Point) (u : State Point)
    (U : LocalSignedRequest.SlowRegion (2 * G.h)) : Prop where
  /-- The state after the particular correction has the required radial primitives. -/
  particular : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer c
    (p.afterParticular v c u)
  /-- The state after the signed correction has the required radial primitives. -/
  signed : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer c
    (p.afterSigned v c u)
  /-- The state after the temporal correction has the required radial primitives. -/
  temporal : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer c
    (p.afterTemporal v c u)
  /-- The state after the rank correction has the required radial primitives. -/
  ranked : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer c
    (p.afterRank v c u)
  /-- The state after temporal correction has the prescribed rank geometry. -/
  rankGeometry : LocalRankDefect.RankGeometry p.gauge p.rank U.carrier c (p.afterTemporal v c u)

/-- The realized geometry and primitive state data supply the primitives of every stage. -/
theorem stage_primitives {ι : Type} {G : Geometry} {p : CycleParameters ι}
    {v : CycleCoefficients ι} {c : Context Point} {u : State Point}
    {U : LocalSignedRequest.SlowRegion (2 * G.h)} (R : Realizes G p c)
    (H : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer c u)
    (hX₁ : ∀ i j, GaugeMomentBalances.MovingField U p.gauge.radial.inner p.gauge.radial.outer
      (SignedMeanGain.covarianceIncrement u.oscillation (p.particularVelocity v c u) i j))
    (hX₂ : ∀ i j, GaugeMomentBalances.MovingField U p.gauge.radial.inner p.gauge.radial.outer
      (SignedMeanGain.covarianceIncrement (p.afterParticular v c u).oscillation
        (p.signedVelocity v c u) i j))
    (hg : LocalRankDefect.RankGeometry p.gauge p.rank U.carrier c u) :
    StagePrimitives G p v c u U := by
  have H₁ := H.waveStage p.gauge (p.particularVelocity v c u) (p.particularPressure v c u)
    (p.particularGaussian v c u) hX₁
  have H₂ := H₁.waveStage p.gauge (p.signedVelocity v c u) (p.signedPressure v c u)
    (p.signedGaussian v c u) hX₂
  have H₃ := MeanStageRegularity.temporalStage_primitive H₂ R.inner_pos R.exponent_pos R.length rfl
    p.timeExponent p.commonIndex p.axial
  have Hgeom := MeanStageRegularity.rankGeometry_of_primitiveData H₃ R.inner_pos
    p.gauge.radial.inner_lt_outer hg
  have H₄ := MeanStageRegularity.rankStage_primitive H₃ Hgeom R.length p.axial
  exact ⟨H₁, H₂, H₃, H₄, Hgeom⟩

section OnePair

variable {ι : Type} {G : Geometry} {p : CycleParameters ι} {v : CycleCoefficients ι}
  {c : Context Point} {u : State Point} (R : Realizes G p c)
  {U : LocalSignedRequest.SlowRegion (2 * G.h)} {V : Set Plane}
  (hV : IsOpen V) (hsub : V ⊆ U.carrier) (n m k : ℕ)
  (hi : G.index n + k = G.index m) (hmap : MapsTo (bandSlowEquiv G.h n m) V U.carrier)
  (HC : ContextBand G V n m k c)

include R hV hsub hi hmap HC

/-- A wave stage keeps two states related: the velocity `w` is added and the pressure is
reconstructed. Only the velocity law of the wave is used. -/
theorem wave_stage_band {w g : Oscillation Point} {q : OscillatoryScalar Point}
    (H : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer c u)
    (HS : StateBand G V n m k u)
    (hX : ∀ i j, GaugeMomentBalances.MovingField U p.gauge.radial.inner p.gauge.radial.outer
      (SignedMeanGain.covarianceIncrement u.oscillation w i j))
    (HW : ∀ x ∈ PhysicalMeanDomain.slowDomain V, ∀ theta i,
      w n (x, theta) i = bandVelocityScale G.h n m * w m (bandChartEquiv G.h n m k x, theta) i) :
    StateBand G V n m k (gaugeWaveStage p.gauge c u w q ⟨0, g, 0⟩) := by
  have HP := H.waveStage p.gauge w q g hX
  have Hbefore : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer c
      (u.addIncrement zeroTriple 0 w q ⟨0, g, 0⟩) :=
    ⟨HP.operators, HP.base, HP.mean, HP.covariance, HP.virtualTheta, HP.virtualAxial⟩
  have Hadd : StateBand G V n m k (u.addIncrement zeroTriple 0 w q ⟨0, g, 0⟩) := by
    unfold StateBand at HS ⊢
    refine ⟨?_, ?_, ?_⟩
    · simpa only [State.addIncrement, updated_zeroTriple] using HS.mean
    · simpa only [State.addIncrement, add_zero] using HS.pressure
    · intro x hx theta i
      change u.oscillation n (x, theta) i + w n (x, theta) i = _
      rw [HS.oscillation x hx theta i, HW x hx theta i]
      exact (mul_add _ _ _).symm
  have hr := Hbefore.source R.inner_pos p.gauge.radial.inner_lt_outer
  have hs : VariableGaugeMean.SupportedGauge p.gauge.radial.inner p.gauge.radial.outer
      (p.gauge.length m) U.carrier ((u.addIncrement zeroTriple 0 w q ⟨0, g, 0⟩).gr c m) := by
    rw [R.length]
    exact hr.supported m
  exact GaugeStateCoherence.reconstructState_on (bandScale_pos n m) (bandSlowEquiv G.h n m) k
    hV U.isOpen hmap p.gauge p.gauge c c _ _ n m R.inner_pos R.exponent_pos
    (R.gauge_on n m k hi (fun s hs ↦ U.time_pos s (hsub hs))) Hadd HC
    (hr.smooth m) (hr.periodic m) hs

end OnePair

/-- The band laws of the inputs of one cycle: the incoming state and the per-label wave laws of
the particular and signed wave blocks computed from it. -/
structure CycleInputOn {ι : Type} (G : Geometry) (p : CycleParameters ι)
    (v : CycleCoefficients ι) (c : Context Point) (u : State Point)
    (V : Set Plane) (n m k : ℕ) : Prop where
  /-- The incoming state obeys the band transport law. -/
  state : StateBand G V n m k u
  /-- The particular wave family obeys the band-chart transport laws. -/
  particular : LabelWavesOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv G.h n m k)
    (bandVelocityScale G.h n m) (bandScale n m) v.labels
    (p.particularBlock v c u) (p.particularGaussianBlock v c u) n m
  /-- The signed wave family obeys the band-chart transport laws. -/
  signed : LabelWavesOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv G.h n m k)
    (bandVelocityScale G.h n m) (bandScale n m) v.labels
    (p.signedBlock v c u) (p.signedGaussianBlock v c u) n m

/-- State bands after the signed and temporal stages and of the next state. -/
structure CycleTransport {ι : Type} (G : Geometry) (p : CycleParameters ι)
    (v : CycleCoefficients ι) (c : Context Point) (u : State Point)
    (V : Set Plane) (n m k : ℕ) : Prop where
  /-- The state after signed correction obeys the band transport law. -/
  signed : StateBand G V n m k (p.afterSigned v c u)
  /-- The state after temporal correction obeys the band transport law. -/
  temporal : StateBand G V n m k (p.afterTemporal v c u)
  /-- The next cycle state obeys the band transport law. -/
  next : StateBand G V n m k (p.next v c u)

/-- One cycle step keeps related states related: the band laws of its inputs give the state
bands of its stages. -/
theorem cycle_transport {ι : Type} {G : Geometry} {p : CycleParameters ι}
    {v : CycleCoefficients ι} {c : Context Point} {u : State Point}
    {U : LocalSignedRequest.SlowRegion (2 * G.h)} {V : Set Plane}
    (R : Realizes G p c) (hV : IsOpen V) (hsub : V ⊆ U.carrier) (n m k : ℕ)
    (hi : G.index n + k = G.index m) (hmap : MapsTo (bandSlowEquiv G.h n m) V U.carrier)
    (HC : ContextBand G V n m k c)
    (H : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer c u)
    (hX₁ : ∀ i j, GaugeMomentBalances.MovingField U p.gauge.radial.inner p.gauge.radial.outer
      (SignedMeanGain.covarianceIncrement u.oscillation (p.particularVelocity v c u) i j))
    (hX₂ : ∀ i j, GaugeMomentBalances.MovingField U p.gauge.radial.inner p.gauge.radial.outer
      (SignedMeanGain.covarianceIncrement (p.afterParticular v c u).oscillation
        (p.signedVelocity v c u) i j))
    (hg : LocalRankDefect.RankGeometry p.gauge p.rank U.carrier c u)
    (HW : CycleInputOn G p v c u V n m k) : CycleTransport G p v c u V n m k := by
  have HP := stage_primitives R H hX₁ hX₂ hg
  have H₁ : StateBand G V n m k (p.afterParticular v c u) :=
    wave_stage_band R hV hsub n m k hi hmap HC H HW.state hX₁ HW.particular.sum
  have H₂ : StateBand G V n m k (p.afterSigned v c u) :=
    wave_stage_band R hV hsub n m k hi hmap HC HP.particular H₁ hX₂ HW.signed.sum
  have htime : ∀ s ∈ V, 0 < s.1 := fun s hs ↦ U.time_pos s (hsub hs)
  have hGauge := R.gauge_on n m k hi htime
  have hTheta := HP.signed.theta R.inner_pos p.gauge.radial.inner_lt_outer
  have hAxial := HP.signed.axial_reconstructed R.inner_pos R.exponent_pos R.length rfl
  have hTemporalSource := HP.temporal.source R.inner_pos p.gauge.radial.inner_lt_outer
  have hAxialSupport : VariableGaugeMean.SupportedGauge p.gauge.radial.inner p.gauge.radial.outer
      (p.gauge.length m) U.carrier ((p.afterSigned v c u).axialResidual c m) := by
    rw [R.length]
    exact hAxial.supported m
  have hTemporalSupport : VariableGaugeMean.SupportedGauge p.gauge.radial.inner p.gauge.radial.outer
      (p.gauge.length m) U.carrier ((p.afterTemporal v c u).gr c m) := by
    rw [R.length]
    exact hTemporalSource.supported m
  have H₃ : StateBand G V n m k (p.afterTemporal v c u) :=
    TemporalStateCoherence.temporalStage_on (bandScale_pos n m) (bandSlowEquiv G.h n m) k
      hV U.isOpen hmap p.gauge p.gauge c c (p.afterSigned v c u) (p.afterSigned v c u)
      p.timeExponent p.commonIndex p.commonIndex n m R.inner_pos R.exponent_pos hGauge H₂ HC
      (R.clock_on n m k hi) (hAxial.smooth m) (hAxial.periodic m) hAxialSupport
      p.axial p.axial (R.axial_on n m k) (hTheta.smooth m) (hTheta.periodic m)
      (hTemporalSource.smooth m) (hTemporalSource.periodic m) hTemporalSupport
  have hRankSource := HP.ranked.source R.inner_pos p.gauge.radial.inner_lt_outer
  have hRankSupport : VariableGaugeMean.SupportedGauge p.gauge.radial.inner p.gauge.radial.outer
      (p.gauge.length m) U.carrier ((p.afterRank v c u).gr c m) := by
    rw [R.length]
    exact hRankSource.supported m
  have H₄ : StateBand G V n m k (p.afterRank v c u) :=
    RankStateCoherence.rankStageState_on (bandScale_pos n m)
      (Real.rpow_pos_of_pos (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)) _).ne'
      (bandSlowEquiv G.h n m) k hV U.isOpen hmap H₃ HC
      (debtRegular_of_primitive HP.temporal R.inner_pos p.gauge.radial.inner_lt_outer m)
      (R.rank_on n m htime) hGauge HP.rankGeometry p.axial p.axial (R.axial_on n m k)
      (hRankSource.smooth m) (hRankSource.periodic m) hRankSupport
  exact ⟨H₂, H₃, ⟨H₄.mean, H₄.pressure, H₄.oscillation⟩⟩

/-- The wave laws of one cycle relate the individual harmonic blocks of the next
coefficients. -/
theorem block_fields_next {ι : Type} {G : Geometry} {p : CycleParameters ι}
    {v : CycleCoefficients ι} {c : Context Point} {u : State Point}
    {V : Set Plane} {n m k : ℕ} (HW : CycleInputOn G p v c u V n m k)
    (hc : ∀ l, LabelSumBounds.SameCarrier (v.blocks l) (p.signedBlock v c u l)) (l : ι)
    (H : BlockFieldsOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv G.h n m k)
      (bandVelocityScale G.h n m) (bandScale n m) (v.blocks l) (v.blocks l)
      (v.gaussian l) (v.aliasCoefficients l) (v.gaussian l) (v.aliasCoefficients l) n m) :
    BlockFieldsOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv G.h n m k)
      (bandVelocityScale G.h n m) (bandScale n m)
      ((p.nextCoefficients v c u).blocks l) ((p.nextCoefficients v c u).blocks l)
      ((p.nextCoefficients v c u).gaussian l) ((p.nextCoefficients v c u).aliasCoefficients l)
      ((p.nextCoefficients v c u).gaussian l)
        ((p.nextCoefficients v c u).aliasCoefficients l) n m := by
  refine ⟨H.phase, H.angular, H.angular_ne, ?_, ?_, ?_, H.aliasError⟩
  · intro x hx theta i
    change (p.finalBlock v c u l).oscillation n (x, theta) i =
      bandVelocityScale G.h n m * (p.finalBlock v c u l).oscillation m
        (bandChartEquiv G.h n m k x, theta) i
    rw [p.finalBlock_oscillation v c u hc l]
    simp only [Pi.add_apply]
    rw [H.velocity x hx theta i, (HW.particular.wave l).velocity x hx theta i,
      (HW.signed.wave l).velocity x hx theta i]
    ring
  · intro x hx theta
    change (p.finalBlock v c u l).oscillatoryPressure n (x, theta) =
      (bandVelocityScale G.h n m * bandVelocityScale G.h n m) *
        (p.finalBlock v c u l).oscillatoryPressure m (bandChartEquiv G.h n m k x, theta)
    rw [p.finalBlock_pressure v c u hc l]
    simp only [Pi.add_apply]
    rw [H.pressure x hx theta, (HW.particular.wave l).pressure x hx theta,
      (HW.signed.wave l).pressure x hx theta]
    ring
  · intro x hx theta i
    change coefficientField ((p.nextCoefficients v c u).blocks l)
      ((p.nextCoefficients v c u).gaussian l) n (x, theta) i =
      (bandVelocityScale G.h n m * bandVelocityScale G.h n m * bandScale n m) *
        coefficientField ((p.nextCoefficients v c u).blocks l)
          ((p.nextCoefficients v c u).gaussian l) m
          (bandChartEquiv G.h n m k x, theta) i
    rw [p.nextCoefficients_gaussian_field v c u hc l n (x, theta) i,
      p.nextCoefficients_gaussian_field v c u hc l m (bandChartEquiv G.h n m k x, theta) i]
    have he := H.gaussian x hx theta i
    change coefficientField (v.blocks l) (v.gaussian l) n (x, theta) i = _ at he
    rw [he, (HW.particular.wave l).gaussian x hx theta i, (HW.signed.wave l).gaussian x hx theta i]
    simp only [coefficientField]
    ring

end NavierStokes.CycleStateCoherence
