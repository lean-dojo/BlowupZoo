/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Construction
import NavierStokes.Original.Mean.Gauge.Balance.StateCoherence
import NavierStokes.Original.Iteration.Cycle.TemporalStateCoherence
import NavierStokes.Original.Iteration.Cycle.Rank.StateCoherence
import NavierStokes.Original.Mean.Stage.Regularity

/-!
# Full-fiber coherence through the correction recurrence

Section 8.7 of the paper verifies that the corrections agree between charts
through (8.4), (8.23) and Lemma 6.2. The check carries through the whole
recurrence `CorrectionStep.CycleState.step`: two band charts related by
`bandChartEquiv` stay related after pressure reconstruction, the temporal
inverse, the rank repair and the wave stages. All comparisons keep every
radial, free auxiliary and angular variable. `Geometry` fixes the physical
parameters, and `Realizes` identifies the cycle parameters with it.

## Main definitions

* `Geometry`: the fixed physical parameters of the recurrence.
* `Realizes`: the cycle parameters and context agree with a geometry.
* `LabelWavesOn`, `CycleWavesOn`: the per-label wave laws of one cycle.
* `CycleTransport`: the state and error bands of the intermediate stages.

## Main results

* `cycle_transport`: the wave laws of one cycle give its transport bands.
* `block_fields_next`: the wave laws relate the harmonic blocks of the next coefficients.
* `iterate_state_axis`: every iterate satisfies the state band, the axis band and the
  primitive data.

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
    (bandVelocityScale G.h n m) (bandScale n m) u u n m

/-- Two contexts in bands `n` and `m` agree under the band chart equivalence on the slow domain over
`V`. -/
def ContextBand (G : Geometry) (V : Set Plane) (n m k : ℕ) (c : Context Point) : Prop :=
  ContextOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv G.h n m k)
    (bandVelocityScale G.h n m) (bandScale n m) c c n m

/-- The axisymmetric alias in band `n` is the rescaled alias in band `m` at the transported point.
-/
def AxisBand (G : Geometry) (V : Set Plane) (n m k : ℕ) (a : AxisymmetricAlias) : Prop :=
  ∀ x ∈ PhysicalMeanDomain.slowDomain V, ∀ i,
    a n x i = (bandVelocityScale G.h n m * bandVelocityScale G.h n m * bandScale n m) *
      a m (bandChartEquiv G.h n m k x) i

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

/-- Wave laws for every label, with the blocks of each label vanishing on `U` in the bands where
the label is not active. The two bands may have different active sets. -/
structure LabelWavesOn {ι : Type} (U : Set Point) (e : Point ≃L[ℝ] Point) (c l : ℝ)
    (labels : ℕ → Finset ι) (b g : ι → HarmonicBlock Point) (n m : ℕ) : Prop where
  /-- Every label obeys the velocity, pressure and Gaussian transport laws. -/
  wave : ∀ i, WaveOn U e c l (b i).oscillation (b i).oscillatoryPressure (g i).oscillation
    (b i).oscillation (b i).oscillatoryPressure (g i).oscillation n m
  /-- Labels absent in the source band contribute zero on the source domain. -/
  left_zero : ∀ i, i ∉ labels n → ∀ x ∈ U, ∀ theta,
    (b i).oscillation n (x, theta) = 0 ∧ (b i).oscillatoryPressure n (x, theta) = 0 ∧
      (g i).oscillation n (x, theta) = 0
  /-- Labels absent in the target band contribute zero on the mapped domain. -/
  right_zero : ∀ i, i ∉ labels m → ∀ x ∈ U, ∀ theta,
    (b i).oscillation m (e x, theta) = 0 ∧ (b i).oscillatoryPressure m (e x, theta) = 0 ∧
      (g i).oscillation m (e x, theta) = 0

/-- Label sums of related harmonic blocks are related waves. -/
theorem LabelWavesOn.sum {ι : Type} {U : Set Point} {e : Point ≃L[ℝ] Point} {c l : ℝ}
    {labels : ℕ → Finset ι} {b g : ι → HarmonicBlock Point} {n m : ℕ}
    (H : LabelWavesOn U e c l labels b g n m) :
    WaveOn U e c l
      (LabelSumBounds.fieldSum labels (fun i ↦ (b i).oscillation))
      (fun j x ↦ ∑ i ∈ labels j, (b i).oscillatoryPressure j x)
      (LabelSumBounds.fieldSum labels (fun i ↦ (g i).oscillation))
      (LabelSumBounds.fieldSum labels (fun i ↦ (b i).oscillation))
      (fun j x ↦ ∑ i ∈ labels j, (b i).oscillatoryPressure j x)
      (LabelSumBounds.fieldSum labels (fun i ↦ (g i).oscillation)) n m := by
  classical
  have key (a : ℝ) (f g : ι → ℝ) (hf : ∀ i ∉ labels n, f i = 0) (hg : ∀ i ∉ labels m, g i = 0)
      (he : ∀ i, f i = a * g i) : ∑ i ∈ labels n, f i = a * ∑ i ∈ labels m, g i := by
    rw [Finset.sum_subset (Finset.subset_union_left : labels n ⊆ labels n ∪ labels m)
        fun i _ hi ↦ hf i hi,
      Finset.sum_subset (Finset.subset_union_right : labels m ⊆ labels n ∪ labels m)
        fun i _ hi ↦ hg i hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ he i
  refine ⟨fun x hx theta j ↦ ?_, fun x hx theta ↦ ?_, fun x hx theta j ↦ ?_⟩ <;> apply key
  · exact fun i hi ↦ congrFun (H.left_zero i hi x hx theta).1 j
  · exact fun i hi ↦ congrFun (H.right_zero i hi x hx theta).1 j
  · exact fun i ↦ (H.wave i).velocity x hx theta j
  · exact fun i hi ↦ (H.left_zero i hi x hx theta).2.1
  · exact fun i hi ↦ (H.right_zero i hi x hx theta).2.1
  · exact fun i ↦ (H.wave i).pressure x hx theta
  · exact fun i hi ↦ congrFun (H.left_zero i hi x hx theta).2.2 j
  · exact fun i hi ↦ congrFun (H.right_zero i hi x hx theta).2.2 j
  · exact fun i ↦ (H.wave i).gaussian x hx theta j

/-- Refreshing the pressure alias preserves the relation between states once the new aliases are
related. -/
private theorem refresh_pressure_alias_on {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {U : Set (PressureStream.Lift S)} {e : PressureStream.Lift S ≃L[ℝ] PressureStream.Lift T}
    {c l : ℝ} {g : VariableGaugeMean.GaugeData S} {gr : VariableGaugeMean.GaugeData T}
    {C : Context (PressureStream.Lift S)} {Cr : Context (PressureStream.Lift T)}
    {old current : State (PressureStream.Lift S)} {oldr currentr : State (PressureStream.Lift T)}
    {n m : ℕ} (H : StateOn U e c l current currentr n m)
    (hnew : ∀ x ∈ U, ∀ theta i,
      VariableGaugeMean.pressureAliasState g C current n (x, theta) i =
        (c * c * l) * VariableGaugeMean.pressureAliasState gr Cr currentr m (e x, theta) i)
    (hold : ∀ x ∈ U, ∀ theta i,
      VariableGaugeMean.pressureAliasState g C old n (x, theta) i =
        (c * c * l) * VariableGaugeMean.pressureAliasState gr Cr oldr m (e x, theta) i) :
    StateOn U e c l (State.refreshAlias (VariableGaugeMean.pressureAliasState g C) old current)
      (State.refreshAlias (VariableGaugeMean.pressureAliasState gr Cr) oldr currentr) n m := by
  refine ⟨H.mean, H.pressure, H.oscillation, H.oscillatoryPressure, H.baseError, H.gaussian, ?_⟩
  intro x hx theta i
  change current.errors.aliasError n (x, theta) i +
    (VariableGaugeMean.pressureAliasState g C current n (x, theta) i -
      VariableGaugeMean.pressureAliasState g C old n (x, theta) i) =
    (c * c * l) * (currentr.errors.aliasError m (e x, theta) i +
      (VariableGaugeMean.pressureAliasState gr Cr currentr m (e x, theta) i -
        VariableGaugeMean.pressureAliasState gr Cr oldr m (e x, theta) i))
  rw [H.aliasError x hx theta i, hnew x hx theta i, hold x hx theta i]
  ring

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

/-- The realized fast coefficient transports to the rescaled fast coefficient of band `m`. -/
private theorem fast_on (R : Realizes G p c) (n m k : ℕ)
    (hi : G.index n + k = G.index m) :
    bandChartEquiv G.h n m k (c.operators.fastCoefficient n • c.operators.vT) =
      (bandVelocityScale G.h n m * bandScale n m) •
        (c.operators.fastCoefficient m • c.operators.vT) := by
  rw [R.operators]
  exact TemporalStateCoherence.common_fast_transport G.h G.index
    G.operatorInner G.operatorOuter G.operator_lt n m k hi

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

/-- Pressure reconstruction and alias refresh keep two states related. -/
private theorem reconstruction_and_alias_band
    (H : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer c u)
    (HS : StateBand G V n m k u) :
    StateBand G V n m k (VariableGaugeMean.reconstructState p.gauge c u) ∧
      ∀ x ∈ PhysicalMeanDomain.slowDomain V, ∀ theta i,
        VariableGaugeMean.pressureAliasState p.gauge c u n (x, theta) i =
          (bandVelocityScale G.h n m * bandVelocityScale G.h n m * bandScale n m) *
            VariableGaugeMean.pressureAliasState p.gauge c u m
              (bandChartEquiv G.h n m k x, theta) i := by
  have hg := R.gauge_on n m k hi (fun s hs ↦ U.time_pos s (hsub hs))
  have hr := H.source R.inner_pos p.gauge.radial.inner_lt_outer
  have hs : VariableGaugeMean.SupportedGauge p.gauge.radial.inner p.gauge.radial.outer
      (p.gauge.length m) U.carrier (u.gr c m) := by
    rw [R.length]
    exact hr.supported m
  exact ⟨GaugeStateCoherence.reconstructState_on (bandScale_pos n m) (bandSlowEquiv G.h n m) k
    hV U.isOpen hmap p.gauge p.gauge c c u u n m R.inner_pos R.exponent_pos hg HS HC
    (hr.smooth m) (hr.periodic m) hs,
    GaugeStateCoherence.pressureAliasState_on (bandScale_pos n m) (bandSlowEquiv G.h n m) k
    hV U.isOpen hmap p.gauge p.gauge c c u u n m R.inner_pos R.exponent_pos hg HS HC
    (hr.smooth m) (hr.periodic m) hs⟩

/-- A wave stage keeps two states related. -/
theorem wave_stage_band {w g : Oscillation Point} {q : OscillatoryScalar Point}
    (H : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer c u)
    (HS : StateBand G V n m k u)
    (hX : ∀ i j, GaugeMomentBalances.MovingField U p.gauge.radial.inner p.gauge.radial.outer
      (SignedMeanGain.covarianceIncrement u.oscillation w i j))
    (HW : WaveOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv G.h n m k)
      (bandVelocityScale G.h n m) (bandScale n m) w q g w q g n m) :
    StateBand G V n m k (gaugeWaveStage p.gauge c u w q ⟨0, g, 0⟩) := by
  have HP := H.waveStage p.gauge w q g hX
  have Hbefore : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer c
      (u.addIncrement zeroTriple 0 w q ⟨0, g, 0⟩) :=
    ⟨HP.operators, HP.base, HP.mean, HP.covariance, HP.virtualTheta, HP.virtualAxial⟩
  have Hadd : StateBand G V n m k (u.addIncrement zeroTriple 0 w q ⟨0, g, 0⟩) := by
    unfold StateBand at HS ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [State.addIncrement, updated_zeroTriple] using HS.mean
    · simpa only [State.addIncrement, add_zero] using HS.pressure
    · intro x hx theta i
      change u.oscillation n (x, theta) i + w n (x, theta) i = _
      rw [HS.oscillation x hx theta i, HW.velocity x hx theta i]
      exact (mul_add _ _ _).symm
    · intro x hx theta
      change u.oscillatoryPressure n (x, theta) + q n (x, theta) = _
      rw [HS.oscillatoryPressure x hx theta, HW.pressure x hx theta]
      exact (mul_add _ _ _).symm
    · simpa only [State.addIncrement, ExcludedErrors.add, add_zero] using HS.baseError
    · intro x hx theta i
      change u.errors.gaussian n (x, theta) i + g n (x, theta) i = _
      rw [HS.gaussian x hx theta i, HW.gaussian x hx theta i]
      exact (mul_add _ _ _).symm
    · simpa only [State.addIncrement, ExcludedErrors.add, add_zero] using HS.aliasError
  exact (reconstruction_and_alias_band R hV hsub n m k hi hmap HC Hbefore Hadd).1

end OnePair

/-- Two error fields in bands `n` and `m` agree after rescaling by `c²l` on the slow domain over
`V`. -/
def ErrorBand (G : Geometry) (V : Set Plane) (n m k : ℕ) (a : Oscillation Point) : Prop :=
  ∀ x ∈ PhysicalMeanDomain.slowDomain V, ∀ theta i,
    a n (x, theta) i = (bandVelocityScale G.h n m * bandVelocityScale G.h n m * bandScale n m) *
      a m (bandChartEquiv G.h n m k x, theta) i

/-- The per-label wave laws of the particular and signed wave blocks of one cycle. -/
structure CycleWavesOn {ι : Type} (G : Geometry) (p : CycleParameters ι)
    (v : CycleCoefficients ι) (c : Context Point) (u : State Point)
    (V : Set Plane) (n m k : ℕ) : Prop where
  /-- The particular wave family obeys the band-chart transport laws. -/
  particular : LabelWavesOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv G.h n m k)
    (bandVelocityScale G.h n m) (bandScale n m) v.labels
    (p.particularBlock v c u) (p.particularGaussianBlock v c u) n m
  /-- The signed wave family obeys the band-chart transport laws. -/
  signed : LabelWavesOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv G.h n m k)
    (bandVelocityScale G.h n m) (bandScale n m) v.labels
    (p.signedBlock v c u) (p.signedGaussianBlock v c u) n m

/-- State bands after the signed, temporal and next stages, and error bands for the temporal
alias and the old and current pressure aliases. -/
structure CycleTransport {ι : Type} (G : Geometry) (p : CycleParameters ι)
    (v : CycleCoefficients ι) (c : Context Point) (u : State Point)
    (V : Set Plane) (n m k : ℕ) : Prop where
  /-- The state after signed correction obeys the band transport law. -/
  signed : StateBand G V n m k (p.afterSigned v c u)
  /-- The state after temporal correction obeys the band transport law. -/
  temporal : StateBand G V n m k (p.afterTemporal v c u)
  /-- The next cycle state obeys the band transport law. -/
  next : StateBand G V n m k (p.next v c u)
  /-- The temporal alias error obeys the band transport law. -/
  temporalAlias : ErrorBand G V n m k
    (VariableGaugeMean.temporalAliasState p.gauge p.timeExponent p.commonIndex c
      (p.afterSigned v c u))
  /-- The incoming pressure alias error obeys the band transport law. -/
  oldPressureAlias : ErrorBand G V n m k (VariableGaugeMean.pressureAliasState p.gauge c u)
  /-- The outgoing pressure alias error obeys the band transport law. -/
  currentPressureAlias : ErrorBand G V n m k
    (VariableGaugeMean.pressureAliasState p.gauge c (p.afterRank v c u))

/-- One cycle step keeps related states and contexts related. -/
theorem cycle_transport {ι : Type} {G : Geometry} {p : CycleParameters ι}
    {v : CycleCoefficients ι} {c : Context Point} {u : State Point}
    {U : LocalSignedRequest.SlowRegion (2 * G.h)} {V : Set Plane}
    (R : Realizes G p c) (hV : IsOpen V) (hsub : V ⊆ U.carrier) (n m k : ℕ)
    (hi : G.index n + k = G.index m) (hmap : MapsTo (bandSlowEquiv G.h n m) V U.carrier)
    (HC : ContextBand G V n m k c) (HS : StateBand G V n m k u)
    (H : MeanStateRegularity.PrimitiveData U p.gauge.radial.inner p.gauge.radial.outer c u)
    (hX₁ : ∀ i j, GaugeMomentBalances.MovingField U p.gauge.radial.inner p.gauge.radial.outer
      (SignedMeanGain.covarianceIncrement u.oscillation (p.particularVelocity v c u) i j))
    (hX₂ : ∀ i j, GaugeMomentBalances.MovingField U p.gauge.radial.inner p.gauge.radial.outer
      (SignedMeanGain.covarianceIncrement (p.afterParticular v c u).oscillation
        (p.signedVelocity v c u) i j))
    (hg : LocalRankDefect.RankGeometry p.gauge p.rank U.carrier c u)
    (HW : CycleWavesOn G p v c u V n m k) : CycleTransport G p v c u V n m k := by
  have HP := stage_primitives R H hX₁ hX₂ hg
  have H₁ : StateBand G V n m k (p.afterParticular v c u) :=
    wave_stage_band R hV hsub n m k hi hmap HC H HS hX₁ HW.particular.sum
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
      p.axial p.axial (R.axial_on n m k) (hTheta.smooth m) (hTheta.periodic m) (R.fast_on n m k hi)
      (hTemporalSource.smooth m) (hTemporalSource.periodic m) hTemporalSupport
  have hAlias : ErrorBand G V n m k
      (VariableGaugeMean.temporalAliasState p.gauge p.timeExponent p.commonIndex c
        (p.afterSigned v c u)) :=
    TemporalStateCoherence.temporalAliasState_on (bandScale_pos n m) (bandSlowEquiv G.h n m) k
      hV U.isOpen hmap p.gauge p.gauge c c (p.afterSigned v c u) (p.afterSigned v c u)
      p.timeExponent p.commonIndex p.commonIndex n m R.inner_pos R.exponent_pos hGauge H₂ HC
      (R.clock_on n m k hi) (hAxial.smooth m) (hAxial.periodic m) hAxialSupport
      p.axial p.axial (R.axial_on n m k) (hTheta.smooth m) (hTheta.periodic m) (R.fast_on n m k hi)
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
  have hOld := (reconstruction_and_alias_band R hV hsub n m k hi hmap HC H HS).2
  have hNew := (reconstruction_and_alias_band R hV hsub n m k hi hmap HC HP.ranked H₄).2
  exact ⟨H₂, H₃, refresh_pressure_alias_on H₄ hNew hOld, hAlias, hOld, hNew⟩

/-- One cycle step keeps related axisymmetric aliases related. -/
theorem CycleTransport.axis {ι : Type} {G : Geometry} {p : CycleParameters ι}
    {v : CycleCoefficients ι} {c : Context Point} {u : State Point}
    {V : Set Plane} {n m k : ℕ} (H : CycleTransport G p v c u V n m k)
    {a : AxisymmetricAlias} (HA : AxisBand G V n m k a) :
    AxisBand G V n m k (p.nextAxisymmetricAlias v c u a) := by
  intro x hx i
  change a n x i +
    VariableGaugeMean.temporalAliasState p.gauge p.timeExponent p.commonIndex c
      (p.afterSigned v c u) n (x, 0) i +
    (VariableGaugeMean.pressureAliasState p.gauge c (p.afterRank v c u) n (x, 0) i -
      VariableGaugeMean.pressureAliasState p.gauge c u n (x, 0) i) = _
  rw [HA x hx i, H.temporalAlias x hx 0 i, H.currentPressureAlias x hx 0 i,
    H.oldPressureAlias x hx 0 i]
  change _ = (bandVelocityScale G.h n m * bandVelocityScale G.h n m * bandScale n m) *
    (a m (bandChartEquiv G.h n m k x) i +
      VariableGaugeMean.temporalAliasState p.gauge p.timeExponent p.commonIndex c
        (p.afterSigned v c u) m
        (bandChartEquiv G.h n m k x, 0) i +
      (VariableGaugeMean.pressureAliasState p.gauge c (p.afterRank v c u) m
        (bandChartEquiv G.h n m k x, 0) i -
        VariableGaugeMean.pressureAliasState p.gauge c u m (bandChartEquiv G.h n m k x, 0) i))
  ring

/-- The wave laws of one cycle relate the individual harmonic blocks of the next
coefficients. -/
theorem block_fields_next {ι : Type} {G : Geometry} {p : CycleParameters ι}
    {v : CycleCoefficients ι} {c : Context Point} {u : State Point}
    {V : Set Plane} {n m k : ℕ} (HW : CycleWavesOn G p v c u V n m k)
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

/-- For one geometry and one slow domain, every iterate of the recurrence satisfies the state
band, the axis band and the primitive data, given the wave laws and covariance changes of each
stage. -/
theorem iterate_state_axis {ι : Type} (G : Geometry) (p : ℕ → CycleParameters ι)
    (c : Context Point) (seed : CycleState ι)
    (R : ∀ j, Realizes G (p j) c)
    {U : LocalSignedRequest.SlowRegion (2 * G.h)} {V : Set Plane}
    (hV : IsOpen V) (hsub : V ⊆ U.carrier) (n m k : ℕ)
    (hi : G.index n + k = G.index m) (hmap : MapsTo (bandSlowEquiv G.h n m) V U.carrier)
    (HC : ContextBand G V n m k c)
    (HS : StateBand G V n m k seed.state) (HA : AxisBand G V n m k seed.axisymmetricAlias)
    (HP : MeanStateRegularity.PrimitiveData U G.inner G.outer c seed.state)
    (HG : LocalRankDefect.RankGeometry G.gauge G.rank U.carrier c seed.state)
    (hX₁ : ∀ j, let x := CycleState.iterate p c seed j
      ∀ i l, GaugeMomentBalances.MovingField U G.inner G.outer
        (SignedMeanGain.covarianceIncrement x.state.oscillation
          ((p j).particularVelocity x.coefficients c x.state) i l))
    (hX₂ : ∀ j, let x := CycleState.iterate p c seed j
      ∀ i l, GaugeMomentBalances.MovingField U G.inner G.outer
        (SignedMeanGain.covarianceIncrement ((p j).afterParticular x.coefficients
          c x.state).oscillation
          ((p j).signedVelocity x.coefficients c x.state) i l))
    (HW : ∀ j, let x := CycleState.iterate p c seed j
      CycleWavesOn G (p j) x.coefficients c x.state V n m k) :
    ∀ j, StateBand G V n m k (CycleState.iterate p c seed j).state ∧
      AxisBand G V n m k (CycleState.iterate p c seed j).axisymmetricAlias ∧
      MeanStateRegularity.PrimitiveData U G.inner G.outer c
        (CycleState.iterate p c seed j).state := by
  intro j
  induction j with
  | zero => exact ⟨HS, HA, HP⟩
  | succ j ih =>
    let x := CycleState.iterate p c seed j
    have hinner : (p j).gauge.radial.inner = G.inner := by rw [(R j).gauge]; rfl
    have houter : (p j).gauge.radial.outer = G.outer := by rw [(R j).gauge]; rfl
    have Hp : MeanStateRegularity.PrimitiveData U (p j).gauge.radial.inner
      (p j).gauge.radial.outer c x.state := by
      rw [hinner, houter]
      exact ih.2.2
    have Hrank : LocalRankDefect.RankGeometry (p j).gauge (p j).rank U.carrier c x.state := by
      rw [(R j).gauge, (R j).rank]
      exact MeanStageRegularity.rankGeometry_of_primitiveData ih.2.2 G.inner_pos G.inner_lt_outer HG
    have HX₁ : ∀ i l, GaugeMomentBalances.MovingField U (p j).gauge.radial.inner
      (p j).gauge.radial.outer
        (SignedMeanGain.covarianceIncrement x.state.oscillation
          ((p j).particularVelocity x.coefficients c x.state) i l) := by
      rw [hinner, houter]
      exact hX₁ j
    have HX₂ : ∀ i l, GaugeMomentBalances.MovingField U (p j).gauge.radial.inner
      (p j).gauge.radial.outer
        (SignedMeanGain.covarianceIncrement ((p j).afterParticular x.coefficients
          c x.state).oscillation
          ((p j).signedVelocity x.coefficients c x.state) i l) := by
      rw [hinner, houter]
      exact hX₂ j
    have Hnext := cycle_transport (R j) hV hsub n m k hi hmap HC ih.1 Hp HX₁ HX₂ Hrank (HW j)
    have Hprimitive := ((p j).next_primitive x.coefficients c x.state U
      (R j).inner_pos (R j).exponent_pos (R j).length Hp HX₁ HX₂ Hrank).1
    rw [hinner, houter] at Hprimitive
    exact ⟨Hnext.next, Hnext.axis ih.2.1, Hprimitive⟩

end NavierStokes.CycleStateCoherence
