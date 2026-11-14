/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Construction
import NavierStokes.Original.Iteration.Correction.CrossBasedMeanComposition
import NavierStokes.Original.Iteration.Cycle.Excluded
import NavierStokes.Original.Iteration.Cycle.MeanEquation
import NavierStokes.Original.Mean.Stage.CrossDefectClass

/-!
# Analytic preservation for the correction cycle

One complete correction cycle improves the residual orders of the finite correction state by
`1 / 10`, as in Proposition 9.6: the invariant at order `σ ≥ 1 / 5` gives the invariant at order
`σ + 1 / 10` for `CycleState.step`. The inputs are estimates and local identities for the two
constructed wave increments and the fixed geometry of the cycle. The full residual, mean, debt,
covariance and stored-error conclusions are derived in the proof.

## Main definitions

* `WaveData`: the estimates on the particular and signed waves of one cycle.
* `StaticData`: the geometry and operator data shared by every cycle.
* `StepData`: the remaining per-cycle inputs on the native waves and their assembly.
* `StepResult`: the improved invariant together with the increment bounds.

## Main results

* `step`: a complete cycle preserves the analytic invariant with the gain `1 / 10`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 9.6: one correction cycle raises the residual orders to `Bj+1 = Bj + 1/10` and
  `Cj+1∗ = Cj∗ + 1/10`.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.CorrectionAnalyticStep

open LabelSumBounds (AngularContinuous)

open Set Filter Function
open WeightedClasses MeanIncrementBounds CorrectionState CorrectionStep
open VariableGaugeMean LocalSignedRequest
open scoped ContDiff Topology BigOperators

/-- Outputs of the two native constructions, on their current
source and request. No complete updated residual or mean estimate is an
input to this record. -/
structure WaveData {ι : Type} (G : SignedMeanGain.Geometry)
    (p : CycleParameters ι) (v : CycleCoefficients ι) (c : Context Point) (u : State Point)
    (P : ι → ℕ → Point → ℝ) (S : ι → ℕ → Set Point) (σ κ : ℝ) : Prop where
  /-- Each signed wave has the same carrier as the wave it corrects. -/
  carrier : ∀ l, LabelSumBounds.SameCarrier ((v).blocks l) ((p).signedBlock v c u l)
  /-- The particular velocity coefficients have uniform wave exponent `1/2 + σ`. -/
  particular : ∀ i j, LabelSumBounds.UniformWaveClass (p).strip P (1/2+σ)
    (fun l n z ↦ ((p).particularBlock v c u l).velocity n i j z)
  /-- The signed tangent coefficients have uniform wave exponent `1/2 + σ - κ`. -/
  tangent : ∀ i j, LabelSumBounds.UniformWaveClass (p).strip P (1/2+σ-κ)
    (fun l n z ↦ ((p).signedTangent v c u l).velocity n i j z)
  /-- The signed curl coefficients have uniform wave exponent `1 + σ - 2κ`. -/
  curl : ∀ i j, LabelSumBounds.UniformWaveClass (p).strip P (1+σ-2*κ)
    (fun l n z ↦ ((p).signedCurl v c u l).velocity n i j z)
  /-- The particular pressure coefficients have uniform exponent `1 + σ`. -/
  particularPressure : ∀ j, LabelSumBounds.UniformWaveClass (p).strip P (1+σ)
    (fun l n z ↦ ((p).particularBlock v c u l).pressure n j z)
  /-- The signed pressure coefficients have uniform exponent `1 + σ - κ`. -/
  signedPressure : ∀ j, LabelSumBounds.UniformWaveClass (p).strip P (1+σ-κ)
    (fun l n z ↦ ((p).signedBlock v c u l).pressure n j z)
  /-- Each particular velocity coefficient is smooth on the coordinate domain. -/
  particularSmooth : ∀ l n i, HarmonicResidual.SmoothCoefficients G.domain
    (((p).particularBlock v c u l).velocity n i)
  /-- Each signed velocity coefficient is smooth on the coordinate domain. -/
  signedSmooth : ∀ l n i, HarmonicResidual.SmoothCoefficients G.domain
    (((p).signedBlock v c u l).velocity n i)
  /-- Each particular pressure coefficient is smooth on the domain. -/
  particularPressureSmooth : ∀ l n, HarmonicResidual.SmoothCoefficients G.domain
    (((p).particularBlock v c u l).pressure n)
  /-- Each signed pressure coefficient is smooth on the domain. -/
  signedPressureSmooth : ∀ l n, HarmonicResidual.SmoothCoefficients G.domain
    (((p).signedBlock v c u l).pressure n)
  /-- Each particular Gaussian velocity coefficient is smooth on the coordinate domain. -/
  particularGaussianSmooth : ∀ l n i, HarmonicResidual.SmoothCoefficients G.domain
    (((p).particularGaussianBlock v c u l).velocity n i)
  /-- Each signed Gaussian velocity coefficient is smooth on the coordinate domain. -/
  signedGaussianSmooth : ∀ l n i, HarmonicResidual.SmoothCoefficients G.domain
    (((p).signedGaussianBlock v c u l).velocity n i)
  /-- Each particular wave is solenoidal mode by mode. -/
  particularSolenoidal : ∀ l,
    HarmonicWaveInteraction.ModeSolenoidal (p).strip c ((p).particularBlock v c u l)
  /-- Each signed wave is solenoidal mode by mode. -/
  signedSolenoidal : ∀ l,
    HarmonicWaveInteraction.ModeSolenoidal (p).strip c ((p).signedBlock v c u l)
  /-- Each particular wave and its Gaussian input have the prescribed support. -/
  particularSupport : ∀ l, HarmonicSourceSupport.InputSupportOn G.domain (S l)
    ((p).particularBlock v c u l) ((p).particularGaussianBlock v c u l).velocity 0
  /-- Each signed wave and its Gaussian input have the prescribed support. -/
  signedSupport : ∀ l, HarmonicSourceSupport.InputSupportOn G.domain (S l)
    ((p).signedBlock v c u l) ((p).signedGaussianBlock v c u l).velocity 0
  /-- The particular Gaussian coefficients obey every requested decay exponent. -/
  particularGaussian : ∀ β i j, LabelSumBounds.UniformClass (p).strip
    (fun _ _ z ↦ Real.sqrt ((p).strip.zeta z)) β
    (fun l n z ↦ ((p).particularGaussianBlock v c u l).velocity n i j z)
  /-- The signed Gaussian coefficients obey every requested decay exponent. -/
  signedGaussian : ∀ β i j, LabelSumBounds.UniformClass (p).strip
    (fun _ _ z ↦ Real.sqrt ((p).strip.zeta z)) β
    (fun l n z ↦ ((p).signedGaussianBlock v c u l).velocity n i j z)
  /-- The summed particular velocity is smooth in coordinates and angle. -/
  particularField : WaveStateRegularity.AngularSmooth G.domain ((p).particularVelocity v c u)
  /-- The summed signed velocity is smooth in coordinates and angle. -/
  signedField : WaveStateRegularity.AngularSmooth G.domain ((p).signedVelocity v c u)
  /-- In every band, the summed particular pressure is smooth in coordinates and angle. -/
  particularPressureField : ∀ n, ContDiffOn ℝ ∞ ((p).particularPressure v c u n)
    (G.domain ×ˢ (univ : Set ℝ))
  /-- In every band, the summed signed pressure is smooth in coordinates and angle. -/
  signedPressureField : ∀ n, ContDiffOn ℝ ∞ ((p).signedPressure v c u n)
    (G.domain ×ˢ (univ : Set ℝ))
  /-- The summed particular velocity has the carrier periodicity. -/
  particularPeriodic : OscillationPeriodic G.region.carrier ((p).particularVelocity v c u)
  /-- The summed signed velocity has the carrier periodicity. -/
  signedPeriodic : OscillationPeriodic G.region.carrier ((p).signedVelocity v c u)
  /-- The summed particular velocity has the prescribed radial support. -/
  particularRadialSupport : WaveStateRegularity.WaveSupport G.region G.patch.a G.patch.b
    ((p).particularVelocity v c u)
  /-- The summed signed velocity has the prescribed radial support. -/
  signedRadialSupport : WaveStateRegularity.WaveSupport G.region G.patch.a G.patch.b
    ((p).signedVelocity v c u)
  /-- The summed signed tangent field is smooth in coordinates and angle. -/
  tangentField : WaveStateRegularity.AngularSmooth G.domain
    (LabelSumBounds.fieldSum (v).labels (fun l ↦ ((p).signedTangent v c u l).oscillation))
  /-- The summed signed tangent field has the carrier periodicity. -/
  tangentPeriodic : OscillationPeriodic G.region.carrier
    (LabelSumBounds.fieldSum (v).labels (fun l ↦ ((p).signedTangent v c u l).oscillation))
  /-- The summed signed tangent field has the prescribed radial support. -/
  tangentRadialSupport : WaveStateRegularity.WaveSupport G.region G.patch.a G.patch.b
    (LabelSumBounds.fieldSum (v).labels (fun l ↦ ((p).signedTangent v c u l).oscillation))
  /-- The nonzero residual-plus-linear velocity modes have exponent `1 + σ - 3κ`. -/
  particularLinear : ∀ i j, j ≠ 0 → LabelSumBounds.UniformWaveClass (p).strip P (1+σ-3*κ)
    (fun l n z ↦
      (HarmonicResidual.residualBlock c u ((v).blocks l) ((v).gaussian l)
          ((v).aliasCoefficients l)).velocity n i j z +
      (HarmonicWaveInteraction.linearGoodBlock c ((v).blocks l) ((p).particularBlock v c u l)
        ((p).particularGaussianBlock v c u l).velocity).velocity n i j z)
  /-- The signed linear interaction has uniform velocity exponent `1 + σ - 4κ`. -/
  signedLinear : UniformHarmonicInteraction.UniformVelocity (p).strip P (1+σ-4*κ)
    (fun l ↦ HarmonicWaveInteraction.linearGoodBlock c ((p).beforeSignedBlock v c u l)
      ((p).signedBlock v c u l) ((p).signedGaussianBlock v c u l).velocity)

namespace WaveData

variable {ι : Type} {G : SignedMeanGain.Geometry} {p : CycleParameters ι}
    {v : CycleCoefficients ι} {c : Context Point} {u : State Point}
    {P : ι → ℕ → Point → ℝ} {S : ι → ℕ → Set Point} {σ κ : ℝ}
    (W : WaveData G p v c u P S σ κ)

include W

/-- The signed exact coefficient is its tangent coefficient plus the
curl difference. -/
theorem signed (hκ : κ ≤ 1 / 2) : ∀ i j,
    LabelSumBounds.UniformWaveClass (p).strip P (1/2+σ-κ)
      (fun l n z ↦ ((p).signedBlock v c u l).velocity n i j z) := by
  intro i j
  apply ((W.tangent i j).add ((W.curl i j).mono_exponent (by linarith))).congr
  intro l n z _
  change ((p).signedTangent v c u l).velocity n i j z +
      (((p).signedBlock v c u l).velocity n i j z - ((p).signedTangent v c u l).velocity n i j z) =
          _
  ring

/-- Outside its support, the nonzero-mode velocity of each particular block vanishes
near the point. -/
theorem particular_zero_germ (hS : ∀ l n, IsClosed (S l n))
    (l : ι) (n : ℕ) {z : Point} (hz : z ∈ G.domain) (hn : z ∉ S l n)
    (i : Fin 3) (j : ℤ) (hj : j ≠ 0) :
    ((p).particularBlock v c u l).velocity n i j =ᶠ[𝓝 z] fun _ ↦ 0 :=
  block_velocity_zero_germ_of_inputSupport G.domain_open (hS l) (W.particularSupport l)
    ((p).particularBlock_real v c u l).1 n hz hn i j hj

/-- Outside its support, the nonzero-mode velocity of each signed block vanishes near
the point. -/
private theorem signed_zero_germ (hS : ∀ l n, IsClosed (S l n))
    (l : ι) (n : ℕ) {z : Point} (hz : z ∈ G.domain) (hn : z ∉ S l n)
    (i : Fin 3) (j : ℤ) (hj : j ≠ 0) :
    ((p).signedBlock v c u l).velocity n i j =ᶠ[𝓝 z] fun _ ↦ 0 :=
  block_velocity_zero_germ_of_inputSupport G.domain_open (hS l) (W.signedSupport l)
    ((p).signedBlock_real v c u l).1 n hz hn i j hj

/-- The two tensor regularity inputs are consequences of the
finite wave fields, their radial support and their torus periodicity. -/
theorem covariance_moving
    (hu : WaveStateRegularity.AngularSmooth G.domain (u).oscillation)
    (hup : OscillationPeriodic G.region.carrier (u).oscillation) :
    (∀ i j, GaugeMomentBalances.MovingField G.region G.patch.a G.patch.b
      (SignedMeanGain.covarianceIncrement (u).oscillation ((p).particularVelocity v c u) i j)) ∧
    (∀ i j, GaugeMomentBalances.MovingField G.region G.patch.a G.patch.b
      (SignedMeanGain.covarianceIncrement ((p).afterParticular v c u).oscillation
        ((p).signedVelocity v c u) i j)) := by
  refine ⟨covarianceIncrement_moving G.region hu W.particularField
    W.particularRadialSupport hup W.particularPeriodic, ?_⟩
  exact covarianceIncrement_moving G.region (hu.add W.particularField) W.signedField
    W.signedRadialSupport (hup.add W.particularPeriodic) W.signedPeriodic

end WaveData

/-- The fixed geometry and primitive operator data shared by every cycle.
The similarity data are identified with the same region, strip and gauge
used in the invariant, including the entire radial and free-torus fiber. -/
structure StaticData (G : SignedMeanGain.Geometry) (h : ℝ) (index : ℕ → ℕ)
    (axial : Plane × Plane) (r : RankData Plane)
    (c : Context Point) (κ : ℝ) where
  /-- The similarity data of the excluded-alias estimates, identified with this geometry. -/
  aliasData : SelectedCycleExcluded.SimilarityData
  /-- The geometric coordinate parameter is twice the alias time parameter. -/
  coord : G.coord = 2 * aliasData.h
  /-- The geometric and alias regions agree with their dependent carrier types. -/
  region : HEq G.region aliasData.region
  /-- The geometric inner patch radius is the alias inner radius. -/
  inner : G.patch.a = aliasData.inner
  /-- The geometric outer patch radius is the alias outer radius. -/
  outer : G.patch.b = aliasData.outer
  /-- The geometric and alias gauges agree. -/
  gauge : G.gauge = aliasData.gauge
  /-- The geometric and alias strips agree. -/
  strip : G.strip = aliasData.strip
  /-- The time parameter agrees with the alias time parameter. -/
  time : h = aliasData.h
  /-- The common index sequence is the alias index sequence. -/
  index_eq : index = aliasData.index
  /-- The equation uses the operators supplied by the geometry. -/
  operators_eq : c.operators = G.operators
  /-- The geometric operators satisfy the bounds with loss `κ`. -/
  operators : OperatorBounds G.strip c.operators κ
  /-- The base coefficients satisfy their strip bounds. -/
  base : BaseBounds G.strip c.base
  /-- The axial field is the geometric axial field with zero second component. -/
  axial_eq : axial = (G.axial, 0)
  /-- The temporal operator is the prescribed temporal torus inverse. -/
  temporal : c.operators.vT = (0, (0, TorusInverse.vector .temporal))
  /-- The fast coefficient has the prescribed chart-scale power in every band. -/
  fast : ∀ n, c.operators.fastCoefficient n = ChartScales.Tg ^ index n * ChartScales.Q n ^ (1+h)
  /-- The angular base coefficient is slow on the carrier. -/
  angular_slow : LocalRankDefect.IsSlowOn G.region.carrier c.base.angular
  /-- The axial base coefficient is slow on the carrier. -/
  axial_slow : LocalRankDefect.IsSlowOn G.region.carrier c.base.axial
  /-- The exponent of the normalized rank data. -/
  rankExponent : ℝ
  /-- The nonzero amplitude of the normalized rank data. -/
  rankCoefficient : ℝ
  /-- The rank state has the prescribed normalized parameters on the carrier. -/
  rankParameters :
      RankStateBounds.NormalizedParameters G.coord rankExponent rankCoefficient r G.region.carrier
  /-- The normalized rank coefficient is nonzero. -/
  rankCoefficient_ne : rankCoefficient ≠ 0
  /-- The inner rank radius strictly exceeds the inner patch radius. -/
  rank_left : G.patch.a < r.inner
  /-- The outer rank radius is strictly below the outer patch radius. -/
  rank_right : r.outer < G.patch.b

namespace StaticData

variable {G : SignedMeanGain.Geometry} {h : ℝ} {index : ℕ → ℕ}
    {axial : Plane × Plane} {r : RankData Plane}
    {c : Context Point} {κ : ℝ} (D : StaticData G h index axial r c κ)

include D

/-- The radius is positive on the strip. -/
theorem radius_pos {z : Point} (hz : z ∈ G.strip.domain) : 0 < c.operators.radius z := by
  rw [D.operators_eq]
  exact G.strip_radius_pos hz

/-- The operators of the context are the graph operators of the radial gauge. -/
theorem graph : ∃ slowTime : Plane × Plane,
    ∃ temporal : Plane,
      c.operators = graphOperators G.gauge.radial c.operators.epsilon c.operators.fastCoefficient
        axial slowTime temporal := by
  refine ⟨(G.time, 0), G.temporal, ?_⟩
  rw [D.operators_eq, D.axial_eq]
  rfl

/-- The time offset is nonnegative. -/
private theorem time_nonneg : 0 ≤ h := by
  rw [D.time]
  exact D.aliasData.h_pos.le

/-- The slow scale dominates `S n` at every stage. -/
private theorem slow_scale : ∀ n, ChartScales.S n ≤ G.slow n := by
  have hs : G.slow = D.aliasData.slow := congrArg (fun s : StripData Point ↦ s.slow) D.strip
  rw [hs]
  exact D.aliasData.slow_scale

/-- The stage index plus the alias gap reaches the native index. -/
private theorem index_lower : ∀ n, ChartScales.nativeIndex h n ≤ index n + D.aliasData.gap := by
  simpa only [D.time, D.index_eq] using D.aliasData.index_lower

/-- The cycle parameters built from the geometry are compatible with the alias data. -/
theorem compatible {ι : Type} (particular : ι → ParticularParameters CycleSlow)
    (signed : ι → PeriodizedSignedParameters Point TorusInverse.Frequency) :
    SelectedCycleExcluded.Compatible D.aliasData
      (CycleParameters.ofGeometry G h index axial particular signed r) c := by
  refine ⟨D.gauge, D.strip, D.time, D.index_eq, ?_, D.temporal⟩
  funext n
  simpa only [D.time, D.index_eq] using D.fast n

end StaticData

/-- Transport of the primitive region hypothesis along an equality of coordinates. -/
private theorem primitive_region_transport {coord coord' a b : ℝ}
    {U : SlowRegion coord} {V : SlowRegion coord'} {c : Context Point} {u : State Point}
    (hc : coord = coord') (hU : HEq U V)
    (H : MeanStateRegularity.PrimitiveData U a b c u) :
    MeanStateRegularity.PrimitiveData V a b c u := by grind

/-- Transport of the moving-field hypothesis along an equality of coordinates. -/
private theorem moving_region_transport {coord coord' a b : ℝ}
    {U : SlowRegion coord} {V : SlowRegion coord'} {f : MeanIncrementBounds.Field Point}
    (hc : coord = coord') (hU : HEq U V)
    (H : GaugeMomentBalances.MovingField U a b f) :
    GaugeMomentBalances.MovingField V a b f := by grind

/-- Regions equal up to their coordinate have the same carrier. -/
private theorem region_carrier_eq {coord coord' : ℝ} {U : SlowRegion coord} {V : SlowRegion coord'}
    (hc : coord = coord') (hU : HEq U V) : U.carrier = V.carrier := by grind

section Assemble

variable {ι : Type} (G : SignedMeanGain.Geometry)
    (h : ℝ) (index : ℕ → ℕ) (axial : Plane × Plane)
    (particular : ι → ParticularParameters CycleSlow)
    (signed : ι → PeriodizedSignedParameters Point TorusInverse.Frequency)
    (r : RankData Plane) (c : Context Point) (x : CycleState ι)
    (primary : ι → HarmonicBlock Point) (P : ι → ℕ → Point → ℝ)
    (S : ι → ℕ → Set Point) {σ κ : ℝ}

local notation "p" => CycleParameters.ofGeometry G h index axial particular signed r
local notation "v" => x.coefficients
local notation "u" => x.state

/-- The invariant and the wave data of a cycle, with the rank geometry of the current state and
the graph form of its operators, give the regularity data of the mean equation for the cycle
step. -/
private theorem meanEquation_stepData
    (H : CycleAnalyticInvariant G c primary P S σ x)
    (W : WaveData G p v c u P S σ κ)
    (hg : LocalRankDefect.RankGeometry G.gauge r G.region.carrier c u)
    (hgraph : ∃ slowTime : Plane × Plane,
      ∃ temporal : Plane,
        c.operators = graphOperators G.gauge.radial c.operators.epsilon c.operators.fastCoefficient
          axial slowTime temporal) :
    CycleMeanEquation.StepData G.region p v c u := by
  obtain ⟨hXP, hXS⟩ := W.covariance_moving H.oscillationSmooth H.oscillationPeriodic
  have hPrimitive : MeanStateRegularity.PrimitiveData G.region G.gauge.radial.inner
      G.gauge.radial.outer c u := by
    simpa only [G.inner_eq, G.outer_eq] using H.primitives
  have hXPg : ∀ i j, GaugeMomentBalances.MovingField G.region G.gauge.radial.inner
      G.gauge.radial.outer (SignedMeanGain.covarianceIncrement (u).oscillation
        ((p).particularVelocity v c u) i j) := by
    simpa only [G.inner_eq, G.outer_eq] using hXP
  have hXSg : ∀ i j, GaugeMomentBalances.MovingField G.region G.gauge.radial.inner
      G.gauge.radial.outer
          (SignedMeanGain.covarianceIncrement ((p).afterParticular v c u).oscillation
        ((p).signedVelocity v c u) i j) := by
    simpa only [G.inner_eq, G.outer_eq] using hXS
  exact {
    inner_pos := G.inner_pos
    exponent_pos := G.exponent_pos
    length := G.length_eq
    domain := fun z hz ↦ ⟨G.strip_radius_pos hz, G.strip_subset hz⟩
    primitive := hPrimitive
    particular_covariance := hXPg
    signed_covariance := hXSg
    rank := hg
    operators := hgraph
    particular_regular := fun l ↦ {
      phase := H.phase l
      velocity := fun n i j ↦ (W.particularSmooth l n i j).mono G.strip_subset
      pressure := fun n j ↦ (W.particularPressureSmooth l n j).mono G.strip_subset }
    signed_regular := fun l ↦ {
      phase := by simp only [(W.carrier l).phase]; exact H.phase l
      velocity := fun n i j ↦ (W.signedSmooth l n i j).mono G.strip_subset
      pressure := fun n j ↦ (W.signedPressureSmooth l n j).mono G.strip_subset }
    particular_solenoidal := W.particularSolenoidal
    signed_solenoidal := W.signedSolenoidal
    angular := H.angular
    signed_carrier := W.carrier }

/-- Assemble the invariant after the quantitative mean calculation.
The public preservation theorem `step` derives those mean inputs from
the same finite waves and measured cross defects. -/
private theorem assemble
    (H : CycleAnalyticInvariant G c primary P S σ x)
    (W : WaveData G p v c u P S σ κ)
    (hσ : 1 / 5 ≤ σ) (hκsmall : κ ≤ 1 / 200)
    (ho : OperatorBounds G.strip c.operators κ) (hb : BaseBounds G.strip c.base)
    (hR : ∀ z ∈ G.strip.domain, 0 < c.operators.radius z)
    (hS : ∀ l n, IsClosed (S l n)) {C : ℕ → ι → Set Point}
    (hSC : ∀ l n, S l n ⊆ C n l)
    (hNormal : ∀ i, LocalizedWaveBounds.LocalUnweighted G.strip C 0
      (fun n l z ↦ HarmonicMeanInteraction.slowNormal c ho hR ((v).blocks l).phase n z i))
    (hFreq : LocalizedWaveBounds.LocalUnweighted G.strip C (-(1 / 2))
      (fun n l _ ↦ ((v).blocks l).frequency n))
    (hAng : LocalizedWaveBounds.LocalUnweighted G.strip C (-(1 / 2))
      (fun n l _ ↦ (((v).blocks l).angularFrequency n : ℝ)))
    (hP0 : ∀ l n z, z ∈ G.strip.domain → 0 ≤ P l n z)
    (hP1 : ∀ l n z, z ∈ G.strip.domain → P l n z ≤ 1)
    (hg : LocalRankDefect.RankGeometry G.gauge r G.region.carrier c u)
    (hrlength : ∀ n z, z ∈ G.region.carrier → r.length n z = qLength G.coord z)
    (hrleft : G.patch.a ≤ r.inner) (hrright : r.outer ≤ G.patch.b)
    (hgraph : ∃ slowTime : Plane × Plane,
      ∃ temporal : Plane,
        c.operators = graphOperators G.gauge.radial c.operators.epsilon c.operators.fastCoefficient
          axial slowTime temporal)
    (hCovP : SignedMeanGain.TensorClass G.strip (1 + σ)
      (SignedMeanGain.covarianceIncrement (u).oscillation ((p).particularVelocity v c u)))
    (hCovS : SignedMeanGain.TensorClass G.strip (1 + σ - κ)
      (SignedMeanGain.covarianceIncrement ((p).afterParticular v c u).oscillation
          ((p).signedVelocity v c u)))
    (hTemporal : IncrementBounds G.strip (1 + σ - 2 * κ) ((p).temporalIncrement v c u))
    (hRank : IncrementBounds G.strip (1 + σ - 2 * κ) ((p).rankIncrement v c u))
    (hCumulative : CorrectionState.CumulativeBounds G.strip ((p).next v c u))
    (hDebt : DefectBounds G.slowStrip (σ + 1 / 10) c ((p).next v c u))
    (hTheta : MeanClass G.strip (1 + (σ + 1 / 10)) (((p).next v c u).thetaResidual c))
    (hAxial : MeanClass G.strip (1 + (σ + 1 / 10))
      (((p).next v c u).axialResidual c - fun n z ↦
        temporalAliasState G.gauge h index c ((p).afterSigned v c u) n (z, 0) 2))
    (hAxis : ∀ β, MeanClass G.strip β ((p).nextAxisymmetricAlias v c u x.axisymmetricAlias)) :
    CycleAnalyticInvariant G c primary P S (σ+1/10) (CycleState.step p c x) := by
  have hsigned := W.signed (show κ ≤ 1/2 by linarith)
  have hzpart n l z (hz : z ∈ G.strip.domain) (hn : z ∉ C n l) i j hj :=
    W.particular_zero_germ hS l n (G.strip_subset hz) (fun hmem ↦ hn (hSC l n hmem)) i j hj
  have hzsigned n l z (hz : z ∈ G.strip.domain) (hn : z ∉ C n l) i j hj :=
    W.signed_zero_germ hS l n (G.strip_subset hz) (fun hmem ↦ hn (hSC l n hmem)) i j hj
  have hNewSupport := (p).next_inputSupport v c u H.inputSupport W.particularSupport W.signedSupport
  have hNewReal := (p).next_realCoefficients v c u H.realCoefficients
  have hzfinal n l z (hz : z ∈ G.strip.domain) (hn : z ∉ C n l) i j hj :=
    velocity_zero_germ_of_inputSupport G.domain_open hS hNewSupport hNewReal l n
      (G.strip_subset hz) (fun hmem ↦ hn (hSC l n hmem)) i j hj
  obtain ⟨hAfter, hSolenoidal⟩ := (p).waveStages_residual_gain v c u hσ hκsmall ho hR hb
    H.cumulative.velocity W.carrier H.wave W.particular hsigned
    (fun l n j ↦ (H.pressureCoefficientSmooth l n j).mono G.strip_subset)
    (fun l n j ↦ (W.particularPressureSmooth l n j).mono G.strip_subset)
    (fun l n j ↦ (W.signedPressureSmooth l n j).mono G.strip_subset)
    H.zeroVelocity H.bands.velocityPressure H.phase H.frequency H.angular H.solenoidal
    W.particularSolenoidal W.signedSolenoidal hNormal hFreq hAng hzpart hzsigned hP0 hP1
    W.particularLinear W.signedLinear
  obtain ⟨hWave, hDifference⟩ := (p).finalBlock_uniform_cumulative v c u primary hσ hκsmall
    H.wave H.difference W.particular hsigned
  have hResidual := (p).meanStages_residual_gain v c u hκsmall ho hR hb.smooth
    H.cumulative.velocity.smooth hTemporal hRank (fun i j _ ↦ hWave i j)
    hNormal hFreq hAng hzfinal hAfter
  have hPressure := (p).finalBlock_pressure_cumulative v c u hσ hκsmall
    H.pressure W.particularPressure W.signedPressure
  have hStep := meanEquation_stepData G h index axial particular signed r c x primary P S H W
    hg hgraph
  have hpr := (p).next_primitive v c u G.region G.inner_pos G.exponent_pos G.length_eq
    hStep.primitive hStep.particular_covariance hStep.signed_covariance hg
  have hmass := (p).next_zeroMassesOn v c u G.region G.inner_pos G.exponent_pos G.length_eq
    hStep.primitive hStep.particular_covariance hStep.signed_covariance hg hrlength
    (G.inner_eq ▸ hrleft) (G.outer_eq ▸ hrright) H.masses
  have hAlias := H.representation.alias_eq_lift H.aliasCoefficients
  have hAliasContinuous : AngularContinuous (u).errors.aliasError := by
    rw [hAlias]
    exact fun n z i ↦ (continuous_const : Continuous fun _ : ℝ ↦ x.axisymmetricAlias n z i)
  have hAliasMean : angularMeanVector (u).errors.aliasError = x.axisymmetricAlias := by
    rw [hAlias]
    funext n z i
    exact congrFun₂ (angularAverage_axisymmetric fun n z ↦ x.axisymmetricAlias n z i) n z
  have hGaussianMeans (i : Fin 3) : MeanClass G.strip (1+(σ+1/10))
      (fun n z ↦ angularMeanVector (u).errors.gaussian n z i) := by
    rw [H.gaussianMean]
    exact MemClass.zero (fun _ z hz ↦ G.strip.zeta_nonneg z hz)
  have hAliasMeans (i : Fin 3) : MeanClass G.strip (1+(σ+1/10))
      (fun n z ↦ angularMeanVector (u).errors.aliasError n z i) := by
    rw [hAliasMean]
    exact (H.axisFlat _).map (ContinuousLinearMap.proj i)
  have hMean := (p).next_meanResidualBounds v c u H.angular W.carrier
    (fun n z hz i ↦ H.baseAngular n z (G.strip_subset hz) i)
    H.representation.gaussian_angularContinuous hAliasContinuous hTheta hAxial
    (hGaussianMeans 1) (hGaussianMeans 2) (hAliasMeans 1) (hAliasMeans 2)
  refine {
    representation := (p).next_representation v c u H.representation W.carrier
    bands := (p).next_coefficient_bands v c u H.bands
    realCoefficients := hNewReal
    inputSupport := hNewSupport
    sourceBand := (p).next_residual_band v c u H.bands
    zeroVelocity := (p).finalBlock_zero v c u H.zeroVelocity
    zeroPressure := (p).finalBlock_pressure_zero v c u H.zeroPressure
    carrier := fun l ↦ ⟨(H.carrier l).frequency, (H.carrier l).phase, (H.carrier l).angular⟩
    phase := H.phase
    frequency := H.frequency
    angular := H.angular
    coefficientSmooth := fun l n i j ↦
      ((H.coefficientSmooth l n i j).add (W.particularSmooth l n i j)).add (W.signedSmooth l n i j)
    pressureCoefficientSmooth := fun l n j ↦
      ((H.pressureCoefficientSmooth l n j).add (W.particularPressureSmooth l n j)).add
        (W.signedPressureSmooth l n j)
    gaussianCoefficientSmooth := fun l n i j ↦
      ((H.gaussianCoefficientSmooth l n i j).add (W.particularGaussianSmooth l n i j)).add
        (W.signedGaussianSmooth l n i j)
    solenoidal := hSolenoidal
    wave := hWave
    pressure := hPressure
    difference := hDifference
    cumulative := hCumulative
    covariance := (p).next_covariance_mem v c u (by linarith : (1:ℝ) ≤ 1+σ)
      (by linarith : (1:ℝ) ≤ 1+σ-κ) H.covariance hCovP hCovS
    residual := hResidual
    mean := hMean
    meanHypotheses := hStep.next_meanHypotheses H.meanHypotheses
    debt := hDebt
    primitives := G.inner_eq ▸ G.outer_eq ▸ hpr.1
    reconstructed := hpr.2
    masses := hmass
    oscillationSmooth :=
        (p).next_oscillation_smooth v c u H.oscillationSmooth W.particularField W.signedField
    oscillatoryPressureSmooth := fun n ↦ (p).next_oscillatoryPressure v c u ▸
      ((H.oscillatoryPressureSmooth n).add (W.particularPressureField n)).add
        (W.signedPressureField n)
    oscillationPeriodic := (p).next_oscillation_periodic v c u H.oscillationPeriodic
      W.particularPeriodic W.signedPeriodic
    oscillationSupport := (p).next_oscillation_support v c u H.oscillationSupport
      W.particularRadialSupport W.signedRadialSupport
    gaussianFlat := fun β ↦ (p).next_gaussian_mem v c u (H.gaussianFlat β)
      (W.particularGaussian β) (W.signedGaussian β)
    gaussianMean := ((p).next_gaussian_angularMean v c u H.angular W.carrier
      H.representation.gaussian_angularContinuous).trans H.gaussianMean
    aliasCoefficients := H.aliasCoefficients
    axisFlat := hAxis
    baseAngular := fun n z hz i ↦ (p).next_base_error v c u ▸ H.baseAngular n z hz i }

end Assemble

section Preservation

variable {ι : Type} (G : SignedMeanGain.Geometry)
    (h : ℝ) (index : ℕ → ℕ) (axial : Plane × Plane)
    (particular : ι → ParticularParameters CycleSlow)
    (signed : ι → PeriodizedSignedParameters Point TorusInverse.Frequency)
    (r : RankData Plane) (c : Context Point) (x : CycleState ι)
    (primary : ι → HarmonicBlock Point) (P : ι → ℕ → Point → ℝ)
    (S : ι → ℕ → Set Point) {σ κ : ℝ}

local notation "p" => CycleParameters.ofGeometry G h index axial particular signed r
local notation "v" => x.coefficients
local notation "u" => x.state

/-- The remaining inputs to one cycle are on its native waves and
their fixed geometric assembly. The only leading-covariance identity is
on a fixed tail; the finite head is retained by the proof. -/
structure StepData (D : StaticData G h index axial r c κ)
    (H : CycleAnalyticInvariant G c primary P S σ x) (hσ : 1 / 5 ≤ σ) where
  /-- The particular and signed wave families satisfy the analytic wave hypotheses. -/
  waves : WaveData G p v c u P S σ κ
  /-- A common band limit for the primary amplitudes. -/
  primaryBand : ℕ
  /-- Every primary amplitude has the common band limit. -/
  primary_band : ∀ l, (primary l).BandLimited primaryBand
  /-- Every wave envelope is nonnegative on the strip. -/
  envelope_nonneg : ∀ l n z, z ∈ G.strip.domain → 0 ≤ P l n z
  /-- Every wave envelope is at most one on the strip. -/
  envelope_le_one : ∀ l n z, z ∈ G.strip.domain → P l n z ≤ 1
  /-- The cells of each harmonic and label, containing the wave carriers. -/
  cells : ℕ → ι → Set Point
  /-- Every wave carrier is closed in every band. -/
  carrier_closed : ∀ l n, IsClosed (S l n)
  /-- Each wave carrier lies in its assigned cell. -/
  carrier_cells : ∀ l n, S l n ⊆ cells n l
  /-- The slow normal coefficients satisfy localized unweighted bounds of order zero. -/
  normal : ∀ i, LocalizedWaveBounds.LocalUnweighted G.strip cells 0
    (fun n l z ↦ HarmonicMeanInteraction.slowNormal c D.operators
      (fun _ hz ↦ D.radius_pos hz) ((v).blocks l).phase n z i)
  /-- The wave frequencies satisfy localized bounds of order minus one half. -/
  frequency : LocalizedWaveBounds.LocalUnweighted G.strip cells (-(1/2))
    (fun n l _ ↦ ((v).blocks l).frequency n)
  /-- The integer angular frequencies satisfy localized bounds of order minus one half. -/
  angular : LocalizedWaveBounds.LocalUnweighted G.strip cells (-(1/2))
    (fun n l _ ↦ (((v).blocks l).angularFrequency n : ℝ))
  /-- The fixed geometric assembly of the signed wave family. -/
  assembly : SignedMeanGain.Assembly
    ((p).signedFamily v c u primary P hσ primaryBand primary_band H.bands H.carrier waves.carrier
      H.wave H.difference waves.particular waves.tangent waves.curl
      envelope_nonneg envelope_le_one H.angular)
  /-- The geometric assembly uses exactly the original wave labels. -/
  labels : assembly.labels = (v).labels
  /-- The original oscillations have the supports required by the assembly. -/
  old_support : LabelSumBounds.SupportedOscillations assembly.slots assembly.label assembly.window
    assembly.auxiliary G.strip.domain (fun l ↦ ((v).blocks l).oscillation)
  /-- The particular oscillations have the supports required by the assembly. -/
  particular_support :
      LabelSumBounds.SupportedOscillations assembly.slots assembly.label assembly.window
    assembly.auxiliary G.strip.domain (fun l ↦ ((p).particularBlock v c u l).oscillation)
  /-- The assembled primary field is smooth in coordinates and angle. -/
  primary_smooth :
      WaveStateRegularity.AngularSmooth G.domain (SignedMeanGain.primaryField _ assembly)
  /-- The assembled primary field has the carrier periodicity. -/
  primary_periodic : OscillationPeriodic G.region.carrier (SignedMeanGain.primaryField _ assembly)
  /-- The rank defect has the prescribed local geometry. -/
  rank_geometry : LocalRankDefect.RankGeometry G.gauge r G.region.carrier c u
  /-- The first harmonic of the tail on which the cross stress is the requested stress. -/
  tailStart : ℕ
  /-- On the band tail, the cross-stress means equal the requested stress. -/
  cross_tail : ∀ n, tailStart ≤ n → ∀ z ∈ G.strip.domain, ∀ i : Fin 2,
    StateMomentBalances.meanBar (SignedMeanGain.crossTensor _ assembly 0 i.succ) n z =
      LocalSignedRequest.requestedStress G.patch G.coord c ((p).afterParticular v c u) n z i

/-- In addition to preservation, keep the increments needed by
the physical-stage estimates. -/
structure StepResult : Prop where
  /-- One correction step improves the analytic-invariant exponent by one tenth. -/
  invariant : CycleAnalyticInvariant G c primary P S (σ+1/10) (CycleState.step p c x)
  /-- The temporal increment satisfies bounds with exponent `1 + σ - 2κ`. -/
  temporal : IncrementBounds G.strip (1+σ-2*κ) ((p).temporalIncrement v c u)
  /-- The rank increment satisfies bounds with exponent `1 + σ - 2κ`. -/
  rank : IncrementBounds G.strip (1+σ-2*κ) ((p).rankIncrement v c u)
  /-- The pressure increment belongs to the mean class with exponent `1 + σ - 2κ`. -/
  pressure : MeanClass G.strip (1+σ-2*κ) (((p).next v c u).pressure - (u).pressure)
  /-- The axial residual after the signed correction has exponent `1 + σ - 2κ`. -/
  afterSignedAxial : MeanClass G.strip (1+σ-2*κ) (((p).afterSigned v c u).axialResidual c)

/-- The complete analytic step, with covariance estimates,
finite-head cross defects, temporal/rank reconstruction, and all error
bookkeeping derived in the proof. -/
theorem step (D : StaticData G h index axial r c κ)
    (H : CycleAnalyticInvariant G c primary P S σ x)
    (hσ : 1 / 5 ≤ σ) (hκsmall : κ ≤ 1 / 200)
    (d : StepData G h index axial particular signed r c x primary P S D H hσ) :
    StepResult G h index axial particular signed r c x primary P S (σ := σ) (κ := κ) := by
  let W := d.waves
  let F := (p).signedFamily v c u primary P hσ d.primaryBand d.primary_band H.bands H.carrier
    W.carrier H.wave H.difference W.particular W.tangent W.curl d.envelope_nonneg d.envelope_le_one
        H.angular
  let a : SignedMeanGain.Assembly F := d.assembly
  have halabels : a.labels = (v).labels := d.labels
  have hκ : 0 ≤ κ := D.operators.kappa_nonneg
  have hfixed : (reconstructState G.gauge c u).pressure = (u).pressure :=
    congrArg (fun z : State Point ↦ z.pressure) H.reconstructed
  have hrep₀ : (u).oscillation =
      LabelSumBounds.fieldSum a.labels (fun l ↦ ((v).blocks l).oscillation) := by
    rw [halabels]
    exact funext₃ H.representation.velocity
  have hCov₀ := assembledCovarianceIncrement_mem (show (1:ℝ)/2 ≤ 1/2+σ by linarith)
    a.labels a.label a.injective a.level a.window a.window_continuous a.auxiliary
    (v).blocks ((p).particularBlock v c u) (v).residualBand H.bands.velocityPressure
    ((p).particularBlock_band v c u) (fun _ ↦ ⟨rfl, rfl, rfl⟩)
    (fun i j _ ↦ H.wave i j) (fun i j _ ↦ W.particular i j)
    H.zeroVelocity ((p).particularBlock_zero v c u) d.envelope_nonneg d.envelope_le_one H.angular
    d.old_support d.particular_support u hrep₀
  have hCovP : SignedMeanGain.TensorClass G.strip (1+σ)
      (SignedMeanGain.covarianceIncrement (u).oscillation ((p).particularVelocity v c u)) := by
    simp only [halabels, CycleParameters.particularVelocity,
      show (1:ℝ)/2+(1/2+σ) = 1+σ by ring] at hCov₀ ⊢
    exact hCov₀
  have hrep₁ : ((p).afterParticular v c u).oscillation = SignedMeanGain.oldField F a := by
    simpa only [SignedMeanGain.oldField, halabels, F, CycleParameters.signedFamily] using
      (p).beforeSignedBlock_represents v c u H.representation
  have hw₂ : SignedMeanGain.tangentField F a + SignedMeanGain.curlField F a =
      (p).signedVelocity v c u := by
    simpa only [SignedMeanGain.tangentField, SignedMeanGain.curlField, F,
      CycleParameters.signedFamily, halabels] using ((p).signedVelocity_split v c u).symm
  have hCovS : SignedMeanGain.TensorClass G.strip (1+σ-κ)
      (SignedMeanGain.covarianceIncrement ((p).afterParticular v c u).oscillation
        ((p).signedVelocity v c u)) := by
    have hh := (SignedMeanGain.signed_tensor_bounds hσ hκsmall F a).1
    rwa [SignedMeanGain.incrementTensor, ← hrep₁, hw₂] at hh
  obtain ⟨hXP, hXS⟩ := W.covariance_moving H.oscillationSmooth H.oscillationPeriodic
  have hXSFamily :
      ∀ i j, SignedMeanGain.MovingField G (SignedMeanGain.incrementTensor F a i j) := by
    rw [SignedMeanGain.incrementTensor, ← hrep₁, hw₂]
    exact hXS
  have hCross : ∀ i j, SignedMeanGain.MovingField G (SignedMeanGain.crossTensor F a i j) := by
    have hT := W.tangentField
    have hTP := W.tangentPeriodic
    have hTS := W.tangentRadialSupport
    simp only [← halabels] at hT hTP hTS
    exact symmetricCovariance_moving G.region d.primary_smooth hT hTS d.primary_periodic hTP
  obtain ⟨hθ, hz⟩ := H.raw_mean_bounds
  obtain ⟨_, _, hθ₁, hz₁, _, _⟩ := waveStage_mean_gain G c u ((p).particularVelocity v c u)
    ((p).particularPressure v c u) ((p).particularGaussian v c u) hσ hκ hκsmall H.primitives
    D.operators D.base H.cumulative hfixed hθ hz H.debt hXP hCovP
  have H₁ := H.primitives.waveStage G.gauge ((p).particularVelocity v c u)
    ((p).particularPressure v c u) ((p).particularGaussian v c u) hXP
  have hDefects := SignedCrossDefectClass.residual_defects_all_exponents_of_primitive G c
    ((p).afterParticular v c u) F a hCross H₁ rfl hθ₁ hz₁ d.tailStart d.cross_tail
  have H₂ := H₁.waveStage G.gauge ((p).signedVelocity v c u)
    ((p).signedPressure v c u) ((p).signedGaussian v c u) hXS
  have H₂g : MeanStateRegularity.PrimitiveData G.region G.gauge.radial.inner G.gauge.radial.outer
      c ((p).afterSigned v c u) := G.inner_eq ▸ G.outer_eq ▸ H₂
  have HT := MeanStageRegularity.temporalStage_primitive H₂g G.inner_pos G.exponent_pos G.length_eq
    rfl h index axial
  have HG :=
      MeanStageRegularity.rankGeometry_of_primitiveData HT G.inner_pos G.gauge.radial.inner_lt_outer
        d.rank_geometry
  have hMean := CrossBasedMeanComposition.CycleParameters.mean_gain_of_waves_of_cross_defects
    G h index axial particular signed r v c u primary P hσ d.primaryBand d.primary_band H.bands
    H.carrier W.carrier H.wave H.difference W.particular W.tangent W.curl
    d.envelope_nonneg d.envelope_le_one H.angular a halabels H.representation H.zeroVelocity
    ((p).particularBlock_zero v c u) d.old_support d.particular_support hκ hκsmall H.primitives
    D.operators_eq (by simpa only [D.operators_eq] using D.operators) D.base H.cumulative hfixed
    (fun n z hz ↦ (H.masses n z hz).1) (fun n z hz ↦ (H.masses n z hz).2)
    hθ hz H.debt hXP hXSFamily hCross (hDefects (1+σ+17/100+κ)).1 (hDefects (1+σ+17/100+κ)).2
    D.time_nonneg D.slow_scale D.aliasData.gap D.index_lower D.temporal D.fast
    D.angular_slow D.axial_slow HG D.rankParameters D.rankCoefficient_ne D.rank_left D.rank_right
  obtain ⟨_, hSz, _, hT, hRank, hPressure, hCumulative, hDebt, hTheta, hAxial⟩ := hMean
  have HAlias :
      MeanStateRegularity.PrimitiveData D.aliasData.region D.aliasData.inner D.aliasData.outer c
      u := by
    simpa only [D.inner, D.outer] using primitive_region_transport D.coord D.region H.primitives
  have hXPAlias :
      ∀ i j, GaugeMomentBalances.MovingField D.aliasData.region D.aliasData.inner D.aliasData.outer
      (SignedMeanGain.covarianceIncrement (u).oscillation ((p).particularVelocity v c u) i j) := by
    simpa only [D.inner, D.outer] using fun i j ↦ moving_region_transport D.coord D.region (hXP i j)
  have hXSAlias :
      ∀ i j, GaugeMomentBalances.MovingField D.aliasData.region D.aliasData.inner D.aliasData.outer
      (SignedMeanGain.covarianceIncrement ((p).afterParticular v c u).oscillation
          ((p).signedVelocity v c u) i j) := by
    simpa only [D.inner, D.outer] using fun i j ↦ moving_region_transport D.coord D.region (hXS i j)
  have hRankAlias : LocalRankDefect.RankGeometry G.gauge r D.aliasData.region.carrier c u := by
    simpa only [region_carrier_eq D.coord D.region] using d.rank_geometry
  have hAxis := SelectedCycleExcluded.nextAxisymmetricAlias_all_powers D.aliasData p v c u
    (D.compatible particular signed) HAlias hXPAlias hXSAlias hRankAlias D.operators D.base
    H.cumulative hCumulative H.covariance
    (fun i j ↦ (hCovP i j).mono_exponent (show (1:ℝ) ≤ 1+σ by linarith))
    (fun i j ↦ (hCovS i j).mono_exponent (show (1:ℝ) ≤ 1+σ-κ by linarith))
    hSz x.axisymmetricAlias H.axisFlat
  have hFull := assemble G h index axial particular signed r c x primary P S H W hσ hκsmall
    D.operators D.base (fun _ hz ↦ D.radius_pos hz) d.carrier_closed d.carrier_cells
    d.normal d.frequency d.angular d.envelope_nonneg d.envelope_le_one d.rank_geometry
    D.rankParameters.length D.rank_left.le D.rank_right.le D.graph
    hCovP hCovS hT hRank hCumulative hDebt hTheta hAxial hAxis
  exact ⟨hFull, hT, hRank, hPressure, hSz⟩

end Preservation

end NavierStokes.CorrectionAnalyticStep
