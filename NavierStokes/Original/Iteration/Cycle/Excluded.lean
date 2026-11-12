/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Construction
import NavierStokes.Original.Mean.Gauge.Bounds.Excluded

/-!
# Every-power bounds for the axisymmetric alias of a cycle

One cycle adds three aliases to the stored axisymmetric alias: the temporal alias of the state
after the signed stage, the pressure alias after the rank stage, and minus the pressure alias of
the incoming state. All three are evaluated with one similarity gauge, strip, covering index and
fast operator. The primitive regularity of the intermediate states, the cumulative bounds and the
covariance classes then feed the excluded-alias estimates of `GaugeExcludedBounds`.

## Main definitions

* `SimilarityData`: the numerical and geometric data of the similarity estimates.
* `Compatible`: the cycle parameters and context use exactly the similarity data.

## Main results

* `nextAxisymmetricAlias_all_powers`: if the stored alias lies in every mean class `β`, so does
  the next alias.
-/

open NavierStokes.MeanStateRegularity (Point)

noncomputable section

namespace NavierStokes.SelectedCycleExcluded

open Set Function Filter WeightedClasses MeanIncrementBounds CorrectionState
open CorrectionStep VariableGaugeMean MeanStateRegularity
open LocalSignedRequest hiding Point
open scoped ContDiff Topology BigOperators

/-- Numerical and geometric data of the similarity estimates for the excluded aliases. -/
structure SimilarityData where
  /-- The exponent `h`. -/
  h : ℝ
  /-- `h` is positive. -/
  h_pos : 0 < h
  /-- Inner patch radius. -/
  inner : ℝ
  /-- Outer patch radius. -/
  outer : ℝ
  /-- The inner radius is positive. -/
  inner_pos : 0 < inner
  /-- The radii are ordered. -/
  inner_lt_outer : inner < outer
  /-- Weight exponent at the left strip edge. -/
  leftWeight : ℝ
  /-- Weight exponent at the right strip edge. -/
  rightWeight : ℝ
  /-- The left weight is positive. -/
  left_pos : 0 < leftWeight
  /-- The right weight is positive. -/
  right_pos : 0 < rightWeight
  /-- Normalization factor of the gauge. -/
  baseScale : ℝ
  /-- The normalization factor is nonzero. -/
  baseScale_ne : baseScale ≠ 0
  /-- The slow region of the strip. -/
  region : SlowRegion (2 * h)
  /-- The common covering index of each band. -/
  index : ℕ → ℕ
  /-- Allowed distance between the common and the native index. -/
  gap : ℕ
  /-- The native index is at most `index n + gap`. -/
  index_lower : ∀ n, ChartScales.nativeIndex h n ≤ index n + gap
  /-- The common index is at most `nativeIndex n + gap`. -/
  index_upper : ∀ n, index n ≤ ChartScales.nativeIndex h n + gap
  /-- The slow scale of each band. -/
  slow : ℕ → ℝ
  /-- The slow scale is at least `1`. -/
  slow_one : ∀ n, 1 ≤ slow n
  /-- The slow scale dominates `S n`. -/
  slow_scale : ∀ n, ChartScales.S n ≤ slow n

/-- The strip of the similarity data. -/
noncomputable def SimilarityData.strip (d : SimilarityData) : StripData Point :=
  GaugeExcludedBounds.movingStrip (b := d.outer) d.region d.inner_pos d.left_pos d.right_pos
    d.h_pos d.slow d.slow_one

/-- The similarity gauge built from `h`, the radii, the base scale and the index. -/
noncomputable def SimilarityData.gauge (d : SimilarityData) : GaugeData Plane :=
  GaugeExcludedBounds.movingGauge d.h d.inner d.outer d.baseScale d.inner_lt_outer d.index

/-- The cycle parameters `p` and context `c` use the gauge, strip, time exponent, common
index, fast coefficient and temporal vector of the similarity data `d`. -/
structure Compatible {ι : Type} (d : SimilarityData) (p : CycleParameters ι)
    (c : Context Point) : Prop where
  /-- Same gauge. -/
  gauge : p.gauge = d.gauge
  /-- Same strip. -/
  strip : p.strip = d.strip
  /-- The time exponent is `h`. -/
  time : p.timeExponent = d.h
  /-- Same common index. -/
  index : p.commonIndex = d.index
  /-- The fast coefficient of band `n` is `T_g^{index n} Q_n^{1+h}`. -/
  fast : c.operators.fastCoefficient =
    fun n ↦ ChartScales.Tg ^ d.index n * ChartScales.Q n ^ (1 + d.h)
  /-- The temporal vector is the temporal torus direction. -/
  temporal : c.operators.vT = (0, (0, TorusInverse.vector .temporal))

section AliasBounds

variable {ι : Type} (d : SimilarityData) (p : CycleParameters ι) (v : CycleCoefficients ι)
  (c : Context Point) (u : State Point) (matchData : Compatible d p c)

include matchData

/-- If the stored alias lies in every mean class, so does the next alias: the temporal
alias after the signed stage and the difference of the pressure aliases after the rank
stage and before the cycle are bounded by `GaugeExcludedBounds` with the data `d`. -/
theorem nextAxisymmetricAlias_all_powers {κ α γ : ℝ}
    (H : PrimitiveData d.region d.inner d.outer c u)
    (hX₁ : ∀ i j, GaugeMomentBalances.MovingField d.region d.inner d.outer
      (SignedMeanGain.covarianceIncrement u.oscillation (p.particularVelocity v c u) i j))
    (hX₂ : ∀ i j, GaugeMomentBalances.MovingField d.region d.inner d.outer
      (SignedMeanGain.covarianceIncrement (p.afterParticular v c u).oscillation
        (p.signedVelocity v c u) i j))
    (hrank : LocalRankDefect.RankGeometry p.gauge p.rank d.region.carrier c u)
    (ho : OperatorBounds p.strip c.operators κ) (hb : BaseBounds p.strip c.base)
    (hu : CorrectionState.CumulativeBounds p.strip u)
    (hnext : CorrectionState.CumulativeBounds p.strip (p.next v c u))
    (hW : ∀ i j, MeanClass p.strip γ (u.covariance i j))
    (hCov₁ : ∀ i j, MeanClass p.strip γ
      (SignedMeanGain.covarianceIncrement u.oscillation (p.particularVelocity v c u) i j))
    (hCov₂ : ∀ i j, MeanClass p.strip γ
      (SignedMeanGain.covarianceIncrement (p.afterParticular v c u).oscillation
        (p.signedVelocity v c u) i j))
    (hraw : MeanClass p.strip α ((p.afterSigned v c u).axialResidual c))
    (axis : AxisymmetricAlias) (haxis : ∀ β : ℝ, MeanClass p.strip β axis) :
    ∀ β : ℝ, MeanClass p.strip β (p.nextAxisymmetricAlias v c u axis) := by
  rw [matchData.strip] at ho hb hu hnext hW hCov₁ hCov₂ hraw haxis ⊢
  have hi : p.gauge.radial.inner = d.inner := by rw [matchData.gauge]; rfl
  have ho' : p.gauge.radial.outer = d.outer := by rw [matchData.gauge]; rfl
  have ha : 0 < p.gauge.radial.inner := by rw [hi]; exact d.inner_pos
  have hd : 0 < p.gauge.radial.exponent := by
    rw [matchData.gauge]
    exact ChartScales.radialExponent_pos d.h d.h_pos.le
  have hell : ∀ n, p.gauge.length n = qLength (2 * d.h) := by
    intro n
    rw [matchData.gauge]
    rfl
  have HP : PrimitiveData d.region p.gauge.radial.inner p.gauge.radial.outer c u := by
    simpa only [hi, ho'] using H
  have hXP₁ : ∀ i j,
      GaugeMomentBalances.MovingField d.region p.gauge.radial.inner p.gauge.radial.outer
        (SignedMeanGain.covarianceIncrement u.oscillation (p.particularVelocity v c u) i j) := by
    simpa only [hi, ho'] using hX₁
  have hXP₂ : ∀ i j,
      GaugeMomentBalances.MovingField d.region p.gauge.radial.inner p.gauge.radial.outer
        (SignedMeanGain.covarianceIncrement (p.afterParticular v c u).oscillation
          (p.signedVelocity v c u) i j) := by
    simpa only [hi, ho'] using hX₂
  -- Primitive regularity after the signed stage and after the rank stage.
  have H₁ := HP.waveStage p.gauge (p.particularVelocity v c u) (p.particularPressure v c u)
    (p.particularGaussian v c u) hXP₁
  have HS := H₁.waveStage p.gauge (p.signedVelocity v c u) (p.signedPressure v c u)
    (p.signedGaussian v c u) hXP₂
  have HT := MeanStageRegularity.temporalStage_primitive HS ha hd hell rfl
    p.timeExponent p.commonIndex p.axial
  have HR := MeanStageRegularity.rankStage_primitive HT
    (MeanStageRegularity.rankGeometry_of_primitiveData HT ha p.gauge.radial.inner_lt_outer hrank)
    hell p.axial
  rw [hi, ho'] at HS HR
  have hfixed : (reconstructState d.gauge c (p.afterSigned v c u)).pressure =
      (p.afterSigned v c u).pressure := by
    rw [← matchData.gauge]
    rfl
  have hcum : CorrectionState.CumulativeBounds d.strip (p.afterRank v c u) :=
    ⟨hnext.velocity, hnext.pressure⟩
  -- The temporal and rank stages leave the covariance unchanged, so after the rank stage
  -- it is the incoming covariance plus the two wave increments.
  have hcov : ∀ i j, MeanClass d.strip γ ((p.afterRank v c u).covariance i j) := by
    intro i j
    change MeanClass _ γ ((rankStageState p.gauge p.rank p.axial c
      (temporalStageState p.gauge p.timeExponent p.commonIndex p.axial c
        (SignedMeanGain.waveStage p.gauge c (p.afterParticular v c u) (p.signedVelocity v c u)
          (p.signedPressure v c u) (p.signedGaussian v c u)))).covariance i j)
    rw [LocalRankDefect.rankStage_covariance, GaugeDebtIncrement.temporalStage_covariance,
      SignedMeanGain.waveStage_covariance]
    change MeanClass _ γ ((SignedMeanGain.waveStage p.gauge c u
      (p.particularVelocity v c u) (p.particularPressure v c u)
      (p.particularGaussian v c u)).covariance i j + _)
    rw [SignedMeanGain.waveStage_covariance]
    exact ((hW i j).add (hCov₁ i j)).add (hCov₂ i j)
  intro β
  have htemporal : MeanClass d.strip β
      (fun n x ↦ temporalAliasState d.gauge d.h d.index c (p.afterSigned v c u) n (x, 0)) :=
    (GaugeExcludedBounds.temporalAliasState_mean_bounds d.region d.inner_pos d.inner_lt_outer
      d.left_pos d.right_pos d.h_pos d.baseScale_ne d.index d.gap d.index_lower d.index_upper
      d.slow d.slow_one d.slow_scale c (p.afterSigned v c u) HS hfixed
      matchData.fast matchData.temporal hraw β).1
  have hpressureNew : MeanClass d.strip β
      (fun n x ↦ pressureAliasState d.gauge c (p.afterRank v c u) n (x, 0)) :=
    (GaugeExcludedBounds.pressureAliasState_mean_bounds d.region d.inner_pos d.inner_lt_outer
      d.left_pos d.right_pos d.h_pos d.baseScale_ne d.index d.gap d.index_lower
      d.slow d.slow_one d.slow_scale c (p.afterRank v c u) HR ho hb hcum hcov β).1
  have hpressureOld : MeanClass d.strip β
      (fun n x ↦ pressureAliasState d.gauge c u n (x, 0)) :=
    (GaugeExcludedBounds.pressureAliasState_mean_bounds d.region d.inner_pos d.inner_lt_outer
      d.left_pos d.right_pos d.h_pos d.baseScale_ne d.index d.gap d.index_lower
      d.slow d.slow_one d.slow_scale c u H ho hb hu hW β).1
  have hsub := hpressureNew.add (hpressureOld.map (-ContinuousLinearMap.id ℝ (Fin 3 → ℝ)))
  simp only [_root_.neg_apply, ContinuousLinearMap.id_apply, ← sub_eq_add_neg] at hsub
  change MeanClass _ β (axis +
    (fun n x ↦
      temporalAliasState p.gauge p.timeExponent p.commonIndex c (p.afterSigned v c u) n (x, 0)) +
    ((fun n x ↦ pressureAliasState p.gauge c (p.afterRank v c u) n (x, 0)) -
      (fun n x ↦ pressureAliasState p.gauge c u n (x, 0))))
  rw [matchData.gauge, matchData.time, matchData.index]
  exact ((haxis β).add htemporal).add hsub

end AliasBounds

end NavierStokes.SelectedCycleExcluded
