/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Mean.Gauge.Balance.StateCoherence
import NavierStokes.Original.Iteration.Cycle.Rank.StateBounds
import NavierStokes.Original.Iteration.Context.RankPatch
import NavierStokes.Original.Iteration.Cycle.TemporalStateCoherence

/-!
# Coherence of the five-row rank correction

Section 8.7 checks that the constructions agree between charts. For the five-row rank correction of
(8.25), the debt, recomputed from the full incoming state, transports between charts, and primitive
chart data with the shared normalized inverse transport the rank increment before the variable-gauge
stream and pressure constructors are applied. `RankOn` records the scaling of the primitive rank
data between two charts.

## Main definitions

* `DebtRegular`: regularity of the fields entering the measured debts.
* `RankOn`: rank data related by the chart rescaling.
* `rankAddedState`: the state before the rank pressure is reconstructed.

## Main results

* `rankStageState_on`: the rank stage keeps related states related.
* `normalized_rank_on`: normalized rank data of two bands are related by `RankOn`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 8.7: the recomputation of the defects and the agreement between charts; Lemma 8.7: the
  five equations (8.25).
-/

noncomputable section

namespace NavierStokes.RankStateCoherence

open Set Function Filter
open scoped Topology ContDiff
open PhysicalResidualNaturality GaugeStateCoherence

variable {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Source moments of related fields transport between charts with factor `a / l^(m+1)`. -/
private theorem sourceMoment_on {l a : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) (k m : ℕ)
    {V : Set S} {U : Set T} (hU : IsOpen U) (hmap : MapsTo P V U)
    {f : PressureStream.Lift S → ℝ} {g : PressureStream.Lift T → ℝ}
    (he : ScalarOn (PhysicalMeanDomain.slowDomain V)
      (GaugeStateCoherence.chartEquiv l hl.ne' P k) a f g)
    (hg : ContDiffOn ℝ ∞ g (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U g) {s : S} (hs : s ∈ V) :
    MeanChartCompatibility.sourceMoment m f s =
      (a / l ^ (m + 1)) * MeanChartCompatibility.sourceMoment m g (P s) := by
  let G := PhysicalMeanDomain.freezeSlow (P s) g
  have hG : ContDiff ℝ ∞ G := VariableGaugeMean.freezeSlow_contDiff hU (hmap hs) hg
  have hGp : PressureStream.TorusPeriodicLift G := by
    intro R _ Y j
    exact hp R (P s) (hmap hs) Y j
  have hfiber : ∀ R Y, f (R, (s, Y)) =
      MeanChartCompatibility.coverPull l P.toContinuousLinearMap k a G (R, (s, Y)) := by
    intro R Y
    rw [GaugeStateCoherence.coverPull_eq l hl.ne' P k]
    exact he (R, (s, Y)) hs
  rw [show MeanChartCompatibility.sourceMoment m f s = MeanChartCompatibility.sourceMoment m
      (MeanChartCompatibility.coverPull l P.toContinuousLinearMap k a G) s from
    PhysicalMeanDomain.liftedPressureMass_fiberLocal _ _ s
      (fun R Y ↦ congrArg (R ^ m * ·) (hfiber R Y)) 0 0,
    MeanChartCompatibility.sourceMoment_coverPull hl P.toContinuousLinearMap k m a hG hGp]
  rfl

/-- Smoothness and periodicity of the reference fields entering the three measured debts. -/
structure DebtRegular (U : Set T) (C : CorrectionState.Context (PressureStream.Lift T))
    (u : CorrectionState.State (PressureStream.Lift T)) (n : ℕ) : Prop where
  /-- The radial moment-debt integrand is smooth on the slow physical domain. -/
  radial : ContDiffOn ℝ ∞ (u.gr C n) (PhysicalMeanDomain.slowDomain U)
  /-- The angular-axial flux integrand is smooth on the slow physical domain. -/
  angular : ContDiffOn ℝ ∞
    ((MeanIncrementBounds.thetaAxial C.base u.mean + u.covariance 2 1) n)
    (PhysicalMeanDomain.slowDomain U)
  /-- The axial-axial flux integrand is smooth on the slow physical domain. -/
  axial : ContDiffOn ℝ ∞
    ((MeanIncrementBounds.axialAxial C.base u.mean + u.covariance 2 2) n)
    (PhysicalMeanDomain.slowDomain U)
  /-- The radial moment-debt integrand is periodic on the parameter domain. -/
  radial_periodic : PhysicalMeanDomain.PeriodicOn U (u.gr C n)
  /-- The angular-axial flux integrand is periodic on the parameter domain. -/
  angular_periodic : PhysicalMeanDomain.PeriodicOn U
    ((MeanIncrementBounds.thetaAxial C.base u.mean + u.covariance 2 1) n)
  /-- The axial-axial flux integrand is periodic on the parameter domain. -/
  axial_periodic : PhysicalMeanDomain.PeriodicOn U
    ((MeanIncrementBounds.axialAxial C.base u.mean + u.covariance 2 2) n)

/-- The debts of related states transport between charts by `scaleDebt`, with powers `c²` for
the pressure, `c²/l³` for the angular and `c²/l²` for the axial debt. -/
private theorem measured_debt_on {l c : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) (k : ℕ)
    {V : Set S} {U : Set T} (hV : IsOpen V) (hU : IsOpen U) (hmap : MapsTo P V U)
    {C : CorrectionState.Context (PressureStream.Lift S)}
    {Cr : CorrectionState.Context (PressureStream.Lift T)}
    {u : CorrectionState.State (PressureStream.Lift S)}
    {ur : CorrectionState.State (PressureStream.Lift T)} {n nr : ℕ}
    (H : StateOn (PhysicalMeanDomain.slowDomain V)
      (GaugeStateCoherence.chartEquiv l hl.ne' P k) c l u ur n nr)
    (G : ContextOn (PhysicalMeanDomain.slowDomain V)
      (GaugeStateCoherence.chartEquiv l hl.ne' P k) c l C Cr n nr)
    (R : DebtRegular U Cr ur nr) {s : S} (hs : s ∈ V) :
    CorrectionState.debt C u n s =
      MeanRankUpdate.scaleDebt l⁻¹ c (CorrectionState.debt Cr ur nr (P s)) := by
  have hrad := H.gr G (PhysicalMeanDomain.slowDomain_open hV) hl.ne'
  have htheta := (G.base.thetaAxial H.mean).add (H.covariance 2 1)
  have haxial := (G.base.axialAxial H.mean).add (H.covariance 2 2)
  have h0 := sourceMoment_on hl P k 0 hU hmap hrad R.radial R.radial_periodic hs
  have h2 := sourceMoment_on hl P k 2 hU hmap hrad R.radial R.radial_periodic hs
  have htheta2 := sourceMoment_on hl P k 2 hU hmap htheta R.angular R.angular_periodic hs
  have haxial1 := sourceMoment_on hl P k 1 hU hmap haxial R.axial R.axial_periodic hs
  rw [MeanChartCompatibility.stateDebt_eq_sourceDebt,
    MeanChartCompatibility.stateDebt_eq_sourceDebt]
  ext i
  fin_cases i
  · change MeanChartCompatibility.sourceMoment 0 (u.gr C n) s = _
    rw [h0]
    simp [MeanRankUpdate.scaleDebt, MeanChartCompatibility.sourceDebt, hl.ne', pow_two]
  · change MeanChartCompatibility.sourceMoment 2
      (MeanIncrementBounds.thetaAxial C.base u.mean n + u.covariance 2 1 n) s = _
    rw [htheta2]
    simp [MeanRankUpdate.scaleDebt, MeanChartCompatibility.sourceDebt,
      div_eq_mul_inv, pow_two, mul_comm, mul_assoc]
  · change MeanChartCompatibility.sourceMoment 1
      (MeanIncrementBounds.axialAxial C.base u.mean n + u.covariance 2 2 n) s - (1 / 2 : ℝ) *
      MeanChartCompatibility.sourceMoment 2 (u.gr C n) s = _
    rw [haxial1, h2]
    simp only [MeanRankUpdate.scaleDebt, MeanChartCompatibility.sourceDebt,
      Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.vecHead, Matrix.vecTail,
      Matrix.cons_val_succ, Function.comp_def, Pi.add_apply]
    field_simp ; ring

/-- Two rank data related by the chart rescaling: the same shape and radii, length scaled by
`l⁻¹`, velocity by `c`, and the same coefficient. -/
structure RankOn (V : Set S) (P : S → T) (l c : ℝ)
    (r : CorrectionState.RankData S) (rr : CorrectionState.RankData T) (n nr : ℕ) : Prop where
  /-- The two rank models use the same power-law exponent. -/
  lambda : r.lambda = rr.lambda
  /-- The two rank models use the same normalized inner radius. -/
  inner : r.inner = rr.inner
  /-- The two rank models use the same normalized outer radius. -/
  outer : r.outer = rr.outer
  /-- The rank-patch lengths transform with weight `l⁻¹` under the parameter map. -/
  length : ∀ s ∈ V, r.length n s = l⁻¹ * rr.length nr (P s)
  /-- The rank velocities transform with weight `c` under the parameter map. -/
  velocity : ∀ s ∈ V, r.velocity n s = c * rr.velocity nr (P s)
  /-- The rank background coefficients agree under the parameter map. -/
  coefficient : ∀ s ∈ V, r.coefficient n s = rr.coefficient nr (P s)
  /-- The reference rank-patch length is nonzero at every mapped parameter. -/
  reference_length : ∀ s ∈ V, rr.length nr (P s) ≠ 0
  /-- The reference rank velocity is nonzero at every mapped parameter. -/
  reference_velocity : ∀ s ∈ V, rr.velocity nr (P s) ≠ 0

section Step

variable {l c : ℝ} (hl : 0 < l) (hc : c ≠ 0) (P : S ≃L[ℝ] T) (k : ℕ)
  {V : Set S} {U : Set T} (hV : IsOpen V) (hU : IsOpen U) (hmap : MapsTo P V U)
  {C : CorrectionState.Context (PressureStream.Lift S)}
  {Cr : CorrectionState.Context (PressureStream.Lift T)}
  {u : CorrectionState.State (PressureStream.Lift S)}
  {ur : CorrectionState.State (PressureStream.Lift T)} {n nr : ℕ}
  (H : StateOn (PhysicalMeanDomain.slowDomain V)
    (GaugeStateCoherence.chartEquiv l hl.ne' P k) c l u ur n nr)
  (G : ContextOn (PhysicalMeanDomain.slowDomain V)
    (GaugeStateCoherence.chartEquiv l hl.ne' P k) c l C Cr n nr)
  (R : DebtRegular U Cr ur nr)
  {r : CorrectionState.RankData S} {rr : CorrectionState.RankData T}
  (K : RankOn V P l c r rr n nr)

include hc hV hU hmap H G R K

/-- The lifted rank angular fields are related by the chart equivalence: `RankOn` rescales the
primitive data and `measured_debt_on` the debt. -/
private theorem rankAngular_on :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) c
      (MeanRankUpdate.slowLift (CorrectionState.rankAngular r C u n))
      (MeanRankUpdate.slowLift (CorrectionState.rankAngular rr Cr ur nr)) := by
  intro z hz
  change MeanRankUpdate.angularIncrement r.lambda (r.coefficient n z.2.1) r.inner r.outer
    (r.length n z.2.1) (r.velocity n z.2.1) (CorrectionState.debt C u n z.2.1) z.1 = _
  rw [K.lambda, K.inner, K.outer, K.length z.2.1 hz, K.velocity z.2.1 hz, K.coefficient z.2.1 hz,
    measured_debt_on hl P k hV hU hmap H G R hz]
  have he := MeanChartCompatibility.rankAngular_scale (inv_ne_zero hl.ne') hc
    (K.reference_length z.2.1 hz) (K.reference_velocity z.2.1 hz) rr.lambda
      (rr.coefficient nr (P z.2.1))
    rr.inner rr.outer (CorrectionState.debt Cr ur nr (P z.2.1)) (l * z.1)
  simp only [inv_mul_cancel_left₀ hl.ne'] at he
  exact he

/-- The lifted desired axial fields are related by the chart equivalence. -/
private theorem rankDesiredAxial_on :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) c
      (MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial r C u n))
      (MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial rr Cr ur nr)) := by
  intro z hz
  change MeanRankUpdate.desiredAxialIncrement r.lambda (r.coefficient n z.2.1) r.inner r.outer
    (r.length n z.2.1) (r.velocity n z.2.1) (CorrectionState.debt C u n z.2.1) z.1 = _
  rw [K.lambda, K.inner, K.outer, K.length z.2.1 hz, K.velocity z.2.1 hz, K.coefficient z.2.1 hz,
    measured_debt_on hl P k hV hU hmap H G R hz]
  have he := MeanChartCompatibility.rankDesiredAxial_scale (inv_ne_zero hl.ne') hc
    (K.reference_length z.2.1 hz) (K.reference_velocity z.2.1 hz) rr.lambda
      (rr.coefficient nr (P z.2.1))
    rr.inner rr.outer (CorrectionState.debt Cr ur nr (P z.2.1)) (l * z.1)
  simp only [inv_mul_cancel_left₀ hl.ne'] at he
  exact he

variable {g : VariableGaugeMean.GaugeData S} {gr : VariableGaugeMean.GaugeData T}
  (J : GaugeOn V l P.toContinuousLinearMap k g gr n nr)
  (F : LocalRankDefect.RankGeometry gr rr U Cr ur)

include J F

/-- The moving-gauge rank potentials of related states transport with factor `c / l`. -/
theorem rankPotential_on :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) (c / l)
      (VariableGaugeMean.rankPotential g r C u n)
        (VariableGaugeMean.rankPotential gr rr Cr ur nr) := by
  have ha : 0 < g.radial.inner := J.inner ▸ F.primitive_inner_pos
  have hd : 0 < g.radial.exponent := J.exponent ▸ F.exponent_pos
  have hs : VariableGaugeMean.SupportedGauge g.radial.inner g.radial.outer (gr.length nr) U
      (MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial rr Cr ur nr)) := by
    intro z hz hn
    have he := F.desired_slice_support nr hz (F.gauge_left nr _ hz) (F.gauge_right nr _ hz) hn
    simpa only [J.inner, J.outer] using he
  have he := TemporalStateCoherence.streamPotential_on hl P k ha g.radial.inner_lt_outer hd
    g.radial.radialDirection gr.radial.radialDirection J.frequency (g.length n) (gr.length nr)
    hU hmap J.positive J.length (rankDesiredAxial_on hl hc P k hV hU hmap H G R K)
    (F.desired_lift_smooth nr) hs
  change ScalarOn _ _ _ (VariableGaugeMean.streamPotential _ _ _ _ _ _ _)
    (VariableGaugeMean.streamPotential _ _ _ _ _ _ _)
  rw [TemporalStateCoherence.streamPotential_congr_profile J.exponent J.inner J.outer
    (gr.radial.frequency nr) (gr.length nr) gr.radial.radialDirection]
  exact he

/-- The rank increments of related states transport between charts. -/
private theorem rankIncrementState_on (axial : S × Plane) (axialr : T × Plane)
    (ha : (P.toContinuousLinearMap.prodMap (TemporalMeanUpdate.coverMap k))
        (C.operators.epsilon n • axial) = l • (Cr.operators.epsilon nr • axialr)) :
    TripleOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) c
      (VariableGaugeMean.rankIncrementState g r axial C u)
      (VariableGaugeMean.rankIncrementState gr rr axialr Cr ur) n nr := by
  have hpot := rankPotential_on hl hc P k hV hU hmap H G R K J F
  have hb := TemporalStateCoherence.streamBeta_on hl P k (C.operators.epsilon n • axial)
    (Cr.operators.epsilon nr • axialr) ha hV hpot
  have hgamma := TemporalStateCoherence.streamGamma_on hl P k g.radial.radialDirection
    gr.radial.radialDirection J.frequency hV hpot
  refine ⟨hb.reweight (div_mul_cancel₀ c hl.ne'), rankAngular_on hl hc P k hV hU hmap H G R K, ?_⟩
  simpa only [VariableGaugeMean.rankIncrementState, J.exponent] using
    hgamma.reweight (div_mul_cancel₀ c hl.ne')

end Step

/-- The state before the rank step's pressure is reconstructed. -/
noncomputable def rankAddedState (g : VariableGaugeMean.GaugeData S)
    (r : CorrectionState.RankData S)
    (axial : S × Plane) (C : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) :
    CorrectionState.State (PressureStream.Lift S) :=
  u.addIncrement (VariableGaugeMean.rankIncrementState g r axial C u) 0 0 0
    CorrectionState.ExcludedErrors.zero

/-- The rank stage, including the pressure recomputed from the new radial residual, keeps
related states related. -/
theorem rankStageState_on {l c : ℝ} (hl : 0 < l) (hc : c ≠ 0) (P : S ≃L[ℝ] T) (k : ℕ)
    {V : Set S} {U : Set T} (hV : IsOpen V) (hU : IsOpen U) (hmap : MapsTo P V U)
    {C : CorrectionState.Context (PressureStream.Lift S)}
    {Cr : CorrectionState.Context (PressureStream.Lift T)}
    {u : CorrectionState.State (PressureStream.Lift S)}
    {ur : CorrectionState.State (PressureStream.Lift T)} {n nr : ℕ}
    (H : StateOn (PhysicalMeanDomain.slowDomain V)
      (GaugeStateCoherence.chartEquiv l hl.ne' P k) c l u ur n nr)
    (G : ContextOn (PhysicalMeanDomain.slowDomain V)
      (GaugeStateCoherence.chartEquiv l hl.ne' P k) c l C Cr n nr)
    (R : DebtRegular U Cr ur nr)
    {r : CorrectionState.RankData S} {rr : CorrectionState.RankData T}
    (K : RankOn V P l c r rr n nr)
    {g : VariableGaugeMean.GaugeData S} {gr : VariableGaugeMean.GaugeData T}
    (J : GaugeOn V l P.toContinuousLinearMap k g gr n nr)
    (F : LocalRankDefect.RankGeometry gr rr U Cr ur)
    (axial : S × Plane) (axialr : T × Plane)
    (ha : (P.toContinuousLinearMap.prodMap (TemporalMeanUpdate.coverMap k))
        (C.operators.epsilon n • axial) = l • (Cr.operators.epsilon nr • axialr))
    (hf : ContDiffOn ℝ ∞ ((rankAddedState gr rr axialr Cr ur).gr Cr nr)
      (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U ((rankAddedState gr rr axialr Cr ur).gr Cr nr))
    (hs : VariableGaugeMean.SupportedGauge gr.radial.inner gr.radial.outer (gr.length nr) U
      ((rankAddedState gr rr axialr Cr ur).gr Cr nr)) :
    StateOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) c l
      (VariableGaugeMean.rankStageState g r axial C u)
      (VariableGaugeMean.rankStageState gr rr axialr Cr ur) n nr := by
  have hi := rankIncrementState_on hl hc P k hV hU hmap H G R K J F axial axialr ha
  have hm : StateOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k)
      c l (rankAddedState g r axial C u) (rankAddedState gr rr axialr Cr ur) n nr := by
    refine ⟨H.mean.updated hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [rankAddedState, CorrectionState.State.addIncrement, add_zero] using H.pressure
    · simpa only [rankAddedState, CorrectionState.State.addIncrement, add_zero] using H.oscillation
    · simpa only [rankAddedState, CorrectionState.State.addIncrement, add_zero] using
        H.oscillatoryPressure
    all_goals simp only [rankAddedState, CorrectionState.State.addIncrement,
      CorrectionState.ExcludedErrors.add, CorrectionState.ExcludedErrors.zero, add_zero]
    · exact H.baseError
    · exact H.gaussian
    · exact H.aliasError
  exact GaugeStateCoherence.reconstructState_on hl P k hV hU hmap g gr C Cr
    (rankAddedState g r axial C u) (rankAddedState gr rr axialr Cr ur) n nr
    (J.inner ▸ F.primitive_inner_pos) (J.exponent ▸ F.exponent_pos) J hm G hf hp hs

/-! ## The normalized data used by the recurrence -/

/-- The normalized rank data of two bands are related by `RankOn` under the band rescaling. -/
theorem normalized_rank_on {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (B lam a b : ℝ) (n m : ℕ) {V : Set Plane}
    (hV : ∀ s ∈ V, 0 < s.1) :
    RankOn V (bandSlowEquiv h n m) (bandScale n m) (bandVelocityScale h n m)
      (RankStateBounds.normalizedData (2 * h) (CoordinateAlgebra.A h) B lam a b)
      (RankStateBounds.normalizedData (2 * h) (CoordinateAlgebra.A h) B lam a b) n m := by
  have hQ : 0 < ChartScales.Q n / ChartScales.Q m := div_pos (ChartScales.Q_pos n)
    (ChartScales.Q_pos m)
  have hpos (s : Plane) (hs : s ∈ V) : 0 < (bandSlowEquiv h n m s).1 :=
    mul_pos hQ (hV s hs)
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    change VariableGaugeMean.qLength (2 * h) s =
      (bandScale n m)⁻¹ * VariableGaugeMean.qLength (2 * h) (bandSlowEquiv h n m s)
    rw [qLength_bandSlowEquiv hh hh1 n m (hV s hs), inv_mul_cancel_left₀ (bandScale_pos n m).ne']
  · intro s hs
    change SimilarityCoordinates.coordinateQ (2 * h) s ^ (-CoordinateAlgebra.A h) =
      (ChartScales.Q n / ChartScales.Q m) ^ CoordinateAlgebra.A h *
        SimilarityCoordinates.coordinateQ (2 * h)
          ((ChartScales.Q n / ChartScales.Q m) * s.1,
            (ChartScales.Q n / ChartScales.Q m) ^ CoordinateAlgebra.D h * s.2) ^
              (-CoordinateAlgebra.A h)
    rw [SimilarityHomogeneity.coordinateQ_scale_h hh hh1 hQ (hV s hs),
      Real.mul_rpow hQ.le (SimilarityCoordinates.coordinateQ_spec (by linarith) (by linarith)
        (hV s hs)).1.le,
      ← mul_assoc, ← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero, one_mul]
  · intro s hs
    change MeanRankUpdate.shapedAmplitude B (SimilarityCoordinates.coordinateEta (2 * h) s) =
      MeanRankUpdate.shapedAmplitude B (SimilarityCoordinates.coordinateEta (2 * h)
        ((ChartScales.Q n / ChartScales.Q m) * s.1,
          (ChartScales.Q n / ChartScales.Q m) ^ CoordinateAlgebra.D h * s.2))
    rw [SimilarityHomogeneity.coordinateEta_scale_h hh hh1 hQ (hV s hs)]
  · intro s hs
    exact (VariableGaugeMean.qLength_pos (by linarith) (by linarith) (hpos s hs)).ne'
  · intro s hs
    exact (Real.rpow_pos_of_pos
      (SimilarityCoordinates.coordinateQ_spec (by linarith) (by linarith) (hpos s hs)).1 _).ne'

end NavierStokes.RankStateCoherence
