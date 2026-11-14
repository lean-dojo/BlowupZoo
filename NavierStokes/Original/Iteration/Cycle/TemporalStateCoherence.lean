/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Mean.Gauge.Balance.StateCoherence
import NavierStokes.Original.Iteration.Context.CommonBaseContext

/-!
# Naturality of the common-index temporal state update

The temporal correction inverts the auxiliary-time derivative with the
inverse `N_abs⁻¹` of (8.23) (Section 8.5), and Section 8.7 checks that the
result is compatible between charts. That naturality holds for
`VariableGaugeMean.temporalStageState`: the angular inverse, the stream
construction, the retained alias and the recomputed pressure transport
under the band chart equivalences, with every equality on full radial and
free-torus fibers. The clock `Tg^i Q_n^(1+h)` normalizes the common-index
inverse.

## Main definitions

* `clock`: the clock `Tg^i Q_n^(1+h)` of the common-index inverse.
* `axialDirection`: the axial direction of the plane chart.

## Main results

* `streamPotential_on`: the stream potential transports between related charts.
* `temporalStage_on`: the temporal stage keeps related states related.
* `clock_band_transport`, `common_fast_transport`: the clock and the common-base fast
  coefficient transport under the band chart equivalence.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 8.6: the temporal update (8.20) and the covariance (8.23) of its proof; Section 8.7: the
  agreement between charts.
-/

namespace NavierStokes.TemporalStateCoherence

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open PhysicalResidualNaturality GaugeStateCoherence


variable {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-! ## Stream transport, reusable by the rank update -/

/-- A physical speed vector transports under a rescaled linear map for every exponent. -/
theorem physicalSpeed_vector_all {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : ℝ} (hl : 0 < l)
    (C : E →L[ℝ] F) (d M N R : ℝ) (v : E) (w : F)
    (hshift : M • C v = (N * l ^ d) • w) :
    C (PressureStream.physicalSpeed d M R • v) =
      l • (PressureStream.physicalSpeed d N (l * R) • w) := by
  have hp : l * l ^ (d - 1) = l ^ d := by cas
  calc
    _ = (d * R ^ (d - 1)) • (M • C v) := by
      simp only [PressureStream.physicalSpeed, RadialPullback.radialJacobian, map_smul, smul_smul]
    _ = (d * R ^ (d - 1)) • ((N * l ^ d) • w) := by rw [hshift]
    _ = _ := by
      simp only [PressureStream.physicalSpeed, RadialPullback.radialJacobian, smul_smul,
        VariableGaugeMean.mul_rpow_of_pos hl]
      congr 1
      rw [show l * (d * (l ^ (d - 1) * R ^ (d - 1)) * N) =
        d * R ^ (d - 1) * N * (l * l ^ (d - 1)) by ring, hp]
      ring

/-- The stream potential depends on its profile parameters only through their values. -/
theorem streamPotential_congr_profile {d a b d' a' b' : ℝ}
    (hd : d = d') (ha : a = a') (hb : b = b') (M : ℝ) (ell : S → ℝ)
    (v : Plane) (f : PressureStream.Lift S → ℝ) :
    VariableGaugeMean.streamPotential d a b M ell v f =
      VariableGaugeMean.streamPotential d' a' b' M ell v f := by grind

/-- The stream potential transports between charts with the expected rescaling. -/
theorem streamPotential_on {l : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) (k : ℕ)
    {a b d M N u : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (v w : Plane) (hshift : M • TemporalMeanUpdate.coverMap k v = (N * l ^ d) • w)
    (ell : S → ℝ) (ell' : T → ℝ) {V : Set S} {U : Set T} (hU : IsOpen U)
    (hmap : MapsTo P V U) (hpos : ∀ s ∈ V, 0 < ell s)
    (hlen : ∀ s ∈ V, ell' (P s) = l * ell s)
    {f : PressureStream.Lift S → ℝ} {fr : PressureStream.Lift T → ℝ}
    (he : ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) u f fr)
    (hf : ContDiffOn ℝ ∞ fr (PhysicalMeanDomain.slowDomain U))
    (hs : VariableGaugeMean.SupportedGauge a b ell' U fr) :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) (u / l)
      (VariableGaugeMean.streamPotential d a b M ell v f)
      (VariableGaugeMean.streamPotential d a b N ell' w fr) :=
  scalarOn_of_fiberLocal (F := VariableGaugeMean.streamPotential d a b M ell v) hl P k
    (fun f g s hfg ↦ VariableGaugeMean.divideRadius_fiberLocal _ _ s
      (VariableGaugeMean.compactPrimitive_fiberLocal d a b M ell v _ _ s
        (PhysicalMeanDomain.weightedSource_fiberLocal f g s hfg))) he
    fun z hz ↦ VariableGaugeMean.streamPotential_coverPull hl ha hab hd P.toContinuousLinearMap
      k M N u v w hshift ell ell' hU hf hs z (hmap hz) (hpos _ hz) (hlen _ hz)

/-- The graph radial derivative transports between charts. -/
private theorem graphDr_on {l : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) (k : ℕ)
    {d M N u : ℝ} (v w : Plane)
    (hshift : M • TemporalMeanUpdate.coverMap k v = (N * l ^ d) • w)
    {V : Set S} (hV : IsOpen V) {f : PressureStream.Lift S → ℝ} {fr : PressureStream.Lift T → ℝ}
    (he : ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) u f fr) :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) (u * l)
      (PressureStream.graphDr (PressureStream.physicalSpeed d M) ((0 : S), v) f)
      (PressureStream.graphDr (PressureStream.physicalSpeed d N) ((0 : T), w) fr) := by
  apply he.along (PhysicalMeanDomain.slowDomain_open hV)
  intro z _
  rw [GaugeStateCoherence.chartEquiv_apply]
  apply Prod.ext
  · simp [PressureStream.radialVector]
  · change (P.toContinuousLinearMap.prodMap (TemporalMeanUpdate.coverMap k))
        (PressureStream.physicalSpeed d M z.1 • ((0 : S), v)) =
      l • (PressureStream.physicalSpeed d N (l * z.1) • ((0 : T), w))
    apply physicalSpeed_vector_all hl
    apply Prod.ext
    · simp
    · exact hshift

/-- Division by the radius transports between charts. -/
private theorem divideRadius_on {l : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) (k : ℕ)
    {u : ℝ} {V : Set S} {f : PressureStream.Lift S → ℝ} {fr : PressureStream.Lift T → ℝ}
    (he : ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) u f fr) :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) (u * l)
      (PressureStream.divideRadius f) (PressureStream.divideRadius fr) := by
  intro z hz
  change f z / z.1 = (u * l) * (fr (chartEquiv l hl.ne' P k z) / (chartEquiv l hl.ne' P k z).1)
  rw [he z hz, GaugeStateCoherence.chartEquiv_apply]
  by_cases hr : z.1 = 0
  · simp [hr]
  · field_simp

/-- The axial stream component transports between charts. -/
theorem streamGamma_on {l : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) (k : ℕ)
    {d M N u : ℝ} (v w : Plane)
    (hshift : M • TemporalMeanUpdate.coverMap k v = (N * l ^ d) • w)
    {V : Set S} (hV : IsOpen V) {f : PressureStream.Lift S → ℝ} {fr : PressureStream.Lift T → ℝ}
    (he : ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) u f fr) :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) (u * l)
      (PressureStream.streamGamma (PressureStream.physicalSpeed d M) ((0 : S), v) f)
      (PressureStream.streamGamma (PressureStream.physicalSpeed d N) ((0 : T), w) fr) :=
  (graphDr_on hl P k v w hshift hV he).add (divideRadius_on hl P k he)

/-- The radial stream component transports between charts. -/
theorem streamBeta_on {l : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) (k : ℕ)
    {u b : ℝ} (v : S × Plane) (w : T × Plane)
    (hvec : (P.toContinuousLinearMap.prodMap (TemporalMeanUpdate.coverMap k)) v = b • w)
    {V : Set S} (hV : IsOpen V) {f : PressureStream.Lift S → ℝ} {fr : PressureStream.Lift T → ℝ}
    (he : ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) u f fr) :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) (u * b)
      (PressureStream.streamBeta v f) (PressureStream.streamBeta w fr) := by
  have hd := he.along (PhysicalMeanDomain.slowDomain_open hV)
    (V := fun _ ↦ ((0 : ℝ), v)) (W := fun _ ↦ ((0 : ℝ), w)) (b := b) (by
      intro z _
      rw [GaugeStateCoherence.chartEquiv_apply]
      apply Prod.ext
      · simp
      · exact hvec)
  have hn := hd.smul (-1)
  simp only [neg_one_smul] at hn ⊢
  exact hn

/-! ## The common-index inverse and its normalization -/

/-- The common-index clock `Tg^i Q_n^(1+h)`. -/
noncomputable def clock (h : ℝ) (n i : ℕ) : ℝ :=
  ChartScales.Tg ^ i * ChartScales.Q n ^ (1 + h)

section FiniteParameters

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ T]

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] in
/-- The temporal inverse at a common index transports between charts. -/
private theorem temporalAtIndex_on {l c : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) (k : ℕ)
    (h : ℝ) (n i nr ir : ℕ)
    (hclock : clock h n i * ChartScales.Tg ^ k = (c * l) * clock h nr ir)
    {V : Set S} {U : Set T} (hU : IsOpen U) (hmap : MapsTo P V U)
    {f : PressureStream.Lift S → ℝ} {fr : PressureStream.Lift T → ℝ}
    (he : ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) (c * c * l) f fr)
    (hf : ContDiffOn ℝ ∞ fr (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U fr) :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c
      (MeanChartCompatibility.temporalAtIndex h n i f)
      (MeanChartCompatibility.temporalAtIndex h nr ir fr) := by
  intro z hz
  let g := PhysicalMeanDomain.freezeSlow (P z.2.1) fr
  have hg : ContDiff ℝ ∞ g := VariableGaugeMean.freezeSlow_contDiff hU (hmap hz) hf
  have hgp : PressureStream.TorusPeriodicLift g := fun r _ Y j ↦ hp r (P z.2.1) (hmap hz) Y j
  have hfiber : ∀ r Y, f (r, (z.2.1, Y)) =
      MeanChartCompatibility.coverPull l P.toContinuousLinearMap k (c * c * l) g
        (r, (z.2.1, Y)) := by
    intro r Y
    rw [GaugeStateCoherence.coverPull_eq l hl.ne' P k]
    have ht := he (r, (z.2.1, Y)) hz
    simp only [GaugeStateCoherence.chartEquiv_apply] at ht ⊢
    exact ht
  rw [VariableGaugeMean.temporalAtIndex_fiberLocal h n i _ _ z.2.1 hfiber z.1 z.2.2]
  have hQ m j : 0 < clock h m j :=
    mul_pos (pow_pos ChartScales.Tg_pos _) (Real.rpow_pos_of_pos (ChartScales.Q_pos m) _)
  have hfac : (clock h n i)⁻¹ * (ChartScales.Tg ^ k)⁻¹ * (c * c * l) = c * (clock h nr ir)⁻¹ := by
    grind
  have ht : MeanChartCompatibility.temporalAtIndex h n i
      (MeanChartCompatibility.coverPull l P.toContinuousLinearMap k (c * c * l) g) z =
      c * MeanChartCompatibility.temporalAtIndex h nr ir g (MeanChartCompatibility.chartLinear l
        (P.toContinuousLinearMap.prodMap (TemporalMeanUpdate.coverMap k)) z) := by
    unfold MeanChartCompatibility.temporalAtIndex
    rw [MeanChartCompatibility.temporalInverse_centered_coverPull l _ k (c * c * l) hg hgp z]
    change -(clock h n i)⁻¹ * ((ChartScales.Tg ^ k)⁻¹ * ((c * c * l) *
      TemporalMeanUpdate.temporalInverse (TemporalMeanUpdate.centered g)
        (MeanChartCompatibility.chartLinear l
          (P.toContinuousLinearMap.prodMap (TemporalMeanUpdate.coverMap k)) z))) = _
    rw [show ∀ x : ℝ, -(clock h n i)⁻¹ * ((ChartScales.Tg ^ k)⁻¹ * ((c * c * l) * x)) =
      -((clock h n i)⁻¹ * (ChartScales.Tg ^ k)⁻¹ * (c * c * l)) * x from fun x ↦ by ring, hfac]
    dsimp only [clock]
    ring
  have hr := VariableGaugeMean.temporalAtIndex_fiberLocal h nr ir g fr (P z.2.1)
    (fun _ _ ↦ rfl) (l * z.1) (TemporalMeanUpdate.coverMap k z.2.2)
  rw [GaugeStateCoherence.chartEquiv_apply]
  exact ht.trans (congrArg (fun x : ℝ ↦ c * x) hr)

end FiniteParameters

/-! ## Temporal fields and retained alias -/

section StateFields

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ T]
  {l c : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) (k : ℕ)
  {V : Set S} {U : Set T} (hV : IsOpen V) (hU : IsOpen U) (hmap : MapsTo P V U)
  (g : VariableGaugeMean.GaugeData S) (gr : VariableGaugeMean.GaugeData T)
  (C : CorrectionState.Context (PressureStream.Lift S))
  (Cr : CorrectionState.Context (PressureStream.Lift T))
  (s : CorrectionState.State (PressureStream.Lift S))
  (r : CorrectionState.State (PressureStream.Lift T))
  (h : ℝ) (index indexr : ℕ → ℕ) (n nr : ℕ)
  (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
  (hg : GaugeOn V l P.toContinuousLinearMap k g gr n nr)
  (H : StateOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c l s r n nr)
  (G : ContextOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c l C Cr n nr)
  (hclock : clock h n (index n) * ChartScales.Tg ^ k = (c * l) * clock h nr (indexr nr))
  (hfz : ContDiffOn ℝ ∞ (r.axialResidual Cr nr) (PhysicalMeanDomain.slowDomain U))
  (hpz : PhysicalMeanDomain.PeriodicOn U (r.axialResidual Cr nr))
  (hsz : VariableGaugeMean.SupportedGauge gr.radial.inner gr.radial.outer (gr.length nr) U
    (r.axialResidual Cr nr))

include hV hU hmap ha hd hg H G hclock hfz hpz hsz

omit [FiniteDimensional ℝ S] in
/-- The temporal potential transports between charts. -/
theorem temporalPotential_on :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) (c / l)
      (VariableGaugeMean.temporalPotential g h index C s n)
      (VariableGaugeMean.temporalPotential gr h indexr Cr r nr) := by
  have hE := H.axialResidual G (PhysicalMeanDomain.slowDomain_open hV) hl.ne'
  have hD := temporalAtIndex_on hl P k h n (index n) nr (indexr nr) hclock hU hmap hE hfz hpz
  have hDf := VariableGaugeMean.temporalAtIndex_contDiffOn h nr (indexr nr) hU hfz hpz
  have hDs := VariableGaugeMean.temporalAtIndex_supportedGauge h nr (indexr nr) hsz
  have hsup : VariableGaugeMean.SupportedGauge g.radial.inner g.radial.outer (gr.length nr) U
      (MeanChartCompatibility.temporalAtIndex h nr (indexr nr) (r.axialResidual Cr nr)) := by
    simpa only [hg.inner, hg.outer] using hDs
  change ScalarOn _ _ _ (VariableGaugeMean.streamPotential _ _ _ _ _ _ _)
    (VariableGaugeMean.streamPotential _ _ _ _ _ _ _)
  rw [streamPotential_congr_profile hg.exponent hg.inner hg.outer
    (gr.radial.frequency nr) (gr.length nr) gr.radial.radialDirection
    (MeanChartCompatibility.temporalAtIndex h nr (indexr nr) (r.axialResidual Cr nr))]
  exact streamPotential_on hl P k ha g.radial.inner_lt_outer hd
    g.radial.radialDirection gr.radial.radialDirection hg.frequency (g.length n) (gr.length nr)
    hU hmap hg.positive hg.length hD hDf hsup

variable (axial : S × Plane) (axialr : T × Plane)
  (haxial : (P.toContinuousLinearMap.prodMap (TemporalMeanUpdate.coverMap k))
    (C.operators.epsilon n • axial) =
    l • (Cr.operators.epsilon nr • axialr))
  (hfθ : ContDiffOn ℝ ∞ (r.thetaResidual Cr nr) (PhysicalMeanDomain.slowDomain U))
  (hpθ : PhysicalMeanDomain.PeriodicOn U (r.thetaResidual Cr nr))

include haxial hfθ hpθ

omit [FiniteDimensional ℝ S] in
/-- The temporal increment transports between charts. -/
private theorem temporalIncrement_on :
    TripleOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c
      (VariableGaugeMean.temporalIncrementState g h index axial C s)
      (VariableGaugeMean.temporalIncrementState gr h indexr axialr Cr r) n nr := by
  have hpot := temporalPotential_on hl P k hV hU hmap g gr C Cr s r h index indexr n nr
    ha hd hg H G hclock hfz hpz hsz
  refine ⟨?_, ?_, ?_⟩
  · exact (streamBeta_on hl P k _ _ haxial hV hpot).reweight (div_mul_cancel₀ c hl.ne')
  · exact temporalAtIndex_on hl P k h n (index n) nr (indexr nr) hclock hU hmap
      (H.thetaResidual G (PhysicalMeanDomain.slowDomain_open hV) hl.ne') hfθ hpθ
  · have hγ := (streamGamma_on hl P k g.radial.radialDirection gr.radial.radialDirection
      hg.frequency hV hpot).reweight (div_mul_cancel₀ c hl.ne')
    simpa only [VariableGaugeMean.temporalIncrementState, hg.exponent] using hγ

variable (hfast : chartEquiv l hl.ne' P k (C.operators.fastCoefficient n • C.operators.vT) =
  (c * l) • (Cr.operators.fastCoefficient nr • Cr.operators.vT))

include hfast

omit [FiniteDimensional ℝ S] in
/-- The temporal alias transports between charts with factor `c²l`. -/
theorem temporalAliasState_on :
    ∀ z ∈ PhysicalMeanDomain.slowDomain V, ∀ theta i,
      VariableGaugeMean.temporalAliasState g h index C s n (z, theta) i =
        (c * c * l) * VariableGaugeMean.temporalAliasState gr h indexr Cr r nr
          (chartEquiv l hl.ne' P k z, theta) i := by
  have hD : ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c
      (VariableGaugeMean.temporalAxialDifference g h index C s n)
      (VariableGaugeMean.temporalAxialDifference gr h indexr Cr r nr) :=
    (temporalAtIndex_on hl P k h n (index n) nr (indexr nr) hclock hU hmap
    (H.axialResidual G (PhysicalMeanDomain.slowDomain_open hV) hl.ne') hfz hpz).sub
    (temporalIncrement_on hl P k hV hU hmap g gr C Cr s r h index indexr n nr
      ha hd hg H G hclock hfz hpz hsz axial axialr haxial hfθ hpθ).axial
  have ht := hD.along (PhysicalMeanDomain.slowDomain_open hV)
    (V := fun _ ↦ C.operators.fastCoefficient n • C.operators.vT)
    (W := fun _ ↦ Cr.operators.fastCoefficient nr • Cr.operators.vT) (fun _ _ ↦ hfast)
  intro z hz theta i
  fin_cases i
  · change (0 : ℝ) = (c * c * l) * 0
    simp
  · change (0 : ℝ) = (c * c * l) * 0
    simp
  · change -C.operators.fastTime _ n z = (c * c * l) * -Cr.operators.fastTime _ nr _
    have h1 := ht z hz
    simp only [MeanIncrementBounds.Operators.fastTime, HarmonicCalculus.along, map_smul,
      smul_eq_mul] at h1 ⊢
    rw [h1]
    ring

omit [FiniteDimensional ℝ S] in
/-- The temporal stage keeps related states related, including the recomputed pressure, given
smoothness, periodicity and support of the source of that pressure integral. -/
theorem temporalStage_on
    (hfpost : ContDiffOn ℝ ∞
      ((VariableGaugeMean.temporalStageState gr h indexr axialr Cr r).gr Cr nr)
      (PhysicalMeanDomain.slowDomain U))
    (hppost : PhysicalMeanDomain.PeriodicOn U
      ((VariableGaugeMean.temporalStageState gr h indexr axialr Cr r).gr Cr nr))
    (hspost : VariableGaugeMean.SupportedGauge gr.radial.inner gr.radial.outer (gr.length nr) U
      ((VariableGaugeMean.temporalStageState gr h indexr axialr Cr r).gr Cr nr)) :
    StateOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c l
      (VariableGaugeMean.temporalStageState g h index axial C s)
      (VariableGaugeMean.temporalStageState gr h indexr axialr Cr r) n nr := by
  have hb :
      StateOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c l
        (s.addIncrement (VariableGaugeMean.temporalIncrementState g h index axial C s) 0 0 0
          ⟨0, 0, VariableGaugeMean.temporalAliasState g h index C s⟩)
        (r.addIncrement (VariableGaugeMean.temporalIncrementState gr h indexr axialr Cr r) 0 0 0
          ⟨0, 0, VariableGaugeMean.temporalAliasState gr h indexr Cr r⟩) n nr := by
    have hI := temporalIncrement_on hl P k hV hU hmap g gr C Cr s r h index indexr n nr
      ha hd hg H G hclock hfz hpz hsz axial axialr haxial hfθ hpθ
    have hA := temporalAliasState_on hl P k hV hU hmap g gr C Cr s r h index indexr n nr
      ha hd hg H G hclock hfz hpz hsz axial axialr haxial hfθ hpθ hfast
    refine ⟨H.mean.updated hI, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      change s.pressure n z + 0 = (c * c) * (r.pressure nr (chartEquiv l hl.ne' P k z) + 0)
      simpa only [add_zero] using H.pressure z hz
    · intro z hz theta i
      change s.oscillation n (z, theta) i + 0 = c *
        (r.oscillation nr (chartEquiv l hl.ne' P k z, theta) i + 0)
      simpa only [add_zero] using H.oscillation z hz theta i
    · intro z hz theta
      change s.oscillatoryPressure n (z, theta) + 0 =
        (c * c) * (r.oscillatoryPressure nr (chartEquiv l hl.ne' P k z, theta) + 0)
      simpa only [add_zero] using H.oscillatoryPressure z hz theta
    · intro z hz theta i
      change s.errors.base n (z, theta) i + 0 =
        (c * c * l) * (r.errors.base nr (chartEquiv l hl.ne' P k z, theta) i + 0)
      simpa only [add_zero] using H.baseError z hz theta i
    · intro z hz theta i
      change s.errors.gaussian n (z, theta) i + 0 =
        (c * c * l) * (r.errors.gaussian nr (chartEquiv l hl.ne' P k z, theta) i + 0)
      simpa only [add_zero] using H.gaussian z hz theta i
    · intro z hz theta i
      change s.errors.aliasError n (z, theta) i + VariableGaugeMean.temporalAliasState g h index C s
        n (z, theta) i =
        (c * c * l) * (r.errors.aliasError nr (chartEquiv l hl.ne' P k z, theta) i +
          VariableGaugeMean.temporalAliasState gr h indexr Cr r nr
            (chartEquiv l hl.ne' P k z, theta) i)
      rw [H.aliasError z hz theta i, hA z hz theta i, mul_add]
  exact GaugeStateCoherence.reconstructState_on hl P k hV hU hmap g gr C Cr _ _ n nr
    ha hd hg hb G hfpost hppost hspost

end StateFields

/-! ## Similarity bands and common graph operators -/

/-- The band clocks satisfy the clock relation when the indices differ by `k`. -/
theorem clock_band_transport (h : ℝ) (n m i ir k : ℕ) (hi : i + k = ir) :
    clock h n i * ChartScales.Tg ^ k =
      (bandVelocityScale h n m * bandScale n m) * clock h m ir := by
  have hu : bandVelocityScale h n m * bandScale n m =
      (ChartScales.Q n / ChartScales.Q m) ^ (1 + h) := by
    rw [bandVelocityScale, bandScale,
      ← Real.rpow_add (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m))]
    congr 1
    unfold CoordinateAlgebra.A
    ring
  rw [hu, clock, clock, ← hi, pow_add,
    Real.div_rpow (ChartScales.Q_pos n).le (ChartScales.Q_pos m).le]
  field_simp [(Real.rpow_pos_of_pos (ChartScales.Q_pos m) (1 + h)).ne']

/-- The unit axial direction of the slow plane. -/
noncomputable def axialDirection : Plane × Plane := ((0, 1), 0)

/-- The band rescaling of the axial scale `ε`. -/
private theorem band_axial_scalar (h : ℝ) (n m : ℕ) :
    (ChartScales.Q n / ChartScales.Q m) ^ CoordinateAlgebra.D h * ChartScales.epsilon h n =
      bandScale n m * ChartScales.epsilon h m := by
  unfold CoordinateAlgebra.D ChartScales.epsilon bandScale
  rw [Real.rpow_sub (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)),
    Real.div_rpow (ChartScales.Q_pos n).le (ChartScales.Q_pos m).le h]
  field_simp [(Real.rpow_pos_of_pos (ChartScales.Q_pos n) h).ne',
    (Real.rpow_pos_of_pos (ChartScales.Q_pos m) h).ne']

/-- The scaled axial direction transports under the band chart equivalence. -/
theorem band_axial_transport (h : ℝ) (n m k : ℕ) :
    ((bandSlowEquiv h n m).toContinuousLinearMap.prodMap (TemporalMeanUpdate.coverMap k))
      (ChartScales.epsilon h n • axialDirection) =
        bandScale n m • (ChartScales.epsilon h m • axialDirection) := by
  have hP : bandSlowEquiv h n m (ChartScales.epsilon h n • ((0 : ℝ), (1 : ℝ))) =
      bandScale n m • (ChartScales.epsilon h m • ((0 : ℝ), (1 : ℝ))) := by
    rw [bandSlowEquiv_apply]
    ext <;> simp [band_axial_scalar]
  apply Prod.ext
  · exact hP
  · simp [axialDirection]

/-- The temporal vector transports under the band chart equivalence with factor `Tg^k`. -/
private theorem band_temporalVector_transport (h : ℝ) (n m k : ℕ) :
    bandChartEquiv h n m k ((0 : ℝ), ((0 : Plane), TorusInverse.vector .temporal)) =
      ChartScales.Tg ^ k • ((0 : ℝ), ((0 : Plane), TorusInverse.vector .temporal)) := by
  rw [bandChartEquiv_apply, TemporalMeanUpdate.coverMap_temporal]
  simp

/-- The common-base fast coefficient transports under the band chart equivalence. -/
theorem common_fast_transport (h : ℝ) (index : ℕ → ℕ) (a b : ℝ) (hab : a < b)
    (n m k : ℕ) (hi : index n + k = index m) :
    bandChartEquiv h n m k ((CommonBaseContext.operators h index a b hab).fastCoefficient n •
      (CommonBaseContext.operators h index a b hab).vT) =
      (bandVelocityScale h n m * bandScale n m) •
        ((CommonBaseContext.operators h index a b hab).fastCoefficient m •
          (CommonBaseContext.operators h index a b hab).vT) := by
  change bandChartEquiv h n m k (clock h n (index n) •
      ((0 : ℝ), ((0 : Plane), TorusInverse.vector .temporal))) =
    (bandVelocityScale h n m * bandScale n m) •
      (clock h m (index m) • ((0 : ℝ), ((0 : Plane), TorusInverse.vector .temporal)))
  rw [map_smul, band_temporalVector_transport, smul_smul,
    clock_band_transport h n m (index n) (index m) k hi, smul_smul]

end

end NavierStokes.TemporalStateCoherence
