/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Mean.Gauge.Potential.VariableMean.Transport

/-!
# Stage classes of the mean gauge

State-level results for the similarity-dependent mean gauge. The classes of the pressure, of
pressure changes and of the temporal increment of the gauge stages follow from input fields on the
slow domain, together with periodicity in the fast variable, moving supports, the graph radial
derivative identities and the representation of the compact alias. The common torus index and its
bounded gap from the native index are kept as explicit data.

## Main definitions

* `cutoffRadialDerivative`: the radial derivative of the gauge cutoff.

## Main results

* `reconstructState_radial_identity`: the graph radial derivative of the reconstructed pressure
  is the pressure source minus its alias, as for every compact primitive.
* `stream_divergence_zero`: the increments `Δβ` and `Δγ` of (8.14) are divergence free.
* `compactAlias_interior_support`: the compact alias is supported strictly inside the window.
* `meanClass_streamPotential`, `meanClass_temporalAtIndex_moving`,
  `meanClass_temporalStreamPotential`: the gauge constructions keep the moving mean class.
* `temporalIncrementState_classes`, `temporalIncrementState_divergence_zero`: the temporal mean
  increment lies in the moving mean class and is divergence free.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 8.2: the identity (8.7); Proposition 8.3(ii): the divergence-free increments (8.14) and
  their classes; Lemma 8.6: the classes of the temporal increments (8.20).
-/

namespace NavierStokes.VariableGaugeMean

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff Topology Interval BigOperators
open WeightedRadialPrimitive RadialPullback

section Periodicity
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The compact primitive keeps periodicity in the fast variable. -/
private theorem compactPrimitive_periodicOn (d a b M : ℝ) (ell : S → ℝ) (v : Plane)
    {U : Set S} {f : PressureStream.Lift S → ℝ} (hp : PhysicalMeanDomain.PeriodicOn U f) :
    PhysicalMeanDomain.PeriodicOn U (compactPrimitive d a b M ell v f) := by
  intro R s hs Y k
  have he : (fun q : ℝ ↦ normalizeSource d (ell s * a) f
      (TransportPrimitive.shift M ((0 : S), v)
        (powerChart d (ell s * a) R, (s, Y + ((k.1 : ℝ), (k.2 : ℝ)))) q)) =
      fun q : ℝ ↦ normalizeSource d (ell s * a) f
      (TransportPrimitive.shift M ((0 : S), v)
        (powerChart d (ell s * a) R, (s, Y)) q) := by
    funext q
    simp only [normalizeSource, liftChart, TransportPrimitive.shift,
      Prod.add_def, Prod.smul_def, smul_zero, add_zero]
    simpa only [Prod.add_def, Prod.smul_def, add_right_comm] using
      congrArg (fun u : ℝ ↦ sourceMultiplier d (ell s * a)
        (powerChart d (ell s * a) R + q) • u)
        (hp (inverseChart d (ell s * a) (powerChart d (ell s * a) R + q)) s hs
          (Y + (M * q) • v) k)
  simp only [compactPrimitive, physicalCompact, pullback, liftChart, Function.comp_def,
    TransportPrimitive.compactIntegral, TransportPrimitive.pastIntegral,
        TransportPrimitive.totalIntegral, he]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The pressure source keeps periodicity in the fast variable. -/
theorem pressureSource_periodicOn {a b : ℝ} (hab : a < b) (ell : S → ℝ)
    {U : Set S} {f : PressureStream.Lift S → ℝ} (hp : PhysicalMeanDomain.PeriodicOn U f) :
    PhysicalMeanDomain.PeriodicOn U (pressureSource a b hab ell f) := by
  intro r s hs Y k
  dsimp only [pressureSource, density, radialRatio]
  exact congrArg (fun x : ℝ ↦ x - (ell s)⁻¹ * PressureStream.rho a b hab (r / ell s) *
    PressureStream.pressureMass f s) (hp r s hs Y k)

/-- The mean pressure keeps periodicity in the fast variable. -/
theorem meanPressure_periodicOn {a b : ℝ} (hab : a < b) (d M : ℝ) (ell : S → ℝ)
    (v : Plane) {U : Set S} {f : PressureStream.Lift S → ℝ}
    (hp : PhysicalMeanDomain.PeriodicOn U f) :
    PhysicalMeanDomain.PeriodicOn U (meanPressure d a b M hab ell v f) :=
  compactPrimitive_periodicOn d a b M ell v (pressureSource_periodicOn hab ell hp)

/-- The stream potential keeps periodicity in the fast variable. -/
theorem streamPotential_periodicOn (d a b M : ℝ) (ell : S → ℝ) (v : Plane)
    {U : Set S} {f : PressureStream.Lift S → ℝ} (hp : PhysicalMeanDomain.PeriodicOn U f) :
    PhysicalMeanDomain.PeriodicOn U (streamPotential d a b M ell v f) := by
  have hw : PhysicalMeanDomain.PeriodicOn U (PressureStream.weightedSource f) := by
    intro r s hs Y k
    dsimp only [PressureStream.weightedSource]
    exact congrArg (fun x : ℝ ↦ r * x) (hp r s hs Y k)
  intro r s hs Y k
  exact congrArg (fun x : ℝ ↦ x / r) (compactPrimitive_periodicOn d a b M ell v hw r s hs Y k)

end Periodicity

section MovingSupportClass
open LocalSignedRequest WeightedClasses
variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

/-- Local band jets of a field supported strictly inside the gauge window give the
moving mean class. -/
theorem localBandJets_meanClass_of_gaugeInteriorSupport {c e α : ℝ}
    (hac : a < c) (heb : e < b) {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge c e (qLength coord) U.carrier (f n))
    (hb : PhysicalMeanDomain.LocalBandJets U.carrier ε L α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f := by
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  let sb := logStripData (E := Plane × Plane)
    a b cL cR ha hcL hcR ε L hε hεone hL
  have hmem (r : ℝ) (hr : r ∈ Icc c e) : (r, (0 : Plane × Plane)) ∈ sb.domain :=
    ⟨hac.trans_le hr.1, hr.2.trans_lt heb⟩
  have hcont : ContinuousOn (fun r : ℝ ↦ sb.zeta (r, 0)) (Icc c e) :=
    sb.zeta_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmem
  have hpos (r : ℝ) (hr : r ∈ Icc c e) : 0 < sb.zeta (r, 0) :=
    zeta_pos cL cR (logPosition_mem ha (hmem r hr))
  obtain ⟨δ, hδ, hmargin⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) isCompact_Icc hcont hpos
  have hdom : st.domain ⊆ PhysicalMeanDomain.slowDomain U.carrier := fun x hx ↦
    ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL x).mp hx).1
  refine ⟨fun _ z hz ↦ st.zeta_nonneg z hz, fun n ↦ (hf n).mono hdom, ?_⟩
  intro m
  obtain ⟨C, hC, k, hbound⟩ := hb m
  refine ⟨C / δ, div_nonneg hC hδ.le, k, ?_⟩
  intro n z hz j hj
  have hzs := hdom hz
  have hEll : 0 < qLength coord z.2.1 := U.qLength_pos _ hzs
  by_cases hpi : z.1 / qLength coord z.2.1 ∈ Icc c e
  · have hζ : δ ≤ st.zeta z := hmargin (z.1 / qLength coord z.2.1) hpi
    have hgr : L n ^ k ≤ st.growth n z ^ k :=
      pow_le_pow_left₀ (zero_le_one.trans (hL n)) (st.slow_le_growth n z) k
    have hA : 0 ≤ C / δ * ε n ^ α * st.growth n z ^ k :=
      mul_nonneg (mul_nonneg (div_nonneg hC hδ.le) (Real.rpow_pos_of_pos (hε n) α).le)
        (pow_nonneg (st.growth_nonneg n z) _)
    calc
      _ ≤ C * ε n ^ α * L n ^ k := hbound n z hzs j hj
      _ ≤ C * ε n ^ α * st.growth n z ^ k :=
        mul_le_mul_of_nonneg_left hgr (mul_nonneg hC (Real.rpow_pos_of_pos (hε n) α).le)
      _ = (C / δ * ε n ^ α * st.growth n z ^ k) * δ := by field_simp
      _ ≤ (C / δ * ε n ^ α * st.growth n z ^ k) * st.zeta z := mul_le_mul_of_nonneg_left hζ hA
      _ = _ := rfl
  · have hr : z.1 ∉ Ioo (qLength coord z.2.1 * c) (qLength coord z.2.1 * e) := by
      intro h
      exact hpi ⟨((lt_div_iff₀ hEll).mpr (by nlinarith [h.1])).le,
        ((div_lt_iff₀ hEll).mpr (by nlinarith [h.2])).le⟩
    rw [iteratedFDeriv_zero_outsideGauge_on U.isOpen
      U.qLength_contDiffOn.continuousOn
      (hf n) (hs n) hzs hr j, norm_zero]
    exact majorant_nonneg st _ α (div_nonneg hC hδ.le) k n z (st.zeta_nonneg z hz)

/-- Multiplying by a smooth function of the radius keeps the moving mean class. -/
theorem meanClass_radialMultiply_moving {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {α : ℝ} {f : ℕ → Point → ℝ}
    (hf : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n z ↦ φ z.1 * f n z) := by
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  have hrad (z : Point) (hz : z ∈ st.domain) : z.1 ∈ Icc (Real.sqrt U.qlo * a)
      (Real.sqrt U.qhi * b) :=
    moving_radial_bounds U ha
      ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).mp hz).1
      ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).mp hz).2
  have hc : UnweightedClass st 0 (fun _ z ↦ φ z.1) := by
    apply unweighted_of_finiteJetBounds st _ (hφ.comp contDiff_fst).contDiffOn
    intro m
    obtain ⟨C, _, hbound⟩ := cutoff_finiteJet_bound (E := Plane × Plane)
      (Real.sqrt U.qlo * a) (Real.sqrt U.qhi * b) φ hφ m
    exact ⟨C, fun j hj z hz ↦ hbound j hj z (hrad z hz)⟩
  have he := MeanIncrementBounds.Class.coefficient_mul hc hf
  simp only [zero_add] at he
  exact he

/-- Dividing by the radius keeps the moving mean class. -/
theorem meanClass_divideRadius_moving {α : ℝ} {f : ℕ → Point → ℝ}
    (hf : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n ↦ PressureStream.divideRadius (f n)) := by
  let c := Real.sqrt U.qlo * a / 4
  have hc : 0 < c := by
    dsimp [c]; exact div_pos (mul_pos (Real.sqrt_pos.mpr U.qlo_pos) ha) (by norm_num)
  let φ := fun r ↦ (positiveRadius c r)⁻¹
  have hφ : ContDiff ℝ ∞ φ := (positiveRadius_contDiff c).inv
      (fun r ↦ (positiveRadius_pos hc r).ne')
  have hm := meanClass_radialMultiply_moving U ha hcL hcR ε L hε hεone hL hφ hf
  apply MeanRankUpdate.meanClass_congr_on hm
  intro n z hz
  have hrad := moving_radial_bounds U ha
    ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).mp hz).1
    ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).mp hz).2
  have hcz : 2 * c ≤ z.1 := by grind
  change f n z / z.1 = (positiveRadius c z.1)⁻¹ * f n z
  rw [positiveRadius_eq_self hc hcz]
  ring

/-- The stream potential of (8.14) keeps the moving mean class. -/
theorem meanClass_streamPotential {d : ℝ} (hab : a < b) (hd : 0 < d)
    {α : ℝ} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n ↦ streamPotential d a b (M n) (qLength coord) (v n) (f n)) := by
  have hw := meanClass_radialMultiply_moving U ha hcL hcR ε L hε hεone hL contDiff_id hclass
  have hc := meanClass_compactPrimitive U ha hcL hcR ε L hε hεone hL hab hd
    (fun n ↦ contDiffOn_fst.mul (hf n))
    (fun n z hz hn ↦ hs n z hz (right_ne_zero_of_mul hn)) hw M v
  exact meanClass_divideRadius_moving U ha hcL hcR ε L hε hεone hL hc

/-- The radial increment `Δβ` of (8.14) keeps the moving mean class. -/
private theorem meanClass_streamBeta {d : ℝ} (hab : a < b) (hd : 0 < d)
    {α : ℝ} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → Plane) (w : Plane × Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n ↦ PressureStream.streamBeta w
          (streamPotential d a b (M n) (qLength coord) (v n) (f n))) := by
  have hp := meanClass_streamPotential U ha hcL hcR ε L hε hεone hL hab hd hf hs hclass M v
  have hD := (hp.directional (0, w)).map (-ContinuousLinearMap.id ℝ ℝ)
  simp only [_root_.neg_apply, ContinuousLinearMap.id_apply] at hD ⊢
  exact hD

end MovingSupportClass

section FiberDerivatives
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Two functions that agree on the radial fiber through `z` have the same graph radial
derivative. -/
theorem graphDr_eq_on_radialFiber {f g : PressureStream.Lift S → ℝ} {z : PressureStream.Lift S}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (he : ∀ r Y, f (r, (z.2.1, Y)) = g (r, (z.2.1, Y)))
    (k : ℝ → ℝ) (v : Plane) :
    PressureStream.graphDr k ((0 : S), v) f z = PressureStream.graphDr k ((0 : S), v) g z := by
  let L : (ℝ × Plane) →L[ℝ] PressureStream.Lift S :=
    (ContinuousLinearMap.fst ℝ ℝ Plane).prod
      ((0 : (ℝ × Plane) →L[ℝ] S).prod (ContinuousLinearMap.snd ℝ ℝ Plane))
  have hi : HasFDerivAt (fun q : ℝ × Plane ↦ (q.1, (z.2.1, q.2))) L (z.1, z.2.2) :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_const z.2.1 _).prodMk hasFDerivAt_snd)
  have hff := hf.hasFDerivAt.comp (z.1, z.2.2) hi
  rw [show (f ∘ fun q : ℝ × Plane ↦ (q.1, (z.2.1, q.2))) = _ ∘ _ from funext fun q ↦ he q.1 q.2]
    at hff
  have h := congrArg (fun A : (ℝ × Plane) →L[ℝ] ℝ ↦ A (1, k z.1 • v))
    (hff.unique (hg.hasFDerivAt.comp (z.1, z.2.2) hi))
  simpa [L, PressureStream.graphDr, PressureStream.radialVector] using h

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Dividing by the radius acts fiber by fiber. -/
theorem divideRadius_fiberLocal : PhysicalMeanDomain.FiberLocal
    (S := S) PressureStream.divideRadius := by
  intro f g s he r Y
  exact congrArg (fun x : ℝ ↦ x / r) (he r Y)

variable [FiniteDimensional ℝ S]

/-- Dividing by the radius keeps smoothness where the radius is at least `a > 0`. -/
theorem divideRadius_contDiffOn {a b : ℝ} (ha : 0 < a) {U : Set S} (hU : IsOpen U)
    {f : PressureStream.Lift S → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hs : PhysicalMeanDomain.SupportedOn a b U f) :
    ContDiffOn ℝ ∞ (PressureStream.divideRadius f) (PhysicalMeanDomain.slowDomain U) :=
  divideRadius_fiberLocal.contDiffOn_of_supported
    (fun _ hf hs ↦ PressureStream.divideRadius_contDiff ha hf hs) hU hf hs

end FiberDerivatives

section Identities
open LocalSignedRequest
variable {coord a b d : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d)

include ha hab hd

/-- The graph radial derivative of the compact primitive is the source minus the compact
alias. -/
private theorem compactPrimitive_radial_identity (M : ℝ) (v : Plane) {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) {z : Point} (hz : z.2.1 ∈ U.carrier) :
    PressureStream.graphDr (PressureStream.physicalSpeed d M) ((0 : Plane), v)
      (compactPrimitive d a b M (qLength coord) v f) z =
        f z - compactAlias d a b M (qLength coord) v f z := by
  let ell := qLength coord z.2.1
  have hell : 0 < ell := U.qLength_pos _ hz
  let g := PhysicalMeanDomain.freezeSlow z.2.1 f
  have hg : ContDiff ℝ ∞ g := freezeSlow_contDiff U.isOpen hz hf
  have hgs : RadialAlias.RadiallySupported (ell * a) (ell * b) g :=
    fun p hp ↦ hs (p.1, (z.2.1, p.2.2)) hz hp
  have hleft : DifferentiableAt ℝ (compactPrimitive d a b M (qLength coord) v f) z :=
    ((compactPrimitive_q_contDiffOn U ha hab hd M v hf hs).contDiffAt
      ((PhysicalMeanDomain.slowDomain_open U.isOpen).mem_nhds hz)).differentiableAt (by simp)
  have hright : DifferentiableAt ℝ (physicalCompact d (ell * a) (ell * b) M ((0 : Plane), v) g) z :=
    (physicalCompact_contDiff (mul_pos hell ha) (mul_lt_mul_of_pos_left hab hell) hd hg hgs M
      ((0 : Plane), v)).differentiable (by simp) z
  have he : ∀ r Y, compactPrimitive d a b M (qLength coord) v f (r, (z.2.1, Y)) =
      physicalCompact d (ell * a) (ell * b) M ((0 : Plane), v) g (r, (z.2.1, Y)) := by
    intro r Y
    exact PhysicalMeanDomain.physicalCompact_fiberLocal d (ell * a) (ell * b) M v f g z.2.1
        (fun _ _ ↦ rfl) r Y
  rw [graphDr_eq_on_radialFiber hleft hright he]
  rw [PressureStream.graphDr_eq_physical,
    physicalGraphDeriv_physicalCompact_global (mul_pos hell ha)
        (mul_lt_mul_of_pos_left hab hell) hd hg hgs]
  have halias := PhysicalMeanDomain.physicalAlias_fiberLocal d (ell * a) (ell * b) M v g f z.2.1
    (fun _ _ ↦ rfl) z.1 z.2.2
  exact congrArg (fun x : ℝ ↦ f z - x) halias

/-- The graph radial derivative of the mean pressure is the pressure source minus its
alias. -/
private theorem meanPressure_radial_identity (M : ℝ) (v : Plane) {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) {z : Point} (hz : z.2.1 ∈ U.carrier) :
    PressureStream.graphDr (PressureStream.physicalSpeed d M) ((0 : Plane), v)
      (meanPressure d a b M hab (qLength coord) v f) z =
        f z - density a b hab (qLength coord) z * PressureStream.pressureMass f z.2.1 -
          compactAlias d a b M (qLength coord) v (pressureSource a b hab (qLength coord) f) z :=
  compactPrimitive_radial_identity U ha hab hd M v (pressureSource_q_contDiffOn U ha hab hf hs)
    (pressureSource_supported hab (ell := qLength coord) (U := U.carrier)
      U.qLength_pos hs) hz

/-- The stream potential with the `q`-length gauge is smooth on the slow domain. -/
theorem streamPotential_q_contDiffOn (M : ℝ) (v : Plane) {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) :
    ContDiffOn ℝ ∞ (streamPotential d a b M (qLength coord) v f)
      (PhysicalMeanDomain.slowDomain U.carrier) := by
  have hw : SupportedGauge a b (qLength coord) U.carrier (PressureStream.weightedSource f) :=
    fun z hz hn ↦ hs z hz (right_ne_zero_of_mul hn)
  have hIc := compactPrimitive_q_contDiffOn U ha hab hd M v (contDiffOn_fst.mul hf) hw
  have hIcs := compactPrimitive_supportedGauge (M := M) ha hab hd (qLength coord) v U.isOpen
    U.qLength_pos (contDiffOn_fst.mul hf) hw
  obtain ⟨c, e, L, hc, _, _, _, hleft, hright, _⟩ := qLength_reference_bounds U ha hab
  exact divideRadius_contDiffOn hc U.isOpen hIc (hIcs.supportedOn hleft hright)

/-- The axial increment `Δγ` of the stream potential is the source minus the divided
alias. -/
private theorem streamGamma_eq_desired_sub_alias (M : ℝ) (v : Plane) {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) {z : Point} (hz : z.2.1 ∈ U.carrier)
    (hr : z.1 ≠ 0) :
    PressureStream.streamGamma (PressureStream.physicalSpeed d M) ((0 : Plane), v)
      (streamPotential d a b M (qLength coord) v f) z =
        f z - compactAlias d a b M (qLength coord) v (PressureStream.weightedSource f) z / z.1 := by
  have hw : SupportedGauge a b (qLength coord) U.carrier (PressureStream.weightedSource f) :=
    fun z hz hn ↦ hs z hz (right_ne_zero_of_mul hn)
  have hIc := compactPrimitive_q_contDiffOn U ha hab hd M v (contDiffOn_fst.mul hf) hw
  have hId : DifferentiableAt ℝ
      (compactPrimitive d a b M (qLength coord) v (PressureStream.weightedSource f)) z :=
    (hIc.contDiffAt ((PhysicalMeanDomain.slowDomain_open U.isOpen).mem_nhds
        hz)).differentiableAt (by simp)
  change PressureStream.graphDr _ _ (PressureStream.divideRadius _) z +
    PressureStream.divideRadius (PressureStream.divideRadius _) z = _
  change PressureStream.graphDr _ _ (PressureStream.divideRadius _) z +
    PressureStream.divideRadius _ z / z.1 = _
  rw [PressureStream.graphDr_divideRadius (PressureStream.physicalSpeed d M)
      ((0 : Plane), v) hId hr,
    compactPrimitive_radial_identity U ha hab hd M v (f := PressureStream.weightedSource f)
        (contDiffOn_fst.mul hf) hw hz]
  dsimp only [PressureStream.weightedSource]
  field_simp

/-- The increments `Δβ` and `Δγ` of the stream potential are divergence free. -/
theorem stream_divergence_zero (M : ℝ) (v : Plane)
    (w : Plane × Plane) {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) {z : Point} (hz : z.2.1 ∈ U.carrier)
    (hr : z.1 ≠ 0) :
    PressureStream.graphDivergence (PressureStream.physicalSpeed d M) ((0 : Plane), v) w
      (PressureStream.streamBeta w (streamPotential d a b M (qLength coord) v f))
      (PressureStream.streamGamma (PressureStream.physicalSpeed d M) ((0 : Plane), v)
        (streamPotential d a b M (qLength coord) v f)) z = 0 := by
  have hpot := (streamPotential_q_contDiffOn U ha hab hd M v hf hs).contDiffAt
    ((PhysicalMeanDomain.slowDomain_open U.isOpen).mem_nhds hz)
  exact PressureStream.stream_divergence_zero ((0 : Plane), v) w
    (hpot.of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 2).le)
    ((PressureStream.physicalSpeed_smooth d M hr).differentiableAt (by simp)) hr

end Identities

section AliasRepresentation
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The radial derivative of the gauge cutoff. -/
noncomputable def cutoffRadialDerivative (d a b : ℝ) (ell : S → ℝ)
    (z : PressureStream.Lift S) : ℝ :=
  (ell z.2.1)⁻¹ * deriv (physicalCutoff d a b) (radialRatio ell z)

/-- The compact alias is the cutoff derivative times the total integral from the scaled
inner endpoint. -/
private theorem compactAlias_eq_movingTotal {a b d M : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (ell : S → ℝ) (v : Plane) (f : PressureStream.Lift S → ℝ)
    (z : PressureStream.Lift S) (hl : 0 < ell z.2.1) :
    compactAlias d a b M ell v f z = cutoffRadialDerivative d a b ell z *
      PressureStream.physicalTotal d (ell z.2.1 * a) M ((0 : S), v) f z := by
  set l := ell z.2.1
  have he : physicalCutoff d (l * a) (l * b) = fun x ↦ physicalCutoff d a b (x / l) := by
    funext x
    simpa only [mul_div_cancel₀ _ hl.ne'] using physicalCutoff_scale hl a b d (x / l)
  have hdif := ((physicalCutoff_contDiff (a := a) d b).differentiable
    (by simp) (z.1 / l)).hasDerivAt.comp
    z.1 ((hasDerivAt_id z.1).div_const l)
  rw [compactAlias, physicalAlias_eq_cutoff_derivative_global (mul_pos hl ha)
    (mul_lt_mul_of_pos_left hab hl) hd, he, cutoffRadialDerivative, radialRatio]
  simp only [Function.comp_def, id] at hdif
  rw [hdif.deriv]
  simp only [PressureStream.physicalTotal, smul_eq_mul]
  ring

/-- The compact alias is the cutoff derivative times the total integral from any anchor
below the window. -/
theorem compactAlias_reference {c a b d M : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hab : a < b) (hd : 0 < d) (ell : S → ℝ) (v : Plane)
    {U : Set S} (hl : ∀ s ∈ U, 0 < ell s) (hleft : ∀ s ∈ U, c ≤ ell s * a)
    {f : PressureStream.Lift S → ℝ} (hs : SupportedGauge a b ell U f)
    (z : PressureStream.Lift S) (hz : z.2.1 ∈ U) :
    compactAlias d a b M ell v f z = cutoffRadialDerivative d a b ell z *
      PressureStream.physicalTotal d c M ((0 : S), v) f z := by
  rw [compactAlias_eq_movingTotal ha hab hd ell v f z (hl _ hz)]
  by_cases hR : ell z.2.1 * a ≤ z.1
  · let g := PhysicalMeanDomain.freezeSlow z.2.1 f
    have hgs : RadialAlias.RadiallySupported (ell z.2.1 * a) (ell z.2.1 * b) g :=
      fun p hp ↦ hs (p.1, (z.2.1, p.2.2)) hz hp
    have hla := hc.trans_le (hleft _ hz)
    have h : PressureStream.physicalTotal d c M ((0 : S), v) g z =
        PressureStream.physicalTotal d (ell z.2.1 * a) M ((0 : S), v) g z := by
      simp only [PressureStream.physicalTotal, liftChart]
      rw [normalizeSource_anchor_eq hc (hleft _ hz) (mul_lt_mul_of_pos_left hab (hl _ hz)) hd hgs,
        powerChart_eq hc (by linarith [hleft _ hz]) d, powerChart_eq hla (by linarith) d]
    rw [physicalTotal_fiberLocal d c M v g f z.2.1 (fun _ _ ↦ rfl) z.1 z.2.2,
      physicalTotal_fiberLocal d (ell z.2.1 * a) M v g f z.2.1 (fun _ _ ↦ rfl) z.1 z.2.2] at h
    exact congrArg (fun t : ℝ ↦ cutoffRadialDerivative d a b ell z * t) h.symm
  · have hsmall : z.1 / ell z.2.1 < a :=
      (div_lt_iff₀ (hl _ hz)).mpr (by nlinarith [lt_of_not_ge hR])
    have he : cutoffRadialDerivative d a b ell z = 0 := by
      simp only [cutoffRadialDerivative, radialRatio,
          deriv_physicalCutoff_zero_left ha hab hsmall, mul_zero]
    simp only [he, zero_mul]

/-- The cutoff derivative is smooth where the gauge length is smooth and positive. -/
theorem cutoffRadialDerivative_contDiffOn {a : ℝ} (d b : ℝ)
    {ell : S → ℝ} {U : Set S} (hell : ContDiffOn ℝ ∞ ell U) (hl : ∀ s ∈ U, 0 < ell s) :
    ContDiffOn ℝ ∞ (cutoffRadialDerivative d a b ell) (PhysicalMeanDomain.slowDomain U) :=
  ((hell.comp contDiffOn_snd.fst (fun _ hz ↦ hz)).inv (fun _ hz ↦ (hl _ hz).ne')).mul
    (((contDiff_infty_iff_deriv.mp (physicalCutoff_contDiff (a := a) d b)).2).comp_contDiffOn
      (radialRatio_contDiffOn hell hl))

/-- The compact alias is supported strictly inside the gauge window: the cutoff derivative
vanishes outside one reserved profile interval, independently of the source and the transport
frequency. -/
theorem compactAlias_interior_support {a b d : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d) :
    ∃ c e : ℝ, a < c ∧ c < e ∧ e < b ∧ ∀ (ell : S → ℝ) (U : Set S),
      (∀ s ∈ U, 0 < ell s) → ∀ (M : ℝ) (v : Plane) (f : PressureStream.Lift S → ℝ),
      SupportedGauge c e ell U (compactAlias d a b M ell v f) := by
  have hb : 0 < b := ha.trans hab
  have haU : 0 < a ^ d := Real.rpow_pos_of_pos ha d
  have habU : a ^ d < b ^ d := Real.rpow_lt_rpow ha.le hab hd
  let cU := (2 * a ^ d + b ^ d) / 3
  let eU := (a ^ d + 2 * b ^ d) / 3
  have hacU : a ^ d < cU := by dsimp [cU]; linarith
  have hceU : cU < eU := by dsimp [cU, eU]; linarith
  have hebU : eU < b ^ d := by dsimp [eU]; linarith
  have hcU : 0 < cU := haU.trans hacU
  have heU : 0 < eU := hcU.trans hceU
  let c := cU ^ d⁻¹
  let e := eU ^ d⁻¹
  have hac : a < c := by
    simpa only [Real.rpow_rpow_inv ha.le hd.ne'] using Real.rpow_lt_rpow haU.le hacU
        (inv_pos.mpr hd)
  have hce : c < e := Real.rpow_lt_rpow hcU.le hceU (inv_pos.mpr hd)
  have heb : e < b := by
    simpa only [Real.rpow_rpow_inv hb.le hd.ne'] using Real.rpow_lt_rpow heU.le hebU
        (inv_pos.mpr hd)
  have hcPow : c ^ d = cU := Real.rpow_inv_rpow hcU.le hd.ne'
  have hePow : e ^ d = eU := Real.rpow_inv_rpow heU.le hd.ne'
  have hzeroLeft (r : ℝ) (hr : r < c) : deriv (physicalCutoff d a b) r = 0 := by
    by_cases hra : a ≤ r
    · rw [deriv_physicalCutoff ha (by linarith) d b]
      have hχ : deriv (TransportPrimitive.interiorCutoff (a ^ d) (b ^ d))
          (powerChart d a r) = 0 := by
        apply TemporalMeanUpdate.interiorCutoff_deriv_zero_left habU
        rw [powerChart_eq ha (by linarith) d]
        exact (Real.rpow_lt_rpow (ha.trans_le hra).le hr hd).trans_eq hcPow
      rw [hχ, mul_zero]
    · exact deriv_physicalCutoff_zero_left ha hab (lt_of_not_ge hra)
  have hzeroRight (r : ℝ) (hr : e < r) : deriv (physicalCutoff d a b) r = 0 := by
    rw [deriv_physicalCutoff ha (by linarith) d b]
    have hχ : deriv (TransportPrimitive.interiorCutoff (a ^ d) (b ^ d)) (powerChart d a r) = 0 := by
      apply TemporalMeanUpdate.interiorCutoff_deriv_zero_right habU
      change eU < powerChart d a r
      rw [powerChart_eq ha (by linarith) d, ← hePow]
      exact Real.rpow_lt_rpow (ha.trans (hac.trans hce)).le hr hd
    rw [hχ, mul_zero]
  refine ⟨c, e, hac, hce, heb, ?_⟩
  intro ell U hl M v f z hz hn
  replace hn : cutoffRadialDerivative d a b ell z ≠ 0 := fun hzero ↦
    hn (by rw [compactAlias_eq_movingTotal ha hab hd ell v f z (hl _ hz), hzero, zero_mul])
  have hprofile : z.1 / ell z.2.1 ∈ Icc c e := by
    constructor
    · apply le_of_not_gt
      intro hlt
      apply hn
      dsimp only [cutoffRadialDerivative, radialRatio]
      rw [hzeroLeft _ hlt, mul_zero]
    · apply le_of_not_gt
      intro hlt
      apply hn
      dsimp only [cutoffRadialDerivative, radialRatio]
      rw [hzeroRight _ hlt, mul_zero]
  exact ⟨by nlinarith [(le_div_iff₀ (hl _ hz)).mp hprofile.1],
    by nlinarith [(div_le_iff₀ (hl _ hz)).mp hprofile.2]⟩

end AliasRepresentation

section PressureChanges
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Gauge support is closed under subtraction. -/
theorem SupportedGauge.sub {a b : ℝ} {ell : S → ℝ} {U : Set S}
    {f g : PressureStream.Lift S → ℝ} (hf : SupportedGauge a b ell U f)
    (hg : SupportedGauge a b ell U g) : SupportedGauge a b ell U (fun z ↦ f z - g z) := by
  intro z hz hn
  by_cases hzero : f z = 0
  · exact hg z hz fun hzero' ↦ hn (by simp only [hzero, hzero', sub_self])
  · exact hf z hz hzero

/-- The mean pressure is linear in the source. -/
private theorem meanPressure_sub_on {a b d M : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (ell : S → ℝ) (v : Plane) {U : Set S} (hU : IsOpen U)
    {f g : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hg : ContDiffOn ℝ ∞ g (PhysicalMeanDomain.slowDomain U))
    (hsf : SupportedGauge a b ell U f) (hsg : SupportedGauge a b ell U g)
    {z : PressureStream.Lift S} (hz : z.2.1 ∈ U) (hl : 0 < ell z.2.1) :
    meanPressure d a b M hab ell v (fun p ↦ f p - g p) z =
      meanPressure d a b M hab ell v f z - meanPressure d a b M hab ell v g z := by
  let F := PhysicalMeanDomain.freezeSlow z.2.1 f
  let G := PhysicalMeanDomain.freezeSlow z.2.1 g
  have hF : ContDiff ℝ ∞ F := freezeSlow_contDiff hU hz hf
  have hG : ContDiff ℝ ∞ G := freezeSlow_contDiff hU hz hg
  have hsF : RadialAlias.RadiallySupported (ell z.2.1 * a) (ell z.2.1 * b) F :=
    fun p hp ↦ hsf (p.1, (z.2.1, p.2.2)) hz hp
  have hsG : RadialAlias.RadiallySupported (ell z.2.1 * a) (ell z.2.1 * b) G :=
    fun p hp ↦ hsg (p.1, (z.2.1, p.2.2)) hz hp
  rw [meanPressure_eq_fixed hab d M ell v _ z hl,
    meanPressure_eq_fixed hab d M ell v f z hl,
    meanPressure_eq_fixed hab d M ell v g z hl]
  have hFval := PhysicalMeanDomain.meanPressure_fiberLocal d (ell z.2.1 * a) (ell z.2.1 * b)
    M (mul_lt_mul_of_pos_left hab hl) v F f z.2.1 (fun _ _ ↦ rfl) z.1 z.2.2
  have hGval := PhysicalMeanDomain.meanPressure_fiberLocal d (ell z.2.1 * a) (ell z.2.1 * b)
    M (mul_lt_mul_of_pos_left hab hl) v G g z.2.1 (fun _ _ ↦ rfl) z.1 z.2.2
  rw [← PhysicalMeanDomain.meanPressure_fiberLocal d (ell z.2.1 * a) (ell z.2.1 * b)
    M (mul_lt_mul_of_pos_left hab hl) v (fun p ↦ F p - G p) (fun p ↦ f p - g p)
    z.2.1 (fun _ _ ↦ rfl) z.1 z.2.2,
    congrFun (MeanIncrementBounds.meanPressure_sub (mul_pos hl ha) (mul_lt_mul_of_pos_left hab hl)
      hd hF hG hsF hsG M v) z, hFval, hGval]

end PressureChanges

section MovingPressureChanges
open LocalSignedRequest WeightedClasses
variable {coord a b cL cR d : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

include hd in
/-- The difference of two mean pressures keeps the moving mean class. -/
theorem meanClass_meanPressure_change {α : ℝ} {f g : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hsf : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hsg : ∀ n, SupportedGauge a b (qLength coord) U.carrier (g n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α (f - g))
    (M : ℕ → ℝ) (v : ℕ → Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n z ↦ meanPressure d a b (M n) hab (qLength coord) (v n) (f n) z -
        meanPressure d a b (M n) hab (qLength coord) (v n) (g n) z) := by
  apply MeanRankUpdate.meanClass_congr_on
    (meanClass_meanPressure U ha hcL hcR ε L hε hεone hL hab hd
      (fun n ↦ (hf n).sub (hg n)) (fun n ↦ (hsf n).sub (hsg n)) hclass M v)
  intro n z hz
  have hzu := ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).mp hz).1
  exact (meanPressure_sub_on ha hab hd (qLength coord) (v n) U.isOpen (hf n) (hg n)
    (hsf n) (hsg n) hzu (U.qLength_pos _ hzu)).symm

end MovingPressureChanges

section MovingTemporal
open LocalSignedRequest WeightedClasses
variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

/-- The temporal inverse of (8.20) keeps the moving mean class. -/
private theorem meanClass_temporalInverse_moving {α : ℝ} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n ↦ TemporalMeanUpdate.temporalInverse (f n)) := by
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  refine ⟨hclass.weight_nonneg, fun n ↦ (PhysicalMeanDomain.temporalInverse_contDiffOn
    U.isOpen (hf n) (hp n)).mono
      (fun p hp ↦ ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL p).mp hp).1), ?_⟩
  intro m
  obtain ⟨K, hK, hbound⟩ := UniformFourierAlias.realInverse_finiteJets
    (P := ℝ × Plane) .temporal m
  obtain ⟨C, hC, k, hb⟩ := hclass.bounds (m + 5)
  refine ⟨K * C, mul_nonneg hK hC, k, ?_⟩
  intro n p hpu j hj
  have hps := ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL p).mp hpu).1
  obtain ⟨c, _, hcs, hcf, he⟩ := PhysicalMeanDomain.exists_fiber_localization U.isOpen hps (hf n)
  let B := majorant st (fun _ x ↦ st.zeta x) α C k n p
  have hB : 0 ≤ B := majorant_nonneg st _ α hC k n p (st.zeta_nonneg p hpu)
  have hin : ∀ i ≤ m + 5, ∀ q ∈ ({(p.1, p.2.1)} : Set (ℝ × Plane)), ∀ Y,
      ‖iteratedFDeriv ℝ i
          (UniformFourierAlias.toProduct (PhysicalMeanDomain.localize c (f n))) (q, Y)‖ ≤ B := by
    intro i hi q hq Y
    rcases mem_singleton_iff.mp hq with rfl
    rw [UniformFourierAlias.norm_iteratedFDeriv_toProduct, he.jet_eq i p.1 Y]
    exact hb n (p.1, (p.2.1, Y)) hpu i hi
  have hper : UniformFourierAlias.ParameterPeriodic
      (UniformFourierAlias.toProduct (PhysicalMeanDomain.localize c (f n))) :=
    fun q ↦ PhysicalMeanDomain.localize_periodic hcs (hp n) q.1 q.2
  have ho := hbound _ {(p.1, p.2.1)} B (UniformFourierAlias.toProduct_smooth hcf)
    hper hB hin j hj (p.1, p.2.1) (mem_singleton _) p.2.2
  rw [← UniformFourierAlias.norm_iteratedFDeriv_fromProduct] at ho
  change ‖iteratedFDeriv ℝ j
      (TemporalMeanUpdate.temporalInverse (PhysicalMeanDomain.localize c (f n))) p‖ ≤ K * B at ho
  rw [(PhysicalMeanDomain.temporalInverse_fiberLocal.germ he).jet_eq j p.1 p.2.2] at ho
  exact ho.trans_eq (by dsimp [B, majorant]; ring)

/-- The desired temporal increment keeps the moving mean class. -/
private theorem meanClass_desiredIncrement_moving {h α : ℝ} (hh : 0 ≤ h)
    (hscale : ∀ n, ChartScales.S n ≤ L n) {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n ↦ TemporalMeanUpdate.desiredIncrement h n (f n)) := by
  have hc := MeanIncrementBounds.Class.sub hclass
    (LocalSignedRequest.meanClass_liftedTorusAverage U a b cL cR ha hcL hcR ε L hε hεone hL hf
      hclass)
  have hi := meanClass_temporalInverse_moving U ha hcL hcR ε L hε hεone hL
    (fun n ↦ PhysicalMeanDomain.centered_contDiffOn U.isOpen (hf n))
    (fun n ↦ PhysicalMeanDomain.centered_periodicOn (hp n)) hc
  have hm := (TemporalMeanUpdate.meanClass_chartPrefactor_all hh hscale hi).map
    (-ContinuousLinearMap.id ℝ ℝ)
  change MeanClass _ α (fun n z ↦ -TemporalMeanUpdate.chartPrefactor h n *
    TemporalMeanUpdate.temporalInverse (TemporalMeanUpdate.centered (f n)) z)
  simpa only [TemporalMeanUpdate.desiredIncrement, _root_.neg_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, neg_mul] using hm

/-- The temporal inverse at the stage index keeps the moving mean class. -/
theorem meanClass_temporalAtIndex_moving {h α : ℝ} (hh : 0 ≤ h)
    (hscale : ∀ n, ChartScales.S n ≤ L n) (index : ℕ → ℕ) (D : ℕ)
    (hgap : ∀ n, ChartScales.nativeIndex h n ≤ index n + D) {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n ↦ MeanChartCompatibility.temporalAtIndex h n (index n) (f n)) :=
  MeanChartCompatibility.meanClass_temporalAtIndex_of_native _ index D hgap
    (meanClass_desiredIncrement_moving U ha hcL hcR ε L hε hεone hL hh hscale hf hp hclass)

end MovingTemporal

section TemporalLocal
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] in
/-- The temporal inverse at an index acts fiber by fiber. -/
theorem temporalAtIndex_fiberLocal (h : ℝ) (n i : ℕ) :
    PhysicalMeanDomain.FiberLocal (S := S) (MeanChartCompatibility.temporalAtIndex h n i) := by
  intro f g s he r Y
  rw [MeanChartCompatibility.temporalAtIndex_eq_native,
      MeanChartCompatibility.temporalAtIndex_eq_native]
  exact congrArg (fun z : ℝ ↦ MeanChartCompatibility.commonRatio h n i * z)
    (PhysicalMeanDomain.desiredIncrement_fiberLocal h n f g s he r Y)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] in
/-- The temporal inverse at an index keeps gauge support. -/
theorem temporalAtIndex_supportedGauge (h : ℝ) (n i : ℕ) {a b : ℝ}
    {ell : S → ℝ} {U : Set S} {f : PressureStream.Lift S → ℝ}
    (hs : SupportedGauge a b ell U f) :
    SupportedGauge a b ell U (MeanChartCompatibility.temporalAtIndex h n i f) := by
  intro z hz hn
  let g := PhysicalMeanDomain.freezeSlow z.2.1 f
  have hgs : RadialAlias.RadiallySupported (ell z.2.1 * a) (ell z.2.1 * b) g :=
    fun p hp ↦ hs (p.1, (z.2.1, p.2.2)) hz hp
  have he := temporalAtIndex_fiberLocal h n i g f z.2.1 (fun _ _ ↦ rfl) z.1 z.2.2
  exact MeanChartCompatibility.temporalAtIndex_supported h n i hgs
      (fun hzero ↦ hn (he.symm.trans hzero))


/-- The temporal inverse at an index keeps smoothness on the slow domain. -/
theorem temporalAtIndex_contDiffOn (h : ℝ) (n i : ℕ) {U : Set S} (hU : IsOpen U)
    {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U f) :
    ContDiffOn ℝ ∞ (MeanChartCompatibility.temporalAtIndex h n i f)
        (PhysicalMeanDomain.slowDomain U) :=
  (temporalAtIndex_fiberLocal h n i).contDiffOn_of_periodic
    (fun _ hf hp ↦ MeanChartCompatibility.temporalAtIndex_smooth h n i hf hp) hU hf hp

end TemporalLocal

section AliasClass
open LocalSignedRequest WeightedClasses

/-- The cutoff derivative in model coordinates `(q, R)`. -/
noncomputable def cutoffRadialDerivativeModel (d a b : ℝ) (y : MeanRankUpdate.ModelPoint) : ℝ :=
  (Real.sqrt y.1)⁻¹ * deriv (physicalCutoff d a b) (y.2.1 / Real.sqrt y.1)

/-- The model cutoff derivative is smooth for positive time. -/
private theorem cutoffRadialDerivativeModel_contDiffOn {a : ℝ} (d b : ℝ) :
    ContDiffOn ℝ ∞ (cutoffRadialDerivativeModel d a b) PhysicalCoordinateBounds.positiveTime := by
  intro y hy
  have hp : 0 < Real.sqrt y.1 := Real.sqrt_pos.mpr hy
  have hr : ContDiffAt ℝ ∞ (fun x : MeanRankUpdate.ModelPoint ↦ Real.sqrt x.1) y :=
    contDiffAt_fst.sqrt (ne_of_gt hy)
  have hder := (contDiff_infty_iff_deriv.mp (physicalCutoff_contDiff (a := a) d b)).2
  exact ((hr.inv hp.ne').mul (hder.contDiffAt.comp y
    (contDiffAt_snd.fst.div hr hp.ne'))).contDiffWithinAt

/-- The cutoff derivative in the `q`-length has finite jets on compact time and radius
ranges. -/
theorem cutoffRadialDerivative_q_finiteJets {coord qlo qhi rlo rhi a : ℝ}
    (hc : 0 < coord) (hc1 : coord < 1) (hqlo : 0 < qlo) (d b : ℝ)
    {V : Set MeanRankUpdate.ChartPoint}
    (hT : ∀ z ∈ V, MeanRankUpdate.chartInput z ∈ PhysicalCoordinateBounds.positiveTime)
    (hq : ∀ z ∈ V, MeanRankUpdate.chartQ coord z ∈ Icc qlo qhi)
    (hR : ∀ z ∈ V, z.1 ∈ Icc rlo rhi) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ JetBounds.FiniteJetBound m
        (cutoffRadialDerivative d a b (qLength coord)) V B := by
  exact MeanRankUpdate.chartKernel_finiteJetBounds hc hc1 hqlo hT hq hR
    (cutoffRadialDerivativeModel_contDiffOn (a := a) d b) m

variable {coord a b d : ℝ} (U : SlowRegion coord) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
include ha hab hd

/-- The compact alias with the `q`-length gauge is smooth on the slow domain. -/
theorem compactAlias_q_contDiffOn (M : ℝ) (v : Plane) {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) :
    ContDiffOn ℝ ∞ (compactAlias d a b M (qLength coord) v f)
      (PhysicalMeanDomain.slowDomain U.carrier) := by
  obtain ⟨c, e, L, hc, hce, _, hl, hleft, hright, _⟩ := qLength_reference_bounds U ha hab
  have hfixed := hs.supportedOn hleft hright
  have hC := cutoffRadialDerivative_contDiffOn (a := a) d b
    U.qLength_contDiffOn hl
  have hJ := physicalTotal_contDiffOn (M := M) hc hce hd v U.isOpen hf hfixed
  apply (hC.mul hJ).congr
  intro z hz
  exact compactAlias_reference hc ha hab hd (qLength coord) v hl hleft hs z hz

/-- The compact alias with the `q`-length gauge is gauge supported. -/
theorem compactAlias_q_supportedGauge (M : ℝ) (v : Plane) (f : Point → ℝ) :
    SupportedGauge a b (qLength coord) U.carrier (compactAlias d a b M (qLength coord) v f) := by
  intro z hz hn
  have hpos := U.qLength_pos _ hz
  exact physicalAlias_supported (mul_pos hpos ha) (mul_lt_mul_of_pos_left hab hpos) hd M
      ((0 : Plane), v) f hn

/-- The compact alias has local band jets. -/
private theorem localBandJets_compactAlias {ε L : ℕ → ℝ} {α : ℝ} {f : ℕ → Point → ℝ}
    (hε : ∀ n, 0 < ε n) (hL : ∀ n, 1 ≤ L n)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hb : PhysicalMeanDomain.LocalBandJets U.carrier ε L α f)
    (M : ℕ → ℝ) (v : ℕ → Plane) :
    PhysicalMeanDomain.LocalBandJets U.carrier ε L α
      (fun n ↦ compactAlias d a b (M n) (qLength coord) (v n) (f n)) := by
  obtain ⟨c, e, R, hc, hce, _, hl, hleft, hright, _⟩ := qLength_reference_bounds U ha hab
  have hfixed (n : ℕ) := (hs n).supportedOn hleft hright
  have hAfixed (n : ℕ) :=
    (compactAlias_q_supportedGauge U ha hab hd (M n) (v n) (f n)).supportedOn hleft hright
  have hC := cutoffRadialDerivative_contDiffOn (a := a) d b
    U.qLength_contDiffOn hl
  intro m
  obtain ⟨C, hC0, k, hbound⟩ := hb m
  obtain ⟨K, hK, hJbound⟩ := physicalIntegrals_finiteJets_local (S := Plane) hc hce hd c e m
  let V : Set Point := {z | z.2.1 ∈ U.carrier ∧ z.1 ∈ Icc c e}
  obtain ⟨B, hB, hBbound⟩ :=
      cutoffRadialDerivative_q_finiteJets (a := a) U.coord_pos U.coord_lt_one U.qlo_pos d b
    (V := V) (fun z hz ↦ U.time_pos z.2.1 hz.1) (fun z hz ↦ U.q_mem z.2.1 hz.1)
        (fun _ hz ↦ hz.2) m
  refine ⟨(2 : ℝ) ^ m * B * K * C, by positivity, k, ?_⟩
  intro n z hz j hj
  have hA : 0 ≤ C * ε n ^ α * L n ^ k :=
    mul_nonneg (mul_nonneg hC0 (Real.rpow_pos_of_pos (hε n) α).le)
      (pow_nonneg (zero_le_one.trans (hL n)) k)
  by_cases hr : z.1 ∈ Ioo c e
  · have hJ := physicalTotal_contDiffOn (M := M n) hc hce hd (v n) U.isOpen (hf n) (hfixed n)
    have hlocal : compactAlias d a b (M n) (qLength coord) (v n) (f n) =ᶠ[𝓝 z]
        (fun x ↦ cutoffRadialDerivative d a b (qLength coord) x *
          PressureStream.physicalTotal d c (M n) ((0 : Plane), v n) (f n) x) := by
      filter_upwards [(PhysicalMeanDomain.slowDomain_open U.isOpen).mem_nhds hz] with x hx
      exact compactAlias_reference hc ha hab hd (qLength coord) (v n) hl hleft (hs n) x hx
    rw [(hlocal.iteratedFDeriv ℝ j).self_of_nhds]
    have hzU := (PhysicalMeanDomain.slowDomain_open U.isOpen).mem_nhds hz
    have hp := Core.norm_iteratedFDeriv_mul_le_of_bounds (hC.contDiffAt hzU) (hJ.contDiffAt hzU)
      (Core.natCast_le_infty j) hj (fun i hi ↦ hBbound i hi z ⟨hz, hr.1.le, hr.2.le⟩)
      (fun i hi ↦ (hJbound U.carrier U.isOpen (M n) (v n) (f n) (hf n) (hfixed n) _ hA z hz
        ⟨hr.1.le, hr.2.le⟩ (fun q hq R _ Y ↦ hbound n (R, (z.2.1, Y)) hz q hq) i hi).2)
    exact hp.trans_eq (by ring)
  · rw [PhysicalMeanDomain.jet_zero_outside U.isOpen
        (compactAlias_q_contDiffOn U ha hab hd (M n) (v n) (hf n) (hs n))
      (hAfixed n) hz hr j, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_pos_of_pos (hε n) α).le)
      (pow_nonneg (zero_le_one.trans (hL n)) k)

variable {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

/-- The compact alias keeps the moving mean class. -/
private theorem meanClass_compactAlias {α : ℝ} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n ↦ compactAlias d a b (M n) (qLength coord) (v n) (f n)) := by
  obtain ⟨c, e, hac, _, heb, hsup⟩ := compactAlias_interior_support (S := Plane) ha hab hd
  exact localBandJets_meanClass_of_gaugeInteriorSupport U ha hcL hcR ε L hε hεone hL hac heb
    (fun n ↦ compactAlias_q_contDiffOn U ha hab hd (M n) (v n) (hf n) (hs n))
    (fun n ↦ hsup (qLength coord) U.carrier
      U.qLength_pos (M n) (v n) (f n))
    (localBandJets_compactAlias U ha hab hd hε hL hf hs
      (meanClass_moving_localBandJets U ha hcL hcR ε L hε hεone hL hf hs hclass) M v)

/-- The axial increment `Δγ` of (8.14) keeps the moving mean class. -/
private theorem meanClass_streamGamma {α : ℝ} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n ↦ PressureStream.streamGamma (PressureStream.physicalSpeed d (M n)) ((0 : Plane), v n)
        (streamPotential d a b (M n) (qLength coord) (v n) (f n))) := by
  have hw := meanClass_radialMultiply_moving U ha hcL hcR ε L hε hεone hL contDiff_id hclass
  have hA := meanClass_divideRadius_moving U ha hcL hcR ε L hε hεone hL
    (meanClass_compactAlias U ha hab hd hcL hcR ε L hε hεone hL
      (f := fun n ↦ PressureStream.weightedSource (f n)) (fun n ↦ contDiffOn_fst.mul (hf n))
      (fun n z hz hn ↦ hs n z hz (right_ne_zero_of_mul hn)) hw M v)
  apply MeanRankUpdate.meanClass_congr_on (MeanIncrementBounds.Class.sub hclass hA)
  intro n z hz
  have hzm := (movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).mp hz
  have hpos := U.qLength_pos _ hzm.1
  have hr : z.1 ≠ 0 := ne_of_gt (by
    have hp : 0 < z.1 / qLength coord z.2.1 := ha.trans hzm.2.1
    simpa only [zero_mul] using (lt_div_iff₀ hpos).mp hp)
  exact streamGamma_eq_desired_sub_alias U ha hab hd (M n) (v n) (hf n) (hs n) hzm.1 hr

end AliasClass

section MovingStageClasses
open LocalSignedRequest WeightedClasses
variable {coord a b cL cR d : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

include hab hd

/-- The temporal stream potential keeps the moving mean class. -/
theorem meanClass_temporalStreamPotential {h α : ℝ} (hh : 0 ≤ h)
    (hscale : ∀ n, ChartScales.S n ≤ L n) (index : ℕ → ℕ) (D : ℕ)
    (hgap : ∀ n, ChartScales.nativeIndex h n ≤ index n + D) {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n ↦ streamPotential d a b (M n) (qLength coord) (v n)
        (MeanChartCompatibility.temporalAtIndex h n (index n) (f n))) :=
  meanClass_streamPotential U ha hcL hcR ε L hε hεone hL hab hd
    (fun n ↦ temporalAtIndex_contDiffOn h n (index n) U.isOpen (hf n) (hp n))
    (fun n ↦ temporalAtIndex_supportedGauge h n (index n) (hs n))
    (meanClass_temporalAtIndex_moving U ha hcL hcR ε L hε hεone hL hh hscale index D hgap hf
        hp hclass) M v

/-- The axial increment `Δγ` of the temporal stream potential keeps the moving mean
class. -/
private theorem meanClass_temporalStreamGamma {h α : ℝ} (hh : 0 ≤ h)
    (hscale : ∀ n, ChartScales.S n ≤ L n) (index : ℕ → ℕ) (D : ℕ)
    (hgap : ∀ n, ChartScales.nativeIndex h n ≤ index n + D) {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n ↦ PressureStream.streamGamma (PressureStream.physicalSpeed d (M n)) ((0 : Plane), v n)
        (streamPotential d a b (M n) (qLength coord) (v n)
          (MeanChartCompatibility.temporalAtIndex h n (index n) (f n)))) :=
  meanClass_streamGamma U ha hab hd hcL hcR ε L hε hεone hL
    (fun n ↦ temporalAtIndex_contDiffOn h n (index n) U.isOpen (hf n) (hp n))
    (fun n ↦ temporalAtIndex_supportedGauge h n (index n) (hs n))
    (meanClass_temporalAtIndex_moving U ha hcL hcR ε L hε hεone hL hh hscale index D hgap hf
        hp hclass) M v

/-- The scaled radial increment `ε Δβ` of the temporal stream potential keeps the moving
mean class. -/
private theorem meanClass_scaledTemporalStreamBeta {h α : ℝ} (hh : 0 ≤ h)
    (hscale : ∀ n, ChartScales.S n ≤ L n) (index : ℕ → ℕ) (D : ℕ)
    (hgap : ∀ n, ChartScales.nativeIndex h n ≤ index n + D) {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → Plane) (w : Plane × Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) (α + 1)
      (fun n ↦ PressureStream.streamBeta (ε n • w)
        (streamPotential d a b (M n) (qLength coord) (v n)
          (MeanChartCompatibility.temporalAtIndex h n (index n) (f n)))) := by
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  have hc := meanClass_temporalAtIndex_moving U ha hcL hcR ε L hε hεone hL hh hscale index D hgap
      hf hp hclass
  have hi := meanClass_streamBeta U ha hcL hcR ε L hε hεone hL hab hd
    (fun n ↦ temporalAtIndex_contDiffOn h n (index n) U.isOpen (hf n) (hp n))
    (fun n ↦ temporalAtIndex_supportedGauge h n (index n) (hs n)) hc M v w
  have hb : BandBound st 1 ε := by
    have he := bandBound_rpow st 1
    simp only [Real.rpow_one] at he
    exact he
  have hsmul (r : ℝ) (f : Point → ℝ) : PressureStream.streamBeta (r • w) f =
      fun z ↦ r • PressureStream.streamBeta w f z := by
    funext z
    simp only [PressureStream.streamBeta, PressureStream.graphDz,
      show ((0 : ℝ), r • w) = r • ((0 : ℝ), w) by simp, map_smul, smul_neg]
  simpa only [hsmul] using hi.band_smul hb

end MovingStageClasses

section StateClasses
open LocalSignedRequest WeightedClasses
variable {coord cL cR : ℝ} (U : SlowRegion coord) (g : GaugeData Plane)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hell : ∀ n, g.length n = qLength coord)

include hd hell

/-- The difference of two reconstructed pressures keeps the moving mean class. -/
theorem reconstructState_pressure_change_class
    (c : CorrectionState.Context Point) (u v : CorrectionState.State Point) {α : ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (u.gr c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hg : ∀ n, ContDiffOn ℝ ∞ (v.gr c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hsf : ∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (u.gr c n))
    (hsg : ∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (v.gr c n))
    (hclass : MeanClass
        (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      α (u.gr c - v.gr c)) :
    MeanClass (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      α ((reconstructState g c u).pressure - (reconstructState g c v).pressure) := by
  have he := meanClass_meanPressure_change U ha g.radial.inner_lt_outer hd hcL hcR ε L hε hεone hL
    hf hg hsf hsg hclass g.radial.frequency (fun _ ↦ g.radial.radialDirection)
  simp only [reconstructState, hell] at he ⊢
  exact he

/-- The temporal mean increment has components in the moving mean class. -/
theorem temporalIncrementState_classes
    {h α : ℝ} (hh : 0 ≤ h) (hscale : ∀ n, ChartScales.S n ≤ L n) (index : ℕ → ℕ) (D : ℕ)
    (hgap : ∀ n, ChartScales.nativeIndex h n ≤ index n + D)
    (axial : Plane × Plane)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point)
    (heps : c.operators.epsilon = ε)
    (hθ : ∀ n, ContDiffOn ℝ ∞ (u.thetaResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hz : ∀ n, ContDiffOn ℝ ∞ (u.axialResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hpθ : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.thetaResidual c n))
    (hpz : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.axialResidual c n))
    (hsz : ∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier
        (u.axialResidual c n))
    (hcθ : MeanClass
        (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      α (u.thetaResidual c))
    (hcz : MeanClass
        (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      α (u.axialResidual c)) :
    MeanClass (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      (α + 1) (temporalIncrementState g h index axial c u).radial ∧
    MeanClass (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      α (temporalIncrementState g h index axial c u).angular ∧
    MeanClass (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      α (temporalIncrementState g h index axial c u).axial := by
  have hB := meanClass_scaledTemporalStreamBeta U ha g.radial.inner_lt_outer hd hcL hcR ε
      L hε hεone hL
    hh hscale index D hgap hz hpz hsz hcz g.radial.frequency
        (fun _ ↦ g.radial.radialDirection) axial
  have hT := meanClass_temporalAtIndex_moving U ha hcL hcR ε L hε hεone hL hh hscale index D
      hgap hθ hpθ hcθ
  have hG := meanClass_temporalStreamGamma U ha g.radial.inner_lt_outer hd hcL hcR ε L hε hεone hL
    hh hscale index D hgap hz hpz hsz hcz g.radial.frequency (fun _ ↦ g.radial.radialDirection)
  simpa only [temporalIncrementState, temporalPotential, hell, heps] using And.intro hB
      (And.intro hT hG)

end StateClasses

section DifferentialSupport
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The derivative along a vector field keeps gauge support. -/
theorem fderiv_apply_supportedGauge {a b : ℝ} {ell : S → ℝ} {U : Set S}
    (hU : IsOpen U) (hell : ContinuousOn ell U) {f : PressureStream.Lift S → ℝ}
    (hs : SupportedGauge a b ell U f) (w : PressureStream.Lift S → PressureStream.Lift S) :
    SupportedGauge a b ell U (fun z ↦ fderiv ℝ f z (w z)) := by
  intro z hz hn
  have hsupport := iteratedFDeriv_supportedGauge_fiber hU hell hs hz 1
  apply @hsupport z
  intro hzero
  change iteratedFDeriv ℝ 1 f z = 0 at hzero
  have he := congrArg (fun T : (PressureStream.Lift S) [×1]→L[ℝ] ℝ ↦ T (fun _ ↦ w z)) hzero
  exact hn (by simpa only [iteratedFDeriv_one_apply, _root_.zero_apply] using he)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Dividing by the radius keeps gauge support. -/
private theorem divideRadius_supportedGauge {a b : ℝ} {ell : S → ℝ} {U : Set S}
    {f : PressureStream.Lift S → ℝ} (hs : SupportedGauge a b ell U f) :
    SupportedGauge a b ell U (PressureStream.divideRadius f) :=
  fun z hz hn ↦ hs z hz fun hzero ↦ hn
      (by simp only [PressureStream.divideRadius, hzero, zero_div])

/-- `Δβ` keeps gauge support. -/
private theorem streamBeta_supportedGauge {a b : ℝ} {ell : S → ℝ} {U : Set S}
    (hU : IsOpen U) (hell : ContinuousOn ell U) {f : PressureStream.Lift S → ℝ}
    (hs : SupportedGauge a b ell U f) (w : S × Plane) :
    SupportedGauge a b ell U (PressureStream.streamBeta w f) := by
  intro z hz hn
  apply fderiv_apply_supportedGauge hU hell hs (fun _ ↦ (0, w)) z hz
  exact fun hzero ↦ hn
      (by simp only [PressureStream.streamBeta, PressureStream.graphDz, hzero, neg_zero])

/-- `Δγ` keeps gauge support. -/
private theorem streamGamma_supportedGauge {a b : ℝ} {ell : S → ℝ} {U : Set S}
    (hU : IsOpen U) (hell : ContinuousOn ell U) {f : PressureStream.Lift S → ℝ}
    (hs : SupportedGauge a b ell U f) (k : ℝ → ℝ) (v : S × Plane) :
    SupportedGauge a b ell U (PressureStream.streamGamma k v f) := by
  intro z hz hn
  by_contra hnot
  have hD : PressureStream.graphDr k v f z = 0 := by_contra fun hd ↦
    hnot (fderiv_apply_supportedGauge hU hell hs (PressureStream.radialVector k v) z hz hd)
  have hF : f z = 0 := by_contra fun hf ↦ hnot (hs z hz hf)
  exact hn (by
    simp only [PressureStream.streamGamma, PressureStream.divideRadius, hD, hF, zero_div, add_zero])

/-- The stream potential of a smooth gauge-supported source is gauge supported. -/
theorem streamPotential_supportedGauge {a b d M : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (ell : S → ℝ) (v : Plane) {U : Set S} (hU : IsOpen U)
    (hl : ∀ s ∈ U, 0 < ell s) {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U)) (hs : SupportedGauge a b ell U f) :
    SupportedGauge a b ell U (streamPotential d a b M ell v f) :=
  divideRadius_supportedGauge (compactPrimitive_supportedGauge (M := M) ha hab hd ell v hU hl
    (contDiffOn_fst.mul hf) (fun z hz hn ↦ hs z hz (right_ne_zero_of_mul hn)))

end DifferentialSupport

section StateIdentities
open LocalSignedRequest
variable {coord : ℝ} (U : SlowRegion coord) (g : GaugeData Plane)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent) (hell : ∀ n, g.length n = qLength coord)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point)

include ha hd hell

/-- The reconstructed pressure satisfies the radial identity: its graph radial derivative
is the pressure source minus its alias. -/
theorem reconstructState_radial_identity (n : ℕ)
    (hf : ContDiffOn ℝ ∞ (u.gr c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (u.gr c n))
    {z : Point} (hz : z.2.1 ∈ U.carrier) :
    PressureStream.graphDr (PressureStream.physicalSpeed g.radial.exponent (g.radial.frequency n))
      ((0 : Plane), g.radial.radialDirection) ((reconstructState g c u).pressure n) z =
        u.gr c n z - density g.radial.inner g.radial.outer g.radial.inner_lt_outer (g.length n) z *
          PressureStream.pressureMass (u.gr c n) z.2.1 -
        compactAlias g.radial.exponent g.radial.inner g.radial.outer (g.radial.frequency n)
          (g.length n) g.radial.radialDirection
          (pressureSource g.radial.inner g.radial.outer g.radial.inner_lt_outer (g.length n)
              (u.gr c n)) z := by
  simpa only [reconstructState, hell] using
    meanPressure_radial_identity U ha g.radial.inner_lt_outer hd (g.radial.frequency n)
      g.radial.radialDirection hf hs hz

/-- The temporal axial difference is the divided compact alias of the weighted source. -/
theorem temporalAxialDifference_eq_dividedAlias (h : ℝ) (index : ℕ → ℕ) (n : ℕ)
    (hf : ContDiffOn ℝ ∞ (u.axialResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : PhysicalMeanDomain.PeriodicOn U.carrier (u.axialResidual c n))
    (hs : SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier
        (u.axialResidual c n))
    {z : Point} (hz : z.2.1 ∈ U.carrier) (hr : z.1 ≠ 0) :
    temporalAxialDifference g h index c u n z =
      compactAlias g.radial.exponent g.radial.inner g.radial.outer (g.radial.frequency n)
        (g.length n) g.radial.radialDirection
        (PressureStream.weightedSource
            (MeanChartCompatibility.temporalAtIndex h n (index n)
                (u.axialResidual c n))) z / z.1 := by
  simp only [temporalAxialDifference, temporalPotential, hell]
  rw [streamGamma_eq_desired_sub_alias U ha g.radial.inner_lt_outer hd (g.radial.frequency n)
    g.radial.radialDirection (temporalAtIndex_contDiffOn h n (index n) U.isOpen hf hp)
    (temporalAtIndex_supportedGauge h n (index n) hs) hz hr]
  ring

/-- The temporal mean increment is divergence free. -/
theorem temporalIncrementState_divergence_zero (h : ℝ) (index : ℕ → ℕ)
    (axial : Plane × Plane) (n : ℕ)
    (hf : ContDiffOn ℝ ∞ (u.axialResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : PhysicalMeanDomain.PeriodicOn U.carrier (u.axialResidual c n))
    (hs : SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier
        (u.axialResidual c n))
    {z : Point} (hz : z.2.1 ∈ U.carrier) (hr : z.1 ≠ 0) :
    PressureStream.graphDivergence
        (PressureStream.physicalSpeed g.radial.exponent (g.radial.frequency n))
      ((0 : Plane), g.radial.radialDirection) (c.operators.epsilon n • axial)
      ((temporalIncrementState g h index axial c u).radial n)
      ((temporalIncrementState g h index axial c u).axial n) z = 0 := by
  simpa only [temporalIncrementState, temporalPotential, hell] using
    stream_divergence_zero U ha g.radial.inner_lt_outer hd (g.radial.frequency n)
      g.radial.radialDirection (c.operators.epsilon n • axial)
      (temporalAtIndex_contDiffOn h n (index n) U.isOpen hf hp)
      (temporalAtIndex_supportedGauge h n (index n) hs) hz hr

/-- The axial temporal increment is gauge supported. -/
theorem temporalIncrementState_supportedGauge (h : ℝ) (index : ℕ → ℕ)
    (axial : Plane × Plane) (n : ℕ)
    (hf : ContDiffOn ℝ ∞ (u.axialResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : PhysicalMeanDomain.PeriodicOn U.carrier (u.axialResidual c n))
    (hsz : SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier
        (u.axialResidual c n))
    (hsθ : SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier
        (u.thetaResidual c n)) :
    SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier
      ((temporalIncrementState g h index axial c u).radial n) ∧
    SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier
      ((temporalIncrementState g h index axial c u).angular n) ∧
    SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier
      ((temporalIncrementState g h index axial c u).axial n) := by
  have hL : ContinuousOn (qLength coord) U.carrier :=
    U.qLength_contDiffOn.continuousOn
  have hpot := streamPotential_supportedGauge
      (M := g.radial.frequency n) ha g.radial.inner_lt_outer hd
    (qLength coord) g.radial.radialDirection U.isOpen
    U.qLength_pos
    (temporalAtIndex_contDiffOn h n (index n) U.isOpen hf hp)
    (temporalAtIndex_supportedGauge h n (index n) hsz)
  have hB := streamBeta_supportedGauge U.isOpen hL hpot (c.operators.epsilon n • axial)
  have hG := streamGamma_supportedGauge U.isOpen hL hpot
    (PressureStream.physicalSpeed g.radial.exponent (g.radial.frequency n))
        ((0 : Plane), g.radial.radialDirection)
  simpa only [temporalIncrementState, temporalPotential, hell] using
    And.intro hB (And.intro (temporalAtIndex_supportedGauge h n (index n) hsθ) hG)

end StateIdentities

end

end NavierStokes.VariableGaugeMean
