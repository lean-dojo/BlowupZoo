/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Mean.Gauge.Balance.MomentBalances
import NavierStokes.Waves.Physical.LabelSums
import NavierStokes.Original.Mean.Local.RankDefect
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# The mean gain of the signed wave update

The state is updated with the primary and signed native pulses, and its pressure is recomputed
by the moving-gauge operator. The covariance change enters the mean equations (8.3) of
the paper through the fluxes `thetaCovarianceChange`, `axialCovarianceChange` and
`radialCovarianceChange`. The removed physical bumps of the compact primitive (Lemma 8.2) are
controlled by the moment identities (8.2). The cross term of the primary and signed pulses is
`crossTensor`; its mean reproduces the requested stress of (7.31), as proved in
`SelectedSignedMeanBinding.requested_cross_factor`. The remainder `remainderTensor` keeps the
signed square, the curl terms and the old-field cross terms, and `signed_tensor_bounds` records
the exponents.

## Main definitions

* `Assembly`: the slot geometry of the active labels of a signed family.
* `crossTensor`, `remainderTensor`, `incrementTensor`: the cross covariance, the remainder and
  the full covariance increment of the update.
* `Geometry`: one moving chart with its strip, gauge and operators.
* `LocalData`: local regularity of the incoming state on a chart.

## Main results

* `incrementTensor_split`: the increment is the cross tensor plus the remainder tensor.
* `signed_tensor_bounds`: the increment has class `1 + σ - κ` and the remainder class
  `1 + σ + 17/100 + κ`.
* `removed_bumps_mem`: the removed bumps gain one exponent when the moments (8.2) vanish.
* `pressureChange_mem`: the class of the pressure change.
* `theta_split`, `axial_split`: the angular and axial residuals after the stage.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.6, Step 2: the covariance change (9.13) of the signed update, the
  remainders of Corollary 7.8 and the moment-correction term `b_e M_e`.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.SignedMeanGain

open Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators
open WeightedClasses MeanIncrementBounds CorrectionState

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- These are changes of the covariance terms in the mean equations (8.3) of the paper. -/
noncomputable def thetaCovarianceChange (o : Operators D) (X : Tensor D) : ScalarField D :=
  o.radialDiv 2 (X 0 1) + o.dz (X 2 1)

/-- The change of the axial mean equation caused by a covariance change `X`. -/
noncomputable def axialCovarianceChange (o : Operators D) (X : Tensor D) : ScalarField D :=
  o.radialDiv 1 (X 0 2) + o.dz (X 2 2)

/-- The change of the radial mean equation caused by a covariance change `X`. -/
noncomputable def radialCovarianceChange (o : Operators D) (X : Tensor D) : ScalarField D :=
  -o.radialDiv 1 (X 0 0) - o.dz (X 2 0) + o.invRadius * X 1 1

/-- The updated mean triple is smooth when both summands are. -/
theorem smooth_updated {U : Set D} {m h : Triple D}
    (hm : SmoothTriple U m) (hh : SmoothTriple U h) : SmoothTriple U (updated m h) :=
  ⟨hm.radial.add hh.radial, hm.angular.add hh.angular, hm.axial.add hh.axial⟩

/-- A bound on each tensor entry. It is not a bound on the resulting
residual and contains no update-preservation assertion. -/
def TensorClass (s : StripData D) (α : ℝ) (X : Tensor D) : Prop :=
  ∀ i j, MeanClass s α (X i j)

section CovarianceBounds

variable {s : StripData D} {o : Operators D} {κ α : ℝ}
  (ho : OperatorBounds s o κ) {X : Tensor D} (hX : TensorClass s α X)

include ho hX in
/-- A covariance change of class `α` gives an angular flux change of class
`α - κ`, where `κ` is the operator loss. -/
theorem thetaCovarianceChange_mem :
    MeanClass s (α - κ) (thetaCovarianceChange o X) :=
  (ho.radialDiv (hX 0 1) 2).add
    ((ho.dz (hX 2 1)).mono_exponent (by linarith [ho.kappa_nonneg]))

include ho hX in
/-- A covariance change of class `α` gives an axial flux change of class
`α - κ`. -/
theorem axialCovarianceChange_mem :
    MeanClass s (α - κ) (axialCovarianceChange o X) :=
  (ho.radialDiv (hX 0 2) 1).add
    ((ho.dz (hX 2 2)).mono_exponent (by linarith [ho.kappa_nonneg]))

include ho hX in
/-- A covariance change of class `α` gives a radial flux change of class
`α - κ`. -/
theorem radialCovarianceChange_mem :
    MeanClass s (α - κ) (radialCovarianceChange o X) :=
  (Class.sub (Class.neg (ho.radialDiv (hX 0 0) 1))
    ((ho.dz (hX 2 0)).mono_exponent (by linarith [ho.kappa_nonneg]))).add
    ((ho.inv_mul (hX 1 1)).mono_exponent (by linarith [ho.kappa_nonneg]))

end CovarianceBounds

/-! ## State and covariance increments -/

/-- The zero mean triple. -/
noncomputable def zeroTriple : Triple D := ⟨0, 0, 0⟩

/-- The covariance increment of adding the oscillation `w` to `u`. -/
noncomputable def covarianceIncrement (u w : Oscillation D) : Tensor D :=
  bilinearCovariance (u + w) (u + w) - bilinearCovariance u u

section WaveStage

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The state after adding the wave `w`, its pressure `q` and the error
`gaussian`, with the pressure recomputed by the moving gauge. -/
noncomputable def waveStage (g : VariableGaugeMean.GaugeData S)
    (c : Context (PressureStream.Lift S)) (u : State (PressureStream.Lift S))
    (w : Oscillation (PressureStream.Lift S)) (q : OscillatoryScalar (PressureStream.Lift S))
    (gaussian : Oscillation (PressureStream.Lift S)) : State (PressureStream.Lift S) :=
  VariableGaugeMean.reconstructState g c (u.addIncrement zeroTriple 0 w q ⟨0, gaussian, 0⟩)

/-- The change of pressure caused by the wave stage. -/
noncomputable def pressureChange (g : VariableGaugeMean.GaugeData S)
    (c : Context (PressureStream.Lift S)) (u : State (PressureStream.Lift S))
    (w : Oscillation (PressureStream.Lift S)) (q : OscillatoryScalar (PressureStream.Lift S))
    (gaussian : Oscillation (PressureStream.Lift S)) : ScalarField (PressureStream.Lift S) :=
  (waveStage g c u w q gaussian).pressure - u.pressure

/-- The wave stage leaves the mean unchanged. -/
theorem waveStage_mean (g : VariableGaugeMean.GaugeData S)
    (c : Context (PressureStream.Lift S)) (u : State (PressureStream.Lift S))
    (w : Oscillation (PressureStream.Lift S)) (q : OscillatoryScalar (PressureStream.Lift S))
    (gaussian : Oscillation (PressureStream.Lift S)) :
    (waveStage g c u w q gaussian).mean = u.mean := by
  change updated u.mean zeroTriple = _
  simp only [updated, zeroTriple, add_zero]

/-- The wave stage adds the covariance increment of `w`. -/
theorem waveStage_covariance (g : VariableGaugeMean.GaugeData S)
    (c : Context (PressureStream.Lift S)) (u : State (PressureStream.Lift S))
    (w : Oscillation (PressureStream.Lift S)) (q : OscillatoryScalar (PressureStream.Lift S))
    (gaussian : Oscillation (PressureStream.Lift S)) :
    (waveStage g c u w q gaussian).covariance =
      u.covariance + covarianceIncrement u.oscillation w := by
  change bilinearCovariance (u.oscillation + w) (u.oscillation + w) = _
  unfold covarianceIncrement State.covariance
  abel

variable {U : Set (PressureStream.Lift S)} (hU : IsOpen U)
  (g : VariableGaugeMean.GaugeData S) (c : Context (PressureStream.Lift S))
  (u : State (PressureStream.Lift S)) (w : Oscillation (PressureStream.Lift S))
  (q : OscillatoryScalar (PressureStream.Lift S)) (e : Oscillation (PressureStream.Lift S))
  (hb : SmoothTriple U c.base) (hm : SmoothTriple U u.mean)
  (hW : ∀ i j, SmoothOn U (u.covariance i j))
  (hX : ∀ i j, SmoothOn U (covarianceIncrement u.oscillation w i j))

include hU hb hm hW hX

/-- The angular residual of the wave stage differs from the old one by the
angular covariance flux. -/
theorem waveStage_theta_change :
    Agree U ((waveStage g c u w q e).thetaResidual c - u.thetaResidual c)
      (thetaCovarianceChange c.operators (covarianceIncrement u.oscillation w)) := by
  intro n x hx
  have h := c.operators.radialDiv_add hU 2 ((hb.thetaRadial hm).add (hW 0 1)) (hX 0 1) n hx
  have h' := c.operators.dz_add hU ((hb.thetaAxial hm).add (hW 2 1)) (hX 2 1) n hx
  simp only [State.thetaResidual, MeanIncrementBounds.thetaResidual, waveStage_mean,
    waveStage_covariance, thetaCovarianceChange, Pi.add_apply, Pi.sub_apply, add_assoc] at h h' ⊢
  linear_combination h + h'

/-- The radial source of the wave stage differs from the old one by the radial
covariance flux. -/
theorem waveStage_gr_change :
    Agree U ((waveStage g c u w q e).gr c - u.gr c)
      (radialCovarianceChange c.operators (covarianceIncrement u.oscillation w)) := by
  intro n x hx
  have h := c.operators.radialDiv_add hU 1 ((hb.radialRadial hm).add (hW 0 0)) (hX 0 0) n hx
  have h' := c.operators.dz_add hU ((hb.axialRadial hm).add (hW 2 0)) (hX 2 0) n hx
  simp only [State.gr, MeanIncrementBounds.gr, waveStage_mean, waveStage_covariance,
    radialCovarianceChange, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply,
    add_assoc] at h h' ⊢
  linear_combination -h - h'

/-- The axial residual of the wave stage differs from the old one by the axial
covariance flux and the axial derivative of the pressure change. -/
theorem waveStage_axial_change
    (hp : SmoothOn U u.pressure) (hδp : SmoothOn U (pressureChange g c u w q e)) :
    Agree U ((waveStage g c u w q e).axialResidual c - u.axialResidual c)
      (axialCovarianceChange c.operators (covarianceIncrement u.oscillation w) +
        c.operators.dz (pressureChange g c u w q e)) := by
  have hpressure : (waveStage g c u w q e).pressure =
      u.pressure + pressureChange g c u w q e := by unfold pressureChange; abel
  intro n x hx
  have h := c.operators.radialDiv_add hU 1 ((hb.axialRadial hm).add (hW 0 2)) (hX 0 2) n hx
  have h' := c.operators.dz_add hU (((hb.axialAxial hm).add (hW 2 2)).add hp)
    ((hX 2 2).add hδp) n hx
  have h'' := c.operators.dz_add hU (hX 2 2) hδp n hx
  simp only [State.axialResidual, MeanIncrementBounds.axialResidual, waveStage_mean,
    waveStage_covariance, hpressure, axialCovarianceChange, Pi.add_apply, Pi.sub_apply,
    add_comm, add_left_comm] at h h' h'' ⊢
  linear_combination h + h' + h''

end WaveStage

/-! ## Averaging on the open slow domain -/

section LocalAverage

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

open StateMomentBalances PhysicalMeanDomain

omit [FiniteDimensional ℝ S] in
/-- A smooth field is continuous on each torus fiber over the slow domain. -/
private theorem torus_slice_continuous {U : Set S} {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (slowDomain U)) {x : ℝ × S} (hx : x.2 ∈ U) :
    Continuous (fun Y : Plane ↦ f (x.1, (x.2, Y))) :=
  hf.continuousOn.comp_continuous
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)) (fun _ ↦ hx)

omit [FiniteDimensional ℝ S] in
/-- The torus mean is additive on the slow domain. -/
theorem meanBar_add_on {U : Set S} {f g : ScalarField (PressureStream.Lift S)}
    (hf : SmoothOn (slowDomain U) f) (hg : SmoothOn (slowDomain U) g)
    (n : ℕ) {x : PressureStream.Lift S} (hx : x.2.1 ∈ U) :
    meanBar (f + g) n x = meanBar f n x + meanBar g n x :=
  FourierAlias.torusMean_add
    (torus_slice_continuous (hf n) hx) (torus_slice_continuous (hg n) hx)

omit [FiniteDimensional ℝ S] in
/-- The torus mean commutes with subtraction on the slow domain. -/
theorem meanBar_sub_on {U : Set S} {f g : ScalarField (PressureStream.Lift S)}
    (hf : SmoothOn (slowDomain U) f) (hg : SmoothOn (slowDomain U) g)
    (n : ℕ) {x : PressureStream.Lift S} (hx : x.2.1 ∈ U) :
    meanBar (f - g) n x = meanBar f n x - meanBar g n x :=
  FourierAlias.torusMean_sub
    (torus_slice_continuous (hf n) hx) (torus_slice_continuous (hg n) hx)

/-- The torus mean commutes with the radial divergence when the radial profile
does not depend on the torus variable. -/
theorem meanBar_radialDiv_on {U : Set S} (hU : IsOpen U)
    (o : Operators (PressureStream.Lift S)) (hradius : o.radius = Prod.fst)
    (hprofile : ∀ R z Y, o.radialProfile (R, (z, Y)) = o.radialProfile (R, (z, 0)))
    {f : ScalarField (PressureStream.Lift S)} (hf : SmoothOn (slowDomain U) f)
    (hp : ∀ n, PeriodicOn U (f n)) (e : ℝ) (n : ℕ)
    {x : PressureStream.Lift S} (hx : x.2.1 ∈ U) :
    meanBar (o.radialDiv e f) n x = o.radialDiv e (meanBar f) n x := by
  obtain ⟨χ, _, hχs, hχf, he⟩ := exists_fiber_localization hU hx (hf n)
  let F : ScalarField (PressureStream.Lift S) := fun _ ↦ localize χ (f n)
  have hl : meanBar (o.radialDiv e F) n x = meanBar (o.radialDiv e f) n x := by
    apply PressureStream.torusAverage_congr_slice
    intro Y
    have hj : fderiv ℝ (localize χ (f n)) (x.1, (x.2.1, Y)) =
        fderiv ℝ (f n) (x.1, (x.2.1, Y)) := (he.eventuallyEq x.1 Y).fderiv_eq
    have hv := (he.eventuallyEq x.1 Y).self_of_nhds
    simp only [Operators.radialDiv, Operators.dr, graphDerivative, Operators.invRadius,
      Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, F, hj, hv]
  have hb := (liftedTorusAverage_fiberLocal.germ he).eventuallyEq x.1 x.2.2
  have hr : o.radialDiv e (meanBar F) n x = o.radialDiv e (meanBar f) n x := by
    simp only [Operators.radialDiv, Operators.dr, graphDerivative, Operators.invRadius,
      Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, meanBar, F,
      hb.fderiv_eq, hb.self_of_nhds]
  exact hl.symm.trans ((congrArg (fun a : ScalarField (PressureStream.Lift S) ↦ a n x)
    (AuxiliaryAverage.meanBar_radialDiv o hradius hprofile F (fun _ ↦ hχf)
      (fun _ ↦ localize_periodic hχs (hp n)) e)).trans hr)

omit [FiniteDimensional ℝ S] in
/-- Only a germ near the positive radius is used; no global extension of the
physical stress or the slow domain is assumed. -/
private theorem native_radialDiv_slow_on (r : ReconstructionData) (ε fast : ℕ → ℝ)
    (z t : S) (v : Plane) {U : Set S} (hU : IsOpen U)
    {F : ℕ → ℝ × S → ℝ}
    (hF : SmoothOn (slowDomain U) (liftSlow F))
    (e : ℝ) (n : ℕ) {x : PressureStream.Lift S} (hx : x.2.1 ∈ U) :
    (nativeOperators r ε fast z t v).radialDiv e (liftSlow F) n x =
      IntegratedMeanBalances.radialDivergence e (fun q ↦ F n (q, x.2.1)) x.1 := by
  have hdiff := ((hF n).contDiffAt ((slowDomain_open hU).mem_nhds hx)).differentiableAt
    (by simp)
  have hd := hdiff.hasFDerivAt.comp_hasDerivAt x.1
    ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 (x.2.1, x.2.2)))
  have hdr : deriv (fun q ↦ F n (q, x.2.1)) x.1 =
      fderiv ℝ (liftSlow F n) x (1, (0, 0)) := hd.deriv
  have hv : fderiv ℝ (liftSlow F n) x (0, (0, r.radialDirection)) = 0 := by
    have hin : HasDerivAt (fun q : ℝ ↦ x + q • (0, (0, r.radialDirection)))
        (0, (0, r.radialDirection)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (0, (0, r.radialDirection))).const_add x
    have hf0 : HasFDerivAt (liftSlow F n) (fderiv ℝ (liftSlow F n) x)
        (x + (0 : ℝ) • (0, (0, r.radialDirection))) := by simpa using hdiff.hasFDerivAt
    have hh := hf0.comp_hasDerivAt (0 : ℝ) hin
    have hc : (fun q : ℝ ↦ liftSlow F n (x + q • (0, (0, r.radialDirection)))) =
        (fun _ ↦ F n (x.1, x.2.1)) := by
      funext q
      simp [liftSlow]
    simpa only [zero_smul, add_zero, zero_add, one_smul, hc, Function.comp_def, deriv_const] using
        hh.deriv.symm
  simp only [Operators.radialDiv, Operators.dr, graphDerivative, Operators.invRadius,
    Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, nativeOperators, graphOperators,
    hv, mul_zero, add_zero, liftSlow, IntegratedMeanBalances.radialDivergence, hdr,
    div_eq_mul_inv, mul_assoc]

end LocalAverage

/-! ## Uniform estimates for the finite label sums -/

section Families

open LabelSumBounds
variable {ι : Type} {s : StripData D} {P : ι → ℕ → D → ℝ} {α δ β η : ℝ}

/-- Primitive geometry of the active label assembly; the overlap estimate
is derived by `LabelSumBounds` independently of the size of `labels n`. -/
structure Assembly (f : SignedFamily s P α δ β η) where
  /-- The separation `D` of the slot coloring. -/
  width : ℝ
  /-- The exponent `h` of the native lattice gap. -/
  exponent : ℝ
  /-- The first slot direction in the torus plane. -/
  vr : Plane
  /-- The second slot direction in the torus plane. -/
  vt : Plane
  /-- The slot system separating adjacent labels. -/
  slots : PartitionedCovariance.SlotSystem width exponent vr vt
  /-- The finite set of active labels in band `n`. -/
  labels : ℕ → Finset ι
  /-- The slot label of each active index in band `n`. -/
  label : ℕ → ι → SlotColoring.Label
  /-- The active indices have distinct slot labels in each band. -/
  injective : ∀ n, Set.InjOn (label n) (labels n : Set ι)
  /-- Every active slot label has level at least one. -/
  level : ∀ n l, l ∈ labels n → 1 ≤ (label n l).1
  /-- The window point of the chart, compared against the closed window of each label. -/
  window : ℕ → D → WindowPoint
  /-- The window point is continuous on the strip domain in every band. -/
  window_continuous : ∀ n, ContinuousOn (window n) s.domain
  /-- The torus point compared against the lifted slot support of each label. -/
  auxiliary : ℕ → D → Plane
  /-- The primary oscillations are supported in their assigned windows and slots. -/
  primary_support : SupportedOscillations slots label window auxiliary s.domain
    (fun l ↦ (f.primary l).oscillation)
  /-- The old oscillations are supported in their assigned windows and slots. -/
  old_support : SupportedOscillations slots label window auxiliary s.domain
    (fun l ↦ (f.old l).oscillation)
  /-- The tangent corrections are supported in their assigned windows and slots. -/
  tangent_support : SupportedOscillations slots label window auxiliary s.domain
    (fun l ↦ (f.tangent l).oscillation)
  /-- The curl corrections are supported in their assigned windows and slots. -/
  curl_support : SupportedOscillations slots label window auxiliary s.domain
    (fun l ↦ (f.curl l).oscillation)

/-- The sum of the primary oscillations over the active labels. -/
noncomputable def primaryField (f : SignedFamily s P α δ β η) (a : Assembly f) : Oscillation D :=
  fieldSum a.labels (fun l ↦ (f.primary l).oscillation)
/-- The sum of the old oscillations over the active labels. -/
noncomputable def oldField (f : SignedFamily s P α δ β η) (a : Assembly f) : Oscillation D :=
  fieldSum a.labels (fun l ↦ (f.old l).oscillation)
/-- The sum of the signed tangent oscillations over the active labels. -/
noncomputable def tangentField (f : SignedFamily s P α δ β η) (a : Assembly f) : Oscillation D :=
  fieldSum a.labels (fun l ↦ (f.tangent l).oscillation)
/-- The sum of the curl corrections over the active labels. -/
noncomputable def curlField (f : SignedFamily s P α δ β η) (a : Assembly f) : Oscillation D :=
  fieldSum a.labels (fun l ↦ (f.curl l).oscillation)
/-- The signed remainder of the covariance increment: the signed square, the
curl terms and the old-field cross terms. -/
noncomputable def remainderTensor (f : SignedFamily s P α δ β η) (a : Assembly f) : Tensor D :=
  signedRemainder (primaryField f a) (oldField f a) (tangentField f a) (curlField f a)
/-- The symmetric cross covariance of the primary and signed tangent fields. -/
noncomputable def crossTensor (f : SignedFamily s P α δ β η) (a : Assembly f) : Tensor D :=
  symmetricCovariance (primaryField f a) (tangentField f a)
/-- The covariance increment of adding the signed tangent and curl fields to the
old field. -/
noncomputable def incrementTensor (f : SignedFamily s P α δ β η) (a : Assembly f) : Tensor D :=
  covarianceIncrement (oldField f a) (tangentField f a + curlField f a)

/-- The covariance increment is the cross tensor plus the remainder tensor. -/
theorem incrementTensor_split (f : SignedFamily s P α δ β η) (a : Assembly f) :
    incrementTensor f a = crossTensor f a + remainderTensor f a := by
  rw [incrementTensor, covarianceIncrement,
    covariance_increment_exact (oldField f a) (tangentField f a + curlField f a)
    (fieldSum_angularContinuous _ _ (fun _ ↦ block_angularContinuous _))
    ((fieldSum_angularContinuous _ _ (fun _ ↦ block_angularContinuous _)).add
      (fieldSum_angularContinuous _ _ (fun _ ↦ block_angularContinuous _)))]
  unfold crossTensor remainderTensor signedRemainder
  abel

/-- The covariance increment lies in the class `α + β`. -/
private theorem incrementTensor_mem (f : SignedFamily s P α δ β η) (a : Assembly f)
    (hαβ : α ≤ β) (hβη : β ≤ η) : TensorClass s (α + β) (incrementTensor f a) := by
  let inc := fun l ↦ HarmonicWaveInteraction.addBlock (f.tangent l) (f.curl l)
  have htc : ∀ l, SameCarrier (f.tangent l) (f.curl l) := fun l ↦
    ⟨(f.curl_carrier l).frequency.trans (f.tangent_carrier l).frequency.symm,
      (f.curl_carrier l).phase.trans (f.tangent_carrier l).phase.symm,
      (f.curl_carrier l).angular.trans (f.tangent_carrier l).angular.symm⟩
  have he : (fun l ↦ (inc l).oscillation) =
      (fun l ↦ (f.tangent l).oscillation + (f.curl l).oscillation) := by
    funext l
    exact addBlock_oscillation _ _ (htc l)
  have hi : ∀ i j, UniformWaveClass s P β (fun l n x ↦ (inc l).velocity n i j x) :=
    fun i j ↦ (f.tangent_bounds i j).add ((f.curl_bounds i j).mono_exponent hβη)
  have hsi : SupportedOscillations a.slots a.label a.window a.auxiliary s.domain
      (fun l ↦ (inc l).oscillation) := by
    rw [he]
    exact a.tangent_support.add a.curl_support
  intro i j
  have hh := harmonic_covariance_increment_sum_mem hαβ a.labels a.label a.injective a.level
    a.window a.window_continuous a.auxiliary f.old inc f.bandwidth f.old_band
    (fun l ↦ addBlock_band (f.tangent_band l) (f.curl_band l))
    (fun l ↦ ⟨(f.tangent_carrier l).frequency, (f.tangent_carrier l).phase,
      (f.tangent_carrier l).angular⟩) f.old_bounds hi f.envelope_nonneg f.envelope_le_one
    f.angular_ne_zero a.old_support hsi i j
  simp only [he, fieldSum_add, incrementTensor, covarianceIncrement, oldField,
    tangentField, curlField, Pi.sub_apply] at hh ⊢
  exact hh

/-- The exponents used for the signed update: the increment has class
`1 + σ - κ` and the remainder `1 + σ + 17/100 + κ`.  The value `17/100`
fits below `δ + β = 118/100 + σ - κ` with `δ = 17/25` exactly when `κ ≤ 1/200`,
and `σ ≥ 1/5`, `κ ≤ 1/100` make `2 β` large enough. This is where the loss bound
`κ ≤ 1/200` of the cycle estimates comes from. -/
theorem signed_tensor_bounds {σ κ : ℝ} (hσ : 1 / 5 ≤ σ)
    (hκsmall : κ ≤ 1 / 200)
    (f : SignedFamily s P (1 / 2) (17 / 25) (1 / 2 + σ - κ) (1 + σ - 2 * κ))
    (a : Assembly f) :
    TensorClass s (1 + σ - κ) (incrementTensor f a) ∧
      TensorClass s (1 + σ + 17 / 100 + κ) (remainderTensor f a) := by
  constructor
  · convert! incrementTensor_mem f a (by linarith) (by linarith) using 1
    ring
  · exact f.remainder_sum_mem (by linarith) (by linarith) (by linarith) (by linarith) a.labels
      a.label a.injective a.level a.window a.window_continuous a.auxiliary a.primary_support
      a.old_support a.tangent_support a.curl_support

end Families

/-! ## One moving chart and its measured debts -/

/-- One moving chart: the slow region, the stress patch, the strip weights and
scales, the variable gauge, and the operator data. -/
structure Geometry where
  /-- The exponent `a` of the similarity coordinate `q`, the solution of `q - z ^ 2 q ^ a = t`. -/
  coord : ℝ
  /-- The slow region of the chart. -/
  region : LocalSignedRequest.SlowRegion coord
  /-- The radial stress patch. -/
  patch : SignedStressPrimitive.Patch
  /-- The left weight constant of the strip. -/
  leftWeight : ℝ
  /-- The right weight constant of the strip. -/
  rightWeight : ℝ
  /-- The left strip weight constant is positive. -/
  left_pos : 0 < leftWeight
  /-- The right strip weight constant is positive. -/
  right_pos : 0 < rightWeight
  /-- The band parameters `εₙ`. -/
  epsilon : ℕ → ℝ
  /-- The slow scales of the bands. -/
  slow : ℕ → ℝ
  /-- Every band scale is positive. -/
  epsilon_pos : ∀ n, 0 < epsilon n
  /-- Every band scale is at most one. -/
  epsilon_le_one : ∀ n, epsilon n ≤ 1
  /-- Every slow scale is at least one. -/
  slow_ge_one : ∀ n, 1 ≤ slow n
  /-- The variable gauge on the plane. -/
  gauge : VariableGaugeMean.GaugeData Plane
  /-- The gauge inner radius is the left endpoint of the stress patch. -/
  inner_eq : gauge.radial.inner = patch.a
  /-- The gauge outer radius is the right endpoint of the stress patch. -/
  outer_eq : gauge.radial.outer = patch.b
  /-- The radial gauge exponent is positive. -/
  exponent_pos : 0 < gauge.radial.exponent
  /-- The gauge length equals the canonical slow-chart length at every stage. -/
  length_eq : ∀ n, gauge.length n = VariableGaugeMean.qLength coord
  /-- The fast scales of the operator data. -/
  fast : ℕ → ℝ
  /-- The slow axial direction of the operators. -/
  axial : Plane
  /-- The slow time direction of the operators. -/
  time : Plane
  /-- The torus direction of the operators. -/
  temporal : Plane

namespace Geometry

/-- The moving strip of the chart. -/
noncomputable def strip (G : Geometry) : StripData Point :=
  LocalSignedRequest.movingStripData G.region G.patch.a G.patch.b G.leftWeight G.rightWeight
    G.patch.a_pos G.left_pos G.right_pos G.epsilon G.slow G.epsilon_pos
    G.epsilon_le_one G.slow_ge_one

/-- The slow strip of the chart, without the torus variables. -/
noncomputable def slowStrip (G : Geometry) : StripData Plane :=
  PhysicalMeanDomain.localSlowStripData G.region.carrier G.region.isOpen G.epsilon G.slow
    G.epsilon_pos G.epsilon_le_one G.slow_ge_one

/-- The slow domain of the chart. -/
noncomputable def domain (G : Geometry) : Set Point :=
    PhysicalMeanDomain.slowDomain G.region.carrier

/-- The native operators of the chart. -/
noncomputable def operators (G : Geometry) : Operators Point :=
  StateMomentBalances.nativeOperators G.gauge.radial G.epsilon G.fast G.axial G.time G.temporal

/-- The inner gauge radius is positive. -/
theorem inner_pos (G : Geometry) : 0 < G.gauge.radial.inner := by
    rw [G.inner_eq]; exact G.patch.a_pos

/-- The slow domain is open. -/
theorem domain_open (G : Geometry) : IsOpen G.domain :=
    PhysicalMeanDomain.slowDomain_open G.region.isOpen

/-- A point lies in the strip when its slow part lies in the region and its
profile coordinate lies in the patch. -/
private theorem mem_strip (G : Geometry) {x : Point} :
    x ∈ G.strip.domain ↔ x.2.1 ∈ G.region.carrier ∧
      (LocalSignedRequest.profileMap G.coord x).1 ∈ Ioo G.patch.a G.patch.b :=
  LocalSignedRequest.movingStrip_domain G.region G.patch.a G.patch.b G.leftWeight
    G.rightWeight G.patch.a_pos G.left_pos G.right_pos G.epsilon G.slow G.epsilon_pos
    G.epsilon_le_one G.slow_ge_one x

/-- The strip lies in the slow domain. -/
theorem strip_subset (G : Geometry) : G.strip.domain ⊆ G.domain := fun _ hx ↦
  (G.mem_strip.mp hx).1

/-- The strip contains every torus fiber through its points. -/
theorem strip_fiber (G : Geometry) {x : Point} (hx : x ∈ G.strip.domain) (Y : Plane) :
    (x.1, (x.2.1, Y)) ∈ G.strip.domain :=
  G.mem_strip.mpr (G.mem_strip.mp hx)

/-- The radius is positive on the strip. -/
theorem strip_radius_pos (G : Geometry) {x : Point} (hx : x ∈ G.strip.domain) : 0 < x.1 := by
  have hh := G.mem_strip.mp hx
  have hq := Real.sqrt_pos.mpr (G.region.chartQ_pos hh.1)
  have hp : 0 < x.1 / Real.sqrt (MeanRankUpdate.chartQ G.coord x) :=
    G.patch.a_pos.trans hh.2.1
  exact (div_pos_iff.mp hp).resolve_right (fun hn ↦ (not_lt_of_ge hq.le) hn.2) |>.1

/-- The chart operators are local on the region. -/
theorem local_operators (G : Geometry) : LocalRankDefect.LocalOperators G.region.carrier
    G.operators :=
  ⟨rfl, (StateMomentBalances.nativeOperators_positive G.gauge.radial G.epsilon G.fast
    G.axial G.time G.temporal).radialProfile.mono (fun _ hx ↦ hx.1)⟩

/-- The torus mean keeps the mean class of a smooth field. -/
theorem average_mem (G : Geometry) {α : ℝ} {f : ScalarField Point}
    (hf : SmoothOn G.domain f) (hclass : MeanClass G.strip α f) :
    MeanClass G.strip α (StateMomentBalances.meanBar f) :=
  LocalSignedRequest.meanClass_liftedTorusAverage G.region G.patch.a G.patch.b
    G.leftWeight G.rightWeight G.patch.a_pos G.left_pos G.right_pos
    G.epsilon G.slow G.epsilon_pos G.epsilon_le_one G.slow_ge_one hf hclass

/-- The torus mean respects agreement on the strip. -/
theorem average_congr (G : Geometry) {f g : ScalarField Point} (he : Agree G.strip.domain f g) :
    Agree G.strip.domain (StateMomentBalances.meanBar f) (StateMomentBalances.meanBar g) := by
  intro n x hx
  exact PressureStream.torusAverage_congr_slice _ (fun Y ↦ he n (G.strip_fiber hx Y))

/-- The slow jet bound lifts through the norm-one slow projection. -/
theorem slowClass_lift (G : Geometry) {α : ℝ} {f : ℕ → Plane → ℝ}
    (hf : UnweightedClass G.slowStrip α f) :
    UnweightedClass G.strip α (fun n x ↦ f n x.2.1) := by
  let pr := StateMomentBalances.slowProjection (S := Plane)
  have hsm : SmoothOn G.domain (fun n x ↦ f n x.2.1) := fun n ↦
    (hf.smooth n).comp_continuousLinearMap pr
  apply VariableGaugeMean.localBandJets_unweighted_moving G.region G.patch.a_pos G.left_pos
    G.right_pos G.epsilon G.slow G.epsilon_pos G.epsilon_le_one G.slow_ge_one hsm
  intro m
  obtain ⟨C, hC, k, hb⟩ := hf.bounds m
  refine ⟨C, hC, k, ?_⟩
  intro n x hx j hj
  have hpopen : IsOpen (pr ⁻¹' G.region.carrier) := G.region.isOpen.preimage pr.continuous
  have he := pr.iteratedFDerivWithin_comp_right (hf.smooth n) G.region.isOpen.uniqueDiffOn
    hpopen.uniqueDiffOn hx (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
  change iteratedFDerivWithin ℝ j (f n ∘ pr) (pr ⁻¹' G.region.carrier) x =
    (iteratedFDerivWithin ℝ j (f n) G.region.carrier (pr x)).compContinuousLinearMap
        (fun _ ↦ pr) at he
  rw [iteratedFDerivWithin_of_isOpen j hpopen hx,
    iteratedFDerivWithin_of_isOpen (f := f n) j G.region.isOpen
      (show pr x ∈ G.region.carrier from hx)] at he
  have hnorm : ‖iteratedFDeriv ℝ j (fun y : Point ↦ f n y.2.1) x‖ ≤
      ‖iteratedFDeriv ℝ j (f n) x.2.1‖ := by
    rw [show (fun y : Point ↦ f n y.2.1) = f n ∘ pr from rfl, he]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg pr) StateMomentBalances.norm_slowProjection_le)
  apply hnorm.trans
  simpa only [majorant, StripData.growth, slowStrip, PhysicalMeanDomain.localSlowStripData,
    MeanMomentBounds.slowStripData, inv_one, max_self, mul_one] using hb n x.2.1 hx j hj

end Geometry

/-- Regularity is imposed on fluxes, before any class estimate on
their derivatives is derived. -/
def MovingField (G : Geometry) (f : ScalarField Point) : Prop :=
  GaugeMomentBalances.MovingField G.region G.patch.a G.patch.b f

namespace MovingField

/-- Moving fields are closed under subtraction. -/
theorem sub {G : Geometry} {f g : ScalarField Point} (hf : MovingField G f) (hg : MovingField G g) :
    MovingField G (f - g) := by
  refine ⟨fun n ↦ (hf.smooth n).sub (hg.smooth n), fun n ↦ (hf.supported n).sub (hg.supported n),
      ?_⟩
  intro n r z hz Y k
  exact congrArg₂ (· - ·) (hf.periodic n r z hz Y k) (hg.periodic n r z hz Y k)

/-- The covariance fluxes of moving fields are smooth on the slow domain. -/
theorem covariance_flux_smooth {G : Geometry} {X : Tensor Point}
    (hX : ∀ i j, MovingField G (X i j)) :
    SmoothOn G.domain (thetaCovarianceChange G.operators X) ∧
      SmoothOn G.domain (axialCovarianceChange G.operators X) ∧
      SmoothOn G.domain (radialCovarianceChange G.operators X) := by
  obtain ⟨c, e, _, hc, _, _, _, hl, hr, _⟩ :=
    VariableGaugeMean.qLength_reference_bounds G.region G.patch.a_pos G.patch.a_lt_b
  have hf (i j) : LocalRankDefect.LocalShell c e G.region.carrier (X i j) :=
    ⟨(hX i j).smooth, ((hX i j).containing hl hr).supported⟩
  have hθ := ((hf 0 1).radialDiv hc G.region.isOpen G.local_operators 2).add
    ((hf 2 1).dz G.region.isOpen G.operators)
  have hz := ((hf 0 2).radialDiv hc G.region.isOpen G.local_operators 1).add
    ((hf 2 2).dz G.region.isOpen G.operators)
  have hr := (((hf 0 0).radialDiv hc G.region.isOpen G.local_operators 1).neg.sub
    ((hf 2 0).dz G.region.isOpen G.operators)).add
      ((hf 1 1).inv_mul hc G.region.isOpen G.local_operators)
  exact ⟨hθ.smooth, hz.smooth, hr.smooth⟩

end MovingField

/-! ## Pressure recomputation and the physical cancellation -/

/-- The compact physical stress primitive of weight `e` for the field `f`. -/
noncomputable def physicalSigma (G : Geometry) (e : ℕ)
    (f : ScalarField Point) : ScalarField Point :=
  fun n x ↦ SignedStressPrimitive.physicalBarSigma G.patch e
    (SimilarityCoordinates.coordinateQ G.coord) (f n) (x.1, x.2.1)

/-- The physical bump removed by the compact primitive of weight `e`. -/
noncomputable def removedBump (G : Geometry) (e : ℕ) (f : ScalarField Point) : ScalarField Point :=
  fun n x ↦ SignedStressPrimitive.physicalBump G.patch e
    (SimilarityCoordinates.coordinateQ G.coord) (PressureStream.torusAverage (f n)) (x.1, x.2.1)

/-- The physical stress primitive of a smooth, moving-supported field is smooth. -/
theorem physicalSigma_smooth (G : Geometry) (e : ℕ) {f : ScalarField Point}
    (hf : SmoothOn G.domain f)
    (hs : ∀ n, LocalSignedRequest.MovingSupport G.patch.a G.patch.b G.coord G.region.carrier
      (f n)) :
    SmoothOn G.domain (physicalSigma G e f) := fun n ↦
  LocalSignedRequest.physicalBarSigma_contDiffOn G.region G.patch e (hf n) (hs n)

/-- The torus mean of `f` plus the radial divergence of its primitive is the
removed bump (Lemma 8.2). -/
theorem physicalSigma_cancels (G : Geometry) (e : ℕ) (he : e = 2 ∨ e = 1)
    {f : ScalarField Point} (hf : SmoothOn G.domain f)
    (hs : ∀ n, LocalSignedRequest.MovingSupport G.patch.a G.patch.b G.coord G.region.carrier (f n))
    (n : ℕ) {x : Point} (hx : x ∈ G.strip.domain) :
    StateMomentBalances.meanBar f n x + G.operators.radialDiv (e : ℝ) (physicalSigma G e f) n x =
      removedBump G e f n x := by
  have hrad := native_radialDiv_slow_on G.gauge.radial G.epsilon G.fast G.axial G.time G.temporal
    G.region.isOpen (physicalSigma_smooth G e hf hs) (e : ℝ) n (G.strip_subset hx)
  change G.operators.radialDiv (e : ℝ) (physicalSigma G e f) n x = _ at hrad
  rw [hrad]
  rcases he with rfl | rfl <;>
  [rw [Nat.cast_ofNat, LocalSignedRequest.physicalBarSigma_angular_divergence G.region G.patch
      (hf n) (hs n) (G.strip_subset hx)];
    rw [Nat.cast_one, LocalSignedRequest.physicalBarSigma_axial_divergence G.region G.patch
      (hf n) (hs n) (G.strip_subset hx)]] <;>
  simp only [StateMomentBalances.meanBar, MeanMomentBounds.liftedTorusAverage,
    removedBump, SignedStressPrimitive.physicalAdjusted] <;> ring

namespace Geometry

/-- When the radial moments (8.2) of the mean vanish, the removed bumps gain one
exponent over the moment debt. -/
theorem removed_bumps_mem (G : Geometry) (c : Context Point) (u : State Point) {α : ℝ}
    (ho : c.operators = G.operators)
    (Hθ : GaugeMomentBalances.MovingAngularInputs G.region G.patch.a G.patch.b c u)
    (Hz : GaugeMomentBalances.MovingAxialInputs G.region G.patch.a G.patch.b c u)
    (hr : MovingField G (u.gr c))
    (hfixed : VariableGaugeMean.reconstructState G.gauge c u = u)
    (hmθ : ∀ n z, z ∈ G.region.carrier → radialMoment 2 u.mean.angular n z = 0)
    (hmz : ∀ n z, z ∈ G.region.carrier → radialMoment 1 u.mean.axial n z = 0)
    (hD : ∀ i : Fin 3, UnweightedClass G.slowStrip α (fun n z ↦ debt c u n z i)) :
    MeanClass G.strip (α + 1) (removedBump G 2 (u.thetaResidual c)) ∧
      MeanClass G.strip (α + 1) (removedBump G 1 (u.axialResidual c)) := by
  have hP := G.slowClass_lift (hD 0)
  have hθ := G.slowClass_lift (hD 1)
  have hz := G.slowClass_lift (hD 2)
  simp only [debt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hP hθ hz
  constructor
  · exact GaugeMomentBalances.state_angular_bump_improvedClass G.region G.patch G.left_pos
      G.right_pos
      G.patch.a_pos G.patch.a_lt_b G.gauge.radial G.epsilon G.fast G.slow G.epsilon_pos
      G.epsilon_le_one G.slow_ge_one G.axial G.time G.temporal c u α ho Hθ hmθ hθ
  · exact GaugeMomentBalances.state_axial_bump_improvedClass G.region G.patch G.left_pos G.right_pos
      G.gauge G.inner_pos G.exponent_pos G.length_eq G.epsilon G.fast G.slow G.epsilon_pos
      G.epsilon_le_one G.slow_ge_one G.axial G.time G.temporal c u α ho
      (by simpa only [G.inner_eq, G.outer_eq] using Hz)
      (by simp only [G.inner_eq, G.outer_eq]; exact hr) hfixed hmz hP hz

end Geometry

/-! ## The averaged residual after the update -/

/-- The part of the angular residual not cancelled by the cross stress. -/
noncomputable def thetaRemainderField (G : Geometry) (S E : Tensor Point) : ScalarField Point :=
  thetaCovarianceChange G.operators E + G.operators.dz (S 2 1)

/-- The part of the axial residual not cancelled by the cross stress, with the
pressure change `p`. -/
noncomputable def axialRemainderField (G : Geometry) (S E : Tensor Point) (p : ScalarField Point) :
    ScalarField Point :=
      axialCovarianceChange G.operators E + G.operators.dz (S 2 2) + G.operators.dz p

/-- These hypotheses concern local regularity and the incoming
state. None is a bound or a cancellation assertion about the updated residual. -/
structure LocalData (G : Geometry) (c : Context Point) (u : State Point)
    (w : Oscillation Point) (q : OscillatoryScalar Point)
      (gaussian : Oscillation Point) : Prop where
  /-- The context uses the operators of the chosen geometry. -/
  operators_eq : c.operators = G.operators
  /-- The base velocity triple is smooth on the strip domain. -/
  base : SmoothTriple G.strip.domain c.base
  /-- The mean velocity triple is smooth on the strip domain. -/
  mean : SmoothTriple G.strip.domain u.mean
  /-- Each covariance entry is smooth on the strip domain. -/
  covariance : ∀ i j, SmoothOn G.strip.domain (u.covariance i j)
  /-- The angular mean residual is smooth on the lifted slow domain. -/
  theta : SmoothOn G.domain (u.thetaResidual c)
  /-- The axial mean residual is smooth on the lifted slow domain. -/
  axial : SmoothOn G.domain (u.axialResidual c)
  /-- The angular mean residual is supported in the moving stress annulus. -/
  theta_support : ∀ n, LocalSignedRequest.MovingSupport G.patch.a G.patch.b G.coord
    G.region.carrier (u.thetaResidual c n)
  /-- The axial mean residual is supported in the moving stress annulus. -/
  axial_support : ∀ n, LocalSignedRequest.MovingSupport G.patch.a G.patch.b G.coord
    G.region.carrier (u.axialResidual c n)
  /-- The angular fluxes satisfy the moving-field moment-balance assumptions. -/
  angular_flux : GaugeMomentBalances.MovingAngularInputs G.region G.patch.a G.patch.b c u
  /-- The axial fluxes satisfy the moving-field moment-balance assumptions. -/
  axial_flux : GaugeMomentBalances.MovingAxialInputs G.region G.patch.a G.patch.b c u
  /-- The initial radial source satisfies the moving-field regularity and support conditions. -/
  source : MovingField G (u.gr c)
  /-- The radial source after the wave update satisfies the moving-field conditions. -/
  updated_source : MovingField G ((waveStage G.gauge c u w q gaussian).gr c)
  /-- Radial gauge reconstruction leaves the starting state unchanged. -/
  reconstructed : VariableGaugeMean.reconstructState G.gauge c u = u
  /-- The second radial moment of the mean angular velocity vanishes. -/
  angular_mass : ∀ n z, z ∈ G.region.carrier → radialMoment 2 u.mean.angular n z = 0
  /-- The first radial moment of the mean axial velocity vanishes. -/
  axial_mass : ∀ n z, z ∈ G.region.carrier → radialMoment 1 u.mean.axial n z = 0

namespace LocalData

variable {G : Geometry} {c : Context Point} {u : State Point} {w : Oscillation Point}
  {q : OscillatoryScalar Point} {gaussian : Oscillation Point}
  (H : LocalData G c u w q gaussian)

include H

/-- The incoming pressure is smooth on the slow domain. -/
theorem pressure_smooth : SmoothOn G.domain u.pressure := by
  have hh := GaugeMomentBalances.pressureRecipe_movingField G.region G.gauge G.inner_pos
    G.exponent_pos G.length_eq c u
    (by simp only [G.inner_eq, G.outer_eq]; exact H.source)
  have he := hh.smooth
  simp only [GaugeMomentBalances.pressureRecipe, H.reconstructed] at he
  exact he

/-- The pressure change is smooth on the slow domain. -/
theorem pressureChange_smooth : SmoothOn G.domain (pressureChange G.gauge c u w q gaussian) := by
  have hh := GaugeMomentBalances.pressureRecipe_movingField G.region G.gauge G.inner_pos
    G.exponent_pos G.length_eq c (waveStage G.gauge c u w q gaussian)
    (by simp only [G.inner_eq, G.outer_eq]; exact H.updated_source)
  have hn : SmoothOn G.domain (waveStage G.gauge c u w q gaussian).pressure := by
    have he := hh.smooth
    simp only [GaugeMomentBalances.pressureRecipe, waveStage,
      GaugeMomentBalances.reconstructState_idempotent] at he ⊢
    exact he
  exact hn.sub H.pressure_smooth

/-- A covariance increment of class `α` gives a pressure change of class `α - κ`. -/
theorem pressureChange_mem {α κ : ℝ} (ho : OperatorBounds G.strip G.operators κ)
    (hX : TensorClass G.strip α (covarianceIncrement u.oscillation w)) :
    MeanClass G.strip (α - κ) (pressureChange G.gauge c u w q gaussian) := by
  have hclass : MeanClass G.strip (α - κ)
      ((waveStage G.gauge c u w q gaussian).gr c - u.gr c) := by
    apply class_congr (radialCovarianceChange_mem ho hX)
    simpa only [H.operators_eq] using waveStage_gr_change G.strip.isOpen_domain
      G.gauge c u w q gaussian H.base H.mean H.covariance (fun i j ↦ (hX i j).smooth)
  have hpres (s : State Point) : (VariableGaugeMean.reconstructState G.gauge c s).pressure =
      fun n x ↦ VariableGaugeMean.meanPressure G.gauge.radial.exponent G.patch.a G.patch.b
        (G.gauge.radial.frequency n) G.patch.a_lt_b (VariableGaugeMean.qLength G.coord)
        G.gauge.radial.radialDirection (s.gr c n) x := by
    funext n x
    simp only [VariableGaugeMean.reconstructState, G.length_eq, G.inner_eq, G.outer_eq]
  have hold : u.pressure = fun n x ↦ VariableGaugeMean.meanPressure G.gauge.radial.exponent
      G.patch.a G.patch.b (G.gauge.radial.frequency n) G.patch.a_lt_b
      (VariableGaugeMean.qLength G.coord) G.gauge.radial.radialDirection (u.gr c n) x := by
    rw [← H.reconstructed]
    exact hpres (VariableGaugeMean.reconstructState G.gauge c u)
  have hnew := hpres (u.addIncrement zeroTriple 0 w q ⟨0, gaussian, 0⟩)
  have hh := VariableGaugeMean.meanClass_meanPressure_change G.region G.patch.a_pos
    G.patch.a_lt_b G.exponent_pos G.left_pos G.right_pos G.epsilon G.slow
    G.epsilon_pos G.epsilon_le_one G.slow_ge_one H.updated_source.smooth H.source.smooth
    H.updated_source.supported H.source.supported
    hclass G.gauge.radial.frequency (fun _ ↦ G.gauge.radial.radialDirection)
  convert! hh using 1
  funext n x
  simp only [pressureChange, Pi.sub_apply, hold]
  exact congrArg (· - _) (congr_fun₂ hnew n x)

/-- The angular residual after the stage is the old residual plus the cross
flux plus the remainder field. -/
theorem theta_split {S E : Tensor Point}
    (hS : ∀ i j, SmoothOn G.strip.domain (S i j))
    (hE : ∀ i j, SmoothOn G.strip.domain (E i j))
    (hX : covarianceIncrement u.oscillation w = S + E) :
    Agree G.strip.domain ((waveStage G.gauge c u w q gaussian).thetaResidual c)
      (u.thetaResidual c + G.operators.radialDiv 2 (S 0 1) + thetaRemainderField G S E) := by
  have hXs : ∀ i j, SmoothOn G.strip.domain (covarianceIncrement u.oscillation w i j) := by
    rw [hX]
    exact fun i j ↦ (hS i j).add (hE i j)
  intro n x hx
  have hh := waveStage_theta_change G.strip.isOpen_domain G.gauge c u w q gaussian
    H.base H.mean H.covariance hXs n hx
  rw [H.operators_eq, hX] at hh
  have hr := G.operators.radialDiv_add G.strip.isOpen_domain 2 (hS 0 1) (hE 0 1) n hx
  have hz := G.operators.dz_add G.strip.isOpen_domain (hS 2 1) (hE 2 1) n hx
  simp only [thetaCovarianceChange, Pi.sub_apply, Pi.add_apply] at hh hr hz
  simp only [thetaRemainderField, thetaCovarianceChange, Pi.add_apply]
  linarith

/-- The axial residual after the stage is the old residual plus the cross flux
plus the remainder field. -/
theorem axial_split {S E : Tensor Point}
    (hS : ∀ i j, SmoothOn G.strip.domain (S i j))
    (hE : ∀ i j, SmoothOn G.strip.domain (E i j))
    (hX : covarianceIncrement u.oscillation w = S + E) :
    Agree G.strip.domain ((waveStage G.gauge c u w q gaussian).axialResidual c)
      (u.axialResidual c + G.operators.radialDiv 1 (S 0 2) +
        axialRemainderField G S E (pressureChange G.gauge c u w q gaussian)) := by
  have hXs : ∀ i j, SmoothOn G.strip.domain (covarianceIncrement u.oscillation w i j) := by
    rw [hX]
    exact fun i j ↦ (hS i j).add (hE i j)
  intro n x hx
  have hh := waveStage_axial_change G.strip.isOpen_domain G.gauge c u w q gaussian
    H.base H.mean H.covariance hXs (fun n ↦ (H.pressure_smooth n).mono G.strip_subset)
    (fun n ↦ (H.pressureChange_smooth n).mono G.strip_subset) n hx
  rw [H.operators_eq, hX] at hh
  have hr := G.operators.radialDiv_add G.strip.isOpen_domain 1 (hS 0 2) (hE 0 2) n hx
  have hz := G.operators.dz_add G.strip.isOpen_domain (hS 2 2) (hE 2 2) n hx
  simp only [axialCovarianceChange, Pi.sub_apply, Pi.add_apply] at hh hr hz
  simp only [axialRemainderField, axialCovarianceChange, Pi.add_apply]
  linarith

end LocalData

/-! ## The torus mean of the cross covariance -/

/-- The torus mean of a symmetric covariance is the double average of the
symmetrized product. -/
theorem meanBar_symmetricCovariance (p t : Oscillation Point)
    (hp : LabelSumBounds.AngularContinuous p) (ht : LabelSumBounds.AngularContinuous t)
    (i j : Fin 3) (n : ℕ) (x : Point) :
    StateMomentBalances.meanBar (LabelSumBounds.symmetricCovariance p t i j) n x =
      PartitionedCovariance.doubleAverage (fun Y θ ↦
        p n ((x.1, (x.2.1, Y)), θ) i * t n ((x.1, (x.2.1, Y)), θ) j +
        t n ((x.1, (x.2.1, Y)), θ) i * p n ((x.1, (x.2.1, Y)), θ) j) := by
  change PressureStream.torusAverage
    (fun z ↦ bilinearCovariance p t i j n z + bilinearCovariance t p i j n z) (x.1, x.2.1) =
    PressureStream.torusAverage (fun z ↦ SmoothLoop.angularMean (fun θ ↦
      p n (z, θ) i * t n (z, θ) j + t n (z, θ) i * p n (z, θ) j)) (x.1, x.2.1)
  apply PressureStream.torusAverage_congr_slice
  intro Y
  simp only [ bilinearCovariance,
    angularAverage, SmoothLoop.angularMean]
  rw [intervalIntegral.integral_add (((hp n _ i).fun_mul (ht n _ j)).intervalIntegrable _ _)
    (((ht n _ i).fun_mul (hp n _ j)).intervalIntegrable _ _), add_div]

end NavierStokes.SignedMeanGain
