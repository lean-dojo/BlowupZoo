/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.FreeTransport
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.MeasureTheory.AlmostEverywhere

/-!
# The solution of the free problem is a perturbation in the sense of a certificate

The coercive estimate of a certificate is stated for fields on `ℝ × ℝ³` with the list
`IsPerturbation`, but the fixed point argument works with abstract elements `freeInv P f`.
`Breakdown.Cert.freePerturbationHolds_of` derives from eight node propositions that every reading
`(v, G, H)` of `freeInv P f` with `f` in `invariantHH Γ` has a field `g` with
`IsPerturbation Γ P v G H g`. It also gives the weak equation of `g` and `G` against divergence-free
test fields. `Breakdown.certificate_orbit_proved` and `Breakdown.extended_certificate_orbit_proved`
pass it to their chains.

## Motivation

The coercive estimate of a certificate is stated for fields on `ℝ × ℝ³`: a velocity `v` with
weak derivatives `G`, `H` and a transport field `g` that satisfy the list `IsPerturbation`. The
fixed point argument works with abstract elements `freeInv P f` of a Hilbert space. To apply
the estimate, the fields read off `freeInv P f` must form such a perturbation. This module
proves it. It serves the free problem in the fixed point argument that leads from a
certificate, in either form, to a weak profile (question `unforced`); the chains certificate
and cell reach it.

## The idea

Let `(v, G, H)` be a reading of `u = freeInv P f`: `v(σ)` is the velocity of the gradient part
of `u(σ)` and `tr H(σ)` is minus the second part. Define the transport field `g` as a jointly
measurable representative of `f + Δv`, that is, of `(1/P) ∂σv + v/2 + (y·∇)v/2`. Measurability,
periodicity, the weak derivatives, zero divergence and the integrability clauses come from the
reading. The symmetry of `v` follows from the symmetry of the gradient part of `u`. The clause
`transport`, the weak form of the definition of `g`, is the mild formula for `freeInv P f`
tested against a test field. Finally `g - tr H` has the slices of `f`, which gives the weak
equation `∫ (⟨g, φ⟩ + G : ∇φ) = ⟨f, φ⟩` for divergence-free test fields.

## Main results

* **all** `Breakdown.Cert.freePerturbationHolds_of`: the proposition `FreePerturbationHolds`.
  For every set `Γ` of symmetries, every `P > 0`, every `f` in `invariantHH Γ` and every
  reading `(v, G, H)` of `freeInv P f` there is a field `g` with `IsPerturbation Γ P v G H g`
  and `∫ (⟨g, φ⟩ + G : ∇φ) = ⟨f, testInHH φ⟩` for every divergence-free space-time test field
  `φ`. Hypotheses: `FreeInvHolds`, `FreeEquivariantHolds`, `ReadingExistsHolds` (not used in
  the proof), `ProjectionHolds`, `TestPairingHolds`, `PropagatorBoundHolds`, `GradInvHolds`,
  `GraphClosedHolds`.
* **all** `Breakdown.Cert.Internal.FreePerturbation.invariant_of_reading`: if the gradient part
  of `u` is invariant under `Γ` and `(v, G, H)` is a reading of `u`, then
  `v(σ + θ₀, R y) = R v(σ, y)` almost everywhere for every `(R, θ₀)` in `Γ`.
* **all** `Breakdown.Cert.Internal.FreePerturbation.divergence_free_of_reading`,
  `Breakdown.Cert.Internal.FreePerturbation.sixth_power_of_reading`,
  `Breakdown.Cert.Internal.FreePerturbation.gradient_finite_of_reading`: for a reading of any
  `u` in `XX`, `G` has zero trace almost everywhere, `∫|v(σ)|⁶` is finite for almost every
  `σ`, and `G` is square integrable over a period.
* **all** `Breakdown.Cert.Internal.FreePerturbation.physToHH_fullField`: for a transport part
  `g` of `(f, u)` and a reading of `u`, `physToHH (g - tr H) = f`. Hypothesis:
  `ProjectionHolds`.
* **all** `Breakdown.Cert.Internal.FreePerturbation.weakEquation_of_reading`: under the same
  conditions and `TestPairingHolds`, `∫ (⟨g, φ⟩ + G : ∇φ) = ⟨f, testInHH φ⟩`.

The other 12 public declarations are statements that hold almost everywhere for shifts,
rotations and representatives, and the identity for `∫ ⟨g - tr H, φ⟩`.

## Relations

The transport field and the identity `transport` come from
`NavierStokes.Unforced.Cert.FreeTransport`
(`Breakdown.Cert.Internal.FreePerturbation.transport_of_reading`) and
`NavierStokes.Unforced.Cert.FreeTransportReading`
(`Breakdown.Cert.Internal.FreePerturbation.exists_transportPart`).
`Breakdown.IsPerturbation` is defined in `NavierStokes.Unforced.Cert.Statement`.
`Breakdown.certificate_orbit_proved` and `Breakdown.extended_certificate_orbit_proved` pass the
theorem to the assemblies, where the coercive estimate for the bordered operator, the modulus
of continuity in time, the enclosure by adjoint fields and the weak equation consume it.
`NavierStokes.Unforced.Cert.TimeModulus` also uses three of the lemmas on readings.

## What stays open

The propositions are hypotheses here; other modules prove them without any assumption on a
certificate. The statement is for every reading of `freeInv P f`; that a reading exists is
`Breakdown.Cert.ReadingExistsHolds`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.FreePerturbation

theorem ae_prod_of_ae_ae {F : Type*} [NormedAddCommGroup F] {f f' : ℝ × Space → F}
    (hf : AEStronglyMeasurable f volume) (hf' : AEStronglyMeasurable f' volume)
    (h : ∀ᵐ σ : ℝ, ∀ᵐ y : Space, f (σ, y) = f' (σ, y)) : f =ᵐ[volume] f' := by
  rw [Measure.volume_eq_prod] at hf hf' ⊢
  have e1 := hf.ae_eq_mk
  have e2 := hf'.ae_eq_mk
  have hs : MeasurableSet {z | hf.mk f z = hf'.mk f' z} :=
    hf.stronglyMeasurable_mk.measurableSet_eq_fun hf'.stronglyMeasurable_mk
  have hm : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure Space)), hf.mk f z = hf'.mk f' z := by
    rw [Measure.ae_prod_iff_ae_ae hs]
    filter_upwards [Measure.ae_ae_eq_curry_of_prod e1, Measure.ae_ae_eq_curry_of_prod e2, h] with σ h1 h2 h3
    filter_upwards [h1, h2, h3] with y a b c
    simp only [Function.curry_apply] at a b
    rw [← a, ← b, c]
  filter_upwards [e1, e2, hm] with z a b c
  rw [a, b, c]

theorem rotHH_ae (R : Space ≃ₗᵢ[ℝ] Space) (w : HH) :
    ∀ᵐ t : UnitAddCircle, ((rotHH R w : HH) : UnitAddCircle → HBar) t = rotX R ((w : UnitAddCircle → HBar) t) :=
  ContinuousLinearMap.coeFn_compLpL _ _

theorem shift_eq_rot {u : XX} {Γ : Set Symmetry} (hu : IsInvariantXX Γ u) {γ : Symmetry} (hγ : γ ∈ Γ) :
    (shiftLp γ.2 : HH →L[ℝ] HH) (gradCLM u) = rotHH γ.1 (gradCLM u) := by
  have h0 : gradCLM u ∈ LinearMap.ker
      (((shiftLp γ.2 : HH →L[ℝ] HH) - rotHH γ.1 : HH →L[ℝ] HH) : HH →ₗ[ℝ] HH) :=
    (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hu γ) hγ
  have h2 : (shiftLp γ.2 : HH →L[ℝ] HH) (gradCLM u) - rotHH γ.1 (gradCLM u) = 0 :=
    LinearMap.mem_ker.1 h0
  exact sub_eq_zero.1 h2

theorem shift_slices_circle {u : XX} {Γ : Set Symmetry} (hu : IsInvariantXX Γ u) {γ : Symmetry}
    (hγ : γ ∈ Γ) : ∀ᵐ t : UnitAddCircle, gradPart ((u : UnitAddCircle → XBar) (t + (γ.2 : UnitAddCircle))) =
      rotX γ.1 (gradPart ((u : UnitAddCircle → XBar) t)) := by
  filter_upwards [coeFn_shift γ.2 (gradCLM u), rotHH_ae γ.1 (gradCLM u), gradCLM_ae u,
    ae_unitAddCircle_add_coe γ.2 (gradCLM_ae u)] with t a b c d
  exact d.symm.trans (a.symm.trans ((congrArg (fun w : HH => (w : UnitAddCircle → HBar) t)
    (shift_eq_rot hu hγ)).trans (b.trans (congrArg (rotX γ.1) c))))

theorem shift_slices {u : XX} {Γ : Set Symmetry} (hu : IsInvariantXX Γ u) {γ : Symmetry} (hγ : γ ∈ Γ) :
    ∀ᵐ σ : ℝ, gradPart ((u : UnitAddCircle → XBar) ((σ + γ.2 : ℝ) : UnitAddCircle)) =
      rotX γ.1 (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) := by
  filter_upwards [(ae_coe_iff _).1 (shift_slices_circle hu hγ)] with σ hσ
  exact (congrArg (fun s : UnitAddCircle => gradPart ((u : UnitAddCircle → XBar) s))
    (AddCircle.coe_add (1 : ℝ) σ γ.2)).trans hσ

/-- If the gradient part of `u` is invariant under `Γ` and `(v, G, H)` is a reading of `u`, then `v`
is invariant under `Γ`. That is, `v(σ + θ₀, R y) = R v(σ, y)` almost everywhere on `ℝ × ℝ³`, for
every `(R, θ₀)` in `Γ`. -/
theorem invariant_of_reading {Γ : Set Symmetry} {u : XX} (hu : IsInvariantXX Γ u) {v : VelField}
    {G : GradField} {H : SecondField} (hr : IsReadingOf u v G H) :
    ∀ γ ∈ Γ, ∀ᵐ z : ℝ × Space, v (z.1 + γ.2) (γ.1 z.2) = γ.1 (v z.1 z.2) := by
  intro γ hγ
  have hT : MeasurePreserving (Prod.map (fun σ : ℝ => σ + γ.2) (fun y : Space => γ.1 y))
      (volume : Measure (ℝ × Space)) volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_right volume γ.2).prod γ.1.measurePreserving
  have hm1 : AEStronglyMeasurable (fun z : ℝ × Space => v (z.1 + γ.2) (γ.1 z.2)) volume :=
    hr.measurable_velocity.comp_measurePreserving hT
  have hm2 : AEStronglyMeasurable (fun z : ℝ × Space => γ.1 (v z.1 z.2)) volume :=
    γ.1.continuous.comp_aestronglyMeasurable hr.measurable_velocity
  refine ae_prod_of_ae_ae hm1 hm2 ?_
  have hshift : ∀ᵐ σ : ℝ, v (σ + γ.2) =ᵐ[volume]
      (velocity (gradPart ((u : UnitAddCircle → XBar) ((σ + γ.2 : ℝ) : UnitAddCircle))) : Space → Space) :=
    (measurePreserving_add_right volume γ.2).quasiMeasurePreserving.ae hr.velocity_eq
  filter_upwards [hshift, hr.velocity_eq, shift_slices hu hγ] with σ h1 h2 h3
  rw [h3] at h1
  have h4 := h1.trans (velocityCov_holds.1 γ.1 _)
  have h5 : pushForward γ.1 (velocity (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space)
      =ᵐ[volume] pushForward γ.1 (v σ) := by
    have h6 := γ.1.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp h2.symm
    filter_upwards [h6] with y hy
    simp only [pushForward, Function.comp_apply] at hy ⊢
    rw [hy]
  have h7 := γ.1.measurePreserving.quasiMeasurePreserving.ae_eq_comp (h4.trans h5)
  filter_upwards [h7] with y hy
  simp only [Function.comp_apply, pushForward, LinearIsometryEquiv.symm_apply_apply] at hy
  exact hy

theorem divergence_free_of_reading {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hr : IsReadingOf u v G H) : ∀ᵐ σ : ℝ, ∀ᵐ y, ∑ i : Fin 3, (G σ y (unitVector i)) i = 0 := by
  filter_upwards [hr.velocity_eq, hr.weak_gradient] with σ h1 h2
  filter_upwards [ae_all_iff.2 (column_ae_eq_partialX _ h2 h1),
    partialX_divergence (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle)))] with y hy h0
  simp only [hy]
  exact h0

theorem sixth_power_of_reading {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hr : IsReadingOf u v G H) : ∀ᵐ σ : ℝ, ∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 6) < ⊤ := by
  filter_upwards [hr.velocity_eq] with σ h1
  rw [lintegral_congr_ae (h1.mono fun y hy => by rw [hy])]
  exact Internal.SliceFields.lintegral_sixth_lt_top _

theorem gradient_finite_of_reading {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hr : IsReadingOf u v G H) : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤ := by
  refine periodLIntegral_lt_top_of_slices
    (fun i : Fin 3 => ContinuousLinearMap.compLpL 2 volume ((partialX i).comp gradPart) u) _ ?_
  have hc : ∀ i : Fin 3, ∀ᵐ σ : ℝ,
      (ContinuousLinearMap.compLpL 2 volume ((partialX i).comp gradPart) u (σ : UnitAddCircle) : L2R) =
        partialX i (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) := fun i =>
    (ae_coe_iff _).1 (ContinuousLinearMap.coeFn_compLpL _ u)
  filter_upwards [hr.velocity_eq, hr.weak_gradient, ae_all_iff.2 hc] with σ h1 h2 h3
  filter_upwards [ae_all_iff.2 (column_ae_eq_partialX _ h2 h1)] with y hy
  simp only [matSq, hy, h3]

theorem toLpOrZero_eq_of_ae {F' : Space → Space} (w : L2R) (h : F' =ᵐ[volume] (w : Space → Space)) :
    toLpOrZero 2 F' = w := by
  have hm : MemLp F' 2 volume := (Lp.memLp w).ae_eq h.symm
  unfold toLpOrZero
  rw [dite_eq_left hm]
  exact Lp.ext (hm.coeFn_toLp.trans h)

theorem circleLpOrZero_eq_of_ae {F' : UnitAddCircle → HBar} (w : HH)
    (h : F' =ᵐ[volume] (w : UnitAddCircle → HBar)) : circleLpOrZero F' = w := by
  have hm : MemLp F' 2 volume := (Lp.memLp w).ae_eq h.symm
  unfold circleLpOrZero
  rw [dite_eq_left hm]
  exact Lp.ext (hm.coeFn_toLp.trans h)

/-- If `ProjectionHolds` holds, then `physToHH (fullField g H) = f` for a transport part `g` of
`(f, u)` and a reading `(v, G, H)` of `u`. Here `fullField g H` is `g - tr H`, with the trace
`secondDerivTrace`, and `ProjectionHolds` collects the properties of the solenoidal projection
`solProj`. -/
theorem physToHH_fullField (hProj : ProjectionHolds) {f : HH} {u : XX} {v : VelField} {G : GradField}
    {H : SecondField} (hr : IsReadingOf u v G H) {g : ℝ → Space → Space} (hg : IsTransportPart f u g) :
    physToHH (fullField g H) = f := by
  have hper : IsTimePeriodic (fullField g H) := (isPeriodicField_fullField hr hg).2.1
  have hs : ∀ᵐ t : UnitAddCircle, fullField g H (circleRep t) =ᵐ[volume]
      (toPhysH ((f : UnitAddCircle → HBar) t) : Space → Space) := by
    refine (ae_coe_iff _).2 ?_
    filter_upwards [fullField_slices hr hg] with σ hσ
    rw [JointRepresentativeInternal.periodic_of_coe_eq hper (coe_circleRep (σ : UnitAddCircle))]
    exact hσ
  have hae : (onCircle fun σ => solField (fullField g H σ)) =ᵐ[volume] (f : UnitAddCircle → HBar) := by
    filter_upwards [hs] with t ht
    show solProj (toLpOrZero 2 (fullField g H (circleRep t))) = (f : UnitAddCircle → HBar) t
    rw [toLpOrZero_eq_of_ae _ ht]
    exact hProj.2.2.2 _
  exact circleLpOrZero_eq_of_ae f hae

theorem integral_fullField {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hr : IsReadingOf u v G H) {g : ℝ → Space → Space}
    (hgm : AEStronglyMeasurable (fun z : ℝ × Space => g z.1 z.2) volume) (hgp : IsTimePeriodic g)
    (hgf : periodLIntegral (fun σ y => ‖g σ y‖ ^ 2) < ⊤) (φ : ℝ → Space → Space)
    (hφ : IsSpaceTimeTestVector φ) :
    ∫ z : ℝ × Space, inner ℝ (fullField g H z.1 z.2) (φ z.1 z.2) =
      ∫ z : ℝ × Space, (inner ℝ (g z.1 z.2) (φ z.1 z.2)
        + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) := by
  have hφc : Continuous (fun z : ℝ × Space => φ z.1 z.2) := hφ.1.continuous
  have i1 := integrable_inner_of_periodic hgm hgp hgf hφc hφ.2
  have i2 := integrable_inner_of_periodic (F := fun σ y => secondDerivTrace (H σ y))
    (continuous_secondDerivTrace.comp_aestronglyMeasurable hr.measurable_second)
    (fun σ y => by simp only [hr.periodic_second σ y]) (sumSecondPartials_finite_of_reading hr) hφc hφ.2
  obtain ⟨i3, e3⟩ := integral_matInner_eq hr φ hφ
  have e0 : (fun z : ℝ × Space => inner ℝ (fullField g H z.1 z.2) (φ z.1 z.2)) =
      fun z => inner ℝ (g z.1 z.2) (φ z.1 z.2) - inner ℝ (secondDerivTrace (H z.1 z.2)) (φ z.1 z.2) :=
    funext fun z => inner_sub_left _ _ _
  rw [e0, integral_sub i1 i2, integral_add i1 i3, e3, sub_eq_add_neg]

/-- If `ProjectionHolds` and `TestPairingHolds` hold, then `∫ (⟨g, φ⟩ + G : ∇φ) = ⟨f, testInHH φ⟩`
for every divergence-free space-time test field `φ`. Here `g` is a transport part of `(f, u)`,
`(v, G, H)` is a reading of `u`, and `G : ∇φ` is `matInner G ∇φ`. -/
theorem weakEquation_of_reading (hProj : ProjectionHolds) (hTest : TestPairingHolds) (f : HH) (u : XX)
    {v : VelField} {G : GradField} {H : SecondField} (hr : IsReadingOf u v G H) {g : ℝ → Space → Space}
    (hg : IsTransportPart f u g) (φ : ℝ → Space → Space) (hφ : IsSpaceTimeTestField φ) :
    ∫ z : ℝ × Space, (inner ℝ (g z.1 z.2) (φ z.1 z.2)
      + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) = inner ℝ f (testInHH φ) := by
  have h := hTest (fullField g H) (isPeriodicField_fullField hr hg) φ hφ
  rw [physToHH_fullField hProj hr hg] at h
  rw [h, integral_fullField hr hg.1 hg.2.1 (derivative_finite_of_transportPart hg) φ ⟨hφ.1, hφ.2.1⟩]

end Internal.FreePerturbation

open Internal.FreePerturbation

/-- The fields read off the free solution form a perturbation in the sense of a certificate. This is
`FreePerturbationHolds`, derived from eight node propositions: for `P > 0`, `f` in `invariantHH Γ`
and a reading `(v, G, H)` of `freeInv P f` there is `g` with `IsPerturbation Γ P v G H g` and
`∫ (⟨g, φ⟩ + G : ∇φ) = ⟨f, testInHH φ⟩` for test fields `φ`. The proof takes `g` from
`exists_transportPart`, fills most clauses from the reading, and gets the clause `transport` from
`transport_of_reading`, the symmetry from `invariant_of_reading` and the weak equation from
`weakEquation_of_reading`. -/
theorem freePerturbationHolds_of (h1 : FreeInvHolds) (h2 : FreeEquivariantHolds)
    (_h3 : ReadingExistsHolds) (h4 : ProjectionHolds) (h5 : TestPairingHolds)
    (h6 : PropagatorBoundHolds) (h7 : GradInvHolds) (h8 : GraphClosedHolds) : FreePerturbationHolds := by
  intro Γ P hP f hf v G H hr
  obtain ⟨g, hg⟩ := exists_transportPart f (freeInv P f)
  refine ⟨g, ⟨hr.measurable_velocity, hr.measurable_gradient, hr.measurable_second, hg.1,
    hr.periodic_velocity, hr.periodic_gradient, hr.periodic_second, hg.2.1, hr.weak_gradient,
    hr.weak_second, divergence_free_of_reading hr, sixth_power_of_reading hr,
    gradient_finite_of_reading hr, sumSecondPartials_finite_of_reading hr,
    derivative_finite_of_transportPart hg, fun φ hφ => transport_of_reading h1 h4 h6 h7 h8 hP f hr hg φ hφ,
    invariant_of_reading (h2 Γ P hP f hf) hr⟩, fun φ hφ => weakEquation_of_reading h4 h5 f _ hr hg φ hφ⟩

end Breakdown.Cert
