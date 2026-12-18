/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.Nodes
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# The coercive clause of a certificate restated for the bordered operator

The clause `coercive` of a certificate is about fields with weak derivatives, but the fixed point
argument works in `HH` and `XX`. `Breakdown.Cert.coerciveBorderedHolds_of` carries it over from node
propositions: for a certificate and symmetric `f`, `sizeZ` of `freeInv P f` and `κ` is bounded by
norms of a periodic `L²` field `F` that represents `(bordered d p (f, κ)).1`, plus the pin values.
`Breakdown.certificate_orbit_proved` of `NavierStokes.Unforced.Cert.Main` passes it to the fixed
point chain.

## Motivation

The clause `coercive` of a certificate is an estimate for fields with weak derivatives and
right sides in `L²`, while the fixed point argument works with elements of the Hilbert spaces
`HH` and `XX`. This module translates the clause into an estimate for the bordered operator on
these spaces; despite its name it belongs to the fixed point argument of the certificate
chain, and the coercive, cell and fractional chains use its integrability lemmas (question
`unforced`).

## The idea

Let `f` be an element of `HH` that is invariant under the symmetries of the certificate
(symmetric, for short), `κ` in `ℝᵏ`, and `F` a periodic field in `L²` that represents the
first component of `bordered d p (f, κ)` against divergence free test fields.
Read `u = freeInv P f` as fields `(v, G, H)`. The node on the free problem gives `g` such that
`(v, G, H, g)` is a perturbation and `g - Δv` represents `f`. The pairing formulas of the
convection and of the actuators then show that `F` is a right side for this perturbation in
the sense of `IsRightSide`. So the clause `coercive` applies, and its left side and its pin
term are the size `sizeZ` and the pin map of `u`, because the energy and the pin values of the
fields are those of `u`.

## Main results

* **all** `Breakdown.Cert.coerciveBorderedHolds_of`: the propositions `ReadingExistsHolds`,
  `ReadingEnergyHolds`, `FreePerturbationHolds`, `ConvectionHolds`, `DataHolds` and
  `TestPairingHolds` imply `CoerciveBorderedHolds`. That is: for every certificate `d`, every
  `p` in the box, every symmetric `f`, every `κ` and every periodic `F` in `L²` with
  `∫ ⟨F, φ⟩ = ⟨(bordered d p (f, κ)).1, testInHH φ⟩` for all divergence free test fields `φ`,
  `sizeZ w (freeInv P f) κ ≤ c₁ ‖F‖ + c_b ‖F‖_ball + c₂ |pinMap d (freeInv P f)|`, with the
  constants `coerciveL2`, `coerciveBall`, `coercivePin` of `d`. The proof does not use the last
  hypothesis.
* **all** `Breakdown.Cert.Internal.CoerciveBordered.isRightSide_of`: for a certificate, a
  reading `(v, G, H)` of `u` that is a perturbation with `g`, and the four pairing identities
  for `F`, `f`, the convection and the actuators, `F` is a right side in the sense of
  `IsRightSide`.
* **general lemma** `Breakdown.Cert.Internal.CoerciveBordered.column_locallyIntegrable`,
  `Breakdown.Cert.Internal.CoerciveBordered.integrable_matNorm`: for a periodic gradient field
  `G` that is square integrable over a period, the norm of each column is locally integrable
  and `⟨G, ∇φ⟩` is integrable for every test field `φ`.
* **general lemma** `Breakdown.Cert.Internal.CoerciveBordered.locallyIntegrable_norm_velocity`: the
  norm of the velocity of a reading is locally integrable.

There are 20 further lemmas, on the continuity and the support of test fields and of the
profile, and on the integrability of the convection and actuator terms.

* **general lemma** `Breakdown.locallyIntegrable_of_matSq`, `Breakdown.Cert.integrable_transport`,
  `Breakdown.locallyIntegrable_of_periodic`, `Breakdown.integrable_derivative_test`, in the last
  section of the file: basic facts that several modules use. Each has its own docstring.


## Relations

The node propositions are defined in `NavierStokes.Unforced.Cert.Nodes`.
`Breakdown.certificate_orbit_proved` of `NavierStokes.Unforced.Cert.Main` passes
`coerciveBorderedHolds_of` to `Breakdown.Cert.certificate_orbit_of_nodes`, where
`Breakdown.Cert.borderedInvertibleHolds_of` and the fixed point nodes use it.
`NavierStokes.Unforced.Cert.ExtendedCoerciveBordered` is the analogue for the extended
certificate. The integrability lemmas are used in
`NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof`,
`NavierStokes.Unforced.Cert.HeldMapsTo` and in modules of the folder `CertCell`.

The module uses the shared lemmas `PDE.Analysis.lintegral_Ioc_periodic` of
`PDE.Analysis.MeasureTheory.Lintegral`.

The module uses the shared lemmas `Breakdown.integrable_inner_of_periodic` and
`Breakdown.locallyIntegrable_of_periodic_sq` of `NavierStokes.Unforced.Cert.StatementLemmas`.

## What stays open

The estimate is the clause `coercive` of `IsCertificate`, a hypothesis that only a certificate
can discharge. The module transports the clause to the bordered operator; it does not prove
it.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.CoerciveBordered

theorem lintegral_ball_velocity_le (h : Freq.X) (y₀ : Space) :
    ∫⁻ y in Metric.ball y₀ 1, ‖(velocity h : Space → Space) y‖ₑ ≤
      ENNReal.ofReal (‖velocity‖ * ‖h‖) *
        volume (Metric.ball y₀ 1) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) := by
  rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (velocity h)).restrict]
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (Metric.ball y₀ 1))
    (p := 1) (q := 6) (by norm_num) (Lp.aestronglyMeasurable (velocity h)).restrict
  rw [Measure.restrict_apply_univ] at h1
  refine h1.trans ?_
  gcongr
  calc eLpNorm (velocity h : Space → Space) 6 (volume.restrict (Metric.ball y₀ 1))
      ≤ eLpNorm (velocity h : Space → Space) 6 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = ‖velocity h‖ₑ := (Lp.eNorm_def _).symm
    _ = ENNReal.ofReal ‖velocity h‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (‖velocity‖ * ‖h‖) := ENNReal.ofReal_le_ofReal (velocity.le_opNorm h)

theorem ball_bound (x₀ : Space) (q : XBar) (w : Space → Space)
    (hw : w =ᵐ[volume] (velocity (gradPart q) : Space → Space)) :
    ∫⁻ y in Metric.ball x₀ (1 : ℝ), ‖w y‖ₑ ≤
      ENNReal.ofReal (‖velocity‖ * ‖gradPart‖ * ‖q‖) *
        volume (Metric.ball x₀ (1 : ℝ)) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) := by
  calc ∫⁻ y in Metric.ball x₀ (1 : ℝ), ‖w y‖ₑ
      = ∫⁻ y in Metric.ball x₀ (1 : ℝ), ‖(velocity (gradPart q) : Space → Space) y‖ₑ :=
        lintegral_congr_ae (ae_restrict_of_ae (hw.mono fun y hy => congrArg (fun a : Space => ‖a‖ₑ) hy))
    _ ≤ ENNReal.ofReal (‖velocity‖ * ‖gradPart q‖) *
          volume (Metric.ball x₀ (1 : ℝ)) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) :=
        lintegral_ball_velocity_le _ _
    _ ≤ _ := by
        gcongr ?_ * _
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (gradPart.le_opNorm _) (norm_nonneg _)

/-- If `(v, G, H)` is a reading of `u` in `XX` (`IsReadingOf u v G H`), the norm `(σ, y) ↦ ‖v σ y‖`
of the velocity is locally integrable on `ℝ × ℝ³`. -/
theorem locallyIntegrable_norm_velocity {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (h : IsReadingOf u v G H) :
    LocallyIntegrable (fun z : ℝ × Space => ‖v z.1 z.2‖) volume := by
  intro x
  refine ⟨Set.Ioo (x.1 - 1 / 2) (x.1 - 1 / 2 + 1) ×ˢ Metric.ball x.2 1,
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) (Metric.ball_mem_nhds _ one_pos), ?_⟩
  refine ⟨h.measurable_velocity.norm.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp only [eNorm_norm]
  have hK : volume (Metric.ball x.2 (1 : ℝ)) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne
  have hu : ∫⁻ t : UnitAddCircle, ENNReal.ofReal (‖velocity‖ * ‖gradPart‖ *
      ‖(u : UnitAddCircle → XBar) t‖) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => by positivity)).1
      (((Lp.memLp u).integrable one_le_two).norm.const_mul (‖velocity‖ * ‖gradPart‖)).2
  have hu' : ∫⁻ σ in Set.Ioc (x.1 - 1 / 2) (x.1 - 1 / 2 + 1), ENNReal.ofReal (‖velocity‖ * ‖gradPart‖ *
      ‖(u : UnitAddCircle → XBar) (σ : UnitAddCircle)‖) < ⊤ := by
    rw [AddCircle.lintegral_preimage (T := (1 : ℝ)) (x.1 - 1 / 2)
      (fun t => ENNReal.ofReal (‖velocity‖ * ‖gradPart‖ * ‖(u : UnitAddCircle → XBar) t‖))]
    exact hu
  calc ∫⁻ z in Set.Ioo (x.1 - 1 / 2) (x.1 - 1 / 2 + 1) ×ˢ Metric.ball x.2 (1 : ℝ), ‖v z.1 z.2‖ₑ
      ≤ ∫⁻ z in Set.Ioc (x.1 - 1 / 2) (x.1 - 1 / 2 + 1) ×ˢ Metric.ball x.2 (1 : ℝ), ‖v z.1 z.2‖ₑ :=
        lintegral_mono_set (Set.prod_mono Set.Ioo_subset_Ioc_self subset_rfl)
    _ = ∫⁻ σ in Set.Ioc (x.1 - 1 / 2) (x.1 - 1 / 2 + 1), ∫⁻ y in Metric.ball x.2 (1 : ℝ), ‖v σ y‖ₑ := by
        rw [Measure.volume_eq_prod, setLIntegral_prod (fun z : ℝ × Space => ‖v z.1 z.2‖ₑ)
          h.measurable_velocity.eNorm.restrict]
    _ ≤ ∫⁻ σ in Set.Ioc (x.1 - 1 / 2) (x.1 - 1 / 2 + 1),
        ENNReal.ofReal (‖velocity‖ * ‖gradPart‖ * ‖(u : UnitAddCircle → XBar) (σ : UnitAddCircle)‖) *
          volume (Metric.ball x.2 (1 : ℝ)) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae h.velocity_eq] with σ hσ
        exact ball_bound _ _ _ hσ
    _ = (∫⁻ σ in Set.Ioc (x.1 - 1 / 2) (x.1 - 1 / 2 + 1),
        ENNReal.ofReal (‖velocity‖ * ‖gradPart‖ * ‖(u : UnitAddCircle → XBar) (σ : UnitAddCircle)‖)) *
          volume (Metric.ball x.2 (1 : ℝ)) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) :=
        lintegral_mul_const' _ _ hK
    _ < ⊤ := ENNReal.mul_lt_top hu' hK.lt_top

theorem continuous_fderiv_test {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    Continuous (fun z : ℝ × Space => fderiv ℝ (φ z.1) z.2) := by
  have h1 : ContDiff ℝ (1 : ℕ) (fun z : ℝ × Space => φ z.1 z.2) := contDiff_infty.1 hφ.1 1
  have h2 : ContDiff ℝ (1 : ℕ) (Function.uncurry fun (z : ℝ × Space) (y : Space) => φ z.1 y) :=
    h1.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (h2.fderiv (g := fun z : ℝ × Space => z.2) contDiff_snd (n := 0) (by norm_num)).continuous

theorem hasCompactSupport_fderiv_test {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    HasCompactSupport (fun z : ℝ × Space => fderiv ℝ (φ z.1) z.2) := by
  apply hφ.2.1.mono'
  intro z hz
  by_contra hn
  apply hz
  have h0 : ∀ᶠ w in 𝓝 z, (fun z : ℝ × Space => φ z.1 z.2) w = 0 :=
    notMem_tsupport_iff_eventuallyEq.1 hn
  have hc : Continuous (fun y : Space => ((z.1, y) : ℝ × Space)) := by fun_prop
  have h2 : (φ z.1) =ᶠ[𝓝 z.2] fun _ => 0 := hc.continuousAt.tendsto.eventually h0
  show fderiv ℝ (φ z.1) z.2 = 0
  rw [h2.fderiv_eq]
  simp

theorem continuous_fderiv_test_apply {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ)
    (i : Fin 3) : Continuous (fun z : ℝ × Space => fderiv ℝ (φ z.1) z.2 (unitVector i)) :=
  (continuous_fderiv_test hφ).clm_apply continuous_const

theorem hasCompactSupport_fderiv_test_apply {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ)
    (i : Fin 3) : HasCompactSupport (fun z : ℝ × Space => fderiv ℝ (φ z.1) z.2 (unitVector i)) :=
  (hasCompactSupport_fderiv_test hφ).comp_left (g := fun L : Space →L[ℝ] Space => L (unitVector i))
    (by simp)

theorem column_measurable {G : GradField}
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) (i : Fin 3) :
    AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2 (unitVector i)) volume :=
  (ContinuousLinearMap.apply ℝ Space (unitVector i)).continuous.comp_aestronglyMeasurable hm

theorem column_periodic {G : GradField} (hp : IsTimePeriodic G) (i : Fin 3) :
    IsTimePeriodic (fun σ y => G σ y (unitVector i)) := fun σ y => by simp only [hp σ y]

theorem column_finite {G : GradField} (hf : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤)
    (i : Fin 3) : periodLIntegral (fun σ y => ‖G σ y (unitVector i)‖ ^ 2) < ⊤ := by
  refine lt_of_le_of_lt (periodLIntegral_mono fun σ y => ?_) hf
  unfold matSq
  exact Finset.single_le_sum (f := fun j : Fin 3 => ‖G σ y (unitVector j)‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i)

theorem column_locallyIntegrable {G : GradField}
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) (hp : IsTimePeriodic G)
    (hf : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤) (i : Fin 3) :
    LocallyIntegrable (fun z : ℝ × Space => ‖G z.1 z.2 (unitVector i)‖) volume :=
  locallyIntegrable_of_periodic_sq (fun σ y => ‖G σ y (unitVector i)‖) (column_measurable hm i).norm
    (fun σ y => by simp only [hp σ y]) (column_finite hf i)

theorem integrable_matNorm {G : GradField}
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) (hp : IsTimePeriodic G)
    (hf : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤) {φ : ℝ → Space → Space}
    (hφ : IsSpaceTimeTestField φ) :
    Integrable (fun z : ℝ × Space => matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) volume := by
  unfold matInner
  refine integrable_finsetSum _ fun i _ => ?_
  exact integrable_inner_of_periodic (column_measurable hm i) (column_periodic hp i)
    (column_finite hf i) (continuous_fderiv_test_apply hφ i) (hasCompactSupport_fderiv_test_apply hφ i)

theorem continuous_profile {k : ℕ} {d : CertificateData k} (hd : IsCertificate d) (p : Fin k → ℝ) :
    Continuous (fun z : ℝ × Space => d.profile p z.1 z.2) :=
  hd.profile_smooth.continuous.comp (continuous_const.prodMk continuous_id)

theorem continuous_fderiv_profile {k : ℕ} {d : CertificateData k} (hd : IsCertificate d)
    (p : Fin k → ℝ) : Continuous (fun z : ℝ × Space => fderiv ℝ (d.profile p z.1) z.2) := by
  have h2 : ContDiff ℝ 2 (Function.uncurry fun (z : ℝ × Space) (y : Space) => d.profile p z.1 y) :=
    hd.profile_smooth.comp (contDiff_const.prodMk (contDiff_fst.fst.prodMk contDiff_snd))
  exact (h2.fderiv (g := fun z : ℝ × Space => z.2) contDiff_snd (n := 0) (by norm_num)).continuous

theorem integrable_convection {k : ℕ} {d : CertificateData k} (hd : IsCertificate d)
    (p : Fin k → ℝ) {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hread : IsReadingOf u v G H) (hGf : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤)
    {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    Integrable (fun z : ℝ × Space => inner ℝ (G z.1 z.2 (d.profile p z.1 z.2)
      + fderiv ℝ (d.profile p z.1) z.2 (v z.1 z.2)) (φ z.1 z.2)) volume := by
  have hW := continuous_profile hd p
  have hDW := continuous_fderiv_profile hd p
  have hφc := continuous_test hφ
  have hGm := hread.measurable_gradient
  have hvm := hread.measurable_velocity
  simp_rw [inner_add_left]
  refine Integrable.add ?_ ?_
  · have hmeas : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2 (d.profile p z.1 z.2)) volume :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ hGm hW.aestronglyMeasurable
    refine integrable_of_le (c := fun z => ‖d.profile p z.1 z.2‖ * ‖φ z.1 z.2‖)
      (hmeas.inner hφc.aestronglyMeasurable)
      (locallyIntegrable_finsetSum Finset.univ fun j _ =>
        column_locallyIntegrable hGm hread.periodic_gradient hGf j)
      (hW.norm.mul hφc.norm) (hφ.2.1.norm.mul_left) fun z => ?_
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := norm_apply_le_sum (G z.1 z.2) (d.profile p z.1 z.2)
    calc ‖G z.1 z.2 (d.profile p z.1 z.2)‖ * ‖φ z.1 z.2‖
        ≤ (‖d.profile p z.1 z.2‖ * ∑ j : Fin 3, ‖G z.1 z.2 (unitVector j)‖) * ‖φ z.1 z.2‖ := by
          gcongr
      _ = _ := by ring
  · have hmeas : AEStronglyMeasurable
        (fun z : ℝ × Space => fderiv ℝ (d.profile p z.1) z.2 (v z.1 z.2)) volume :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ hDW.aestronglyMeasurable hvm
    refine integrable_of_le (c := fun z => ‖fderiv ℝ (d.profile p z.1) z.2‖ * ‖φ z.1 z.2‖)
      (hmeas.inner hφc.aestronglyMeasurable)
      (locallyIntegrable_norm_velocity hread) (hDW.norm.mul hφc.norm) (hφ.2.1.norm.mul_left)
      fun z => ?_
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖fderiv ℝ (d.profile p z.1) z.2 (v z.1 z.2)‖ * ‖φ z.1 z.2‖
        ≤ (‖fderiv ℝ (d.profile p z.1) z.2‖ * ‖v z.1 z.2‖) * ‖φ z.1 z.2‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ = _ := by ring

theorem bordered_fst {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ) (f : HH) (κ : Fin k → ℝ) :
    (bordered d p (f, κ)).1 = f + convection d p (freeInv (d.period p) f) + actuatorH d κ := by
  unfold bordered
  simp only [ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

theorem integrand_eq (g F1 F2 F3 φ : Space) (a : ℝ) :
    inner ℝ g φ + a + inner ℝ (F1 + F2) φ + inner ℝ F3 φ = inner ℝ (g + F1 + F2 + F3) φ + a := by
  simp only [inner_add_left]
  ring

theorem isRightSide_of {k : ℕ} {d : CertificateData k} (hd : IsCertificate d) (p : Fin k → ℝ)
    (f : HH) (κ : Fin k → ℝ) (F : ℝ → Space → Space) {u : XX} {v : VelField} {G : GradField}
    {H : SecondField} {g : ℝ → Space → Space} (hread : IsReadingOf u v G H)
    (hpert : IsPerturbation d.symmetries (d.period p) v G H g)
    (hpair : ∀ φ, IsSpaceTimeTestField φ → ∫ z : ℝ × Space, inner ℝ (F z.1 z.2) (φ z.1 z.2) =
      inner ℝ (f + convection d p u + actuatorH d κ) (testInHH φ))
    (hg : ∀ φ, IsSpaceTimeTestField φ →
      ∫ z : ℝ × Space, (inner ℝ (g z.1 z.2) (φ z.1 z.2)
        + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) = inner ℝ f (testInHH φ))
    (hconv : ∀ φ, IsSpaceTimeTestField φ →
      ∫ z : ℝ × Space, inner ℝ (G z.1 z.2 (d.profile p z.1 z.2)
        + fderiv ℝ (d.profile p z.1) z.2 (v z.1 z.2)) (φ z.1 z.2) =
        inner ℝ (convection d p u) (testInHH φ))
    (hact : ∀ φ, IsSpaceTimeTestField φ → inner ℝ (actuatorH d κ) (testInHH φ) =
      ∫ z : ℝ × Space, inner ℝ (∑ i, κ i • d.actuator i z.1 z.2) (φ z.1 z.2)) :
    IsRightSide (d.profile p) d.actuator κ v G g F := by
  intro φ hφ
  have hA : Integrable (fun z : ℝ × Space => inner ℝ (g z.1 z.2) (φ z.1 z.2)
      + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) volume :=
    (integrable_inner_of_periodic hpert.measurable_derivative hpert.periodic_derivative
      hpert.derivative_finite (continuous_test hφ) hφ.2.1).add
      (integrable_matNorm hpert.measurable_gradient hpert.periodic_gradient hpert.gradient_finite hφ)
  have hB := integrable_convection hd p hread hpert.gradient_finite hφ
  have hC := actuator_integrable hd κ hφ
  have hAB : Integrable (fun z : ℝ × Space => (inner ℝ (g z.1 z.2) (φ z.1 z.2)
      + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) + inner ℝ (G z.1 z.2 (d.profile p z.1 z.2)
      + fderiv ℝ (d.profile p z.1) z.2 (v z.1 z.2)) (φ z.1 z.2)) volume := hA.add hB
  have e3 : ∫ z : ℝ × Space, (inner ℝ (g z.1 z.2 + G z.1 z.2 (d.profile p z.1 z.2)
        + fderiv ℝ (d.profile p z.1) z.2 (v z.1 z.2) + ∑ i, κ i • d.actuator i z.1 z.2) (φ z.1 z.2)
        + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) =
      ∫ z : ℝ × Space, ((inner ℝ (g z.1 z.2) (φ z.1 z.2)
        + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) + inner ℝ (G z.1 z.2 (d.profile p z.1 z.2)
        + fderiv ℝ (d.profile p z.1) z.2 (v z.1 z.2)) (φ z.1 z.2)
        + inner ℝ (∑ i, κ i • d.actuator i z.1 z.2) (φ z.1 z.2)) :=
    integral_congr_ae (Eventually.of_forall fun z => (integrand_eq _ _ _ _ _ _).symm)
  have e4 := integral_add hAB hC
  have e5 := integral_add hA hB
  have e1 := hpair φ hφ
  simp only [inner_add_left] at e1
  have e6 := hg φ hφ
  have e7 := hconv φ hφ
  have e8 := hact φ hφ
  show _ = _
  linarith

theorem size_bound_of {k : ℕ} (w : Space → ℝ) (u : XX) (κ : Fin k → ℝ) (W A c : ℝ)
    (x y : Fin k → ℝ) (hE : W = energyW w u) (hxy : x = y)
    (hc : Real.sqrt (W + ∑ i, κ i ^ 2) ≤ A + c * vecNorm x) : sizeZ w u κ ≤ A + c * vecNorm y := by
  subst hE
  subst hxy
  exact hc

end Internal.CoerciveBordered

open Internal.CoerciveBordered

theorem coerciveBorderedHolds_of (h1 : ReadingExistsHolds) (h2 : ReadingEnergyHolds)
    (h3 : FreePerturbationHolds) (h4 : ConvectionHolds) (h5 : DataHolds) (_h6 : TestPairingHolds) :
    CoerciveBorderedHolds := by
  intro k d hd p hp f hf κ F hF hpair
  have h1' := h1 (freeInv (d.period p) f)
  obtain ⟨v, hv⟩ := h1'
  obtain ⟨G, hG⟩ := hv
  obtain ⟨H, hH⟩ := hG
  have hread := hH.1
  have h3' := h3 d.symmetries (d.period p) (hd.period_pos p hp) f hf v G H hread
  obtain ⟨g, hg0⟩ := h3'
  have hpert := hg0.1
  have hg := hg0.2
  have hadm : IsAdmissibleWeight d.weightFn d.weight :=
    ⟨hd.weight_pos, hd.weightFn_measurable, hd.weightFn_lower, d.weightMax, hd.weightFn_upper⟩
  have hE := (h2 d.weightFn d.weight hadm _ v G H hread).1
  have hconv := (h4 d hd p hp).2.2
  have hact := (h5 d hd p hp).2.2.1
  have hpin := (h5 d hd p hp).2.2.2.2.2
  have hpair' : ∀ φ, IsSpaceTimeTestField φ → ∫ z : ℝ × Space, inner ℝ (F z.1 z.2) (φ z.1 z.2) =
      inner ℝ (f + convection d p (freeInv (d.period p) f) + actuatorH d κ) (testInHH φ) := by
    intro φ hφ
    exact (hpair φ hφ).trans (congrArg (fun x : HH => inner ℝ x (testInHH φ)) (bordered_fst d p f κ))
  have hRS := isRightSide_of hd p f κ F hread hpert hpair' hg (fun φ hφ => hconv _ v G H hread φ hφ)
    (fun φ hφ => hact κ φ hφ)
  have hc := hd.coercive p hp v G H g hpert κ F hF.1 hF.2.1 hF.2.2 hRS
  have hpv : (fun i => pinValue (d.pin i) G) = pinMap d (freeInv (d.period p) f) :=
    funext fun i => (hpin _ v G H hread i).symm
  exact size_bound_of _ _ κ _ _ _ _ _ hE hpv hc

end Breakdown.Cert

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- Let `g : ℝ → ℝ³ → ℝ³` have period one in time (`IsTimePeriodic g`), with `(σ, y) ↦ g σ y` almost
everywhere strongly measurable and `periodLIntegral (fun σ y => ‖g σ y‖ ^ 2) < ⊤`. Then
`(σ, y) ↦ g σ y` is locally integrable on `ℝ × ℝ³`. Near each point, `‖g‖ ≤ 1 + ‖g‖ ^ 2` is
integrated over a bounded set that lies in one period. -/
theorem locallyIntegrable_of_periodic {g : ℝ → Breakdown.Space → Breakdown.Space}
    (hm : AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => g z.1 z.2) volume) (hp : IsTimePeriodic g)
    (hf : periodLIntegral (fun σ y => ‖g σ y‖ ^ 2) < ⊤) :
    LocallyIntegrable (fun z : ℝ × Breakdown.Space => g z.1 z.2) volume := by
  intro x
  set I : Set ℝ := Set.Ioc (x.1 - 1 / 2) (x.1 - 1 / 2 + 1) with hI
  set S : Set (ℝ × Breakdown.Space) := Set.Ioo (x.1 - 1 / 2) (x.1 - 1 / 2 + 1) ×ˢ Metric.ball x.2 1 with hS
  refine ⟨S, prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) (Metric.ball_mem_nhds _ one_pos), ?_⟩
  refine ⟨hm.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hper : Function.Periodic (fun σ => ∫⁻ y, ENNReal.ofReal (‖g σ y‖ ^ 2)) 1 := fun σ => by
    simp only [hp σ]
  have hΦ : ∫⁻ σ in I, ∫⁻ y, ENNReal.ofReal (‖g σ y‖ ^ 2) < ⊤ := by
    rw [hI, lintegral_Ioc_periodic _ hper]
    exact hf
  have hm2 : AEMeasurable (fun z : ℝ × Breakdown.Space => ENNReal.ofReal (‖g z.1 z.2‖ ^ 2)) volume :=
    (hm.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hSf : volume S < ⊤ :=
    ((Metric.isBounded_Ioo _ _).prod Metric.isBounded_ball).measure_lt_top
  calc ∫⁻ z in S, ‖g z.1 z.2‖ₑ ≤ ∫⁻ z in S, (1 + ENNReal.ofReal (‖g z.1 z.2‖ ^ 2)) := by
        refine lintegral_mono fun z => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (g z.1 z.2)])
    _ = volume S + ∫⁻ z in S, ENNReal.ofReal (‖g z.1 z.2‖ ^ 2) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    _ ≤ volume S + ∫⁻ z in I ×ˢ (Set.univ : Set Breakdown.Space), ENNReal.ofReal (‖g z.1 z.2‖ ^ 2) := by
        exact add_le_add le_rfl (lintegral_mono_set (Set.prod_mono Set.Ioo_subset_Ioc_self (Set.subset_univ _)))
    _ = volume S + ∫⁻ σ in I, ∫⁻ y, ENNReal.ofReal (‖g σ y‖ ^ 2) := by
        rw [Measure.volume_eq_prod, setLIntegral_prod (fun z : ℝ × Breakdown.Space => ENNReal.ofReal (‖g z.1 z.2‖ ^ 2))
          hm2.restrict, Measure.restrict_univ]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hSf, hΦ⟩

open MeasureTheory Filter in
open scoped ContDiff ENNReal Topology in
/-- If `IsPerturbation Γ P v G H g` holds and `φ` is smooth with compact support on `ℝ × ℝ³`
(`IsSpaceTimeTestVector φ`), then `(σ, y) ↦ inner ℝ (g σ y) (φ σ y)` is integrable on `ℝ × ℝ³`.
The field `g` is locally integrable, since it has period one in time and is square integrable
over a period. -/
theorem integrable_derivative_test {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) {φ : ℝ → Space → Space}
    (hφ : IsSpaceTimeTestVector φ) :
    Integrable (fun z : ℝ × Space => inner ℝ (g z.1 z.2) (φ z.1 z.2)) volume :=
  integrable_inner_of_periodic hv.measurable_derivative hv.periodic_derivative
    hv.derivative_finite (ψ := fun z : ℝ × Space => φ z.1 z.2) hφ.1.continuous hφ.2

end Breakdown

namespace Breakdown.Cert

open MeasureTheory Filter in
open scoped ContDiff ENNReal Topology in
/-- Let `W` and `(σ, y) ↦ fderiv ℝ (W σ) y` be jointly continuous, and assume `IsReadingOf u v G H`,
`periodLIntegral (fun σ y => matSq (G σ y)) < ⊤` and `IsSpaceTimeTestField φ`. Then
`(σ, y) ↦ inner ℝ (G σ y (W σ y) + fderiv ℝ (W σ) y (v σ y)) (φ σ y)` is integrable on `ℝ × ℝ³`.
Each term is at most a locally integrable function times a continuous one of compact support. -/
theorem integrable_transport {W : ℝ → Breakdown.Space → Breakdown.Space}
    (hW : Continuous (fun z : ℝ × Breakdown.Space => W z.1 z.2))
    (hDW : Continuous (fun z : ℝ × Breakdown.Space => fderiv ℝ (W z.1) z.2))
    {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hread : IsReadingOf u v G H) (hGf : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤)
    {φ : ℝ → Breakdown.Space → Breakdown.Space} (hφ : IsSpaceTimeTestField φ) :
    Integrable (fun z : ℝ × Breakdown.Space => inner ℝ (G z.1 z.2 (W z.1 z.2)
      + fderiv ℝ (W z.1) z.2 (v z.1 z.2)) (φ z.1 z.2)) volume := by
  have hφc := continuous_test hφ
  have hGm := hread.measurable_gradient
  have hvm := hread.measurable_velocity
  simp_rw [inner_add_left]
  refine Integrable.add ?_ ?_
  · have hmeas : AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => G z.1 z.2 (W z.1 z.2)) volume :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ hGm hW.aestronglyMeasurable
    refine integrable_of_le (c := fun z => ‖W z.1 z.2‖ * ‖φ z.1 z.2‖)
      (hmeas.inner hφc.aestronglyMeasurable)
      (locallyIntegrable_finsetSum Finset.univ fun j _ =>
        Internal.CoerciveBordered.column_locallyIntegrable hGm hread.periodic_gradient hGf j)
      (hW.norm.mul hφc.norm) (hφ.2.1.norm.mul_left) fun z => ?_
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := norm_apply_le_sum (G z.1 z.2) (W z.1 z.2)
    calc ‖G z.1 z.2 (W z.1 z.2)‖ * ‖φ z.1 z.2‖
        ≤ (‖W z.1 z.2‖ * ∑ j : Fin 3, ‖G z.1 z.2 (unitVector j)‖) * ‖φ z.1 z.2‖ := by
          gcongr
      _ = _ := by ring
  · have hmeas : AEStronglyMeasurable
        (fun z : ℝ × Breakdown.Space => fderiv ℝ (W z.1) z.2 (v z.1 z.2)) volume :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ hDW.aestronglyMeasurable hvm
    refine integrable_of_le (c := fun z => ‖fderiv ℝ (W z.1) z.2‖ * ‖φ z.1 z.2‖)
      (hmeas.inner hφc.aestronglyMeasurable)
      (Internal.CoerciveBordered.locallyIntegrable_norm_velocity hread) (hDW.norm.mul hφc.norm) (hφ.2.1.norm.mul_left)
      fun z => ?_
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖fderiv ℝ (W z.1) z.2 (v z.1 z.2)‖ * ‖φ z.1 z.2‖
        ≤ (‖fderiv ℝ (W z.1) z.2‖ * ‖v z.1 z.2‖) * ‖φ z.1 z.2‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ = _ := by ring

end Breakdown.Cert

namespace Breakdown

open MeasureTheory in
open scoped ENNReal in
/-- Let `A : ℝ → ℝ³ → (ℝ³ →L[ℝ] ℝ³)` be periodic in time, with `(σ, y) ↦ A σ y` almost everywhere
strongly measurable and `periodLIntegral (fun σ y => matSq (A σ y)) < ⊤`. Then `(σ, y) ↦ A σ y` is
locally integrable on `ℝ × ℝ³`. -/
theorem locallyIntegrable_of_matSq {A : ℝ → Breakdown.Space → (Breakdown.Space →L[ℝ] Breakdown.Space)}
    (hm : AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => A z.1 z.2) volume) (hp : IsTimePeriodic A)
    (hf : periodLIntegral (fun σ y => matSq (A σ y)) < ⊤) :
    LocallyIntegrable (fun z : ℝ × Breakdown.Space => A z.1 z.2) volume := by
  have hcol : ∀ i, LocallyIntegrable (fun z : ℝ × Breakdown.Space => ‖A z.1 z.2 (unitVector i)‖) volume :=
    fun i => Cert.Internal.CoerciveBordered.column_locallyIntegrable hm hp hf i
  have hs := locallyIntegrable_finsetSum Finset.univ fun i _ => hcol i
  refine hs.mono hm (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
  exact opNorm_le_sum _

end Breakdown
