/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedNodes
public import NavierStokes.Unforced.Cert.TestPairing
public import PDE.Analysis.Complex.Definitions

/-!
# The defect and the pin targets of an extended certificate depend continuously on the parameter

To choose a parameter at which the extra forces cancel, the right side of the fixed point problem
must depend continuously on the parameter. `Breakdown.Cert.extendedDataContinuityHolds_of` shows, if
`ExtendedDataHolds` holds, that for an extended certificate the gap
`ExtendedCertificateData.targetGap` and every pairing `q ↦ ⟨defectH q, testInHH φ⟩` are continuous
on the parameter set. The defect is continuous only in this weak sense, against each divergence-free
test field `φ`, because nothing is known about its weak second derivative in the parameter.
`NavierStokes.Unforced.Cert.ExtendedMain` uses it.

## Motivation

After the fixed point is found for each parameter, a parameter is chosen at which the extra
forces cancel. This needs the right side of the fixed point problem to depend continuously
on the parameter. This module proves it for the two parts of the right side, the defect and
the gap between the pin targets and the pin values of the profile. It serves the fixed point
argument that leads from an extended certificate to a weak profile (question `unforced`); the
chains certificate and cell reach it.

## The idea

The defect contains the weak second derivative of the profile, about which nothing is known
in the parameter. Against a divergence-free test field `φ` the term with the second
derivative is integrated by parts at each time and becomes the pairing of `∇W` with `∇φ`.
The field in the place of the pressure gradient is orthogonal to `φ`. So the pairing of the
defect with `φ` is the integral of the first order part against `φ`, plus the gradient
pairing, plus the multipliers times the pairings of the actuators with `φ`. Each integrand is
continuous in the parameter and the point and vanishes outside the compact support of `φ`,
and the period and the multipliers are continuous in the parameter. The pin value of the
profile is continuous by dominated convergence, with the decay `|∇W| ≤ D/(1 + |y|)²` and the
square integrable pin.

## Main results

* **all** `Breakdown.Cert.extendedDataContinuityHolds_of`: from `ExtendedDataHolds`, the
  proposition `ExtendedDataContinuityHolds`: for every extended certificate the gap
  `d.targetGap` is continuous on `d.params`, and for every divergence-free test field `φ` on
  space-time the map `q ↦ ⟨defectH q, testInHH φ⟩` is continuous on `d.params`.
* **all** `Breakdown.Cert.Internal.ExtendedDataContinuity.continuousOn_defect`: the second
  statement.
* **all** `Breakdown.Cert.Internal.ExtendedDataContinuity.defect_pairing_eq`: the formula for
  the integral of the defect against `φ` described above.
* **all** `Breakdown.Cert.Internal.ExtendedDataContinuity.secondOrder_integral`: the integral
  of the trace of the weak second derivative against `φ` is minus the integral of the
  gradient pairing.
* **all** `Breakdown.Cert.Internal.ExtendedDataContinuity.continuousOn_pinValue`: for a
  measurable field `χ` of matrices that is square integrable over a period, the pin value of
  the gradient of the profile against `χ` is continuous on `d.params`.
* **definition** `Breakdown.Cert.Internal.ExtendedDataContinuity.firstOrderPart`: the terms
  of the defect without second derivative, actuators and pressure:
  `(1/P) ∂_σ W + W/2 + (y·∇)W/2 + (W·∇)W`.
* **definition** `Breakdown.Cert.Internal.ExtendedDataContinuity.gradientPairing`: the sum
  over the coordinates of `∂ⱼW · ∂ⱼφ`.
* **all** `Breakdown.Cert.Internal.ExtendedDataContinuity.continuousOn_gradientPairing_integral`:
  the integral of the gradient pairing is continuous on `d.params`.

And 21 further lemmas.

## Relations

The module follows `NavierStokes.Unforced.Cert.DataContinuity` and uses the pairing with test
fields of `NavierStokes.Unforced.Cert.TestPairing`. The proposition
`Breakdown.Cert.ExtendedDataContinuityHolds` is stated in
`NavierStokes.Unforced.Cert.ExtendedNodes`. The theorem is a node of
`Breakdown.extended_certificate_orbit_proved`, where it enters the limit of held solutions
along a sequence of parameters.

## What stays open

Continuity of the defect is shown only in the weak sense, against each test field. The
continuity of the period, of the multipliers and of the targets in the parameter is part of
the hypothesis `Breakdown.IsExtendedCertificate`.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Set Filter

noncomputable section

namespace Breakdown.Cert

namespace Internal.ExtendedDataContinuity

theorem testField_isCompact {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    IsCompact (tsupport (fun w : ℝ × Space => φ w.1 w.2)) :=
  hφ.2.1

theorem testField_partial {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) (z : ℝ × Space)
    (e : Space) :
    fderiv ℝ (φ z.1) z.2 e = fderiv ℝ (fun w : ℝ × Space => φ w.1 w.2) z (0, e) :=
  partial_apply (F := fun w : ℝ × Space => φ w.1 w.2) (s := z.1) (y := z.2)
    ((hφ.1.differentiable (by simp)) _) e

variable {k : ℕ} {d : ExtendedCertificateData k}

/-- The terms of the defect of an extended certificate without second derivative, actuators and
pressure: `(1/P) ∂_σ W + W/2 + (y·∇)W/2 + (W·∇)W`. Here `W = d.profile q` and `P = d.period q`. -/
def firstOrderPart (d : ExtendedCertificateData k) (q : Fin k → ℝ) (z : ℝ × Space) : Space :=
  (1 / d.period q) • deriv (fun s => d.profile q s z.2) z.1 + (1 / 2 : ℝ) • d.profile q z.1 z.2
    + (1 / 2 : ℝ) • fderiv ℝ (d.profile q z.1) z.2 z.2 + advectionAt (d.profile q z.1) z.2

/-- The sum over the coordinates `j` of `∂ⱼW · ∂ⱼφ` at a point `z = (σ, y)`, for the profile
`W = d.profile q` and a field `φ`. -/
def gradientPairing (d : ExtendedCertificateData k) (φ : ℝ → Space → Space) (q : Fin k → ℝ)
    (z : ℝ × Space) : ℝ :=
  ∑ j : Fin 3, inner ℝ (fderiv ℝ (d.profile q z.1) z.2 (unitVector j))
    (fderiv ℝ (φ z.1) z.2 (unitVector j))

theorem continuous_profile_fderiv (hd : IsExtendedCertificate d) :
    Continuous (fun x : (Fin k → ℝ) × ℝ × Space => fderiv ℝ (d.profile x.1 x.2.1) x.2.2) :=
  (ContDiff.fderiv (n := 0)
    (f := fun (x : (Fin k → ℝ) × ℝ × Space) (y : Space) => d.profile x.1 x.2.1 y)
    (g := fun x => x.2.2)
    (hd.profile_smooth.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd)))
    contDiff_snd.snd (by rw [zero_add])).continuous

theorem continuous_profile_timeDeriv (hd : IsExtendedCertificate d) :
    Continuous (fun x : (Fin k → ℝ) × ℝ × Space =>
      deriv (fun s => d.profile x.1 s x.2.2) x.2.1) :=
  (ContDiff.fderiv (n := 0)
    (f := fun (x : (Fin k → ℝ) × ℝ × Space) (s : ℝ) => d.profile x.1 s x.2.2)
    (g := fun x => x.2.1)
    (hd.profile_smooth.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd.snd)))
    contDiff_snd.fst (by rw [zero_add])).continuous.clm_apply continuous_const

theorem continuousOn_firstOrderPart (hd : IsExtendedCertificate d) :
    ContinuousOn (fun x : (Fin k → ℝ) × (ℝ × Space) => firstOrderPart d x.1 x.2)
      (d.params ×ˢ univ) := by
  have hA2 : Continuous (fun x : (Fin k → ℝ) × ℝ × Space => d.profile x.1 x.2.1 x.2.2) :=
    hd.profile_smooth.continuous
  have hA3 := continuous_profile_fderiv hd
  have hT := continuous_profile_timeDeriv hd
  have hPinv : ContinuousOn (fun x : (Fin k → ℝ) × ℝ × Space => 1 / d.period x.1)
      (d.params ×ˢ univ) :=
    continuousOn_const.div (hd.period_continuous.comp continuousOn_fst fun x hx => hx.1)
      fun x hx => (hd.period_pos _ hx.1).ne'
  have c1 : ContinuousOn (fun x : (Fin k → ℝ) × ℝ × Space =>
      (1 / d.period x.1) • deriv (fun s => d.profile x.1 s x.2.2) x.2.1) (d.params ×ˢ univ) :=
    hPinv.smul hT.continuousOn
  have c2 : Continuous (fun x : (Fin k → ℝ) × ℝ × Space =>
      (1 / 2 : ℝ) • d.profile x.1 x.2.1 x.2.2) := hA2.const_smul (1 / 2 : ℝ)
  have c3 : Continuous (fun x : (Fin k → ℝ) × ℝ × Space =>
      (1 / 2 : ℝ) • fderiv ℝ (d.profile x.1 x.2.1) x.2.2 x.2.2) :=
    (hA3.clm_apply continuous_snd.snd).const_smul (1 / 2 : ℝ)
  have c5 : Continuous (fun x : (Fin k → ℝ) × ℝ × Space =>
      advectionAt (d.profile x.1 x.2.1) x.2.2) := hA3.clm_apply hA2
  unfold firstOrderPart
  exact ((c1.add c2.continuousOn).add c3.continuousOn).add c5.continuousOn

theorem continuous_gradientPairing (hd : IsExtendedCertificate d) {φ : ℝ → Space → Space}
    (hφ : IsSpaceTimeTestField φ) :
    Continuous (fun x : (Fin k → ℝ) × (ℝ × Space) => gradientPairing d φ x.1 x.2) := by
  have hΦ'c : Continuous (fderiv ℝ (fun w : ℝ × Space => φ w.1 w.2)) :=
    hφ.1.continuous_fderiv (by simp)
  have hA3 := continuous_profile_fderiv hd
  have hc : Continuous (fun x : (Fin k → ℝ) × (ℝ × Space) =>
      ∑ j : Fin 3, inner ℝ (fderiv ℝ (d.profile x.1 x.2.1) x.2.2 (unitVector j))
        (fderiv ℝ (fun w : ℝ × Space => φ w.1 w.2) x.2 (0, unitVector j))) :=
    continuous_finsetSum _ fun j _ => (hA3.clm_apply continuous_const).inner
      ((hΦ'c.comp continuous_snd).clm_apply continuous_const)
  refine hc.congr fun x => ?_
  unfold gradientPairing
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [testField_partial hφ x.2 (unitVector j)]

theorem gradientPairing_eq_zero {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ)
    (q : Fin k → ℝ) {z : ℝ × Space} (hz : z ∉ tsupport (fun w : ℝ × Space => φ w.1 w.2)) :
    gradientPairing d φ q z = 0 := by
  have h0 : fderiv ℝ (fun w : ℝ × Space => φ w.1 w.2) z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h)
  unfold gradientPairing
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [testField_partial hφ z (unitVector j), h0]
  simp

theorem integrable_gradientPairing (hd : IsExtendedCertificate d) {φ : ℝ → Space → Space}
    (hφ : IsSpaceTimeTestField φ) (q : Fin k → ℝ) : Integrable (gradientPairing d φ q) := by
  have hc : Continuous (fun z : ℝ × Space => gradientPairing d φ q z) :=
    (continuous_gradientPairing hd hφ).comp (f := fun z : ℝ × Space => (q, z))
      (continuous_const.prodMk continuous_id)
  have hs : HasCompactSupport (fun z : ℝ × Space => gradientPairing d φ q z) :=
    HasCompactSupport.intro (testField_isCompact hφ) fun _ hz => gradientPairing_eq_zero hφ q hz
  exact hc.integrable_of_hasCompactSupport hs

/-- The integral of `gradientPairing d φ q` over space-time is continuous in `q` on `d.params`. Here
`d` is an extended certificate and `φ` a divergence-free test field on space-time. -/
theorem continuousOn_gradientPairing_integral (hd : IsExtendedCertificate d)
    {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    ContinuousOn (fun q => ∫ z, gradientPairing d φ q z) d.params :=
  continuousOn_integral_of_compact_support (k := tsupport (fun w : ℝ × Space => φ w.1 w.2))
    hφ.2.1 (continuous_gradientPairing hd hφ).continuousOn
    fun q _ _ hz => gradientPairing_eq_zero hφ q hz

theorem integrable_secondOrder_pairing (hd : IsExtendedCertificate d) {q : Fin k → ℝ}
    (hq : q ∈ d.params) {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    Integrable (fun z : ℝ × Space =>
      inner ℝ (secondDerivTrace (d.profileSecondDeriv q z.1 z.2)) (φ z.1 z.2)) := by
  have hΦc : Continuous (fun z : ℝ × Space => φ z.1 z.2) := hφ.1.continuous
  have hm : AEStronglyMeasurable (fun z : ℝ × Space =>
      inner ℝ (secondDerivTrace (d.profileSecondDeriv q z.1 z.2)) (φ z.1 z.2)) volume :=
    (secondDerivTrace_continuous.comp_aestronglyMeasurable
      (hd.profileSecondDeriv_measurable q hq)).inner hΦc.aestronglyMeasurable
  have hb : Integrable (fun z : ℝ × Space => 3 * d.decay * ‖φ z.1 z.2‖) :=
    (hΦc.norm.const_mul _).integrable_of_hasCompactSupport hφ.2.1.norm.mul_left
  refine hb.mono' hm (ae_of_all _ fun z => ?_)
  have h1 := (hd.profile_decay q hq z.1 z.2).2.2
  have hy : 1 ≤ (1 + ‖z.2‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg z.2])
  have hpos : 0 < (1 + ‖z.2‖) ^ 3 := by positivity
  have hdec0 : 0 ≤ d.decay := by
    have := mul_nonneg ((norm_nonneg _).trans h1) hpos.le
    rwa [div_mul_cancel₀ _ hpos.ne'] at this
  have h2 : ‖d.profileSecondDeriv q z.1 z.2‖ ≤ d.decay := h1.trans (div_le_self hdec0 hy)
  rw [Real.norm_eq_abs]
  calc |inner ℝ (secondDerivTrace (d.profileSecondDeriv q z.1 z.2)) (φ z.1 z.2)|
      ≤ ‖secondDerivTrace (d.profileSecondDeriv q z.1 z.2)‖ * ‖φ z.1 z.2‖ := abs_real_inner_le_norm _ _
    _ ≤ 3 * d.decay * ‖φ z.1 z.2‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (norm_trace_le _).trans (by linarith)

theorem slice_identity (hd : IsExtendedCertificate d) {q : Fin k → ℝ} (hq : q ∈ d.params)
    {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) (σ : ℝ) :
    ∫ y, inner ℝ (secondDerivTrace (d.profileSecondDeriv q σ y)) (φ σ y) =
      -∫ y, gradientPairing d φ q (σ, y) := by
  obtain ⟨R, -, hR⟩ := Internal.TestPairing.exists_bound hφ.2.1
  have hsm : ContDiff ℝ ∞ (φ σ) := contDiff_slice hφ.1 σ
  have hsc : HasCompactSupport (φ σ) := Internal.TestPairing.slice_hasCompactSupport hR σ
  set ψ : Fin 3 → Space → ℝ := fun m y => φ σ y m with hψ
  have e1 : ∀ m, ψ m = (EuclideanSpace.proj (𝕜 := ℝ) m) ∘ φ σ := fun m => by
    funext y
    simp [hψ]
  have hψs : ∀ m, ContDiff ℝ ∞ (ψ m) := fun m => by
    rw [e1 m]
    exact (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff.comp hsm
  have hψc : ∀ m, HasCompactSupport (ψ m) := fun m => by
    rw [e1 m]
    exact hsc.comp_left (g := EuclideanSpace.proj (𝕜 := ℝ) m) (by simp)
  have hψd : ∀ m y e, fderiv ℝ (ψ m) y e = (fderiv ℝ (φ σ) y e) m := by
    intro m y e
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp y
      ((hsm.differentiable (by simp)) y).hasFDerivAt).fderiv
    rw [e1 m, h]
    simp
  have hW : Continuous (fun y => fderiv ℝ (d.profile q σ) y) :=
    (continuous_profile_fderiv hd).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have key : ∀ j m : Fin 3,
      Integrable (fun y => ψ m y * (d.profileSecondDeriv q σ y (unitVector j) (unitVector j)) m) ∧
      Integrable (fun y => fderiv ℝ (ψ m) y (unitVector j)
        * (fderiv ℝ (d.profile q σ) y (unitVector j)) m) ∧
      ∫ y, ψ m y * (d.profileSecondDeriv q σ y (unitVector j) (unitVector j)) m =
        -∫ y, fderiv ℝ (ψ m) y (unitVector j) * (fderiv ℝ (d.profile q σ) y (unitVector j)) m := by
    intro j m
    have hw := hd.profileSecondDeriv_weak q hq σ j
    have hloc : LocallyIntegrable
        (fun y => (d.profileSecondDeriv q σ y).flip (unitVector j) (unitVector j)) volume :=
      locallyIntegrableOn_univ.1 ((ContinuousLinearMap.apply ℝ Space (unitVector j)).locallyIntegrableOn_comp
        (f := fun y => (d.profileSecondDeriv q σ y).flip (unitVector j))
        (locallyIntegrableOn_univ.2 hw.2.1))
    have i1 : Integrable (fun y =>
        ψ m y • (d.profileSecondDeriv q σ y).flip (unitVector j) (unitVector j)) :=
      hloc.integrable_smul_left_of_hasCompactSupport (hψs m).continuous (hψc m)
    have hfc : Continuous (fun y => fderiv ℝ (ψ m) y (unitVector j)) :=
      ((hψs m).continuous_fderiv (by simp)).clm_apply continuous_const
    have i2 : Integrable (fun y =>
        fderiv ℝ (ψ m) y (unitVector j) • fderiv ℝ (d.profile q σ) y (unitVector j)) :=
      (hfc.smul (hW.clm_apply continuous_const)).integrable_of_hasCompactSupport
        ((hψc m).fderiv_apply (𝕜 := ℝ) (unitVector j)).smul_right
    have hid := hw.2.2 (ψ m) ⟨hψs m, hψc m⟩ j
    have h3 := congrArg (EuclideanSpace.proj (𝕜 := ℝ) m) hid
    rw [map_neg, ← (EuclideanSpace.proj (𝕜 := ℝ) m).integral_comp_comm i1,
      ← (EuclideanSpace.proj (𝕜 := ℝ) m).integral_comp_comm i2] at h3
    have j1 := (EuclideanSpace.proj (𝕜 := ℝ) m).integrable_comp i1
    have j2 := (EuclideanSpace.proj (𝕜 := ℝ) m).integrable_comp i2
    simp only [ContinuousLinearMap.flip_apply, PiLp.proj_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul] at h3 j1 j2
    exact ⟨j1, j2, h3⟩
  have eL : (fun y => inner ℝ (secondDerivTrace (d.profileSecondDeriv q σ y)) (φ σ y)) =
      fun y => ∑ j : Fin 3, ∑ m : Fin 3,
        ψ m y * (d.profileSecondDeriv q σ y (unitVector j) (unitVector j)) m := by
    funext y
    simp only [secondDerivTrace, sum_inner, inner_eq_sum, hψ]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => mul_comm _ _
  have eR : (fun y => gradientPairing d φ q (σ, y)) =
      fun y => ∑ j : Fin 3, ∑ m : Fin 3,
        fderiv ℝ (ψ m) y (unitVector j) * (fderiv ℝ (d.profile q σ) y (unitVector j)) m := by
    funext y
    simp only [gradientPairing, inner_eq_sum, hψd]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [eL, eR, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun m _ => (key j m).1,
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun m _ => (key j m).2.1,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun m _ => (key j m).1, integral_finsetSum _ fun m _ => (key j m).2.1,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => (key j m).2.2

/-- The integral of the trace of the weak second derivative of the profile against a test field `φ`
is minus the integral of `gradientPairing d φ q`. Here `d` is an extended certificate,
`q ∈ d.params`, `φ` is a divergence-free test field on space-time, and the second derivative is
`d.profileSecondDeriv q`. -/
theorem secondOrder_integral (hd : IsExtendedCertificate d) {q : Fin k → ℝ} (hq : q ∈ d.params)
    {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    ∫ z : ℝ × Space, inner ℝ (secondDerivTrace (d.profileSecondDeriv q z.1 z.2)) (φ z.1 z.2) =
      -∫ z, gradientPairing d φ q z := by
  rw [Measure.volume_eq_prod, integral_prod _ (integrable_secondOrder_pairing hd hq hφ),
    integral_prod _ (integrable_gradientPairing hd hφ q), ← integral_neg]
  congr 1
  funext σ
  exact slice_identity hd hq hφ σ

theorem integrable_firstOrder_pairing (hd : IsExtendedCertificate d) {q : Fin k → ℝ}
    (hq : q ∈ d.params) {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    Integrable (fun z : ℝ × Space => inner ℝ (firstOrderPart d q z) (φ z.1 z.2)) := by
  have hc : Continuous (fun z : ℝ × Space => firstOrderPart d q z) :=
    (continuousOn_firstOrderPart hd).comp_continuous (f := fun z : ℝ × Space => (q, z))
      (continuous_const.prodMk continuous_id) fun z => ⟨hq, mem_univ _⟩
  refine (hc.inner hφ.1.continuous).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (testField_isCompact hφ) fun z hz => ?_
  have h0 := image_eq_zero_of_notMem_tsupport hz
  rw [h0, inner_zero_right]

theorem defect_inner_eq (d : ExtendedCertificateData k) (q : Fin k → ℝ) (φ : ℝ → Space → Space)
    (z : ℝ × Space) :
    inner ℝ (d.defect q z.1 z.2) (φ z.1 z.2) =
      inner ℝ (firstOrderPart d q z) (φ z.1 z.2)
        - inner ℝ (secondDerivTrace (d.profileSecondDeriv q z.1 z.2)) (φ z.1 z.2)
        + ∑ i, d.multiplier q i * inner ℝ (d.actuator i z.1 z.2) (φ z.1 z.2)
        + inner ℝ (d.pressureGrad q z.1 z.2) (φ z.1 z.2) := by
  have e : d.defect q z.1 z.2 = firstOrderPart d q z - secondDerivTrace (d.profileSecondDeriv q z.1 z.2)
      + ∑ i, d.multiplier q i • d.actuator i z.1 z.2 + d.pressureGrad q z.1 z.2 := by
    simp only [ExtendedCertificateData.defect, weakDefectField, firstOrderPart]
    abel
  rw [e, inner_add_left, inner_add_left, inner_sub_left, sum_inner]
  simp only [real_inner_smul_left]

/-- If `ExtendedDataHolds` holds, the integral of the defect `d.defect q` of an extended certificate
against a test field `φ` is a sum of three parts. They are the integral of `firstOrderPart d q`
against `φ`, the integral of `gradientPairing d φ q`, and the sum over `i` of `d.multiplier q i`
times the integral of `d.actuator i` against `φ`. Here `q ∈ d.params` and `φ` is a divergence-free
test field on space-time. -/
theorem defect_pairing_eq (h : ExtendedDataHolds) (hd : IsExtendedCertificate d)
    {q : Fin k → ℝ} (hq : q ∈ d.params) {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    ∫ z : ℝ × Space, inner ℝ (d.defect q z.1 z.2) (φ z.1 z.2) =
      (∫ z, inner ℝ (firstOrderPart d q z) (φ z.1 z.2)) + (∫ z, gradientPairing d φ q z)
        + ∑ i, d.multiplier q i * ∫ z : ℝ × Space, inner ℝ (d.actuator i z.1 z.2) (φ z.1 z.2) := by
  obtain ⟨R, -, hR⟩ := Internal.TestPairing.exists_bound hφ.2.1
  have I0 : Integrable (fun z : ℝ × Space => inner ℝ (d.defect q z.1 z.2) (φ z.1 z.2)) :=
    Internal.TestPairing.integrable_pairing (h d hd q hq).1 hφ.1 hφ.2.1 hR
  have I1 := integrable_firstOrder_pairing hd hq hφ
  have I2 := integrable_secondOrder_pairing hd hq hφ
  have I3 : ∀ i, Integrable (fun z : ℝ × Space => inner ℝ (d.actuator i z.1 z.2) (φ z.1 z.2)) :=
    fun i => Internal.TestPairing.integrable_pairing (actuator_periodicField hd i) hφ.1 hφ.2.1 hR
  have I3' : Integrable (fun z : ℝ × Space =>
      ∑ i, d.multiplier q i * inner ℝ (d.actuator i z.1 z.2) (φ z.1 z.2)) :=
    integrable_finsetSum _ fun i _ => (I3 i).const_mul _
  have I12 : Integrable (fun z : ℝ × Space => inner ℝ (firstOrderPart d q z) (φ z.1 z.2)
      - inner ℝ (secondDerivTrace (d.profileSecondDeriv q z.1 z.2)) (φ z.1 z.2)) := I1.sub I2
  have I123 : Integrable (fun z : ℝ × Space => inner ℝ (firstOrderPart d q z) (φ z.1 z.2)
      - inner ℝ (secondDerivTrace (d.profileSecondDeriv q z.1 z.2)) (φ z.1 z.2)
      + ∑ i, d.multiplier q i * inner ℝ (d.actuator i z.1 z.2) (φ z.1 z.2)) := I12.add I3'
  have I4 : Integrable (fun z : ℝ × Space => inner ℝ (d.pressureGrad q z.1 z.2) (φ z.1 z.2)) := by
    refine (I0.sub I123).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply]
    rw [defect_inner_eq]
    ring
  rw [show (fun z : ℝ × Space => inner ℝ (d.defect q z.1 z.2) (φ z.1 z.2)) = _ from
      funext (defect_inner_eq d q φ),
    integral_add I123 I4, hd.pressureGrad_orthogonal q hq φ hφ, add_zero, integral_add I12 I3',
    integral_sub I1 I2, secondOrder_integral hd hq hφ,
    integral_finsetSum _ fun i _ => (I3 i).const_mul _]
  simp only [integral_const_mul, sub_neg_eq_add]

/-- The pairing of the defect with a test field, `q ↦ ⟨defectH q, testInHH φ⟩`, is continuous on the
parameter set. It assumes `ExtendedDataHolds`, an extended certificate and a divergence-free test
field `φ` on space-time. The proof rewrites the pairing with `defect_pairing_eq` as the integral of
the first order part, the integral of the gradient pairing and the multipliers times fixed
integrals, and each of the three is continuous in the parameter. -/
theorem continuousOn_defect (h : ExtendedDataHolds) (hd : IsExtendedCertificate d)
    {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    ContinuousOn (fun q => inner ℝ (d.defectH q) (testInHH φ)) d.params := by
  have h1 : ContinuousOn (fun q => ∫ z, inner ℝ (firstOrderPart d q z) (φ z.1 z.2)) d.params := by
    refine continuousOn_integral_of_compact_support
      (k := tsupport (fun z : ℝ × Space => φ z.1 z.2)) hφ.2.1 ?_ ?_
    · exact (continuousOn_firstOrderPart hd).inner
        (hφ.1.continuous.comp continuous_snd).continuousOn
    · intro q z _ hz
      have h0 := image_eq_zero_of_notMem_tsupport hz
      rw [h0, inner_zero_right]
  have h2 := continuousOn_gradientPairing_integral hd hφ
  have h3 : ContinuousOn (fun q => ∑ i, d.multiplier q i *
      ∫ z : ℝ × Space, inner ℝ (d.actuator i z.1 z.2) (φ z.1 z.2)) d.params :=
    continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hd.multiplier_continuous).mul continuousOn_const
  refine ((h1.add h2).add h3).congr fun q hq => ?_
  show inner ℝ (d.defectH q) (testInHH φ) = _
  rw [(h d hd q hq).2.1 φ hφ, defect_pairing_eq h hd hq hφ]
  rfl

/-- For an extended certificate `d`, the pin value of the gradient of the profile against a field
`χ` of matrices is continuous in `q` on `d.params`. Here `χ` is measurable and square integrable
over a period, and the pin value is `pinValue χ` of the gradient of `d.profile q`. -/
theorem continuousOn_pinValue (hd : IsExtendedCertificate d) {χ : ℝ → Space → (Space →L[ℝ] Space)}
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => χ z.1 z.2) volume)
    (hf : periodLIntegral (fun σ y => matSq (χ σ y)) < ⊤) :
    ContinuousOn (fun q => pinValue χ (fun σ y => fderiv ℝ (d.profile q σ) y)) d.params := by
  set μ := ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).prod (volume : Measure Space) with hμ
  have hmμ : AEStronglyMeasurable (fun z : ℝ × Space => χ z.1 z.2) μ := by
    rw [hμ, restrict_eq]
    exact hm.restrict
  have hD := continuous_profile_fderiv hd
  have hSq : Continuous (fun K : Space →L[ℝ] Space => matSq K) :=
    continuous_finsetSum _ fun i _ => ((continuous_id.clm_apply continuous_const).norm.pow 2)
  have hsqm : AEStronglyMeasurable (fun z : ℝ × Space => matSq (χ z.1 z.2)) μ :=
    hSq.comp_aestronglyMeasurable hmμ
  have hsqμ : Integrable (fun z : ℝ × Space => matSq (χ z.1 z.2)) μ := by
    refine ⟨hsqm, ?_⟩
    show ∫⁻ z, ‖matSq (χ z.1 z.2)‖ₑ ∂μ < ⊤
    simp only [Real.eNorm_of_nonneg (matSq_nonneg _)]
    rw [hμ, lintegral_prod _ hsqm.aemeasurable.ennreal_ofReal]
    exact hf
  have hdec : Integrable (fun z : ℝ × Space => d.decay ^ 2 * (1 + ‖z.2‖) ^ (-(4 : ℝ))) μ :=
    (integrable_const (d.decay ^ 2)).mul_prod (integrable_one_add_norm (E := Space)
      (μ := volume) (r := 4) (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num))
  have hb : Integrable (fun z : ℝ × Space =>
      (3 * (d.decay ^ 2 * (1 + ‖z.2‖) ^ (-(4 : ℝ))) + matSq (χ z.1 z.2)) / 2) μ :=
    ((hdec.const_mul 3).add hsqμ).div_const 2
  have hFm : ∀ q ∈ d.params, AEStronglyMeasurable
      (fun z : ℝ × Space => matInner (fderiv ℝ (d.profile q z.1) z.2) (χ z.1 z.2)) μ := by
    intro q _
    have hDq : Continuous (fun z : ℝ × Space => fderiv ℝ (d.profile q z.1) z.2) :=
      hD.comp (continuous_const.prodMk continuous_id)
    unfold matInner
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      ((hDq.clm_apply continuous_const).aestronglyMeasurable).inner
        ((continuous_id.clm_apply continuous_const).comp_aestronglyMeasurable hmμ)
  have hbd : ∀ q ∈ d.params, ∀ᵐ z ∂μ, ‖matInner (fderiv ℝ (d.profile q z.1) z.2) (χ z.1 z.2)‖ ≤
      (3 * (d.decay ^ 2 * (1 + ‖z.2‖) ^ (-(4 : ℝ))) + matSq (χ z.1 z.2)) / 2 := by
    intro q hq
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs]
    have h1 := matNorm_bound (fderiv ℝ (d.profile q z.1) z.2) (χ z.1 z.2)
    have h2 := sq_fderiv_le hd hq z.1 z.2
    linarith
  have hcont : ∀ᵐ z ∂μ, ContinuousOn
      (fun q => matInner (fderiv ℝ (d.profile q z.1) z.2) (χ z.1 z.2)) d.params := by
    refine ae_of_all _ fun z => Continuous.continuousOn ?_
    unfold matInner
    exact continuous_finsetSum _ fun i _ =>
      ((hD.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const).inner
        continuous_const
  refine (continuousOn_of_dominated hFm hbd hb hcont).congr fun q hq => ?_
  show pinValue χ (fun σ y => fderiv ℝ (d.profile q σ) y) = _
  unfold pinValue
  exact (integral_prod _ (hb.mono' (hFm q hq) (hbd q hq))).symm

end Internal.ExtendedDataContinuity

open Internal.ExtendedDataContinuity in
/-- If `ExtendedDataHolds` holds, the gap of the pin targets and the pairings of the defect with
test fields are continuous in the parameter. This is `ExtendedDataContinuityHolds`, for every
extended certificate and on its parameter set. The proof takes the defect from
`continuousOn_defect`, and for the gap it subtracts `continuousOn_pinValue` from the continuity of
the targets, a clause of `IsExtendedCertificate`. -/
theorem extendedDataContinuityHolds_of (h : ExtendedDataHolds) : ExtendedDataContinuityHolds := by
  intro k d hd
  refine ⟨?_, fun φ hφ => continuousOn_defect h hd hφ⟩
  refine continuousOn_pi.2 fun i => ?_
  exact ((continuous_apply i).comp_continuousOn hd.target_continuous).sub
    (continuousOn_pinValue hd (hd.pin_measurable i) (hd.pin_finite i))

end Breakdown.Cert
