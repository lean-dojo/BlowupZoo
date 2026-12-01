/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Residual.Stress.Algebra
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PDE.Analysis.Calculus.ParametricIntervalRegularity
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Smooth profile histories

The cumulative radial integrals of Section 4.2 are built from a pair of jointly smooth
profiles `(F, U)` on a domain that contains every radial segment to the axis. The histories
`M, I, J, S` and the pressure `Π = Π(0, η) + C_p` of (4.15) are integrals from the axis, and
`W` of (4.8) uses the radial average of `U`. Their parameter derivatives come from
differentiation under the integral, and their radial derivatives from the fundamental theorem of
calculus, so no identity between them is assumed. The stress data of `StressAlgebra` are then
filled in from these fields. The primitives `Q_s = ∫ H S_q / (XH)` and `N_s = ∫ S_n / X` select
the solutions of (4.9) that extend smoothly to `X = 0`, as in (4.10). They satisfy the moment
formulas (4.16) of Lemma 4.3 and the radial equations (4.9).

## Main definitions

* `RadialDomain`: an open domain containing every radial segment to the axis.
* `Profiles`: smooth swirl and axial profiles with a smooth axis pressure.
* `Profiles.angularData`, `Profiles.axialData`: the stress data built from the histories.
* `Profiles.angularLag`, `Profiles.axialLag`: the primitives `Q_s` and `N_s` of (4.10).

## Main results

* `Profiles.W_balance`: the balance identity for `W`.
* `Profiles.angularLag_integrated`, `Profiles.axialLag_integrated`: the moment formulas (4.16).
* `Profiles.angularLag_equation`: the angular equation of (4.9) for `Q_s`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 4.2: the integrals (4.15) and Lemma 4.3, with `W` of (4.8) and the solutions (4.10) of
  (4.9).
-/

public section

noncomputable section

namespace NavierStokes.ProfileHistories

open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

/-- A profile point `(X, η)`. -/
abbrev Point := ℝ × ℝ
/-- A scalar profile field on the `(X, η)` plane. -/
abbrev Field := Point → ℝ

/-- An open profile domain containing every radial segment from the axis to one of its points. Open
rectangles centered radially at zero are examples. -/
structure RadialDomain where
  /-- The profile points of the domain. -/
  carrier : Set Point
  /-- The radial domain is open. -/
  isOpen : IsOpen carrier
  /-- The radial domain contains every radial contraction of each of its points to the axis. -/
  scale_mem : ∀ p ∈ carrier, ∀ t ∈ Icc (0 : ℝ) 1, (t * p.1, p.2) ∈ carrier

/-- The radial partial derivative `∂_X F`. -/
@[expose] def radialPartial (F : Field) (p : Point) : ℝ := fderiv ℝ F p (1, 0)
/-- The parameter partial derivative `∂_η F`. -/
@[expose] def parameterPartial (F : Field) (p : Point) : ℝ := fderiv ℝ F p (0, 1)

/-- On the domain, the radial slice of a smooth field has derivative `∂_X F`. -/
theorem radialPartial_hasDerivAt (D : RadialDomain) {F : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) {p : Point} (hp : p ∈ D.carrier) :
    HasDerivAt (fun x ↦ F (x, p.2)) (radialPartial F p) p.1 := by
  have hf := (hF.contDiffAt (D.isOpen.mem_nhds hp)).differentiableAt (by simp)
  simpa only [radialPartial, Function.comp_def, id_eq, Prod.eta] using
    hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

/-- On the domain, the parameter slice of a smooth field has derivative `∂_η F`. -/
theorem parameterPartial_hasDerivAt (D : RadialDomain) {F : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) {p : Point} (hp : p ∈ D.carrier) :
    HasDerivAt (fun η ↦ F (p.1, η)) (parameterPartial F p) p.2 := by
  have hf := (hF.contDiffAt (D.isOpen.mem_nhds hp)).differentiableAt (by simp)
  simpa only [parameterPartial, Function.comp_def, id_eq, Prod.eta] using
    hf.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

/-- The radial partial of a smooth field is smooth. -/
theorem radialPartial_smooth (D : RadialDomain) {F : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) : ContDiffOn ℝ ∞ (radialPartial F) D.carrier := by
  exact (hF.fderiv_of_isOpen D.isOpen (by simp)).clm_apply contDiffOn_const

/-- The parameter partial of a smooth field is smooth. -/
theorem parameterPartial_smooth (D : RadialDomain) {F : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) : ContDiffOn ℝ ∞ (parameterPartial F) D.carrier := by
  exact (hF.fderiv_of_isOpen D.isOpen (by simp)).clm_apply contDiffOn_const

section CompactParameterIntegral

variable {s : Set Point} {G : Point → ℝ → ℝ}

/-- Integrating a jointly smooth integrand over `[0, 1]` gives a smooth function of the point. -/
theorem compact_parameter_integral_smooth (hs : IsOpen s)
    (hG : ∀ p ∈ s, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun z : Point × ℝ ↦ G z.1 z.2) (p, t)) :
    ContDiffOn ℝ ∞ (fun p ↦ ∫ t in (0 : ℝ)..1, G p t) s := by
  apply contDiffOn_infty.mpr
  intro n p hp
  exact (PDE.Calculus.contDiffAt_intervalAverage_of_joint n _ hs
    (fun q hq t ht ↦ (hG q hq t ht).of_le (by simp)) hp).contDiffWithinAt

/-- The spatial derivative of a jointly smooth integrand is continuous on `s × [0, 1]`. -/
private theorem compact_parameter_fderiv_continuous
    (hG : ∀ p ∈ s, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun z : Point × ℝ ↦ G z.1 z.2) (p, t)) :
    ContinuousOn (fun z : Point × ℝ ↦ fderiv ℝ (fun p ↦ G p z.2) z.1)
      (s ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨p, t⟩ ⟨hp, ht⟩
  have hdup : ContDiffAt ℝ ∞
      (fun z : (Point × ℝ) × Point ↦ G z.2 z.1.2) ((p, t), p) :=
    (hG p hp t ht).comp ((p, t), p) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  have hd : ContDiffAt ℝ ∞
      (fun z : Point × ℝ ↦ fderiv ℝ (fun q ↦ G q z.2) z.1) (p, t) :=
    hdup.fderiv contDiffAt_fst (by simp)
  exact hd.continuousAt.continuousWithinAt

/-- The derivative of the compact parameter integral is the integral of the parameter derivative.
Joint smoothness supplies the local majorant. -/
theorem compact_parameter_integral_hasFDerivAt (hs : IsOpen s)
    (hG : ∀ p ∈ s, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun z : Point × ℝ ↦ G z.1 z.2) (p, t))
    {p : Point} (hp : p ∈ s) :
    HasFDerivAt (fun q ↦ ∫ t in (0 : ℝ)..1, G q t)
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun q ↦ G q t) p) p := by
  apply PDE.Calculus.hasFDerivAt_intervalAverage_of_joint
    (fun z ↦ G z.1 z.2) (fun z ↦ fderiv ℝ (fun q ↦ G q z.2) z.1) hs
    (fun q hq t ht ↦ (hG q hq t ht).continuousAt) ?_ ?_ hp
  · intro q hq t ht
    have hd := (hG q hq t ht).comp ((q, t), q)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
    exact (hd.fderiv (m := ∞) contDiffAt_fst (by simp)).continuousAt
  · intro q hq t ht
    exact (((hG q hq t ht).comp q
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt

end CompactParameterIntegral

/-- The radial average `∫_0^1 F(tX, η) dt`, which is regular at the axis. -/
@[expose] def average (F : Field) (p : Point) : ℝ := ∫ t in (0 : ℝ)..1, F (t * p.1, p.2)

/-- The radial history `∫_0^X F(x, η) dx` from the axis. -/
@[expose] def primitive (F : Field) (p : Point) : ℝ := ∫ x in (0 : ℝ)..p.1, F (x, p.2)

/-- The history is `X` times the radial average. -/
theorem primitive_eq_mul_average (F : Field) (p : Point) :
    primitive F p = p.1 * average F p := by
  simpa only [primitive, average, smul_eq_mul, zero_mul, one_mul] using
    (intervalIntegral.smul_integral_comp_mul_right (fun x ↦ F (x, p.2)) p.1
      (a := (0 : ℝ)) (b := 1)).symm

/-- At the axis the radial average is the value of the field. -/
theorem average_at_axis (F : Field) (η : ℝ) : average F (0, η) = F (0, η) := by cas

/-- At the axis the history vanishes. -/
theorem primitive_at_axis (F : Field) (η : ℝ) : primitive F (0, η) = 0 := by cas

/-- The integrand of the radial average is jointly smooth in the point and the scale `t`. -/
private theorem average_integrand_smooth (D : RadialDomain) {F : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) (p : Point) (hp : p ∈ D.carrier)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun z : Point × ℝ ↦ F (z.2 * z.1.1, z.1.2)) (p, t) := by
  apply (hF.contDiffAt (D.isOpen.mem_nhds (D.scale_mem p hp t ht))).comp (p, t)
  exact (contDiffAt_snd.mul contDiffAt_fst.fst).prodMk contDiffAt_fst.snd

/-- The radial average of a smooth field is smooth. -/
theorem average_smooth (D : RadialDomain) {F : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) : ContDiffOn ℝ ∞ (average F) D.carrier :=
  compact_parameter_integral_smooth D.isOpen (average_integrand_smooth D hF)

/-- The history of a smooth field is smooth. -/
theorem primitive_smooth (D : RadialDomain) {F : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) : ContDiffOn ℝ ∞ (primitive F) D.carrier := by
  have heq : primitive F = fun p ↦ p.1 * average F p := funext (primitive_eq_mul_average F)
  rw [heq]
  exact contDiffOn_fst.mul (average_smooth D hF)

/-- The domain contains the radial segment from the axis to each of its points. -/
theorem RadialDomain.segment_mem (D : RadialDomain) {p : Point}
    (hp : p ∈ D.carrier) {x : ℝ} (hx : x ∈ uIcc 0 p.1) : (x, p.2) ∈ D.carrier := by
  rcases lt_trichotomy p.1 0 with hn | hz | hp'
  · rw [uIcc_of_ge hn.le] at hx
    have ht : x / p.1 ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg_of_nonpos hx.2 hn.le, (div_le_one_of_neg hn).2 hx.1⟩
    simpa only [div_mul_cancel₀ _ hn.ne] using D.scale_mem p hp (x / p.1) ht
  · have hx0 : x = 0 := by simpa only [hz, uIcc_self, mem_singleton_iff] using hx
    have hp' : (p.1, p.2) ∈ D.carrier := hp
    simpa only [hx0, hz] using hp'
  · rw [uIcc_of_le hp'.le] at hx
    have ht : x / p.1 ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hx.1 hp'.le, (div_le_one hp').2 hx.2⟩
    simpa only [div_mul_cancel₀ _ hp'.ne'] using D.scale_mem p hp (x / p.1) ht

/-- The radial slice of a smooth field is continuous where it lies in the domain. -/
theorem radial_slice_continuous (D : RadialDomain) {F : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) (η : ℝ) :
    ContinuousOn (fun x ↦ F (x, η)) {x | (x, η) ∈ D.carrier} :=
  hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx ↦ hx)

/-- The radial slice of a smooth field is integrable from the axis. -/
theorem radial_slice_intervalIntegrable (D : RadialDomain) {F : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) {p : Point} (hp : p ∈ D.carrier) :
    IntervalIntegrable (fun x ↦ F (x, p.2)) volume 0 p.1 :=
  ((radial_slice_continuous D hF p.2).mono (fun _ hx ↦ D.segment_mem hp hx)).intervalIntegrable

/-- The history has its integrand as radial derivative. -/
theorem primitive_hasDerivAt (D : RadialDomain) {F : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) {p : Point} (hp : p ∈ D.carrier) :
    HasDerivAt (fun x ↦ primitive F (x, p.2)) (F p) p.1 := by
  have hs : IsOpen {x | (x, p.2) ∈ D.carrier} :=
    D.isOpen.preimage (continuous_id.prodMk continuous_const)
  have hc := radial_slice_continuous D hF p.2
  simpa only [primitive, Prod.eta] using intervalIntegral.integral_hasDerivAt_right
    (radial_slice_intervalIntegrable D hF hp)
    (hc.stronglyMeasurableAtFilter hs p.1 hp)
    (hc.continuousAt (hs.mem_nhds hp))

/-- The radial partial of a history is its integrand. -/
theorem radialPartial_primitive (D : RadialDomain) {F : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) {p : Point} (hp : p ∈ D.carrier) :
    radialPartial (primitive F) p = F p :=
  (radialPartial_hasDerivAt D (primitive_smooth D hF) hp).unique (primitive_hasDerivAt D hF hp)

/-- The parameter partial of a compact parameter integral is the integral of the parameter partial.
-/
theorem compact_parameter_integral_parameterPartial {s : Set Point} {G : Point → ℝ → ℝ}
    (hs : IsOpen s)
    (hG : ∀ p ∈ s, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun z : Point × ℝ ↦ G z.1 z.2) (p, t))
    {p : Point} (hp : p ∈ s) :
    parameterPartial (fun q ↦ ∫ t in (0 : ℝ)..1, G q t) p =
      ∫ t in (0 : ℝ)..1, parameterPartial (fun q ↦ G q t) p := by
  have hi : IntervalIntegrable (fun t ↦ fderiv ℝ (fun q ↦ G q t) p) volume 0 1 :=
    ((compact_parameter_fderiv_continuous hG).comp
      (continuous_const.prodMk continuous_id).continuousOn
          (fun _ ht ↦ ⟨hp, ht⟩)).intervalIntegrable_of_Icc zero_le_one
  unfold parameterPartial
  rw [(compact_parameter_integral_hasFDerivAt hs hG hp).fderiv]
  exact ContinuousLinearMap.intervalIntegral_apply hi (0, 1)

/-- Parameter differentiation commutes with the radial average, also at `X = 0`. -/
theorem parameterPartial_average (D : RadialDomain) {F : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) {p : Point} (hp : p ∈ D.carrier) :
    parameterPartial (average F) p = average (parameterPartial F) p := by
  change parameterPartial (fun q ↦ ∫ t in (0 : ℝ)..1, F (t * q.1, q.2)) p = _
  rw [compact_parameter_integral_parameterPartial D.isOpen
    (average_integrand_smooth D hF) hp]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hg : DifferentiableAt ℝ (fun q : Point ↦ F (t * q.1, q.2)) p :=
    (((average_integrand_smooth D hF p hp t ht).comp p
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp))
  have hd : HasDerivAt (fun η ↦ F (t * p.1, η))
      (parameterPartial (fun q : Point ↦ F (t * q.1, q.2)) p) p.2 := by
    simpa only [parameterPartial, Function.comp_def, id_eq, Prod.eta] using
      hg.hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  exact hd.unique (parameterPartial_hasDerivAt D hF (D.scale_mem p hp t ht))

/-- The parameter derivative of a history is the history of the parameter derivative. -/
theorem parameterPartial_primitive (D : RadialDomain) {F : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) {p : Point} (hp : p ∈ D.carrier) :
    parameterPartial (primitive F) p = primitive (parameterPartial F) p := by
  have hd := (parameterPartial_hasDerivAt D (average_smooth D hF) hp).const_mul p.1
  rw [parameterPartial_average D hF hp] at hd
  have hd' : HasDerivAt (fun η ↦ primitive F (p.1, η))
      (primitive (parameterPartial F) p) p.2 := by
    simpa only [primitive_eq_mul_average] using hd
  exact (parameterPartial_hasDerivAt D (primitive_smooth D hF) hp).unique hd'

/-- The radial derivative of `∂_η ∫_0^X F` is `∂_η F`. -/
theorem parameterPartial_primitive_hasDerivAt (D : RadialDomain) {F : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) {p : Point} (hp : p ∈ D.carrier) :
    HasDerivAt (fun x ↦ parameterPartial (primitive F) (x, p.2))
      (parameterPartial F p) p.1 := by
  apply (primitive_hasDerivAt D (parameterPartial_smooth D hF) hp).congr_of_eventuallyEq
  have hn : ∀ᶠ x in 𝓝 p.1, (x, p.2) ∈ D.carrier :=
    (continuous_id.prodMk continuous_const).continuousAt (D.isOpen.mem_nhds hp)
  filter_upwards [hn] with x hx
  exact parameterPartial_primitive D hF hx

/-- At the axis the parameter derivative of a history vanishes. -/
private theorem parameterPartial_primitive_at_axis (D : RadialDomain) {F : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) {η : ℝ} (hη : (0, η) ∈ D.carrier) :
    parameterPartial (primitive F) (0, η) = 0 := by
  rw [parameterPartial_primitive D hF hη, primitive_at_axis]

/-- Away from the axis the radial average is the history divided by `X`. -/
theorem average_eq_quotient (F : Field) {p : Point} (hX : p.1 ≠ 0) :
    average F p = primitive F p / p.1 := by
  rw [primitive_eq_mul_average, mul_div_cancel_left₀ _ hX]

/-- Smooth swirl and axial profiles `F, U` with a smooth axis pressure `Π(0, η)`. Only local
smoothness on the domain is required. -/
structure Profiles (D : RadialDomain) where
  /-- The swirl profile `F`. -/
  f : Field
  /-- The axial profile `U`. -/
  U : Field
  /-- The swirl profile is smooth on the radial domain. -/
  f_smooth : ContDiffOn ℝ ∞ f D.carrier
  /-- The axial profile is smooth on the radial domain. -/
  U_smooth : ContDiffOn ℝ ∞ U D.carrier
  /-- The axis pressure `η ↦ Π(0, η)`. -/
  pressure0 : ℝ → ℝ
  /-- The axis pressure is smooth at the parameter of every point in the radial domain. -/
  pressure0_smooth : ∀ p ∈ D.carrier, ContDiffAt ℝ ∞ pressure0 p.2

namespace Profiles

open StressAlgebra

variable {D : RadialDomain} (P : Profiles D)

/-- The angular-momentum profile `H = 2XF = √(2X) E` of (4.8). -/
@[expose] def H : Field := fun p ↦ 2 * p.1 * P.f p
/-- The swirl profile `E = √(2X) F`. -/
@[expose] def E : Field := fun p ↦ Real.sqrt (2 * p.1) * P.f p
/-- The parameter derivative `√(2X) ∂_η F` of the swirl profile. -/
def Eη : Field := fun p ↦ Real.sqrt (2 * p.1) * parameterPartial P.f p
/-- The transport density `U H`, whose history is `J` in (4.15). -/
@[expose] def transportDensity : Field := fun p ↦ P.U p * P.H p
/-- The energy density `U^2 - E^2/2 = U^2 - X F^2`, whose history is `S` in (4.15). -/
@[expose] def energyDensity : Field := fun p ↦ P.U p ^ 2 - p.1 * P.f p ^ 2
/-- The history `M = ∫_0^X U dx` of (4.15). -/
@[expose] def M : Field := primitive P.U
/-- The history `I = ∫_0^X H dx` of (4.15). -/
@[expose] def I : Field := primitive P.H
/-- The history `J = ∫_0^X U H dx` of (4.15). -/
@[expose] def J : Field := primitive P.transportDensity
/-- The history `S = ∫_0^X (U^2 - E^2/2) dx` of (4.15). -/
@[expose] def S : Field := primitive P.energyDensity
/-- The radial average `A_X(U)` of the axial profile. -/
@[expose] def Ubar : Field := average P.U
/-- The pressure `Π = Π(0, η) + C_p` with `C_p = ∫_0^X E^2/(2x) dx`, as in (4.15). -/
@[expose] def pressure : Field := fun p ↦ P.pressure0 p.2 + primitive (fun q ↦ P.f q ^ 2) p
/-- The transport coefficient `W = 1 - 2Dη A_X(U) - d ∂_η A_X(U)` of (4.8). -/
@[expose] def W (h : ℝ) : Field := fun p ↦
  1 - 2 * axialExponent h * p.2 * P.Ubar p -
    coordinateFactor p.2 * average (parameterPartial P.U) p

/-- `H` is smooth. -/
theorem H_smooth : ContDiffOn ℝ ∞ P.H D.carrier :=
  (contDiffOn_const.mul contDiffOn_fst).mul P.f_smooth

/-- The transport density is smooth. -/
theorem transportDensity_smooth : ContDiffOn ℝ ∞ P.transportDensity D.carrier :=
  P.U_smooth.mul P.H_smooth

/-- The energy density is smooth. -/
theorem energyDensity_smooth : ContDiffOn ℝ ∞ P.energyDensity D.carrier :=
  (P.U_smooth.pow 2).sub (contDiffOn_fst.mul (P.f_smooth.pow 2))

/-- `M` is smooth. -/
theorem M_smooth : ContDiffOn ℝ ∞ P.M D.carrier := primitive_smooth D P.U_smooth
/-- `I` is smooth. -/
theorem I_smooth : ContDiffOn ℝ ∞ P.I D.carrier := primitive_smooth D P.H_smooth
/-- `J` is smooth. -/
theorem J_smooth : ContDiffOn ℝ ∞ P.J D.carrier := primitive_smooth D P.transportDensity_smooth
/-- `S` is smooth. -/
theorem S_smooth : ContDiffOn ℝ ∞ P.S D.carrier := primitive_smooth D P.energyDensity_smooth
/-- The pressure is smooth. -/
theorem pressure_smooth : ContDiffOn ℝ ∞ P.pressure D.carrier := by
  apply ContDiffOn.add _ (primitive_smooth D (P.f_smooth.pow 2))
  intro p hp
  exact ((P.pressure0_smooth p hp).comp p contDiffAt_snd).contDiffWithinAt

/-- `W` is smooth. -/
theorem W_smooth (h : ℝ) : ContDiffOn ℝ ∞ (P.W h) D.carrier := by
  apply ContDiffOn.sub
  · exact contDiffOn_const.sub
      (((contDiffOn_const.mul contDiffOn_const).mul contDiffOn_snd).mul (average_smooth D
          P.U_smooth))
  · exact (contDiffOn_const.sub (contDiffOn_snd.pow 2)).mul
      (average_smooth D (parameterPartial_smooth D P.U_smooth))

/-- `W` with the parameter derivative moved outside the average. -/
theorem W_formula (h : ℝ) {p : Point} (hp : p ∈ D.carrier) :
    P.W h p = 1 - 2 * axialExponent h * p.2 * P.Ubar p -
      coordinateFactor p.2 * parameterPartial P.Ubar p := by
  rw [show parameterPartial P.Ubar p = average (parameterPartial P.U) p from
    parameterPartial_average D P.U_smooth hp]
  rfl

/-- `X W` in terms of the histories `M` and `∫_0^X ∂_η U`. -/
theorem XW_eq_histories (h : ℝ) (p : Point) :
    p.1 * P.W h p = p.1 - 2 * axialExponent h * p.2 * P.M p -
      coordinateFactor p.2 * primitive (parameterPartial P.U) p := by
  simp only [W, M, Ubar, primitive_eq_mul_average]
  ring

/-- The balance `W + X ∂_X W = 1 - 2Dη U - d ∂_η U`. -/
private theorem W_balance (h : ℝ) {p : Point} (hp : p ∈ D.carrier) :
    P.W h p + p.1 * radialPartial (P.W h) p =
      1 - 2 * axialExponent h * p.2 * P.U p -
        coordinateFactor p.2 * parameterPartial P.U p := by
  have hd := (hasDerivAt_id p.1).fun_mul (radialPartial_hasDerivAt D (P.W_smooth h) hp)
  have hX : HasDerivAt (fun x ↦ x * P.W h (x, p.2))
      (1 - 2 * axialExponent h * p.2 * P.U p - coordinateFactor p.2 * parameterPartial P.U
          p) p.1 := by
    have hd := ((hasDerivAt_id p.1).sub
      ((primitive_hasDerivAt D P.U_smooth hp).const_mul (2 * axialExponent h * p.2))).sub
        ((primitive_hasDerivAt D (parameterPartial_smooth D P.U_smooth) hp).const_mul
          (coordinateFactor p.2))
    convert! hd using 1
    funext x
    exact P.XW_eq_histories h (x, p.2)
  simpa only [id_eq, Prod.eta, one_mul] using hd.unique hX

/-- `∂_η H = 2X ∂_η F`. -/
theorem parameterPartial_H {p : Point} (hp : p ∈ D.carrier) :
    parameterPartial P.H p = 2 * p.1 * parameterPartial P.f p := by
  have hd := (parameterPartial_hasDerivAt D P.f_smooth hp).const_mul (2 * p.1)
  exact (parameterPartial_hasDerivAt D P.H_smooth hp).unique hd

/-- The product rule for `∂_η (U H)`. -/
theorem parameterPartial_transportDensity {p : Point} (hp : p ∈ D.carrier) :
    parameterPartial P.transportDensity p =
      parameterPartial P.U p * P.H p + P.U p * parameterPartial P.H p :=
  (parameterPartial_hasDerivAt D P.transportDensity_smooth hp).unique
    ((parameterPartial_hasDerivAt D P.U_smooth hp).mul
      (parameterPartial_hasDerivAt D P.H_smooth hp))

/-- `∂_η (U^2 - X F^2) = 2U ∂_η U - 2X F ∂_η F`. -/
theorem parameterPartial_energyDensity {p : Point} (hp : p ∈ D.carrier) :
    parameterPartial P.energyDensity p = 2 * P.U p * parameterPartial P.U p -
      2 * p.1 * P.f p * parameterPartial P.f p := by
  have hd := ((parameterPartial_hasDerivAt D P.U_smooth hp).pow 2).sub
    (((parameterPartial_hasDerivAt D P.f_smooth hp).fun_pow 2).const_mul p.1)
  have heq := (parameterPartial_hasDerivAt D P.energyDensity_smooth hp).unique hd
  simpa only [Nat.cast_ofNat, pow_one, Nat.reduceSub] using heq.trans (by ring)

/-- `E^2/2 = X F^2` for `X ≥ 0`. -/
private theorem E_sq {p : Point} (hX : 0 ≤ p.1) : P.E p ^ 2 / 2 = p.1 * P.f p ^ 2 := by
  have hs : (Real.sqrt (2 * p.1)) ^ 2 = 2 * p.1 := Real.sq_sqrt (by positivity)
  simp only [E, mul_pow, hs]
  ring

/-- `E ∂_η E = 2X F ∂_η F` for `X ≥ 0`. -/
private theorem E_mul_Eη {p : Point} (hX : 0 ≤ p.1) :
    P.E p * P.Eη p = 2 * p.1 * P.f p * parameterPartial P.f p := by
  have hs : (Real.sqrt (2 * p.1)) ^ 2 = 2 * p.1 := Real.sq_sqrt (by positivity)
  dsimp [E, Eη]
  calc
    _ = Real.sqrt (2 * p.1) ^ 2 * P.f p * parameterPartial P.f p := by ring
    _ = _ := by rw [hs]

/-- The radial derivative of the pressure is `F^2 = E^2/(2X)`. -/
private theorem pressure_hasDerivAt {p : Point} (hp : p ∈ D.carrier) :
    HasDerivAt (fun x ↦ P.pressure (x, p.2)) (P.f p ^ 2) p.1 := by
  unfold pressure
  simpa only [zero_add] using
    (hasDerivAt_const p.1 (P.pressure0 p.2)).fun_add
      (primitive_hasDerivAt D (P.f_smooth.pow 2) hp)

/-- `∂_X Π = F^2`. -/
theorem radialPartial_pressure {p : Point} (hp : p ∈ D.carrier) :
    radialPartial P.pressure p = P.f p ^ 2 :=
  (radialPartial_hasDerivAt D P.pressure_smooth hp).unique (P.pressure_hasDerivAt hp)

/-- `∂_η Π` is the derivative of the axis datum plus the parameter derivative of `C_p`. -/
theorem parameterPartial_pressure {p : Point} (hp : p ∈ D.carrier) :
    parameterPartial P.pressure p = deriv P.pressure0 p.2 +
      parameterPartial (primitive (fun q ↦ P.f q ^ 2)) p := by
  exact (parameterPartial_hasDerivAt D P.pressure_smooth hp).unique
    (((P.pressure0_smooth p hp).differentiableAt (by simp)).hasDerivAt.add
      (parameterPartial_hasDerivAt D (primitive_smooth D (P.f_smooth.pow 2)) hp))

/-- The radial derivative of `∂_η Π` is `2F ∂_η F`. -/
private theorem parameterPartial_pressure_hasDerivAt {p : Point} (hp : p ∈ D.carrier) :
    HasDerivAt (fun x ↦ parameterPartial P.pressure (x, p.2))
      (2 * P.f p * parameterPartial P.f p) p.1 := by
  have hd := (hasDerivAt_const p.1 (deriv P.pressure0 p.2)).add
    (parameterPartial_primitive_hasDerivAt D (P.f_smooth.pow 2) hp)
  have hder : parameterPartial (fun q ↦ P.f q ^ 2) p =
      2 * P.f p * parameterPartial P.f p := by
    exact (parameterPartial_hasDerivAt D (P.f_smooth.pow 2) hp).unique
      (by simpa only [Nat.cast_ofNat, pow_one, Nat.reduceSub] using
        (parameterPartial_hasDerivAt D P.f_smooth hp).fun_pow 2)
  rw [hder, zero_add] at hd
  apply hd.congr_of_eventuallyEq
  have hn : ∀ᶠ x in 𝓝 p.1, (x, p.2) ∈ D.carrier :=
    (continuous_id.prodMk continuous_const).continuousAt (D.isOpen.mem_nhds hp)
  filter_upwards [hn] with x hx
  exact P.parameterPartial_pressure hx

/-- The domain contains the axis point at the same parameter. -/
private theorem axis_mem {p : Point} (hp : p ∈ D.carrier) : (0, p.2) ∈ D.carrier := by
  simpa only [zero_mul] using D.scale_mem p hp 0 ⟨le_rfl, zero_le_one⟩

/-- The angular stress data at a point, with every field and derivative taken from the profiles and
their histories. -/
noncomputable def angularData (h : ℝ) (p : Point) (hp : p ∈ D.carrier) :
    AngularMomentData h p.2 p.1 where
  W := fun x ↦ P.W h (x, p.2)
  Wx := fun x ↦ radialPartial (P.W h) (x, p.2)
  H := fun x ↦ P.H (x, p.2)
  Hx := fun x ↦ radialPartial P.H (x, p.2)
  Hη := fun x ↦ parameterPartial P.H (x, p.2)
  U := fun x ↦ P.U (x, p.2)
  Uη := fun x ↦ parameterPartial P.U (x, p.2)
  I := fun x ↦ P.I (x, p.2)
  Iη := fun x ↦ parameterPartial P.I (x, p.2)
  J := fun x ↦ P.J (x, p.2)
  Jη := fun x ↦ parameterPartial P.J (x, p.2)
  W_deriv := fun _ hx ↦ radialPartial_hasDerivAt D (P.W_smooth h) (D.segment_mem hp hx)
  H_deriv := fun _ hx ↦ radialPartial_hasDerivAt D P.H_smooth (D.segment_mem hp hx)
  I_deriv := fun _ hx ↦ primitive_hasDerivAt D P.H_smooth (D.segment_mem hp hx)
  Iη_deriv := fun _ hx ↦ parameterPartial_primitive_hasDerivAt D P.H_smooth (D.segment_mem hp hx)
  J_deriv := fun _ hx ↦ primitive_hasDerivAt D P.transportDensity_smooth (D.segment_mem hp hx)
  Jη_deriv := by
    intro x hx
    apply (parameterPartial_primitive_hasDerivAt D P.transportDensity_smooth
      (D.segment_mem hp hx)).congr_deriv
    exact P.parameterPartial_transportDensity (D.segment_mem hp hx)
  W_balance := fun _ hx ↦ P.W_balance h (D.segment_mem hp hx)
  I_zero := primitive_at_axis P.H p.2
  Iη_zero := parameterPartial_primitive_at_axis D P.H_smooth (axis_mem hp)
  J_zero := primitive_at_axis P.transportDensity p.2
  Jη_zero := parameterPartial_primitive_at_axis D P.transportDensity_smooth (axis_mem hp)

/-- The axial stress data at a point, with the pressure obtained by integrating `F^2`. -/
private noncomputable def axialData (h : ℝ) (p : Point) (hp : p ∈ D.carrier) (hX : 0 ≤ p.1) :
    AxialMomentData h p.2 p.1 where
  W := fun x ↦ P.W h (x, p.2)
  Wx := fun x ↦ radialPartial (P.W h) (x, p.2)
  U := fun x ↦ P.U (x, p.2)
  Ux := fun x ↦ radialPartial P.U (x, p.2)
  Uη := fun x ↦ parameterPartial P.U (x, p.2)
  E := fun x ↦ P.E (x, p.2)
  Eη := fun x ↦ P.Eη (x, p.2)
  P := fun x ↦ P.pressure (x, p.2)
  Px := fun x ↦ P.f (x, p.2) ^ 2
  Pη := fun x ↦ parameterPartial P.pressure (x, p.2)
  Pηx := fun x ↦ 2 * P.f (x, p.2) * parameterPartial P.f (x, p.2)
  M := fun x ↦ P.M (x, p.2)
  Mη := fun x ↦ parameterPartial P.M (x, p.2)
  S := fun x ↦ P.S (x, p.2)
  Sη := fun x ↦ parameterPartial P.S (x, p.2)
  W_deriv := fun _ hx ↦ radialPartial_hasDerivAt D (P.W_smooth h) (D.segment_mem hp hx)
  U_deriv := fun _ hx ↦ radialPartial_hasDerivAt D P.U_smooth (D.segment_mem hp hx)
  M_deriv := fun _ hx ↦ primitive_hasDerivAt D P.U_smooth (D.segment_mem hp hx)
  Mη_deriv := fun _ hx ↦ parameterPartial_primitive_hasDerivAt D P.U_smooth (D.segment_mem hp hx)
  S_deriv := by
    intro x hx
    have hx0 : 0 ≤ x := (show x ∈ Icc 0 p.1 by simpa only [uIcc_of_le hX] using hx).1
    apply (primitive_hasDerivAt D P.energyDensity_smooth (D.segment_mem hp hx)).congr_deriv
    rw [P.E_sq hx0]
    rfl
  Sη_deriv := by
    intro x hx
    have hx0 : 0 ≤ x := (show x ∈ Icc 0 p.1 by simpa only [uIcc_of_le hX] using hx).1
    apply (parameterPartial_primitive_hasDerivAt D P.energyDensity_smooth
      (D.segment_mem hp hx)).congr_deriv
    rw [P.parameterPartial_energyDensity (D.segment_mem hp hx), P.E_mul_Eη hx0]
  P_deriv := fun _ hx ↦ P.pressure_hasDerivAt (D.segment_mem hp hx)
  Pη_deriv := fun _ hx ↦ P.parameterPartial_pressure_hasDerivAt (D.segment_mem hp hx)
  W_balance := fun _ hx ↦ P.W_balance h (D.segment_mem hp hx)
  pressure_balance := by
    intro x hx
    have hx0 : 0 ≤ x := (show x ∈ Icc 0 p.1 by simpa only [uIcc_of_le hX] using hx).1
    exact (P.E_sq (p := (x, p.2)) hx0).symm
  pressure_η_balance := by
    intro x hx
    have hx0 : 0 ≤ x := (show x ∈ Icc 0 p.1 by simpa only [uIcc_of_le hX] using hx).1
    rw [P.E_mul_Eη hx0]
    ring
  M_zero := primitive_at_axis P.U p.2
  Mη_zero := parameterPartial_primitive_at_axis D P.U_smooth (axis_mem hp)
  S_zero := primitive_at_axis P.energyDensity p.2
  Sη_zero := parameterPartial_primitive_at_axis D P.energyDensity_smooth (axis_mem hp)

/-- The angular source `H S_q` of (4.9), whose history divided by `XH` is `Q_s`. -/
@[expose] def angularSource (h : ℝ) : Field := fun p ↦
  StressAlgebra.angularSource h p.2 p.1 (P.W h p) (P.U p) (P.H p)
    (radialPartial P.H p) (parameterPartial P.H p)

/-- The axial source `S_n` of (4.9), whose history divided by `X` is `N_s`. -/
@[expose] def axialSource (h : ℝ) : Field := fun p ↦
  StressAlgebra.axialSource h p.2 p.1 (P.W h p) (P.U p)
    (radialPartial P.U p) (parameterPartial P.U p) (P.pressure p)
      (P.f p ^ 2) (parameterPartial P.pressure p)

/-- The angular source is smooth. -/
theorem angularSource_smooth (h : ℝ) : ContDiffOn ℝ ∞ (P.angularSource h) D.carrier := by
  exact ((((P.W_smooth h).neg.mul contDiffOn_fst).mul (radialPartial_smooth D P.H_smooth)).sub
    ((contDiffOn_const.mul (contDiffOn_const.sub
      ((contDiffOn_const.mul contDiffOn_snd).mul P.U_smooth))).mul P.H_smooth)).sub
    (((contDiffOn_const.mul contDiffOn_snd).add
      ((contDiffOn_const.sub (contDiffOn_snd.pow 2)).mul P.U_smooth)).mul
        (parameterPartial_smooth D P.H_smooth))

/-- The axial source is smooth. -/
theorem axialSource_smooth (h : ℝ) : ContDiffOn ℝ ∞ (P.axialSource h) D.carrier := by
  exact (((((((P.W_smooth h).neg.mul contDiffOn_fst).mul
    (radialPartial_smooth D P.U_smooth)).sub
      ((contDiffOn_const.mul (contDiffOn_const.sub
        ((contDiffOn_const.mul contDiffOn_snd).mul P.U_smooth))).mul P.U_smooth)).sub
      (((contDiffOn_const.mul contDiffOn_snd).add
        ((contDiffOn_const.sub (contDiffOn_snd.pow 2)).mul P.U_smooth)).mul
          (parameterPartial_smooth D P.U_smooth))).sub
      ((contDiffOn_const.sub (contDiffOn_snd.pow 2)).mul
        (parameterPartial_smooth D P.pressure_smooth))).add
      (((contDiffOn_const.mul contDiffOn_const).mul contDiffOn_snd).mul P.pressure_smooth)).add
      (((contDiffOn_const.mul contDiffOn_snd).mul contDiffOn_fst).mul (P.f_smooth.pow 2))

/-- `Q_s = ∫_0^X H S_q dx / (XH)`, the solution (4.10) of (4.9) with `C_Q = 0`. -/
@[expose] def angularLag (h : ℝ) : Field := fun p ↦ primitive (P.angularSource h) p / (p.1 * P.H p)

/-- `N_s = ∫_0^X S_n dx / X`, the solution (4.10) of (4.9) with `C_N = 0`. -/
@[expose] def axialLag (h : ℝ) : Field := fun p ↦ primitive (P.axialSource h) p / p.1

/-- The moment formula (4.16) for `Q_s`. -/
theorem angularLag_integrated (h : ℝ) {p : Point} (hp : p ∈ D.carrier)
    (hX : p.1 ≠ 0) (hH : P.H p ≠ 0) :
    P.angularLag h p = -P.W h p +
      ((1 - h) * P.I p - axialExponent h * p.2 * parameterPartial P.I p -
        coordinateFactor p.2 * parameterPartial P.J p +
          2 * (h - axialExponent h) * p.2 * P.J p) / (p.1 * P.H p) := by
  exact angular_integrated_lag (P.angularData h p hp) hX hH
    (radial_slice_intervalIntegrable D (P.angularSource_smooth h) hp)

/-- The moment formula (4.16) for `N_s`, with the constructed pressure. -/
theorem axialLag_integrated (h : ℝ) {p : Point} (hp : p ∈ D.carrier) (hX : 0 < p.1) :
    P.axialLag h p = -P.W h p * P.U p +
      axialExponent h * (P.M p - p.2 * parameterPartial P.M p) / p.1 +
        (4 * h * p.2 * P.S p - coordinateFactor p.2 * parameterPartial P.S p) / p.1 +
          4 * velocityExponent h * p.2 * P.pressure p - coordinateFactor p.2 *
              parameterPartial P.pressure p := by
  exact axial_integrated_lag (P.axialData h p hp hX.le) hX.ne'
    (radial_slice_intervalIntegrable D (P.axialSource_smooth h) hp)

/-- `Q_s` is smooth away from `X = 0` and `H = 0`. -/
theorem angularLag_smoothAt (h : ℝ) {p : Point} (hp : p ∈ D.carrier)
    (hX : p.1 ≠ 0) (hH : P.H p ≠ 0) : ContDiffAt ℝ ∞ (P.angularLag h) p :=
  ((primitive_smooth D (P.angularSource_smooth h)).contDiffAt (D.isOpen.mem_nhds hp)).div
    (contDiffAt_fst.mul (P.H_smooth.contDiffAt (D.isOpen.mem_nhds hp))) (mul_ne_zero hX hH)

/-- `N_s` is smooth away from `X = 0`. -/
theorem axialLag_smoothAt (h : ℝ) {p : Point} (hp : p ∈ D.carrier)
    (hX : p.1 ≠ 0) : ContDiffAt ℝ ∞ (P.axialLag h) p :=
  ((primitive_smooth D (P.axialSource_smooth h)).contDiffAt (D.isOpen.mem_nhds hp)).div
    contDiffAt_fst hX

/-- The quotient rule for the radial derivative of `Q_s`. -/
theorem angularLag_hasDerivAt (h : ℝ) {p : Point} (hp : p ∈ D.carrier)
    (hX : p.1 ≠ 0) (hH : P.H p ≠ 0) :
    HasDerivAt (fun x ↦ P.angularLag h (x, p.2))
      ((P.angularSource h p * (p.1 * P.H p) -
        primitive (P.angularSource h) p * (P.H p + p.1 * radialPartial P.H p)) /
          (p.1 * P.H p) ^ 2) p.1 := by
  unfold angularLag
  simpa only [id_eq, Prod.eta, one_mul] using
    (primitive_hasDerivAt D (P.angularSource_smooth h) hp).fun_div
      ((hasDerivAt_id p.1).fun_mul (radialPartial_hasDerivAt D P.H_smooth hp))
        (mul_ne_zero hX hH)

/-- The angular equation `D_X Q_s + (1 + l) Q_s = S_q` of (4.9), with `l = X ∂_X H / H`. -/
theorem angularLag_equation (h : ℝ) {p : Point} (hp : p ∈ D.carrier)
    (hX : p.1 ≠ 0) (hH : P.H p ≠ 0) :
    p.1 * deriv (fun x ↦ P.angularLag h (x, p.2)) p.1 +
      (1 + p.1 * radialPartial P.H p / P.H p) * P.angularLag h p =
        P.angularSource h p / P.H p := by
  rw [(P.angularLag_hasDerivAt h hp hX hH).deriv]
  unfold angularLag
  field_simp; ring

/-- `H ≠ 0` where `X ≠ 0` and `F ≠ 0`. -/
theorem H_ne_zero {p : Point} (hX : p.1 ≠ 0) (hf : P.f p ≠ 0) : P.H p ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) hX) hf

/-- `E ≠ 0` where `X > 0` and `F ≠ 0`. -/
theorem E_ne_zero {p : Point} (hX : 0 < p.1) (hf : P.f p ≠ 0) : P.E p ≠ 0 :=
  mul_ne_zero (ne_of_gt (Real.sqrt_pos.2 (by positivity))) hf

end Profiles

end NavierStokes.ProfileHistories

end
