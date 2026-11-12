/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import NavierStokes.Profiles.Heat.HeatedOutgoing
public import NavierStokes.Profiles.Outgoing.Cones.Cone
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The compensated heat switch preserves the admissible cone

Proposition A.7 asserts that, for large `X_R`, the heat replacement (A.39) with its three
compensating bumps keeps `E > 0` and the strict admissible stress cone from the second reserved
patch through `y = .5`. Here the edited angular field is written as a smooth function `freeE` of
a control `(1/X_R, c, ∂_η c)` and the point `(y, η)` in the fixed logarithmic coordinate, so the
histories `I`, `S`, `Π` and the normalized stress coordinates `Q_s`, `N_s`, `a`, `b_s`, `w`, `P_c`,
`J_c`, `v_s` of Lemma 4.3 and (A.24) become smooth functions of the control on the open set
`regular`. At zero control they are the clean outgoing quantities (`familyQ_zero` and its
companions). The controls of a `HeatedOutgoing.CompensationWitness` have size `O(1/switchRadius)`
(`controls_norm`), so `compact_control_estimate` moves all 18 observations by at most
`B/switchRadius`, and `preserves_admissible_cone` transfers the strict margins of the clean
cone. The constants are fixed after the outgoing profile and
before the entrance radius.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition A.7: `E > 0` and the strict admissible stress cone from the second
  reserved patch through `y = .5`.
-/

public section

open NavierStokes.TerminalCompensation (Coeff)

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators
open NavierStokes.OutgoingProfile (Profile)

namespace NavierStokes.HeatSwitchCone

/-- A smooth finite-dimensional family has a uniform first-order estimate in
its control variable near a compact convex set of base points. -/
theorem compact_control_estimate
    {P B V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set B} (hs : IsCompact s) (hc : Convex ℝ s)
    {u : Set (P × B)} (hu : IsOpen u) (hsub : ({0} : Set P) ×ˢ s ⊆ u)
    {f : P × B → V} (hf : ContDiffOn ℝ ∞ f u) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ ∀ p : P, ‖p‖ ≤ r → ∀ b ∈ s,
      (p, b) ∈ u ∧ ‖f (p, b) - f (0, b)‖ ≤ L * ‖p‖ := by
  obtain ⟨r, hr, hru⟩ := (isCompact_singleton.prod hs).exists_cthickening_subset_open hu hsub
  let t : Set (P × B) := Metric.closedBall 0 r ×ˢ s
  have htu : t ⊆ u := by
    intro z hz
    apply hru
    apply Metric.mem_cthickening_of_dist_le z (0, z.2) r (({0} : Set P) ×ˢ s)
    · exact ⟨rfl, hz.2⟩
    · simpa [Prod.dist_eq, Metric.mem_closedBall, dist_zero_right] using hz.1
  obtain ⟨K, hK⟩ := (hf.mono htu).exists_lipschitzOnWith (by simp)
    ((convex_closedBall (0 : P) r).prod hc) ((isCompact_closedBall (0 : P) r).prod hs)
  refine ⟨r, K, hr, K.coe_nonneg, fun p hp b hb ↦ ?_⟩
  have hp' : (p, b) ∈ t := ⟨by simpa using hp, hb⟩
  have he := hK.norm_sub_le hp' (⟨by simpa using hr.le, hb⟩ : ((0 : P), b) ∈ t)
  refine ⟨htu hp', ?_⟩
  simpa only [Prod.mk_sub_mk, sub_zero, sub_self, Prod.norm_mk, norm_zero,
    max_eq_left (norm_nonneg p)] using he

/-- A point `(y, η)` in the logarithmic coordinate. -/
abbrev Point := ℝ × ℝ
/-- Raw arguments `((δ, c), (y, η))` with `δ = 1/X_R` and coefficients `c`. -/
abbrev Raw := (ℝ × Coeff) × Point
/-- Controls `(δ, (c, ∂_η c))`. -/
abbrev Control := ℝ × (Coeff × Coeff)

/-- The edited angular field as a function of the raw arguments: the clean `E` times the heat
multiplier with diffusion `1 - η²` and inverse radius `δ`, plus the bump correction with
coefficients `c`, smoothly continued outside the physical band. -/
noncomputable def freeE (F : Profile) (z : Raw) : ℝ :=
  F.logE z.2 * (1 + OutgoingSchedule.sigma
    ((z.2.1 - HeatTailEdit.switchStart F.data) / (3 / 10)) *
      (HeatProfileExtension.extension (1 + F.data.h)
        (2 * (1 - z.2.2 ^ 2) * z.1.1 * Real.exp (-z.2.1)) - 1)) +
  OutgoingDilation.shapedPatchAmplitude F z.2.2 *
      SeparatedBumps.correction OutgoingDilation.compensationPatch z.1.2
    (Real.exp (z.2.1 - OutgoingDilation.patchClock F))

/-- `freeE` is smooth in all raw arguments. -/
theorem freeE_contDiff (F : Profile) : ContDiff ℝ ∞ (freeE F) := by
  have he := F.logE_contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (fun z : Raw ↦ z.2))
  have hs : ContDiff ℝ ∞ (fun z : Raw ↦ OutgoingSchedule.sigma
      ((z.2.1 - HeatTailEdit.switchStart F.data) / (3 / 10))) :=
    OutgoingSchedule.sigma_contDiff.comp ((contDiff_snd.fst.sub contDiff_const).div_const _)
  have hz : ContDiff ℝ ∞ (fun z : Raw ↦
      2 * (1 - z.2.2 ^ 2) * z.1.1 * Real.exp (-z.2.1)) :=
    ((contDiff_const.mul (contDiff_const.sub (contDiff_snd.snd.pow 2))).mul
      contDiff_fst.fst).mul contDiff_snd.fst.neg.exp
  have hh := (HeatProfileExtension.extension_contDiff
    (show 1 < 1 + F.data.h by linarith [F.data.h_pos])).comp hz
  have hb :
      ContDiff ℝ ∞
      (fun z : Raw ↦ SeparatedBumps.correction OutgoingDilation.compensationPatch z.1.2
      (Real.exp (z.2.1 - OutgoingDilation.patchClock F))) :=
    (SeparatedBumps.correction_joint_contDiff OutgoingDilation.compensationPatch).comp
      (contDiff_fst.snd.prodMk (contDiff_snd.fst.sub contDiff_const).exp)
  exact (he.mul (contDiff_const.add (hs.mul (hh.sub contDiff_const)))).add
    (((OutgoingDilation.shapedPatchAmplitude_contDiff F).comp contDiff_snd.snd).mul hb)

/-- At zero control `freeE` is the clean angular field. -/
@[simp] theorem freeE_zero (F : Profile) (p : Point) : freeE F ((0, 0), p) = F.logE p := by
  simp [freeE, HeatProfileExtension.extension_zero
    (show 1 < 1 + F.data.h by linarith [F.data.h_pos]), SeparatedBumps.correction]

/-- The integral from the reserved patch clock to `y` of a perturbation, at fixed `(δ, c, η)`. -/
noncomputable def finitePrefix (F : Profile) (f : Raw → ℝ) (z : Raw) : ℝ :=
  ∫ t in OutgoingDilation.patchClock F..z.2.1, f (z.1, (t, z.2.2))

/-- `finitePrefix` of a smooth function is smooth. -/
theorem finitePrefix_contDiff (F : Profile) {f : Raw → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (finitePrefix F f) :=
  (HeatedOutgoing.anchoredPrimitive_contDiff (P := (ℝ × Coeff) × ℝ)
    (fun z ↦ f (z.1.1, (z.2, z.1.2)))
    (hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)))
    (OutgoingDilation.patchClock F)).comp
      ((contDiff_fst.prodMk contDiff_snd.snd).prodMk contDiff_snd.fst)

/-- The history `I` of the edited field: the clean `I` plus `∫ e^{3t/2}(freeE - E)` from the patch.
-/
noncomputable def freeI (F : Profile) (z : Raw) : ℝ :=
  OutgoingHistories.I F.reset z.2 + finitePrefix F
    (fun q ↦ Real.exp (3 * q.2.1 / 2) * (freeE F q - F.logE q.2)) z

/-- The history `S` of the edited field: the clean `S` minus `(1/2)∫ e^t(freeE² - E²)` from the
patch. -/
noncomputable def freeS (F : Profile) (z : Raw) : ℝ :=
  OutgoingHistories.S F.reset F.amp z.2 - (1 / 2 : ℝ) * finitePrefix F
    (fun q ↦ Real.exp q.2.1 * (freeE F q ^ 2 - F.logE q.2 ^ 2)) z

/-- The pressure of the edited field: the clean `Π` plus `(1/2)∫ (freeE² - E²)` from the patch. -/
noncomputable def freePi (F : Profile) (z : Raw) : ℝ :=
  OutgoingHistories.Pi F.reset z.2 + (1 / 2 : ℝ) * finitePrefix F
    (fun q ↦ freeE F q ^ 2 - F.logE q.2 ^ 2) z

/-- `freeI` is smooth. -/
theorem freeI_contDiff (F : Profile) : ContDiff ℝ ∞ (freeI F) := by
  exact ((OutgoingHistories.I_smooth F.reset).comp contDiff_snd).add
    (finitePrefix_contDiff F (((contDiff_const.mul contDiff_snd.fst).div_const 2).exp.mul
      ((freeE_contDiff F).sub (F.logE_contDiff.comp contDiff_snd))))

/-- `freeS` is smooth. -/
theorem freeS_contDiff (F : Profile) : ContDiff ℝ ∞ (freeS F) := by
  exact ((OutgoingHistories.S_smooth F.reset F.amp_contDiff).comp contDiff_snd).sub
    (contDiff_const.mul (finitePrefix_contDiff F (contDiff_snd.fst.exp.mul
      (((freeE_contDiff F).pow 2).sub ((F.logE_contDiff.comp contDiff_snd).pow 2)))))

/-- `freePi` is smooth. -/
theorem freePi_contDiff (F : Profile) : ContDiff ℝ ∞ (freePi F) := by
  exact ((OutgoingHistories.Pi_smooth F.reset).comp contDiff_snd).add
    (contDiff_const.mul (finitePrefix_contDiff F
      (((freeE_contDiff F).pow 2).sub ((F.logE_contDiff.comp contDiff_snd).pow 2))))

/-- At zero control `freeI` is the clean `I`. -/
@[simp] private theorem freeI_zero (F : Profile) (p : Point) :
    freeI F ((0, 0), p) = OutgoingHistories.I F.reset p := by
  simp [freeI, finitePrefix]

/-- At zero control `freeS` is the clean `S`. -/
@[simp] private theorem freeS_zero (F : Profile) (p : Point) :
    freeS F ((0, 0), p) = OutgoingHistories.S F.reset F.amp p := by
  simp [freeS, finitePrefix]

/-- At zero control `freePi` is the clean `Π`. -/
@[simp] private theorem freePi_zero (F : Profile) (p : Point) :
    freePi F ((0, 0), p) = OutgoingHistories.Pi F.reset p := by
  simp [freePi, finitePrefix]

/-- The raw point `((δ, c), p)` of a control and point, forgetting `∂_η c`. -/
noncomputable def rawPoint (z : Control × Point) : Raw := ((z.1.1, z.1.2.1), z.2)

/-- The value of `f` at a control and point. -/
noncomputable def value (f : Raw → ℝ) (z : Control × Point) : ℝ := f (rawPoint z)
/-- The radial jet `∂_y f` at a control and point. -/
noncomputable def radialJet (f : Raw → ℝ) (z : Control × Point) : ℝ :=
  fderiv ℝ f (rawPoint z) ((0, 0), (1, 0))
/-- The parameter jet `∂_η f + ∂_c f·∂_η c` at a control and point. -/
noncomputable def parameterJet (f : Raw → ℝ) (z : Control × Point) : ℝ :=
  fderiv ℝ f (rawPoint z) ((0, z.1.2.2), (0, 1))

/-- `rawPoint` is smooth. -/
theorem rawPoint_contDiff : ContDiff ℝ ∞ rawPoint :=
  (contDiff_fst.fst.prodMk contDiff_fst.snd.fst).prodMk contDiff_snd

/-- `value f` is smooth for smooth `f`. -/
theorem value_contDiff {f : Raw → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (value f) :=
  hf.comp rawPoint_contDiff

/-- `radialJet f` is smooth for smooth `f`. -/
theorem radialJet_contDiff {f : Raw → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radialJet f) :=
  ((hf.fderiv_right (m := ∞) (by simp)).comp rawPoint_contDiff).clm_apply contDiff_const

/-- `parameterJet f` is smooth for smooth `f`. -/
theorem parameterJet_contDiff {f : Raw → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (parameterJet f) :=
  ((hf.fderiv_right (m := ∞) (by simp)).comp rawPoint_contDiff).clm_apply
    ((contDiff_const.prodMk contDiff_fst.snd.snd).prodMk contDiff_const)

/-- `radialJet f` is the `y`-derivative of `f` at fixed control. -/
theorem radialJet_hasDerivAt {f : Raw → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : Control) (p : Point) :
    HasDerivAt (fun y ↦ value f (v, (y, p.2))) (radialJet f (v, p)) p.1 := by
  have hg : HasDerivAt (fun y ↦ ((v.1, v.2.1), (y, p.2)) : ℝ → Raw)
      ((0, 0), (1, 0)) p.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hg)

/-- Along a coefficient curve `c(η)`, `parameterJet f` is the `η`-derivative within `s`. -/
private theorem parameterJet_hasDerivWithinAt {f : Raw → ℝ} (hf : ContDiff ℝ ∞ f)
    {c : ℝ → Coeff} {dc : Coeff} {s : Set ℝ} {eta : ℝ}
    (hc : HasDerivWithinAt c dc s eta) (delta y : ℝ) :
    HasDerivWithinAt (fun t ↦ f ((delta, c t), (y, t)))
      (parameterJet f ((delta, (c eta, dc)), (y, eta))) s eta := by
  have hg : HasDerivWithinAt (fun t ↦ ((delta, c t), (y, t)) : ℝ → Raw)
      ((0, dc), (0, 1)) s eta :=
    ((hasDerivWithinAt_const _ _ _).prodMk hc).prodMk
      ((hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _))
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt _ hg)

/-- If `f` reduces to `g` at zero control, its radial jet there is `∂_y g`. -/
private theorem radialJet_zero {f : Raw → ℝ} {g : Point → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hzero : ∀ p, f ((0, 0), p) = g p) (p : Point) :
    radialJet f (0, p) = OutgoingHistories.dY g p := by
  have hd := radialJet_hasDerivAt hf (0 : Control) p
  have he : (fun y ↦ value f (0, (y, p.2))) = (fun y ↦ g (y, p.2)) := by
    funext y
    exact hzero _
  rw [he] at hd
  exact hd.unique (OutgoingHistories.dY_hasDerivAt hg p)

/-- If `f` reduces to `g` at zero control, its parameter jet there is `∂_η g`. -/
theorem parameterJet_zero {f : Raw → ℝ} {g : Point → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hzero : ∀ p, f ((0, 0), p) = g p) (p : Point) :
    parameterJet f (0, p) = OutgoingHistories.dEta g p := by
  have hd := parameterJet_hasDerivWithinAt hf
    (hasDerivWithinAt_const p.2 univ (0 : Coeff)) 0 p.1
  have he : (fun t ↦ f ((0, 0), (p.1, t))) = (fun t ↦ g (p.1, t)) := by grind
  rw [he] at hd
  exact (hasDerivWithinAt_univ.mp hd).unique (OutgoingHistories.dEta_hasDerivAt hg p)

/-- With `δ = 1/X_R` and coefficients `c(η)`, `freeE` is the compensated profile of `HeatedOutgoing`
at `X = X_R e^y`, including diffusion `1 - η²` and the three bumps. -/
private theorem freeE_eq_physical (F : Profile) (XR : ℝ) (c : ℝ → Coeff)
    (hXR : 0 < XR) (y eta : ℝ) (heta : eta ∈ HeatedOutgoing.parameterDomain) :
    freeE F ((1 / XR, c eta), (y, eta)) =
      HeatedOutgoing.E F XR c (XR * Real.exp y, eta) := by
  have hs : (XR * Real.exp y, eta) ∈ HeatedOutgoing.domain :=
    ⟨mul_pos hXR (Real.exp_pos _), heta⟩
  rw [HeatedOutgoing.E, HeatedOutgoing.heatE_eq_extended F XR hs]
  have hz : 2 * (1 - eta ^ 2) * (1 / XR) * Real.exp (-y) =
      2 * (1 - eta ^ 2) / (XR * Real.exp y) := by cas
  simp only [freeE, HeatedOutgoing.extendedHeatE, HeatedOutgoing.patchIncrement,
    OutgoingDilation.E, OutgoingProfile.Profile.E, OutgoingDilation.switchRadius,
    OutgoingDilation.patchRadius, OutgoingDilation.radius, HeatTailEdit.switch,
    HeatProfileExtension.physicalProfile, HeatProfileExtension.scaledProfile,
    mul_div_cancel_left₀ _ hXR.ne', mul_div_mul_left _ _ hXR.ne', ← Real.exp_sub, Real.log_exp, hz]

/-- The control of a witness at `η`: `(1/X_R, c(η), ∂_η c(η))`. -/
noncomputable def controls (F : Profile) {XR C : ℝ}
    (w : HeatedOutgoing.CompensationWitness F XR C) (eta : ℝ) : Control :=
  (1 / XR, (w.coefficients eta, derivWithin w.coefficients HeatedOutgoing.parameterDomain eta))

/-- On the physical band the control has norm at most `max(e^{switchStart}, C)/switchRadius`. -/
theorem controls_norm (F : Profile) {XR C : ℝ}
    (w : HeatedOutgoing.CompensationWitness F XR C) {eta : ℝ}
    (heta : eta ∈ HeatedOutgoing.parameterDomain) :
    ‖controls F w eta‖ ≤
      max (Real.exp (HeatTailEdit.switchStart F.data)) C / OutgoingDilation.switchRadius F XR := by
  have hK := OutgoingDilation.switchRadius_pos F XR w.radius_pos
  have hfirst : ‖(1 : ℝ) / XR‖ = Real.exp (HeatTailEdit.switchStart F.data) /
      OutgoingDilation.switchRadius F XR := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one w.radius_pos)]
    unfold OutgoingDilation.switchRadius OutgoingDilation.radius
    rw [mul_comm XR]
    simpa only [mul_one] using
      (mul_div_mul_left (1 : ℝ) XR (Real.exp_ne_zero (HeatTailEdit.switchStart F.data))).symm
  rw [controls, Prod.norm_mk, Prod.norm_mk, hfirst]
  apply max_le
  · exact (div_le_div_iff_of_pos_right hK).mpr (le_max_left _ _)
  · exact (max_le (w.coefficient_bound eta heta) (w.derivative_bound eta heta)).trans
      ((div_le_div_iff_of_pos_right hK).mpr (le_max_right _ _))

open StressAlgebra

/-- The numerator of `Q_s` in the moment formula (4.16), as a function of control and point. -/
noncomputable def angularNumerator (F : Profile) (z : Control × Point) : ℝ :=
  -OutgoingHistories.W F.data F.amp z.2 *
      (Real.exp (3 * z.2.1 / 2) * value (freeE F) z) +
    ((1 - F.data.h) * value (freeI F) z - axialExponent F.data.h * z.2.2 *
      parameterJet (freeI F) z - coordinateFactor z.2.2 *
        OutgoingHistories.dEta (OutgoingHistories.J F.reset F.amp) z.2 +
      2 * (F.data.h - axialExponent F.data.h) * z.2.2 *
        OutgoingHistories.J F.reset F.amp z.2)

/-- The numerator `E - 2∂_y E` of the radial coefficient `a`. -/
noncomputable def radialNumerator (F : Profile) (z : Control × Point) : ℝ :=
  value (freeE F) z - 2 * radialJet (freeE F) z

/-- The family version of `Q_s`: the angular numerator over `e^{3y/2}E`. -/
noncomputable def familyQ (F : Profile) (z : Control × Point) : ℝ :=
  angularNumerator F z / (Real.exp (3 * z.2.1 / 2) * value (freeE F) z)

/-- The family version of `N_s` from the moment formula (4.16). -/
noncomputable def familyN (F : Profile) (z : Control × Point) : ℝ :=
  -OutgoingHistories.W F.data F.amp z.2 * F.logU z.2 +
    axialExponent F.data.h * (OutgoingHistories.M F.data F.amp z.2 -
      z.2.2 * OutgoingHistories.dEta (OutgoingHistories.M F.data F.amp) z.2) / Real.exp z.2.1 +
    (4 * F.data.h * z.2.2 * value (freeS F) z -
      coordinateFactor z.2.2 * parameterJet (freeS F) z) / Real.exp z.2.1 +
    4 * velocityExponent F.data.h * z.2.2 * value (freePi F) z -
      coordinateFactor z.2.2 * parameterJet (freePi F) z

/-- The family version of `a = (E - 2∂_y E)/E`. -/
noncomputable def familyA (F : Profile) (z : Control × Point) : ℝ :=
  radialNumerator F z / value (freeE F) z
/-- The family version of `b_s = 2∂_y U/E`. -/
noncomputable def familyB (F : Profile) (z : Control × Point) : ℝ :=
  2 * OutgoingHistories.dY F.logU z.2 / value (freeE F) z
/-- The family version of the ratio `w = N_s/(E Q_s)`. -/
noncomputable def familyR (F : Profile) (z : Control × Point) : ℝ :=
  familyN F z / (value (freeE F) z * familyQ F z)
/-- The family version of `P_c/p_{s,1} = 1 - b_s w/a`. -/
noncomputable def familyC (F : Profile) (z : Control × Point) : ℝ :=
  1 - familyB F z * familyR F z / familyA F z
/-- The family version of `J_c/p_{s,1} = w + b_s/a`. -/
noncomputable def familyJ (F : Profile) (z : Control × Point) : ℝ :=
  familyR F z + familyB F z / familyA F z
/-- The family version of `v_s = a(1 + (b_s/a)²)`. -/
noncomputable def familyV (F : Profile) (z : Control × Point) : ℝ :=
  familyA F z * (1 + (familyB F z / familyA F z) ^ 2)
/-- The family version of the leading gap `2C² - (v_s - 2)J²`. -/
noncomputable def familyGap (F : Profile) (z : Control × Point) : ℝ :=
  2 * familyC F z ^ 2 - (familyV F z - 2) * familyJ F z ^ 2

/-- The angular numerator is smooth. -/
theorem angularNumerator_contDiff (F : Profile) : ContDiff ℝ ∞ (angularNumerator F) := by
  have he := value_contDiff (freeE_contDiff F)
  have hi := value_contDiff (freeI_contDiff F)
  have hi' := parameterJet_contDiff (freeI_contDiff F)
  have hj := (OutgoingHistories.J_smooth F.reset F.amp_contDiff).comp
    (contDiff_snd : ContDiff ℝ ∞ (fun z : Control × Point ↦ z.2))
  have hj' := (OutgoingHistories.dEta_smooth
    (OutgoingHistories.J_smooth F.reset F.amp_contDiff)).comp
    (contDiff_snd : ContDiff ℝ ∞ (fun z : Control × Point ↦ z.2))
  have hw := (OutgoingHistories.W_smooth F.data F.amp_contDiff).comp
    (contDiff_snd : ContDiff ℝ ∞ (fun z : Control × Point ↦ z.2))
  have hd : ContDiff ℝ ∞ (fun z : Control × Point ↦ coordinateFactor z.2.2) :=
    contDiff_const.sub (contDiff_snd.snd.pow 2)
  exact (hw.neg.mul (((contDiff_const.mul contDiff_snd.fst).div_const 2).exp.mul he)).add
    ((((contDiff_const.mul hi).sub
      ((contDiff_const.mul contDiff_snd.snd).mul hi')).sub (hd.mul hj')).add
      ((contDiff_const.mul contDiff_snd.snd).mul hj))

/-- The radial numerator is smooth. -/
theorem radialNumerator_contDiff (F : Profile) : ContDiff ℝ ∞ (radialNumerator F) :=
  (value_contDiff (freeE_contDiff F)).sub
      (contDiff_const.mul (radialJet_contDiff (freeE_contDiff F)))

/-- `familyN` is smooth. -/
theorem familyN_contDiff (F : Profile) : ContDiff ℝ ∞ (familyN F) := by
  have hw := (OutgoingHistories.W_smooth F.data F.amp_contDiff).comp
    (contDiff_snd : ContDiff ℝ ∞ (fun z : Control × Point ↦ z.2))
  have hm := (OutgoingHistories.M_smooth F.data F.amp_contDiff).comp
    (contDiff_snd : ContDiff ℝ ∞ (fun z : Control × Point ↦ z.2))
  have hm' := (OutgoingHistories.dEta_smooth
    (OutgoingHistories.M_smooth F.data F.amp_contDiff)).comp
    (contDiff_snd : ContDiff ℝ ∞ (fun z : Control × Point ↦ z.2))
  have hd : ContDiff ℝ ∞ (fun z : Control × Point ↦ coordinateFactor z.2.2) :=
    contDiff_const.sub (contDiff_snd.snd.pow 2)
  have hs := value_contDiff (freeS_contDiff F)
  have hs' := parameterJet_contDiff (freeS_contDiff F)
  have hp := value_contDiff (freePi_contDiff F)
  have hp' := parameterJet_contDiff (freePi_contDiff F)
  exact ((((hw.neg.mul (F.logU_contDiff.comp contDiff_snd)).add
    ((contDiff_const.mul (hm.sub (contDiff_snd.snd.mul hm'))).div
      contDiff_snd.fst.exp (fun z ↦ (Real.exp_pos _).ne'))).add
      ((((contDiff_const.mul contDiff_snd.snd).mul hs).sub (hd.mul hs')).div
        contDiff_snd.fst.exp (fun z ↦ (Real.exp_pos _).ne'))).add
          ((contDiff_const.mul contDiff_snd.snd).mul hp)).sub (hd.mul hp')

/-- The open set where `E`, the angular numerator and the radial numerator are nonzero, so all
normalized cone coordinates are defined. Its zero-control slice contains the clean cone. -/
noncomputable def regular (F : Profile) : Set (Control × Point) :=
  {z | value (freeE F) z ≠ 0 ∧ angularNumerator F z ≠ 0 ∧ radialNumerator F z ≠ 0}

/-- `regular` is open. -/
theorem regular_isOpen (F : Profile) : IsOpen (regular F) :=
  (isOpen_ne_fun (value_contDiff (freeE_contDiff F)).continuous continuous_const).inter
    ((isOpen_ne_fun (angularNumerator_contDiff F).continuous continuous_const).inter
      (isOpen_ne_fun (radialNumerator_contDiff F).continuous continuous_const))

/-- On `regular`, `familyA ≠ 0`. -/
private theorem familyA_ne (F : Profile) {z : Control × Point} (hz : z ∈ regular F) :
    familyA F z ≠ 0 :=
  div_ne_zero hz.2.2 hz.1

/-- `familyQ` is smooth on `regular`. -/
private theorem familyQ_contDiffOn (F : Profile) : ContDiffOn ℝ ∞ (familyQ F) (regular F) :=
  (angularNumerator_contDiff F).contDiffOn.div
    ((((contDiff_const.mul contDiff_snd.fst).div_const 2).exp).mul
      (value_contDiff (freeE_contDiff F))).contDiffOn
    (fun _ hz ↦ mul_ne_zero (Real.exp_ne_zero _) hz.1)
/-- `familyA` is smooth on `regular`. -/
theorem familyA_contDiffOn (F : Profile) : ContDiffOn ℝ ∞ (familyA F) (regular F) :=
  (radialNumerator_contDiff F).contDiffOn.div (value_contDiff (freeE_contDiff F)).contDiffOn
    (fun _ hz ↦ hz.1)
/-- `familyB` is smooth on `regular`. -/
theorem familyB_contDiffOn (F : Profile) : ContDiffOn ℝ ∞ (familyB F) (regular F) :=
  (contDiff_const.mul ((OutgoingHistories.dY_smooth F.logU_contDiff).comp
    contDiff_snd)).contDiffOn.div (value_contDiff (freeE_contDiff F)).contDiffOn (fun _ hz ↦ hz.1)
/-- `familyR` is smooth on `regular`. -/
private theorem familyR_contDiffOn (F : Profile) : ContDiffOn ℝ ∞ (familyR F) (regular F) :=
  (familyN_contDiff F).contDiffOn.div
    ((value_contDiff (freeE_contDiff F)).contDiffOn.mul (familyQ_contDiffOn F))
    (fun _ hz ↦ mul_ne_zero hz.1
      (div_ne_zero hz.2.1 (mul_ne_zero (Real.exp_ne_zero _) hz.1)))
/-- `familyC` is smooth on `regular`. -/
private theorem familyC_contDiffOn (F : Profile) : ContDiffOn ℝ ∞ (familyC F) (regular F) :=
  contDiffOn_const.sub (((familyB_contDiffOn F).mul (familyR_contDiffOn F)).div
    (familyA_contDiffOn F) (fun _ hz ↦ familyA_ne F hz))
/-- `familyJ` is smooth on `regular`. -/
private theorem familyJ_contDiffOn (F : Profile) : ContDiffOn ℝ ∞ (familyJ F) (regular F) :=
  (familyR_contDiffOn F).add ((familyB_contDiffOn F).div
    (familyA_contDiffOn F) (fun _ hz ↦ familyA_ne F hz))
/-- `familyV` is smooth on `regular`. -/
private theorem familyV_contDiffOn (F : Profile) : ContDiffOn ℝ ∞ (familyV F) (regular F) :=
  (familyA_contDiffOn F).mul (contDiffOn_const.add
    (((familyB_contDiffOn F).div (familyA_contDiffOn F) (fun _ hz ↦ familyA_ne F hz)).pow 2))
/-- At zero control `familyQ` is the clean `Q_s`. -/
@[simp] theorem familyQ_zero (F : Profile) (p : Point) :
    familyQ F (0, p) = OutgoingHistories.Qs F.reset F.amp p := by
  have hi := parameterJet_zero (freeI_contDiff F) (OutgoingHistories.I_smooth F.reset)
    (freeI_zero F) p
  rw [OutgoingHistories.Qs_integrated]
  simp only [familyQ, angularNumerator, value, rawPoint, Prod.fst_zero, Prod.snd_zero,
    freeE_zero, freeI_zero, hi]
  rw [show OutgoingHistories.X p * OutgoingHistories.H F.reset p =
    Real.exp (3 * p.1 / 2) * F.logE p from OutgoingHistories.angularWeight_eq F.reset p]
  change (-OutgoingHistories.W F.data F.amp p * (Real.exp (3 * p.1 / 2) * F.logE p) + _) /
    (Real.exp (3 * p.1 / 2) * F.logE p) = _
  have hp : F.logE p ≠ 0 := (OutgoingHistories.E_pos F.reset p).ne'
  field_simp [(Real.exp_pos (3 * p.1 / 2)).ne', hp]

/-- At zero control `familyN` is the clean `N_s`. -/
@[simp] private theorem familyN_zero (F : Profile) (p : Point) :
    familyN F (0, p) = OutgoingHistories.Ns F.reset F.amp p := by
  have hs := parameterJet_zero (freeS_contDiff F)
    (OutgoingHistories.S_smooth F.reset F.amp_contDiff) (freeS_zero F) p
  have hp := parameterJet_zero (freePi_contDiff F) (OutgoingHistories.Pi_smooth F.reset)
    (freePi_zero F) p
  rw [OutgoingHistories.Ns_integrated]
  simp only [familyN, value, rawPoint, Prod.fst_zero, Prod.snd_zero, freeS_zero, freePi_zero, hs,
      hp]
  rfl

/-- At zero control `familyA` is the clean `a`. -/
@[simp] theorem familyA_zero (F : Profile) (p : Point) :
    familyA F (0, p) = OutgoingEntranceCone.coneA F.reset p := by
  have he := radialJet_zero (freeE_contDiff F) F.logE_contDiff (freeE_zero F) p
  rw [OutgoingEntranceCone.coneA_eq_E_derivative]
  simp only [familyA, radialNumerator, value, rawPoint, Prod.fst_zero, Prod.snd_zero,
    freeE_zero, he]
  change (F.logE p - 2 * OutgoingHistories.dY F.logE p) / F.logE p =
    1 - 2 * OutgoingHistories.dY F.logE p / F.logE p
  have hp : F.logE p ≠ 0 := (OutgoingHistories.E_pos F.reset p).ne'
  field_simp

/-- At zero control `familyB` is the clean `b_s`. -/
@[simp] theorem familyB_zero (F : Profile) (p : Point) :
    familyB F (0, p) = OutgoingEntranceCone.coneB F.reset F.amp p := by
  simp only [familyB, value, rawPoint, Prod.fst_zero, Prod.snd_zero, freeE_zero]
  rfl
/-- At zero control `familyR` is the clean ratio `w`. -/
@[simp] private theorem familyR_zero (F : Profile) (p : Point) :
    familyR F (0, p) = OutgoingEntranceCone.coneRatio F.reset F.amp p := by
  simp only [familyR, familyN_zero, familyQ_zero, value, rawPoint,
    Prod.fst_zero, Prod.snd_zero, freeE_zero]
  rfl
/-- At zero control `familyC` is the clean `sourceC`. -/
@[simp] private theorem familyC_zero (F : Profile) (p : Point) :
    familyC F (0, p) = OutgoingCone.sourceC F.reset F.amp p := by
  simp only [familyC, familyB_zero, familyR_zero, familyA_zero]
  rfl
/-- At zero control `familyJ` is the clean `sourceJ`. -/
@[simp] private theorem familyJ_zero (F : Profile) (p : Point) :
    familyJ F (0, p) = OutgoingCone.sourceJ F.reset F.amp p := by
  simp only [familyJ, familyB_zero, familyR_zero, familyA_zero]
  rfl
/-- At zero control `familyV` is the clean `v_s`. -/
@[simp] private theorem familyV_zero (F : Profile) (p : Point) :
    familyV F (0, p) = OutgoingCone.normalV F.reset F.amp p := by
  simp only [familyV, familyB_zero, familyA_zero]
  rfl
/-- At zero control `familyGap` is the clean leading gap. -/
@[simp] private theorem familyGap_zero (F : Profile) (p : Point) :
    familyGap F (0, p) = OutgoingCone.leadingGap F.reset F.amp p := by
  simp only [familyGap, familyC_zero, familyJ_zero, familyV_zero]
  rfl

/-- Evaluation of `f` at inverse radius `δ` and coefficients `c(η)`. -/
@[expose] noncomputable def realize (f : Raw → ℝ) (delta : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  f ((delta, c p.2), p)

/-- The compensated angular field in the logarithmic coordinate, `E(X_R e^y, η)`. -/
noncomputable def logE (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  HeatedOutgoing.E F XR c (XR * Real.exp p.1, p.2)

/-- The history `I` of the compensated field: the clean `I` plus the integral of the change from the
reserved patch. -/
@[expose] noncomputable def logI (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  OutgoingHistories.I F.reset p + ∫ t in OutgoingDilation.patchClock F..p.1,
    Real.exp (3 * t / 2) * (logE F XR c (t, p.2) - F.logE (t, p.2))

/-- The history `S` of the compensated field: the clean `S` minus `(1/2)∫ e^t(E² - E_cl²)` from the
patch. -/
@[expose] noncomputable def logS (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  OutgoingHistories.S F.reset F.amp p - (1 / 2 : ℝ) *
    ∫ t in OutgoingDilation.patchClock F..p.1,
      Real.exp t * (logE F XR c (t, p.2) ^ 2 - F.logE (t, p.2) ^ 2)

/-- The pressure of the compensated field: the clean `Π` plus `(1/2)∫ (E² - E_cl²)` from the patch.
-/
@[expose] noncomputable def logPi (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  OutgoingHistories.Pi F.reset p + (1 / 2 : ℝ) *
    ∫ t in OutgoingDilation.patchClock F..p.1,
      logE F XR c (t, p.2) ^ 2 - F.logE (t, p.2) ^ 2

/-- On the physical band `logE` is `realize freeE` at `δ = 1/X_R`. -/
theorem logE_eq_realize (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (hXR : 0 < XR)
    (p : Point) (hp : p.2 ∈ HeatedOutgoing.parameterDomain) :
    logE F XR c p = realize (freeE F) (1 / XR) c p :=
  (freeE_eq_physical F XR c hXR p.1 p.2 hp).symm

/-- On the physical band `logI` is `realize freeI` at `δ = 1/X_R`. -/
theorem logI_eq_realize (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (hXR : 0 < XR)
    (p : Point) (hp : p.2 ∈ HeatedOutgoing.parameterDomain) :
    logI F XR c p = realize (freeI F) (1 / XR) c p := by
  simp only [logI, realize, freeI, finitePrefix, fun t ↦ logE_eq_realize F XR c hXR (t, p.2) hp]

/-- On the physical band `logS` is `realize freeS` at `δ = 1/X_R`. -/
theorem logS_eq_realize (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (hXR : 0 < XR)
    (p : Point) (hp : p.2 ∈ HeatedOutgoing.parameterDomain) :
    logS F XR c p = realize (freeS F) (1 / XR) c p := by
  simp only [logS, realize, freeS, finitePrefix, fun t ↦ logE_eq_realize F XR c hXR (t, p.2) hp]

/-- On the physical band `logPi` is `realize freePi` at `δ = 1/X_R`. -/
theorem logPi_eq_realize (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (hXR : 0 < XR)
    (p : Point) (hp : p.2 ∈ HeatedOutgoing.parameterDomain) :
    logPi F XR c p = realize (freePi F) (1 / XR) c p := by
  simp only [logPi, realize, freePi, finitePrefix, fun t ↦ logE_eq_realize F XR c hXR (t, p.2) hp]

/-- Before the patch clock the compensated field is the clean field. -/
theorem logE_before_patch (F : Profile) {XR : ℝ} (hXR : 0 < XR) (c : ℝ → Coeff)
    {p : Point} (hp : p.1 ≤ OutgoingDilation.patchClock F) : logE F XR c p = F.logE p := by
  rw [logE, HeatedOutgoing.E_before_patch F XR c p.2 (XR * Real.exp p.1) hXR
    (mul_pos hXR (Real.exp_pos _))]
  · simp only [OutgoingDilation.E, OutgoingProfile.Profile.E,
      mul_div_cancel_left₀ _ hXR.ne', Real.log_exp, Prod.mk.eta]
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hp) hXR.le

/-- Along a witness, if a history `g` is `realize f` at `δ = 1/X_R` on the physical band, its
`η`-derivative within `[-1, 1]` is the parameter jet of `f` at the witness control. -/
private theorem parameter_derivative (F : Profile) {XR C : ℝ}
    (w : HeatedOutgoing.CompensationWitness F XR C) {f : Raw → ℝ} (hf : ContDiff ℝ ∞ f)
    {g : Point → ℝ} (hg : ∀ p : Point, p.2 ∈ HeatedOutgoing.parameterDomain →
      g p = realize f (1 / XR) w.coefficients p)
    {p : Point} (hp : p.2 ∈ HeatedOutgoing.parameterDomain) :
    derivWithin (fun eta ↦ g (p.1, eta)) HeatedOutgoing.parameterDomain p.2 =
      parameterJet f (controls F w p.2, p) := by
  rw [derivWithin_congr (fun eta heta ↦ hg (p.1, eta) heta) (hg p hp)]
  exact (parameterJet_hasDerivWithinAt hf
    ((w.smooth.differentiableOn (by simp) p.2 hp).hasDerivWithinAt) _ p.1).derivWithin
      (uniqueDiffOn_Icc (by norm_num) p.2 hp)

/-- The `y`-derivative of `logE` along a witness is the radial jet of `freeE` at its control. -/
private theorem logE_radial_derivative (F : Profile) {XR C : ℝ}
    (w : HeatedOutgoing.CompensationWitness F XR C) {p : Point}
    (hp : p.2 ∈ HeatedOutgoing.parameterDomain) :
    deriv (fun y ↦ logE F XR w.coefficients (y, p.2)) p.1 =
      radialJet (freeE F) (controls F w p.2, p) := by
  rw [funext fun y ↦ logE_eq_realize F XR w.coefficients w.radius_pos (y, p.2) hp]
  exact (radialJet_hasDerivAt (freeE_contDiff F) (controls F w p.2) p).deriv

/-- On the admissible window of a clean outgoing cone, the zero control lies in `regular`. -/
private theorem zero_regular (F : Profile) {anchor left : ℝ}
    (h : OutgoingCone.CleanOutgoingCone F.reset anchor left) (ha : 0 < anchor)
    {p : Point} (hp : p ∈ OutgoingCone.admissibleWindow F.data) : (0, p) ∈ regular F := by
  have hm := OutgoingCone.clean_admissible_source_positive F.reset h ha hp
  have he : value (freeE F) (0, p) = F.logE p := freeE_zero F p
  refine ⟨by rw [he]; exact (OutgoingHistories.E_pos F.reset p).ne', ?_, ?_⟩
  · intro hn
    have hz : familyQ F (0, p) = 0 := by simp only [familyQ, hn, zero_div]
    rw [familyQ_zero] at hz
    exact hm.1.ne' hz
  · intro hn
    have hz : familyA F (0, p) = 0 := by simp only [familyA, hn, zero_div]
    rw [familyA_zero] at hz
    exact hm.2.1.ne' hz

/-- The 18 observations: the values and jets of `E`, `I`, `S`, `Π` needed in (4.16), and the
normalized coordinates `Q_s`, `N_s`, `a`, `b_s`, `w`, `C`, `J`, `v_s` and the leading gap. -/
noncomputable def observations (F : Profile) (z : Control × Point) : Fin 18 → ℝ :=
  ![value (freeE F) z, radialJet (freeE F) z, parameterJet (freeE F) z,
    value (freeI F) z, parameterJet (freeI F) z,
    value (freeS F) z, parameterJet (freeS F) z,
    value (freePi F) z, parameterJet (freePi F) z,
    familyQ F z, familyN F z, familyA F z, familyB F z, familyR F z,
    familyC F z, familyJ F z, familyV F z, familyGap F z]

/-- The observations are smooth on `regular`. -/
theorem observations_contDiffOn (F : Profile) :
    ContDiffOn ℝ ∞ (observations F) (regular F) := by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i <;> dsimp only [observations, Matrix.cons_val_zero, Matrix.cons_val_succ]
  · exact (value_contDiff (freeE_contDiff F)).contDiffOn
  · exact (radialJet_contDiff (freeE_contDiff F)).contDiffOn
  · exact (parameterJet_contDiff (freeE_contDiff F)).contDiffOn
  · exact (value_contDiff (freeI_contDiff F)).contDiffOn
  · exact (parameterJet_contDiff (freeI_contDiff F)).contDiffOn
  · exact (value_contDiff (freeS_contDiff F)).contDiffOn
  · exact (parameterJet_contDiff (freeS_contDiff F)).contDiffOn
  · exact (value_contDiff (freePi_contDiff F)).contDiffOn
  · exact (parameterJet_contDiff (freePi_contDiff F)).contDiffOn
  · exact familyQ_contDiffOn F
  · exact (familyN_contDiff F).contDiffOn
  · exact familyA_contDiffOn F
  · exact familyB_contDiffOn F
  · exact familyR_contDiffOn F
  · exact familyC_contDiffOn F
  · exact familyJ_contDiffOn F
  · exact familyV_contDiffOn F
  · exact (contDiffOn_const.mul ((familyC_contDiffOn F).pow 2)).sub
      (((familyV_contDiffOn F).sub contDiffOn_const).mul ((familyJ_contDiffOn F).pow 2))

/-- There are `r, L` such that controls of norm `≤ r` keep the admissible window in `regular` and
move the observations by at most `L‖v‖`. -/
private theorem observations_estimate (F : Profile) {anchor left : ℝ}
    (h : OutgoingCone.CleanOutgoingCone F.reset anchor left) (ha : 0 < anchor) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ ∀ v : Control, ‖v‖ ≤ r →
      ∀ p ∈ OutgoingCone.admissibleWindow F.data, (v, p) ∈ regular F ∧
        ‖observations F (v, p) - observations F (0, p)‖ ≤ L * ‖v‖ := by
  apply compact_control_estimate (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (regular_isOpen F)
  · rintro ⟨v, p⟩ ⟨hv, hp⟩
    have hv' : v = 0 := hv
    subst v
    exact zero_regular F h ha hp
  · exact observations_contDiffOn F

/-- On the physical band `y ↦ logE(y, η)` is continuous. -/
theorem logE_continuous_radial (F : Profile) {XR : ℝ} (hXR : 0 < XR)
    (c : ℝ → Coeff) {eta : ℝ} (heta : eta ∈ HeatedOutgoing.parameterDomain) :
    Continuous (fun y ↦ logE F XR c (y, eta)) := by
  have hc : Continuous (fun y ↦ freeE F ((1 / XR, c eta), (y, eta))) :=
    (freeE_contDiff F).continuous.comp (continuous_const.prodMk
      (continuous_id.prodMk continuous_const))
  exact hc.congr (fun y ↦ (logE_eq_realize F XR c hXR (y, eta) heta).symm)

/-- `(1/2)∫_a^y E_cl² = Π(y) - Π(a)` for the clean pressure. -/
private theorem cleanPi_increment (F : Profile) (a y eta : ℝ) :
    (1 / 2 : ℝ) * ∫ t in a..y, F.logE (t, eta) ^ 2 =
      OutgoingHistories.Pi F.reset (y, eta) - OutgoingHistories.Pi F.reset (a, eta) := by
  have hc : Continuous (fun t ↦ F.logE (t, eta) ^ 2 / 2) :=
    ((F.logE_contDiff.continuous.comp (continuous_id.prodMk continuous_const)).pow 2).div_const 2
  have hd (t : ℝ) : HasDerivAt (fun y ↦ OutgoingHistories.Pi F.reset (y, eta))
      (F.logE (t, eta) ^ 2 / 2) t := OutgoingHistories.Pi_hasDerivAt F.reset (t, eta)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := y)
    (fun t _ ↦ hd t) (hc.intervalIntegrable a y)
  change (∫ t in a..y, F.logE (t, eta) ^ 2 / 2) = _ at hi
  rw [intervalIntegral.integral_div] at hi
  linarith

/-- The pressure `logPi` equals the canonical future integral `Π` of `HeatedOutgoing`; the proof
uses the exact three-row compensation. -/
theorem logPi_eq_canonical (F : Profile) {XR C : ℝ}
    (w : HeatedOutgoing.CompensationWitness F XR C) (p : Point)
    (hp : p.2 ∈ HeatedOutgoing.parameterDomain) :
    logPi F XR w.coefficients p =
      HeatedOutgoing.Pi F XR w.coefficients (XR * Real.exp p.1, p.2) := by
  let a := OutgoingDilation.patchClock F
  have hh := w.Pi_exp_primitive p.2 (Real.log XR + p.1) hp
  have hlog : Real.log (OutgoingDilation.patchRadius F XR) = Real.log XR + a := by
    rw [OutgoingDilation.patchRadius, OutgoingDilation.radius, Real.log_mul w.radius_pos.ne'
      (Real.exp_ne_zero _), Real.log_exp]
  have hbase : OutgoingDilation.Pi F XR (OutgoingDilation.patchRadius F XR, p.2) =
      OutgoingHistories.Pi F.reset (a, p.2) := by
    unfold OutgoingDilation.Pi OutgoingDilation.patchRadius OutgoingDilation.radius
    simp only [mul_div_cancel_left₀ _ w.radius_pos.ne', OutgoingProfile.Profile.Pi, Real.log_exp]
    rw [OutgoingHistories.Pi_eq_future_integral]
    rfl
  rw [Real.exp_add, Real.exp_log w.radius_pos, hlog, hbase] at hh
  have hs : (∫ t in (Real.log XR + a)..(Real.log XR + p.1),
      HeatedOutgoing.freeLogE F XR ((w.coefficients p.2, p.2), t) ^ 2) =
      ∫ t in a..p.1, logE F XR w.coefficients (t, p.2) ^ 2 := by
    rw [← intervalIntegral.integral_comp_add_left
      (fun t ↦ HeatedOutgoing.freeLogE F XR ((w.coefficients p.2, p.2), t) ^ 2) (Real.log XR)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [HeatedOutgoing.freeLogE_eq F XR w.coefficients p.2 _ hp,
      Real.exp_add, Real.exp_log w.radius_pos]
    rfl
  rw [hs] at hh
  have hclean := cleanPi_increment F a p.1 p.2
  have hheated : Continuous (fun t ↦ logE F XR w.coefficients (t, p.2) ^ 2) :=
    (logE_continuous_radial F w.radius_pos w.coefficients hp).pow 2
  have hcleanc : Continuous (fun t ↦ F.logE (t, p.2) ^ 2) :=
    (F.logE_contDiff.continuous.comp (continuous_id.prodMk continuous_const)).pow 2
  unfold logPi
  rw [intervalIntegral.integral_sub (hheated.intervalIntegrable _ _)
      (hcleanc.intervalIntegrable _ _)]
  dsimp only [a] at hh hclean
  linarith

/-- `Q_s` of the compensated field from the moment formula (4.16). Where `E = 0` the quotient is `0`
and `Q_s` takes the junk value `-W`. -/
noncomputable def Qs (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  -OutgoingHistories.W F.data F.amp p +
    ((1 - F.data.h) * logI F XR c p - axialExponent F.data.h * p.2 *
      derivWithin (fun eta ↦ logI F XR c (p.1, eta)) HeatedOutgoing.parameterDomain p.2 -
      coordinateFactor p.2 * OutgoingHistories.dEta (OutgoingHistories.J F.reset F.amp) p +
      2 * (F.data.h - axialExponent F.data.h) * p.2 * OutgoingHistories.J F.reset F.amp p) /
        (Real.exp (3 * p.1 / 2) * logE F XR c p)

/-- `N_s` of the compensated field from the moment formula (4.16). -/
noncomputable def Ns (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  -OutgoingHistories.W F.data F.amp p * F.logU p +
    axialExponent F.data.h * (OutgoingHistories.M F.data F.amp p -
      p.2 * OutgoingHistories.dEta (OutgoingHistories.M F.data F.amp) p) / Real.exp p.1 +
    (4 * F.data.h * p.2 * logS F XR c p - coordinateFactor p.2 *
      derivWithin (fun eta ↦ logS F XR c (p.1, eta)) HeatedOutgoing.parameterDomain p.2) /
        Real.exp p.1 + 4 * velocityExponent F.data.h * p.2 * logPi F XR c p -
      coordinateFactor p.2 * derivWithin (fun eta ↦ logPi F XR c (p.1, eta))
        HeatedOutgoing.parameterDomain p.2

/-- The radial coefficient `a = 1 - 2∂_y E/E`, with the junk value `1` where `E = 0`. -/
noncomputable def radialA (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  1 - 2 * deriv (fun y ↦ logE F XR c (y, p.2)) p.1 / logE F XR c p
/-- The coefficient `b_s = 2∂_y U/E`. -/
noncomputable def radialB (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  2 * OutgoingHistories.dY F.logU p / logE F XR c p
/-- The ratio `w = N_s/(E Q_s)`. -/
noncomputable def ratio (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  Ns F XR c p / (logE F XR c p * Qs F XR c p)
/-- The normalized pressure source `1 - b_s w/a`. -/
noncomputable def sourceC (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  1 - radialB F XR c p * ratio F XR c p / radialA F XR c p
/-- The normalized source `w + b_s/a`. -/
noncomputable def sourceJ (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  ratio F XR c p + radialB F XR c p / radialA F XR c p
/-- `v_s = a(1 + (b_s/a)²)`. -/
noncomputable def normalV (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  radialA F XR c p * (1 + (radialB F XR c p / radialA F XR c p) ^ 2)
/-- The leading gap `2C² - (v_s - 2)J²`. -/
noncomputable def leadingGap (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  2 * sourceC F XR c p ^ 2 - (normalV F XR c p - 2) * sourceJ F XR c p ^ 2

/-- Along a witness `Q_s = familyQ` at its control. -/
theorem Qs_eq_family (F : Profile) {XR C : ℝ} (w : HeatedOutgoing.CompensationWitness F XR C)
    {p : Point} (hp : p.2 ∈ HeatedOutgoing.parameterDomain) :
    Qs F XR w.coefficients p = familyQ F (controls F w p.2, p) := by
  have hE := w.positive p.2 (XR * Real.exp p.1) hp (mul_pos w.radius_pos (Real.exp_pos _))
  change 0 < logE F XR w.coefficients p at hE
  rw [logE_eq_realize F XR w.coefficients w.radius_pos p hp] at hE
  rw [Qs, parameter_derivative F w (freeI_contDiff F) (logI_eq_realize F XR _ w.radius_pos) hp,
    logI_eq_realize F XR w.coefficients w.radius_pos p hp,
    logE_eq_realize F XR w.coefficients w.radius_pos p hp]
  unfold familyQ angularNumerator
  change -OutgoingHistories.W F.data F.amp p + _ / _ = _
  have hne : value (freeE F) (controls F w p.2, p) ≠ 0 := hE.ne'
  change 0 < value (freeE F) (controls F w p.2, p) at hE
  change -OutgoingHistories.W F.data F.amp p + _ /
    (Real.exp (3 * p.1 / 2) * value (freeE F) (controls F w p.2, p)) = _
  rw [show realize (freeI F) (1 / XR) w.coefficients p =
    value (freeI F) (controls F w p.2, p) from rfl]
  field_simp [hne, Real.exp_ne_zero]

/-- Along a witness `N_s = familyN` at its control. -/
theorem Ns_eq_family (F : Profile) {XR C : ℝ} (w : HeatedOutgoing.CompensationWitness F XR C)
    {p : Point} (hp : p.2 ∈ HeatedOutgoing.parameterDomain) :
    Ns F XR w.coefficients p = familyN F (controls F w p.2, p) := by
  rw [Ns, parameter_derivative F w (freeS_contDiff F) (logS_eq_realize F XR _ w.radius_pos) hp,
    parameter_derivative F w (freePi_contDiff F) (logPi_eq_realize F XR _ w.radius_pos) hp,
    logS_eq_realize F XR w.coefficients w.radius_pos p hp,
    logPi_eq_realize F XR w.coefficients w.radius_pos p hp]
  rfl

/-- Along a witness `a = familyA` at its control. -/
theorem radialA_eq_family (F : Profile) {XR C : ℝ} (w : HeatedOutgoing.CompensationWitness F XR C)
    {p : Point} (hp : p.2 ∈ HeatedOutgoing.parameterDomain) :
    radialA F XR w.coefficients p = familyA F (controls F w p.2, p) := by
  have hE := w.positive p.2 (XR * Real.exp p.1) hp (mul_pos w.radius_pos (Real.exp_pos _))
  change 0 < logE F XR w.coefficients p at hE
  rw [logE_eq_realize F XR w.coefficients w.radius_pos p hp] at hE
  rw [radialA, logE_radial_derivative F w hp,
    logE_eq_realize F XR w.coefficients w.radius_pos p hp]
  change 1 - 2 * radialJet (freeE F) (controls F w p.2, p) /
    value (freeE F) (controls F w p.2, p) = _
  unfold familyA radialNumerator
  have hne : value (freeE F) (controls F w p.2, p) ≠ 0 := hE.ne'
  field_simp [hne]

/-- Along a witness the remaining normalized coordinates agree with their family versions. -/
private theorem normalized_eq_family (F : Profile) {XR C : ℝ}
    (w : HeatedOutgoing.CompensationWitness F XR C) {p : Point}
    (hp : p.2 ∈ HeatedOutgoing.parameterDomain) :
    radialB F XR w.coefficients p = familyB F (controls F w p.2, p) ∧
    ratio F XR w.coefficients p = familyR F (controls F w p.2, p) ∧
    sourceC F XR w.coefficients p = familyC F (controls F w p.2, p) ∧
    sourceJ F XR w.coefficients p = familyJ F (controls F w p.2, p) ∧
    normalV F XR w.coefficients p = familyV F (controls F w p.2, p) ∧
    leadingGap F XR w.coefficients p = familyGap F (controls F w p.2, p) := by
  have hb : radialB F XR w.coefficients p = familyB F (controls F w p.2, p) := by
    rw [radialB, logE_eq_realize F XR w.coefficients w.radius_pos p hp]
    rfl
  have hr : ratio F XR w.coefficients p = familyR F (controls F w p.2, p) := by
    rw [ratio, Ns_eq_family F w hp, Qs_eq_family F w hp,
      logE_eq_realize F XR w.coefficients w.radius_pos p hp]
    rfl
  have hc : sourceC F XR w.coefficients p = familyC F (controls F w p.2, p) := by
    rw [sourceC, hb, hr, radialA_eq_family F w hp]
    rfl
  have hj : sourceJ F XR w.coefficients p = familyJ F (controls F w p.2, p) := by
    rw [sourceJ, hb, hr, radialA_eq_family F w hp]
    rfl
  have hv : normalV F XR w.coefficients p = familyV F (controls F w p.2, p) := by
    rw [normalV, hb, radialA_eq_family F w hp]
    rfl
  refine ⟨hb, hr, hc, hj, hv, ?_⟩
  rw [leadingGap, hc, hj, hv]
  rfl

/-- The 18 observations of the compensated field along coefficients `c`. -/
noncomputable def compensatedObservations (F : Profile) (XR : ℝ) (c : ℝ → Coeff)
    (p : Point) : Fin 18 → ℝ :=
  ![logE F XR c p, deriv (fun y ↦ logE F XR c (y, p.2)) p.1,
    derivWithin (fun eta ↦ logE F XR c (p.1, eta)) HeatedOutgoing.parameterDomain p.2,
    logI F XR c p,
    derivWithin (fun eta ↦ logI F XR c (p.1, eta)) HeatedOutgoing.parameterDomain p.2,
    logS F XR c p,
    derivWithin (fun eta ↦ logS F XR c (p.1, eta)) HeatedOutgoing.parameterDomain p.2,
    logPi F XR c p,
    derivWithin (fun eta ↦ logPi F XR c (p.1, eta)) HeatedOutgoing.parameterDomain p.2,
    Qs F XR c p, Ns F XR c p, radialA F XR c p, radialB F XR c p, ratio F XR c p,
    sourceC F XR c p, sourceJ F XR c p, normalV F XR c p, leadingGap F XR c p]

/-- Along a witness the compensated observations are `observations` at its control. -/
private theorem compensatedObservations_eq (F : Profile) {XR C : ℝ}
    (w : HeatedOutgoing.CompensationWitness F XR C) {p : Point}
    (hp : p.2 ∈ HeatedOutgoing.parameterDomain) :
    compensatedObservations F XR w.coefficients p = observations F (controls F w p.2, p) := by
  obtain ⟨hb, hr, hc, hj, hv, hg⟩ := normalized_eq_family F w hp
  unfold compensatedObservations observations
  rw [logE_radial_derivative F w hp,
    parameter_derivative F w (freeE_contDiff F) (logE_eq_realize F XR _ w.radius_pos) hp,
    parameter_derivative F w (freeI_contDiff F) (logI_eq_realize F XR _ w.radius_pos) hp,
    parameter_derivative F w (freeS_contDiff F) (logS_eq_realize F XR _ w.radius_pos) hp,
    parameter_derivative F w (freePi_contDiff F) (logPi_eq_realize F XR _ w.radius_pos) hp,
    Qs_eq_family F w hp, Ns_eq_family F w hp,
    radialA_eq_family F w hp, hb, hr, hc, hj, hv, hg,
    logE_eq_realize F XR w.coefficients w.radius_pos p hp,
    logI_eq_realize F XR w.coefficients w.radius_pos p hp,
    logS_eq_realize F XR w.coefficients w.radius_pos p hp,
    logPi_eq_realize F XR w.coefficients w.radius_pos p hp]
  rfl

/-- If `X_R ≥ B/(ε e^{switchStart})`, then `B/switchRadius ≤ ε`. -/
private theorem div_switch_le (F : Profile) {B eps XR : ℝ} (heps : 0 < eps) (hXR : 0 < XR)
    (hlarge : B / (eps * Real.exp (HeatTailEdit.switchStart F.data)) ≤ XR) :
    B / OutgoingDilation.switchRadius F XR ≤ eps := by
  apply (div_le_iff₀ (OutgoingDilation.switchRadius_pos F XR hXR)).mpr
  have hh := (div_le_iff₀ (mul_pos heps (Real.exp_pos _))).mp hlarge
  change B ≤ eps * (XR * Real.exp (HeatTailEdit.switchStart F.data))
  nlinarith only [hh]

/-- The compensated observations differ from the clean ones by at most `B/switchRadius`. -/
private theorem compensatedObservations_bound (F : Profile) {anchor left : ℝ}
    (h : OutgoingCone.CleanOutgoingCone F.reset anchor left) (ha : 0 < anchor) (C : ℝ) :
    ∃ XR₀ B : ℝ, 0 < XR₀ ∧ 0 < B ∧ ∀ XR : ℝ, XR₀ ≤ XR →
      ∀ w : HeatedOutgoing.CompensationWitness F XR C,
      ∀ p ∈ OutgoingCone.admissibleWindow F.data, ∀ i : Fin 18,
        |compensatedObservations F XR w.coefficients p i - observations F (0, p) i| ≤
          B / OutgoingDilation.switchRadius F XR := by
  obtain ⟨r, L, hr, hL, he⟩ := observations_estimate F h ha
  let k := Real.exp (HeatTailEdit.switchStart F.data)
  let D := max k C
  have hk : 0 < k := Real.exp_pos _
  have hD : 0 < D := hk.trans_le (le_max_left _ _)
  refine ⟨D / (r * k), max 1 (L * D), div_pos hD (mul_pos hr hk),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro XR hXR w p hp i
  have hK := OutgoingDilation.switchRadius_pos F XR w.radius_pos
  have hsmall := div_switch_le F hr w.radius_pos hXR
  have hnorm := controls_norm F w hp.2
  have hob := (he (controls F w p.2) (hnorm.trans hsmall) p hp).2
  rw [compensatedObservations_eq F w hp.2]
  calc
    |observations F (controls F w p.2, p) i - observations F (0, p) i| ≤
        ‖observations F (controls F w p.2, p) - observations F (0, p)‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        (norm_le_pi_norm (observations F (controls F w p.2, p) - observations F (0, p)) i)
    _ ≤ L * (D / OutgoingDilation.switchRadius F XR) :=
      hob.trans (mul_le_mul_of_nonneg_left hnorm hL)
    _ ≤ max 1 (L * D) / OutgoingDilation.switchRadius F XR := by
      rw [← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right hK).mpr (le_max_right _ _)

/-- Uniform strict source margins for every sufficiently large physical
radius, with a bound for the two coordinates entering the finite-radius
quadratic test. All constants precede the radius and witness quantifiers. -/
private theorem compensated_source_margins (F : Profile) {anchor left : ℝ}
    (h : OutgoingCone.CleanOutgoingCone F.reset anchor left) (ha : 0 < anchor) (C : ℝ) :
    ∃ XR₀ m T : ℝ, 0 < XR₀ ∧ 0 < m ∧ 0 < T ∧ ∀ XR : ℝ, XR₀ ≤ XR →
      ∀ w : HeatedOutgoing.CompensationWitness F XR C,
      ∀ p ∈ OutgoingCone.admissibleWindow F.data,
        m ≤ Qs F XR w.coefficients p ∧ m ≤ radialA F XR w.coefficients p ∧
        m ≤ normalV F XR w.coefficients p - 2 ∧ m ≤ sourceC F XR w.coefficients p ∧
        m ≤ leadingGap F XR w.coefficients p ∧
        |sourceC F XR w.coefficients p| ≤ T ∧ |normalV F XR w.coefficients p| ≤ T := by
  obtain ⟨X₀, B, hX₀, _, hb⟩ := compensatedObservations_bound F h ha C
  obtain ⟨eps, heps, hm⟩ := OutgoingCone.clean_admissible_source_margins F.reset h ha
  have hc : ContinuousOn (fun p : Point ↦ observations F (0, p))
      (OutgoingCone.admissibleWindow F.data) :=
    (observations_contDiffOn F).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun p hp ↦ zero_regular F h ha hp)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  let err := min (eps / 2) 1
  have herr : 0 < err := lt_min (by positivity) zero_lt_one
  let X₁ := B / (err * Real.exp (HeatTailEdit.switchStart F.data))
  let T := max 1 (M + 1)
  refine ⟨max X₀ X₁, eps / 2, T, hX₀.trans_le (le_max_left _ _), by positivity,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro XR hXR w p hp
  have he := hb XR ((le_max_left _ _).trans hXR) w p hp
  have hsmall := div_switch_le F herr w.radius_pos ((le_max_right _ _).trans hXR)
  have herrs : ∀ i : Fin 18,
      |compensatedObservations F XR w.coefficients p i - observations F (0, p) i| ≤ err :=
    fun i ↦ (he i).trans hsmall
  have hq : |Qs F XR w.coefficients p - OutgoingHistories.Qs F.reset F.amp p| ≤ err := by
    simpa [compensatedObservations, observations] using herrs 9
  have ha' : |radialA F XR w.coefficients p - OutgoingEntranceCone.coneA F.reset p| ≤ err := by
    simpa [compensatedObservations, observations] using herrs 11
  have hv : |normalV F XR w.coefficients p - OutgoingCone.normalV F.reset F.amp p| ≤ err := by
    simpa [compensatedObservations, observations] using herrs 16
  have hc' : |sourceC F XR w.coefficients p - OutgoingCone.sourceC F.reset F.amp p| ≤ err := by
    simpa [compensatedObservations, observations] using herrs 14
  have hg : |leadingGap F XR w.coefficients p - OutgoingCone.leadingGap F.reset F.amp p| ≤ err := by
    simpa [compensatedObservations, observations] using herrs 17
  have hm' := hm p hp
  have herreps : err ≤ eps / 2 := min_le_left _ _
  have herrone : err ≤ 1 := min_le_right _ _
  have habs (i : Fin 18) : |observations F (0, p) i| ≤ M := by
    have hi := norm_le_pi_norm (observations F (0, p)) i
    exact hi.trans (hM p hp)
  have hCM : |OutgoingCone.sourceC F.reset F.amp p| ≤ M := by
    simpa [observations] using habs 14
  have hVM : |OutgoingCone.normalV F.reset F.amp p| ≤ M := by
    simpa [observations] using habs 16
  dsimp only [OutgoingProfile.Profile.amp] at hq hv hc' hg hCM hVM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [(abs_le.mp hq).1, hm'.1]
  · linarith [(abs_le.mp ha').1, hm'.2.1]
  · linarith [(abs_le.mp hv).1, hm'.2.2.1]
  · linarith [(abs_le.mp hc').1, hm'.2.2.2.1]
  · linarith [(abs_le.mp hg).1, hm'.2.2.2.2]
  · dsimp only [T]
    linarith [(abs_sub_abs_le_abs_sub _ _).trans hc', le_max_right (1 : ℝ) (M + 1)]
  · dsimp only [T]
    linarith [(abs_sub_abs_le_abs_sub _ _).trans hv, le_max_right (1 : ℝ) (M + 1)]

/-- The stress scale `X_R e^y Q_s/L(η)`. -/
noncomputable def stressScale (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  XR * Real.exp p.1 * Qs F XR c p / CoordinateAlgebra.L F.data.h p.2
/-- The normal pressure `P_c = stressScale·sourceC`. -/
noncomputable def normalP (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  stressScale F XR c p * sourceC F XR c p
/-- The normal source `J_c = stressScale·sourceJ`. -/
noncomputable def normalJ (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : ℝ :=
  stressScale F XR c p * sourceJ F XR c p

/-- The strict admissible cone `Q_s > 0`, `a > 0`, `v_s > 2`, `P_c > 2`, `v_s < coneBound(P_c, J_c)`
in the normalized stress coordinates of the clean outgoing theorem. -/
def TrueAt (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : Point) : Prop :=
  0 < Qs F XR c p ∧ 0 < radialA F XR c p ∧ 2 < normalV F XR c p ∧
  2 < normalP F XR c p ∧ normalV F XR c p <
      ConeAlgebra.coneBound (normalP F XR c p) (normalJ F XR c p)

/-- Compensation and the full switch-on interval preserve the strict admissible
cone. The outgoing profile, its reset and its axial amplitude remain fixed.
For each coefficient constant `C`, the radius threshold `XR₀` is uniform over all compensation
witnesses with that constant. -/
theorem preserves_admissible_cone (F : Profile) {anchor left : ℝ}
    (h : OutgoingCone.CleanOutgoingCone F.reset anchor left) (ha : 0 < anchor) (C : ℝ) :
    ∃ XR₀ : ℝ, 0 < XR₀ ∧ ∀ XR : ℝ, XR₀ ≤ XR →
      ∀ w : HeatedOutgoing.CompensationWitness F XR C,
      ∀ p ∈ OutgoingCone.admissibleWindow F.data, TrueAt F XR w.coefficients p := by
  obtain ⟨X₀, m, T, hX₀, hm, hT, hs⟩ := compensated_source_margins F h ha C
  let k := Real.exp F.data.core.holdStart
  have hk : 0 < k := Real.exp_pos _
  let B := 3 + T + 4 * T ^ 2
  let X₁ := B / (k * m ^ 2)
  refine ⟨max X₀ X₁, hX₀.trans_le (le_max_left _ _), ?_⟩
  intro XR hXR w p hp
  obtain ⟨hq, har, hv, hc, hg, hcT, hvT⟩ := hs XR ((le_max_left _ _).trans hXR) w p hp
  have hqpos := hm.trans_le hq
  have harpos := hm.trans_le har
  have hvpos : 2 < normalV F XR w.coefficients p := by linarith
  have hL : 0 < CoordinateAlgebra.L F.data.h p.2 := CoordinateAlgebra.L_pos
    F.data.h_pos.le F.data.h_lt_half
    ((sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr hp.2))
  have hL1 : CoordinateAlgebra.L F.data.h p.2 ≤ 1 := by
    unfold CoordinateAlgebra.L
    nlinarith [mul_nonneg F.data.h_pos.le (sq_nonneg p.2)]
  have hscale : 0 < stressScale F XR w.coefficients p :=
    div_pos (mul_pos (mul_pos w.radius_pos (Real.exp_pos _)) hqpos) hL
  have hlow : XR * k * m ≤ stressScale F XR w.coefficients p := by
    apply (le_div_iff₀ hL).mpr
    calc
      XR * k * m * CoordinateAlgebra.L F.data.h p.2 ≤ XR * k * m :=
        mul_le_of_le_one_right (mul_pos (mul_pos w.radius_pos hk) hm).le hL1
      _ ≤ XR * Real.exp p.1 * Qs F XR w.coefficients p := by
        have := w.radius_pos
        gcongr
        exact Real.exp_le_exp.mpr hp.1.1
  have hB : B ≤ stressScale F XR w.coefficients p * m := by
    have hh := (div_le_iff₀ (mul_pos hk (sq_pos_of_pos hm))).mp ((le_max_right _ _).trans hXR)
    linarith [mul_le_mul_of_nonneg_right hlow hm.le]
  have hpc : B ≤ normalP F XR w.coefficients p :=
    hB.trans (mul_le_mul_of_nonneg_left hc hscale.le)
  have hP : 2 < normalP F XR w.coefficients p := by nlinarith
  have hvc : normalV F XR w.coefficients p < normalP F XR w.coefficients p := by
    have hvT' := (le_abs_self _).trans hvT
    dsimp [B] at hpc
    nlinarith [sq_nonneg T]
  have hquad : 4 * sourceC F XR w.coefficients p * normalV F XR w.coefficients p <
      stressScale F XR w.coefficients p * leadingGap F XR w.coefficients p := by
    have hpT : sourceC F XR w.coefficients p * normalV F XR w.coefficients p ≤ T ^ 2 :=
      (mul_le_mul ((le_abs_self _).trans hcT) ((le_abs_self _).trans hvT) (by linarith)
        hT.le).trans_eq (sq T).symm
    have hgap := hB.trans (mul_le_mul_of_nonneg_left hg hscale.le)
    dsimp [B] at hgap
    nlinarith
  refine ⟨hqpos, harpos, hvpos, hP, ?_⟩
  exact ConeAlgebra.finite_amplitude_cone hscale hP hvc hquad

/-- If a continuous `f` is integrable on `(-∞, a]`, it is integrable on every `(-∞, y]`. -/
private theorem past_integrable_from {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ}
    (ha : IntegrableOn f (Iic a)) (y : ℝ) : IntegrableOn f (Iic y) := by
  by_cases h : a ≤ y
  · rw [← Iic_union_Ioc_eq_Iic h]
    exact ha.union hf.integrableOn_Ioc
  · exact ha.mono_set (Iic_subset_Iic.mpr (le_of_not_ge h))

/-- If `g = f` on `(-∞, a]`, then `∫_{-∞}^y g = ∫_{-∞}^y f + ∫_a^y (g - f)`. -/
private theorem past_integral_update {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a : ℝ} (ha : IntegrableOn f (Iic a)) (he : ∀ t ≤ a, g t = f t) (y : ℝ) :
    IntegrableOn g (Iic y) ∧ (∫ t in Iic y, g t) =
      (∫ t in Iic y, f t) + ∫ t in a..y, g t - f t := by
  have hga : IntegrableOn g (Iic a) :=
    ha.congr_fun (fun t ht ↦ (he t ht).symm) measurableSet_Iic
  have hgy := past_integrable_from hg hga y
  have hfy := past_integrable_from hf ha y
  have hbase : (∫ t in Iic a, g t) = ∫ t in Iic a, f t :=
    setIntegral_congr_fun measurableSet_Iic (fun t ht ↦ he t ht)
  have hfg := intervalIntegral.integral_Iic_sub_Iic ha hfy
  have hgg := intervalIntegral.integral_Iic_sub_Iic hga hgy
  refine ⟨hgy, ?_⟩
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable a y) (hf.intervalIntegrable a y)]
  linarith

/-- `logI` is the past integral `∫_{-∞}^y e^{3t/2} E dt`. -/
theorem logI_eq_past_integral (F : Profile) {XR : ℝ} (hXR : 0 < XR) (c : ℝ → Coeff)
    {eta : ℝ} (heta : eta ∈ HeatedOutgoing.parameterDomain) (y : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (3 * t / 2) * logE F XR c (t, eta)) (Iic y) ∧
    logI F XR c (y, eta) = ∫ t in Iic y, Real.exp (3 * t / 2) * logE F XR c (t, eta) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (3 * t / 2) * F.logE (t, eta)
  let g : ℝ → ℝ := fun t ↦ Real.exp (3 * t / 2) * logE F XR c (t, eta)
  have hex : Continuous (fun t : ℝ ↦ Real.exp (3 * t / 2)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)
  have hf : Continuous f := hex.mul
    (F.logE_contDiff.continuous.comp (continuous_id.prodMk continuous_const))
  have hg : Continuous g := hex.mul
    (logE_continuous_radial F hXR c heta)
  have hzero : IntegrableOn f (Iic (0 : ℝ)) := by
    have hh := (OutgoingHistories.angular_past F.reset eta).1
    simp only [OutgoingHistories.angularWeight_eq] at hh
    exact hh
  have hbefore : ∀ t ≤ OutgoingDilation.patchClock F, g t = f t := by
    intro t ht
    dsimp [f, g]
    rw [logE_before_patch F hXR c ht]
  have hh := past_integral_update hf hg
    (past_integrable_from hf hzero (OutgoingDilation.patchClock F)) hbefore y
  refine ⟨hh.1, ?_⟩
  rw [hh.2]
  unfold logI
  rw [OutgoingHistories.I_eq_integral]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp [f, g]
  ring

/-- `logS` is the past integral `∫_{-∞}^y e^t(U² - E²/2) dt`. -/
theorem logS_eq_past_integral (F : Profile) {XR : ℝ} (hXR : 0 < XR) (c : ℝ → Coeff)
    {eta : ℝ} (heta : eta ∈ HeatedOutgoing.parameterDomain) (y : ℝ) :
    IntegrableOn (fun t ↦ Real.exp t * (F.logU (t, eta) ^ 2 - logE F XR c (t, eta) ^ 2 / 2))
      (Iic y) ∧ logS F XR c (y, eta) =
        ∫ t in Iic y, Real.exp t * (F.logU (t, eta) ^ 2 - logE F XR c (t, eta) ^ 2 / 2) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp t * (F.logU (t, eta) ^ 2 - F.logE (t, eta) ^ 2 / 2)
  let g : ℝ → ℝ := fun t ↦ Real.exp t * (F.logU (t, eta) ^ 2 - logE F XR c (t, eta) ^ 2 / 2)
  have hu :=
      F.logU_contDiff.continuous.comp
        (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ ↦ eta)))
  have hf : Continuous f := Real.continuous_exp.mul ((hu.pow 2).sub
    (((F.logE_contDiff.continuous.comp (continuous_id.prodMk continuous_const)).pow 2).div_const 2))
  have hg : Continuous g := Real.continuous_exp.mul ((hu.pow 2).sub
    (((logE_continuous_radial F hXR c heta).pow 2).div_const 2))
  have hzero : IntegrableOn f (Iic (0 : ℝ)) := (OutgoingHistories.energy_past F.reset F.amp eta).1
  have hbefore : ∀ t ≤ OutgoingDilation.patchClock F, g t = f t := by
    intro t ht
    dsimp [f, g]
    rw [logE_before_patch F hXR c ht]
  have hh := past_integral_update hf hg
    (past_integrable_from hf hzero (OutgoingDilation.patchClock F)) hbefore y
  refine ⟨hh.1, ?_⟩
  rw [hh.2]
  unfold logS
  rw [OutgoingHistories.S_eq_integral F.reset F.amp_contDiff]
  have hi : (∫ t in OutgoingDilation.patchClock F..y, g t - f t) =
      -(1 / 2 : ℝ) * ∫ t in OutgoingDilation.patchClock F..y,
        Real.exp t * (logE F XR c (t, eta) ^ 2 - F.logE (t, eta) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [f, g]
    ring
  rw [hi]
  change (∫ t in Iic y, f t) - _ = (∫ t in Iic y, f t) + _
  ring

end NavierStokes.HeatSwitchCone
