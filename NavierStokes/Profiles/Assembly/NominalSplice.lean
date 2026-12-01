/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Outgoing.Dilation
public import NavierStokes.Profiles.Matching.ShapeTransition
public import NavierStokes.Profiles.Moments.ProfileMoments
public import NavierStokes.Profiles.Activation.TransitionRamp

/-!
# Splicing the natural axis profile into the outgoing profile

This is the joining step of the proof of the leading profile theorem in Section 4.6. The outgoing
schedule, angular reset, corrected amplitude and pressure datum are fixed first, and `AxisStage`
runs the natural-axis construction of Proposition B.2 with that datum and that `h`. The matching
radius comes from the same normalization, the shape of `U` is restored from `G_i` to `4η` in the
same physical radius, and the spliced prefix leaves a five-row moment debt. The correction of
Proposition B.8 is a fixed local inverse applied to that debt. `Controls` records the continuation
of Corollary B.10 together with the regular prefix integrals and the smooth gluing on the overlap.

## Main definitions

* `AxisStage`: the natural axis profile chosen for a fixed outgoing profile.
* `ResetSolver`: a smooth normalized inverse of the five-row moment map near zero.
* `Controls`: the scalar choices of the continuation of Corollary B.10.
* `Controls.baseProfiles`: the spliced profiles as a profile family on the prepared domain.

## Main results

* `resetSolver_exists`: the five-row normalized repair of Proposition B.8 exists.
* `eventually_matching_geometry`: every radius bound and separation test holds for large `C`.
* `Controls.U_smoothAt`, `Controls.E_smoothAt`, `Controls.f_smoothAt`: the physical profiles are
  smooth where the debt is small, as splices of smooth fields that agree on an overlap.
* `Controls.E_positive`: the physical azimuthal profile is positive where the debt is small.
* `Controls.physical_moments`: past `X_R e⁻⁵` the physical moments are the dilated outgoing
  moments.

The five-row debt of the join is computed in `NavierStokes.Profiles.Assembly.JoinDebt`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Theorem 4.6 (Section 4.6), Step 1: the join of the axis connection of Corollary B.10,
  with Proposition B.2 and the moment repair of Proposition B.8.
-/

public section

open NavierStokes.FiveProfileMoments (Coeff Debt)

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
open NavierStokes.OutgoingProfile

namespace NavierStokes.NominalProfile

/-- A point `(X, η)` of radius and parameter. -/
abbrev Point := ℝ × ℝ
/-- A scalar profile on radius and parameter. -/
abbrev Field := Point → ℝ

/-- The analytic axis data for the outgoing profile `F` and amplitude `j`: a normalization
margin, an analyticity radius, the analytic inputs and a lower bound for the axis scale. -/
structure AxisPreparation (F : Profile) (j : ℝ) where
  /-- The margin `δ` in the entrance normalization bound. -/
  delta : ℝ
  /-- The analyticity parameter `σ` of the axis inputs. -/
  sigma : ℝ
  /-- The entrance normalization margin is positive. -/
  delta_pos : 0 < delta
  /-- The axis analyticity parameter is positive. -/
  sigma_pos : 0 < sigma
  /-- The analytic inputs of the natural axis coefficients for the axis datum of `F`. -/
  inputs : NaturalAxisCoefficients.AnalyticInputs F.data.h j sigma F.axisDatum
  /-- The lower bound for the axis scale `Λ`. -/
  scaleBound : ℝ
  /-- The lower bound for the axis scale is positive. -/
  scaleBound_pos : 0 < scaleBound

/-- A natural entrance profile for `F`: the scale `Λ` is chosen above the prepared bound, then the
normalization `C` above the entrance normalization at that scale. -/
structure AxisStage (F : Profile) where
  /-- The axis amplitude `j`. -/
  j : ℝ
  /-- The height and axis amplitude satisfy the natural-axis smallness conditions. -/
  small : NaturalAxisData.SmallParameters F.data.h j
  /-- The analytic axis data for `F` and `j`. -/
  preparation : AxisPreparation F j
  /-- The axis scale `Λ`. -/
  scale : ℝ
  /-- The axis normalization `C`. -/
  normalization : ℝ
  /-- The chosen axis scale exceeds the preparation lower bound. -/
  scale_large : preparation.scaleBound ≤ scale
  /-- The normalization exceeds the natural-entrance threshold at the chosen scale. -/
  normalization_large :
    NaturalEntrance.entranceNormalization preparation.inputs scale preparation.delta ≤ normalization
  /-- The chosen natural entrance profile at scale `Λ` and normalization `C`. -/
  chosenNatural : NaturalEntrance.EntranceProfile preparation.inputs scale normalization

namespace AxisStage

variable {F : Profile} (A : AxisStage F)

/-- The axis scale `Λ` is positive. -/
theorem scale_pos : 0 < A.scale := A.preparation.scaleBound_pos.trans_le A.scale_large

/-- The axis normalization `C` is positive. -/
theorem normalization_pos : 0 < A.normalization :=
  (Real.exp_pos _).trans_le ((NaturalEntrance.entranceNormalization_ge A.preparation.inputs
    A.scale_pos A.preparation.delta_pos).trans A.normalization_large)

/-- The chosen natural entrance profile. -/
@[expose] noncomputable def natural :
    NaturalEntrance.EntranceProfile A.preparation.inputs A.scale A.normalization :=
  A.chosenNatural

/-- The reference path input built from the natural profile. -/
@[expose] noncomputable def referenceInput : ReferencePath.Input :=
  ReferencePath.Input.ofNatural A.scale_pos A.natural.profile.family

/-- The activation stocks built from the natural entrance profile with reference width `δ`. -/
@[expose] noncomputable def activation (δ : ℝ) (hδ : 0 < δ)
    (hδsmall : 2 * δ < ReferencePath.rampLimit) :
    TransitionRamp.StockReference ReferencePath.parameterInterval :=
  TransitionRamp.ofNatural A.natural.profile.family A.scale_pos A.small hδ hδsmall
    F.axisDatum_contDiff

end AxisStage

/-! ## Matching geometry: the radius is derived from the same normalization -/

/-- The holding radius `X_i = 110` of the shape transition. -/
@[expose] noncomputable def Xi : ℝ := 110
/-- The matching radius `X_R`, fixed by the normalization `C` and the pulse amplitude `P`. -/
@[expose] noncomputable def matchingRadius (F : Profile) (C : ℝ) : ℝ :=
  ShapeTransition.resetRadius Xi C F.data.core.P
/-- The joining fraction `e⁻⁵` of the matching radius. -/
@[expose] noncomputable def matchFraction : ℝ := Real.exp (-5)
/-- `X_i > 0`. -/
theorem Xi_pos : 0 < Xi := by norm_num [Xi]
/-- The matching radius is positive. -/
private theorem matchingRadius_pos (F : Profile) {C : ℝ} (hC : 0 < C) : 0 < matchingRadius F C :=
  mul_pos Xi_pos (pow_pos (mul_pos hC F.data.core.P_pos) 10)
/-- The joining fraction is positive. -/
theorem matchFraction_pos : 0 < matchFraction := Real.exp_pos _
/-- The joining fraction is below one. -/
theorem matchFraction_lt_one : matchFraction < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

/-- For all large `C`, `C` exceeds a given floor, the matching radius exceeds a given bound and
the shape separation at time `T` is below `e⁻⁸`. -/
theorem eventually_matching_geometry (F : Profile) (T radiusFloor normFloor : ℝ) :
    ∀ᶠ C : ℝ in atTop, 0 < C ∧ normFloor ≤ C ∧ radiusFloor < matchingRadius F C ∧
      ShapeTransition.separation T C F.data.core.P < Real.exp (-8) := by
  have matchingRadius_tendsto (F : Profile) : Tendsto (matchingRadius F) atTop atTop := by
    have hcp : Tendsto (fun C : ℝ ↦ C * F.data.core.P) atTop atTop :=
      (tendsto_mul_const_atTop_of_pos F.data.core.P_pos).mpr tendsto_id
    exact (tendsto_const_mul_atTop_of_pos Xi_pos).mpr
        ((tendsto_pow_atTop (by decide : 10 ≠ 0)).comp hcp)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop normFloor,
    (matchingRadius_tendsto F).eventually (eventually_gt_atTop radiusFloor),
    ShapeTransition.separation_eventually_before T F.data.core.P_pos (-8)] with C hC hn hr hs
  exact ⟨hC, hn, hr, hs⟩

/-- The correction interval `e⁻⁶ < x < e⁻⁵` of the five moment corrections. -/
@[expose] noncomputable def resetPatch : Core.PositiveInterval where
  left := Real.exp (-6)
  right := Real.exp (-5)
  left_pos := Real.exp_pos _
  ordered := Real.exp_lt_exp.mpr (by norm_num)

/-- The outgoing amplitude `P a(η)` of the ideal profile. -/
@[expose] noncomputable def idealAmplitude (F : Profile) (eta : ℝ) : ℝ :=
  F.data.core.P * OutgoingSchedule.shape eta
/-- The ideal axial profile `U = 4η`. -/
@[expose] noncomputable def idealU (eta : ℝ) : ℝ := 4 * eta
/-- The ideal azimuthal profile `P a(η) x^{1/10}`. -/
@[expose] noncomputable def idealE (F : Profile) (p : Point) : ℝ :=
  idealAmplitude F p.2 * p.1 ^ (1 / 10 : ℝ)

/-- The ideal amplitude is positive. -/
theorem idealAmplitude_pos (F : Profile) (eta : ℝ) : 0 < idealAmplitude F eta :=
  mul_pos F.data.core.P_pos (OutgoingSchedule.shape_pos eta)
/-- The ideal amplitude is smooth. -/
theorem idealAmplitude_smooth (F : Profile) : ContDiff ℝ ∞ (idealAmplitude F) :=
  contDiff_const.mul OutgoingSchedule.shape_contDiff
/-- The ideal axial profile is smooth. -/
theorem idealU_smooth : ContDiff ℝ ∞ idealU := contDiff_const.mul contDiff_id

/-- A smooth inverse of the normalized five-row moment map on a ball of debts, with a linear
bound and positive corrected profiles. -/
structure ResetSolver where
  /-- The inverse, sending a normalized debt to correction coefficients. -/
  solve : Coeff → Coeff
  /-- The radius of the ball of debts on which `solve` inverts the moment map. -/
  radius : ℝ
  /-- The constant in `‖solve q‖ ≤ bound * ‖q‖`. -/
  bound : ℝ
  /-- The ball on which the moment map is inverted has positive radius. -/
  radius_pos : 0 < radius
  /-- The linear bound for the moment-map inverse is positive. -/
  bound_pos : 0 < bound
  /-- The chosen moment-map inverse is smooth on its debt ball. -/
  smooth : ContDiffOn ℝ ∞ solve (Metric.ball 0 radius)
  /-- The normalized moment map of the correction coefficients recovers the input debt. -/
  equation : ∀ q ∈ Metric.ball (0 : Coeff) radius,
    FiveProfileMoments.normalizedMap resetPatch (1 / 10) (solve q) = q
  /-- The corrected power-law profile is positive at every positive radius. -/
  positive : ∀ q ∈ Metric.ball (0 : Coeff) radius, ∀ x : ℝ, 0 < x →
    0 < x ^ (1 / 10 : ℝ) + FiveProfileMoments.e resetPatch (solve q) x
  /-- The correction coefficients have norm at most a fixed multiple of the debt norm. -/
  norm_bound : ∀ q ∈ Metric.ball (0 : Coeff) radius, ‖solve q‖ ≤ bound * ‖q‖

/-- The five-row normalized repair of Proposition B.8 exists on the correction interval. -/
theorem resetSolver_exists : Nonempty ResetSolver := by
  obtain ⟨g, r, C, hr, hC, hg, -, he⟩ :=
    FiveProfileMoments.exists_normalized_repair resetPatch (1 / 10) FiveProfileMoments.good_initial
  exact ⟨⟨g, r, C, hr, hC, hg, fun q hq ↦ (he q hq).1,
    fun q hq ↦ (he q hq).2.2.2, fun q hq ↦ (he q hq).2.1⟩⟩

/-- The fixed normalized inverse. -/
@[expose] noncomputable def resetSolver : ResetSolver := Classical.choice resetSolver_exists

/-- The debt normalized by the ideal amplitude and axial profile. -/
@[expose] noncomputable def normalizedDebt (F : Profile) (debt : ℝ → Debt) (eta : ℝ) : Coeff :=
  FiveProfileMoments.normalizedDebt (idealAmplitude F eta) (idealU eta) (debt eta)

/-- The correction coefficients chosen by the inverse for a debt. -/
@[expose] noncomputable def resetCoefficients (F : Profile) (debt : ℝ → Debt) (eta : ℝ) : Coeff :=
  resetSolver.solve (normalizedDebt F debt eta)

/-- The normalized debt lies in the ball where the inverse is defined. -/
@[expose] def SmallDebt (F : Profile) (debt : ℝ → Debt) (eta : ℝ) : Prop :=
  ‖normalizedDebt F debt eta‖ < resetSolver.radius

/-- A small debt lies in the inverse's ball. -/
private theorem smallDebt_mem {F : Profile} {debt : ℝ → Debt} {eta : ℝ} (h : SmallDebt F debt eta) :
    normalizedDebt F debt eta ∈ Metric.ball (0 : Coeff) resetSolver.radius := by
  rw [Metric.mem_ball, dist_zero_right]
  exact h

/-! ## Row densities and compact edits -/

/-- The five row densities `U`, `√(2x) E`, `U √(2x) E`, `U² - E²/2` and `E²/(2x)`. -/
@[expose] noncomputable def density (U E : ℝ → ℝ) (x : ℝ) : Debt :=
  ![U x, Real.sqrt (2 * x) * E x, U x * Real.sqrt (2 * x) * E x,
    U x ^ 2 - E x ^ 2 / 2, E x ^ 2 / (2 * x)]

/-- The five moment rows `∫₀ʳ density` at a fixed parameter. -/
@[expose] noncomputable def moments (U E : Field) (r eta : ℝ) : Debt :=
  fun i ↦ ∫ x in Ioc 0 r, density (fun x ↦ U (x, eta)) (fun x ↦ E (x, eta)) x i

/-- The axial profile plus the five-row correction scaled by the ideal amplitude. -/
@[expose]
noncomputable def correctedU (F : Profile) (U : Field) (debt : ℝ → Debt) (p : Point) : ℝ :=
  U p + idealAmplitude F p.2 * FiveProfileMoments.u resetPatch (resetCoefficients F debt p.2) p.1
/-- The azimuthal profile plus the five-row correction scaled by the ideal amplitude. -/
@[expose]
noncomputable def correctedE (F : Profile) (E : Field) (debt : ℝ → Debt) (p : Point) : ℝ :=
  E p + idealAmplitude F p.2 * FiveProfileMoments.e resetPatch (resetCoefficients F debt p.2) p.1

/-- The correction changes nothing outside the correction interval. -/
private theorem corrected_unchanged (F : Profile) (U E : Field) (debt : ℝ → Debt) (p : Point)
    (hp : p.1 ∉ Ioo resetPatch.left resetPatch.right) :
    correctedU F U debt p = U p ∧ correctedE F E debt p = E p := by
  simp [correctedU, correctedE, FiveProfileMoments.u_zero_outside resetPatch _ hp,
    FiveProfileMoments.e_zero_outside resetPatch _ hp]

/-- On a profile equal to the ideal one on the correction interval, the corrected densities are the
old ones plus the physical correction densities. -/
private theorem corrected_density (F : Profile) (U E : Field) (debt : ℝ → Debt) (eta x : ℝ)
    (hU : ∀ x ∈ Ioo resetPatch.left resetPatch.right, U (x, eta) = idealU eta)
    (hE : ∀ x ∈ Ioo resetPatch.left resetPatch.right, E (x, eta) = idealE F (x, eta)) (i : Fin 5) :
    density (fun t ↦ correctedU F U debt (t, eta)) (fun t ↦ correctedE F E debt (t, eta)) x i =
      density (fun t ↦ U (t, eta)) (fun t ↦ E (t, eta)) x i +
        FiveProfileMoments.physicalDensity resetPatch (1 / 10)
          (idealAmplitude F eta) (idealU eta) (resetCoefficients F debt eta) x i := by
  have density_change (U E dU dE : ℝ → ℝ) (x : ℝ) (i : Fin 5) :
      density (fun t ↦ U t + dU t) (fun t ↦ E t + dE t) x i =
        density U E x i + FiveProfileMoments.profileChangeDensity U E dU dE x i := by
    fin_cases i <;> simp [density, FiveProfileMoments.profileChangeDensity] <;> ring
  unfold correctedU correctedE
  rw [density_change, FiveProfileMoments.local_profile_change resetPatch (1 / 10)
    (idealAmplitude F eta) (idealU eta) (resetCoefficients F debt eta) _ _ hU hE]

/-- The corrected prefix moments are the old moments plus the debt. -/
private theorem corrected_moments (F : Profile) (U E : Field) (debt : ℝ → Debt) (eta r : ℝ)
    (hr : resetPatch.right ≤ r) (hs : SmallDebt F debt eta)
    (hU : ∀ x ∈ Ioo resetPatch.left resetPatch.right, U (x, eta) = idealU eta)
    (hE : ∀ x ∈ Ioo resetPatch.left resetPatch.right, E (x, eta) = idealE F (x, eta))
    (hint : ∀ i : Fin 5, IntegrableOn
      (fun x ↦ density (fun t ↦ U (t, eta)) (fun t ↦ E (t, eta)) x i) (Ioc 0 r)) :
    moments (correctedU F U debt) (correctedE F E debt) r eta = moments U E r eta + debt eta := by
  have physicalDensity_integral_prefix (F : Profile) (debt : ℝ → Debt) (eta r : ℝ)
      (hr : resetPatch.right ≤ r) (i : Fin 5) :
      (∫ x in Ioc 0 r, FiveProfileMoments.physicalDensity resetPatch (1 / 10)
        (idealAmplitude F eta) (idealU eta) (resetCoefficients F debt eta) x i) =
        FiveProfileMoments.physicalMoments resetPatch (1 / 10)
          (idealAmplitude F eta) (idealU eta) (resetCoefficients F debt eta) i := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hpatch : x ∉ Ioo resetPatch.left resetPatch.right := by
      intro hp
      exact hx ⟨resetPatch.left_pos.trans hp.1, hp.2.le.trans hr⟩
    rw [FiveProfileMoments.physicalDensity_zero_outside resetPatch (1 / 10)
      (idealAmplitude F eta) (idealU eta) (resetCoefficients F debt eta) hpatch]
    rfl
  have resetCoefficients_equation (F : Profile) (debt : ℝ → Debt) (eta : ℝ)
      (hs : SmallDebt F debt eta) :
      FiveProfileMoments.physicalMoments resetPatch (1 / 10)
        (idealAmplitude F eta) (idealU eta) (resetCoefficients F debt eta) = debt eta := by
    rw [FiveProfileMoments.physicalMoments_eq resetPatch (1 / 10) _ _]
    rw [resetCoefficients, resetSolver.equation _ (smallDebt_mem hs)]
    exact FiveProfileMoments.physical_normalized_debt _ _ (idealAmplitude_pos F eta).ne' _
  ext i
  unfold moments
  simp_rw [corrected_density F U E debt eta _ hU hE i]
  rw [integral_add (hint i)
    ((FiveProfileMoments.physicalDensity_integrable resetPatch (1 / 10)
      (idealAmplitude F eta) (idealU eta) (idealAmplitude_pos F eta).ne'
      (resetCoefficients F debt eta) i).integrableOn),
    physicalDensity_integral_prefix F debt eta r hr]
  exact congrArg (fun z : Debt ↦ _ + z i) (resetCoefficients_equation F debt eta hs)

/-! ## Shape restoration in the same physical radius -/

/-- The axial profile switched from its old values to `4η` over `e⁻⁸ < X / X_R < e⁻⁷`. -/
noncomputable def restoredU (XR : ℝ) (old : Field) (p : Point) : ℝ :=
  let s := ShapeTransition.radialSwitch (XR * Real.exp (-8)) 1 p.1
  (1 - s) * old p + s * idealU p.2

/-- Before `X_R e⁻⁸` the restored profile keeps its old values. -/
theorem restoredU_before {XR X : ℝ} (hXR : 0 < XR)
    (hX : X ≤ XR * Real.exp (-8)) (old : Field) (eta : ℝ) :
    restoredU XR old (X, eta) = old (X, eta) := by
  simp only [restoredU, ShapeTransition.radialSwitch_zero
    (mul_pos hXR (Real.exp_pos _)) (by norm_num : (0 : ℝ) < 1) hX]
  ring

/-- The restored profile in the normalized radius `x = X / X_R`. -/
theorem restoredU_scaled {XR x : ℝ} (hXR : 0 < XR) (hx : 0 < x)
    (old : Field) (eta : ℝ) :
    restoredU XR old (XR * x, eta) =
      (1 - OutgoingSchedule.sigma (Real.log x + 8)) * old (XR * x, eta) +
        OutgoingSchedule.sigma (Real.log x + 8) * idealU eta := by
  have hdiv : XR * x / (XR * Real.exp (-8)) = x / Real.exp (-8) := by grind
  simp only [restoredU, ShapeTransition.radialSwitch_eq
    (mul_pos hXR (Real.exp_pos _)) (by norm_num : (0 : ℝ) < 1) (mul_pos hXR hx),
    hdiv, div_one, Real.log_div hx.ne' (Real.exp_pos _).ne', Real.log_exp, sub_neg_eq_add]

/-- The azimuthal profile in the normalized radius, with the shape transition applied. -/
@[expose] noncomputable def preparedE (F : Profile) (C T : ℝ) (li : ℝ → ℝ) (oldf : Field)
    (p : Point) : ℝ :=
  Real.sqrt (2 * (matchingRadius F C * p.1)) *
    ShapeTransition.shapeField Xi T li oldf (matchingRadius F C * p.1, p.2)

/-- The restored axial profile in the normalized radius. -/
@[expose] noncomputable def preparedU (F : Profile) (C : ℝ) (oldU : Field) (p : Point) : ℝ :=
  restoredU (matchingRadius F C) oldU (matchingRadius F C * p.1, p.2)

/-- Past the separation radius the prepared azimuthal profile is ideal. -/
theorem preparedE_ideal (F : Profile) {C T x : ℝ} (hC : 0 < C) (hT : 0 < T)
    (hx : ShapeTransition.separation T C F.data.core.P ≤ x)
    (li : ℝ → ℝ) (oldf : Field) (eta : ℝ)
    (hold : oldf (matchingRadius F C * x, eta) =
      C⁻¹ * Real.exp (Real.log (matchingRadius F C * x / Xi) / 10 + li eta) /
        Real.sqrt (2 * (matchingRadius F C * x))) :
    preparedE F C T li oldf (x, eta) = idealE F (x, eta) := by
  have separation_clock (F : Profile) {C T x : ℝ} (hC : 0 < C)
      (hx : ShapeTransition.separation T C F.data.core.P ≤ x) :
      T ≤ Real.log (matchingRadius F C * x / Xi) := by
    have hp := pow_pos (mul_pos hC F.data.core.P_pos) 10
    have hx0 := (ShapeTransition.separation_pos T hC F.data.core.P_pos).trans_le hx
    have hdiv : matchingRadius F C * x / Xi = (C * F.data.core.P) ^ 10 * x := by
      unfold matchingRadius ShapeTransition.resetRadius Xi
      ring
    rw [hdiv]
    apply (Real.le_log_iff_exp_le (mul_pos hp hx0)).mpr
    exact (div_le_iff₀ hp).mp hx |>.trans_eq (mul_comm _ _)
  have matching_clock (F : Profile) {C x : ℝ} (hC : 0 < C) (hx : 0 < x) :
      ShapeTransition.resetClock C F.data.core.P
        (Real.log (matchingRadius F C * x / Xi)) = Real.log x := by
    have hcp := mul_pos hC F.data.core.P_pos
    have hdiv : matchingRadius F C * x / Xi = (C * F.data.core.P) ^ 10 * x := by
      unfold matchingRadius ShapeTransition.resetRadius Xi
      ring
    rw [hdiv, Real.log_mul (pow_pos hcp 10).ne' hx.ne', Real.log_pow]
    unfold ShapeTransition.resetClock
    push_cast
    ring
  have hx0 := (ShapeTransition.separation_pos T hC F.data.core.P_pos).trans_le hx
  have hX := mul_pos (matchingRadius_pos F hC) hx0
  unfold preparedE
  rw [ShapeTransition.shapeField_eq_profile Xi_pos hC hT hX li oldf eta hold,
    mul_div_cancel₀ _ (Real.sqrt_pos.2 (mul_pos (by norm_num : (0 : ℝ) < 2) hX)).ne',
    ShapeTransition.angular_after_reset_clock hC F.data.core.P_pos hT
      (separation_clock F hC hx) li eta, matching_clock F hC hx0]
  simp only [ShapeTransition.idealAngular, idealE, idealAmplitude,
    Real.rpow_def_of_pos hx0]
  congr 1
  congr 1
  ring

/-- From `x = e⁻⁷` on the prepared axial profile is ideal. -/
private theorem preparedU_ideal (F : Profile) {C x : ℝ} (hC : 0 < C)
    (hx : Real.exp (-7) ≤ x) (oldU : Field) (eta : ℝ) :
    preparedU F C oldU (x, eta) = idealU eta := by
  have restoredU_after {XR x : ℝ} (hXR : 0 < XR) (hx : Real.exp (-7) ≤ x)
      (old : Field) (eta : ℝ) : restoredU XR old (XR * x, eta) = idealU eta := by
    have hx0 := (Real.exp_pos (-7)).trans_le hx
    have hlog : -7 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
    rw [restoredU_scaled hXR hx0 old eta,
      OutgoingSchedule.sigma_one (by linarith : 1 ≤ Real.log x + 8)]
    ring
  exact restoredU_after (matchingRadius_pos F hC) hx oldU eta

/-! ## Splicing and the five-row debt -/

/-- The inner field up to `r` and the outer field after it. -/
noncomputable def splice (r : ℝ) (inner outer : Field) (p : Point) : ℝ :=
  if p.1 ≤ r then inner p else outer p

/-- The splice is the inner field up to `r`. -/
theorem splice_inner {r : ℝ} (inner outer : Field) {p : Point} (hp : p.1 ≤ r) :
    splice r inner outer p = inner p := ite_eq_left hp

/-- The splice is the outer field after `r`. -/
private theorem splice_outer {r : ℝ} (inner outer : Field) {p : Point} (hp : r < p.1) :
    splice r inner outer p = outer p := ite_eq_right (not_le.mpr hp)

/-- The prepared axial profile spliced into the outgoing one at the joining fraction. -/
@[expose] noncomputable def baseU (F : Profile) (C : ℝ) (oldU : Field) : Field :=
  splice matchFraction (preparedU F C oldU) F.U
/-- The prepared azimuthal profile spliced into the outgoing one at the joining fraction. -/
@[expose] noncomputable def baseE (F : Profile) (C T : ℝ) (li : ℝ → ℝ) (oldf : Field) : Field :=
  splice matchFraction (preparedE F C T li oldf) F.E

/-- This is the discrepancy of the five histories at the join. -/
@[expose] noncomputable def matchDebt (F : Profile) (C T : ℝ) (li : ℝ → ℝ) (oldf oldU : Field)
    (eta : ℝ) : Debt :=
  moments F.U F.E matchFraction eta -
    moments (baseU F C oldU) (baseE F C T li oldf) matchFraction eta

/-- The spliced axial profile with the five-row correction of the join debt. -/
@[expose]
noncomputable def joinedU (F : Profile) (C T : ℝ) (li : ℝ → ℝ) (oldf oldU : Field) : Field :=
  correctedU F (baseU F C oldU) (matchDebt F C T li oldf oldU)
/-- The spliced azimuthal profile with the five-row correction of the join debt. -/
@[expose]
noncomputable def joinedE (F : Profile) (C T : ℝ) (li : ℝ → ℝ) (oldf oldU : Field) : Field :=
  correctedE F (baseE F C T li oldf) (matchDebt F C T li oldf oldU)

/-- On the correction interval the spliced axial profile is ideal. -/
theorem baseU_ideal (F : Profile) {C x : ℝ} (hC : 0 < C)
    (hx : x ∈ Ioo resetPatch.left resetPatch.right) (oldU : Field) (eta : ℝ) :
    baseU F C oldU (x, eta) = idealU eta := by
  rw [baseU, splice_inner _ _ hx.2.le]
  apply preparedU_ideal F hC _ oldU eta
  exact (Real.exp_le_exp.mpr (by norm_num : (-7 : ℝ) ≤ -6)).trans hx.1.le

/-- On the correction interval the spliced azimuthal profile is ideal. -/
theorem baseE_ideal (F : Profile) {C T : ℝ} (hC : 0 < C) (hT : 0 < T)
    (hsep : ShapeTransition.separation T C F.data.core.P ≤ Real.exp (-8))
    (li : ℝ → ℝ) (oldf : Field) (eta : ℝ)
    (hold : ∀ x ∈ Ioo resetPatch.left resetPatch.right,
      oldf (matchingRadius F C * x, eta) =
        C⁻¹ * Real.exp (Real.log (matchingRadius F C * x / Xi) / 10 + li eta) /
          Real.sqrt (2 * (matchingRadius F C * x))) :
    ∀ x ∈ Ioo resetPatch.left resetPatch.right,
      baseE F C T li oldf (x, eta) = idealE F (x, eta) := by
  intro x hx
  rw [baseE, splice_inner _ _ hx.2.le]
  exact preparedE_ideal F hC hT (hsep.trans
    ((Real.exp_le_exp.mpr (by norm_num : (-8 : ℝ) ≤ -6)).trans hx.1.le)) li oldf eta (hold x hx)

/-- At the joining fraction the joined profile has the ideal prefix moments. -/
private theorem joined_moments_at_match (F : Profile) {C T : ℝ} (hC : 0 < C) (hT : 0 < T)
    (hsep : ShapeTransition.separation T C F.data.core.P ≤ Real.exp (-8))
    (li : ℝ → ℝ) (oldf oldU : Field) (eta : ℝ)
    (hs : SmallDebt F (matchDebt F C T li oldf oldU) eta)
    (hold : ∀ x ∈ Ioo resetPatch.left resetPatch.right,
      oldf (matchingRadius F C * x, eta) =
        C⁻¹ * Real.exp (Real.log (matchingRadius F C * x / Xi) / 10 + li eta) /
          Real.sqrt (2 * (matchingRadius F C * x)))
    (hint : ∀ i : Fin 5, IntegrableOn (fun x ↦ density
      (fun t ↦ baseU F C oldU (t, eta)) (fun t ↦ baseE F C T li oldf (t, eta)) x i)
        (Ioc 0 matchFraction)) :
    moments (joinedU F C T li oldf oldU) (joinedE F C T li oldf oldU) matchFraction eta =
      moments F.U F.E matchFraction eta := by
  rw [joinedU, joinedE, corrected_moments F _ _ _ eta matchFraction le_rfl hs
    (fun x hx ↦ baseU_ideal F hC hx oldU eta) (baseE_ideal F hC hT hsep li oldf eta hold) hint]
  unfold matchDebt
  abel

/-- Past the joining fraction the joined profile is the outgoing profile. -/
private theorem joined_after_match (F : Profile) (C T : ℝ) (li : ℝ → ℝ) (oldf oldU : Field)
    {p : Point} (hp : matchFraction < p.1) :
    joinedU F C T li oldf oldU p = F.U p ∧ joinedE F C T li oldf oldU p = F.E p := by
  have hn : p.1 ∉ Ioo resetPatch.left resetPatch.right := fun h ↦ (not_le.mpr hp) h.2.le
  rcases corrected_unchanged F (baseU F C oldU) (baseE F C T li oldf)
    (matchDebt F C T li oldf oldU) p hn with ⟨hU, hE⟩
  exact ⟨hU.trans (splice_outer _ _ hp), hE.trans (splice_outer _ _ hp)⟩

/-- Equal moments at `a` and equal densities on `(a, r]` give equal moments at `r`. -/
theorem moments_propagate {U E V G : Field} {a r eta : ℝ} (har : a ≤ r)
    (hU : ∀ i : Fin 5, IntegrableOn
      (fun x ↦ density (fun t ↦ U (t, eta)) (fun t ↦ E (t, eta)) x i) (Ioc 0 r))
    (hV : ∀ i : Fin 5, IntegrableOn
      (fun x ↦ density (fun t ↦ V (t, eta)) (fun t ↦ G (t, eta)) x i) (Ioc 0 r))
    (head : moments U E a eta = moments V G a eta)
    (tail : ∀ x, a < x → U (x, eta) = V (x, eta) ∧ E (x, eta) = G (x, eta)) :
    moments U E r eta = moments V G r eta := by
  ext i
  unfold moments
  rw [← integral_inter_add_sdiff (t := Ioc 0 a) measurableSet_Ioc (hU i),
    ← integral_inter_add_sdiff (t := Ioc 0 a) measurableSet_Ioc (hV i),
    inter_eq_self_of_subset_right (Ioc_subset_Ioc_right har)]
  refine congrArg₂ (· + ·) (congrFun head i) <|
    setIntegral_congr_fun (measurableSet_Ioc.diff measurableSet_Ioc) fun x hx ↦ ?_
  obtain ⟨hUx, hEx⟩ := tail x (lt_of_not_ge fun h ↦ hx.2 ⟨hx.1.1, h⟩)
  simp only [density, hUx, hEx]

/-- The corrected densities are integrable when the old ones are. -/
theorem corrected_density_integrable (F : Profile) (U E : Field) (debt : ℝ → Debt)
    (eta r : ℝ)
    (hU : ∀ x ∈ Ioo resetPatch.left resetPatch.right, U (x, eta) = idealU eta)
    (hE : ∀ x ∈ Ioo resetPatch.left resetPatch.right, E (x, eta) = idealE F (x, eta))
    (hint : ∀ i : Fin 5, IntegrableOn
      (fun x ↦ density (fun t ↦ U (t, eta)) (fun t ↦ E (t, eta)) x i) (Ioc 0 r))
    (i : Fin 5) : IntegrableOn (fun x ↦ density
      (fun t ↦ correctedU F U debt (t, eta)) (fun t ↦ correctedE F E debt (t, eta)) x i)
        (Ioc 0 r) := by
  apply IntegrableOn.congr_fun
      ((hint i).add ((FiveProfileMoments.physicalDensity_integrable resetPatch (1 / 10)
    (idealAmplitude F eta) (idealU eta) (idealAmplitude_pos F eta).ne'
    (resetCoefficients F debt eta) i).integrableOn)) _ measurableSet_Ioc
  intro x _
  exact (corrected_density F U E debt eta x hU hE i).symm

/-- Past the joining fraction the joined profile has the ideal prefix moments. -/
private theorem joined_moments (F : Profile) {C T r : ℝ} (hC : 0 < C) (hT : 0 < T)
    (hr : matchFraction ≤ r)
    (hsep : ShapeTransition.separation T C F.data.core.P ≤ Real.exp (-8))
    (li : ℝ → ℝ) (oldf oldU : Field) (eta : ℝ)
    (hs : SmallDebt F (matchDebt F C T li oldf oldU) eta)
    (hold : ∀ x ∈ Ioo resetPatch.left resetPatch.right,
      oldf (matchingRadius F C * x, eta) =
        C⁻¹ * Real.exp (Real.log (matchingRadius F C * x / Xi) / 10 + li eta) /
          Real.sqrt (2 * (matchingRadius F C * x)))
    (hint : ∀ i : Fin 5, IntegrableOn (fun x ↦ density
      (fun t ↦ baseU F C oldU (t, eta)) (fun t ↦ baseE F C T li oldf (t, eta)) x i) (Ioc 0 r))
    (hout : ∀ i : Fin 5, IntegrableOn (fun x ↦ density
      (fun t ↦ F.U (t, eta)) (fun t ↦ F.E (t, eta)) x i) (Ioc 0 r)) :
    moments (joinedU F C T li oldf oldU) (joinedE F C T li oldf oldU) r eta =
      moments F.U F.E r eta := by
  apply moments_propagate hr
    (corrected_density_integrable F _ _ _ eta r (fun x hx ↦ baseU_ideal F hC hx oldU eta)
      (baseE_ideal F hC hT hsep li oldf eta hold) hint) hout
  · exact joined_moments_at_match F hC hT hsep li oldf oldU eta hs hold
      (fun i ↦ (hint i).mono_set (Ioc_subset_Ioc_right hr))
  · exact fun x hx ↦ joined_after_match F C T li oldf oldU hx

/-- Before the correction interval the joined profile is the prepared one. -/
theorem joined_before_patch (F : Profile) (C T : ℝ) (li : ℝ → ℝ) (oldf oldU : Field)
    {p : Point} (hp : p.1 ≤ resetPatch.left) :
    joinedU F C T li oldf oldU p = preparedU F C oldU p ∧
      joinedE F C T li oldf oldU p = preparedE F C T li oldf p := by
  have hn : p.1 ∉ Ioo resetPatch.left resetPatch.right := fun h ↦ (not_lt.mpr hp) h.1
  have hm : p.1 ≤ matchFraction := hp.trans resetPatch.ordered.le
  rcases corrected_unchanged F (baseU F C oldU) (baseE F C T li oldf)
    (matchDebt F C T li oldf oldU) p hn with ⟨hU, hE⟩
  exact ⟨hU.trans (splice_inner _ _ hm), hE.trans (splice_inner _ _ hm)⟩

/-! ## A concrete continuation of this axis witness -/

/-- The scalar clock choices of the continuation: the reference width, the activation time, `κ`,
the axial and angular widths and the shape time. -/
structure Controls {F : Profile} (A : AxisStage F) where
  /-- The reference width `δ` of the activation stocks. -/
  referenceWidth : ℝ
  /-- The activation reference width is positive. -/
  referenceWidth_pos : 0 < referenceWidth
  /-- Twice the reference width lies below the reference ramp limit. -/
  referenceWidth_small : 2 * referenceWidth < ReferencePath.rampLimit
  /-- The activation time `T`. -/
  activationTime : ℝ
  /-- The activation time is positive. -/
  activationTime_pos : 0 < activationTime
  /-- The activation time is no larger than the reference width. -/
  activationTime_le : activationTime ≤ referenceWidth
  /-- The cutoff parameter `κ` of the continued fields. -/
  kappa : ℝ
  /-- The continuation cutoff parameter is at most one. -/
  kappa_le_one : kappa ≤ 1
  /-- The width `w₁` of the axial slope cutoff. -/
  axialWidth : ℝ
  /-- The axial slope cutoff width is positive. -/
  axialWidth_pos : 0 < axialWidth
  /-- The width `w₂` of the angular interpolation. -/
  angularWidth : ℝ
  /-- The angular interpolation width is positive. -/
  angularWidth_pos : 0 < angularWidth
  /-- The reference width ends no later than the activation big time. -/
  before_big : referenceWidth ≤
    (A.activation referenceWidth referenceWidth_pos referenceWidth_small).bigTime
  /-- Both continuation widths fit before the activation final time. -/
  finish : (A.activation referenceWidth referenceWidth_pos referenceWidth_small).bigTime +
    axialWidth + angularWidth ≤
      (A.activation referenceWidth referenceWidth_pos referenceWidth_small).finalTime
  /-- The time of the shape transition that restores `U` to `4η`. -/
  shapeTime : ℝ
  /-- The shape-transition time is positive. -/
  shapeTime_pos : 0 < shapeTime

namespace Controls

variable {F : Profile} {A : AxisStage F} (c : Controls A)

/-- The activation stocks at the chosen reference width. -/
@[expose]
noncomputable def reference : TransitionRamp.StockReference ReferencePath.parameterInterval :=
  A.activation c.referenceWidth c.referenceWidth_pos c.referenceWidth_small

/-- The azimuthal seed: the natural profile continued through activation. -/
@[expose] noncomputable def seedF : Field :=
  c.reference.physicalF c.activationTime c.kappa c.axialWidth c.angularWidth
/-- The axial seed: the natural profile continued through activation. -/
@[expose] noncomputable def seedU : Field :=
  c.reference.physicalU c.activationTime c.kappa c.axialWidth
/-- The logarithmic shape of the seed at the end of the continuation. -/
@[expose] noncomputable def initialShape : ℝ → ℝ :=
  c.reference.endpointLog c.activationTime c.kappa c.axialWidth c.angularWidth A.normalization
/-- The axial value of the seed at the end of the continuation. -/
@[expose] noncomputable def initialAxial : ℝ → ℝ :=
  c.reference.endpointU c.activationTime c.kappa c.axialWidth

/-- The large time of the reference is positive. -/
theorem reference_before_big : 0 < c.reference.bigTime :=
  c.referenceWidth_pos.trans_le c.before_big
/-- The reference radius lies below `X_i = 110`. -/
private theorem radius_before_Xi : c.reference.radius0 < 110 :=
  (c.reference.radius0_lt_100 c.reference_before_big).trans (by norm_num)

/-- The azimuthal seed is smooth. -/
theorem seedF_smooth : ContDiffOn ℝ ∞ c.seedF A.referenceInput.radialDomain.carrier :=
  TransitionRamp.physicalF_smooth A.natural.profile.family A.scale_pos A.small
    c.referenceWidth_pos c.referenceWidth_small F.axisDatum_contDiff
    c.activationTime_pos c.before_big c.axialWidth_pos c.angularWidth_pos

/-- The axial seed is smooth. -/
theorem seedU_smooth : ContDiffOn ℝ ∞ c.seedU A.referenceInput.radialDomain.carrier :=
  TransitionRamp.physicalU_smooth A.natural.profile.family A.scale_pos A.small
    c.referenceWidth_pos c.referenceWidth_small F.axisDatum_contDiff
    c.activationTime_pos c.before_big c.axialWidth_pos c.angularWidth_pos

/-- The azimuthal seed is positive. -/
theorem seedF_positive {p : Point} (hη : p.2 ∈ ReferencePath.parameterInterval) (hX : 0 ≤ p.1) :
    0 < c.seedF p := by
  apply TransitionRamp.physicalF_positive A.natural.profile.family A.scale_pos A.small
    c.referenceWidth_pos c.referenceWidth_small F.axisDatum_contDiff
    c.activationTime c.kappa c.axialWidth c.angularWidth _ hX
  exact ⟨lt_of_lt_of_le (by norm_num) (mul_nonneg A.scale_pos.le hX), hη⟩

/-- Before `X = 4/Λ` the seeds are the natural profiles. -/
theorem seed_initial {p : Point} (hp : p.1 ≤ 4 / A.scale) :
    c.seedF p = A.natural.profile.family.f p ∧ c.seedU p = A.natural.profile.family.U p := by
  have activation_initial (δ : ℝ) (hδ : 0 < δ)
      (hδsmall : 2 * δ < ReferencePath.rampLimit) (T κ w₁ w₂ : ℝ) {p : Point}
      (hp : p.1 ≤ 4 / A.scale) :
      (A.activation δ hδ hδsmall).physicalF T κ w₁ w₂ p = A.natural.profile.family.f p ∧
        (A.activation δ hδ hδsmall).physicalU T κ w₁ p = A.natural.profile.family.U p := by
    constructor
    · rw [TransitionRamp.StockReference.physicalF_before _ _ _ _ _ hp]
      exact A.referenceInput.refF_eq_natural_initial δ hp
    · rw [TransitionRamp.StockReference.physicalU_before _ _ _ _ hp]
      exact A.referenceInput.refU_eq_natural_initial δ hp
  exact activation_initial c.referenceWidth c.referenceWidth_pos c.referenceWidth_small
    c.activationTime c.kappa c.axialWidth c.angularWidth hp

/-- Before the reference width the seeds are the activation profiles. -/
theorem seed_activation {p : Point} (hη : p.2 ∈ ReferencePath.parameterInterval)
    (hp : p.1 ≤ (4 / A.scale) * Real.exp c.referenceWidth) :
    c.seedF p = StressActivation.FromReference.f A.referenceInput
      c.activationTime c.kappa c.referenceWidth p ∧
    c.seedU p = StressActivation.FromReference.U A.referenceInput
      c.activationTime c.kappa c.referenceWidth p :=
  TransitionRamp.physical_fields_eq_activation A.natural.profile.family A.scale_pos A.small
    c.referenceWidth_pos c.referenceWidth_small F.axisDatum_contDiff
    c.activationTime_pos c.before_big c.axialWidth_pos c.angularWidth_pos hη hp

/-- The final shape is smooth in the parameter. -/
theorem initialShape_smooth : ContDiffOn ℝ ∞ c.initialShape ReferencePath.parameterInterval :=
  c.reference.endpointLog_smooth ReferencePath.parameterInterval_open _ _ _ _ _

/-- The final axial value is smooth in the parameter. -/
theorem initialAxial_smooth : ContDiffOn ℝ ∞ c.initialAxial ReferencePath.parameterInterval :=
  c.reference.endpointU_smooth ReferencePath.parameterInterval_open _ _ _

/-- From `X_i` on the azimuthal seed is the held power profile. -/
theorem seedF_held {X eta : ℝ} (hX : Xi ≤ X) (hη : eta ∈ ReferencePath.parameterInterval) :
    c.seedF (X, eta) = A.normalization⁻¹ *
      Real.exp (Real.log (X / Xi) / 10 + c.initialShape eta) / Real.sqrt (2 * X) :=
  c.reference.physicalF_held ReferencePath.parameterInterval_open c.angularWidth_pos c.finish
    c.radius_before_Xi A.normalization_pos hX hη

/-- From `X_i` on the axial seed is held constant in `X`. -/
theorem seedU_held {X eta : ℝ} (hX : Xi ≤ X) :
    c.seedU (X, eta) = c.initialAxial eta :=
  c.reference.physicalU_held c.axialWidth_pos
    (by
      have hf : c.reference.bigTime + c.axialWidth + c.angularWidth ≤ c.reference.finalTime :=
          c.finish
      linarith [c.angularWidth_pos]) c.radius_before_Xi hX

/-- The nominal fields are functions of the stock-controlled seed. -/
@[expose] noncomputable def debt : ℝ → Debt :=
  matchDebt F A.normalization c.shapeTime c.initialShape c.seedF c.seedU
/-- The joined azimuthal profile in the normalized radius. -/
@[expose] noncomputable def normalizedE : Field :=
  joinedE F A.normalization c.shapeTime c.initialShape c.seedF c.seedU
/-- The joined axial profile in the normalized radius. -/
@[expose] noncomputable def normalizedU : Field :=
  joinedU F A.normalization c.shapeTime c.initialShape c.seedF c.seedU
/-- The matching radius `X_R` of this normalization. -/
@[expose] noncomputable def radius (_c : Controls A) : ℝ := matchingRadius F A.normalization
/-- The joined azimuthal profile `E` in the physical radius. -/
@[expose] noncomputable def E (p : Point) : ℝ := c.normalizedE (p.1 / c.radius, p.2)
/-- The joined axial profile `U` in the physical radius. -/
@[expose] noncomputable def U (p : Point) : ℝ := c.normalizedU (p.1 / c.radius, p.2)

/-- The matching radius is positive. -/
theorem radius_pos : 0 < c.radius := matchingRadius_pos F A.normalization_pos

/-- The separation radius of the shape transition. -/
@[expose] noncomputable def separation : ℝ :=
    ShapeTransition.separation c.shapeTime A.normalization F.data.core.P

/-- The separation radius is positive. -/
theorem separation_pos : 0 < c.separation :=
  ShapeTransition.separation_pos c.shapeTime A.normalization_pos F.data.core.P_pos

/-- Past `X_R e⁻⁵` the physical profiles are the dilated outgoing ones. -/
theorem physical_after_match {p : Point} (hp : c.radius * matchFraction < p.1) :
    c.U p = OutgoingDilation.U F c.radius p ∧ c.E p = OutgoingDilation.E F c.radius p := by
  have normalized_after_match {p : Point} (hp : matchFraction < p.1) :
      c.normalizedU p = F.U p ∧ c.normalizedE p = F.E p :=
    joined_after_match F A.normalization c.shapeTime c.initialShape c.seedF c.seedU hp
  exact normalized_after_match ((lt_div_iff₀ c.radius_pos).mpr (by simpa only [mul_comm] using hp))

/-- Past the separation radius the physical radius exceeds `X_i`. -/
theorem shape_clock_after_Xi {x : ℝ}
    (hx : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ x) :
    Xi ≤ c.radius * x := by
  have he : 1 ≤ Real.exp c.shapeTime := Real.one_le_exp_iff.mpr c.shapeTime_pos.le
  have hs : c.radius * ShapeTransition.separation c.shapeTime A.normalization F.data.core.P =
      Xi * Real.exp c.shapeTime :=
    ShapeTransition.resetRadius_mul_separation Xi c.shapeTime A.normalization F.data.core.P
      (mul_pos A.normalization_pos F.data.core.P_pos).ne'
  calc
    Xi ≤ Xi * Real.exp c.shapeTime := le_mul_of_one_le_right Xi_pos.le he
    _ = c.radius * ShapeTransition.separation c.shapeTime A.normalization F.data.core.P := hs.symm
    _ ≤ c.radius * x := mul_le_mul_of_nonneg_left hx c.radius_pos.le

/-- On the correction interval the azimuthal seed is the held power profile. -/
theorem held_on_patch
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ Real.exp (-8))
    {eta : ℝ} (hη : eta ∈ ReferencePath.parameterInterval) :
    ∀ x ∈ Ioo resetPatch.left resetPatch.right,
      c.seedF (c.radius * x, eta) = A.normalization⁻¹ *
        Real.exp (Real.log (c.radius * x / Xi) / 10 + c.initialShape eta) /
          Real.sqrt (2 * (c.radius * x)) := by
  intro x hx
  apply c.seedF_held _ hη
  exact c.shape_clock_after_Xi (hsep.trans
    ((Real.exp_le_exp.mpr (by norm_num : (-8 : ℝ) ≤ -6)).trans hx.1.le))

/-- Up to `X_i` the physical profiles are the seeds. -/
theorem physical_before_Xi
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ Real.exp (-8))
    {p : Point} (hp : p.1 ≤ Xi) :
    c.U p = c.seedU p ∧ c.E p = Real.sqrt (2 * p.1) * c.seedF p := by
  have hi : Xi ≤ c.radius * Real.exp (-8) := c.shape_clock_after_Xi hsep
  have hx : p.1 / c.radius ≤ Real.exp (-8) := (div_le_iff₀ c.radius_pos).mpr
    (by simpa only [mul_comm] using hp.trans hi)
  have hb : p.1 / c.radius ≤ resetPatch.left := hx.trans
    (Real.exp_le_exp.mpr (by norm_num : (-8 : ℝ) ≤ -6))
  obtain ⟨hU, hE⟩ := joined_before_patch F A.normalization c.shapeTime c.initialShape c.seedF
    c.seedU (p := (p.1 / c.radius, p.2)) hb
  have hR : c.radius * (p.1 / c.radius) = p.1 := mul_div_cancel₀ _ c.radius_pos.ne'
  refine ⟨hU.trans ?_, hE.trans ?_⟩
  · change restoredU c.radius c.seedU (c.radius * (p.1 / c.radius), p.2) = _
    rw [hR, restoredU_before c.radius_pos (hp.trans hi)]
  · change Real.sqrt (2 * (c.radius * (p.1 / c.radius))) *
      ShapeTransition.shapeField Xi c.shapeTime c.initialShape c.seedF
        (c.radius * (p.1 / c.radius), p.2) = _
    rw [hR, ShapeTransition.shapeField_before Xi_pos c.shapeTime_pos hp]

/-- The normalized azimuthal profile `f = E / √(2X)`, the seed up to `X_i`. -/
@[expose] noncomputable def f (p : Point) : ℝ :=
  if p.1 ≤ Xi then c.seedF p else c.E p / Real.sqrt (2 * p.1)

/-- Up to `X_i` the normalized azimuthal profile is the seed. -/
theorem f_before_Xi {p : Point} (hp : p.1 ≤ Xi) : c.f p = c.seedF p := ite_eq_left hp

/-- `E = √(2X) f` for `X > 0`. -/
theorem E_eq_sqrt_mul_f (hsep : c.separation ≤ Real.exp (-8)) {p : Point} (hX : 0 < p.1) :
    c.E p = Real.sqrt (2 * p.1) * c.f p := by
  by_cases hp : p.1 ≤ Xi
  · rw [c.f_before_Xi hp]
    exact (c.physical_before_Xi hsep hp).2
  · rw [f, ite_eq_right hp, mul_div_cancel₀ _
      (Real.sqrt_pos.2 (mul_pos (by norm_num : (0 : ℝ) < 2) hX)).ne']

end Controls

/-! ## Regular parameter-dependent prefix integrals -/

/-- A radial domain dilated by `R`. -/
noncomputable def scaledDomain (D : ProfileHistories.RadialDomain) (R : ℝ) :
    ProfileHistories.RadialDomain where
  carrier := {p | (R * p.1, p.2) ∈ D.carrier}
  isOpen := D.isOpen.preimage ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  scale_mem := by
    intro p hp t ht
    have hs := D.scale_mem (R * p.1, p.2) hp t ht
    change (R * (t * p.1), p.2) ∈ D.carrier
    simpa only [mul_left_comm R t] using hs

/-- The five row densities of a profile family in regular form, smooth up to the axis. -/
@[expose] noncomputable def regularDensity {D : ProfileHistories.RadialDomain}
    (P : ProfileHistories.Profiles D) (p : Point) : Debt :=
  ![P.U p, P.H p, P.transportDensity p, P.energyDensity p, P.f p ^ 2]

/-- The regular densities are smooth on the domain. -/
private theorem regularDensity_smooth {D : ProfileHistories.RadialDomain}
    (P : ProfileHistories.Profiles D) (i : Fin 5) :
    ContDiffOn ℝ ∞ (fun p ↦ regularDensity P p i) D.carrier := by
  fin_cases i
  · exact P.U_smooth
  · exact P.H_smooth
  · exact P.transportDensity_smooth
  · exact P.energyDensity_smooth
  · exact P.f_smooth.pow 2

/-- For `x > 0` the row densities equal the regular densities. -/
theorem regularDensity_eq {D : ProfileHistories.RadialDomain}
    (P : ProfileHistories.Profiles D) {x : ℝ} (hx : 0 < x) (eta : ℝ) :
    density (fun t ↦ P.U (t, eta)) (fun t ↦ P.E (t, eta)) x = regularDensity P (x, eta) := by
  ext i
  fin_cases i
  · rfl
  · change Real.sqrt (2 * x) * (Real.sqrt (2 * x) * P.f (x, eta)) = 2 * x * P.f (x, eta)
    rw [← mul_assoc, Real.mul_self_sqrt (show 0 ≤ 2 * x by positivity)]
  · change P.U (x, eta) * Real.sqrt (2 * x) * (Real.sqrt (2 * x) * P.f (x, eta)) =
      P.U (x, eta) * (2 * x * P.f (x, eta))
    calc
      _ = (Real.sqrt (2 * x) * Real.sqrt (2 * x)) * (P.U (x, eta) * P.f (x, eta)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (show 0 ≤ 2 * x by positivity)]; ring
  · change P.U (x, eta) ^ 2 - (Real.sqrt (2 * x) * P.f (x, eta)) ^ 2 / 2 =
      P.U (x, eta) ^ 2 - x * P.f (x, eta) ^ 2
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ 2 * x by positivity)]
    ring
  · change (Real.sqrt (2 * x) * P.f (x, eta)) ^ 2 / (2 * x) = P.f (x, eta) ^ 2
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ 2 * x by positivity),
      mul_div_cancel_left₀ _ (show 2 * x ≠ 0 by positivity)]

/-- The regular densities are integrable on each prefix. -/
theorem regularDensity_integrable {D : ProfileHistories.RadialDomain}
    (P : ProfileHistories.Profiles D) {r eta : ℝ} (hp : (r, eta) ∈ D.carrier) (i : Fin 5) :
    IntegrableOn (fun x ↦ regularDensity P (x, eta) i) (Ioc 0 r) :=
  (ProfileHistories.radial_slice_intervalIntegrable D (regularDensity_smooth P i) hp).1

namespace Controls

variable {F : Profile} {A : AxisStage F} (c : Controls A)

/-- The azimuthal seed after the shape transition at `X_i`. -/
@[expose] noncomputable def shapedF : Field :=
  ShapeTransition.shapeField Xi c.shapeTime c.initialShape c.seedF

/-- The shaped azimuthal seed is smooth. -/
theorem shapedF_smooth : ContDiffOn ℝ ∞ c.shapedF A.referenceInput.radialDomain.carrier := by
  apply c.seedF_smooth.mul
  apply ContDiffOn.exp
  apply ContDiffOn.mul
  · exact ((ShapeTransition.radialSwitch_contDiff Xi_pos c.shapeTime_pos).comp
      contDiff_fst).contDiffOn
  · exact (ShapeTransition.logShape_contDiff.comp contDiff_snd).contDiffOn.sub
      (c.initialShape_smooth.comp contDiffOn_snd (fun _ hp ↦ hp.2))

/-- The restored axial seed is smooth. -/
private theorem restored_seed_smooth :
    ContDiffOn ℝ ∞ (restoredU c.radius c.seedU) A.referenceInput.radialDomain.carrier := by
  have hs : ContDiff ℝ ∞ (fun p : Point ↦
      ShapeTransition.radialSwitch (c.radius * Real.exp (-8)) 1 p.1) :=
    (ShapeTransition.radialSwitch_contDiff (mul_pos c.radius_pos (Real.exp_pos _))
      (by norm_num)).comp contDiff_fst
  exact ((contDiffOn_const.sub hs.contDiffOn).mul c.seedU_smooth).add
    (hs.contDiffOn.mul (idealU_smooth.comp contDiff_snd).contDiffOn)

/-- The reference domain dilated to the normalized radius. -/
noncomputable def preparedDomain : ProfileHistories.RadialDomain :=
  scaledDomain A.referenceInput.radialDomain c.radius

/-- The prepared domain contains every point with `X ≥ 0` in the parameter interval. -/
private theorem preparedDomain_nonnegative {p : Point} (hX : 0 ≤ p.1)
    (hη : p.2 ∈ ReferencePath.parameterInterval) : p ∈ c.preparedDomain.carrier :=
  ⟨lt_of_lt_of_le (by norm_num) (mul_nonneg A.scale_pos.le (mul_nonneg c.radius_pos.le hX)), hη⟩

/-- The prepared profiles as a profile family on the prepared domain. -/
noncomputable def preparedProfiles : ProfileHistories.Profiles c.preparedDomain where
  f := fun p ↦ Real.sqrt c.radius * c.shapedF (c.radius * p.1, p.2)
  U := preparedU F A.normalization c.seedU
  f_smooth := contDiffOn_const.mul (c.shapedF_smooth.comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hp ↦ hp))
  U_smooth := c.restored_seed_smooth.comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hp ↦ hp)
  pressure0 := F.axisDatum
  pressure0_smooth := fun _ _ ↦ F.axisDatum_contDiff.contDiffAt

/-- The azimuthal profile of the prepared family for `X > 0`. -/
private theorem preparedProfiles_E {p : Point} :
    c.preparedProfiles.E p = preparedE F A.normalization c.shapeTime c.initialShape c.seedF p := by
  change Real.sqrt (2 * p.1) *
    (Real.sqrt c.radius * c.shapedF (c.radius * p.1, p.2)) =
      Real.sqrt (2 * (c.radius * p.1)) * c.shapedF (c.radius * p.1, p.2)
  rw [← mul_assoc, ← Real.sqrt_mul' _ c.radius_pos.le]
  congr 2
  ring

/-- Up to the joining fraction the spliced densities are the prepared regular densities. -/
private theorem base_density_before {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) matchFraction) (eta : ℝ) :
    density (fun t ↦ baseU F A.normalization c.seedU (t, eta))
      (fun t ↦ baseE F A.normalization c.shapeTime c.initialShape c.seedF (t, eta)) x =
        regularDensity c.preparedProfiles (x, eta) := by
  have hU : baseU F A.normalization c.seedU (x, eta) = c.preparedProfiles.U (x, eta) :=
    splice_inner _ _ hx.2
  have hE : baseE F A.normalization c.shapeTime c.initialShape c.seedF (x, eta) =
      c.preparedProfiles.E (x, eta) :=
    (splice_inner _ _ hx.2).trans c.preparedProfiles_E.symm
  calc
    _ = density (fun t ↦ c.preparedProfiles.U (t, eta))
        (fun t ↦ c.preparedProfiles.E (t, eta)) x := by simp only [density, hU, hE]
    _ = _ := regularDensity_eq c.preparedProfiles hx.1 eta

end Controls

/-- The closed-form prefix moments of the ideal profile. -/
noncomputable def idealPrefixRows (F : Profile) (r eta : ℝ) : Debt :=
  let a := idealAmplitude F eta
  let u := idealU eta
  let c0 := ∫ _x in Ioc (0 : ℝ) r, (1 : ℝ)
  let c1 := ∫ x in Ioc (0 : ℝ) r, Real.sqrt (2 * x) * x ^ (1 / 10 : ℝ)
  let c2 := ∫ x in Ioc (0 : ℝ) r, (x ^ (1 / 10 : ℝ)) ^ 2
  let c3 := ∫ x in Ioc (0 : ℝ) r, (x ^ (1 / 10 : ℝ)) ^ 2 / x
  ![u * c0, a * c1, (u * a) * c1, u ^ 2 * c0 - (a ^ 2 / 2) * c2, (a ^ 2 / 2) * c3]

/-- For `r ≤ 1` the outgoing prefix moments are the ideal ones. -/
private theorem outgoing_moments_ideal (F : Profile) {r : ℝ} (hr : r ≤ 1) (eta : ℝ) :
    moments F.U F.E r eta = idealPrefixRows F r eta := by
  have hvals : ∀ x ∈ Ioc (0 : ℝ) r,
      F.U (x, eta) = idealU eta ∧ F.E (x, eta) = idealAmplitude F eta * x ^ (1 / 10 : ℝ) :=
    fun x hx ↦ ⟨F.U_ideal eta hx.1 (hx.2.trans hr), F.E_ideal eta hx.1 (hx.2.trans hr)⟩
  have hrows : moments F.U F.E r eta = fun i ↦ ∫ x in Ioc (0 : ℝ) r,
      ![idealU eta * 1,
        idealAmplitude F eta * (Real.sqrt (2 * x) * x ^ (1 / 10 : ℝ)),
        (idealU eta * idealAmplitude F eta) * (Real.sqrt (2 * x) * x ^ (1 / 10 : ℝ)),
        (idealU eta) ^ 2 * 1 - ((idealAmplitude F eta) ^ 2 / 2) * (x ^ (1 / 10 : ℝ)) ^ 2,
        ((idealAmplitude F eta) ^ 2 / 2) * ((x ^ (1 / 10 : ℝ)) ^ 2 / x)] i := by
    ext i
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    rcases hvals x hx with ⟨hU, hE⟩
    fin_cases i <;> simp [density, hU, hE] <;> ring
  rw [hrows]
  have hc0 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 r) := continuous_const.integrableOn_Ioc
  have hc2 : IntegrableOn (fun x : ℝ ↦ (x ^ (1 / 10 : ℝ)) ^ 2) (Ioc 0 r) :=
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 10)).pow 2).integrableOn_Ioc
  ext i
  fin_cases i <;> simp only [idealPrefixRows]
  · exact integral_const_mul _ _
  · exact integral_const_mul _ _
  · exact integral_const_mul _ _
  · change (∫ x in Ioc (0 : ℝ) r,
        idealU eta ^ 2 * 1 - (idealAmplitude F eta ^ 2 / 2) * (x ^ (1 / 10 : ℝ)) ^ 2) =
      idealU eta ^ 2 * (∫ _x in Ioc (0 : ℝ) r, (1 : ℝ)) -
        (idealAmplitude F eta ^ 2 / 2) * (∫ x in Ioc (0 : ℝ) r, (x ^ (1 / 10 : ℝ)) ^ 2)
    rw [integral_sub (hc0.const_mul _) (hc2.const_mul _), integral_const_mul, integral_const_mul]
  · exact integral_const_mul _ _

namespace Controls

variable {F : Profile} {A : AxisStage F} (c : Controls A)

/-- The join debt is smooth in the parameter. -/
theorem debt_smooth : ContDiffOn ℝ ∞ c.debt ReferencePath.parameterInterval := by
  have outgoing_prefix_smooth (F : Profile) {r : ℝ} (hr : r ≤ 1) :
      ContDiff ℝ ∞ (fun eta ↦ moments F.U F.E r eta) := by
    have he : (fun eta ↦ moments F.U F.E r eta) = idealPrefixRows F r :=
      funext (outgoing_moments_ideal F hr)
    rw [he]
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact idealU_smooth.mul contDiff_const
    · exact (idealAmplitude_smooth F).mul contDiff_const
    · exact (idealU_smooth.mul (idealAmplitude_smooth F)).mul contDiff_const
    · exact ((idealU_smooth.pow 2).mul contDiff_const).sub
        (((idealAmplitude_smooth F).pow 2).div_const 2 |>.mul contDiff_const)
    · exact (((idealAmplitude_smooth F).pow 2).div_const 2).mul contDiff_const
  have base_moments_smooth : ContDiffOn ℝ ∞ (fun eta ↦
      moments (baseU F A.normalization c.seedU)
        (baseE F A.normalization c.shapeTime c.initialShape c.seedF) matchFraction eta)
          ReferencePath.parameterInterval := by
    have base_moments_before (eta : ℝ) :
        moments (baseU F A.normalization c.seedU)
          (baseE F A.normalization c.shapeTime c.initialShape c.seedF) matchFraction eta =
            fun i ↦ ProfileHistories.primitive (fun p ↦ regularDensity c.preparedProfiles p i)
              (matchFraction, eta) := by
      ext i
      rw [ProfileHistories.primitive, intervalIntegral.integral_of_le matchFraction_pos.le]
      apply setIntegral_congr_fun measurableSet_Ioc
      exact fun x hx ↦ congrArg (fun q : Debt ↦ q i) (c.base_density_before hx eta)
    have he : (fun eta ↦ moments (baseU F A.normalization c.seedU)
        (baseE F A.normalization c.shapeTime c.initialShape c.seedF) matchFraction eta) =
        fun eta i ↦ ProfileHistories.primitive (fun p ↦ regularDensity c.preparedProfiles p i)
          (matchFraction, eta) := funext base_moments_before
    rw [he]
    apply contDiffOn_pi.mpr
    intro i
    exact (ProfileHistories.primitive_smooth c.preparedDomain
      (regularDensity_smooth c.preparedProfiles i)).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ hη ↦ c.preparedDomain_nonnegative matchFraction_pos.le hη)
  exact (outgoing_prefix_smooth F matchFraction_lt_one.le).contDiffOn.sub base_moments_smooth

/-- At the joining fraction the joined profile has the outgoing moments. -/
theorem moments_at_match
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ Real.exp (-8))
    {eta : ℝ} (hη : eta ∈ ReferencePath.parameterInterval) (hs : SmallDebt F c.debt eta) :
    moments c.normalizedU c.normalizedE matchFraction eta = moments F.U F.E matchFraction eta := by
  have base_density_integrable_before {eta : ℝ} (hη : eta ∈ ReferencePath.parameterInterval)
      (i : Fin 5) : IntegrableOn (fun x ↦ density
        (fun t ↦ baseU F A.normalization c.seedU (t, eta))
        (fun t ↦ baseE F A.normalization c.shapeTime c.initialShape c.seedF (t, eta)) x i)
          (Ioc 0 matchFraction) := by
    apply IntegrableOn.congr_fun (regularDensity_integrable c.preparedProfiles
      (c.preparedDomain_nonnegative matchFraction_pos.le hη) i) _ measurableSet_Ioc
    exact fun x hx ↦ congrArg (fun q : Debt ↦ q i) (c.base_density_before hx eta).symm
  exact joined_moments_at_match F A.normalization_pos c.shapeTime_pos hsep c.initialShape c.seedF
      c.seedU
    eta hs (c.held_on_patch hsep hη) (base_density_integrable_before hη)

end Controls

/-! ## Smooth gluing on an overlap -/

/-- A splice of two smooth fields that agree on an overlap is smooth. -/
private theorem splice_smoothOn {V : Set Point} (hV : IsOpen V) {r b : ℝ} (hr : 0 < r)
    (hrb : r < b) {inner outer : Field} (hi : ContDiffOn ℝ ∞ inner V)
    (ho : ContDiffOn ℝ ∞ outer (V ∩ {p : Point | 0 < p.1}))
    (he : ∀ p ∈ V, r < p.1 → p.1 < b → inner p = outer p) :
    ContDiffOn ℝ ∞ (splice r inner outer) V := by
  intro p hp
  by_cases hb : p.1 < b
  · apply ((hi.contDiffAt (hV.mem_nhds hp)).congr_of_eventuallyEq _).contDiffWithinAt
    filter_upwards [hV.mem_nhds hp, continuousAt_fst.eventually (Iio_mem_nhds hb)] with q hq hqb
    by_cases hqr : q.1 ≤ r
    · exact splice_inner _ _ hqr
    · exact (splice_outer _ _ (lt_of_not_ge hqr)).trans (he q hq (lt_of_not_ge hqr) hqb).symm
  · have hpr : r < p.1 := hrb.trans_le (le_of_not_gt hb)
    have hop : IsOpen (V ∩ {q : Point | 0 < q.1}) :=
      hV.inter (isOpen_lt continuous_const continuous_fst)
    apply ((ho.contDiffAt (hop.mem_nhds ⟨hp, hr.trans hpr⟩)).congr_of_eventuallyEq
        _).contDiffWithinAt
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hpr)] with q hq
    exact splice_outer _ _ hq

/-- A separated-bump correction with smooth coefficients is smooth. -/
private theorem correction_smoothAt {n : ℕ} (P : Core.PositiveInterval)
    {coef : ℝ → Fin n → ℝ} {p : Point} (hc : ContDiffAt ℝ ∞ coef p.2) :
    ContDiffAt ℝ ∞ (fun q : Point ↦ SeparatedBumps.correction P (coef q.2) q.1) p :=
  (SeparatedBumps.correction_joint_contDiff P).contDiffAt.comp p
    ((hc.comp p contDiffAt_snd).prodMk contDiffAt_fst)

/-- The outgoing azimuthal velocity is integrable on each prefix. -/
private theorem outgoing_H_integrable_prefix (F : Profile) (eta r : ℝ) :
    IntegrableOn (fun x ↦ F.H (x, eta)) (Ioc 0 r) := by
  have hsmall : ∀ r : ℝ, r ≤ 1 → IntegrableOn (fun x ↦ F.H (x, eta)) (Ioc 0 r) := by
    intro s hs
    have hg : Continuous (fun x : ℝ ↦ Real.sqrt (2 * x) *
        (idealAmplitude F eta * x ^ (1 / 10 : ℝ))) :=
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))
    apply IntegrableOn.congr_fun hg.integrableOn_Ioc _ measurableSet_Ioc
    intro x hx
    simp only [Profile.H, F.E_ideal eta hx.1 (hx.2.trans hs), idealAmplitude]
  by_cases hr : r ≤ 1
  · exact hsmall r hr
  · have hc : ContinuousOn (fun x ↦ F.H (x, eta)) (Icc (1 : ℝ) r) :=
      F.H_contDiffOn.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx ↦ ⟨lt_of_lt_of_le (by norm_num) hx.1, mem_univ _⟩)
    rw [← Ioc_union_Ioc_eq_Ioc zero_le_one (le_of_not_ge hr)]
    exact (hsmall 1 le_rfl).union (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

/-- The outgoing row densities are integrable on each prefix. -/
theorem outgoing_density_integrable (F : Profile) (eta r : ℝ) (i : Fin 5) :
    IntegrableOn (fun x ↦ density (fun t ↦ F.U (t, eta)) (fun t ↦ F.E (t, eta)) x i)
      (Ioc 0 r) := by
  fin_cases i
  · exact (F.mass_integrable eta).mono_set (fun _ hx ↦ hx.1)
  · exact outgoing_H_integrable_prefix F eta r
  · apply IntegrableOn.congr_fun ((F.angular_integrable eta).mono_set (fun _ ↦ And.left))
      _ measurableSet_Ioc
    intro x _
    change (Real.sqrt (2 * x) * F.E (x, eta)) * F.U (x, eta) =
      F.U (x, eta) * Real.sqrt (2 * x) * F.E (x, eta)
    ring
  · exact (F.energy_integrable eta).mono_set (fun _ hx ↦ hx.1)
  · apply IntegrableOn.congr_fun
      (((F.canonicalKernel_integrable eta).mono_set (fun _ ↦ And.left)).div_const 2) _
          measurableSet_Ioc
    intro x _
    change (F.E (x, eta) ^ 2 / x) / 2 = F.E (x, eta) ^ 2 / (2 * x)
    rw [div_div, mul_comm x 2]

/-- A field dilated by `R` in the radius. -/
@[expose] noncomputable def dilateField (R : ℝ) (f : Field) (p : Point) : ℝ := f (p.1 / R, p.2)
/-- The factors `R`, `R^{3/2}`, `R^{3/2}`, `R`, `1` by which dilation scales the five rows. -/
@[expose]
noncomputable def dilationFactor (R : ℝ) : Debt := ![R, R * Real.sqrt R, R * Real.sqrt R, R, 1]

/-- The row densities of a dilated field. -/
private theorem density_dilate (R : ℝ) (hR : 0 < R) (U E : Field) (eta : ℝ) {x : ℝ} (hx : 0 < x)
    (i : Fin 5) :
    R * density (fun t ↦ dilateField R U (t, eta)) (fun t ↦ dilateField R E (t, eta)) (R * x) i =
      dilationFactor R i * density (fun t ↦ U (t, eta)) (fun t ↦ E (t, eta)) x i := by
  have hd : R * x / R = x := mul_div_cancel_left₀ x hR.ne'
  have hs : Real.sqrt (2 * (R * x)) = Real.sqrt R * Real.sqrt (2 * x) := by
    rw [show 2 * (R * x) = R * (2 * x) by ring, Real.sqrt_mul hR.le]
  fin_cases i <;> simp [density, dilateField, dilationFactor, hd, hs]
  all_goals field_simp [hR.ne', hx.ne']

/-- The row densities of a dilated field at `x`, through the original densities at `x / R`. -/
theorem density_dilate_div (R : ℝ) (hR : 0 < R) (U E : Field) (eta : ℝ) {x : ℝ} (hx : 0 < x)
    (i : Fin 5) :
    density (fun t ↦ dilateField R U (t, eta)) (fun t ↦ dilateField R E (t, eta)) x i =
      dilationFactor R i / R * density (fun t ↦ U (t, eta)) (fun t ↦ E (t, eta)) (x / R) i := by
  have he := density_dilate R hR U E eta (div_pos hx hR) i
  rw [mul_div_cancel₀ _ hR.ne'] at he
  field_simp
  linarith

/-- The moments of a dilated field are the scaled moments at `X / R`. -/
theorem moments_dilate (R : ℝ) (hR : 0 < R) (U E : Field) (X eta : ℝ) :
    moments (dilateField R U) (dilateField R E) X eta =
      fun i ↦ dilationFactor R i * moments U E (X / R) eta i := by
  ext i
  rw [moments, setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
      density_dilate_div R hR U E eta hx.1 i, integral_const_mul,
    OutgoingDilation.integral_dilate_Ioc (density _ _ · i) R X hR, moments]
  field_simp

namespace Controls

variable {F : Profile} {A : AxisStage F} (c : Controls A)

/-- The normalized azimuthal profile of the splice. -/
noncomputable def baseRegularF : Field :=
  splice matchFraction c.preparedProfiles.f (fun p ↦ F.E p / Real.sqrt (2 * p.1))

/-- Where the debt is small the correction coefficients are smooth in the parameter. -/
theorem coefficients_smoothAt {eta : ℝ} (hη : eta ∈ ReferencePath.parameterInterval)
    (hs : SmallDebt F c.debt eta) : ContDiffAt ℝ ∞ (resetCoefficients F c.debt) eta := by
  have hn := (FiveProfileMoments.normalizedDebt_contDiffOn (idealAmplitude_smooth F).contDiffOn
    idealU_smooth.contDiffOn c.debt_smooth (fun e _ ↦ (idealAmplitude_pos F e).ne')).contDiffAt
      (ReferencePath.parameterInterval_open.mem_nhds hη)
  exact (resetSolver.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (smallDebt_mem hs))).comp eta hn

variable (hsep : c.separation ≤ Real.exp (-8))
include hsep

/-- On `e⁻⁵ ≤ x ≤ 1` the prepared profiles are the outgoing ones. -/
private theorem prepared_overlap
    {x eta : ℝ} (hx : matchFraction ≤ x) (hx1 : x ≤ 1)
    (hη : eta ∈ ReferencePath.parameterInterval) :
    c.preparedProfiles.U (x, eta) = F.U (x, eta) ∧
      c.preparedProfiles.E (x, eta) = F.E (x, eta) := by
  have preparedProfiles_U (p : Point) :
      c.preparedProfiles.U p = preparedU F A.normalization c.seedU p := rfl
  have hx0 := matchFraction_pos.trans_le hx
  have hxs : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ x :=
    hsep.trans ((Real.exp_le_exp.mpr (by norm_num : (-8 : ℝ) ≤ -5)).trans hx)
  constructor
  · rw [preparedProfiles_U, preparedU_ideal F A.normalization_pos
      ((Real.exp_le_exp.mpr (by norm_num : (-7 : ℝ) ≤ -5)).trans hx)]
    exact (F.U_ideal eta hx0 hx1).symm
  · rw [c.preparedProfiles_E, preparedE_ideal F A.normalization_pos c.shapeTime_pos hxs
      c.initialShape c.seedF eta (c.seedF_held (c.shape_clock_after_Xi hxs) hη)]
    exact (F.E_ideal eta hx0 hx1).symm

/-- The spliced normalized azimuthal profile is smooth. -/
theorem baseRegularF_smooth :
    ContDiffOn ℝ ∞ c.baseRegularF c.preparedDomain.carrier := by
  apply splice_smoothOn c.preparedDomain.isOpen matchFraction_pos
    (Real.exp_lt_exp.mpr (by norm_num : (-5 : ℝ) < -4)) c.preparedProfiles.f_smooth
  · exact (F.E_contDiffOn.mono (fun _ hp ↦ ⟨And.right hp, mem_univ _⟩)).div
      ((contDiffOn_const.mul contDiffOn_fst).sqrt
        (fun p hp ↦ (mul_pos (by norm_num : (0 : ℝ) < 2) hp.2).ne'))
      (fun p hp ↦ (Real.sqrt_pos.2 (mul_pos (by norm_num : (0 : ℝ) < 2) hp.2)).ne')
  · intro p hp hpr hpb
    have hx := matchFraction_pos.trans hpr
    have hp1 : p.1 ≤ 1 := hpb.le.trans
      (Real.exp_le_one_iff.mpr (by norm_num : (-4 : ℝ) ≤ 0))
    apply (eq_div_iff (Real.sqrt_pos.2 (show 0 < 2 * p.1 by positivity)).ne').mpr
    simpa only [ProfileHistories.Profiles.E, mul_comm] using
      (c.prepared_overlap hsep hpr.le hp1 hp.2).2

/-- The spliced axial profile is smooth. -/
theorem baseU_smooth :
    ContDiffOn ℝ ∞ (baseU F A.normalization c.seedU) c.preparedDomain.carrier := by
  apply splice_smoothOn c.preparedDomain.isOpen matchFraction_pos
    (Real.exp_lt_exp.mpr (by norm_num : (-5 : ℝ) < -4)) c.preparedProfiles.U_smooth
  · exact F.U_contDiffOn.mono (fun _ hp ↦ ⟨hp.2, mem_univ _⟩)
  · intro p hp hpr hpb
    exact (c.prepared_overlap hsep hpr.le
      (hpb.le.trans (Real.exp_le_one_iff.mpr (by norm_num : (-4 : ℝ) ≤ 0))) hp.2).1

/-- The spliced profiles as a profile family on the prepared domain. -/
noncomputable def baseProfiles :
    ProfileHistories.Profiles c.preparedDomain where
  f := c.baseRegularF
  U := baseU F A.normalization c.seedU
  f_smooth := c.baseRegularF_smooth hsep
  U_smooth := c.baseU_smooth hsep
  pressure0 := F.axisDatum
  pressure0_smooth := fun _ _ ↦ F.axisDatum_contDiff.contDiffAt

/-- The azimuthal profile of the spliced family. -/
private theorem baseProfiles_E
    {p : Point} :
    (c.baseProfiles hsep).E p = baseE F A.normalization c.shapeTime c.initialShape c.seedF p := by
  by_cases hp : p.1 ≤ matchFraction
  · change Real.sqrt (2 * p.1) * c.baseRegularF p = _
    rw [baseRegularF, splice_inner _ _ hp]
    exact c.preparedProfiles_E.trans (splice_inner _ _ hp).symm
  · change Real.sqrt (2 * p.1) * c.baseRegularF p = _
    rw [baseRegularF, splice_outer _ _ (lt_of_not_ge hp), baseE,
      splice_outer _ _ (lt_of_not_ge hp), mul_div_cancel₀ _
      (Real.sqrt_pos.2 (by linarith [matchFraction_pos, lt_of_not_ge hp])).ne']

omit hsep in
/-- The spliced densities are integrable on each prefix. -/
theorem base_density_integrable
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ Real.exp (-8))
    {r eta : ℝ} (hr : 0 ≤ r) (hη : eta ∈ ReferencePath.parameterInterval) (i : Fin 5) :
    IntegrableOn (fun x ↦ density (fun t ↦ baseU F A.normalization c.seedU (t, eta))
      (fun t ↦ baseE F A.normalization c.shapeTime c.initialShape c.seedF (t, eta)) x i)
          (Ioc 0 r) := by
  have base_density_eq
      {x : ℝ} (hx : 0 < x) (eta : ℝ) :
      density (fun t ↦ baseU F A.normalization c.seedU (t, eta))
        (fun t ↦ baseE F A.normalization c.shapeTime c.initialShape c.seedF (t, eta)) x =
          regularDensity (c.baseProfiles hsep) (x, eta) := by
    have he := regularDensity_eq (c.baseProfiles hsep) hx eta
    simp only [density, c.baseProfiles_E hsep (p := (x, eta))] at he ⊢
    exact he
  apply IntegrableOn.congr_fun (regularDensity_integrable (c.baseProfiles hsep)
    (c.preparedDomain_nonnegative hr hη) i) _ measurableSet_Ioc
  exact fun x hx ↦ congrArg (fun q : Debt ↦ q i) (base_density_eq hx.1 eta).symm

/-- The physical axial profile is smooth where the debt is small. -/
theorem U_smoothAt
    {p : Point} (hp : p ∈ A.referenceInput.radialDomain.carrier) (hs : SmallDebt F c.debt p.2) :
    ContDiffAt ℝ ∞ c.U p := by
  have normalizedU_smoothAt
      {p : Point} (hp : p ∈ c.preparedDomain.carrier) (hs : SmallDebt F c.debt p.2) :
      ContDiffAt ℝ ∞ c.normalizedU p := by
    have hb := (c.baseU_smooth hsep).contDiffAt (c.preparedDomain.isOpen.mem_nhds hp)
    have hc := c.coefficients_smoothAt hp.2 hs
    exact hb.add (((idealAmplitude_smooth F).contDiffAt.comp p contDiffAt_snd).mul
      (correction_smoothAt resetPatch.leftHalf (p := p) hc.fst))
  have hq : (p.1 / c.radius, p.2) ∈ c.preparedDomain.carrier := by
    change (c.radius * (p.1 / c.radius), p.2) ∈ A.referenceInput.radialDomain.carrier
    simpa only [mul_div_cancel₀ _ c.radius_pos.ne', Prod.eta] using hp
  exact (normalizedU_smoothAt hq hs).comp p
    ((contDiffAt_fst.div_const c.radius).prodMk contDiffAt_snd)

/-- The physical azimuthal profile is smooth for `X > 0` where the debt is small. -/
theorem E_smoothAt
    {p : Point} (hX : 0 < p.1) (hη : p.2 ∈ ReferencePath.parameterInterval)
    (hs : SmallDebt F c.debt p.2) : ContDiffAt ℝ ∞ c.E p := by
  have normalizedE_smoothAt
      {p : Point} (hX : 0 < p.1) (hη : p.2 ∈ ReferencePath.parameterInterval)
      (hs : SmallDebt F c.debt p.2) : ContDiffAt ℝ ∞ c.normalizedE p := by
    have baseE_smoothAt
        {p : Point} (hX : 0 < p.1) (hη : p.2 ∈ ReferencePath.parameterInterval) :
        ContDiffAt ℝ ∞ (baseE F A.normalization c.shapeTime c.initialShape c.seedF) p := by
      have hs := (c.baseRegularF_smooth hsep).contDiffAt
        (c.preparedDomain.isOpen.mem_nhds (c.preparedDomain_nonnegative hX.le hη))
      have hf : ContDiffAt ℝ ∞ (c.baseProfiles hsep).E p :=
        ((contDiffAt_const.mul contDiffAt_fst).sqrt (show 2 * p.1 ≠ 0 by positivity)).mul hs
      apply hf.congr_of_eventuallyEq
      filter_upwards with q
      exact (c.baseProfiles_E hsep).symm
    have hc := c.coefficients_smoothAt hη hs
    exact (baseE_smoothAt hX hη).add
      (((idealAmplitude_smooth F).contDiffAt.comp p contDiffAt_snd).mul
        (correction_smoothAt resetPatch.rightHalf (p := p) hc.snd))
  exact (normalizedE_smoothAt (p := (p.1 / c.radius, p.2)) (div_pos hX c.radius_pos) hη hs).comp p
    ((contDiffAt_fst.div_const c.radius).prodMk contDiffAt_snd)

/-- The normalized azimuthal profile is smooth where the debt is small. -/
theorem f_smoothAt
    {p : Point} (hp : p ∈ A.referenceInput.radialDomain.carrier) (hs : SmallDebt F c.debt p.2) :
    ContDiffAt ℝ ∞ c.f p := by
  by_cases hX : 0 < p.1
  · have hroot : ContDiffAt ℝ ∞ (fun q : Point ↦ Real.sqrt (2 * q.1)) p :=
      (contDiffAt_const.mul contDiffAt_fst).sqrt (show 2 * p.1 ≠ 0 by positivity)
    apply ((c.E_smoothAt hsep hX hp.2 hs).div hroot
      (Real.sqrt_pos.2 (show 0 < 2 * p.1 by positivity)).ne').congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hX)] with q hq
    apply (eq_div_iff (Real.sqrt_pos.2 (show 0 < 2 * q.1 by positivity)).ne').mpr
    simpa only [mul_comm] using (c.E_eq_sqrt_mul_f hsep hq).symm
  · have hpXi : p.1 < Xi := (le_of_not_gt hX).trans_lt Xi_pos
    apply (c.seedF_smooth.contDiffAt
        (A.referenceInput.radialDomain.isOpen.mem_nhds hp)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds hpXi)] with q hq
    exact c.f_before_Xi hq.le

/-- The joined azimuthal profile is positive for `X > 0` where the debt is small. -/
private theorem normalizedE_positive
    {p : Point} (hX : 0 < p.1) (hη : p.2 ∈ ReferencePath.parameterInterval)
    (hs : SmallDebt F c.debt p.2) : 0 < c.normalizedE p := by
  have preparedE_positive {p : Point} (hX : 0 < p.1)
      (hη : p.2 ∈ ReferencePath.parameterInterval) :
      0 < preparedE F A.normalization c.shapeTime c.initialShape c.seedF p := by
    have hRX := mul_pos c.radius_pos hX
    have hf : 0 < c.shapedF (c.radius * p.1, p.2) :=
      mul_pos (c.seedF_positive hη hRX.le) (Real.exp_pos _)
    exact mul_pos (Real.sqrt_pos.2 (mul_pos (by norm_num : (0 : ℝ) < 2) hRX)) hf
  by_cases hpatch : p.1 ∈ Ioo resetPatch.left resetPatch.right
  · have hb := baseE_ideal F A.normalization_pos c.shapeTime_pos hsep c.initialShape c.seedF p.2
      (c.held_on_patch hsep hη) p.1 hpatch
    have hpos := resetSolver.positive _ (smallDebt_mem hs) p.1 hX
    change 0 < baseE F A.normalization c.shapeTime c.initialShape c.seedF p +
      idealAmplitude F p.2 * FiveProfileMoments.e resetPatch (resetCoefficients F c.debt p.2) p.1
    rw [show baseE F A.normalization c.shapeTime c.initialShape c.seedF p =
        idealAmplitude F p.2 * p.1 ^ (1 / 10 : ℝ) from hb]
    rw [← mul_add]
    exact mul_pos (idealAmplitude_pos F p.2) hpos
  · have he := (corrected_unchanged F (baseU F A.normalization c.seedU)
      (baseE F A.normalization c.shapeTime c.initialShape c.seedF) c.debt p hpatch).2
    change 0 < correctedE F (baseE F A.normalization c.shapeTime c.initialShape c.seedF) c.debt p
    rw [he]
    by_cases hcut : p.1 ≤ matchFraction
    · rw [baseE, splice_inner _ _ hcut]
      exact preparedE_positive hX hη
    · rw [baseE, splice_outer _ _ (lt_of_not_ge hcut)]
      exact F.E_pos p

omit hsep in
/-- The physical azimuthal profile is positive for `X > 0` where the debt is small. -/
theorem E_positive
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ Real.exp (-8))
    {p : Point} (hX : 0 < p.1) (hη : p.2 ∈ ReferencePath.parameterInterval)
    (hs : SmallDebt F c.debt p.2) : 0 < c.E p :=
  c.normalizedE_positive hsep (div_pos hX c.radius_pos) hη hs

/-- Past `X_R e⁻⁵` the physical moments are the dilated outgoing moments. -/
theorem physical_moments
    {X eta : ℝ} (hX : c.radius * matchFraction ≤ X) (hη : eta ∈ ReferencePath.parameterInterval)
    (hs : SmallDebt F c.debt eta) :
    moments c.U c.E X eta =
        moments (OutgoingDilation.U F c.radius) (OutgoingDilation.E F c.radius) X eta := by
  have normalized_moments
      {r eta : ℝ} (hr : matchFraction ≤ r) (hη : eta ∈ ReferencePath.parameterInterval)
      (hs : SmallDebt F c.debt eta) :
      moments c.normalizedU c.normalizedE r eta = moments F.U F.E r eta :=
    joined_moments F A.normalization_pos c.shapeTime_pos hr hsep c.initialShape c.seedF c.seedU
        eta hs
      (c.held_on_patch hsep hη)
      (c.base_density_integrable hsep (matchFraction_pos.le.trans hr) hη)
      (outgoing_density_integrable F eta r)
  change moments (dilateField c.radius c.normalizedU) (dilateField c.radius c.normalizedE) X eta =
    moments (dilateField c.radius F.U) (dilateField c.radius F.E) X eta
  rw [moments_dilate c.radius c.radius_pos, moments_dilate c.radius c.radius_pos,
    normalized_moments ((le_div_iff₀ c.radius_pos).mpr (by simpa only [mul_comm] using hX)) hη hs]

/-- Past `X_R e⁻⁵` the mass row is that of the dilated outgoing profile. -/
theorem physical_mass_after
    {X eta : ℝ} (hX : c.radius * matchFraction ≤ X) (hη : eta ∈ ReferencePath.parameterInterval)
    (hs : SmallDebt F c.debt eta) :
    (∫ x in Ioc 0 X, c.U (x, eta)) = OutgoingDilation.M F c.radius eta X :=
  congrArg (fun q : Debt ↦ q 0) (c.physical_moments hsep hX hη hs)

end Controls

end NavierStokes.NominalProfile
