/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Assembly.JoinDebt
public import NavierStokes.Profiles.Activation.Continuation
public import NavierStokes.Profiles.Heat.Extended.HeatedOutgoing

/-!
# A common witness for nominal-profile assembly

The joining step of Section 4.6 is finished from the axis stage and the splice controls
(`AxisStage`, `Controls`). The smooth spliced profiles, with their canonical pressure, are joined at
the exterior to the heat completion of the same outgoing profile, which gives one smooth extension
on the whole radial range. `Witness` packages the axis stage, the controls, the heat witness, the
separation bound and the small-debt test for the local inverse. The definitions `Witness.f`,
`Witness.U`, `Witness.E` and `Witness.Pi` give the nominal profile used by the cone, modulation and
base-construction stages.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Theorem 4.6 (Section 4.6), Step 1: the join of the axis connection and the outer
  profile.
-/

public section

open NavierStokes.FiveProfileMoments (Debt)

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
open NavierStokes.OutgoingProfile

namespace NavierStokes.NominalProfile

/-! ## The smooth profiles and their canonical pressure -/

namespace Controls

variable {F : Profile} {A : AxisStage F} (c : Controls A)

/-- Smallness is a transparent test on the already constructed debt. Its
strict sublevel set is open, so successful repair gives ordinary smoothness. -/
@[expose] noncomputable def admissibleDomain : ProfileHistories.RadialDomain where
  carrier := {p | p ∈ A.referenceInput.radialDomain.carrier ∧ SmallDebt F c.debt p.2}
  isOpen := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hn : ContinuousAt (fun q : Point ↦ ‖normalizedDebt F c.debt q.2‖) p :=
      (((FiveProfileMoments.normalizedDebt_contDiffOn (idealAmplitude_smooth F).contDiffOn
        idealU_smooth.contDiffOn c.debt_smooth (fun e _ ↦ (idealAmplitude_pos F e).ne')).contDiffAt
        (ReferencePath.parameterInterval_open.mem_nhds hp.1.2)).continuousAt.norm).comp
            continuousAt_snd
    filter_upwards [A.referenceInput.radialDomain.isOpen.mem_nhds hp.1,
      hn.eventually (Iio_mem_nhds hp.2)] with q hq hqn
    exact ⟨hq, hqn⟩
  scale_mem := by
    intro p hp t ht
    exact ⟨A.referenceInput.radialDomain.scale_mem p hp.1 t ht, hp.2⟩

/-- The admissible domain contains every point with `X ≥ 0` and small debt. -/
theorem admissible_nonnegative {p : Point} (hX : 0 ≤ p.1)
    (hη : p.2 ∈ ReferencePath.parameterInterval) (hs : SmallDebt F c.debt p.2) :
    p ∈ c.admissibleDomain.carrier :=
  ⟨⟨lt_of_lt_of_le (by norm_num) (mul_nonneg A.scale_pos.le hX), hη⟩, hs⟩

/-- The physical nominal profiles as a profile family on the admissible domain. -/
@[expose] noncomputable def profiles
    (hsep : c.separation ≤ Real.exp (-8)) : ProfileHistories.Profiles c.admissibleDomain where
  f := c.f
  U := c.U
  f_smooth := fun _ hp ↦ (c.f_smoothAt hsep hp.1 hp.2).contDiffWithinAt
  U_smooth := fun _ hp ↦ (c.U_smoothAt hsep hp.1 hp.2).contDiffWithinAt
  pressure0 := F.axisDatum
  pressure0_smooth := fun _ _ ↦ F.axisDatum_contDiff.contDiffAt

/-- The azimuthal profile of the family is `E`. -/
theorem profiles_E (hsep : c.separation ≤ Real.exp (-8)) {p : Point} (hX : 0 < p.1) :
    (c.profiles hsep).E p = c.E p := (c.E_eq_sqrt_mul_f hsep hX).symm

/-- For `x > 0` the physical densities are the regular densities of the family. -/
theorem physical_density_eq (hsep : c.separation ≤ Real.exp (-8))
    {x : ℝ} (hx : 0 < x) (eta : ℝ) :
    density (fun t ↦ c.U (t, eta)) (fun t ↦ c.E (t, eta)) x =
      regularDensity (c.profiles hsep) (x, eta) := by
  have h := regularDensity_eq (c.profiles hsep) hx eta
  simp only [density, c.profiles_E hsep (p := (x, eta)) hx] at h ⊢
  exact h

end Controls

/-- A function equal to an integrable one past `a`, with the same prefix integral, is integrable
with the same total integral. -/
private theorem global_integral_replace {f g : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : IntegrableOn f (Ioc 0 a)) (hg : IntegrableOn g (Ioi 0))
    (head : (∫ x in Ioc 0 a, f x) = ∫ x in Ioc 0 a, g x)
    (tail : ∀ x, a < x → f x = g x) :
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi 0, f x) = ∫ x in Ioi 0, g x := by
  have hft : IntegrableOn f (Ioi a) := by
    apply IntegrableOn.congr_fun (hg.mono_set (fun _ hx ↦ ha.trans_lt hx)) _ measurableSet_Ioi
    exact fun x hx ↦ (tail x hx).symm
  have hfa : IntegrableOn f (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi ha]
    exact hf.union hft
  have he := MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (f := fun x ↦ f x - g x) (μ := volume) measurableSet_Ioi
    (show Ioc (0 : ℝ) a ⊆ Ioi 0 from fun _ hx ↦ hx.1) (by grind)
  rw [integral_sub hfa hg, integral_sub hf (hg.mono_set (fun _ hx ↦ hx.1)), head, sub_self,
    sub_eq_zero] at he
  exact ⟨hfa, he⟩

/-- `-∫₀^∞ k + ∫₀^X k = -∫_X^∞ k`. -/
private theorem canonical_past_identity {k : ℝ → ℝ} (hk : IntegrableOn k (Ioi 0))
    {X : ℝ} (hX : 0 ≤ X) :
    -(∫ x in Ioi 0, k x) + (∫ x in Ioc 0 X, k x) = -(∫ x in Ioi X, k x) := by
  have hs := setIntegral_union (s := Ioc (0 : ℝ) X) (t := Ioi X)
    (f := k) (disjoint_left.mpr (fun _ hx ht ↦ (not_lt.mpr hx.2) ht)) measurableSet_Ioi
    (hk.mono_set (fun _ hx ↦ hx.1)) (hk.mono_set (fun _ hx ↦ hX.trans_lt hx))
  rw [Ioc_union_Ioi_eq_Ioi hX] at hs
  rw [hs]
  ring

/-- The pressure kernel `E² / (2x)`. -/
noncomputable def halfKernel (E : Field) (eta x : ℝ) : ℝ := E (x, eta) ^ 2 / (2 * x)

/-- `E² / (2x) = (E² / x) / 2`. -/
private theorem halfKernel_eq (E : Field) (eta x : ℝ) :
    halfKernel E eta x = (E (x, eta) ^ 2 / x) / 2 := by cas

/-! ## Keeping the continuation witness -/

/-- The axis stage built from an axis preparation and admissible `Λ` and `C`. -/
@[expose] noncomputable def AxisStage.ofEntrance {F : Profile} {j : ℝ}
    (hj : NaturalAxisData.SmallParameters F.data.h j) (prep : AxisPreparation F j)
    (Λ C : ℝ) (hΛ : prep.scaleBound ≤ Λ)
    (hC : NaturalEntrance.entranceNormalization prep.inputs Λ prep.delta ≤ C)
    (E : NaturalEntrance.EntranceProfile prep.inputs Λ C) : AxisStage F :=
  ⟨j, hj, prep, Λ, C, hΛ, hC, E⟩

/-- The controls read off an activation continuation witness and a shape time. -/
@[expose]
noncomputable def Controls.ofContinuation {F : Profile} (A : AxisStage F) {N : ℕ} {eps : ℝ}
    (w : ActivationContinuation.ContinuationWitness A.natural A.scale_pos A.small
      F.axisDatum_contDiff N eps) (T : ℝ) (hT : 0 < T) : Controls A where
  referenceWidth := w.parameters.refTime
  referenceWidth_pos := w.parameters.refTime_pos
  referenceWidth_small := w.parameters.refTime_bound
  activationTime := w.parameters.actTime
  activationTime_pos := w.parameters.actTime_pos
  activationTime_le := w.parameters.actTime_le
  kappa := w.parameters.kappa
  kappa_le_one := w.parameters.kappa_lt_one.le
  axialWidth := w.parameters.widthU
  axialWidth_pos := w.parameters.widthU_pos
  angularWidth := w.parameters.widthA
  angularWidth_pos := w.parameters.widthA_pos
  before_big := w.parameters.before_big
  finish := w.parameters.finish_before.le
  shapeTime := T
  shapeTime_pos := hT

/-! ## Joining the heat completion of the same outgoing profile -/

/-- The physical parameter band `[-1, 1]` lies in the parameter interval. -/
theorem physical_band_in_parameterInterval {eta : ℝ} (hη : eta ∈ Icc (-1 : ℝ) 1) :
    eta ∈ ReferencePath.parameterInterval := by
  dsimp [ReferencePath.parameterInterval, NaturalAxisCoefficients.window]
  constructor <;> linarith [hη.1, hη.2]

namespace Controls

variable {F : Profile} {A : AxisStage F} (c : Controls A)

/-- The radius `X_R e⁻⁵` where the heat completion starts. -/
noncomputable def heatJoin : ℝ := c.radius * matchFraction
/-- The switch from the nominal to the heated azimuthal profile between `heatJoin` and `X_R`. -/
noncomputable def heatBlend (X : ℝ) : ℝ := ShapeTransition.radialSwitch c.heatJoin 1 X
/-- The azimuthal profile blended into the heat completion. -/
noncomputable def heatedE (coef : ℝ → TerminalCompensation.Coeff) (p : Point) : ℝ :=
  c.E p + c.heatBlend p.1 * (HeatedOutgoing.E F c.radius coef p - c.E p)
/-- The pressure of the heated profile: the axis datum plus the fifth row. -/
noncomputable def heatedPi (coef : ℝ → TerminalCompensation.Coeff) (p : Point) : ℝ :=
  F.axisDatum p.2 + moments c.U (c.heatedE coef) p.1 p.2 4
/-- The heat join radius is positive. -/
theorem heatJoin_pos : 0 < c.heatJoin := mul_pos c.radius_pos matchFraction_pos
/-- The heat join lies below the matching radius. -/
theorem heatJoin_lt_radius : c.heatJoin < c.radius :=
  mul_lt_of_lt_one_right c.radius_pos matchFraction_lt_one
/-- The heat blend vanishes before the heat join. -/
private theorem heatBlend_before {X : ℝ} (hX : X ≤ c.heatJoin) : c.heatBlend X = 0 :=
  ShapeTransition.radialSwitch_zero c.heatJoin_pos (by norm_num) hX

/-- The heat blend is one from `X_R` on. -/
private theorem heatBlend_after {X : ℝ} (hX : c.radius ≤ X) : c.heatBlend X = 1 := by
  have hXp := c.radius_pos.trans_le hX
  have hratio : c.radius / c.heatJoin = 1 / Real.exp (-5) := by
    unfold heatJoin matchFraction
    rw [div_mul_eq_div_div, div_self c.radius_pos.ne']
  have hlog : (5 : ℝ) ≤ Real.log (X / c.heatJoin) := by
    have h := Real.log_le_log (div_pos c.radius_pos c.heatJoin_pos)
      ((div_le_div_iff_of_pos_right c.heatJoin_pos).mpr hX)
    rw [hratio, Real.log_div one_ne_zero (Real.exp_pos _).ne', Real.log_one, Real.log_exp] at h
    norm_num at h
    exact h
  unfold heatBlend
  rw [ShapeTransition.radialSwitch_eq c.heatJoin_pos (by norm_num : (0 : ℝ) < 1) hXp, div_one]
  exact OutgoingSchedule.sigma_one (by linarith)

/-- Before the heat join the heated profile is `E`. -/
private theorem heatedE_before (coef : ℝ → TerminalCompensation.Coeff) {p : Point}
    (hp : p.1 ≤ c.heatJoin) :
    c.heatedE coef p = c.E p := by simp only [heatedE, c.heatBlend_before hp, zero_mul, add_zero]

/-- Past the heat join the heated profile is the heat completion. -/
private theorem heatedE_after (coef : ℝ → TerminalCompensation.Coeff) {p : Point}
    (hp : c.heatJoin < p.1) : c.heatedE coef p = HeatedOutgoing.E F c.radius coef p := by
  by_cases hR : p.1 ≤ c.radius
  · have hX := c.heatJoin_pos.trans hp
    have hE := (c.physical_after_match hp).2
    have hH := HeatedOutgoing.E_before_patch F c.radius coef p.2 p.1 c.radius_pos hX
      (hR.trans (HeatedOutgoing.entrance_before_patch F c.radius c.radius_pos).le)
    change c.E p + c.heatBlend p.1 * (HeatedOutgoing.E F c.radius coef p - c.E p) = _
    rw [show HeatedOutgoing.E F c.radius coef p = OutgoingDilation.E F c.radius p from hH, hE]
    ring
  · simp only [heatedE, c.heatBlend_after (le_of_not_ge hR), one_mul]
    ring

/-- Past the heat join both fields are those of the heat completion. -/
private theorem heated_fields_after (coef : ℝ → TerminalCompensation.Coeff) {p : Point}
    (hp : c.heatJoin < p.1) :
    c.U p = HeatedOutgoing.U F c.radius p ∧ c.heatedE coef p = HeatedOutgoing.E F c.radius coef p :=
  ⟨(c.physical_after_match hp).1, c.heatedE_after coef hp⟩

end Controls

/-- The densities of the heat completion are integrable on each prefix. -/
private theorem heated_outgoing_density_integrable {F : Profile} {R B : ℝ}
    (w : HeatedOutgoing.CompensationWitness F R B) {eta : ℝ}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (r : ℝ) (i : Fin 5) :
    IntegrableOn (fun x ↦ density (fun t ↦ HeatedOutgoing.U F R (t, eta))
      (fun t ↦ HeatedOutgoing.E F R w.coefficients (t, eta)) x i) (Ioc 0 r) := by
  have density_dilate_integrable (R : ℝ) (hR : 0 < R) (U E : Field) (r eta : ℝ)
      (i : Fin 5) (hf : IntegrableOn
        (fun x ↦ density (fun t ↦ U (t, eta)) (fun t ↦ E (t, eta)) x i) (Ioc 0 (r / R))) :
      IntegrableOn (fun x ↦ density (fun t ↦ dilateField R U (t, eta))
        (fun t ↦ dilateField R E (t, eta)) x i) (Ioc 0 r) := by
    have hi :=
      (OutgoingDilation.integrable_dilate_Ioc _ R r hR hf).const_mul (dilationFactor R i / R)
    exact IntegrableOn.congr_fun hi (fun x hx ↦ (density_dilate_div R hR U E eta hx.1 i).symm)
      measurableSet_Ioc
  fin_cases i
  · exact (w.mass_integrable eta).mono_set (fun _ hx ↦ hx.1)
  · have hb := density_dilate_integrable R w.radius_pos F.U F.E r eta 1
      (outgoing_density_integrable F eta (r / R) 1)
    apply IntegrableOn.congr_fun
      (hb.add ((w.changeRow_integrable eta 2 hη).mono_set (fun _ hx ↦ hx.1))) _ measurableSet_Ioc
    intro x _
    change Real.sqrt (2 * x) * OutgoingDilation.E F R (x, eta) +
        Real.sqrt (2 * x) *
            (HeatedOutgoing.E F R w.coefficients (x, eta) - OutgoingDilation.E F R (x, eta)) =
      Real.sqrt (2 * x) * HeatedOutgoing.E F R w.coefficients (x, eta)
    ring
  · apply IntegrableOn.congr_fun ((w.angular_integrable eta).mono_set (fun _ ↦ And.left))
      _ measurableSet_Ioc
    intro x _
    change (Real.sqrt (2 * x) * HeatedOutgoing.E F R w.coefficients (x, eta)) *
        HeatedOutgoing.U F R (x, eta) =
      HeatedOutgoing.U F R (x, eta) * Real.sqrt (2 * x) *
          HeatedOutgoing.E F R w.coefficients (x, eta)
    ring
  · exact (w.energy_integrable eta hη).mono_set (fun _ hx ↦ hx.1)
  · apply IntegrableOn.congr_fun
      (((w.canonicalKernel_integrable eta hη).mono_set (fun _ ↦ And.left)).div_const 2)
      _ measurableSet_Ioc
    intro x _
    change (HeatedOutgoing.E F R w.coefficients (x, eta) ^ 2 / x) / 2 =
      HeatedOutgoing.E F R w.coefficients (x, eta) ^ 2 / (2 * x)
    rw [div_div, mul_comm x 2]

/-- A function equal to an integrable one past `a` and integrable up to `a` is integrable up to `r`.
-/
private theorem prefix_integrable_replace {f g : ℝ → ℝ} {a r : ℝ} (ha : 0 ≤ a) (har : a ≤ r)
    (hf : IntegrableOn f (Ioc 0 a)) (hg : IntegrableOn g (Ioc 0 r))
    (tail : ∀ x, a < x → f x = g x) : IntegrableOn f (Ioc 0 r) := by
  have ht : IntegrableOn f (Ioc a r) := by
    apply IntegrableOn.congr_fun (hg.mono_set
      (fun _ hx ↦ ⟨ha.trans_lt (And.left hx), And.right hx⟩))
      _ measurableSet_Ioc
    exact fun x hx ↦ (tail x hx.1).symm
  rw [← Ioc_union_Ioc_eq_Ioc ha har]
  exact hf.union ht

/-- The version of `global_integral_replace` for integrals renormalized by a background `b`. -/
private theorem global_integral_replace_renormalized {f g b : ℝ → ℝ} {a : ℝ}
    (hf : IntegrableOn f (Ioc 0 a)) (hg : IntegrableOn g (Ioc 0 a))
    (hgb : IntegrableOn (fun x ↦ g x - b x) (Ioi 0))
    (head : (∫ x in Ioc 0 a, f x) = ∫ x in Ioc 0 a, g x)
    (tail : ∀ x, a < x → f x = g x) :
    IntegrableOn (fun x ↦ f x - b x) (Ioi 0) ∧
      (∫ x in Ioi 0, f x - b x) = ∫ x in Ioi 0, g x - b x := by
  rcases le_or_gt 0 a with ha | ha
  swap
  · have heq : EqOn (fun x ↦ f x - b x) (fun x ↦ g x - b x) (Ioi 0) := fun x hx ↦ by
      simp only [tail x (ha.trans (Set.mem_Ioi.1 hx))]
    exact ⟨hgb.congr_fun heq.symm measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi heq⟩
  have hb : IntegrableOn b (Ioc 0 a) := by
    apply IntegrableOn.congr_fun (hg.sub (hgb.mono_set (fun _ hx ↦ hx.1))) _ measurableSet_Ioc
    intro x _
    change g x - (g x - b x) = b x
    ring
  apply global_integral_replace ha (hf.sub hb) hgb
  · change (∫ x in Ioc 0 a, f x - b x) = ∫ x in Ioc 0 a, g x - b x
    rw [integral_sub hf hb, integral_sub hg hb, head]
  · intro x hx
    change f x - b x = g x - b x
    rw [tail x hx]

namespace Controls

variable {F : Profile} {A : AxisStage F} (c : Controls A)

/-- At the heat join the heated profile has the heat completion's moments. -/
private theorem heated_moments_at_match {B : ℝ}
    (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ Real.exp (-8)) {eta : ℝ}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta) :
    moments c.U (c.heatedE w.coefficients) c.heatJoin eta =
      moments (HeatedOutgoing.U F c.radius) (HeatedOutgoing.E F c.radius w.coefficients) c.heatJoin
          eta := by
  have he : moments c.U (c.heatedE w.coefficients) c.heatJoin eta =
      moments c.U c.E c.heatJoin eta := by
    ext i
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only [density, c.heatedE_before w.coefficients (p := (x, eta)) hx.2]
  rw [he,
      c.physical_moments hsep (X := c.heatJoin) le_rfl (physical_band_in_parameterInterval hη) hs]
  ext i
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hE := HeatedOutgoing.E_before_patch F c.radius w.coefficients eta x c.radius_pos hx.1
    (hx.2.trans
        (c.heatJoin_lt_radius.le.trans
          (HeatedOutgoing.entrance_before_patch F c.radius c.radius_pos).le))
  simp only [density, hE, HeatedOutgoing.U]

/-- The heated densities are integrable up to the heat join. -/
private theorem heated_density_integrable_at_match {B : ℝ}
    (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ Real.exp (-8)) {eta : ℝ}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta) (i : Fin 5) :
    IntegrableOn (fun x ↦ density (fun t ↦ c.U (t, eta))
      (fun t ↦ c.heatedE w.coefficients (t, eta)) x i) (Ioc 0 c.heatJoin) := by
  have physical_density_integrable (hsep : c.separation ≤ Real.exp (-8))
      {r eta : ℝ} (hr : 0 ≤ r) (hη : eta ∈ ReferencePath.parameterInterval)
      (hs : SmallDebt F c.debt eta) (i : Fin 5) :
      IntegrableOn (fun x ↦ density (fun t ↦ c.U (t, eta)) (fun t ↦ c.E (t, eta)) x i)
          (Ioc 0 r) := by
    apply IntegrableOn.congr_fun (regularDensity_integrable (c.profiles hsep)
      (c.admissible_nonnegative hr hη hs) i) _ measurableSet_Ioc
    exact fun x hx ↦ congrArg (fun q : Debt ↦ q i) (c.physical_density_eq hsep hx.1 eta).symm
  apply IntegrableOn.congr_fun
    (physical_density_integrable hsep c.heatJoin_pos.le (physical_band_in_parameterInterval hη) hs
        i)
    _ measurableSet_Ioc
  intro x hx
  simp only [density, c.heatedE_before w.coefficients (p := (x, eta)) hx.2]

/-- Past the heat join the heated profile has the heat completion's moments. -/
private theorem heated_moments {B : ℝ} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ Real.exp (-8)) {eta r : ℝ}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta)
    (hr : c.heatJoin ≤ r) :
    moments c.U (c.heatedE w.coefficients) r eta =
      moments (HeatedOutgoing.U F c.radius) (HeatedOutgoing.E F c.radius w.coefficients) r eta :=
  moments_propagate hr (fun i ↦ prefix_integrable_replace c.heatJoin_pos.le hr
      (c.heated_density_integrable_at_match w hsep hη hs i) (heated_outgoing_density_integrable w
          hη r i)
      fun x hx ↦ by
        rcases c.heated_fields_after w.coefficients (p := (x, eta)) hx with ⟨hU, hE⟩
        simp only [density, hU, hE])
    (heated_outgoing_density_integrable w hη r) (c.heated_moments_at_match w hsep hη hs)
    (fun _ hx ↦ c.heated_fields_after w.coefficients hx)

/-- Each moment row, renormalized by a background, transfers from the heat completion to the heated
profile. -/
private theorem heated_row_transfer {B : ℝ} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ Real.exp (-8)) {eta : ℝ}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta)
    (i : Fin 5) (background : ℝ → ℝ)
    (hg : IntegrableOn (fun x ↦ density (fun t ↦ HeatedOutgoing.U F c.radius (t, eta))
      (fun t ↦ HeatedOutgoing.E F c.radius w.coefficients (t, eta)) x i - background x) (Ioi 0)) :
    IntegrableOn (fun x ↦ density (fun t ↦ c.U (t, eta))
      (fun t ↦ c.heatedE w.coefficients (t, eta)) x i - background x) (Ioi 0) ∧
    (∫ x in Ioi 0, density (fun t ↦ c.U (t, eta))
      (fun t ↦ c.heatedE w.coefficients (t, eta)) x i - background x) =
    ∫ x in Ioi 0, density (fun t ↦ HeatedOutgoing.U F c.radius (t, eta))
      (fun t ↦ HeatedOutgoing.E F c.radius w.coefficients (t, eta)) x i - background x := by
  apply global_integral_replace_renormalized (a := c.heatJoin)
    (c.heated_density_integrable_at_match w hsep hη hs i)
    (heated_outgoing_density_integrable w hη c.heatJoin i) hg
    (congrArg (fun q : Debt ↦ q i) (c.heated_moments_at_match w hsep hη hs))
  intro x hx
  rcases c.heated_fields_after w.coefficients (p := (x, eta)) hx with ⟨hU, hE⟩
  simp only [density, hU, hE]

end Controls

/-- The pressure kernel of the heat completion is integrable, and the axis pressure datum is minus
its total. -/
private theorem heated_outgoing_halfKernel {F : Profile} {R B : ℝ}
    (w : HeatedOutgoing.CompensationWitness F R B) {eta : ℝ}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) :
    IntegrableOn (halfKernel (HeatedOutgoing.E F R w.coefficients) eta) (Ioi 0) ∧
      F.axisDatum eta =
        -(∫ x in Ioi 0, halfKernel (HeatedOutgoing.E F R w.coefficients) eta x) := by
  have he : halfKernel (HeatedOutgoing.E F R w.coefficients) eta =
      fun x ↦ HeatedOutgoing.canonicalKernel F R w.coefficients eta x / 2 :=
    funext (halfKernel_eq (HeatedOutgoing.E F R w.coefficients) eta)
  have ha := w.axisDatum_eq eta hη
  dsimp only [HeatedOutgoing.axisDatum] at ha
  rw [he, integral_div]
  exact ⟨(w.canonicalKernel_integrable eta hη).div_const 2, by linarith⟩

/-- The five global conditions are stated for the final fields. -/
structure FiveMomentCertificate (U E : Field) (powerH : ℝ → ℝ) (P0 eta : ℝ) : Prop where
  /-- The mass-moment density is integrable over positive squared radius. -/
  mass_integrable :
      IntegrableOn (fun x ↦ density (fun t ↦ U (t, eta)) (fun t ↦ E (t, eta)) x 0) (Ioi 0)
  /-- The transport-moment density is integrable over positive squared radius. -/
  transport_integrable :
      IntegrableOn (fun x ↦ density (fun t ↦ U (t, eta)) (fun t ↦ E (t, eta)) x 2) (Ioi 0)
  /-- The energy-moment density is integrable over positive squared radius. -/
  energy_integrable :
      IntegrableOn (fun x ↦ density (fun t ↦ U (t, eta)) (fun t ↦ E (t, eta)) x 3) (Ioi 0)
  /-- The angular density minus its power-law background is integrable over positive radius. -/
  angular_integrable :
      IntegrableOn (fun x ↦ density (fun t ↦ U (t, eta)) (fun t ↦ E (t, eta)) x 1 - powerH x)
      (Ioi 0)
  /-- The pressure half-kernel is integrable over positive squared radius. -/
  pressure_integrable : IntegrableOn (halfKernel E eta) (Ioi 0)
  /-- The total axial mass moment vanishes. -/
  mass_zero : (∫ x in Ioi 0, U (x, eta)) = 0
  /-- The total mixed axial-angular transport moment vanishes. -/
  transport_zero : (∫ x in Ioi 0, U (x, eta) * Real.sqrt (2 * x) * E (x, eta)) = 0
  /-- The total axial-square minus half swirl-square moment vanishes. -/
  energy_zero : (∫ x in Ioi 0, U (x, eta) ^ 2 - E (x, eta) ^ 2 / 2) = 0
  /-- The total angular moment after subtracting the power-law background vanishes. -/
  angular_zero : (∫ x in Ioi 0, Real.sqrt (2 * x) * E (x, eta) - powerH x) = 0
  /-- The axis pressure datum is minus the total pressure half-kernel integral. -/
  pressure_datum : P0 = -(∫ x in Ioi 0, halfKernel E eta x)

namespace Controls

variable {F : Profile} {A : AxisStage F} (c : Controls A)

/-- The heated pressure kernel is integrable with the axis datum as minus its total. -/
private theorem heated_pressure_data {B : ℝ} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ Real.exp (-8)) {eta : ℝ}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta) :
    IntegrableOn (halfKernel (c.heatedE w.coefficients) eta) (Ioi 0) ∧
      F.axisDatum eta = -(∫ x in Ioi 0, halfKernel (c.heatedE w.coefficients) eta x) := by
  have hg : IntegrableOn (fun x ↦ density (fun t ↦ HeatedOutgoing.U F c.radius (t, eta))
      (fun t ↦ HeatedOutgoing.E F c.radius w.coefficients (t, eta)) x 4 - 0) (Ioi 0) := by
    simp only [sub_zero]
    exact (heated_outgoing_halfKernel w hη).1
  have h := c.heated_row_transfer w hsep hη hs 4 (fun _ ↦ 0) hg
  simp only [sub_zero] at h
  exact ⟨h.1, (heated_outgoing_halfKernel w hη).2.trans (congrArg Neg.neg h.2).symm⟩

/-- The heated profile satisfies the five moment conditions. -/
private theorem heated_five_moments {B : ℝ} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hF : OutgoingProfile.EnergyBalanced F) (hsep : c.separation ≤ Real.exp (-8)) {eta : ℝ}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta) :
    FiveMomentCertificate c.U (c.heatedE w.coefficients) (OutgoingDilation.powerH F c.radius)
      (F.axisDatum eta) eta := by
  have h0g : IntegrableOn (fun x ↦ density (fun t ↦ HeatedOutgoing.U F c.radius (t, eta))
      (fun t ↦ HeatedOutgoing.E F c.radius w.coefficients (t, eta)) x 0 - 0) (Ioi 0) := by
    simp only [sub_zero]
    exact w.mass_integrable eta
  have h2g : IntegrableOn (fun x ↦ density (fun t ↦ HeatedOutgoing.U F c.radius (t, eta))
      (fun t ↦ HeatedOutgoing.E F c.radius w.coefficients (t, eta)) x 2 - 0) (Ioi 0) := by
    convert! w.angular_integrable eta using 1
    funext x
    change HeatedOutgoing.U F c.radius (x, eta) * Real.sqrt (2 * x) *
        HeatedOutgoing.E F c.radius w.coefficients (x, eta) - 0 = _
    unfold HeatedOutgoing.H
    ring
  have h3g : IntegrableOn (fun x ↦ density (fun t ↦ HeatedOutgoing.U F c.radius (t, eta))
      (fun t ↦ HeatedOutgoing.E F c.radius w.coefficients (t, eta)) x 3 - 0) (Ioi 0) := by
    simp only [sub_zero]
    exact w.energy_integrable eta hη
  have h0 := c.heated_row_transfer w hsep hη hs 0 (fun _ ↦ 0) h0g
  have h2 := c.heated_row_transfer w hsep hη hs 2 (fun _ ↦ 0) h2g
  have h3 := c.heated_row_transfer w hsep hη hs 3 (fun _ ↦ 0) h3g
  have h1 := c.heated_row_transfer w hsep hη hs 1 (OutgoingDilation.powerH F c.radius)
    (w.renormalized_integrable eta hη)
  have h4 := c.heated_pressure_data w hsep hη hs
  simp only [sub_zero] at h0 h2 h3
  refine ⟨h0.1, h2.1, h3.1, h1.1, h4.1, h0.2.trans (w.mass_zero eta), ?_,
    h3.2.trans (w.energy_zero hF eta hη), h1.2.trans (w.renormalized_zero eta hη), h4.2⟩
  refine h2.2.trans ?_
  convert! w.angular_zero eta using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  change HeatedOutgoing.U F c.radius (x, eta) * Real.sqrt (2 * x) *
      HeatedOutgoing.E F c.radius w.coefficients (x, eta) = _
  unfold HeatedOutgoing.H
  ring

end Controls

namespace Controls

variable {F : Profile} {A : AxisStage F} (c : Controls A)

/-- The physical profile family of the natural profile continued through activation. -/
noncomputable def seedProfiles : ProfileHistories.Profiles A.referenceInput.radialDomain :=
  TransitionRamp.physicalProfiles A.natural.profile.family A.scale_pos A.small
    c.referenceWidth_pos c.referenceWidth_small F.axisDatum_contDiff (κ := c.kappa)
    c.activationTime_pos c.before_big c.axialWidth_pos c.angularWidth_pos

/-- `X_i` lies below the heat join. -/
theorem Xi_lt_heatJoin (hsep : c.separation ≤ Real.exp (-8)) : Xi < c.heatJoin :=
  (c.shape_clock_after_Xi hsep).trans_lt
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num : (-8 : ℝ) < -5)) c.radius_pos)

/-- The activation collar ends before `X_i`. -/
theorem activation_collar_le_Xi : (4 / A.scale) * Real.exp c.referenceWidth ≤ Xi := by
  have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr c.before_big) c.reference.radius0_pos.le
  have hr : c.reference.radius0 * Real.exp c.reference.bigTime = 100 := by
    rw [TransitionRamp.StockReference.bigTime,
      Real.exp_log (div_pos (by norm_num) c.reference.radius0_pos),
      mul_div_cancel₀ _ c.reference.radius0_pos.ne']
  change c.reference.radius0 * Real.exp c.referenceWidth ≤ Xi
  exact (h.trans_eq hr).trans (by norm_num [Xi])

end Controls

/-! ## One ordinary smooth extension of the same physical nominal profile -/

namespace Controls

variable {F : Profile} {A : AxisStage F} (c : Controls A)

/-- The azimuthal profile blended into the extended heat completion. -/
noncomputable def extendedE (coef : ℝ → TerminalCompensation.Coeff) (p : Point) : ℝ :=
  c.E p + c.heatBlend p.1 * (ExtendedHeatedOutgoing.E F c.radius coef p - c.E p)
/-- The normalized extended azimuthal profile, the nominal `f` up to `X_i`. -/
noncomputable def extendedf (coef : ℝ → TerminalCompensation.Coeff) (p : Point) : ℝ :=
  if p.1 ≤ Xi then c.f p else c.extendedE coef p / Real.sqrt (2 * p.1)
/-- The extended pressure: the axis datum plus the primitive of `f²`. -/
noncomputable def extendedPi (coef : ℝ → TerminalCompensation.Coeff) (p : Point) : ℝ :=
  F.axisDatum p.2 + ProfileHistories.primitive (fun q ↦ c.extendedf coef q ^ 2) p

/-- The radial domain of the extended profiles. -/
noncomputable def extendedDomain : ProfileHistories.RadialDomain where
  carrier := {p | p ∈ c.admissibleDomain.carrier ∧ p.2 ∈ ExtendedHeatedOutgoing.parameterDomain}
  isOpen :=
      c.admissibleDomain.isOpen.inter
        (ExtendedHeatedOutgoing.parameterDomain_open.preimage continuous_snd)
  scale_mem := by
    intro p hp t ht
    exact ⟨c.admissibleDomain.scale_mem p hp.1 t ht, hp.2⟩

/-- The extended domain contains every point with `X ≥ 0` and small debt. -/
theorem extendedDomain_nonnegative {p : Point} (hX : 0 ≤ p.1)
    (hη : p.2 ∈ ReferencePath.parameterInterval) (he : p.2 ∈ ExtendedHeatedOutgoing.parameterDomain)
    (hs : SmallDebt F c.debt p.2) : p ∈ c.extendedDomain.carrier :=
  ⟨c.admissible_nonnegative hX hη hs, he⟩

/-- Before the heat join the extended profile is `E`. -/
theorem extendedE_before (coef : ℝ → TerminalCompensation.Coeff) {p : Point}
    (hp : p.1 ≤ c.heatJoin) : c.extendedE coef p = c.E p := by
  simp only [extendedE, c.heatBlend_before hp, zero_mul, add_zero]

/-- `E = √(2X) f` for the extended profiles. -/
private theorem extendedE_eq_sqrt_f (coef : ℝ → TerminalCompensation.Coeff)
    (hsep : c.separation ≤ Real.exp (-8)) {p : Point} (hX : 0 < p.1) :
    c.extendedE coef p = Real.sqrt (2 * p.1) * c.extendedf coef p := by
  by_cases hp : p.1 ≤ Xi
  · rw [extendedf, ite_eq_left hp, c.extendedE_before coef (hp.trans (c.Xi_lt_heatJoin hsep).le)]
    exact c.E_eq_sqrt_mul_f hsep hX
  · rw [extendedf, ite_eq_right hp, mul_div_cancel₀ _
      (Real.sqrt_pos.2 (show 0 < 2 * p.1 by positivity)).ne']

/-- The normalized extended azimuthal profile is smooth on the extended domain. -/
private theorem extendedf_smoothAt {B : ℝ} (w : ExtendedHeatedOutgoing.Witness F c.radius B)
    (hsep : c.separation ≤ Real.exp (-8)) {p : Point} (hp : p ∈ c.extendedDomain.carrier) :
    ContDiffAt ℝ ∞ (c.extendedf w.coefficients) p := by
  by_cases hX : 0 < p.1
  · have hroot : ContDiffAt ℝ ∞ (fun q : Point ↦ Real.sqrt (2 * q.1)) p :=
      (contDiffAt_const.mul contDiffAt_fst).sqrt (show 2 * p.1 ≠ 0 by positivity)
    have hc := c.E_smoothAt hsep hX hp.1.1.2 hp.1.2
    have hE : ContDiffAt ℝ ∞ (c.extendedE w.coefficients) p :=
      hc.add ((((ShapeTransition.radialSwitch_contDiff c.heatJoin_pos (by norm_num)).comp
        contDiff_fst).contDiffAt).mul ((w.fields_contDiffAt ⟨hX, hp.2⟩).1.sub hc))
    apply (hE.div hroot
      (Real.sqrt_pos.2 (show 0 < 2 * p.1 by positivity)).ne').congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hX)] with q hq
    apply (eq_div_iff (Real.sqrt_pos.2 (show 0 < 2 * q.1 by positivity)).ne').mpr
    simpa only [mul_comm] using (c.extendedE_eq_sqrt_f w.coefficients hsep hq).symm
  · have hb : p.1 < Xi := (le_of_not_gt hX).trans_lt Xi_pos
    apply (c.f_smoothAt hsep hp.1.1 hp.1.2).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds hb)] with q hq
    exact ite_eq_left hq.le

/-- The extended profiles as a profile family. -/
noncomputable def extendedProfiles {B : ℝ} (w : ExtendedHeatedOutgoing.Witness F c.radius B)
    (hsep : c.separation ≤ Real.exp (-8)) : ProfileHistories.Profiles c.extendedDomain where
  f := c.extendedf w.coefficients
  U := c.U
  f_smooth := fun _ hp ↦ (c.extendedf_smoothAt w hsep hp).contDiffWithinAt
  U_smooth := fun _ hp ↦ (c.U_smoothAt hsep hp.1.1 hp.1.2).contDiffWithinAt
  pressure0 := F.axisDatum
  pressure0_smooth := fun _ _ ↦ F.axisDatum_contDiff.contDiffAt

/-- On the physical parameter domain the extended profile is the heated one. -/
private theorem extendedE_physical (coef : ℝ → TerminalCompensation.Coeff) {p : Point}
    (hX : 0 < p.1) (hη : p.2 ∈ HeatedOutgoing.parameterDomain) :
    c.extendedE coef p = c.heatedE coef p := by
  unfold extendedE heatedE
  rw [show ExtendedHeatedOutgoing.E F c.radius coef p = HeatedOutgoing.E F c.radius coef p from
    ExtendedHeatedOutgoing.E_eq_physical F c.radius coef p.2 p.1 hη hX]

/-- On the physical parameter domain the extended pressure is the heated one. -/
private theorem extendedPi_physical (coef : ℝ → TerminalCompensation.Coeff)
    (hsep : c.separation ≤ Real.exp (-8)) {p : Point}
    (hX : 0 ≤ p.1) (hη : p.2 ∈ HeatedOutgoing.parameterDomain) :
    c.extendedPi coef p = c.heatedPi coef p := by
  unfold extendedPi heatedPi
  congr 1
  rw [ProfileHistories.primitive, intervalIntegral.integral_of_le hX]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change c.extendedf coef (x, p.2) ^ 2 = c.heatedE coef (x, p.2) ^ 2 / (2 * x)
  rw [← c.extendedE_physical coef (p := (x, p.2)) hx.1 hη,
    c.extendedE_eq_sqrt_f coef hsep hx.1, mul_pow,
    Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hx.1.le),
    mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hx.1.ne')]

/-- Up to `X_i` the extended fields are the seeds. -/
theorem extended_seed_fields (coef : ℝ → TerminalCompensation.Coeff)
    (hsep : c.separation ≤ Real.exp (-8)) {p : Point} (hp : p.1 ≤ Xi) :
    c.extendedf coef p = c.seedProfiles.f p ∧ c.U p = c.seedProfiles.U p := by
  rw [extendedf, ite_eq_left hp, c.f_before_Xi hp]
  exact ⟨rfl, (c.physical_before_Xi hsep hp).1⟩

/-- The heated azimuthal profile is positive for `X > 0`. -/
private theorem heatedE_positive {B : ℝ} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ Real.exp (-8)) {p : Point}
    (hX : 0 < p.1) (hη : p.2 ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt p.2) :
    0 < c.heatedE w.coefficients p := by
  by_cases hp : p.1 ≤ c.heatJoin
  · rw [c.heatedE_before w.coefficients hp]
    exact c.E_positive hsep hX (physical_band_in_parameterInterval hη) hs
  · rw [c.heatedE_after w.coefficients (lt_of_not_ge hp)]
    exact w.positive p.2 p.1 hη hX

/-- The heated pressure is `-½ ∫_X^∞ E² / x`. -/
private theorem heated_pressure_canonical {B : ℝ}
    (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ Real.exp (-8)) {X eta : ℝ} (hX : 0 ≤ X)
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta) :
    c.heatedPi w.coefficients (X, eta) =
      -(1 / 2 : ℝ) * ∫ x in Ioi X, c.heatedE w.coefficients (x, eta) ^ 2 / x := by
  have hp := c.heated_pressure_data w hsep hη hs
  change F.axisDatum eta + (∫ x in Ioc 0 X, halfKernel (c.heatedE w.coefficients) eta x) = _
  rw [hp.2, canonical_past_identity hp.1 hX]
  simp_rw [halfKernel_eq]
  rw [integral_div]
  ring

/-- Up to `X_i` the extended pressure is the seed pressure. -/
private theorem extended_seed_pressure (coef : ℝ → TerminalCompensation.Coeff)
    (hsep : c.separation ≤ Real.exp (-8)) {p : Point} (hX : 0 ≤ p.1) (hp : p.1 ≤ Xi) :
    c.extendedPi coef p = c.seedProfiles.pressure p := by
  unfold extendedPi
  change F.axisDatum p.2 + ProfileHistories.primitive (fun q ↦ c.extendedf coef q ^ 2) p =
    F.axisDatum p.2 + ProfileHistories.primitive (fun q ↦ c.seedProfiles.f q ^ 2) p
  congr 1
  rw [ProfileHistories.primitive, ProfileHistories.primitive,
    intervalIntegral.integral_of_le hX, intervalIntegral.integral_of_le hX]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change c.extendedf coef (x, p.2) ^ 2 = c.seedProfiles.f (x, p.2) ^ 2
  rw [(c.extended_seed_fields coef hsep (p := (x, p.2)) (hx.2.trans hp)).1]

/-- Past the heat join the heated pressure is that of the heat completion. -/
private theorem heated_pressure_after {B : ℝ} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ Real.exp (-8)) {X eta : ℝ} (hX : c.heatJoin ≤ X)
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta) :
    c.heatedPi w.coefficients (X, eta) = HeatedOutgoing.Pi F c.radius w.coefficients (X, eta) := by
  have heated_outgoing_pressure_prefix {F : Profile} {R B : ℝ}
      (w : HeatedOutgoing.CompensationWitness F R B) {eta X : ℝ}
      (hη : eta ∈ HeatedOutgoing.parameterDomain) (hX : 0 ≤ X) :
      F.axisDatum eta + moments (HeatedOutgoing.U F R)
        (HeatedOutgoing.E F R w.coefficients) X eta 4 =
        HeatedOutgoing.Pi F R w.coefficients (X, eta) := by
    rw [(heated_outgoing_halfKernel w hη).2]
    change -(∫ x in Ioi 0, halfKernel _ eta x) + (∫ x in Ioc 0 X, halfKernel _ eta x) = _
    rw [canonical_past_identity (heated_outgoing_halfKernel w hη).1 hX]
    simp_rw [halfKernel_eq]
    rw [integral_div]
    unfold HeatedOutgoing.Pi HeatedOutgoing.canonicalKernel
    ring
  change F.axisDatum eta + moments c.U (c.heatedE w.coefficients) X eta 4 = _
  rw [c.heated_moments w hsep hη hs hX]
  exact heated_outgoing_pressure_prefix w hη (c.heatJoin_pos.le.trans hX)

end Controls

/-- The five moment certificate transfers to profiles that agree for `x > 0`. -/
theorem FiveMomentCertificate.congr {U E V G : Field} {powerH : ℝ → ℝ} {P0 eta : ℝ}
    (h : FiveMomentCertificate U E powerH P0 eta)
    (he : ∀ x : ℝ, 0 < x → V (x, eta) = U (x, eta) ∧ G (x, eta) = E (x, eta)) :
    FiveMomentCertificate V G powerH P0 eta := by
  refine ⟨h.mass_integrable.congr_fun ?_ measurableSet_Ioi,
    h.transport_integrable.congr_fun ?_ measurableSet_Ioi,
    h.energy_integrable.congr_fun ?_ measurableSet_Ioi,
    h.angular_integrable.congr_fun ?_ measurableSet_Ioi,
    h.pressure_integrable.congr_fun ?_ measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi ?_).trans h.mass_zero,
    (setIntegral_congr_fun measurableSet_Ioi ?_).trans h.transport_zero,
    (setIntegral_congr_fun measurableSet_Ioi ?_).trans h.energy_zero,
    (setIntegral_congr_fun measurableSet_Ioi ?_).trans h.angular_zero,
    h.pressure_datum.trans (congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioi ?_))⟩
  all_goals intro x hx; simp only [density, halfKernel, (he x hx).1, (he x hx).2]

/-- One common nominal profile. All functions of `Witness` are computed from these
retained witnesses; the debt condition is the explicit normalized IFT test. -/
structure Witness (F : Profile) where
  /-- The natural entrance stage, with its scale and normalization. -/
  axis : AxisStage F
  /-- The scalar clock choices of the continuation. -/
  controls : Controls axis
  /-- The outgoing profile satisfies its energy-balance condition. -/
  energy_balanced : OutgoingProfile.EnergyBalanced F
  /-- The constant `C` in the heat coefficient bounds `‖c‖, ‖∂_η c‖ ≤ C / switchRadius`. -/
  heatBound : ℝ
  /-- The heat coefficients that cancel the extended heat debts. -/
  heat : ExtendedHeatedOutgoing.Witness F controls.radius heatBound
  /-- The continuation separation parameter is at most `exp (-8)`. -/
  separated : controls.separation ≤ Real.exp (-8)
  /-- The extended moment debt satisfies the smallness conditions at every allowed parameter. -/
  debt_small : ∀ eta ∈ HeatedOutgoing.parameterDomain, SmallDebt F controls.debt eta

namespace Witness

variable {F : Profile} (W : Witness F)

/-- The normalized azimuthal profile of the nominal profile. -/
noncomputable def f : Field := W.controls.extendedf W.heat.coefficients
/-- The axial profile of the nominal profile. -/
noncomputable def U : Field := W.controls.U
/-- The azimuthal profile of the nominal profile. -/
noncomputable def E : Field := W.controls.extendedE W.heat.coefficients
/-- The pressure of the nominal profile. -/
noncomputable def Pi : Field := W.controls.extendedPi W.heat.coefficients
/-- The radial domain of the nominal profile. -/
noncomputable def domain : ProfileHistories.RadialDomain := W.controls.extendedDomain
/-- The physical nominal profiles as a profile family on the admissible domain. -/
noncomputable def profiles : ProfileHistories.Profiles W.domain :=
  W.controls.extendedProfiles W.heat W.separated

/-- The domain contains every point with `X ≥ 0` in the physical parameter domain. -/
theorem domain_contains {p : Point} (hX : 0 ≤ p.1) (hη : p.2 ∈ HeatedOutgoing.parameterDomain) :
    p ∈ W.domain.carrier := W.controls.extendedDomain_nonnegative hX
  (physical_band_in_parameterInterval hη) (ExtendedHeatedOutgoing.physicalBand_subset hη)
    (W.debt_small p.2 hη)

/-- Compactness of the physical band gives one common open parameter interval
for all nonnegative radii, with the same fields and repair coefficients. -/
theorem exists_parameter_interval :
    ∃ a : ℝ, 1 < a ∧ a < 3 / 2 ∧ ∀ X : ℝ, 0 ≤ X →
      ∀ eta ∈ Ioo (-a) a, (X, eta) ∈ W.domain.carrier := by
  let V : Set ℝ := {eta | (0, eta) ∈ W.domain.carrier}
  have hv : IsOpen V := W.domain.isOpen.preimage (continuous_const.prodMk continuous_id)
  have hb : HeatedOutgoing.parameterDomain ⊆ V := fun _ hη ↦ W.domain_contains le_rfl hη
  obtain ⟨a, ha, ha', hV⟩ := ExtendedHeatedOutgoing.exists_symmetric_neighborhood hv hb
  refine ⟨a, ha, ha', ?_⟩
  intro X hX eta hη
  have hp := hV hη
  exact W.controls.extendedDomain_nonnegative hX hp.1.1.2 hp.2 hp.1.2

/-- `E = √(2X) f` for `X > 0`. -/
theorem E_eq_sqrt_f {p : Point} (hX : 0 < p.1) : W.E p = Real.sqrt (2 * p.1) * W.f p :=
  W.controls.extendedE_eq_sqrt_f W.heat.coefficients W.separated hX

/-- The azimuthal profile is positive for `X > 0`. -/
theorem E_positive {p : Point} (hX : 0 < p.1) (hη : p.2 ∈ HeatedOutgoing.parameterDomain) :
    0 < W.E p := by
  change 0 < W.controls.extendedE W.heat.coefficients p
  rw [W.controls.extendedE_physical W.heat.coefficients hX hη]
  exact W.controls.heatedE_positive W.heat.physical W.separated hX hη (W.debt_small p.2 hη)

/-- The nominal profile satisfies the five moment conditions. -/
theorem five_moments {eta : ℝ} (hη : eta ∈ HeatedOutgoing.parameterDomain) :
    FiveMomentCertificate W.U W.E (OutgoingDilation.powerH F W.controls.radius) (F.axisDatum eta)
        eta := by
  apply (W.controls.heated_five_moments W.heat.physical W.energy_balanced W.separated hη
    (W.debt_small eta hη)).congr
  intro x hx
  exact ⟨rfl, W.controls.extendedE_physical W.heat.coefficients hx hη⟩

/-- The nominal pressure is `Π(X) = -½ ∫_X^∞ E² / x`. -/
theorem pressure_canonical {X eta : ℝ} (hX : 0 ≤ X) (hη : eta ∈ HeatedOutgoing.parameterDomain) :
    W.Pi (X, eta) = -(1 / 2 : ℝ) * ∫ x in Ioi X, W.E (x, eta) ^ 2 / x := by
  change W.controls.extendedPi W.heat.coefficients (X, eta) = _
  rw [W.controls.extendedPi_physical W.heat.coefficients W.separated hX hη]
  have hc :=
      W.controls.heated_pressure_canonical W.heat.physical W.separated hX hη (W.debt_small eta hη)
  rw [show W.heat.physical.coefficients = W.heat.coefficients from rfl] at hc
  rw [hc]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change W.controls.heatedE W.heat.coefficients (x, eta) ^ 2 / x = W.E (x, eta) ^ 2 / x
  rw [show W.E (x, eta) = W.controls.heatedE W.heat.coefficients (x, eta) from
    W.controls.extendedE_physical W.heat.coefficients (hX.trans_lt hx) hη]

/-- Up to `X_i` the nominal fields are the seeds. -/
theorem seed_agreement {p : Point} (hX : 0 ≤ p.1) (hp : p.1 ≤ Xi) :
    W.f p = W.controls.seedProfiles.f p ∧ W.U p = W.controls.seedProfiles.U p ∧
      W.Pi p = W.controls.seedProfiles.pressure p := by
  exact ⟨(W.controls.extended_seed_fields W.heat.coefficients W.separated hp).1,
    (W.controls.extended_seed_fields W.heat.coefficients W.separated hp).2,
    W.controls.extended_seed_pressure W.heat.coefficients W.separated hX hp⟩

/-- Past the heat join the nominal fields are the heat completion. -/
theorem heat_agreement {p : Point} (hX : W.controls.heatJoin < p.1)
    (hη : p.2 ∈ HeatedOutgoing.parameterDomain) :
    W.U p = HeatedOutgoing.U F W.controls.radius p ∧
    W.E p = HeatedOutgoing.E F W.controls.radius W.heat.physical.coefficients p ∧
    W.Pi p = HeatedOutgoing.Pi F W.controls.radius W.heat.physical.coefficients p := by
  have hx := W.controls.heatJoin_pos.trans hX
  refine ⟨(W.controls.heated_fields_after W.heat.coefficients hX).1, ?_, ?_⟩
  · exact (W.controls.extendedE_physical W.heat.coefficients hx hη).trans
      (W.controls.heatedE_after W.heat.coefficients hX)
  · exact (W.controls.extendedPi_physical W.heat.coefficients W.separated hx.le hη).trans
      (W.controls.heated_pressure_after W.heat.physical W.separated hX.le hη (W.debt_small p.2 hη))

/-- Past the heat join the nominal moments are those of the heat completion. -/
theorem moments_after {r eta : ℝ} (hr : W.controls.heatJoin ≤ r)
    (hη : eta ∈ HeatedOutgoing.parameterDomain) :
    moments W.U W.E r eta =
      moments (HeatedOutgoing.U F W.controls.radius)
        (HeatedOutgoing.E F W.controls.radius W.heat.physical.coefficients) r eta := by
  rw [← W.controls.heated_moments W.heat.physical W.separated hη (W.debt_small eta hη) hr]
  ext i
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have he := W.controls.extendedE_physical W.heat.coefficients (p := (x, eta)) hx.1 hη
  simp only [density, E, U, he, show W.heat.physical.coefficients = W.heat.coefficients from rfl]

/-- The axial field is unchanged after the matching patch, at every parameter. -/
theorem U_outgoing {p : Point} (hp : W.controls.heatJoin < p.1) :
    W.U p = OutgoingDilation.U F W.controls.radius p :=
  (W.controls.physical_after_match hp).1

/-- Past the pulse end the axial profile and its mass vanish. -/
theorem after_pulse_open {r eta : ℝ} (hr : W.controls.heatJoin < r)
    (hp : (r, eta) ∈ W.domain.carrier)
    (hfar : OutgoingDilation.pulseEndRadius F W.controls.radius ≤ r) :
    W.U (r, eta) = 0 ∧ (∫ x in Ioc 0 r, W.U (x, eta)) = 0 := by
  have ho := OutgoingDilation.after_pulse F W.controls.radius eta r W.controls.radius_pos
    (W.controls.heatJoin_pos.trans hr) hfar
  exact ⟨(W.U_outgoing hr).trans ho.1, (W.controls.physical_mass_after W.separated hr.le hp.1.1.2
      hp.1.2).trans ho.2.1⟩

/-- Past the matching radius the extension is the same extended heat field;
this equality has no restriction to the closed physical parameter band. -/
private theorem E_extended_after_radius {p : Point} (hp : W.controls.radius ≤ p.1) :
    W.E p = ExtendedHeatedOutgoing.E F W.controls.radius W.heat.coefficients p := by
  change W.controls.E p + W.controls.heatBlend p.1 *
    (ExtendedHeatedOutgoing.E F W.controls.radius W.heat.coefficients p - W.controls.E p) = _
  rw [W.controls.heatBlend_after hp]
  ring

/-- Between `X_R` and the patch radius `E` is the dilated outgoing profile. -/
theorem E_outgoing_before_patch {X eta : ℝ} (hR : W.controls.radius ≤ X)
    (hp : X ≤ OutgoingDilation.patchRadius F W.controls.radius) :
    W.E (X, eta) = OutgoingDilation.E F W.controls.radius (X, eta) := by
  rw [W.E_extended_after_radius hR]
  exact ExtendedHeatedOutgoing.E_before_patch F W.controls.radius W.heat.coefficients eta X
    W.controls.radius_pos (W.controls.radius_pos.trans_le hR) hp

/-- Between the patch and the switch radius `E` is the dilated outgoing profile. -/
theorem E_outgoing_between_patch_and_switch {X eta : ℝ} (hR : W.controls.radius ≤ X)
    (hp : OutgoingDilation.patchRadius F W.controls.radius *
      OutgoingDilation.compensationPatch.right ≤ X)
    (hK : X ≤ OutgoingDilation.switchRadius F W.controls.radius) :
    W.E (X, eta) = OutgoingDilation.E F W.controls.radius (X, eta) := by
  rw [W.E_extended_after_radius hR]
  exact ExtendedHeatedOutgoing.E_between_patch_and_switch F W.controls.radius W.heat.coefficients
      eta X
    W.controls.radius_pos (W.controls.radius_pos.trans_le hR) hp hK

end Witness

/-- Retain the cutoff margin from the same analytic input construction;
later ACT existence uses this margin without rechoosing the axis data. -/
theorem prepare_axis_with_cutoff (F : Profile) (hP : 2 ≤ F.data.core.P) {j : ℝ}
    (hj : NaturalAxisData.SmallParameters F.data.h j) :
    ∃ prep : AxisPreparation F j, ∀ eta ∈ Icc (-1 : ℝ) 1,
      |NaturalAxisData.Z F.data.h j F.axisDatum eta| ≤ prep.delta →
        99 / 100 < NaturalAxisData.chi F.data.h j prep.sigma eta := by
  have he := NaturalAxisCoefficients.ideal_prefix_analytic_inputs (NaturalAxisRange.ofSmall hj)
    (SchedulePressure.admissible F.data) hP
    (fun y hy ↦ SchedulePressure.clockWeight_ideal F.data hy)
    (fun y hy ↦ SchedulePressure.shapeExponent_ideal F.data hy)
  have hd : F.axisDatum = PressureDatum.pressure
      (SchedulePressure.clockWeight F.data) (SchedulePressure.shapeExponent F.data) :=
    F.axisDatum_eq.trans (SchedulePressure.axisPressure_eq F.data)
  rw [← hd] at he
  obtain ⟨delta, sigma, hdelta, hsigma, hcut, ⟨inputs⟩⟩ := he
  exact ⟨⟨delta, sigma, hdelta, hsigma, inputs, 1, one_pos⟩, hcut⟩

end NavierStokes.NominalProfile
