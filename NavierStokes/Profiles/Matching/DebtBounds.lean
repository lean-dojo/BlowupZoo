/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Assembly.Nominal

/-!
# Quantitative bounds for the five-row matching debt

Proposition B.8 matches the five radial moment functions `M, I, J, S, C_p` by fixed bumps after
restoring `Gᵢ` to `4η`. The debt the bumps must cancel has two parts: the contribution of the
prefix `0 ≤ x ≤ x_sep`, which vanishes as the amplitude `C` grows by (B.38) and (B.39), and the
restoration error, which is linear in the endpoint drift `Gᵢ - 4η` of (B.32). The two are
estimated separately, with constants fixed in the order of Remark B.9. The incoming fields are
extended smoothly off their strip by explicit clamps, so global smooth integral estimates apply
without an extension hypothesis.

## Main definitions

* `extendedDebt`: the five-row debt of the clamped fields.
* `MatchingBounds`: the matching bounds of Proposition B.8 for given controls.

## Main results

* `extendedDebt_bound`: the debt splits into a vanishing prefix term and a drift term.
* `exists_ordered_matching_threshold`: the thresholds hold for every incoming solution and every
  later control.
* `exists_ordered_matching_continuation`: the same with the entrance profile of the activation
  continuation.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition B.8: the debt bounds (B.38) and (B.39) and the restoration error, with
  constants in the order (B.40) of Remark B.9.
-/

public section

open NavierStokes.FiveProfileMoments (Debt)

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators

namespace NavierStokes.MatchingDebtBounds

/-- Points `(X, η)` of the profile plane. -/
abbrev Point := ℝ × ℝ
/-- Scalar fields on the profile plane. -/
abbrev Field := Point → ℝ

/-! ## Smooth extensions which preserve the entire parameter germ

The incoming fields are smooth on their natural open strip. These explicit
retractions allow the global smooth integral estimates to be used without
assuming a global extension as additional data.
-/

/-- A smooth retraction of `ℝ` into the open parameter interval that is the identity for
`η² ≤ 21/20`. -/
noncomputable def parameterClamp (eta : ℝ) : ℝ :=
  eta * (1 - OutgoingSchedule.sigma (20 * (eta ^ 2 - 1) - 1))

/-- The parameter clamp is smooth. -/
private theorem parameterClamp_smooth : ContDiff ℝ ∞ parameterClamp :=
  contDiff_id.mul (contDiff_const.sub (OutgoingSchedule.sigma_contDiff.comp
    ((contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const)).sub contDiff_const)))

/-- The parameter clamp lands in the open parameter interval. -/
private theorem parameterClamp_mem (eta : ℝ) :
    parameterClamp eta ∈ ReferencePath.parameterInterval := by
  have hs0 := OutgoingSchedule.sigma_nonneg (20 * (eta ^ 2 - 1) - 1)
  have hs1 := OutgoingSchedule.sigma_le_one (20 * (eta ^ 2 - 1) - 1)
  have hnorm : |parameterClamp eta| < 11 / 10 := by
    by_cases h : eta ^ 2 < 11 / 10
    · have he : |eta| < 11 / 10 := by nlinarith [sq_abs eta, abs_nonneg eta]
      calc
        |parameterClamp eta| = |eta| * (1 - OutgoingSchedule.sigma (20 * (eta ^ 2 - 1) - 1)) := by
          rw [parameterClamp, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1)]
        _ ≤ |eta| := mul_le_of_le_one_right (abs_nonneg eta) (by linarith)
        _ < 11 / 10 := he
    · have hs := OutgoingSchedule.sigma_one (show 1 ≤ 20 * (eta ^ 2 - 1) - 1 by linarith)
      simp only [parameterClamp, hs, sub_self, mul_zero, abs_zero]
      norm_num
  simpa only [ReferencePath.parameterInterval, NaturalAxisCoefficients.window, mem_Ioo,
    neg_div] using abs_lt.mp hnorm

/-- Near every `η ∈ [-1, 1]` the parameter clamp is the identity. -/
private theorem parameterClamp_eventuallyEq {eta : ℝ} (hη : eta ∈ Icc (-1 : ℝ) 1) :
    parameterClamp =ᶠ[𝓝 eta] id := by
  have hs : eta ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one eta).mpr (abs_le.mpr hη)
  have hn : {x : ℝ | x ^ 2 < 21 / 20} ∈ 𝓝 eta :=
    (continuousAt_id.pow 2).eventually (Iio_mem_nhds (by linarith : eta ^ 2 < 21 / 20))
  filter_upwards [hn] with x hx
  simp [parameterClamp, OutgoingSchedule.sigma_zero (by linarith : 20 * (x ^ 2 - 1) - 1 ≤ 0)]

/-- A smooth radial retraction `X σ(sX + 2)` that is the identity for `X ≥ 0` and keeps `sX > -20`.
-/
noncomputable def radialClamp (scale X : ℝ) : ℝ :=
  X * OutgoingSchedule.sigma (scale * X + 2)

/-- The radial clamp fixes nonnegative radii. -/
private theorem radialClamp_eq {scale X : ℝ} (hscale : 0 < scale) (hX : 0 ≤ X) :
    radialClamp scale X = X := by
  simp [radialClamp, OutgoingSchedule.sigma_one (show 1 ≤ scale * X + 2 by
    linarith [mul_nonneg hscale.le hX])]

/-- The open strip `sX > -20`, `η` in the open parameter interval, on which the incoming fields are
smooth. -/
noncomputable def strip (scale : ℝ) : Set Point :=
  {p | -20 < scale * p.1 ∧ p.2 ∈ ReferencePath.parameterInterval}

/-- A function of `η` composed with the parameter clamp, defined on all of `ℝ`. -/
noncomputable def extendParameter (g : ℝ → ℝ) (eta : ℝ) : ℝ := g (parameterClamp eta)

/-- A field composed with both clamps, defined on the whole plane. -/
noncomputable def extendField (scale : ℝ) (f : Field) (p : Point) : ℝ :=
  f (radialClamp scale p.1, parameterClamp p.2)

/-- A function smooth on the parameter interval has a smooth global extension. -/
private theorem extendParameter_smooth {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g ReferencePath.parameterInterval) :
    ContDiff ℝ ∞ (extendParameter g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro eta
  exact (hg.contDiffAt
      (ReferencePath.parameterInterval_open.mem_nhds (parameterClamp_mem eta))).comp
    eta parameterClamp_smooth.contDiffAt

/-- A field smooth on the strip has a smooth global extension. -/
private theorem extendField_smooth {scale : ℝ} (hscale : 0 < scale) {f : Field}
    (hf : ContDiffOn ℝ ∞ f (strip scale)) : ContDiff ℝ ∞ (extendField scale f) := by
  have hopen : IsOpen (strip scale) :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
      (ReferencePath.parameterInterval_open.preimage continuous_snd)
  have hmem (X : ℝ) : -20 < scale * radialClamp scale X := by
    have hs1 := OutgoingSchedule.sigma_le_one (scale * X + 2)
    rcases le_or_gt (scale * X + 2) 0 with h | h
    · simp [radialClamp, OutgoingSchedule.sigma_zero h]
    rcases le_or_gt 0 X with hX | hX
    · rw [radialClamp_eq hscale hX]
      linarith [mul_nonneg hscale.le hX]
    · have hm : scale * X ≤ scale * X * OutgoingSchedule.sigma (scale * X + 2) := by
        nlinarith [mul_neg_of_pos_of_neg hscale hX]
      dsimp [radialClamp]
      nlinarith
  have hr : ContDiff ℝ ∞ (radialClamp scale) := contDiff_id.mul
    (OutgoingSchedule.sigma_contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
  exact (hf.contDiffAt (hopen.mem_nhds ⟨hmem p.1, parameterClamp_mem p.2⟩)).comp p
    ((hr.contDiffAt.comp p contDiffAt_fst).prodMk
        (parameterClamp_smooth.contDiffAt.comp p contDiffAt_snd))

/-- The extension agrees with the function near every `η ∈ [-1, 1]`, so all `η`-jets are preserved.
-/
private theorem extendParameter_eventuallyEq {eta : ℝ} (hη : eta ∈ Icc (-1 : ℝ) 1)
    (g : ℝ → ℝ) : extendParameter g =ᶠ[𝓝 eta] g :=
  (parameterClamp_eventuallyEq hη).fun_comp g

/-- For `X ≥ 0` the extended field agrees with the field near every `η ∈ [-1, 1]`. -/
private theorem extendField_slice_eventuallyEq {scale X eta : ℝ} (hscale : 0 < scale)
    (hX : 0 ≤ X) (hη : eta ∈ Icc (-1 : ℝ) 1) (f : Field) :
    (fun e ↦ extendField scale f (X, e)) =ᶠ[𝓝 eta] (fun e ↦ f (X, e)) := by
  filter_upwards [parameterClamp_eventuallyEq hη] with e he
  simp only [extendField, radialClamp_eq hscale hX, he, id_eq]

/-! ## The five-row debt vector and its jets -/

/-- The five matching debts `(M, I, J, S, C_p)` of the restoration and moment repair at matching
radius `R`, separation `r` and match fraction `b`, as functions of `η`. -/
noncomputable def resetVector (R r b : ℝ) (u f : Field) (Gi A : ℝ → ℝ)
    (eta : ℝ) : Debt :=
  ![ShapeTransition.resetDebtM u Gi r b eta,
    ShapeTransition.resetDebtI R f A r eta,
    ShapeTransition.resetDebtJ R u f Gi A r b eta,
    ShapeTransition.resetDebtS R u f Gi A r b eta,
    ShapeTransition.resetDebtP R f A r eta]

/-- The debt vector is smooth in `η` when the fields and data are smooth. -/
private theorem resetVector_smooth {R r b : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (hrb : r ≤ b)
    {u f : Field} {Gi A : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hGi : ContDiff ℝ ∞ Gi) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (resetVector R r b u f Gi A) := by
  obtain ⟨huM, huI, huJ, huS, huP⟩ := ShapeTransition.rows_contDiff hR hr.le hu hf
  have hg4 : ContDiff ℝ ∞ (fun e : ℝ ↦ 4 * e) := contDiff_const.mul contDiff_id
  obtain ⟨hiM, hiI, hiJ, hiS, hiP⟩ := ShapeTransition.ideal_rows_contDiff r hg4 hA
  obtain ⟨hrM, hrJ, hrS⟩ := ShapeTransition.restore_debts_contDiff hr hrb hGi hA
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (huM.sub hiM).add hrM
  · exact huI.sub hiI
  · exact (huJ.sub hiJ).add hrJ
  · exact (huS.sub hiS).add hrS
  · exact huP.sub hiP

/-- Jet bound for the debt vector in terms of the component integrals. -/
private theorem resetVector_jet_bound {R r b : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (hrb : r ≤ b)
    {u f : Field} {Gi A : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hGi : ContDiff ℝ ∞ Gi) (hA : ContDiff ℝ ∞ A) (n : ℕ) (eta : ℝ) :
    ‖iteratedFDeriv ℝ n (resetVector R r b u f Gi A) eta‖ ≤
      ShapeTransition.resetDebtJetSize n R r b u f Gi A eta := by
  have hd := resetVector_smooth hR hr hrb hu hf hGi hA
  have hle : ‖iteratedFDeriv ℝ n (resetVector R r b u f Gi A) eta‖ ≤
      ∑ i : Fin 5, |iteratedDeriv n (fun e ↦ resetVector R r b u f Gi A e i) eta| := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun i ↦ ?_
    have hc : (iteratedDeriv n (resetVector R r b u f Gi A) eta) i =
        iteratedDeriv n (fun e ↦ resetVector R r b u f Gi A e i) eta := by
      have he := (ContinuousLinearMap.proj i : Debt →L[ℝ] ℝ).iteratedFDeriv_comp_left
        (x := eta) hd.contDiffAt (mod_cast le_top : (n : WithTop ℕ∞) ≤ ∞)
      have h := (congrArg (fun L ↦ L (fun _ : Fin n ↦ (1 : ℝ))) he).symm
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_def] at h
      exact h
    rw [Real.norm_eq_abs, hc]
    exact Finset.single_le_sum (f := fun i : Fin 5 ↦
      |iteratedDeriv n (fun e ↦ resetVector R r b u f Gi A e i) eta|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  convert! hle using 1
  simp [resetVector, ShapeTransition.resetDebtJetSize, Fin.sum_univ_succ, add_assoc]

/-- The debt at `η` depends only on the fields on `[0, r] × {η}` and on `Gᵢ(η)`. -/
private theorem resetVector_congr {R r b eta : ℝ} (hr : 0 ≤ r)
    {u₁ u₂ f₁ f₂ : Field} {Gi₁ Gi₂ A : ℝ → ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) r, u₁ (x, eta) = u₂ (x, eta))
    (hf : ∀ x ∈ Icc (0 : ℝ) r, f₁ (x, eta) = f₂ (x, eta))
    (hG : Gi₁ eta = Gi₂ eta) :
    resetVector R r b u₁ f₁ Gi₁ A eta = resetVector R r b u₂ f₂ Gi₂ A eta := by
  have he (x : ℝ) (hx : x ∈ Icc (0 : ℝ) r) :
      ShapeTransition.scaledE R f₁ (x, eta) = ShapeTransition.scaledE R f₂ (x, eta) := by
    simp only [ShapeTransition.scaledE, hf x hx]
  have hI {g₁ g₂ : ℝ → ℝ} (h : ∀ x ∈ Icc (0 : ℝ) r, g₁ x = g₂ x) :
      ∫ x in (0 : ℝ)..r, g₁ x = ∫ x in (0 : ℝ)..r, g₂ x :=
    intervalIntegral.integral_congr fun x hx ↦ h x (by simpa only [uIcc_of_le hr] using hx)
  have hm : ShapeTransition.rowM u₁ r eta = ShapeTransition.rowM u₂ r eta := hI hu
  have hi : ShapeTransition.rowI R f₁ r eta = ShapeTransition.rowI R f₂ r eta :=
    hI fun x hx ↦ by simp only [he x hx]
  have hj : ShapeTransition.rowJ R u₁ f₁ r eta = ShapeTransition.rowJ R u₂ f₂ r eta :=
    hI fun x hx ↦ by simp only [hu x hx, he x hx]
  have hs : ShapeTransition.rowS R u₁ f₁ r eta = ShapeTransition.rowS R u₂ f₂ r eta :=
    hI fun x hx ↦ by simp only [hu x hx, he x hx]
  have hp : ShapeTransition.rowP R f₁ r eta = ShapeTransition.rowP R f₂ r eta :=
    hI fun x hx ↦ by simp only [he x hx]
  simp only [resetVector, ShapeTransition.resetDebtM, ShapeTransition.resetDebtI,
    ShapeTransition.resetDebtJ, ShapeTransition.resetDebtS, ShapeTransition.resetDebtP,
    hm, hi, hj, hs, hp, ShapeTransition.restoreDebtM, ShapeTransition.restoreDebtJ,
    ShapeTransition.restoreDebtS, ShapeTransition.restoreDensityJ, ShapeTransition.restoreDensityS,
    ShapeTransition.restoreDefect, ShapeTransition.restore, hG]

section SeedFields

variable {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A)

/-- The globally extended, rescaled seed axial velocity. -/
noncomputable def extendedU : Field :=
  ShapeTransition.scaledFamily c.radius (extendField A.scale c.seedU)

/-- The globally extended, rescaled shaped amplitude of (B.34). -/
noncomputable def extendedF : Field :=
  ShapeTransition.scaledFamily c.radius (ShapeTransition.shapeField NominalProfile.Xi c.shapeTime
    (extendParameter c.initialShape) (extendField A.scale c.seedF))

/-- The debt vector computed from the extended fields. -/
noncomputable def extendedDebt : ℝ → Debt :=
  resetVector c.radius c.separation NominalProfile.matchFraction (extendedU c) (extendedF c)
    (extendParameter c.initialAxial) (NominalProfile.idealAmplitude F)

/-- The extended axial velocity is smooth. -/
private theorem extendedU_smooth : ContDiff ℝ ∞ (extendedU c) :=
  ShapeTransition.scaledFamily_contDiff c.radius (extendField_smooth A.scale_pos c.seedU_smooth)

/-- The extended amplitude is smooth. -/
private theorem extendedF_smooth : ContDiff ℝ ∞ (extendedF c) :=
  ShapeTransition.scaledFamily_contDiff c.radius
    (ShapeTransition.shapeField_contDiff NominalProfile.Xi_pos c.shapeTime_pos
      (extendParameter_smooth c.initialShape_smooth)
          (extendField_smooth A.scale_pos c.seedF_smooth))

/-- The extended debt is smooth when the separation is below `e⁻⁸`. -/
private theorem extendedDebt_smooth (hsep : c.separation ≤ Real.exp (-8)) :
    ContDiff ℝ ∞ (extendedDebt c) :=
  resetVector_smooth c.radius_pos.le c.separation_pos
    (hsep.trans (Real.exp_le_exp.mpr (by norm_num : (-8 : ℝ) ≤ -5)))
    (extendedU_smooth c) (extendedF_smooth c) (extendParameter_smooth c.initialAxial_smooth)
    (NominalProfile.idealAmplitude_smooth F)

/-- Near each `η ∈ [-1, 1]` the extended debt is the debt of the constructed profiles. -/
private theorem extendedDebt_eventuallyEq {eta : ℝ} (hη : eta ∈ Icc (-1 : ℝ) 1) :
    extendedDebt c =ᶠ[𝓝 eta] c.transitionDebt := by
  filter_upwards [parameterClamp_eventuallyEq hη] with e he
  change resetVector _ _ _ _ _ _ _ e = resetVector _ _ _ _ _ _ _ e
  apply resetVector_congr c.separation_pos.le
  · intro x hx
    simp only [extendedU, ShapeTransition.scaledFamily, extendField,
      NominalProfile.Controls.rawU, radialClamp_eq A.scale_pos (mul_nonneg c.radius_pos.le hx.1),
          he, id_eq]
  · intro x hx
    simp only [extendedF, ShapeTransition.scaledFamily, ShapeTransition.shapeField,
      extendField, extendParameter, NominalProfile.Controls.rawF, NominalProfile.Controls.shapedF,
      radialClamp_eq A.scale_pos (mul_nonneg c.radius_pos.le hx.1), he, id_eq]
  · simp only [extendParameter, he, id_eq]

/-- The control debt is locally the negative of the extended debt vector. -/
private theorem debt_eventuallyEq_negative_extended (hsep : c.separation ≤ Real.exp (-8))
    {eta : ℝ} (hη : eta ∈ Icc (-1 : ℝ) 1) :
    c.debt =ᶠ[𝓝 eta] (fun e ↦ -extendedDebt c e) := by
  filter_upwards [extendedDebt_eventuallyEq c hη,
    ReferencePath.parameterInterval_open.mem_nhds
      (NaturalAxisCoefficients.original_interval_interior hη)] with e he heJ
  rw [c.debt_eq_neg_transitionDebt hsep heJ, he]

/-- Bounds on the seed fields, before the shape modification or any moment integration. They are
supplied by the ordered construction `exists_ordered_matching_threshold`. -/
structure SeedJets (N : ℕ) (B K BJ : ℝ) : Prop where
  /-- The seed axial velocity has `η`-jets bounded by `B`. -/
  axial : ∀ X, 0 ≤ X → ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
    |iteratedDeriv n (fun e ↦ c.seedU (X, e)) eta| ≤ B
  /-- The seed amplitude has `η`-jets bounded by `K/C`. -/
  angular : ∀ X, 0 ≤ X → ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
    |iteratedDeriv n (fun e ↦ c.seedF (X, e)) eta| ≤ K / A.normalization
  /-- The initial log-shape `ℓᵢ` has `η`-jets bounded by `B_J`. -/
  logarithm : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
    |iteratedDeriv n c.initialShape eta| ≤ BJ

/-- `R x_sep = Xᵢ e^{T_sh}`: the separation is the endpoint of (B.34) in the coordinate `x = X/R`.
-/
private theorem radius_mul_separation : c.radius * c.separation =
    NominalProfile.Xi * Real.exp c.shapeTime :=
  ShapeTransition.resetRadius_mul_separation _ _ _ _
    (mul_pos A.normalization_pos F.data.core.P_pos).ne'

/-- The debt splits into a prefix part that vanishes as `x_sep → 0`, as in (B.39), and a restoration
part controlled by the endpoint drift `δ` of `Gᵢ - 4η`. -/
private theorem extendedDebt_bound {N : ℕ} {B K BJ BG KA delta : ℝ}
    (hj : SeedJets c N B K BJ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hBJ : 1 ≤ BJ)
    (hBG : 0 ≤ BG) (hKA : 0 ≤ KA) (hd : 0 ≤ delta) (hC : 1 ≤ A.normalization)
    (hsep : c.separation ≤ Real.exp (-8))
    (hshape : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
      |iteratedDeriv n ShapeTransition.logShape eta| ≤ BJ)
    (hG : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
      |iteratedDeriv n (fun e : ℝ ↦ 4 * e) eta| ≤ BG)
    (hA : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
      |iteratedDeriv n (NominalProfile.idealAmplitude F) eta| ≤ KA)
    (hdef : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
      |iteratedDeriv n (fun e ↦ c.initialAxial e - 4 * e) eta| ≤ delta)
    {n : ℕ} (hn : n ≤ N) {eta : ℝ} (hη : eta ∈ Icc (-1 : ℝ) 1) :
    ‖iteratedFDeriv ℝ n (extendedDebt c) eta‖ ≤
      ShapeTransition.vanishingDebtBound n B
        (ShapeTransition.shapeJetConstant N NominalProfile.Xi c.shapeTime BJ K)
        (NominalProfile.Xi * Real.exp c.shapeTime) BG KA c.separation A.normalization +
      ShapeTransition.restorationBound n BG KA delta := by
  have hrb : c.separation ≤ NominalProfile.matchFraction :=
    hsep.trans (Real.exp_le_exp.mpr (by norm_num : (-8 : ℝ) ≤ -5))
  apply (resetVector_jet_bound c.radius_pos.le c.separation_pos hrb
    (extendedU_smooth c) (extendedF_smooth c) (extendParameter_smooth c.initialAxial_smooth)
    (NominalProfile.idealAmplitude_smooth F) n eta).trans
  apply ShapeTransition.resetDebtJetSize_bound c.radius_pos.le c.separation_pos hrb
    NominalProfile.matchFraction_lt_one.le (radius_mul_separation c) hB
    (ShapeTransition.shapeJetConstant_nonneg N (zero_le_one.trans hBJ) hK) hC hBG hKA hd
    (extendedU_smooth c) (extendedF_smooth c) (extendParameter_smooth c.initialAxial_smooth)
    (NominalProfile.idealAmplitude_smooth F) n eta
  · intro x hx k hk
    have hx0 := mul_nonneg c.radius_pos.le hx.1.le
    change |iteratedDeriv k (fun e ↦ extendField A.scale c.seedU (c.radius * x, e)) eta| ≤ B
    rw [(extendField_slice_eventuallyEq A.scale_pos hx0 hη c.seedU).iteratedDeriv_eq k]
    exact hj.axial _ hx0 eta hη k (hk.trans hn)
  · intro x hx k hk
    have hx0 := mul_nonneg c.radius_pos.le hx.1.le
    have hxL : c.radius * x ≤ NominalProfile.Xi * Real.exp c.shapeTime := by
      rw [← radius_mul_separation c]
      exact mul_le_mul_of_nonneg_left hx.2 c.radius_pos.le
    change |iteratedDeriv k (fun e ↦ ShapeTransition.shapeField NominalProfile.Xi c.shapeTime
      (extendParameter c.initialShape) (extendField A.scale c.seedF) (c.radius * x, e)) eta| ≤ _
    apply ShapeTransition.shapeField_jets_uniform NominalProfile.Xi_pos A.normalization_pos
      c.shapeTime_pos hxL (extendParameter_smooth c.initialShape_smooth) hBJ hK N eta _ _ _ _ k
      (hk.trans hn)
    · intro _ m hm
      rw [(extendField_slice_eventuallyEq A.scale_pos hx0 hη c.seedF).iteratedDeriv_eq m]
      exact hj.angular _ hx0 eta hη m hm
    · intro hX e
      simp only [extendField, radialClamp_eq A.scale_pos hx0, extendParameter]
      exact c.seedF_held hX (parameterClamp_mem e)
    · intro m hm
      rw [(extendParameter_eventuallyEq hη c.initialShape).iteratedDeriv_eq m]
      exact hj.logarithm eta hη m hm
    · exact hshape eta hη
  · exact fun k hk ↦ hG eta hη k (hk.trans hn)
  · exact fun k hk ↦ hA eta hη k (hk.trans hn)
  · intro k hk
    have he : (fun e ↦ extendParameter c.initialAxial e - 4 * e) =ᶠ[𝓝 eta]
        (fun e ↦ c.initialAxial e - 4 * e) :=
      (extendParameter_eventuallyEq hη c.initialAxial).sub EventuallyEq.rfl
    rw [he.iteratedDeriv_eq k]
    exact hdef eta hη k (hk.trans hn)

end SeedFields

/-! ## A finite-order budget, with separate vanishing and drift terms -/

/-- The linear factor `1 + 2^{N+1} K_A + 2^N (1 + 2 B_G)` multiplying the endpoint drift. -/
noncomputable def driftFactor (N : ℕ) (BG KA : ℝ) : ℝ :=
  1 + 2 * (2 ^ N * KA) + 2 ^ N * (1 + 2 * BG)

/-- The drift factor is positive. -/
private theorem driftFactor_pos (N : ℕ) {BG KA : ℝ} (hBG : 0 ≤ BG) (hKA : 0 ≤ KA) :
    0 < driftFactor N BG KA := by unfold driftFactor; positivity

/-- A smooth function has jets up to order `N` bounded on `[-1, 1]` by some `B ≥ 1`. -/
private theorem compact_scalar_jets {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N, |iteratedDeriv n g eta| ≤ B := by
  obtain ⟨B, _, hb⟩ := JetBounds.exists_finiteJetBound (m := N)
    (K := Icc (-1 : ℝ) 1) isCompact_Icc (fun _ _ ↦ hg.contDiffAt.of_le (by simp))
  refine ⟨max B 1, le_max_right _ _, ?_⟩
  intro eta hη n hn
  have h := hb n hn eta hη
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-- Constants that depend only on the fixed outgoing witness and the order `N`; in particular they
precede `j`, `Λ` and `C`. -/
structure FixedBounds (F : OutgoingProfile.Profile) (N : ℕ) where
  /-- The operator bound of the debt normalization. -/
  normalizer : ℝ
  /-- The normalizer is positive. -/
  normalizer_pos : 0 < normalizer
  /-- Normalization multiplies finite jet bounds by at most the normalizer. -/
  normalize : ∀ d : ℝ → Debt, ContDiff ℝ ∞ d → ∀ D : ℝ, 0 ≤ D →
    JetBounds.FiniteJetBound N d (Icc (-1 : ℝ) 1) D →
    JetBounds.FiniteJetBound N (NominalProfile.normalizedDebt F d) (Icc (-1 : ℝ) 1) (normalizer * D)
  /-- Jet bound for the target axial profile `4η`. -/
  axial : ℝ
  /-- Jet bound for the ideal amplitude. -/
  angular : ℝ
  /-- Jet bound for the target log-shape `log f`. -/
  logarithm : ℝ
  /-- The axial bound is at least `1`. -/
  axial_one : 1 ≤ axial
  /-- The angular bound is at least `1`. -/
  angular_one : 1 ≤ angular
  /-- `4η` satisfies the axial bound. -/
  axial_jets : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
    |iteratedDeriv n (fun e : ℝ ↦ 4 * e) eta| ≤ axial
  /-- The ideal amplitude satisfies the angular bound. -/
  angular_jets : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
    |iteratedDeriv n (NominalProfile.idealAmplitude F) eta| ≤ angular
  /-- `log f` satisfies the logarithm bound. -/
  logarithm_jets : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
    |iteratedDeriv n ShapeTransition.logShape eta| ≤ logarithm

/-- A chosen set of fixed bounds; they exist by compactness of `[-1, 1]`. -/
private noncomputable def fixedBounds (F : OutgoingProfile.Profile) (N : ℕ) : FixedBounds F N :=
  Classical.choice <| by
    obtain ⟨K, hK, hnorm⟩ := FiveProfileMoments.compact_normalizedDebt_jets
      (Icc (-1 : ℝ) 1) isCompact_Icc (NominalProfile.idealAmplitude_smooth F)
      NominalProfile.idealU_smooth (fun e ↦ (NominalProfile.idealAmplitude_pos F e).ne') N
    obtain ⟨BG, hBG, hG⟩ := compact_scalar_jets (contDiff_const.mul contDiff_id :
      ContDiff ℝ ∞ (fun e : ℝ ↦ 4 * e)) N
    obtain ⟨KA, hKA, hA⟩ := compact_scalar_jets (NominalProfile.idealAmplitude_smooth F) N
    obtain ⟨BJ, -, hJ⟩ := compact_scalar_jets ShapeTransition.logShape_contDiff N
    exact ⟨⟨K, hK, hnorm, BG, KA, BJ, hBG, hKA, hG, hA, hJ⟩⟩

/-- The sum over orders `n ≤ N` of the vanishing prefix bounds at the matching data of the
construction. -/
noncomputable def prefixBudget {F : OutgoingProfile.Profile} {N : ℕ} (q : FixedBounds F N)
    (B K BJ T C : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), |ShapeTransition.vanishingDebtBound n B
    (ShapeTransition.shapeJetConstant N NominalProfile.Xi T BJ K) (NominalProfile.Xi * Real.exp T)
    q.axial q.angular (ShapeTransition.separation T C F.data.core.P) C|

/-- The normalized debt has `N` jets bounded by the normalizer times the prefix budget plus `δ`
times the drift factor. -/
private theorem normalized_debt_bound {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) {N : ℕ} (q : FixedBounds F N) {B K BJ delta : ℝ}
    (hj : SeedJets c N B K BJ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hBJ : 1 ≤ BJ)
    (hqJ : q.logarithm ≤ BJ) (hd : 0 ≤ delta) (hd1 : delta ≤ 1)
    (hC : 1 ≤ A.normalization) (hsep : c.separation ≤ Real.exp (-8))
    (hdef : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
      |iteratedDeriv n (fun e ↦ c.initialAxial e - 4 * e) eta| ≤ delta) :
    JetBounds.FiniteJetBound N (NominalProfile.normalizedDebt F c.debt) (Icc (-1 : ℝ) 1)
      (q.normalizer * (prefixBudget q B K BJ c.shapeTime A.normalization +
        delta * driftFactor N q.axial q.angular)) := by
  let D :=
      prefixBudget q B K BJ c.shapeTime A.normalization + delta * driftFactor N q.axial q.angular
  have hD : 0 ≤ D := add_nonneg (by unfold prefixBudget; positivity)
    (mul_nonneg hd
        (driftFactor_pos N (zero_le_one.trans q.axial_one) (zero_le_one.trans q.angular_one)).le)
  have hraw : JetBounds.FiniteJetBound N (fun e ↦ -extendedDebt c e) (Icc (-1 : ℝ) 1) D := by
    intro n hn eta hη
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_fun_neg, norm_neg,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    apply (extendedDebt_bound c hj hB hK hBJ (zero_le_one.trans q.axial_one)
      (zero_le_one.trans q.angular_one) hd hC hsep
      (fun e he k hk ↦ (q.logarithm_jets e he k hk).trans hqJ)
      q.axial_jets q.angular_jets hdef hn hη).trans
    have hp : (2 : ℝ) ^ n ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hn
    have hG := zero_le_one.trans q.axial_one
    have hA := zero_le_one.trans q.angular_one
    refine add_le_add ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun n ↦ |ShapeTransition.vanishingDebtBound n B _ _ q.axial q.angular
        (ShapeTransition.separation c.shapeTime A.normalization F.data.core.P) A.normalization|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))) ?_
    unfold ShapeTransition.restorationBound driftFactor
    gcongr
  have hnorm := q.normalize (fun e ↦ -extendedDebt c e) (extendedDebt_smooth c hsep).neg D hD hraw
  intro n hn eta hη
  have he : NominalProfile.normalizedDebt F c.debt =ᶠ[𝓝 eta]
      NominalProfile.normalizedDebt F (fun e ↦ -extendedDebt c e) := by
    filter_upwards [debt_eventuallyEq_negative_extended c hsep hη] with e he
    simp only [NominalProfile.normalizedDebt, he]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, he.iteratedDeriv_eq n,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hnorm n hn eta hη

/-- Small logarithmic control of order `N` and tolerance `ε` for the continuation, on `[-1, 1]`. -/
@[expose]
noncomputable def SmallControl {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) (N : ℕ) (eps : ℝ) : Prop :=
  c.reference.SmallLogControl (Icc (-1 : ℝ) 1) N eps
    c.activationTime c.kappa c.axialWidth c.angularWidth

/-- Small control is monotone in the tolerance. -/
theorem SmallControl.mono {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    {c : NominalProfile.Controls A} {N : ℕ} {eps eps' : ℝ}
    (hc : SmallControl c N eps) (he : eps ≤ eps') : SmallControl c N eps' :=
  TransitionRamp.StockReference.SmallLogControl.mono c.reference hc le_rfl he

/-- Small control of a higher order implies it for lower orders. -/
theorem SmallControl.of_le {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    {c : NominalProfile.Controls A} {N M : ℕ} {eps : ℝ}
    (hc : SmallControl c M eps) (hNM : N ≤ M) : SmallControl c N eps where
  finish_before := hc.finish_before
  axial_jets := fun y hy eta hη n hn ↦ hc.axial_jets y hy eta hη n (hn.trans hNM)
  positive_log_jets := fun y hy eta hη n hn hn0 ↦
    hc.positive_log_jets y hy eta hη n (hn.trans hNM) hn0
  log_value := hc.log_value

/-- The endpoint drift `Gᵢ - 4η` is bounded by `K_n/Λ + ε + |j|` in each `η`-derivative, as in
(B.32). -/
theorem endpoint_drift {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) {N : ℕ} {eps : ℝ} (hc : SmallControl c N eps)
    {eta : ℝ} (hη : eta ∈ Icc (-1 : ℝ) 1) {n : ℕ} (hn : n ≤ N) :
    |iteratedDeriv n (fun e ↦ c.initialAxial e - 4 * e) eta| ≤
      ReferenceJetBounds.jetConstant A.preparation.inputs.coefficients 0 n / A.scale + eps +
          |A.j| :=
  TransitionRamp.endpointU_four_eta_jet_bound A.preparation.inputs A.scale_pos A.small
    F.axisDatum_contDiff A.natural.profile c.referenceWidth_pos c.referenceWidth_small
    c.reference_before_big.le hc hn hη

/-- The drift allowance `min 1 (ρ/(4 N_q D))` that keeps the drift part of the debt below `ρ/4`. -/
noncomputable def driftBudget {F : OutgoingProfile.Profile} {N : ℕ}
    (q : FixedBounds F N) (rho : ℝ) : ℝ :=
  min 1 (rho / (4 * (q.normalizer * driftFactor N q.axial q.angular)))

/-- The drift budget is positive. -/
private theorem driftBudget_pos {F : OutgoingProfile.Profile} {N : ℕ}
    (q : FixedBounds F N) {rho : ℝ} (hrho : 0 < rho) : 0 < driftBudget q rho := by
  have hd := driftFactor_pos N (zero_le_one.trans q.axial_one) (zero_le_one.trans q.angular_one)
  exact lt_min zero_lt_one (div_pos hrho (mul_pos (by norm_num) (mul_pos q.normalizer_pos hd)))

/-- The drift budget is at most `1`. -/
private theorem driftBudget_le_one {F : OutgoingProfile.Profile} {N : ℕ}
    (q : FixedBounds F N) (rho : ℝ) : driftBudget q rho ≤ 1 := min_le_left _ _

/-- If the prefix budget is below `ρ/(4 N_q)` and the drift below its budget, every normalized debt
jet of order `≤ N` is below `ρ`. -/
private theorem normalized_debt_small_of_budgets {F : OutgoingProfile.Profile}
    {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) {N : ℕ} (q : FixedBounds F N) {B K BJ rho : ℝ}
    (hj : SeedJets c N B K BJ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hBJ : 1 ≤ BJ)
    (hqJ : q.logarithm ≤ BJ) (hrho : 0 < rho)
    (hC : 1 ≤ A.normalization) (hsep : c.separation ≤ Real.exp (-8))
    (hp : prefixBudget q B K BJ c.shapeTime A.normalization < rho / (4 * q.normalizer))
    (hdef : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
      |iteratedDeriv n (fun e ↦ c.initialAxial e - 4 * e) eta| ≤ driftBudget q rho) :
    ∀ n ≤ N, ∀ eta ∈ Icc (-1 : ℝ) 1,
      ‖iteratedFDeriv ℝ n (NominalProfile.normalizedDebt F c.debt) eta‖ < rho := by
  have hb := normalized_debt_bound c q hj hB hK hBJ hqJ
    (driftBudget_pos q hrho).le (driftBudget_le_one q rho) hC hsep hdef
  have hpre : q.normalizer * prefixBudget q B K BJ c.shapeTime A.normalization < rho / 4 := by
    have hh := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) q.normalizer_pos)).mp hp
    nlinarith
  have hrest : q.normalizer * (driftBudget q rho * driftFactor N q.axial q.angular) ≤ rho / 4 := by
    have hd := driftFactor_pos N (zero_le_one.trans q.axial_one) (zero_le_one.trans q.angular_one)
    have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (mul_pos q.normalizer_pos hd))).mp
      (min_le_right 1 (rho / (4 * (q.normalizer * driftFactor N q.axial q.angular))))
    change driftBudget q rho * (4 * (q.normalizer * driftFactor N q.axial q.angular)) ≤ rho at hm
    nlinarith
  intro n hn eta hη
  exact (hb n hn eta hη).trans_lt (by nlinarith)

/-- The matching bounds of Proposition B.8 for given controls: the transition ends before `e⁻⁸`, the
normalized debt is small, and the logarithmic slope of (B.34) stays in `[11/20, 13/20]`. -/
structure MatchingBounds {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) (N : ℕ) (rho : ℝ) : Prop where
  /-- The shape transition ends before the restoration patch: `x_sep < e⁻⁸`. -/
  separation : c.separation < Real.exp (-8)
  /-- The normalized debt has jets of order `≤ N` below `ρ`. -/
  normalized_jets : ∀ n ≤ N, ∀ eta ∈ Icc (-1 : ℝ) 1,
    ‖iteratedFDeriv ℝ n (NominalProfile.normalizedDebt F c.debt) eta‖ < rho
  /-- The logarithmic slope `1/2 + ∂_y log(CE)` along (B.34) lies in `[11/20, 13/20]`. -/
  shape_slope : ∀ y : ℝ, ∀ eta ∈ Icc (-1 : ℝ) 1,
    11 / 20 ≤ 1 / 2 + deriv (fun s ↦ ShapeTransition.logProfile A.normalization c.shapeTime
      c.initialShape (s, eta)) y ∧
    1 / 2 + deriv (fun s ↦ ShapeTransition.logProfile A.normalization c.shapeTime
      c.initialShape (s, eta)) y ≤ 13 / 20

/-- Matching bounds put the debt inside the domain of the fixed nonlinear moment solver. -/
theorem MatchingBounds.smallDebt {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    {c : NominalProfile.Controls A} {N : ℕ} {rho : ℝ} (hb : MatchingBounds c N rho)
    (hr : rho ≤ NominalProfile.resetSolver.radius) {eta : ℝ} (hη : eta ∈ Icc (-1 : ℝ) 1) :
    NominalProfile.SmallDebt F c.debt eta := by
  have hh := hb.normalized_jets 0 (Nat.zero_le _) eta hη
  rw [norm_iteratedFDeriv_zero] at hh
  exact hh.trans_le hr

/-- Finite jets of the coefficients produced by the fixed nonlinear inverse. The constant depends
only on the order and that inverse; the debt target `τ^{N+1}` is met by the ordered construction
`exists_ordered_matching_threshold`. -/
theorem resetCoefficients_jet_control (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F},
      ∀ c : NominalProfile.Controls A, c.separation ≤ Real.exp (-8) →
      ∀ tau : ℝ, 0 < tau → tau ≤ min 1 (NominalProfile.resetSolver.radius / 2) →
      JetBounds.FiniteJetBound N (NominalProfile.normalizedDebt F c.debt)
        (Icc (-1 : ℝ) 1) (tau ^ (N + 1)) →
      JetBounds.FiniteJetBound N (NominalProfile.resetCoefficients F c.debt)
        (Icc (-1 : ℝ) 1) (K * tau) := by
  obtain ⟨K, hK, hsolver⟩ := FiveProfileMoments.smooth_solver_parameter_jets
    NominalProfile.resetSolver.smooth NominalProfile.resetSolver.norm_bound N
  refine ⟨K, hK, ?_⟩
  intro F A c hsep tau htau hmax hdebt n hn eta hη
  let f := NominalProfile.normalizedDebt F (fun e ↦ -extendedDebt c e)
  have hf : ContDiff ℝ ∞ f :=
    FiveProfileMoments.normalizedDebt_contDiff (NominalProfile.idealAmplitude_smooth F)
      NominalProfile.idealU_smooth (extendedDebt_smooth c hsep).neg
      (fun e ↦ (NominalProfile.idealAmplitude_pos F e).ne')
  have he : NominalProfile.normalizedDebt F c.debt =ᶠ[𝓝 eta] f := by
    filter_upwards [debt_eventuallyEq_negative_extended c hsep hη] with e he
    simp only [f, NominalProfile.normalizedDebt, he]
  have hfj : ∀ k ≤ N, ‖iteratedFDeriv ℝ k f eta‖ ≤ tau ^ (N + 1) := by
    intro k hk
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← he.iteratedDeriv_eq k,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hdebt k hk eta hη
  have hec : NominalProfile.resetCoefficients F c.debt =ᶠ[𝓝 eta]
      (NominalProfile.resetSolver.solve ∘ f) := he.fun_comp NominalProfile.resetSolver.solve
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hec.iteratedDeriv_eq n,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hsolver f hf tau eta htau hmax hfj n hn

/-- The thresholds hold for every incoming coefficient solution and every later control satisfying
the logarithmic control estimate, so a smaller control tolerance needs no new incoming profile. -/
private theorem exists_ordered_matching_threshold (F : OutgoingProfile.Profile) (N : ℕ)
    {rho : ℝ} (hrho : 0 < rho) :
    ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧
      ∀ j : ℝ, |j| ≤ eps → ∀ hj : NaturalAxisData.SmallParameters F.data.h j,
      ∀ prep : NominalProfile.AxisPreparation F j,
      ∃ Λ0 : ℝ, 1 ≤ Λ0 ∧ prep.scaleBound ≤ Λ0 ∧
        ∀ Λ : ℝ, ∀ hΛlarge : prep.scaleBound ≤ Λ, Λ0 ≤ Λ →
        ∃ T : ℝ, 0 < T ∧ ∃ C0 : ℝ, 1 ≤ C0 ∧
          NaturalEntrance.entranceNormalization prep.inputs Λ prep.delta ≤ C0 ∧
          ∀ C : ℝ, ∀ hClarge : NaturalEntrance.entranceNormalization prep.inputs Λ prep.delta ≤ C,
          C0 ≤ C → ∀ E : NaturalEntrance.EntranceProfile prep.inputs Λ C,
          ∀ c :
              NominalProfile.Controls
              (NominalProfile.AxisStage.ofEntrance hj prep Λ C hΛlarge hClarge E),
          c.shapeTime = T → SmallControl c N eps → MatchingBounds c N rho := by
  let q := fixedBounds F N
  let delta := driftBudget q rho
  have hd : 0 < delta := driftBudget_pos q hrho
  have hd1 : delta ≤ 1 := driftBudget_le_one q rho
  let eps := delta / 3
  have heps : 0 < eps := by dsimp [eps]; positivity
  have heps1 : eps ≤ 1 := by dsimp [eps]; linarith
  refine ⟨eps, heps, heps1, ?_⟩
  intro j hjbound hj prep
  obtain ⟨D, _, hDb⟩ := TransitionRamp.finite_majorant
    (fun n ↦ ReferenceJetBounds.jetConstant prep.inputs.coefficients 0 n) N
  let naturalScale := AxisReference.stabilityScale prep.inputs.coefficients.epsilon
    (NaturalProfile.profileErrorConstant prep.inputs)
  let Λ0 := max (max (max 1 prep.scaleBound) naturalScale) (3 * D / delta)
  have hL1 : 1 ≤ Λ0 := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hLprep : prep.scaleBound ≤ Λ0 :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨Λ0, hL1, hLprep, ?_⟩
  intro Λ hΛlarge hΛ0
  have hΛ : 0 < Λ := zero_lt_one.trans_le (hL1.trans hΛ0)
  have hnatural : naturalScale ≤ Λ := (le_max_right _ _).trans ((le_max_left _ _).trans hΛ0)
  have hLD : 3 * D / delta ≤ Λ := (le_max_right _ _).trans hΛ0
  have hcoef (n : ℕ) (hn : n ≤ N) :
      ReferenceJetBounds.jetConstant prep.inputs.coefficients 0 n / Λ ≤ delta / 3 := by
    apply (div_le_iff₀ hΛ).mpr
    have hm := (div_le_iff₀ hd).mp hLD
    nlinarith [hDb n hn]
  obtain ⟨B, hB, K, hK, BJ0, hBJ0, hseed⟩ := TransitionRamp.ordered_seed_bounds
    prep.inputs hΛ hj prep.sigma_pos hnatural F.axisDatum_contDiff N
  let BJ := max BJ0 q.logarithm
  have hBJ : 1 ≤ BJ := hBJ0.trans (le_max_left _ _)
  have hqJ : q.logarithm ≤ BJ := le_max_right _ _
  obtain ⟨T, hT, hslopes⟩ := ShapeTransition.exists_duration (2 * BJ) (by positivity)
  have hpre : ∀ᶠ C : ℝ in atTop, prefixBudget q B K BJ T C < rho / (4 * q.normalizer) :=
    (by unfold prefixBudget; simpa only [abs_zero, Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range (N + 1)) fun n _ ↦
          (ShapeTransition.vanishingDebtBound_tendsto
        n B _ _ q.axial q.angular T F.data.core.P_pos.ne').abs :
      Tendsto (prefixBudget q B K BJ T) atTop (𝓝 0)).eventually
      (gt_mem_nhds (div_pos hrho (by have := q.normalizer_pos; positivity)))
  have hsep := ShapeTransition.separation_eventually_before T F.data.core.P_pos (-8)
  obtain ⟨Cmin, hmin⟩ := eventually_atTop.mp (hpre.and hsep)
  let C0 := max (max 1 (NaturalEntrance.entranceNormalization prep.inputs Λ prep.delta)) Cmin
  have hC01 : 1 ≤ C0 := (le_max_left _ _).trans (le_max_left _ _)
  have hC0norm : NaturalEntrance.entranceNormalization prep.inputs Λ prep.delta ≤ C0 :=
    (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨T, hT, C0, hC01, hC0norm, ?_⟩
  intro C hClarge hC0 E c hcT hc
  have hC1 : 1 ≤ C := hC01.trans hC0
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hlarge := hmin C ((le_max_right _ _).trans hC0)
  have hfields :=
      hseed C hCpos E.profile c.referenceWidth c.referenceWidth_pos c.referenceWidth_small
    c.activationTime c.kappa c.axialWidth c.angularWidth c.before_big c.axialWidth_pos
    c.angularWidth_pos (hc.mono heps1)
  have hsj : SeedJets c N B K BJ := by
    refine ⟨?_, ?_, ?_⟩
    · intro X hX eta hη n hn
      exact (hfields.1 X hX eta hη n hn).2
    · intro X hX eta hη n hn
      exact (hfields.1 X hX eta hη n hn).1
    · intro eta hη n hn
      exact (hfields.2 eta hη n hn).1.trans (le_max_left _ _)
  have hcsep : c.separation < Real.exp (-8) := by
    simp only [NominalProfile.Controls.separation, hcT]
    exact hlarge.2
  have hcp : prefixBudget q B K BJ c.shapeTime C < rho / (4 * q.normalizer) := by grind
  have hdef : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
      |iteratedDeriv n (fun e ↦ c.initialAxial e - 4 * e) eta| ≤ driftBudget q rho := by
    intro eta hη n hn
    have hh := endpoint_drift c hc hη hn
    change _ ≤ ReferenceJetBounds.jetConstant prep.inputs.coefficients 0 n / Λ + eps + |j| at hh
    apply hh.trans
    change ReferenceJetBounds.jetConstant prep.inputs.coefficients 0 n / Λ + eps + |j| ≤ delta
    have hjb : |j| ≤ delta / 3 := hjbound
    dsimp [eps]
    linarith [hcoef n hn]
  refine ⟨hcsep, normalized_debt_small_of_budgets c q hsj (zero_le_one.trans hB)
    (zero_le_one.trans hK) hBJ hqJ hrho hC1 hcsep.le hcp hdef, ?_⟩
  intro y eta hη
  have hli := hsj.logarithm eta hη 0 (Nat.zero_le _)
  have hlog := (q.logarithm_jets eta hη 0 (Nat.zero_le _)).trans hqJ
  simp only [iteratedDeriv_zero] at hli hlog
  have hdata : |ShapeTransition.logShape eta - c.initialShape eta| ≤ 2 * BJ :=
    (abs_sub _ _).trans (by linarith)
  simp only [hcT]
  exact hslopes c.initialShape C y eta hdata

/-- Ordered existence with the entrance profile of the activation continuation. The profile is
chosen before the final control order and tolerance, and the same controls keep the continuation
cone and the matching-debt bounds. -/
theorem exists_ordered_matching_continuation (F : OutgoingProfile.Profile) (N : ℕ)
    {rho : ℝ} (hrho : 0 < rho) (hradius : rho ≤ NominalProfile.resetSolver.radius) :
    ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧
      ∀ j : ℝ, |j| ≤ eps → ∀ hj : NaturalAxisData.SmallParameters F.data.h j,
      ∀ prep : NominalProfile.AxisPreparation F j,
      ∀ nu : ℝ, 0 < nu →
      (∀ eta ∈ Icc (-1 : ℝ) 1, |NaturalAxisData.Z F.data.h j F.axisDatum eta| ≤ nu →
        99 / 100 < NaturalAxisData.chi F.data.h j prep.sigma eta) →
      ∃ Λ0 : ℝ, 1 ≤ Λ0 ∧ ∀ Λ : ℝ, ∀ hΛ : 0 < Λ, Λ0 ≤ Λ →
        ∃ T : ℝ, ∃ hT : 0 < T, ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ C : ℝ, C0 ≤ C →
          ∃ hΛlarge : prep.scaleBound ≤ Λ,
          ∃ hClarge : NaturalEntrance.entranceNormalization prep.inputs Λ prep.delta ≤ C,
          ∃ E : NaturalEntrance.EntranceProfile prep.inputs Λ C,
          ∀ J : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
            ∃ w : ActivationContinuation.ContinuationWitness E hΛ hj F.axisDatum_contDiff
              (max N J) (min eps epsilon),
              let A := NominalProfile.AxisStage.ofEntrance hj prep Λ C hΛlarge hClarge E
              let c := NominalProfile.Controls.ofContinuation A w T hT
              MatchingBounds c N rho ∧
                ∀ eta ∈ Icc (-1 : ℝ) 1, NominalProfile.SmallDebt F c.debt eta := by
  obtain ⟨eps, heps, heps1, hthreshold⟩ := exists_ordered_matching_threshold F N hrho
  refine ⟨eps, heps, heps1, ?_⟩
  intro j hjbound hj prep nu hnu hcut
  obtain ⟨L0, hL0, hLprep, hmatch⟩ := hthreshold j hjbound hj prep
  obtain ⟨M, _, hcontinue⟩ := ActivationContinuation.exists_continuation
    prep.inputs hj prep.sigma_pos F.axisDatum_contDiff hnu hcut
  refine ⟨max L0 M, hL0.trans (le_max_left _ _), ?_⟩
  intro Λ hΛ hΛ0
  have hLΛ : L0 ≤ Λ := (le_max_left _ _).trans hΛ0
  have hΛlarge : prep.scaleBound ≤ Λ := hLprep.trans hLΛ
  obtain ⟨T, hT, Cmatch, hCmatch, hCnorm, hmatchC⟩ := hmatch Λ hΛlarge hLΛ
  obtain ⟨Ccontinue, _, hcontinueC⟩ :=
    hcontinue Λ hΛ ((le_max_right _ _).trans hΛ0)
  refine ⟨T, hT, max Cmatch Ccontinue, hCmatch.trans (le_max_left _ _), ?_⟩
  intro C hC0
  have hCm : Cmatch ≤ C := (le_max_left _ _).trans hC0
  have hClarge : NaturalEntrance.entranceNormalization prep.inputs Λ prep.delta ≤ C :=
      hCnorm.trans hCm
  obtain ⟨E, hE⟩ := hcontinueC C ((le_max_right _ _).trans hC0)
  refine ⟨hΛlarge, hClarge, E, ?_⟩
  intro J epsilon hepsilon
  obtain ⟨w⟩ := hE (max N J) (min eps epsilon) (lt_min heps hepsilon)
  let A := NominalProfile.AxisStage.ofEntrance hj prep Λ C hΛlarge hClarge E
  let c := NominalProfile.Controls.ofContinuation A w T hT
  have hc : SmallControl c (max N J) (min eps epsilon) := w.logarithmic_control
  have hm : MatchingBounds c N rho :=
    hmatchC C hClarge hCm E c rfl ((hc.of_le (le_max_left _ _)).mono (min_le_left _ _))
  exact ⟨w, hm, fun _ hη ↦ hm.smallDebt hradius hη⟩

end NavierStokes.MatchingDebtBounds

end
