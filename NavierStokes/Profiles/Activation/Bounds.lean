/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import NavierStokes.Profiles.Residual.Stress.Activation

/-!
# Width-uniform bounds for a shrinking activation ramp

The shear reduction of Proposition B.5 (Appendix B.6) multiplies the reference profile by the
activation `e_a = (1 - κ₀) σ(y / t₁)` of (B.26). The differences (B.27) between the activated and
reference fields, and the history differences behind (B.28), are all `O(y e_a)`. On the clock
`u = y / T` the cutoff stays fixed while the width `T` tends to zero, and each difference becomes
`y e_a` times a transformed flat integral (Lemma A.9) that is smooth in `(κ, T, u, η)` including at
`T = 0`.

## Main definitions

* `rescale`: the clock `u = y / T` with the width `T` as a coordinate.
* `controlledErrorFactor`, `angularErrorFactor`, `historyErrorFactor`: the smooth factors of the
  differences.

## Main results

* `controlled_scaled_factor`, `angularValue_sub`, `history_scaled_factor`: the exact
  factorizations of the differences as `y e_a` times a smooth factor.
* `width_uniform_jet_bound`: such a factorization gives one constant bounding every
  `η`-derivative for all widths `0 < T ≤ T₀`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition B.5: the field differences (B.27) and the history differences behind
  (B.28) as `y e_a` times smooth factors, with Lemma A.9.
-/

public section

noncomputable section

namespace NavierStokes.ActivationBounds

open Set Filter MeasureTheory Metric ProfileHistories StressActivation
open scoped Topology ContDiff

section ParameterFactor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coefficient fed to the flat-factor integral for a family `B` with auxiliary parameter
`q.1.1 ∈ E`: `B(q, (y, η)) / d(y)`, where `d = stepDenominator 1` is the smooth positive denominator
of the unit ramp. -/
noncomputable def parameterCoefficient (B : E × Point → ℝ) (q : (E × ℝ) × ℝ) : ℝ :=
  B (q.1.1, (q.2, q.1.2)) / stepDenominator 1 q.2

/-- Family version of `primitiveFactor 1`: the smooth factor `F_B(q, y, η)` with
`∫₀^y e_a(u) B(q, u, η) du = y · e_a(y) · F_B(q, y, η)` (Lemma A.9 with width one). -/
noncomputable def parameterFactor (B : E × Point → ℝ) (q : E × Point) : ℝ :=
  q.2.1 ^ 2 * stepDenominator 1 q.2.1 *
    ParametricFlatFactor.factor 1 0 (parameterCoefficient B) ((q.1, q.2.2), q.2.1)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- For a frozen parameter `q`, `parameterFactor` is the width-one `primitiveFactor`. -/
private theorem parameterFactor_eq (B : E × Point → ℝ) (q : E) (p : Point) :
    parameterFactor B (q, p) = primitiveFactor 1 (fun z ↦ B (q, z)) p := by
  simp only [parameterFactor, primitiveFactor, one_pow]
  rfl

/-- The family flat factor is smooth jointly in the auxiliary parameter and `(y, η)` whenever `B`
is. -/
private theorem parameterFactor_smooth {S : Set E} (hS : IsOpen S) {J : Set ℝ} (hJ : IsOpen J)
    {B : E × Point → ℝ} (hB : ContDiffOn ℝ ∞ B (S ×ˢ (univ ×ˢ J))) :
    ContDiffOn ℝ ∞ (parameterFactor B) (S ×ˢ (univ ×ˢ J)) := by
  have hb : ContDiffOn ℝ ∞ (parameterCoefficient B) ((S ×ˢ J) ×ˢ (univ : Set ℝ)) :=
    (hB.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)).contDiffOn
      (fun _ hp ↦ ⟨(And.left hp).1, mem_univ _, (And.left hp).2⟩)).div
        ((stepDenominator_smooth 1).comp contDiff_snd).contDiffOn
        (fun q _ ↦ (stepDenominator_pos 1 q.2).ne')
  have hf := flatFactor_local (by norm_num : (0 : ℝ) < 1) 0 (hS.prod hJ) hb
  exact ((contDiff_snd.fst.pow 2).mul
    ((stepDenominator_smooth 1).comp contDiff_snd.fst)).contDiffOn.mul
      (hf.comp ((contDiff_fst.prodMk contDiff_snd.snd).prodMk contDiff_snd.fst).contDiffOn
        (fun _ hp ↦ ⟨⟨hp.1, hp.2.2⟩, mem_univ _⟩))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The unit-width factorization `∫₀^y e_a B = y · e_a(y) · F_B`, uniformly in the parameter `q`. -/
private theorem parameterFactor_identity (B : E × Point → ℝ) (q : E) (κ : ℝ) (p : Point) :
    weightedPrimitive 1 κ (fun z ↦ B (q, z)) p =
      p.1 * activation 1 κ p.1 * parameterFactor B (q, p) := by
  rw [parameterFactor_eq]
  exact weightedPrimitive_factorization (by norm_num) κ _ p

omit [FiniteDimensional ℝ E] in
/-- Every fixed `η`-derivative of a smooth family is bounded uniformly over a compact set of
auxiliary parameters, `u ∈ [0, 1]`, and a compact set of `η`. -/
private theorem compact_parameter_jet_bound {S Q : Set E} (hS : IsOpen S) (hQ : IsCompact Q)
    (hQS : Q ⊆ S) {J K : Set ℝ} (hJ : IsOpen J) (hK : IsCompact K) (hKJ : K ⊆ J)
    {H : E × Point → ℝ} (hH : ContDiffOn ℝ ∞ H (S ×ˢ (univ ×ˢ J))) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ Q, ∀ u ∈ Icc (0 : ℝ) 1, ∀ η ∈ K,
      |iteratedDeriv n (fun ξ ↦ H (q, (u, ξ))) η| ≤ M := by
  have hc : ContinuousOn
      (fun z : E × Point ↦ iteratedFDeriv ℝ n (fun ξ ↦ H (z.1, (z.2.1, ξ))) z.2.2)
      (S ×ˢ (univ ×ˢ J)) := by
    intro z hz
    have hp : ContDiffAt ℝ ∞ (fun w : (E × ℝ) × ℝ ↦ H (w.1.1, (w.1.2, w.2)))
        ((z.1, z.2.1), z.2.2) :=
      (hH.contDiffAt ((hS.prod (isOpen_univ.prod hJ)).mem_nhds hz)).comp _
        (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
    have hd := ParametricFlatFactor.contDiffAt_partial_iteratedFDeriv
      (fun (v : E × ℝ) ξ ↦ H (v.1, (v.2, ξ))) n (z.1, z.2.1) z.2.2 hp
    exact ((hd.comp z ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk
      contDiffAt_snd.snd)).continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := (hQ.prod (isCompact_Icc.prod hK)).exists_bound_of_continuousOn
    (hc.mono (fun z hz ↦ ⟨hQS hz.1, mem_univ _, hKJ hz.2.2⟩))
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro q hq u hu η hη
  have hb := hM (q, (u, η)) ⟨hq, hu, hη⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hb
  exact hb.trans (le_max_left _ _)

end ParameterFactor

/-- Points `((κ, T), (u, η))` of the rescaled problem: the shear parameter `κ`, the ramp width `T`,
the clock `u = y / T`, and the parameter `η`. -/
abbrev ScaledPoint := (ℝ × ℝ) × Point

/-- The open set of scaled points with `η ∈ J` and arbitrary `κ`, `T`, `u`. -/
@[expose] noncomputable def scaledDomain (J : Set ℝ) : Set ScaledPoint := univ ×ˢ (univ ×ˢ J)

/-- `scaledDomain J` is open when `J` is. -/
private theorem scaledDomain_open {J : Set ℝ} (hJ : IsOpen J) : IsOpen (scaledDomain J) :=
  isOpen_univ.prod (isOpen_univ.prod hJ)

/-- The field `F` read on the fixed clock: `(κ, T, u, η) ↦ F(T u, η)`. -/
@[expose] noncomputable def rescale (F : Field) (q : ScaledPoint) : ℝ :=
  F (q.1.2 * q.2.1, q.2.2)

/-- Rescaling preserves smoothness, including at `T = 0`. -/
theorem rescale_smooth {J : Set ℝ} (hJ : IsOpen J) {F : Field}
    (hF : ContDiffOn ℝ ∞ F (logDomain J hJ).carrier) :
    ContDiffOn ℝ ∞ (rescale F) (scaledDomain J) :=
  hF.comp ((contDiff_fst.snd.mul contDiff_snd.fst).prodMk contDiff_snd.snd).contDiffOn
    (fun _ hp ↦ ⟨mem_univ _, hp.2.2⟩)

/-- The weight `y · e_a(y)` on the fixed clock, `T u · (1 - κ) σ(u)`; it is smooth in all four
variables. -/
@[expose] noncomputable def scaledDistance (q : ScaledPoint) : ℝ :=
  q.1.2 * q.2.1 * activation 1 q.1.1 q.2.1

/-- `scaledDistance` is smooth on all of `ScaledPoint`. -/
theorem scaledDistance_smooth : ContDiff ℝ ∞ scaledDistance :=
  (contDiff_fst.snd.mul contDiff_snd.fst).mul
    ((contDiff_const.sub contDiff_fst.fst).mul
      (OutgoingSchedule.sigma_contDiff.comp (contDiff_snd.fst.div_const 1)))

/-- The activation profile of width `T` evaluated at `T u` is the unit-width profile at `u`. -/
theorem activation_scaled {T : ℝ} (hT : T ≠ 0) (κ u : ℝ) :
    activation T κ (T * u) = activation 1 κ u := by
  simp [activation, mul_div_cancel_left₀ u hT]

/-- Change of variables `y = T u` in the radial primitive: `∫₀^{Tu} F = T ∫₀^u F(T ·, η)`. -/
private theorem primitive_rescaled (T : ℝ) (F : Field) (u η : ℝ) :
    primitive F (T * u, η) = T * primitive (fun p ↦ F (T * p.1, p.2)) (u, η) := by
  simpa only [primitive, mul_zero] using
    (intervalIntegral.mul_integral_comp_mul_left (f := fun x ↦ F (x, η)) T (a := 0) (b := u)).symm

/-- Change of variables `y = T u` in the activation-weighted primitive. -/
private theorem weightedPrimitive_rescaled {T : ℝ} (hT : T ≠ 0) (κ : ℝ) (B : Field) (u η : ℝ) :
    weightedPrimitive T κ B (T * u, η) =
      T * weightedPrimitive 1 κ (fun p ↦ B (T * p.1, p.2)) (u, η) := by
  simp only [weightedPrimitive, primitive_rescaled, weightedField, activation_scaled hT]
  rfl

/-- The smooth factor of `∫₀^y e_a B` after division by `y e_a`, written on the fixed clock. -/
noncomputable def primitiveErrorFactor (B : Field) : ScaledPoint → ℝ :=
  parameterFactor (rescale B)

/-- `primitiveErrorFactor B` is smooth on the scaled domain, including at `T = 0`. -/
private theorem primitiveErrorFactor_smooth {J : Set ℝ} (hJ : IsOpen J) {B : Field}
    (hB : ContDiffOn ℝ ∞ B (logDomain J hJ).carrier) :
    ContDiffOn ℝ ∞ (primitiveErrorFactor B) (scaledDomain J) :=
  parameterFactor_smooth isOpen_univ hJ (rescale_smooth hJ hB)

/-- Exact factorization `∫₀^y e_a B = scaledDistance · primitiveErrorFactor B` for every width
`T ≠ 0`. -/
private theorem weightedPrimitive_scaled_factor {T : ℝ} (hT : T ≠ 0) (κ : ℝ) (B : Field) (u η : ℝ) :
    weightedPrimitive T κ B (T * u, η) =
      scaledDistance ((κ, T), (u, η)) * primitiveErrorFactor B ((κ, T), (u, η)) := by
  rw [weightedPrimitive_rescaled hT]
  change T * weightedPrimitive 1 κ (fun p ↦ rescale B ((κ, T), p)) (u, η) = _
  rw [parameterFactor_identity]
  dsimp only [scaledDistance, primitiveErrorFactor]
  ring

/-- The smooth factor of the difference `F_κ - F` between a damped field and its reference, as in
(B.27). -/
noncomputable def controlledErrorFactor (F : Field) : ScaledPoint → ℝ :=
  fun q ↦ -primitiveErrorFactor (radialPartial F) q

/-- `controlledErrorFactor F` is smooth on the scaled domain. -/
theorem controlledErrorFactor_smooth {J : Set ℝ} (hJ : IsOpen J) {F : Field}
    (hF : ContDiffOn ℝ ∞ F (logDomain J hJ).carrier) :
    ContDiffOn ℝ ∞ (controlledErrorFactor F) (scaledDomain J) :=
  (primitiveErrorFactor_smooth hJ (radialPartial_smooth (logDomain J hJ) hF)).neg

/-- The difference of (B.27) factors as `F_κ - F = y e_a · controlledErrorFactor F`. -/
theorem controlled_scaled_factor {T : ℝ} (hT : T ≠ 0) (κ : ℝ)
    {J : Set ℝ} (hJ : IsOpen J) {F : Field}
    (hF : ContDiffOn ℝ ∞ F (logDomain J hJ).carrier) (u : ℝ) {η : ℝ} (hη : η ∈ J) :
    controlled T κ F (T * u, η) - F (T * u, η) =
      scaledDistance ((κ, T), (u, η)) * controlledErrorFactor F ((κ, T), (u, η)) := by
  rw [controlled_sub T κ hJ hF _ hη, weightedPrimitive_scaled_factor hT]
  dsimp only [controlledErrorFactor]
  ring

/-- The damped field `F_κ(T u, η)` written as the reference value plus its factored difference,
which is smooth through `T = 0`. -/
@[expose] noncomputable def controlledValue (F : Field) (q : ScaledPoint) : ℝ :=
  rescale F q + scaledDistance q * controlledErrorFactor F q

/-- `controlledValue F` is smooth on the scaled domain. -/
theorem controlledValue_smooth {J : Set ℝ} (hJ : IsOpen J) {F : Field}
    (hF : ContDiffOn ℝ ∞ F (logDomain J hJ).carrier) :
    ContDiffOn ℝ ∞ (controlledValue F) (scaledDomain J) :=
  (rescale_smooth hJ hF).add
      (scaledDistance_smooth.contDiffOn.mul (controlledErrorFactor_smooth hJ hF))

/-- For `T ≠ 0`, `controlledValue` agrees with the damped field `controlled T κ F`. -/
theorem controlledValue_eq {T : ℝ} (hT : T ≠ 0) (κ : ℝ)
    {J : Set ℝ} (hJ : IsOpen J) {F : Field}
    (hF : ContDiffOn ℝ ∞ F (logDomain J hJ).carrier) (u : ℝ) {η : ℝ} (hη : η ∈ J) :
    controlledValue F ((κ, T), (u, η)) = controlled T κ F (T * u, η) := by
  have h := controlled_scaled_factor hT κ hJ hF u hη
  dsimp only [controlledValue, rescale]
  linarith

/-- The activated angular amplitude `ϕ = exp(log ϕ)` on the fixed clock. -/
@[expose] noncomputable def angularValue (L : Field) : ScaledPoint → ℝ :=
  fun q ↦ Real.exp (controlledValue L q)

/-- The smooth factor of `ϕ - ϕ_r`:
`ϕ_r · controlledErrorFactor L · meanExp(y e_a · controlledErrorFactor L)`. -/
noncomputable def angularErrorFactor (L : Field) (q : ScaledPoint) : ℝ :=
  Real.exp (rescale L q) * controlledErrorFactor L q *
    meanExp (scaledDistance q * controlledErrorFactor L q)

/-- `angularErrorFactor L` is smooth on the scaled domain. -/
theorem angularErrorFactor_smooth {J : Set ℝ} (hJ : IsOpen J) {L : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier) :
    ContDiffOn ℝ ∞ (angularErrorFactor L) (scaledDomain J) :=
  ((rescale_smooth hJ hL).exp.mul (controlledErrorFactor_smooth hJ hL)).mul
    (meanExp_smooth.comp_contDiffOn (scaledDistance_smooth.contDiffOn.mul
      (controlledErrorFactor_smooth hJ hL)))

/-- The angular difference on the fixed clock factors as `ϕ - ϕ_r = y e_a · angularErrorFactor L`.
-/
theorem angularValue_sub (L : Field) (q : ScaledPoint) :
    angularValue L q - Real.exp (rescale L q) = scaledDistance q * angularErrorFactor L q := by
  have h := exp_sub_one (scaledDistance q * controlledErrorFactor L q)
  simp only [angularValue, controlledValue, angularErrorFactor, Real.exp_add]
  linear_combination Real.exp (rescale L q) * h

/-- A smooth fixed-clock factor gives one constant for every positive ramp
width up to `T0`, including widths arbitrarily close to zero. -/
theorem width_uniform_jet_bound {J K : Set ℝ} (hJ : IsOpen J) (hK : IsCompact K)
    (hKJ : K ⊆ J) {H : ScaledPoint → ℝ}
    (hH : ContDiffOn ℝ ∞ H (scaledDomain J))
    {E : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hE : ∀ κ T, 0 < T → ∀ u η, η ∈ J →
      E κ T (T * u) η = scaledDistance ((κ, T), (u, η)) * H ((κ, T), (u, η)))
    (T0 : ℝ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T ∈ Ioc (0 : ℝ) T0, ∀ κ ∈ Icc (0 : ℝ) 1,
      ∀ y ∈ Icc (0 : ℝ) T, ∀ η ∈ K,
        |iteratedDeriv n (E κ T y) η| ≤ M * y * activation T κ y := by
  obtain ⟨M, hM, hb⟩ := compact_parameter_jet_bound isOpen_univ
    (isCompact_Icc.prod isCompact_Icc)
    (subset_univ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T0)) hJ hK hKJ hH n
  refine ⟨M, hM, ?_⟩
  intro T hT κ hκ y hy η hη
  let u := y / T
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hy.1 hT.1.le, (div_le_one hT.1).2 hy.2⟩
  have hTu : T * u = y := by dsimp only [u]; field_simp [hT.1.ne']
  have hs : scaledDistance ((κ, T), (u, η)) = y * activation T κ y := by
    dsimp only [scaledDistance]
    rw [← activation_scaled hT.1.ne' κ u, hTu]
  have heq : E κ T y =ᶠ[𝓝 η]
      (fun ξ ↦ scaledDistance ((κ, T), (u, η)) * H ((κ, T), (u, ξ))) := by
    filter_upwards [hJ.mem_nhds (hKJ hη)] with ξ hξ
    rw [← hTu]
    exact hE κ T hT.1 u ξ hξ
  rw [heq.iteratedDeriv_eq n]
  rw [iteratedDeriv_const_mul_field, abs_mul, hs,
      abs_of_nonneg (mul_nonneg hy.1 (activation_nonneg T κ y hκ.2))]
  have hm := mul_le_mul_of_nonneg_left
    (hb (κ, T) ⟨hκ, hT.1.le, hT.2⟩ u hu η hη)
    (mul_nonneg hy.1 (activation_nonneg T κ y hκ.2))
  nlinarith

/-! ## Width-uniform factors for the five histories -/

/-- The smooth factor of the difference between the activated and reference log-time density of each
of the five history rows (mass, angular, transport, energy, pressure). -/
noncomputable def densityErrorFactor (X0 : ℝ) (L U : Field)
    (r : HistoryRow) (q : ScaledPoint) : ℝ :=
  let x := radius X0 (q.1.2 * q.2.1)
  let df := angularErrorFactor L q
  let du := controlledErrorFactor U q
  let fa := angularValue L q
  let fr := Real.exp (rescale L q)
  let ua := controlledValue U q
  let ur := rescale U q
  match r with
  | .mass => x * du
  | .angular => 2 * x ^ 2 * df
  | .transport => 2 * x ^ 2 * (df * ua + fr * du)
  | .energy => x * (du * (ua + ur) - x * df * (fa + fr))
  | .pressure => x * df * (fa + fr)

/-- Each `densityErrorFactor` row is smooth on the scaled domain. -/
private theorem densityErrorFactor_smooth (X0 : ℝ) {J : Set ℝ} (hJ : IsOpen J) {L U : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier)
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier) (r : HistoryRow) :
    ContDiffOn ℝ ∞ (densityErrorFactor X0 L U r) (scaledDomain J) := by
  have hx := ((radius_smooth X0).comp (contDiff_fst.snd.mul contDiff_snd.fst)).contDiffOn
    (s := scaledDomain J)
  have hdf := angularErrorFactor_smooth hJ hL
  have hdu := controlledErrorFactor_smooth hJ hU
  have hfa := (controlledValue_smooth hJ hL).exp
  have hfr := (rescale_smooth hJ hL).exp
  have hua := controlledValue_smooth hJ hU
  have hur := rescale_smooth hJ hU
  cases r with
  | mass => exact hx.mul hdu
  | angular => exact (contDiffOn_const.mul (hx.pow 2)).mul hdf
  | transport =>
    exact (contDiffOn_const.mul (hx.pow 2)).mul ((hdf.mul hua).add (hfr.mul hdu))
  | energy => exact hx.mul ((hdu.mul (hua.add hur)).sub ((hx.mul hdf).mul (hfa.add hfr)))
  | pressure => exact (hx.mul hdf).mul (hfa.add hfr)

/-- Each history density difference factors as `y e_a · densityErrorFactor`. -/
private theorem density_scaled_factor {T : ℝ} (hT : T ≠ 0) (κ X0 : ℝ)
    {J : Set ℝ} (hJ : IsOpen J) {L U : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier)
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier)
    (r : HistoryRow) (u : ℝ) {η : ℝ} (hη : η ∈ J) :
    logDensity X0 (activatedAngular T κ L) (controlled T κ U) r (T * u, η) -
      logDensity X0 (referenceAngular L) U r (T * u, η) =
        scaledDistance ((κ, T), (u, η)) * densityErrorFactor X0 L U r ((κ, T), (u, η)) := by
  have hfa : angularValue L ((κ, T), (u, η)) = activatedAngular T κ L (T * u, η) := by
    rw [angularValue, controlledValue_eq hT κ hJ hL u hη]
    rfl
  have hua := controlledValue_eq hT κ hJ hU u hη
  have hf' := sub_eq_iff_eq_add'.mp (angularValue_sub L ((κ, T), (u, η)))
  have hu' : controlledValue U ((κ, T), (u, η)) = rescale U ((κ, T), (u, η)) +
      scaledDistance ((κ, T), (u, η)) * controlledErrorFactor U ((κ, T), (u, η)) := rfl
  change radius X0 (T * u) * radialDensity r (radius X0 (T * u))
      (activatedAngular T κ L (T * u, η)) (controlled T κ U (T * u, η)) -
    radius X0 (T * u) * radialDensity r (radius X0 (T * u))
      (Real.exp (rescale L ((κ, T), (u, η)))) (rescale U ((κ, T), (u, η))) = _
  rw [← hfa, ← hua]
  cases r <;> dsimp only [radialDensity, densityErrorFactor] <;>
    simp only [hf', hu'] <;> ring

/-- The integrand `T u · densityErrorFactor` whose flat primitive gives the history error factor. -/
noncomputable def historyCoefficient (X0 : ℝ) (L U : Field)
    (r : HistoryRow) (q : ScaledPoint) : ℝ :=
  q.1.2 * q.2.1 * densityErrorFactor X0 L U r q

/-- The smooth factor of the difference between activated and reference histories, obtained by one
more flat integration of the density factor. -/
noncomputable def historyErrorFactor (X0 : ℝ) (L U : Field)
    (r : HistoryRow) : ScaledPoint → ℝ :=
  parameterFactor (historyCoefficient X0 L U r)

/-- Each `historyErrorFactor` row is smooth on the scaled domain. -/
theorem historyErrorFactor_smooth (X0 : ℝ) {J : Set ℝ} (hJ : IsOpen J) {L U : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier)
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier) (r : HistoryRow) :
    ContDiffOn ℝ ∞ (historyErrorFactor X0 L U r) (scaledDomain J) :=
  parameterFactor_smooth isOpen_univ hJ
    ((contDiffOn_fst.snd.mul contDiffOn_snd.fst).mul (densityErrorFactor_smooth X0 hJ hL hU r))

/-- Each history difference factors as `y e_a · historyErrorFactor`, the form behind (B.28). -/
theorem history_scaled_factor {T : ℝ} (hT : T ≠ 0) (κ X0 : ℝ)
    (initial : HistoryRow → ℝ → ℝ) {J : Set ℝ} (hJ : IsOpen J) {L U : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier)
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier)
    (r : HistoryRow) (u : ℝ) {η : ℝ} (hη : η ∈ J) :
    logHistory X0 initial (activatedAngular T κ L) (controlled T κ U) r (T * u, η) -
      logHistory X0 initial (referenceAngular L) U r (T * u, η) =
        scaledDistance ((κ, T), (u, η)) * historyErrorFactor X0 L U r ((κ, T), (u, η)) := by
  let D : Field := fun p ↦ logDensity X0 (activatedAngular T κ L) (controlled T κ U) r p -
    logDensity X0 (referenceAngular L) U r p
  have ha := radial_slice_intervalIntegrable (logDomain J hJ)
    (logDensity_smooth X0 hJ (activatedAngular_smooth T κ hJ hL)
      (controlled_smooth T κ hJ hU) r) (p := (T * u, η)) ⟨mem_univ _, hη⟩
  have hr := radial_slice_intervalIntegrable (logDomain J hJ)
    (logDensity_smooth X0 hJ hL.exp hU r) (p := (T * u, η)) ⟨mem_univ _, hη⟩
  change IntervalIntegrable
    (fun t ↦ logDensity X0 (activatedAngular T κ L) (controlled T κ U) r (t, η)) volume 0 (T * u)
        at ha
  change IntervalIntegrable
    (fun t ↦ logDensity X0 (referenceAngular L) U r (t, η)) volume 0 (T * u) at hr
  have hsub : logHistory X0 initial (activatedAngular T κ L) (controlled T κ U) r (T * u, η) -
      logHistory X0 initial (referenceAngular L) U r (T * u, η) = primitive D (T * u, η) := by
    dsimp only [logHistory, primitive, D]
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_sub ha hr]
  rw [hsub, primitive_rescaled]
  calc
    T * primitive (fun p ↦ D (T * p.1, p.2)) (u, η) =
        T * weightedPrimitive 1 κ (fun p ↦ historyCoefficient X0 L U r ((κ, T), p)) (u, η) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only [D, weightedField]
      rw [density_scaled_factor hT κ X0 hJ hL hU r v hη]
      dsimp only [scaledDistance, historyCoefficient]
      ring
    _ = _ := by
      rw [parameterFactor_identity]
      dsimp only [scaledDistance, historyErrorFactor]
      ring

/-! ## Parameter derivatives of the scaled factors -/

/-- The partial derivative in `η` of a function on scaled points. -/
@[expose] noncomputable def etaD (H : ScaledPoint → ℝ) (q : ScaledPoint) : ℝ :=
  deriv (fun ξ ↦ H (q.1, (q.2.1, ξ))) q.2.2

/-- The `η`-partial as the Fréchet derivative applied to the unit vector in the `η` direction. -/
noncomputable def etaLinear (H : ScaledPoint → ℝ) (q : ScaledPoint) : ℝ :=
  fderiv ℝ H q ((0, 0), (0, 1))

/-- On the scaled domain a smooth function has `η`-derivative `etaLinear`. -/
private theorem etaLinear_hasDerivAt {J : Set ℝ} (hJ : IsOpen J) {H : ScaledPoint → ℝ}
    (hH : ContDiffOn ℝ ∞ H (scaledDomain J)) {q : ScaledPoint} (hq : q ∈ scaledDomain J) :
    HasDerivAt (fun ξ ↦ H (q.1, (q.2.1, ξ))) (etaLinear H q) q.2.2 := by
  have hd := (hH.contDiffAt ((scaledDomain_open hJ).mem_nhds hq)).differentiableAt (by simp)
  have h := hd.hasFDerivAt.comp_hasDerivAt q.2.2
    ((hasDerivAt_const q.2.2 q.1).prodMk
      ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2)))
  simp only [Function.comp_def, id_eq] at h
  exact h

/-- The `η`-partial of a smooth function on the scaled domain is smooth. -/
theorem etaD_smooth {J : Set ℝ} (hJ : IsOpen J) {H : ScaledPoint → ℝ}
    (hH : ContDiffOn ℝ ∞ H (scaledDomain J)) :
    ContDiffOn ℝ ∞ (etaD H) (scaledDomain J) := by
  have hl : ContDiffOn ℝ ∞ (etaLinear H) (scaledDomain J) :=
    (hH.fderiv_of_isOpen (scaledDomain_open hJ) (by simp)).clm_apply contDiffOn_const
  exact hl.congr fun _ hq ↦ (etaLinear_hasDerivAt hJ hH hq).deriv

/-- On the scaled domain a smooth function has `η`-derivative `etaD`. -/
theorem etaD_hasDerivAt {J : Set ℝ} (hJ : IsOpen J) {H : ScaledPoint → ℝ}
    (hH : ContDiffOn ℝ ∞ H (scaledDomain J)) {q : ScaledPoint} (hq : q ∈ scaledDomain J) :
    HasDerivAt (fun ξ ↦ H (q.1, (q.2.1, ξ))) (etaD H q) q.2.2 :=
  (etaLinear_hasDerivAt hJ hH hq).differentiableAt.hasDerivAt

/-- `scaledDistance` does not depend on `η`, so it factors out of the `η`-partial. -/
theorem etaD_scaledDistance_mul (H : ScaledPoint → ℝ) (q : ScaledPoint) :
    etaD (fun z ↦ scaledDistance z * H z) q = scaledDistance q * etaD H q :=
  deriv_const_mul_field (scaledDistance q)

/-- Functions that agree on the scaled domain have equal `η`-partials there. -/
theorem etaD_congr {J : Set ℝ} (hJ : IsOpen J) {H G : ScaledPoint → ℝ}
    (h : ∀ q ∈ scaledDomain J, H q = G q) {q : ScaledPoint} (hq : q ∈ scaledDomain J) :
    etaD H q = etaD G q := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hJ.mem_nhds hq.2.2] with ξ hξ
  exact h (q.1, (q.2.1, ξ)) ⟨hq.1, hq.2.1, hξ⟩

end NavierStokes.ActivationBounds
