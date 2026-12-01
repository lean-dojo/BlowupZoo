/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Outgoing.Schedule.Basic
public import NavierStokes.Analysis.Parametric.Extension.FlatFactor
public import NavierStokes.Profiles.Reference.Path
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Initial stress activation

The first-collar transition of Proposition 4.10 of the paper: past the joining radius the
reference shear is reduced by the factor `κ` over a log-time width `T`. The activated fields
integrate the reference derivatives damped by `1 - (1 - κ) σ(y / T)`, and the five pressure and
moment histories are recomputed from them. The error of the damping is a flat primitive,
factored as `y · activation · primitiveFactor`.

The shear identities show that the reference shear ratio carries no inverse power of the
damping.

## Main definitions

* `activation`, `damping`: the activation `(1 - κ) σ(y / T)` and `1 - activation`.
* `controlled`: the integral of the reference derivative times the damping.
* `f`, `U`: the angular and axial profiles, equal to the reference before the endpoint.
* `histories`: the pressure and lag inputs recomputed from the activated profiles.

## Main results

* `weightedPrimitive_factorization`: the weighted primitive is `y · activation · primitiveFactor`.
* `FromReference.histories_log_formula`: the activated histories in log time.
* `shearSlope_eq`, `shearSize_error`: the activated shear slope and shear size in terms of the
  reference ones.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition B.5: the activation (B.26) and equations (B.27) to (B.29).
-/

public section

noncomputable section

namespace NavierStokes.StressActivation

open Set Filter MeasureTheory Metric
open ProfileHistories
open scoped Topology ContDiff

/-- The radial domain `ℝ × J` in log time. -/
@[expose] noncomputable def logDomain (J : Set ℝ) (hJ : IsOpen J) : RadialDomain where
  carrier := univ ×ˢ J
  isOpen := isOpen_univ.prod hJ
  scale_mem := fun _ hp _ _ ↦ ⟨mem_univ _, hp.2⟩

/-- The activation `(1 - κ) σ(y / T)`, rising from `0` to `1 - κ` over `[0, T]`. -/
@[expose] noncomputable def activation (T κ y : ℝ) : ℝ :=
  (1 - κ) * OutgoingSchedule.sigma (y / T)

/-- The damping `1 - activation`. -/
@[expose] noncomputable def damping (T κ y : ℝ) : ℝ := 1 - activation T κ y

/-- The activation is smooth. -/
private theorem activation_smooth (T κ : ℝ) : ContDiff ℝ ∞ (activation T κ) :=
  contDiff_const.mul (OutgoingSchedule.sigma_contDiff.comp (contDiff_id.div_const T))

/-- The damping is smooth. -/
theorem damping_smooth (T κ : ℝ) : ContDiff ℝ ∞ (damping T κ) :=
  contDiff_const.sub (activation_smooth T κ)

/-- The activation is nonnegative for `κ ≤ 1`. -/
theorem activation_nonneg (T κ y : ℝ) (hκ : κ ≤ 1) : 0 ≤ activation T κ y :=
  mul_nonneg (sub_nonneg.mpr hκ) (OutgoingSchedule.sigma_nonneg _)

/-- The activation is at most one for `κ ∈ [0, 1]`. -/
theorem activation_le_one (T κ y : ℝ) (hκ : κ ∈ Icc (0 : ℝ) 1) :
    activation T κ y ≤ 1 := by
  have hs := OutgoingSchedule.sigma_le_one (y / T)
  have hl := OutgoingSchedule.sigma_nonneg (y / T)
  dsimp [activation]
  nlinarith [mul_nonneg hκ.1 hl]

/-- The activation vanishes for `y ≤ 0`. -/
theorem activation_zero {T : ℝ} (hT : 0 < T) (κ : ℝ) {y : ℝ} (hy : y ≤ 0) :
    activation T κ y = 0 := by
  simp [activation, OutgoingSchedule.sigma_zero
    (div_nonpos_of_nonpos_of_nonneg hy hT.le)]

/-- The field multiplied by the activation. -/
@[expose] noncomputable def weightedField (T κ : ℝ) (B : Field) : Field :=
  fun p ↦ activation T κ p.1 * B p

/-- The radial primitive of the activated field. -/
@[expose] noncomputable def weightedPrimitive (T κ : ℝ) (B : Field) : Field :=
  primitive (weightedField T κ B)

/-- Direct integration of the reference derivative times the prescribed damping. -/
@[expose] noncomputable def controlled (T κ : ℝ) (F : Field) : Field := fun p ↦
  F (0, p.2) + primitive (fun q ↦ damping T κ q.1 * radialPartial F q) p

/-- The controlled field is smooth. -/
theorem controlled_smooth (T κ : ℝ) {J : Set ℝ} (hJ : IsOpen J) {F : Field}
    (hF : ContDiffOn ℝ ∞ F (logDomain J hJ).carrier) :
    ContDiffOn ℝ ∞ (controlled T κ F) (logDomain J hJ).carrier := by
  apply ContDiffOn.add
  · exact hF.comp (contDiff_const.prodMk contDiff_snd).contDiffOn
      (fun p hp ↦ ⟨mem_univ _, hp.2⟩)
  · exact primitive_smooth (logDomain J hJ)
      (((damping_smooth T κ).comp contDiff_fst).contDiffOn.mul
        (radialPartial_smooth (logDomain J hJ) hF))

/-- The radial derivative of the controlled field is the damped reference derivative. -/
theorem controlled_hasDerivAt (T κ : ℝ) {J : Set ℝ} (hJ : IsOpen J) {F : Field}
    (hF : ContDiffOn ℝ ∞ F (logDomain J hJ).carrier) (y : ℝ) {η : ℝ} (hη : η ∈ J) :
    HasDerivAt (fun x ↦ controlled T κ F (x, η))
      (damping T κ y * radialPartial F (y, η)) y := by
  simpa only [controlled, zero_add, Function.comp_def] using (hasDerivAt_const y (F (0, η))).fun_add
    (primitive_hasDerivAt (logDomain J hJ)
      (((damping_smooth T κ).comp contDiff_fst).contDiffOn.mul
        (radialPartial_smooth (logDomain J hJ) hF)) (p := (y, η)) ⟨mem_univ _, hη⟩)

/-- The controlled field differs from the reference by minus the weighted primitive. -/
theorem controlled_sub (T κ : ℝ) {J : Set ℝ} (hJ : IsOpen J) {F : Field}
    (hF : ContDiffOn ℝ ∞ F (logDomain J hJ).carrier) (y : ℝ) {η : ℝ} (hη : η ∈ J) :
    controlled T κ F (y, η) - F (y, η) =
      -weightedPrimitive T κ (radialPartial F) (y, η) := by
  have hD := radialPartial_smooth (logDomain J hJ) hF
  have hi := radial_slice_intervalIntegrable (logDomain J hJ) hD
    (p := (y, η)) ⟨mem_univ _, hη⟩
  have hw := radial_slice_intervalIntegrable (logDomain J hJ)
    (((activation_smooth T κ).comp contDiff_fst).contDiffOn.mul hD) (p := (y, η)) ⟨mem_univ _, hη⟩
  change IntervalIntegrable (fun t ↦ radialPartial F (t, η)) volume 0 y at hi
  change IntervalIntegrable (fun t ↦ activation T κ t * radialPartial F (t, η)) volume 0 y at hw
  have hf : (∫ t in (0 : ℝ)..y, radialPartial F (t, η)) = F (y, η) - F (0, η) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ F (t, η))
    (fun t _ ↦ radialPartial_hasDerivAt (logDomain J hJ) hF
      (p := (t, η)) ⟨mem_univ _, hη⟩) hi
  have he : (∫ t in (0 : ℝ)..y, damping T κ t * radialPartial F (t, η)) =
      (∫ t in (0 : ℝ)..y, radialPartial F (t, η)) -
        ∫ t in (0 : ℝ)..y, activation T κ t * radialPartial F (t, η) := by
    rw [← intervalIntegral.integral_sub hi hw]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [damping]
    ring
  dsimp [controlled, weightedPrimitive, primitive, weightedField]
  rw [he, hf]
  ring

/-! ## A local-parameter version of the proved flat factor theorem -/

/-- The parametric flat factor is smooth over an open parameter set. -/
theorem flatFactor_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {c : ℝ} (hc : 0 < c) (j : ℕ)
    {J : Set E} (hJ : IsOpen J) {b : E × ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b (J ×ˢ univ)) :
    ContDiffOn ℝ ∞ (ParametricFlatFactor.factor c j b) (J ×ˢ univ) := by
  intro p hp
  obtain ⟨r, hr, hrs⟩ : ∃ r, 0 < r ∧ closedBall p.1 r ⊆ J :=
    nhds_basis_closedBall.mem_iff.mp (hJ.mem_nhds hp.1)
  let χ : ContDiffBump p.1 :=
    { rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := half_lt_self hr }
  let b' : E × ℝ → ℝ := fun q ↦ χ q.1 * b q
  have hlocal : ContDiff ℝ ∞ b' := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q.1 ∈ J
    · exact (χ.contDiff.contDiffAt.comp q contDiffAt_fst).mul
        (hb.contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hq, mem_univ _⟩))
    · have hn : q.1 ∉ tsupport (χ : E → ℝ) := by
        rw [χ.tsupport_eq]
        exact fun hq' ↦ hq (hrs hq')
      have hz : (χ : E → ℝ) =ᶠ[𝓝 q.1] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
      have heq : b' =ᶠ[𝓝 q] 0 := by
        filter_upwards [continuousAt_fst.eventually hz] with z hz
        change χ z.1 * b z = 0
        change χ z.1 = 0 at hz
        rw [hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have heq : ParametricFlatFactor.factor c j b =ᶠ[𝓝 p]
      ParametricFlatFactor.factor c j b' := by
    filter_upwards [continuousAt_fst.eventually χ.eventuallyEq_one] with q hq
    unfold ParametricFlatFactor.factor
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t ↦ by
      dsimp [ParametricFlatFactor.kernel, b']
      rw [hq]
      simp
  exact ((ParametricFlatFactor.factor_contDiff hc j hlocal).contDiffAt.congr_of_eventuallyEq
    heq).contDiffWithinAt

/-- The positive denominator of the smooth step `σ(y / T)`. -/
@[expose] noncomputable def stepDenominator (T y : ℝ) : ℝ :=
  FlatCutoff.edge 1 (y / T) + FlatCutoff.edge 1 (1 - y / T)

/-- The step denominator is positive. -/
theorem stepDenominator_pos (T y : ℝ) : 0 < stepDenominator T y :=
  OutgoingSchedule.sigma_denom_pos (y / T)

/-- The step denominator is smooth. -/
theorem stepDenominator_smooth (T : ℝ) : ContDiff ℝ ∞ (stepDenominator T) :=
  ((FlatCutoff.edge_contDiff (by norm_num : (0 : ℝ) < 1)).comp
    (contDiff_id.div_const T)).add
      ((FlatCutoff.edge_contDiff (by norm_num : (0 : ℝ) < 1)).comp
        (contDiff_const.sub (contDiff_id.div_const T)))

/-- The activation as a flat edge over the step denominator. -/
theorem activation_flat_form {T : ℝ} (hT : 0 < T) (κ y : ℝ) :
    activation T κ y = (1 - κ) * FlatCutoff.edge (T ^ 2) y / stepDenominator T y := by
  have hedge : FlatCutoff.edge 1 (y / T) = FlatCutoff.edge (T ^ 2) y := by
    rcases le_or_gt y 0 with hy | hy
    · rw [FlatCutoff.edge_of_nonpos 1 (div_nonpos_of_nonpos_of_nonneg hy hT.le),
        FlatCutoff.edge_of_nonpos (T ^ 2) hy]
    · rw [FlatCutoff.edge_of_pos 1 (div_pos hy hT), FlatCutoff.edge_of_pos (T ^ 2) hy]
      congr 1
      field_simp
  unfold activation OutgoingSchedule.sigma stepDenominator
  rw [hedge]
  ring

/-- The coefficient fed to the flat factor theorem. -/
@[expose] noncomputable def flatCoefficient (T : ℝ) (B : Field) (q : ℝ × ℝ) : ℝ :=
  B (q.2, q.1) / stepDenominator T q.2

/-- Division by `y e_a` is implemented by a smooth transformed integral. -/
@[expose] noncomputable def primitiveFactor (T : ℝ) (B : Field) (p : Point) : ℝ :=
  p.1 ^ 2 * stepDenominator T p.1 *
    ParametricFlatFactor.factor (T ^ 2) 0 (flatCoefficient T B) (p.2, p.1)

/-- The weighted primitive factors as `y · activation · primitiveFactor`. -/
theorem weightedPrimitive_factorization {T : ℝ} (hT : 0 < T) (κ : ℝ) (B : Field)
    (p : Point) : weightedPrimitive T κ B p = p.1 * activation T κ p.1 * primitiveFactor T B p := by
  have hrepr : weightedPrimitive T κ B p = (1 - κ) *
      ParametricFlatFactor.primitive (T ^ 2) 0 (flatCoefficient T B) (p.2, p.1) := by
    unfold weightedPrimitive primitive weightedField ParametricFlatFactor.primitive
      FlatPrimitive.primitive
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [activation_flat_form hT]
    dsimp [FlatPrimitive.integrand, flatCoefficient]
    ring
  rw [hrepr, ParametricFlatFactor.primitive_eq_scale_mul_factor, activation_flat_form hT]
  dsimp [FlatPrimitive.scale, primitiveFactor]
  field_simp [(stepDenominator_pos T p.1).ne']

/-- The mean of `exp` on `[0, x]`, `(exp x - 1) / x`, extended by `1` at zero. -/
@[expose] noncomputable def meanExp (x : ℝ) : ℝ :=
  average (fun p : Point ↦ Real.exp p.1) (x, 0)

/-- `meanExp` is smooth. -/
theorem meanExp_smooth : ContDiff ℝ ∞ meanExp := by
  have hf : ContDiffOn ℝ ∞ (fun p : Point ↦ Real.exp p.1)
      (logDomain univ isOpen_univ).carrier := contDiff_fst.exp.contDiffOn
  have ha := average_smooth (logDomain univ isOpen_univ) hf
  have ha' : ContDiff ℝ ∞ (average (fun p : Point ↦ Real.exp p.1)) := by
    simpa only [logDomain, univ_prod_univ, contDiffOn_univ] using ha
  exact ha'.comp (contDiff_id.prodMk contDiff_const)

/-- `exp x - 1 = x meanExp x`. -/
theorem exp_sub_one (x : ℝ) : Real.exp x - 1 = x * meanExp x := by
  have hi : (∫ t in (0 : ℝ)..x, Real.exp t) = Real.exp x - 1 := by norm_num
  calc
    _ = primitive (fun p : Point ↦ Real.exp p.1) (x, 0) := hi.symm
    _ = _ := primitive_eq_mul_average _ _

/-- The reference angular field `exp L`. -/
@[expose] noncomputable def referenceAngular (L : Field) : Field := fun p ↦ Real.exp (L p)
/-- The activated angular field `exp (controlled L)`. -/
@[expose] noncomputable def activatedAngular (T κ : ℝ) (L : Field) : Field :=
  fun p ↦ Real.exp (controlled T κ L p)
/-- The reference radial pressure input `-2 ∂_y L`. -/
@[expose] noncomputable def referenceP1 (L : Field) : Field := fun p ↦ -2 * radialPartial L p
/-- The physical radius `X0 e ^ y`. -/
@[expose] noncomputable def radius (X0 y : ℝ) : ℝ := X0 * Real.exp y
/-- The activated angular field is positive. -/
theorem activatedAngular_pos (T κ : ℝ) (L : Field) (p : Point) :
    0 < activatedAngular T κ L p := Real.exp_pos _

/-- The activated angular field is smooth. -/
theorem activatedAngular_smooth (T κ : ℝ) {J : Set ℝ} (hJ : IsOpen J) {L : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier) :
    ContDiffOn ℝ ∞ (activatedAngular T κ L) (logDomain J hJ).carrier :=
  (controlled_smooth T κ hJ hL).exp

/-- Before the activation starts, the controlled field is the reference field. -/
theorem controlled_eq_reference_before {T : ℝ} (hT : 0 < T) (κ : ℝ)
    {J : Set ℝ} (hJ : IsOpen J) {F : Field}
    (hF : ContDiffOn ℝ ∞ F (logDomain J hJ).carrier) {y : ℝ} (hy : y ≤ 0)
    {η : ℝ} (hη : η ∈ J) : controlled T κ F (y, η) = F (y, η) := by
  have hw : weightedPrimitive T κ (radialPartial F) (y, η) = 0 := by
    unfold weightedPrimitive primitive
    refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_ge hy] at hx
    simp [weightedField, activation_zero hT κ hx.2]
  have he := controlled_sub T κ hJ hF y hη
  rw [hw, neg_zero] at he
  exact sub_eq_zero.mp he

/-! ## The five pressure and moment histories -/

/-- The five pressure and moment histories. -/
inductive HistoryRow
  | mass | angular | transport | energy | pressure

/-- These are the integrands used by `ProfileHistories.Profiles`. -/
@[expose] noncomputable def radialDensity : HistoryRow → ℝ → ℝ → ℝ → ℝ
  | .mass, _, _, u => u
  | .angular, x, f, _ => 2 * x * f
  | .transport, x, f, u => u * (2 * x * f)
  | .energy, x, f, u => u ^ 2 - x * f ^ 2
  | .pressure, _, f, _ => f ^ 2

/-- The Jacobian `X` converts the physical radial histories to log time. -/
@[expose] noncomputable def logDensity (X0 : ℝ) (f U : Field) (r : HistoryRow) : Field :=
  fun p ↦ radius X0 p.1 * radialDensity r (radius X0 p.1) (f p) (U p)

/-- The initial row values are shared; every subsequent value is recomputed. -/
@[expose] noncomputable def logHistory (X0 : ℝ) (initial : HistoryRow → ℝ → ℝ)
    (f U : Field) (r : HistoryRow) : Field :=
  fun p ↦ initial r p.2 + primitive (logDensity X0 f U r) p

/-- The radius is smooth. -/
theorem radius_smooth (X0 : ℝ) : ContDiff ℝ ∞ (radius X0) :=
  contDiff_const.mul Real.contDiff_exp

/-- The log-time densities are smooth. -/
theorem logDensity_smooth (X0 : ℝ) {J : Set ℝ} (hJ : IsOpen J) {f U : Field}
    (hf : ContDiffOn ℝ ∞ f (logDomain J hJ).carrier)
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier) (r : HistoryRow) :
    ContDiffOn ℝ ∞ (logDensity X0 f U r) (logDomain J hJ).carrier := by
  have hx := ((radius_smooth X0).comp contDiff_fst).contDiffOn
    (s := (logDomain J hJ).carrier)
  cases r with
  | mass => exact hx.mul hU
  | angular => exact hx.mul ((contDiffOn_const.mul hx).mul hf)
  | transport => exact hx.mul (hU.mul ((contDiffOn_const.mul hx).mul hf))
  | energy => exact hx.mul ((hU.pow 2).sub (hx.mul (hf.pow 2)))
  | pressure => exact hx.mul (hf.pow 2)

/-- The log-time histories are smooth. -/
theorem logHistory_smooth (X0 : ℝ) (initial : HistoryRow → ℝ → ℝ)
    {J : Set ℝ} (hJ : IsOpen J) {f U : Field}
    (hf : ContDiffOn ℝ ∞ f (logDomain J hJ).carrier)
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier) (r : HistoryRow)
    (hi : ContDiffOn ℝ ∞ (initial r) J) :
    ContDiffOn ℝ ∞ (logHistory X0 initial f U r) (logDomain J hJ).carrier :=
  (hi.comp contDiffOn_snd (fun _ ↦ And.right)).add
    (primitive_smooth (logDomain J hJ) (logDensity_smooth X0 hJ hf hU r))

/-! ## Identification with the physical `ProfileHistories` integrals -/

/-- The history integrands of a profile pair. -/
@[expose] noncomputable def profileDensity {D : RadialDomain} (P : Profiles D)
    (r : HistoryRow) : Field := fun p ↦ radialDensity r p.1 (P.f p) (P.U p)

/-- The history row of a profile pair. -/
@[expose] noncomputable def profileHistory {D : RadialDomain} (P : Profiles D) : HistoryRow → Field
  | .mass => P.M
  | .angular => P.I
  | .transport => P.J
  | .energy => P.S
  | .pressure => P.pressure

/-- The initial value of each history row. -/
@[expose] noncomputable def profileInitial {D : RadialDomain} (P : Profiles D) : HistoryRow → ℝ → ℝ
  | .pressure => P.pressure0
  | _ => fun _ ↦ 0

/-- Each profile history is its initial value plus the primitive of its density. -/
theorem profileHistory_eq_initial_add_primitive {D : RadialDomain} (P : Profiles D)
    (r : HistoryRow) (p : Point) :
    profileHistory P r p = profileInitial P r p.2 + primitive (profileDensity P r) p := by
  cases r <;> simp only [profileHistory, profileInitial, zero_add] <;> rfl

/-- Profile densities are smooth. -/
theorem profileDensity_smooth {D : RadialDomain} (P : Profiles D) (r : HistoryRow) :
    ContDiffOn ℝ ∞ (profileDensity P r) D.carrier := by
  cases r with
  | mass => exact P.U_smooth
  | angular => exact P.H_smooth
  | transport => exact P.transportDensity_smooth
  | energy => exact P.energyDensity_smooth
  | pressure => exact P.f_smooth.pow 2

/-- Profile histories are smooth. -/
theorem profileHistory_smooth {D : RadialDomain} (P : Profiles D) (r : HistoryRow) :
    ContDiffOn ℝ ∞ (profileHistory P r) D.carrier := by
  cases r with
  | mass => exact P.M_smooth
  | angular => exact P.I_smooth
  | transport => exact P.J_smooth
  | energy => exact P.S_smooth
  | pressure => exact P.pressure_smooth

/-- The radial derivative of a profile history is its density. -/
private theorem profileHistory_hasDerivAt {D : RadialDomain} (P : Profiles D) (r : HistoryRow)
    {p : Point} (hp : p ∈ D.carrier) :
    HasDerivAt (fun x ↦ profileHistory P r (x, p.2)) (profileDensity P r p) p.1 := by
  have hi := (hasDerivAt_const p.1 (profileInitial P r p.2)).add
    (primitive_hasDerivAt D (profileDensity_smooth P r) hp)
  simp only [zero_add] at hi
  convert! hi using 1
  funext x
  exact profileHistory_eq_initial_add_primitive P r (x, p.2)

/-- Pullback of a field to log time. -/
@[expose] noncomputable def logPullback (X0 : ℝ) (F : Field) : Field :=
  fun p ↦ F (radius X0 p.1, p.2)

/-- The change to log radius is proved by differentiating the physical
history. This includes the pressure constant and all four moment histories. -/
private theorem profileHistory_log_integral {D : RadialDomain} (P : Profiles D)
    (X0 : ℝ) (r : HistoryRow) (y η : ℝ)
    (hmem : ∀ t : ℝ, (radius X0 t, η) ∈ D.carrier) :
    logHistory X0 (fun s ξ ↦ profileHistory P s (X0, ξ))
      (logPullback X0 P.f) (logPullback X0 P.U) r (y, η) =
        profileHistory P r (radius X0 y, η) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x ↦ profileHistory P r (radius X0 x, η))
      (radius X0 t * profileDensity P r (radius X0 t, η)) t := by
    intro t
    convert! (profileHistory_hasDerivAt P r (hmem t)).comp t (show HasDerivAt (radius X0)
      (radius X0 t) t from
      (Real.hasDerivAt_exp t).const_mul X0) using 1
    ring
  have hc : Continuous (fun t ↦ radius X0 t * profileDensity P r (radius X0 t, η)) := by
    apply (radius_smooth X0).continuous.mul
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((profileDensity_smooth P r).continuousOn.continuousAt
      (D.isOpen.mem_nhds (hmem t))).comp (f := fun t : ℝ ↦ (radius X0 t, η))
        ((radius_smooth X0).continuous.continuousAt.prodMk continuousAt_const)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ profileHistory P r (radius X0 x, η))
    (fun t _ ↦ hd t) (hc.intervalIntegrable 0 y)
  change profileHistory P r (X0, η) +
    (∫ t in (0 : ℝ)..y, radius X0 t * profileDensity P r (radius X0 t, η)) = _
  rw [hi]
  simp only [radius, Real.exp_zero, mul_one]
  ring

/-- Log histories agree on a slice when the inputs agree on it. -/
private theorem logHistory_congr_slice (X0 : ℝ) (initial₁ initial₂ : HistoryRow → ℝ → ℝ)
    (f₁ U₁ f₂ U₂ : Field) (r : HistoryRow) (y η : ℝ)
    (hi : initial₁ r η = initial₂ r η)
    (hf : ∀ t : ℝ, f₁ (t, η) = f₂ (t, η))
    (hu : ∀ t : ℝ, U₁ (t, η) = U₂ (t, η)) :
    logHistory X0 initial₁ f₁ U₁ r (y, η) = logHistory X0 initial₂ f₂ U₂ r (y, η) := by
  dsimp only [logHistory]
  rw [hi]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [logDensity]
  rw [hf t, hu t]

/-! ## Attaching the ramp to the proved natural reference path -/

namespace FromReference

open ReferencePath

variable (N : ReferencePath.Input)

/-- The continued reference log angular field. -/
@[expose] noncomputable def refLog (δ : ℝ) : Field := ReferencePath.continuation δ N.logF
/-- The continued reference axial field. -/
@[expose] noncomputable def refAxial (δ : ℝ) : Field := ReferencePath.continuation δ N.logU

/-- The continued reference log field is smooth. -/
theorem refLog_smooth {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit) :
    ContDiffOn ℝ ∞ (refLog N δ) (logDomain parameterInterval parameterInterval_open).carrier :=
  ReferencePath.continuation_smooth rampLimit_pos hδ hδT parameterInterval_open N.logF_smooth

/-- The continued reference axial field is smooth. -/
theorem refAxial_smooth {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit) :
    ContDiffOn ℝ ∞ (refAxial N δ) (logDomain parameterInterval parameterInterval_open).carrier :=
  ReferencePath.continuation_smooth rampLimit_pos hδ hδT parameterInterval_open N.logU_smooth

/-- The angular profile: the reference before the endpoint, the activated field after. -/
@[expose] noncomputable def f (T κ δ : ℝ) : Field := fun p ↦
  if p.1 ≤ N.endpoint then N.refF δ p else
    activatedAngular T κ (refLog N δ) (N.logTime p.1, p.2)

/-- The axial profile: the reference before the endpoint, the controlled field after. -/
@[expose] noncomputable def U (T κ δ : ℝ) : Field := fun p ↦
  if p.1 ≤ N.endpoint then N.refU δ p else
    controlled T κ (refAxial N δ) (N.logTime p.1, p.2)

/-- Before the endpoint `f` is the reference angular profile. -/
theorem f_eq_reference (T κ δ : ℝ) {p : Point} (hp : p.1 ≤ N.endpoint) :
    f N T κ δ p = N.refF δ p := ite_eq_left hp

/-- Before the endpoint `U` is the reference axial profile. -/
theorem U_eq_reference (T κ δ : ℝ) {p : Point} (hp : p.1 ≤ N.endpoint) :
    U N T κ δ p = N.refU δ p := ite_eq_left hp

/-- For positive radius `f` is the activated field in log time. -/
theorem f_eq_logtime {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < rampLimit) (κ : ℝ) {p : Point}
    (hη : p.2 ∈ parameterInterval) (hX : 0 < p.1) :
    f N T κ δ p = activatedAngular T κ (refLog N δ) (N.logTime p.1, p.2) := by
  by_cases hp : p.1 ≤ N.endpoint
  · have ht : N.logTime p.1 ≤ 0 := (N.logTime_le_iff hX).2
      (by simpa only [Real.exp_zero, mul_one] using hp)
    rw [f_eq_reference N T κ δ hp, activatedAngular,
      controlled_eq_reference_before hT κ parameterInterval_open (refLog_smooth N hδ hδT) ht hη]
    exact N.refF_eq_logtime hδ hδT hη hX
  · exact ite_eq_right hp

/-- For positive radius `U` is the controlled field in log time. -/
theorem U_eq_logtime {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < rampLimit) (κ : ℝ) {p : Point}
    (hη : p.2 ∈ parameterInterval) (hX : 0 < p.1) :
    U N T κ δ p = controlled T κ (refAxial N δ) (N.logTime p.1, p.2) := by
  by_cases hp : p.1 ≤ N.endpoint
  · have ht : N.logTime p.1 ≤ 0 := (N.logTime_le_iff hX).2
      (by simpa only [Real.exp_zero, mul_one] using hp)
    rw [U_eq_reference N T κ δ hp,
      controlled_eq_reference_before hT κ parameterInterval_open (refAxial_smooth N hδ hδT) ht hη]
    exact N.refU_eq_logtime hδ hδT hη hX
  · exact ite_eq_right hp

/-- A field equal to a smooth log-time field for positive radius and to a smooth field before
the endpoint is smooth on the radial domain. -/
private theorem contDiffOn_of_logTime {g G R : Field}
    (hG : ContDiffOn ℝ ∞ G (logDomain parameterInterval parameterInterval_open).carrier)
    (hR : ContDiffOn ℝ ∞ R N.radialDomain.carrier)
    (hlog : ∀ q : Point, q.2 ∈ parameterInterval → 0 < q.1 → g q = G (N.logTime q.1, q.2))
    (href : ∀ q : Point, q.1 ≤ N.endpoint → g q = R q) :
    ContDiffOn ℝ ∞ g N.radialDomain.carrier := by
  intro p hp
  by_cases hX : 0 < p.1
  · have hs := (hG.contDiffAt ((logDomain parameterInterval parameterInterval_open).isOpen.mem_nhds
      (x := (N.logTime p.1, p.2)) ⟨mem_univ _, hp.2⟩)).comp p (N.logtime_smoothAt hX)
    refine (hs.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hX),
      continuousAt_snd.eventually (parameterInterval_open.mem_nhds hp.2)] with q hqX hqη
    exact hlog q hqη hqX
  · refine ((hR.contDiffAt (N.radialDomain.isOpen.mem_nhds hp)).congr_of_eventuallyEq ?_
      ).contDiffWithinAt
    filter_upwards [continuousAt_fst.eventually
      (Iio_mem_nhds ((le_of_not_gt hX).trans_lt N.endpoint_pos))] with q hq
    exact href q hq.le

/-- The angular profile is positive. -/
theorem f_pos (T κ δ : ℝ) {p : Point} (hp : p ∈ N.radialDomain.carrier) (hX : 0 ≤ p.1) :
    0 < f N T κ δ p := by
  by_cases hx : p.1 ≤ N.endpoint
  · rw [f_eq_reference N T κ δ hx]
    exact N.refF_pos δ hp hX
  · rw [f, ite_eq_right hx]
    exact activatedAngular_pos T κ _ _

/-- These are the radial pressure and lag inputs, recomputed from ACT. -/
@[expose] noncomputable def histories {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < rampLimit) (κ : ℝ) (P0 : ℝ → ℝ) (hP0 : ContDiff ℝ ∞ P0) :
    Profiles N.radialDomain where
  f := f N T κ δ
  U := U N T κ δ
  f_smooth := by
    exact contDiffOn_of_logTime N
      (activatedAngular_smooth T κ parameterInterval_open (refLog_smooth N hδ hδT))
      (N.refF_smooth hδ hδT) (fun _ ↦ f_eq_logtime N hT hδ hδT κ) (fun _ ↦ f_eq_reference N T κ δ)
  U_smooth := by
    exact contDiffOn_of_logTime N
      (controlled_smooth T κ parameterInterval_open (refAxial_smooth N hδ hδT))
      (N.refU_smooth hδ hδT) (fun _ ↦ U_eq_logtime N hT hδ hδT κ) (fun _ ↦ U_eq_reference N T κ δ)
  pressure0 := P0
  pressure0_smooth := fun _ _ ↦ hP0.contDiffAt

/-- At the endpoint the activated histories agree with the reference histories. -/
private theorem histories_initial {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < rampLimit) (κ : ℝ) (P0 : ℝ → ℝ) (hP0 : ContDiff ℝ ∞ P0)
    (r : HistoryRow) (η : ℝ) :
    profileHistory (histories N hT hδ hδT κ P0 hP0) r (N.endpoint, η) =
      profileHistory (N.histories hδ hδT P0 hP0) r (N.endpoint, η) := by
  rw [profileHistory_eq_initial_add_primitive, profileHistory_eq_initial_add_primitive]
  -- Proved apart: closing it by `rfl` makes the kernel compare the two profiles, which does not
  -- end when the bodies of Mathlib's definitions are visible.
  have hinit : profileInitial (histories N hT hδ hδT κ P0 hP0) r η =
      profileInitial (N.histories hδ hδT P0 hP0) r η := by
    cases r <;> simp only [profileInitial, histories, ReferencePath.Input.histories]
  rw [hinit]
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le N.endpoint_pos.le] at hx
  dsimp only [profileDensity, histories, ReferencePath.Input.histories]
  rw [f_eq_reference N T κ δ hx.2, U_eq_reference N T κ δ hx.2]

/-- Radii `X0 e ^ y` lie in the radial domain. -/
theorem log_radius_mem (y : ℝ) {η : ℝ} (hη : η ∈ parameterInterval) :
    (radius N.endpoint y, η) ∈ N.radialDomain.carrier := by
  refine ⟨?_, hη⟩
  have hx : 0 < N.scale * radius N.endpoint y :=
    mul_pos N.scale_pos (mul_pos N.endpoint_pos (Real.exp_pos y))
  linarith

/-- `f` in log time is the activated angular field. -/
theorem f_logPullback {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < rampLimit) (κ y : ℝ) {η : ℝ} (hη : η ∈ parameterInterval) :
    logPullback N.endpoint (f N T κ δ) (y, η) =
      activatedAngular T κ (refLog N δ) (y, η) := by
  unfold logPullback
  rw [f_eq_logtime N hT hδ hδT κ hη (mul_pos N.endpoint_pos (Real.exp_pos y))]
  simp only [radius, N.logTime_fromLog]

/-- `U` in log time is the controlled field. -/
theorem U_logPullback {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < rampLimit) (κ y : ℝ) {η : ℝ} (hη : η ∈ parameterInterval) :
    logPullback N.endpoint (U N T κ δ) (y, η) =
      controlled T κ (refAxial N δ) (y, η) := by
  unfold logPullback
  rw [U_eq_logtime N hT hδ hδT κ hη (mul_pos N.endpoint_pos (Real.exp_pos y))]
  simp only [radius, N.logTime_fromLog]

/-- The reference angular profile in log time. -/
theorem refF_logPullback {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    (y : ℝ) {η : ℝ} (hη : η ∈ parameterInterval) :
    logPullback N.endpoint (N.refF δ) (y, η) = referenceAngular (refLog N δ) (y, η) := by
  unfold logPullback
  rw [N.refF_eq_logtime hδ hδT hη (mul_pos N.endpoint_pos (Real.exp_pos y))]
  simp only [radius, N.logTime_fromLog]
  rfl

/-- The reference axial profile in log time. -/
theorem refU_logPullback {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    (y : ℝ) {η : ℝ} (hη : η ∈ parameterInterval) :
    logPullback N.endpoint (N.refU δ) (y, η) = refAxial N δ (y, η) := by
  unfold logPullback
  rw [N.refU_eq_logtime hδ hδT hη (mul_pos N.endpoint_pos (Real.exp_pos y))]
  simp only [radius, N.logTime_fromLog]
  rfl

/-- The activated histories in log time. -/
theorem histories_log_formula {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < rampLimit) (κ : ℝ) (P0 : ℝ → ℝ) (hP0 : ContDiff ℝ ∞ P0)
    (r : HistoryRow) (y : ℝ) {η : ℝ} (hη : η ∈ parameterInterval) :
    profileHistory (histories N hT hδ hδT κ P0 hP0) r (radius N.endpoint y, η) =
      logHistory N.endpoint
        (fun s ξ ↦ profileHistory (N.histories hδ hδT P0 hP0) s (N.endpoint, ξ))
        (activatedAngular T κ (refLog N δ)) (controlled T κ (refAxial N δ)) r (y, η) := by
  rw [← profileHistory_log_integral (histories N hT hδ hδT κ P0 hP0) N.endpoint r y η
    (fun t ↦ log_radius_mem N t hη)]
  apply logHistory_congr_slice
  · exact histories_initial N hT hδ hδT κ P0 hP0 r η
  · intro t
    exact f_logPullback N hT hδ hδT κ t hη
  · intro t
    exact U_logPullback N hT hδ hδT κ t hη

/-- The reference histories in log time. -/
theorem reference_histories_log_formula {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    (P0 : ℝ → ℝ) (hP0 : ContDiff ℝ ∞ P0) (r : HistoryRow) (y : ℝ)
    {η : ℝ} (hη : η ∈ parameterInterval) :
    profileHistory (N.histories hδ hδT P0 hP0) r (radius N.endpoint y, η) =
      logHistory N.endpoint
        (fun s ξ ↦ profileHistory (N.histories hδ hδT P0 hP0) s (N.endpoint, ξ))
        (referenceAngular (refLog N δ)) (refAxial N δ) r (y, η) := by
  rw [← profileHistory_log_integral (N.histories hδ hδT P0 hP0) N.endpoint r y η
    (fun t ↦ log_radius_mem N t hη)]
  apply logHistory_congr_slice
  · rfl
  · intro t
    exact refF_logPullback N hδ hδT t hη
  · intro t
    exact refU_logPullback N hδ hδT t hη

end FromReference

/-! ## Exact shear identities and cancellation of the common damping -/

/-- The radial pressure input `-2 ∂_y log f` of the activated profile. -/
noncomputable def activatedP1 (T κ : ℝ) (L : Field) (p : Point) : ℝ :=
  -2 * deriv (fun y ↦ Real.log (activatedAngular T κ L (y, p.2))) p.1

/-- The velocity scale `sqrt (2 radius) f`. -/
@[expose] noncomputable def velocity (X0 : ℝ) (f : Field) (p : Point) : ℝ :=
  Real.sqrt (2 * radius X0 p.1) * f p

/-- The reference lag input. -/
@[expose] noncomputable def referenceP2 (X0 : ℝ) (L U : Field) (p : Point) : ℝ :=
  -2 * radialPartial U p / velocity X0 (referenceAngular L) p

/-- The lag input of the activated profile. -/
noncomputable def activatedP2 (T κ X0 : ℝ) (L U : Field) (p : Point) : ℝ :=
  -2 * deriv (fun y ↦ controlled T κ U (y, p.2)) p.1 /
    velocity X0 (activatedAngular T κ L) p

/-- The shear slope `P2 / P1` of the activated profile. -/
noncomputable def shearSlope (T κ X0 : ℝ) (L U : Field) (p : Point) : ℝ :=
  activatedP2 T κ X0 L U p / activatedP1 T κ L p

/-- The shear size `P1 + P2 ^ 2 / P1` of the activated profile. -/
noncomputable def shearSize (T κ X0 : ℝ) (L U : Field) (p : Point) : ℝ :=
  activatedP1 T κ L p + activatedP2 T κ X0 L U p ^ 2 / activatedP1 T κ L p

/-- The shear size of the reference profile. -/
@[expose] noncomputable def referenceSize (X0 : ℝ) (L U : Field) (p : Point) : ℝ :=
  referenceP1 L p + referenceP2 X0 L U p ^ 2 / referenceP1 L p

/-- The damping is positive for `κ ∈ (0, 1]`. -/
theorem damping_pos (T κ y : ℝ) (hκ : κ ∈ Ioc (0 : ℝ) 1) : 0 < damping T κ y := by
  have hs := mul_le_mul_of_nonneg_left (OutgoingSchedule.sigma_le_one (y / T))
    (sub_nonneg.mpr hκ.2)
  dsimp only [damping, activation]
  nlinarith [hκ.1]

/-- The activated `P1` is the damping times the reference `P1`. -/
theorem activatedP1_eq (T κ : ℝ) {J : Set ℝ} (hJ : IsOpen J) {L : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier) (y : ℝ) {η : ℝ} (hη : η ∈ J) :
    activatedP1 T κ L (y, η) = damping T κ y * referenceP1 L (y, η) := by
  simp only [activatedP1, activatedAngular, Real.log_exp,
    (controlled_hasDerivAt T κ hJ hL y hη).deriv, referenceP1]
  ring

/-- The activated `P1` is positive where the reference one is. -/
theorem activatedP1_pos (T : ℝ) {κ : ℝ} (hκ : κ ∈ Ioc (0 : ℝ) 1)
    {J : Set ℝ} (hJ : IsOpen J) {L : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier) (y : ℝ) {η : ℝ} (hη : η ∈ J)
    (hp : 0 < referenceP1 L (y, η)) : 0 < activatedP1 T κ L (y, η) := by
  rw [activatedP1_eq T κ hJ hL y hη]
  exact mul_pos (damping_pos T κ y hκ) hp

/-- The activated `P2` in terms of the damping and the reference `P2`. -/
theorem activatedP2_eq (T κ : ℝ) {X0 : ℝ} (hX0 : 0 < X0)
    {J : Set ℝ} (hJ : IsOpen J) {L U : Field}
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier) (y : ℝ) {η : ℝ} (hη : η ∈ J) :
    activatedP2 T κ X0 L U (y, η) = damping T κ y * referenceP2 X0 L U (y, η) *
      (referenceAngular L (y, η) / activatedAngular T κ L (y, η)) := by
  have hs : Real.sqrt (2 * radius X0 y) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos (by norm_num) (mul_pos hX0 (Real.exp_pos y)))).ne'
  have hr : referenceAngular L (y, η) ≠ 0 := (Real.exp_pos _).ne'
  have ha : activatedAngular T κ L (y, η) ≠ 0 := (activatedAngular_pos T κ L _).ne'
  unfold activatedP2
  rw [(controlled_hasDerivAt T κ hJ hU y hη).deriv]
  dsimp only [referenceP2, velocity]
  field_simp [hs, hr, ha]

/-- The reference shear ratio contains no inverse power of the damping. -/
theorem shearSlope_eq (T : ℝ) {κ X0 : ℝ} (hκ : κ ∈ Ioc (0 : ℝ) 1) (hX0 : 0 < X0)
    {J : Set ℝ} (hJ : IsOpen J) {L U : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier)
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier) (y : ℝ) {η : ℝ} (hη : η ∈ J)
    (hp : referenceP1 L (y, η) ≠ 0) :
    shearSlope T κ X0 L U (y, η) =
      (referenceP2 X0 L U (y, η) / referenceP1 L (y, η)) *
        (referenceAngular L (y, η) / activatedAngular T κ L (y, η)) := by
  have hd := (damping_pos T κ y hκ).ne'
  have ha := (activatedAngular_pos T κ L (y, η)).ne'
  unfold shearSlope
  rw [activatedP1_eq T κ hJ hL y hη, activatedP2_eq T κ hX0 hJ hU y hη]
  field_simp [hd, hp, ha]

/-- The activated shear size minus the damped reference size. -/
theorem shearSize_error (T : ℝ) {κ X0 : ℝ} (hκ : κ ∈ Ioc (0 : ℝ) 1) (hX0 : 0 < X0)
    {J : Set ℝ} (hJ : IsOpen J) {L U : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier)
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier) (y : ℝ) {η : ℝ} (hη : η ∈ J)
    (hp : referenceP1 L (y, η) ≠ 0) :
    shearSize T κ X0 L U (y, η) - damping T κ y * referenceSize X0 L U (y, η) =
      damping T κ y * (referenceP2 X0 L U (y, η) ^ 2 / referenceP1 L (y, η)) *
        ((referenceAngular L (y, η) / activatedAngular T κ L (y, η)) ^ 2 - 1) := by
  have hd := (damping_pos T κ y hκ).ne'
  have ha := (activatedAngular_pos T κ L (y, η)).ne'
  unfold shearSize referenceSize
  rw [activatedP1_eq T κ hJ hL y hη, activatedP2_eq T κ hX0 hJ hU y hη]
  field_simp ; ring

end NavierStokes.StressActivation
