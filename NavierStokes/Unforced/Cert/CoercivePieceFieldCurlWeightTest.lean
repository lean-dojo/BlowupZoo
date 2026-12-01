/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveModeDerivative
public import NavierStokes.Unforced.Cert.CoerciveModeRotation
public import NavierStokes.Unforced.Cert.CoerciveRotation
public import NavierStokes.Unforced.Cert.CoerciveStatementLemmas

/-!
# The velocity mode of a test field is differentiable in space

The velocity mode `ψ_ι(σ, y)` of a periodic test field is an integral over time shifts and rotation
angles, and it can be differentiated in `y` under the integral sign.
`Breakdown.Coercive.CurlWeight.Internal.hasFDerivAt_modeVel_testField` shows that every component of
`y ↦ ψ_ι(σ, y)` is differentiable, with the gradient mode `(∇ψ)_ι` as derivative and a bound uniform
in `y`. `Breakdown.Coercive.CurlWeight.Internal.curlWeightSlice_abs_le_proof` of
`NavierStokes.Unforced.Cert.CoercivePieceFieldCurlWeight` integrates by parts against this mode.

## Motivation

The curl weight bound integrates by parts against the velocity mode of a periodic test field.
This module shows that this mode is differentiable in the space variable, that its derivative
is the gradient mode of the test field, and that the derivative is bounded. It serves the
coercive estimate of a certificate (question `unforced`). The chains certificate, coercive and
cell reach it.

## The idea

The mode `ψ_ι(σ, y)` is `1/(2π)` times the integral, over the time shifts `τ ∈ (0, 1]` and the
angles `φ ∈ (0, 2π]`, of the phase `e^{−i(2π ι₁ τ + ι₂ φ)}` times the rotated field
`R_{−φ} ψ(σ + τ, R_φ y)`. A periodic test field is smooth, and it vanishes outside a ball in
space, so its space derivative is bounded on a period. Hence one may differentiate under the
integral sign. The derivative of the integrand is the integrand of the gradient mode.

## Main results

* **all** `Breakdown.Coercive.CurlWeight.Internal.hasFDerivAt_modeVel_testField`: for a
  periodic test field `ψ`, a mode `ι`, a time `σ` and a component `l` there are a constant `C`
  and a map `D` such that `y ↦ ψ_ι(σ, y)_l` has the derivative `D y` at every `y`,
  `D y (e_j) = (∇ψ)_ι(σ, y)(l, j)`, and `‖D y‖ ≤ C`.
* **definition** `Breakdown.Coercive.CurlWeight.Internal.TestModes.modeTestIntegrand`,
  `Breakdown.Coercive.CurlWeight.Internal.TestModes.modeTestIntegrandDeriv`: the integrand of
  the velocity mode as a function of `(τ, φ)`, and its derivative in space.
* **all** `Breakdown.Coercive.CurlWeight.Internal.TestModes.norm_modeTestIntegrandDeriv_le`:
  the norm of the derivative of the integrand at `(τ, φ)` is at most `‖∇ψ(σ + τ)(R_φ x)‖`.
* **all** `Breakdown.Coercive.CurlWeight.Internal.TestModes.modeVel_eq_box`: the velocity mode
  of a periodic test field is `1/(2π)` times the integral of the integrand over the box.

There are 7 further lemmas: smoothness and bounds of the time slices of a test field, and
continuity of the two integrands.

* **general lemma** `Breakdown.Coercive.CurlWeight.Internal.TestModes.continuous_integrandDeriv_of`,
  `Breakdown.Coercive.CurlWeight.Internal.TestModes.continuous_integrand_of`,
  `Breakdown.Coercive.CurlWeight.Internal.TestModes.hasFDerivAt_integrand_of`,
  `Breakdown.Coercive.CurlWeight.Internal.TestModes.modeVel_eq_box_of`, in the last section of the
  file: basic facts that several modules use. Each has its own docstring.

## Relations

The box measure and the phase are `Breakdown.Coercive.Internal.ModeRotation.boxMeasure` and
`Breakdown.Coercive.Internal.ModeRotation.expFactor`
(`NavierStokes.Unforced.Cert.CoerciveModeRotation`); the rotated derivative is
`Breakdown.Coercive.ModeDerivative.Internal.rotConj`. The main result is used by
`Breakdown.Coercive.CurlWeight.Internal.curlWeightSlice_abs_le_proof`. The two integrands are
used again in `NavierStokes.Unforced.Cert.CoerciveSmoothMuWave`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuHarmonics`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsExpansion` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceMuReflect`.

The module uses the shared lemmas
`Breakdown.Coercive.Internal.ModeRotation.integrable_box_of_continuous` and
`Breakdown.Coercive.Internal.ModeRotation.ae_box` of
`NavierStokes.Unforced.Cert.CoerciveModeRotation`.

## What stays open

Nothing: the statements hold for every periodic test field.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace CurlWeight.Internal.TestModes

open Internal.ModeRotation ModeDerivative.Internal

def modeTestIntegrand (ψ : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (l : Fin 3) (x : Space)
    (p : ℝ × ℝ) : ℂ :=
  expFactor ι p.1 p.2 * ((axialRot (-p.2) (ψ (σ + p.1) (axialRot p.2 x)) l : ℝ) : ℂ)

def modeTestIntegrandDeriv (ψ : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (l : Fin 3) (x : Space)
    (p : ℝ × ℝ) : Space →L[ℝ] ℂ :=
  expFactor ι p.1 p.2 • (Complex.ofRealCLM.comp ((EuclideanSpace.proj l : Space →L[ℝ] ℝ).comp
    (rotConj axialRotationHolds_proof p.2 (fderiv ℝ (ψ (σ + p.1)) (axialRot p.2 x)))))

theorem contDiff_testSlice {ψ : ℝ → Space → Space} (hψ : IsPeriodicTestField ψ) (s : ℝ) :
    ContDiff ℝ ∞ (ψ s) :=
  hψ.1.comp (contDiff_const.prodMk contDiff_id)

theorem continuous_testSlice_fderiv {ψ : ℝ → Space → Space} (hψ : IsPeriodicTestField ψ) :
    Continuous (fun z : ℝ × Space => fderiv ℝ (ψ z.1) z.2) :=
  (ContDiff.fderiv (f := fun (z : ℝ × Space) (y : Space) => ψ z.1 y) (g := fun z => z.2)
    (hψ.1.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd
    (n := 0) (by simp)).continuous

theorem testSlice_fderiv_bound {ψ : ℝ → Space → Space} (hψ : IsPeriodicTestField ψ) (σ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc σ (σ + 1), ∀ y, ‖fderiv ℝ (ψ s) y‖ ≤ B := by
  obtain ⟨R, hR⟩ := hψ.2.2.1
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Space) R)).exists_bound_of_continuousOn
    (continuous_testSlice_fderiv hψ).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s hs y => ?_⟩
  by_cases hy : ‖y‖ ≤ R
  · exact (hC (s, y) ⟨hs, by rw [Metric.mem_closedBall, dist_zero_right]; exact hy⟩).trans (le_max_left _ _)
  · have hy' : R < ‖y‖ := lt_of_not_ge hy
    have h : ψ s =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hy')
        fun x hx => hR s x hx
    rw [h.fderiv_eq, fderiv_const_apply, norm_zero]
    exact le_max_right _ _

theorem hasFDerivAt_modeTestIntegrand {ψ : ℝ → Space → Space} (hψ : IsPeriodicTestField ψ) (ι : ℤ × ℤ)
    (σ : ℝ) (l : Fin 3) (x : Space) (p : ℝ × ℝ) :
    HasFDerivAt (fun x => modeTestIntegrand ψ ι σ l x p) (modeTestIntegrandDeriv ψ ι σ l x p) x := by
  have hRot := axialRotationHolds_proof
  have e1 : (fun x => axialRot p.2 x) = ⇑((rotIso hRot p.2 : Space ≃ₗᵢ[ℝ] Space).toContinuousLinearEquiv
      : Space →L[ℝ] Space) := by
    funext x
    exact (rotIso_apply hRot p.2 x).symm
  have h1 : HasFDerivAt (fun x => axialRot p.2 x)
      ((rotIso hRot p.2).toContinuousLinearEquiv : Space →L[ℝ] Space) x := by
    rw [e1]
    exact ContinuousLinearMap.hasFDerivAt _
  have h2 : HasFDerivAt (ψ (σ + p.1)) (fderiv ℝ (ψ (σ + p.1)) (axialRot p.2 x)) (axialRot p.2 x) :=
    ((contDiff_testSlice hψ (σ + p.1)).differentiable (by simp) _).hasFDerivAt
  have e3 : (fun w : Space => axialRot (-p.2) w) = ⇑((rotIso hRot p.2).symm.toContinuousLinearEquiv
      : Space →L[ℝ] Space) := by
    funext w
    exact (rotIso_symm_apply hRot p.2 w).symm
  have h3 : ∀ w, HasFDerivAt (fun w : Space => axialRot (-p.2) w)
      ((rotIso hRot p.2).symm.toContinuousLinearEquiv : Space →L[ℝ] Space) w := by
    intro w
    rw [e3]
    exact ContinuousLinearMap.hasFDerivAt _
  have h4 := (h3 _).comp x (h2.comp x h1)
  have h5 := ((EuclideanSpace.proj l : Space →L[ℝ] ℝ).hasFDerivAt).comp x h4
  have h6 := (Complex.ofRealCLM.hasFDerivAt).comp x h5
  have h7 := h6.const_mul (expFactor ι p.1 p.2)
  refine HasFDerivAt.congr_of_eventuallyEq (h7.congr_fderiv ?_) (Filter.Eventually.of_forall fun y => ?_)
  · refine ContinuousLinearMap.ext fun u => ?_
    simp [modeTestIntegrandDeriv, rotConj_apply, rotIso_apply, rotIso_symm_apply]
  · simp [modeTestIntegrand]

theorem continuous_modeTestIntegrandDeriv {ψ : ℝ → Space → Space} (hψ : IsPeriodicTestField ψ)
    (ι : ℤ × ℤ) (σ : ℝ) (l : Fin 3) (x : Space) :
    Continuous (fun p => modeTestIntegrandDeriv ψ ι σ l x p) := by
  have hA : Continuous (fun p : ℝ × ℝ => fderiv ℝ (ψ (σ + p.1)) (axialRot p.2 x)) :=
    (continuous_testSlice_fderiv hψ).comp ((continuous_const.add continuous_fst).prodMk
      (continuous_axialRot_of continuous_snd continuous_const))
  have hB : Continuous (fun p : ℝ × ℝ =>
      rotConj axialRotationHolds_proof p.2 (fderiv ℝ (ψ (σ + p.1)) (axialRot p.2 x))) :=
    Continuous.comp (g := fun q : ℝ × (Space →L[ℝ] Space) => rotConj axialRotationHolds_proof q.1 q.2)
      (f := fun p : ℝ × ℝ => (p.2, fderiv ℝ (ψ (σ + p.1)) (axialRot p.2 x)))
      (continuous_rotConj axialRotationHolds_proof) (continuous_snd.prodMk hA)
  refine continuous_clm_apply.2 fun u => ?_
  have e : (fun p => modeTestIntegrandDeriv ψ ι σ l x p u) = fun p => expFactor ι p.1 p.2 *
      ((rotConj axialRotationHolds_proof p.2 (fderiv ℝ (ψ (σ + p.1)) (axialRot p.2 x)) u l : ℝ) : ℂ) := by
    funext p
    simp [modeTestIntegrandDeriv]
  rw [e]
  exact (continuous_expFactor ι).mul (Complex.continuous_ofReal.comp
    ((EuclideanSpace.proj l : Space →L[ℝ] ℝ).continuous.comp (hB.clm_apply continuous_const)))

theorem continuous_modeTestIntegrand {ψ : ℝ → Space → Space} (hψ : IsPeriodicTestField ψ)
    (ι : ℤ × ℤ) (σ : ℝ) (l : Fin 3) (x : Space) :
    Continuous (fun p => modeTestIntegrand ψ ι σ l x p) := by
  have hA : Continuous (fun p : ℝ × ℝ => ψ (σ + p.1) (axialRot p.2 x)) :=
    hψ.1.continuous.comp ((continuous_const.add continuous_fst).prodMk
      (continuous_axialRot_of continuous_snd continuous_const))
  have hB : Continuous (fun p : ℝ × ℝ => axialRot (-p.2) (ψ (σ + p.1) (axialRot p.2 x))) :=
    continuous_axialRot_of continuous_snd.neg hA
  unfold modeTestIntegrand
  exact (continuous_expFactor ι).mul (Complex.continuous_ofReal.comp
    ((EuclideanSpace.proj l : Space →L[ℝ] ℝ).continuous.comp hB))

/-- The norm of `modeTestIntegrandDeriv ψ ι σ l x p`, the space derivative of the integrand of the
velocity mode at `p = (τ, φ)`, is at most `‖∇ψ(σ + τ)(R_φ x)‖`. Here `R_φ` is `axialRot φ`. -/
theorem norm_modeTestIntegrandDeriv_le {ψ : ℝ → Space → Space} (ι : ℤ × ℤ) (σ : ℝ) (l : Fin 3)
    (x : Space) (p : ℝ × ℝ) :
    ‖modeTestIntegrandDeriv ψ ι σ l x p‖ ≤ ‖fderiv ℝ (ψ (σ + p.1)) (axialRot p.2 x)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  unfold modeTestIntegrandDeriv
  rw [smul_apply, norm_smul, norm_expFactor, one_mul]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
  calc ‖(EuclideanSpace.proj l : Space →L[ℝ] ℝ) (rotConj axialRotationHolds_proof p.2
          (fderiv ℝ (ψ (σ + p.1)) (axialRot p.2 x)) u)‖
        ≤ ‖rotConj axialRotationHolds_proof p.2 (fderiv ℝ (ψ (σ + p.1)) (axialRot p.2 x)) u‖ := by
          simpa using PiLp.norm_apply_le (rotConj axialRotationHolds_proof p.2
            (fderiv ℝ (ψ (σ + p.1)) (axialRot p.2 x)) u) l
    _ ≤ ‖rotConj axialRotationHolds_proof p.2 (fderiv ℝ (ψ (σ + p.1)) (axialRot p.2 x))‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (ψ (σ + p.1)) (axialRot p.2 x)‖ * ‖u‖ :=
          mul_le_mul_of_nonneg_right (norm_rotConj_le _ _ _) (norm_nonneg _)

/-- For a periodic test field `ψ`, `modeVel ι ψ σ x l` is `1/(2π)` times the integral of
`modeTestIntegrand ψ ι σ l x` over the box `(0, 1] × (0, 2π]`. The box holds the time shifts `τ` and
the angles `φ`. -/
theorem modeVel_eq_box {ψ : ℝ → Space → Space} (hψ : IsPeriodicTestField ψ) (ι : ℤ × ℤ) (σ : ℝ)
    (l : Fin 3) (x : Space) :
    modeVel ι ψ σ x l = (1 / (2 * Real.pi) : ℂ) * ∫ p, modeTestIntegrand ψ ι σ l x p ∂boxMeasure := by
  unfold modeVel
  rw [modeAverage_eq]
  congr 1
  exact iter_eq_prod (fun τ φ => expFactor ι τ φ * ((axialRot (-φ) (ψ (σ + τ) (axialRot φ x)) l : ℝ) : ℂ))
    (Internal.ModeRotation.integrable_box_of_continuous (continuous_modeTestIntegrand hψ ι σ l x))

end CurlWeight.Internal.TestModes

namespace CurlWeight.Internal

open Internal.ModeRotation ModeDerivative.Internal TestModes

/-- The velocity mode of a periodic test field `ψ` is differentiable in space, with a bounded
derivative given by the gradient mode. For a mode `ι`, a time `σ` and a component `l` there are a
constant `C` and a map `D` such that `y ↦ modeVel ι ψ σ y l` has the derivative `D y` at every `y`,
with `‖D y‖ ≤ C`. Moreover `D y (unitVector j) = modeGrad ι (gradField ψ) σ y (l, j)`. -/
theorem hasFDerivAt_modeVel_testField {ψ : ℝ → Space → Space} (hψ : IsPeriodicTestField ψ) (ι : ℤ × ℤ) (σ : ℝ) (l : Fin 3) :
    ∃ C : ℝ, ∃ D : Space → (Space →L[ℝ] ℂ),
      (∀ y, HasFDerivAt (fun x => modeVel ι ψ σ x l) (D y) y) ∧
      (∀ y j, D y (unitVector j) = modeGrad ι (gradField ψ) σ y (l, j)) ∧
      ∀ y, ‖D y‖ ≤ C := by
  obtain ⟨B, hB0, hB⟩ := testSlice_fderiv_bound hψ σ
  have hbound : ∀ᵐ p ∂boxMeasure, ∀ x ∈ (Set.univ : Set Space),
      ‖modeTestIntegrandDeriv ψ ι σ l x p‖ ≤ B := by
    filter_upwards [Internal.ModeRotation.ae_box] with p hp x _
    refine (norm_modeTestIntegrandDeriv_le ι σ l x p).trans (hB _ ?_ _)
    exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  refine ⟨‖(1 / (2 * Real.pi) : ℂ)‖ * ∫ _p, B ∂boxMeasure,
    fun y => (1 / (2 * Real.pi) : ℂ) • ∫ p, modeTestIntegrandDeriv ψ ι σ l y p ∂boxMeasure, ?_, ?_, ?_⟩
  · intro y
    have hfun : (fun x => modeVel ι ψ σ x l) =
        fun x => (1 / (2 * Real.pi) : ℂ) * ∫ p, modeTestIntegrand ψ ι σ l x p ∂boxMeasure := by
      funext x
      exact modeVel_eq_box hψ ι σ l x
    rw [hfun]
    have hI := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := boxMeasure) (x₀ := y)
      (F := fun x p => modeTestIntegrand ψ ι σ l x p) (F' := fun x p => modeTestIntegrandDeriv ψ ι σ l x p)
      (bound := fun _ => B) Filter.univ_mem
      (Filter.Eventually.of_forall fun x => (continuous_modeTestIntegrand hψ ι σ l x).aestronglyMeasurable)
      (Internal.ModeRotation.integrable_box_of_continuous (continuous_modeTestIntegrand hψ ι σ l y))
      (continuous_modeTestIntegrandDeriv hψ ι σ l y).aestronglyMeasurable hbound
      (Internal.ModeRotation.integrable_box_of_continuous continuous_const)
      (Filter.Eventually.of_forall fun p x _ => hasFDerivAt_modeTestIntegrand hψ ι σ l x p)
    exact hI.const_mul _
  · intro y j
    have hint := Internal.ModeRotation.integrable_box_of_continuous (continuous_modeTestIntegrandDeriv hψ ι σ l y)
    rw [smul_apply, ContinuousLinearMap.integral_apply hint, smul_eq_mul]
    unfold modeGrad
    rw [modeAverage_eq]
    congr 1
    rw [iter_eq_prod (fun τ φ => expFactor ι τ φ * ((axialRot (-φ) (gradField ψ (σ + τ) (axialRot φ y)
      (axialRot φ (unitVector (l, j).2))) (l, j).1 : ℝ) : ℂ))]
    · congr 1
      funext p
      simp [modeTestIntegrandDeriv, rotConj_apply, gradField]
    · refine (hint.apply_continuousLinearMap (unitVector j)).congr (Filter.Eventually.of_forall fun p => ?_)
      simp [modeTestIntegrandDeriv, rotConj_apply, gradField]
  · intro y
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact norm_integral_le_of_norm_le (Internal.ModeRotation.integrable_box_of_continuous continuous_const)
      (hbound.mono fun p hp => hp y (Set.mem_univ _))

end CurlWeight.Internal

end Coercive

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Coercive.CurlWeight.Internal.TestModes

section

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology

/-- Let `(σ, y) ↦ W σ y` be of class `C¹` on `ℝ × ℝ³`. Then for all `ι`, `σ`, `l` and `x` the map
`p ↦ modeTestIntegrand W ι σ l x p` is continuous on `ℝ × ℝ`. Its value at `p` is the phase
`expFactor ι p.1 p.2` times the coordinate `l` of
`axialRot (-p.2) (W (σ + p.1) (axialRot p.2 x))`. -/
theorem continuous_integrand_of {W : ℝ → Space → Space}
    (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2))
    (ι : ℤ × ℤ) (σ : ℝ) (l : Fin 3) (x : Space) :
    Continuous (fun p => modeTestIntegrand W ι σ l x p) := by
  have hA : Continuous (fun p : ℝ × ℝ => W (σ + p.1) (axialRot p.2 x)) :=
    hW.continuous.comp ((continuous_const.add continuous_fst).prodMk
      (continuous_axialRot_of continuous_snd continuous_const))
  have hB : Continuous (fun p : ℝ × ℝ => axialRot (-p.2) (W (σ + p.1) (axialRot p.2 x))) :=
    continuous_axialRot_of continuous_snd.neg hA
  unfold modeTestIntegrand
  exact (Internal.ModeRotation.continuous_expFactor ι).mul (Complex.continuous_ofReal.comp
    ((EuclideanSpace.proj l : Space →L[ℝ] ℝ).continuous.comp hB))

/-- Let `(σ, y) ↦ W σ y` be of class `C¹` on `ℝ × ℝ³`. Then for all `ι`, `σ`, `l`, `x` and every
`p : ℝ × ℝ`, the map `x ↦ modeTestIntegrand W ι σ l x p` has the Fréchet derivative
`modeTestIntegrandDeriv W ι σ l x p` at `x`. By the chain rule, since `axialRot p.2` and
`axialRot (-p.2)` are linear isometries. -/
theorem hasFDerivAt_integrand_of {W : ℝ → Breakdown.Space → Breakdown.Space}
    (hW : ContDiff ℝ 1 (fun z : ℝ × Breakdown.Space => W z.1 z.2)) (ι : ℤ × ℤ)
    (σ : ℝ) (l : Fin 3) (x : Breakdown.Space) (p : ℝ × ℝ) :
    HasFDerivAt (fun x => modeTestIntegrand W ι σ l x p) (modeTestIntegrandDeriv W ι σ l x p) x := by
  have hRot := axialRotationHolds_proof
  have e1 : (fun x => Breakdown.axialRot p.2 x) = ⇑((ModeDerivative.Internal.rotIso hRot p.2 : Breakdown.Space ≃ₗᵢ[ℝ] Breakdown.Space).toContinuousLinearEquiv
      : Breakdown.Space →L[ℝ] Breakdown.Space) := by
    funext x
    exact (ModeDerivative.Internal.rotIso_apply hRot p.2 x).symm
  have h1 : HasFDerivAt (fun x => Breakdown.axialRot p.2 x)
      ((ModeDerivative.Internal.rotIso hRot p.2).toContinuousLinearEquiv : Breakdown.Space →L[ℝ] Breakdown.Space) x := by
    rw [e1]
    exact ContinuousLinearMap.hasFDerivAt _
  have h2 : HasFDerivAt (W (σ + p.1)) (fderiv ℝ (W (σ + p.1)) (Breakdown.axialRot p.2 x)) (Breakdown.axialRot p.2 x) :=
    (((hW.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ 1 (W (σ + p.1)))).differentiable (by norm_num) _).hasFDerivAt
  have e3 : (fun w : Breakdown.Space => Breakdown.axialRot (-p.2) w) = ⇑((ModeDerivative.Internal.rotIso hRot p.2).symm.toContinuousLinearEquiv
      : Breakdown.Space →L[ℝ] Breakdown.Space) := by
    funext w
    exact (ModeDerivative.Internal.rotIso_symm_apply hRot p.2 w).symm
  have h3 : ∀ w, HasFDerivAt (fun w : Breakdown.Space => Breakdown.axialRot (-p.2) w)
      ((ModeDerivative.Internal.rotIso hRot p.2).symm.toContinuousLinearEquiv : Breakdown.Space →L[ℝ] Breakdown.Space) w := by
    intro w
    rw [e3]
    exact ContinuousLinearMap.hasFDerivAt _
  have h4 := (h3 _).comp x (h2.comp x h1)
  have h5 := ((EuclideanSpace.proj l : Breakdown.Space →L[ℝ] ℝ).hasFDerivAt).comp x h4
  have h6 := (Complex.ofRealCLM.hasFDerivAt).comp x h5
  have h7 := h6.const_mul (Internal.ModeRotation.expFactor ι p.1 p.2)
  refine HasFDerivAt.congr_of_eventuallyEq (h7.congr_fderiv ?_) (Filter.Eventually.of_forall fun y => ?_)
  · refine ContinuousLinearMap.ext fun u => ?_
    simp [modeTestIntegrandDeriv, ModeDerivative.Internal.rotConj_apply, ModeDerivative.Internal.rotIso_apply, ModeDerivative.Internal.rotIso_symm_apply]
  · simp [modeTestIntegrand]

/-- Let `(σ, y) ↦ W σ y` be of class `C¹` on `ℝ × ℝ³`. Then for all `ι`, `σ`, `l` and `x` the map
`p ↦ modeTestIntegrandDeriv W ι σ l x p`, with values in the continuous linear maps from `ℝ³` to
`ℂ`, is continuous on `ℝ × ℝ`. The derivative `(σ, y) ↦ fderiv ℝ (W σ) y` is continuous. -/
theorem continuous_integrandDeriv_of {W : ℝ → Space → Space}
    (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2))
    (ι : ℤ × ℤ) (σ : ℝ) (l : Fin 3) (x : Space) :
    Continuous (fun p => modeTestIntegrandDeriv W ι σ l x p) := by
  have hA : Continuous (fun p : ℝ × ℝ => fderiv ℝ (W (σ + p.1)) (axialRot p.2 x)) :=
    (continuous_slice_fderiv hW).comp ((continuous_const.add continuous_fst).prodMk
      (continuous_axialRot_of continuous_snd continuous_const))
  have hB : Continuous (fun p : ℝ × ℝ =>
      ModeDerivative.Internal.rotConj axialRotationHolds_proof p.2 (fderiv ℝ (W (σ + p.1)) (axialRot p.2 x))) :=
    Continuous.comp (g := fun q : ℝ × (Space →L[ℝ] Space) => ModeDerivative.Internal.rotConj axialRotationHolds_proof q.1 q.2)
      (f := fun p : ℝ × ℝ => (p.2, fderiv ℝ (W (σ + p.1)) (axialRot p.2 x)))
      (ModeDerivative.Internal.continuous_rotConj axialRotationHolds_proof) (continuous_snd.prodMk hA)
  refine continuous_clm_apply.2 fun u => ?_
  have e : (fun p => modeTestIntegrandDeriv W ι σ l x p u) = fun p => Internal.ModeRotation.expFactor ι p.1 p.2 *
      ((ModeDerivative.Internal.rotConj axialRotationHolds_proof p.2 (fderiv ℝ (W (σ + p.1)) (axialRot p.2 x)) u l : ℝ) : ℂ) := by
    funext p
    simp [modeTestIntegrandDeriv]
  rw [e]
  exact (Internal.ModeRotation.continuous_expFactor ι).mul (Complex.continuous_ofReal.comp
    ((EuclideanSpace.proj l : Space →L[ℝ] ℝ).continuous.comp (hB.clm_apply continuous_const)))

end

open MeasureTheory Filter in
open scoped ContDiff ENNReal Topology in
/-- Let `(σ, y) ↦ W σ y` be of class `C¹` on `ℝ × ℝ³`. Then for all `ι`, `σ`, `l` and `x`,
`modeVel ι W σ x l` is `1 / (2 * π)` times the integral of `p ↦ modeTestIntegrand W ι σ l x p`
for `boxMeasure`. The integrand is continuous, so the iterated integral is an integral over the
box. -/
theorem modeVel_eq_box_of {W : ℝ → Space → Space}
    (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2)) (ι : ℤ × ℤ) (σ : ℝ)
    (l : Fin 3) (x : Space) :
    modeVel ι W σ x l = (1 / (2 * Real.pi) : ℂ) * ∫ p, modeTestIntegrand W ι σ l x p ∂Internal.ModeRotation.boxMeasure := by
  unfold modeVel
  rw [Internal.ModeRotation.modeAverage_eq]
  congr 1
  exact Internal.ModeRotation.iter_eq_prod (fun τ φ => Internal.ModeRotation.expFactor ι τ φ * ((axialRot (-φ) (W (σ + τ) (axialRot φ x)) l : ℝ) : ℂ))
    (Internal.ModeRotation.integrable_box_of_continuous (continuous_integrand_of hW ι σ l x))

end Breakdown.Coercive.CurlWeight.Internal.TestModes
