/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuReflect
public import NavierStokes.Unforced.Cert.ExtendedCoercivePairingSplit
import PDE.Analysis.Complex.Exponential
import PDE.Analysis.Complex.Numbers
import PDE.Analysis.ENNReal.Basic

/-!
# The pairing of the velocity modes with a field of the size of `(v·∇)W`

In the velocity estimate a field `Y` appears of which only the mode norms are known: they are those
of the modes of `(v·∇)W`. The main result is
`Breakdown.Coercive.Internal.WeakPieceMuReflect.reflected_pairing_bound_weak`: for a smooth
perturbation `v` and a velocity piece, `muPairing` of `v` and `Y` is at least minus an integral of
mode amplitudes of `∇W` and `v`. The integrand is `(Σ_α |(∇W)_α| |v_{ι-α}|)²/(2η) + η wt² |v_ι|²/2`,
summed over the modes `ι` of the piece. The theorem assumes `ModeSquareSumHolds`, and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceMu` uses it.

## Motivation

In the velocity estimate the solenoidal part of `L v` contains a field `Y`, the reflection
of `(v·∇)W` at the solenoidal fields. Nothing is known about `Y` at points, only that each
of its modes has the same norm as the corresponding mode of `(v·∇)W`. This module bounds the
pairing of the velocity modes of a piece with such a field, for a model that is once
continuously differentiable. It serves the velocity estimate in the coercive estimate of an
extended certificate (question `unforced`).

## The idea

The model is a finite sum of harmonics along time shifts and rotations, so the mode `ι` of
`(v·∇)W` is a finite sum over the harmonics `α` of a mode of `∇W` applied to the mode
`ι - α` of `v`. Its amplitude is at most the sum over `α` of the amplitude of the mode `α` of
`∇W` times the amplitude of the mode `ι - α` of `v`. The pairing term of the mode `ι` is at
most the weight times `|v_ι| |Y_ι|`. The inequality of Young with the parameter `η` of the
piece splits this into `|Y_ι|²/(2η)` and `η` times the squared weight times `|v_ι|²/2`.
After integration over a period the squared norm of `Y_ι` is that of the mode of `(v·∇)W`.

## Main results

* **all** `Breakdown.Coercive.Internal.WeakPieceMuReflect.reflected_pairing_bound_weak`: let
  the weights be admissible, `W` continuously differentiable in `(σ, y)`, periodic and
  divergence free, `v` a smooth perturbation and `β` a velocity piece with weight `wt` and
  parameter `η`. Let `Y` be a periodic square integrable field whose modes have the same
  squared norms over a period as the modes of `(v·∇)W`. If the integral over a period of the
  sum over the modes `ι` of the piece of
  `(Σ_α |(∇W)_α| |v_{ι-α}|)²/(2η) + η wt² |v_ι|²/2` is finite, then `muPairing` of `v` and
  `Y` with the signed weight is at least minus that integral. It assumes
  `ModeSquareSumHolds`.
* **all** `Breakdown.Coercive.Internal.WeakPieceMuHarmonics.orbit_expansion`: for admissible
  weights and a periodic `W` that is continuously differentiable in `(σ, y)`, the rotated
  field at `(σ + τ, R_φ y)` is the sum over the harmonics `β` of
  `e^{i (2π β₁ τ + β₂ φ)}` times the mode `β` of `W` at `(σ, y)`.

The module also contains the lemmas that lead to the expansion, and two private
declarations.

## Relations

The module uses the bound for a model with two derivatives in
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuReflect` and the weights of
`NavierStokes.Unforced.Cert.ExtendedCoercivePairingSplit`. The first theorem is used by
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceMu`, the second by
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceMuTransport`.

## What stays open

Nothing beyond the hypotheses. That a field `Y` with these mode norms exists is shown where
the theorem is used, from the reflection at the solenoidal fields.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.WeakPieceMuHarmonics

open Filter

open Internal.ModeRotation ModeDerivative.Internal CurlWeight.Internal.TestModes Internal.MuSmooth

/-- The rotated field `axialRot (-φ) (W (σ + τ) (axialRot φ y))` is the sum over the harmonics `β`
of `e^{i (2π β₁ τ + β₂ φ)}` times `modeVel β W σ y`. Here the weights are admissible for `W` with
the harmonics of `h` (`IsAdmissibleWeak`), and `W` is periodic in time and continuously
differentiable in `(σ, y)`. -/
theorem orbit_expansion {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (w : Space → ℝ) (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : CoerciveWeak.IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (σ : ℝ) (y : Space) (τ φ : ℝ) (i : Fin 3) :
    ((axialRot (-φ) (W (σ + τ) (axialRot φ y)) i : ℝ) : ℂ)
      = ∑ β ∈ h.harmonics, Complex.exp (((2 * Real.pi * β.1 * τ + β.2 * φ : ℝ) : ℂ) * Complex.I)
        * modeVel β W σ y i := by
  rw [Internal.SmoothPieceMuHarmonics.orbit_expansion_re h.harmonics W hW.continuous hWp hm.harmonics_span σ y τ φ i]
  refine ofReal_sum_re_eq_sum_of_conj h.harmonics hm.harmonics_neg
    (fun β => Complex.exp (((2 * Real.pi * β.1 * τ + β.2 * φ : ℝ) : ℂ) * Complex.I) * modeVel β W σ y i)
    fun β => ?_
  rw [exp_neg_index_eq_conj_exp, Internal.SmoothPieceMuDivergence.modeVel_neg, map_mul]

section Derivative

open Filter Internal.ModeRotation ModeDerivative.Internal CurlWeight.Internal.TestModes

theorem modeVel_hasFDerivAt_local {W : ℝ → Space → Space}
    (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2)) (ι : ℤ × ℤ) (σ : ℝ) (l : Fin 3) (y : Space) :
    ∃ L : Space →L[ℝ] ℂ, HasFDerivAt (fun x => modeVel ι W σ x l) L y ∧
      ∀ j, L (unitVector j) = modeGrad ι (gradField W) σ y (l, j) := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ z ∈ Set.Icc σ (σ + 1) ×ˢ Metric.closedBall (0 : Space) (‖y‖ + 1),
      ‖fderiv ℝ (W z.1) z.2‖ ≤ B :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
      (continuous_slice_fderiv hW).continuousOn
  have hbound : ∀ᵐ p ∂boxMeasure, ∀ x ∈ Metric.ball y 1,
      ‖modeTestIntegrandDeriv W ι σ l x p‖ ≤ B := by
    filter_upwards [ModeRotation.ae_box] with p hp x hx
    refine (norm_modeTestIntegrandDeriv_le ι σ l x p).trans (hB (σ + p.1, axialRot p.2 x) ⟨?_, ?_⟩)
    · exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    · rw [Metric.mem_closedBall, dist_zero_right,
        norm_axialRot axialRotationHolds_proof]
      exact (norm_lt_of_mem_ball hx).le
  refine ⟨(1 / (2 * Real.pi) : ℂ) • ∫ p, modeTestIntegrandDeriv W ι σ l y p ∂boxMeasure, ?_, ?_⟩
  · have hfun : (fun x => modeVel ι W σ x l) =
        fun x => (1 / (2 * Real.pi) : ℂ) * ∫ p, modeTestIntegrand W ι σ l x p ∂boxMeasure := by
      funext x
      exact CurlWeight.Internal.TestModes.modeVel_eq_box_of hW ι σ l x
    rw [hfun]
    have hI := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := boxMeasure) (x₀ := y)
      (F := fun x p => modeTestIntegrand W ι σ l x p) (F' := fun x p => modeTestIntegrandDeriv W ι σ l x p)
      (bound := fun _ => B) (Metric.ball_mem_nhds y one_pos)
      (Filter.Eventually.of_forall fun x =>
        (CurlWeight.Internal.TestModes.continuous_integrand_of hW ι σ l x).aestronglyMeasurable)
      (ModeRotation.integrable_box_of_continuous (CurlWeight.Internal.TestModes.continuous_integrand_of hW ι σ l y))
      (CurlWeight.Internal.TestModes.continuous_integrandDeriv_of hW ι σ l y).aestronglyMeasurable hbound
      (ModeRotation.integrable_box_of_continuous continuous_const)
      (Filter.Eventually.of_forall fun p x _ => CurlWeight.Internal.TestModes.hasFDerivAt_integrand_of hW ι σ l x p)
    exact hI.const_mul _
  · intro j
    have hint := ModeRotation.integrable_box_of_continuous (CurlWeight.Internal.TestModes.continuous_integrandDeriv_of hW ι σ l y)
    rw [smul_apply, ContinuousLinearMap.integral_apply hint, smul_eq_mul]
    unfold modeGrad
    rw [modeAverage_eq]
    congr 1
    rw [iter_eq_prod (fun τ φ => expFactor ι τ φ * ((axialRot (-φ) (gradField W (σ + τ) (axialRot φ y)
      (axialRot φ (unitVector (l, j).2))) (l, j).1 : ℝ) : ℂ))]
    · congr 1
      funext p
      simp [modeTestIntegrandDeriv, rotConj_apply, gradField]
    · refine (hint.apply_continuousLinearMap (unitVector j)).congr (Filter.Eventually.of_forall fun p => ?_)
      simp [modeTestIntegrandDeriv, rotConj_apply, gradField]

theorem grad_orbit_expansion_re (H : Finset (ℤ × ℤ)) {W : ℝ → Space → Space}
    (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (hspan : ∀ σ y i, W σ y i = ∑ β ∈ H, (modeVel β W σ y i).re)
    (σ : ℝ) (y : Space) (τ φ : ℝ) (i j : Fin 3) :
    axialRot (-φ) (fderiv ℝ (W (σ + τ)) (axialRot φ y) (axialRot φ (unitVector j))) i
      = ∑ β ∈ H, (Complex.exp (((2 * Real.pi * β.1 * τ + β.2 * φ : ℝ) : ℂ) * Complex.I)
        * modeGrad β (gradField W) σ y (i, j)).re := by
  have hRot := axialRotationHolds_proof
  set Rp : Space →L[ℝ] Space := ((rotIso hRot φ).toContinuousLinearEquiv : Space →L[ℝ] Space)
  set Rm : Space →L[ℝ] Space := ((rotIso hRot φ).symm.toContinuousLinearEquiv : Space →L[ℝ] Space)
  have hRp : ∀ x, Rp x = axialRot φ x := fun x => rotIso_apply hRot φ x
  have hRm : ∀ x, Rm x = axialRot (-φ) x := fun x => rotIso_symm_apply hRot φ x
  have hf : HasFDerivAt (fun x => axialRot (-φ) (W (σ + τ) (axialRot φ x)) i)
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (Rm.comp ((fderiv ℝ (W (σ + τ)) (Rp y)).comp Rp))) y := by
    have h1 : HasFDerivAt (fun x => W (σ + τ) (Rp x)) ((fderiv ℝ (W (σ + τ)) (Rp y)).comp Rp) y :=
      ((((hW.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ 1 (W (σ + τ)))).differentiable (by norm_num)) (Rp y)).hasFDerivAt.comp y Rp.hasFDerivAt
    have h2 := (Rm.hasFDerivAt (x := W (σ + τ) (Rp y))).comp y h1
    have h3 := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp y h2
    have hfun : (fun x => axialRot (-φ) (W (σ + τ) (axialRot φ x)) i)
        = (⇑(EuclideanSpace.proj i : Space →L[ℝ] ℝ) ∘ ⇑Rm ∘ fun x => W (σ + τ) (Rp x)) := by
      funext x
      simp only [Function.comp, hRp, hRm]
      rfl
    rw [hfun]
    exact h3
  choose L hL hLe using fun α => modeVel_hasFDerivAt_local hW α σ i y
  have hg : HasFDerivAt (fun x => ∑ α ∈ H,
        (Complex.exp (((2 * Real.pi * α.1 * τ + α.2 * φ : ℝ) : ℂ) * Complex.I) * modeVel α W σ x i).re)
      (∑ α ∈ H, Complex.reCLM.comp
        (Complex.exp (((2 * Real.pi * α.1 * τ + α.2 * φ : ℝ) : ℂ) * Complex.I) • L α)) y :=
    HasFDerivAt.fun_sum fun α _ => Complex.reCLM.hasFDerivAt.comp y ((hL α).const_mul _)
  have heq : (fun x => axialRot (-φ) (W (σ + τ) (axialRot φ x)) i)
      = fun x => ∑ α ∈ H,
        (Complex.exp (((2 * Real.pi * α.1 * τ + α.2 * φ : ℝ) : ℂ) * Complex.I) * modeVel α W σ x i).re :=
    funext fun x => Internal.SmoothPieceMuHarmonics.orbit_expansion_re H W hW.continuous hWp hspan σ x τ φ i
  rw [heq] at hf
  have hu := congrArg (fun T : Space →L[ℝ] ℝ => T (unitVector j)) (hf.unique hg)
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_apply, Complex.reCLM_apply, smul_eq_mul, hLe] at hu
  rw [← hu]
  simp only [hRp, hRm]
  rfl

end Derivative

theorem grad_orbit_expansion {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (w : Space → ℝ) (W : ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (hm : CoerciveWeak.IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (σ : ℝ) (y : Space) (τ φ : ℝ) (i j : Fin 3) :
    ((axialRot (-φ) (fderiv ℝ (W (σ + τ)) (axialRot φ y) (axialRot φ (unitVector j))) i : ℝ) : ℂ)
      = ∑ β ∈ h.harmonics, Complex.exp (((2 * Real.pi * β.1 * τ + β.2 * φ : ℝ) : ℂ) * Complex.I)
        * modeGrad β (gradField W) σ y (i, j) := by
  rw [grad_orbit_expansion_re h.harmonics hW hWp hm.harmonics_span σ y τ φ i j]
  refine ofReal_sum_re_eq_sum_of_conj h.harmonics hm.harmonics_neg
    (fun β => Complex.exp (((2 * Real.pi * β.1 * τ + β.2 * φ : ℝ) : ℂ) * Complex.I)
      * modeGrad β (gradField W) σ y (i, j)) fun β => ?_
  rw [exp_neg_index_eq_conj_exp, Internal.MuSmooth.modeGrad_neg, map_mul]

theorem stretch_mode_le {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (w : Space → ℝ) (W : ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (hm : CoerciveWeak.IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (v : ℝ → Space → Space) (hvc : Continuous (fun z : ℝ × Space => v z.1 z.2)) (ι : ℤ × ℤ) (σ : ℝ)
    (y : Space) :
    velAmp (fun σ y => fderiv ℝ (W σ) y (v σ y)) ι σ y
      ≤ ∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y := by
  have hE : ∀ τ φ : ℝ, ∀ i j : Fin 3,
      ((axialRot (-φ) (fderiv ℝ (W (σ + τ)) (axialRot φ y) (axialRot φ (unitVector j))) i : ℝ) : ℂ)
        = (((0 : ℝ) : ℝ) : ℂ) + ∑ α ∈ h.harmonics,
          Complex.exp (((2 * Real.pi * α.1 * τ + α.2 * φ : ℝ) : ℂ) * Complex.I)
            * modeGrad α (gradField W) σ y (i, j) := by
    intro τ φ i j
    rw [grad_orbit_expansion m P h w W HW hm hW hWp σ y τ φ i j, Complex.ofReal_zero, zero_add]
  have hmp := fun i => Internal.MuSmooth.mode_product h.harmonics W v hvc σ y (fun _ _ => 0)
    (fun α ij => modeGrad α (gradField W) σ y ij) hE ι i
  have hsplit : modeVel ι (fun σ y => fderiv ℝ (W σ) y (v σ y)) σ y
      = ∑ α ∈ h.harmonics,
        (fun i => ∑ j : Fin 3, modeGrad α (gradField W) σ y (i, j) * modeVel (ι - α) v σ y j) := by
    funext i
    rw [hmp i, Finset.sum_apply]
    simp only [Complex.ofReal_zero, zero_mul, zero_add]
    exact Finset.sum_comm
  show Internal.MuSmooth.cnorm3 (modeVel ι (fun σ y => fderiv ℝ (W σ) y (v σ y)) σ y)
    ≤ ∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y
  rw [hsplit]
  refine (Internal.MuSmooth.cnorm3_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  exact Internal.MuSmooth.cnorm3_mat_le (fun ij => modeGrad α (gradField W) σ y ij) _

end Internal.WeakPieceMuHarmonics

namespace Internal.WeakPieceMuReflect

open ModeL2Internal (IsSquareField weightedModeTerm slab)

private def pressDensity {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (h : HarmonicBounds)
    (W v : ℝ → Space → Space) (β : Fin nM) (ι : ℤ × ℤ) (z : ℝ × Space) : ℝ :=
  ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
    * ((∑ α ∈ h.harmonics, gradAmp (gradField W) α z.1 z.2 * velAmp v (ι - α) z.1 z.2) ^ 2 / (2 * (m.muP β).eta)
      + (1 / 2) * (m.muP β).eta * (m.muP β).wt z.2 ^ 2 * velAmp v ι z.1 z.2 ^ 2)

private def reflDensity {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM)
    (v Y : ℝ → Space → Space) (β : Fin nM) (ι : ℤ × ℤ) (z : ℝ × Space) : ℝ :=
  ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
    * (cnormSq (modeVel ι Y z.1 z.2) / (2 * (m.muP β).eta)
      + (1 / 2) * (m.muP β).eta * (m.muP β).wt z.2 ^ 2 * velAmp v ι z.1 z.2 ^ 2)

/-- The pairing of the velocity modes of a piece with a field `Y` as large as `(v·∇)W` is bounded
below. Assume `ModeSquareSumHolds`, admissible weights, `W` periodic, divergence free and `C¹`, `v`
a smooth perturbation, `Y` periodic and square integrable with the mode norms of `(v·∇)W` over a
period; if the integral `I` over a period of the sum over the piece of
`(Σ_α |(∇W)_α| |v_{ι-α}|)²/(2η) + η wt² |v_ι|²/2` is finite, `muPairing` of `v` and `Y` with the
signed weight is at least `-I`. The proof applies Young's inequality with `η` to each mode, replaces
the mode norm of `Y` by that of `(v·∇)W`, and bounds it by `stretch_mode_le`. -/
theorem reflected_pairing_bound_weak {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
    (W : ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (hm : CoerciveWeak.IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
        (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (β : Fin nM) (hPars : ModeSquareSumHolds)
    (Y : ℝ → Space → Space)
    (hYm : AEStronglyMeasurable (fun z : ℝ × Space => Y z.1 z.2) volume) (hYp : IsTimePeriodic Y)
    (hY2 : periodLIntegral (fun σ y => ‖Y σ y‖ ^ 2) < ⊤)
    (hYmodes : ∀ ι : ℤ × ℤ, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι Y σ y)))
      = ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι (fun σ y => fderiv ℝ (W σ) y (v σ y)) σ y)))
    (hPr : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
        * ((∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2 / (2 * (m.muP β).eta)
          + (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2 * velAmp v ι σ y ^ 2))) < ⊤) :
    -(∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
        * ((∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2 / (2 * (m.muP β).eta)
          + (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2 * velAmp v ι σ y ^ 2))).toReal ≤ muPairing (fun ι y => PieceWeights.sgn (m.muP β).modes ι * (m.muP β).wt y) v Y := by
  -- Setup: `(m.muP β).eta` is positive, `(m.muP β).wt` is nonnegative and continuous, and the
  -- weights `SmoothPieceSplit.muWt m β` are bounded by `B`.
  have hη : 0 < (m.muP β).eta := hm.mu_eta_pos β
  have hη2 : 0 < 2 * (m.muP β).eta := by linarith
  have hφ0 : ∀ y, 0 ≤ (m.muP β).wt y := hm.mu_wt_nonneg β
  obtain ⟨Kl, hKl⟩ := hm.mu_increment β
  have hφc : Continuous (m.muP β).wt := hKl.continuous
  have hvc : Continuous (fun z : ℝ × Space => v z.1 z.2) := hv.smooth.continuous
  have hGc : Continuous (fun z : ℝ × Space => gradField W z.1 z.2) :=
    continuous_slice_fderiv hW
  have hFc : Continuous (fun z : ℝ × Space => fderiv ℝ (W z.1) z.2 (v z.1 z.2)) :=
    (continuous_slice_fderiv hW).clm_apply hvc
  obtain ⟨B, hB⟩ := CoerciveWeak.Internal.WeakPairingSplit.muWeight_bound hm
  have hB' : ∀ ι y, |SmoothPieceSplit.muWt m β ι y| ≤ B := hB β
  have hwm := CoerciveWeak.Internal.WeakPairingSplit.muWeight_measurable hm β
  -- The fields `scaledField v` and `Y` are measurable, periodic and square integrable, so the mode
  -- terms are summable (`hsY`), with sum `muPairing` (`e`).
  have hU := Internal.SmoothWeightSplit.scaledField_square hv
  have hYs : IsSquareField Y := ⟨hYm, hYp, hY2⟩
  obtain ⟨K, hK⟩ := ModeL2Internal.weightedMode_bound hPars (SmoothPieceSplit.muWt m β) hwm hB' hU
  have hsY := (hK _ _ hYs hYs).1
  have e : muPairing (fun ι y => PieceWeights.sgn (m.muP β).modes ι * (m.muP β).wt y) v Y
      = ∑' ι, weightedModeTerm (SmoothPieceSplit.muWt m β)
        (scaledField v) Y ι :=
    Internal.SmoothPieceSplit.muPairing_eq_scaled _ v Y
  -- The integral of the statement is the sum over `ι` of the integrals of
  -- `pressDensity m h W v β ι` (`hPrEq`), each finite by the hypothesis `hPr`.
  have hqc : ∀ ι, Continuous (pressDensity m h W v β ι) := by
    intro ι
    unfold pressDensity
    refine continuous_const.mul (((continuous_finsetSum _ fun α _ =>
      (Internal.MuSmooth.continuous_gradAmp hGc α).mul (Internal.MuSmooth.continuous_velAmp hvc (ι - α))).pow 2).div_const _
        |>.add (((continuous_const.mul ((hφc.comp continuous_snd).pow 2)).mul
          ((Internal.MuSmooth.continuous_velAmp hvc ι).pow 2))))
  have hqm : ∀ ι, AEMeasurable (fun z => ENNReal.ofReal (pressDensity m h W v β ι z)) slab :=
    fun ι => (ENNReal.measurable_ofReal.comp (hqc ι).measurable).aemeasurable
  have hPrEq : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
        * ((∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2 / (2 * (m.muP β).eta)
          + (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2 * velAmp v ι σ y ^ 2))) = ∑' ι, ∫⁻ z, ENNReal.ofReal (pressDensity m h W v β ι z) ∂slab := by
    rw [← lintegral_tsum hqm]
    exact (lintegral_prod _ (AEMeasurable.tsum hqm)).symm
  rw [hPrEq] at hPr ⊢
  have hQt : ∀ ι, ∫⁻ z, ENNReal.ofReal (pressDensity m h W v β ι z) ∂slab ≠ ⊤ := fun ι =>
    ((le_tsum _ ι).trans_lt hPr).ne
  -- For each mode `ι`, minus the mode term is at most the integral of `pressDensity m h W v β ι`
  -- over the slab (`hterm`).
  have hterm : ∀ ι, -weightedModeTerm (SmoothPieceSplit.muWt m β)
      (scaledField v) Y ι
        ≤ (∫⁻ z, ENNReal.ofReal (pressDensity m h W v β ι z) ∂slab).toReal := by
    intro ι
    have hint := ModeL2Internal.integrable_weightedMode hPars _ hwm hB' hU hYs ι
    rw [ModeL2Internal.weightedModeTerm_eq hPars _ hwm hB' hU hYs ι, ← integral_neg]
    have h1 : ∫ z, -(Complex.I * (SmoothPieceSplit.muWt m β ι z.2 : ℂ)
          * cdot (modeVel ι (scaledField v) z.1 z.2) (modeVel ι Y z.1 z.2)).re ∂slab
        ≤ (∫⁻ z, ENNReal.ofReal (-(Complex.I * (SmoothPieceSplit.muWt m β ι z.2 : ℂ)
          * cdot (modeVel ι (scaledField v) z.1 z.2) (modeVel ι Y z.1 z.2)).re) ∂slab).toReal := by
      have hn : Integrable (fun z : ℝ × Space => -(Complex.I * (SmoothPieceSplit.muWt m β ι z.2 : ℂ)
          * cdot (modeVel ι (scaledField v) z.1 z.2) (modeVel ι Y z.1 z.2)).re) slab :=
        hint.neg
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hn]
      linarith [@ENNReal.toReal_nonneg (∫⁻ z, ENNReal.ofReal (- -(Complex.I * (SmoothPieceSplit.muWt m β ι z.2 : ℂ)
          * cdot (modeVel ι (scaledField v) z.1 z.2) (modeVel ι Y z.1 z.2)).re) ∂slab)]
    refine h1.trans (ENNReal.toReal_mono (hQt ι) ?_)
    have hd0 : 0 ≤ ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) := by
      rcases Internal.SmoothPieceMuReflect.ind_cases (PieceWeights.inPiece (m.muP β).modes ι) with h | h <;> simp [h]
    have hb0 : ∀ z : ℝ × Space, 0 ≤ (1 / 2) * (m.muP β).eta * (m.muP β).wt z.2 ^ 2 * velAmp v ι z.1 z.2 ^ 2 :=
      fun z => by positivity
    -- Young's inequality with `(m.muP β).eta` at each point (`pointwise_absorb`): minus the
    -- integrand of the mode term is at most `reflDensity m v Y β ι z`.
    have hpt : ∀ z : ℝ × Space, ENNReal.ofReal (-(Complex.I * (SmoothPieceSplit.muWt m β ι z.2 : ℂ)
          * cdot (modeVel ι (scaledField v) z.1 z.2) (modeVel ι Y z.1 z.2)).re)
        ≤ ENNReal.ofReal (reflDensity m v Y β ι z) := by
      intro z
      apply ENNReal.ofReal_le_ofReal
      exact Internal.SmoothPieceMuReflect.pointwise_absorb (modeVel ι (scaledField v) z.1 z.2) (modeVel ι Y z.1 z.2)
        (abs_sgn_eq_ind _ ι) (Internal.SmoothPieceMuReflect.ind_cases _) (hφ0 z.2) (by positivity) hη
        (Internal.SmoothPieceMuReflect.cnormSq_scaled v ι z.1 z.2)
    have hYa : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (cnormSq (modeVel ι Y z.1 z.2))) slab :=
      (ENNReal.measurable_ofReal.comp_aemeasurable (ModeL2Internal.aestronglyMeasurable_cnormSq
        (fun i => Internal.FieldModes.aestronglyMeasurable_modeVel hYm ι i)).aemeasurable).mono_ac ModeL2Internal.slab_ac
    have hFa : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (cnormSq (modeVel ι
        (fun σ y => fderiv ℝ (W σ) y (v σ y)) z.1 z.2))) slab :=
      (ENNReal.measurable_ofReal.comp (Internal.MuSmooth.continuous_cnormSq_modeVel hFc ι).measurable).aemeasurable
    have hSc : Continuous (fun z : ℝ × Space => (∑ α ∈ h.harmonics, gradAmp (gradField W) α z.1 z.2
        * velAmp v (ι - α) z.1 z.2) ^ 2) :=
      (continuous_finsetSum _ fun α _ =>
        (Internal.MuSmooth.continuous_gradAmp hGc α).mul (Internal.MuSmooth.continuous_velAmp hvc (ι - α))).pow 2
    have hSa : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal ((∑ α ∈ h.harmonics, gradAmp (gradField W) α z.1 z.2
        * velAmp v (ι - α) z.1 z.2) ^ 2)) slab :=
      (ENNReal.measurable_ofReal.comp hSc.measurable).aemeasurable
    -- By hypothesis `hYmodes` the squared norm of mode `ι` of `Y` has the integral of that of
    -- `fderiv ℝ (W σ) y (v σ y)`, which `stretch_mode_le` bounds.
    have hYF : ∫⁻ z, ENNReal.ofReal (cnormSq (modeVel ι Y z.1 z.2)) ∂slab
        = ∫⁻ z, ENNReal.ofReal (cnormSq (modeVel ι (fun σ y => fderiv ℝ (W σ) y (v σ y)) z.1 z.2)) ∂slab := by
      calc ∫⁻ z, ENNReal.ofReal (cnormSq (modeVel ι Y z.1 z.2)) ∂slab
          = ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι Y σ y)) := lintegral_prod _ hYa
        _ = ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι
            (fun σ y => fderiv ℝ (W σ) y (v σ y)) σ y)) := hYmodes ι
        _ = _ := (lintegral_prod _ hFa).symm
    have hFS : ∫⁻ z, ENNReal.ofReal (cnormSq (modeVel ι (fun σ y => fderiv ℝ (W σ) y (v σ y)) z.1 z.2)) ∂slab
        ≤ ∫⁻ z, ENNReal.ofReal ((∑ α ∈ h.harmonics, gradAmp (gradField W) α z.1 z.2
          * velAmp v (ι - α) z.1 z.2) ^ 2) ∂slab := by
      refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
      have hs := Internal.WeakPieceMuHarmonics.stretch_mode_le m P h w W HW hm hW hWp v hvc ι z.1 z.2
      have e2 : cnormSq (modeVel ι (fun σ y => fderiv ℝ (W σ) y (v σ y)) z.1 z.2)
          = velAmp (fun σ y => fderiv ℝ (W σ) y (v σ y)) ι z.1 z.2 ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      rw [e2]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    have e1 : ∀ z : ℝ × Space, ENNReal.ofReal (reflDensity m v Y β ι z)
        = ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) / (2 * (m.muP β).eta))
            * ENNReal.ofReal (cnormSq (modeVel ι Y z.1 z.2))
          + ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
            * ((1 / 2) * (m.muP β).eta * (m.muP β).wt z.2 ^ 2 * velAmp v ι z.1 z.2 ^ 2)) := fun z =>
      ofReal_mul_div_add_eq _ _ _ _ hd0 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hη2 (hb0 z)
    have e2 : ∀ z : ℝ × Space, ENNReal.ofReal (pressDensity m h W v β ι z)
        = ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) / (2 * (m.muP β).eta))
            * ENNReal.ofReal ((∑ α ∈ h.harmonics, gradAmp (gradField W) α z.1 z.2 * velAmp v (ι - α) z.1 z.2) ^ 2)
          + ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
            * ((1 / 2) * (m.muP β).eta * (m.muP β).wt z.2 ^ 2 * velAmp v ι z.1 z.2 ^ 2)) := fun z =>
      ofReal_mul_div_add_eq _ _ _ _ hd0 (sq_nonneg _) hη2 (hb0 z)
    -- The chain for `hterm`: `hpt`, the split of `reflDensity` into two integrals, `hYF` and `hFS`
    -- for the first one, and `pressDensity` put back together.
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (reflDensity m v Y β ι z) ∂slab := lintegral_mono hpt
      _ = _ := lintegral_congr fun z => e1 z
      _ = ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) / (2 * (m.muP β).eta))
            * (∫⁻ z, ENNReal.ofReal (cnormSq (modeVel ι Y z.1 z.2)) ∂slab)
          + ∫⁻ z, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
            * ((1 / 2) * (m.muP β).eta * (m.muP β).wt z.2 ^ 2 * velAmp v ι z.1 z.2 ^ 2)) ∂slab := by
          rw [lintegral_add_left' (hYa.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) / (2 * (m.muP β).eta))
            * (∫⁻ z, ENNReal.ofReal ((∑ α ∈ h.harmonics, gradAmp (gradField W) α z.1 z.2
              * velAmp v (ι - α) z.1 z.2) ^ 2) ∂slab)
          + ∫⁻ z, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
            * ((1 / 2) * (m.muP β).eta * (m.muP β).wt z.2 ^ 2 * velAmp v ι z.1 z.2 ^ 2)) ∂slab := by
          rw [hYF]
          gcongr
      _ = _ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' (hSa.const_mul _)]
          exact lintegral_congr fun z => (e2 z).symm
  -- Sum over the modes: `hterm` with the summability `hsY` and `hsQ` gives the bound for
  -- `muPairing` through `e`.
  have hsQ : Summable (fun ι => (∫⁻ z, ENNReal.ofReal (pressDensity m h W v β ι z) ∂slab).toReal) :=
    ENNReal.summable_toReal hPr.ne
  rw [ENNReal.tsum_toReal_eq hQt, e]
  have hle := hsY.neg.tsum_le_tsum hterm hsQ
  rw [tsum_neg] at hle
  linarith

end Internal.WeakPieceMuReflect

end Coercive

end Breakdown
