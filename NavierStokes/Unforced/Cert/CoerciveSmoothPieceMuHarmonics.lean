/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothMuWave
import PDE.Analysis.Complex.Exponential
import PDE.Analysis.Complex.Numbers

/-!
# A profile with finitely many harmonics along time shifts and rotations

A profile `W` that is the sum of the real parts of finitely many of its modes `W_β`, `β ∈ H`, has
the same kind of expansion along time shifts `τ` and rotations `R_φ`.
`Breakdown.Coercive.Internal.SmoothPieceMuHarmonics.orbit_expansion_re` proves `(R_{-φ} W(σ + τ, R_φ
y))ᵢ = Σ_{β ∈ H} Re(e^{i(2π β₁ τ + β₂ φ)} (W_β)ᵢ(σ, y))` for a continuous, time periodic `W`. The
theorem `orbit_expansion` is the version without real parts for admissible piece weights, and the
same is done for `∇W`. `NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuTransport` uses the
expansions.

## Motivation

Admissible piece weights say that the profile `W` is the sum of the real parts of finitely
many of its modes. The estimates need this expansion along the orbit of a point under time
shifts and rotations, where the modes are computed. This module proves the expansion. It
serves the coercive theorems (chains coercive and cell; question `unforced`).

## The idea

Let `H` be a finite set of harmonics with
`Wᵢ(σ, y) = Σ_{β ∈ H} Re((W_β)ᵢ(σ, y))` for all `σ`, `y`. Apply this at the point
`(σ + τ, R_φ y)` and rotate the components back. A time shift by `τ` and a rotation by `φ`
multiply the mode `β` by `e^{i(2π β₁ τ + β₂ φ)}`. So
`(R_{-φ} W(σ + τ, R_φ y))ᵢ = Σ_{β ∈ H} Re(e^{i(2π β₁ τ + β₂ φ)} (W_β)ᵢ(σ, y))`. If `H = -H`, the
sum of the real parts is the sum itself, because the mode `-β` is the conjugate of the mode
`β`. The module then repeats the expansion for `∇W`, using that a mode of `W` is
differentiable in space with the mode of `∇W` as derivative, and bounds the modes of the
product `(v·∇)W` by `Σ_{α ∈ H} |(∇W)_α| |v_{ι-α}|`.

## Main results

* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceMuHarmonics.orbit_expansion_re`: for a
  continuous, time periodic `W` that is the sum over `H` of the real parts of its modes, the
  expansion above holds at every `σ`, `y`, `τ`, `φ`.
* **all** `Breakdown.Coercive.Internal.SmoothPieceMuHarmonics.orbit_expansion`: for admissible
  piece weights with harmonic bounds `h` and a `C²`, time periodic `W`, the same with the sum
  `Σ_{β ∈ h.harmonics} e^{i(2π β₁ τ + β₂ φ)} (W_β)ᵢ` without real parts.
* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceMuHarmonics.velAmp_neg`: the amplitude
  of the mode `-β` equals the amplitude of the mode `β`.

The other public declarations of the module are the steps for `∇W` and the bound of the
modes of `(v·∇)W` described above;
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuReflect` cites the bound.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveSmoothMuWave` and uses
`Breakdown.Coercive.Internal.SmoothPieceMuDivergence.modeVel_shiftRot`,
`Breakdown.Coercive.Internal.SmoothPieceMuDivergence.modeVel_neg` and
`Breakdown.Coercive.Internal.MuSmooth.mode_product`. The expansions are used by
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuTransport`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceMuTransport` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceMuReflect`.

## What stays open

Nothing: the lemmas are proved as stated. That `W` is a finite sum of harmonics is part of
the admissibility of the weights, which is a hypothesis.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothPieceMuHarmonics

/-- The amplitude of the mode `-β` of a field `W` equals the amplitude of its mode `β`:
`velAmp W (-β) σ y = velAmp W β σ y`. -/
theorem velAmp_neg (W : ℝ → Space → Space) (β : ℤ × ℤ) (σ : ℝ) (y : Space) :
    velAmp W (-β) σ y = velAmp W β σ y := by
  unfold velAmp cnormSq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Internal.SmoothPieceMuDivergence.modeVel_neg, Complex.norm_conj]

/-- The rotated and shifted field `axialRot (-φ) (W (σ + τ) (axialRot φ y))` equals
`Σ_{β ∈ H} Re(e^{i(2π β₁ τ + β₂ φ)} W_β(σ, y))`. Here `W_β = modeVel β W`, and `W` is continuous,
time periodic and the sum over `H` of the real parts of its modes. The identity holds in each
component at every `σ`, `y`, `τ`, `φ`. -/
theorem orbit_expansion_re (H : Finset (ℤ × ℤ)) (W : ℝ → Space → Space)
    (hWc : Continuous (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (hspan : ∀ σ y i, W σ y i = ∑ β ∈ H, (modeVel β W σ y i).re)
    (σ : ℝ) (y : Space) (τ φ : ℝ) (i : Fin 3) :
    axialRot (-φ) (W (σ + τ) (axialRot φ y)) i
      = ∑ β ∈ H, (Complex.exp (((2 * Real.pi * β.1 * τ + β.2 * φ : ℝ) : ℂ) * Complex.I)
        * modeVel β W σ y i).re := by
  have hS : ∀ β : ℤ × ℤ, Complex.exp (((2 * Real.pi * β.1 * τ + β.2 * φ : ℝ) : ℂ) * Complex.I)
        * modeVel β W σ y i
      = ∑ k : Fin 3, ((axialRot (-φ) (unitVector k) i : ℝ) : ℂ) * modeVel β W (σ + τ) (axialRot φ y) k := by
    intro β
    rw [← Internal.SmoothPieceMuDivergence.modeVel_shiftRot β W hWp τ φ σ y i,
      Internal.MuSmooth.rot_modeVel_eq hWc]
  simp_rw [hS, re_sum_real_mul]
  rw [axialRot_apply (-φ) _ i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hspan (σ + τ) (axialRot φ y) k, Finset.mul_sum]

theorem orbit_expansion {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (w : Space → ℝ) (W : ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (σ : ℝ) (y : Space) (τ φ : ℝ) (i : Fin 3) :
    ((axialRot (-φ) (W (σ + τ) (axialRot φ y)) i : ℝ) : ℂ)
      = ∑ β ∈ h.harmonics, Complex.exp (((2 * Real.pi * β.1 * τ + β.2 * φ : ℝ) : ℂ) * Complex.I)
        * modeVel β W σ y i := by
  rw [orbit_expansion_re h.harmonics W hW.continuous hWp hm.harmonics_span σ y τ φ i]
  refine ofReal_sum_re_eq_sum_of_conj h.harmonics hm.harmonics_neg
    (fun β => Complex.exp (((2 * Real.pi * β.1 * τ + β.2 * φ : ℝ) : ℂ) * Complex.I) * modeVel β W σ y i)
    fun β => ?_
  rw [exp_neg_index_eq_conj_exp, Internal.SmoothPieceMuDivergence.modeVel_neg, map_mul]

section Derivative

open Filter Internal.ModeRotation ModeDerivative.Internal CurlWeight.Internal.TestModes

theorem modeVel_hasFDerivAt_local {W : ℝ → Space → Space}
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (ι : ℤ × ℤ) (σ : ℝ) (l : Fin 3) (y : Space) :
    ∃ L : Space →L[ℝ] ℂ, HasFDerivAt (fun x => modeVel ι W σ x l) L y ∧
      ∀ j, L (unitVector j) = modeGrad ι (gradField W) σ y (l, j) := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ z ∈ Set.Icc σ (σ + 1) ×ˢ Metric.closedBall (0 : Space) (‖y‖ + 1),
      ‖fderiv ℝ (W z.1) z.2‖ ≤ B :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
      (continuous_fderiv_slice hW).continuousOn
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
      exact Internal.MuSmooth.modeVel_eq_box_of hW ι σ l x
    rw [hfun]
    have hI := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := boxMeasure) (x₀ := y)
      (F := fun x p => modeTestIntegrand W ι σ l x p) (F' := fun x p => modeTestIntegrandDeriv W ι σ l x p)
      (bound := fun _ => B) (Metric.ball_mem_nhds y one_pos)
      (Filter.Eventually.of_forall fun x =>
        (Internal.MuSmooth.continuous_integrand_of hW ι σ l x).aestronglyMeasurable)
      (ModeRotation.integrable_box_of_continuous (Internal.MuSmooth.continuous_integrand_of hW ι σ l y))
      (Internal.MuSmooth.continuous_integrandDeriv_of hW ι σ l y).aestronglyMeasurable hbound
      (ModeRotation.integrable_box_of_continuous continuous_const)
      (Filter.Eventually.of_forall fun p x _ => Internal.MuSmooth.hasFDerivAt_integrand_of hW ι σ l x p)
    exact hI.const_mul _
  · intro j
    have hint := ModeRotation.integrable_box_of_continuous (Internal.MuSmooth.continuous_integrandDeriv_of hW ι σ l y)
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
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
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
      ((slice_differentiable_of hW (σ + τ)) (Rp y)).hasFDerivAt.comp y Rp.hasFDerivAt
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
    funext fun x => orbit_expansion_re H W hW.continuous hWp hspan σ x τ φ i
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
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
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
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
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
    rw [grad_orbit_expansion m P h w W hm hW hWp σ y τ φ i j, Complex.ofReal_zero, zero_add]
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

end Internal.SmoothPieceMuHarmonics

end Coercive

end Breakdown
