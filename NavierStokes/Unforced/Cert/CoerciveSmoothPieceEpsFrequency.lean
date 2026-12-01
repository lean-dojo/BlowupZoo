/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsSeries
public import NavierStokes.Unforced.Cert.CoerciveFrequencySeminormAngular
import PDE.Analysis.Scalar.Inequalities

/-!
# The series of time frequencies and of angular orders of the curl modes have finite integrals

The positive term of the curl estimate of a piece is `wt |f_ι| |ω_ι|²`, with the frame frequency
`f_ι = 2π ι₁/P + a ι₂` and `ω = curl v`.
`Breakdown.Coercive.Internal.SmoothPieceEpsFrequency.time_series_finite` and `angular_series_finite`
show, for a smooth perturbation `v`, that `Σ_ι ι₁² |ω_ι|²` and `Σ_ι wt |ι₂| |ω_ι|²` have finite
integrals over a period. The second needs a continuous weight with `0 ≤ wt ≤ B` and `|y| wt ≤ B`,
and both assume node propositions that other modules prove.
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEps` uses them.

## Motivation

The positive term of the curl estimate of a piece is `wt |f_ι| |ω_ι|²` with the frame
frequency `f_ι = 2π ι₁/P + a ι₂` and `ω = curl v`. Is its sum over the modes integrable over a
period? This module proves that the series with the factors `ι₁²` and `wt |ι₂|` have finite
integrals, for a smooth perturbation. It serves the coercive theorems (chains coercive and
cell; question `unforced`).

## The idea

Time: integration by parts in the time shift over one period shows that the mode `ι` of
`∇(∂σv)` is `2π i ι₁` times the mode of `∇v`. So `ι₁² |ω_ι|²` is `(2π)⁻²` times the squared
amplitude of a mode of `curl ∂σv`, and the sum over the modes is finite by the identity of
Parseval, because the derivatives of `∂σv` are square integrable over a period. Angle: for a
perturbation, the derivative of the mode `G_ι` of the gradient in the direction
`e_φ(y) = (-y₂, y₁, 0)` is `i ι₂ G_ι` plus a term of size at most `2 |G_ι|`. This gives
`ι₂² |G_ι|² ≤ 8 |G_ι|² + 2 |y|² |H_ι|²` almost everywhere, with the mode `H_ι` of the second
derivative, and then `|ι₂| |G_ι|² ≤ 3 |G_ι|² + |y| (|G_ι|² + |H_ι|²)`. A weight with `wt ≤ B`
and `|y| wt ≤ B` absorbs the factor `|y|`, and the sums of `|G_ι|²` and `|H_ι|²` have finite
integrals.

## Main results

* **all** `Breakdown.Coercive.Internal.SmoothPieceEpsFrequency.time_series_finite`: under
  `ModeSquareSumHolds`, `ModeDerivativeHolds` and `SmoothPerturbationIsPerturbationHolds`, for
  a smooth perturbation `v`, the integral over a period of `Σ_ι ι₁² |ω_ι|²` is finite.
* **all** `Breakdown.Coercive.Internal.SmoothPieceEpsFrequency.angular_series_finite`: under
  the same propositions and `ModeRotationHolds`, for a continuous weight `wt ≥ 0` with
  `wt ≤ B` and `|y| wt ≤ B`, the integral over a period of `Σ_ι wt |ι₂| |ω_ι|²` is finite.
* **all** `Breakdown.Coercive.Internal.SmoothPieceEpsFrequency.angular_grad_mode_bound`: for
  every perturbation `(v, G, H, g)`, under `ModeDerivativeHolds` and `ModeRotationHolds`,
  `ι₂² |G_ι|² ≤ 8 |G_ι|² + 2 |y|² |H_ι|²` almost everywhere.
* **all** `Breakdown.Coercive.Internal.SmoothPieceEpsFrequency.modeGrad_time`: for a smooth
  perturbation, the mode `ι` of `∇(∂σv)` is `2π i ι₁` times the mode `ι` of `∇v`.
* **general lemma** `Breakdown.joint_time` (in `NavierStokes.Unforced.Space.Calculus`),
  `Breakdown.Coercive.Internal.SmoothPieceEpsFrequency.hasDerivAt_gradField_time`: for `v` smooth in
  `(σ, y)`, `∂σv` is smooth and the time derivative of `∇v` is `∇(∂σv)`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceEpsFrequency.angular_pointwise_general`,
  `PDE.Analysis.abs_mul_le_of_sq_mul_le` (in `PDE.Analysis.Scalar.Inequalities`),
  `Breakdown.Coercive.Internal.SmoothPieceEpsFrequency.contracted_le`: the algebra of the angular
  bound: from `M e_φ = i k w + B` with `|B| ≤ 2 |w|` to `k² |w|² ≤ 8 |w|² + 2 |y|² |M|²`, and from
  there to `|k| a ≤ 3 a + r (a + b)`.

and 11 further lemmas on derivatives, continuity and sums over the modes.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsSeries` and
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormAngular`.
`Breakdown.Coercive.pieceEpsEstimateSmoothHolds_of` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps` use the two finiteness theorems.
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCoreModes` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsModeIdentity` use the lemmas on the time
derivative.

The module uses the shared lemmas `Breakdown.modeAverage_tau_ibp` of
`NavierStokes.Unforced.Cert.CoerciveStatementLemmas`.

## What stays open

The finiteness theorems are conditional on the propositions named above, which other modules
of the folder prove. No bound of the two integrals by norms of `v` is stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothPieceEpsFrequency

theorem gradField_eq_of_smooth {U : ℝ × Space → Space} (hU : ContDiff ℝ 1 U) (t : ℝ) (x : Space) :
    gradField (fun s y => U (s, y)) t x = (fderiv ℝ U (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Space) := by
  have hd : Differentiable ℝ U := hU.differentiable (by simp)
  exact ((hd (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv

theorem continuous_gradField_of_smooth {U : ℝ × Space → Space} (hU : ContDiff ℝ 1 U) :
    Continuous (fun z : ℝ × Space => gradField (fun s y => U (s, y)) z.1 z.2) := by
  have e : (fun z : ℝ × Space => gradField (fun s y => U (s, y)) z.1 z.2) =
      fun z => (fderiv ℝ U z).comp (ContinuousLinearMap.inr ℝ ℝ Space) := by
    funext z
    exact gradField_eq_of_smooth hU z.1 z.2
  rw [e]
  exact (hU.continuous_fderiv (by simp)).clm_comp continuous_const

theorem deriv_time_eq {U : ℝ × Space → Space} (hU : ContDiff ℝ 1 U) (t : ℝ) (x : Space) :
    deriv (fun s => U (s, x)) t = fderiv ℝ U (t, x) ((1 : ℝ), (0 : Space)) := by
  have hd : Differentiable ℝ U := hU.differentiable (by simp)
  have hc : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Space)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hd (t, x)).hasFDerivAt.comp_hasDerivAt t hc).deriv

theorem hasDerivAt_gradField_time {v : ℝ → Space → Space}
    (hv : ContDiff ℝ ∞ (fun z : ℝ × Space => v z.1 z.2)) (s : ℝ) (x u : Space) :
    HasDerivAt (fun t => gradField v t x u)
      (gradField (fun t y => deriv (fun r => v r y) t) s x u) s := by
  set V : ℝ × Space → Space := fun z => v z.1 z.2 with hVdef
  have hV1 : ContDiff ℝ 1 V := hv.of_le (by simp)
  have hD : ContDiff ℝ ∞ (fderiv ℝ V) := hv.fderiv_right (m := ∞) (by simp)
  have hDd : Differentiable ℝ (fderiv ℝ V) := hD.differentiable (by simp)
  have hsymm := (hv.contDiffAt (x := (s, x))).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have e1 : ∀ t, gradField v t x u = fderiv ℝ V (t, x) ((0 : ℝ), u) := by
    intro t
    have := gradField_eq_of_smooth hV1 t x
    have h2 : gradField v t x = gradField (fun s y => V (s, y)) t x := rfl
    rw [h2, this]
    rfl
  set U : ℝ × Space → Space := fun z => deriv (fun r => v r z.2) z.1 with hUdef
  have hU : ContDiff ℝ ∞ U := joint_time hv
  have hUe : ∀ z, U z = fderiv ℝ V z ((1 : ℝ), (0 : Space)) := fun z => deriv_time_eq hV1 z.1 z.2
  have e2 : gradField (fun t y => deriv (fun r => v r y) t) s x u = fderiv ℝ U (s, x) ((0 : ℝ), u) := by
    have := gradField_eq_of_smooth (hU.of_le (by simp)) s x
    have h2 : gradField (fun t y => deriv (fun r => v r y) t) s x = gradField (fun s y => U (s, y)) s x := rfl
    rw [h2, this]
    rfl
  have hUf : HasFDerivAt U ((ContinuousLinearMap.apply ℝ Space ((1 : ℝ), (0 : Space))).comp
      (fderiv ℝ (fderiv ℝ V) (s, x))) (s, x) := by
    have h := (ContinuousLinearMap.apply ℝ Space ((1 : ℝ), (0 : Space))).hasFDerivAt.comp (s, x)
      (hDd (s, x)).hasFDerivAt
    have hfun : U = (ContinuousLinearMap.apply ℝ Space ((1 : ℝ), (0 : Space))) ∘ fderiv ℝ V := by
      funext z; exact hUe z
    rw [hfun]
    exact h
  rw [e2, hUf.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.apply_apply]
  rw [← hsymm]
  have hc : HasDerivAt (fun t : ℝ => (t, x)) ((1 : ℝ), (0 : Space)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  have h3 := (ContinuousLinearMap.apply ℝ Space ((0 : ℝ), u)).hasFDerivAt.comp_hasDerivAt s
    ((hDd (s, x)).hasFDerivAt.comp_hasDerivAt s hc)
  simp only [ContinuousLinearMap.apply_apply] at h3
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
  exact e1 t


theorem iter_tsum_eq {f : ℤ × ℤ → ℝ → Space → ℝ}
    (hfm : ∀ ι, AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (f ι z.1 z.2)) volume) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (f ι σ y)) =
      ∑' ι, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (f ι σ y) := by
  rw [← Internal.SmoothPieceEps.slab_tsum_eq hfm]
  exact (lintegral_prod _ (PieceAbsorb.aem_slab (AEMeasurable.tsum hfm))).symm

theorem hasDerivAt_rot_coord {f : ℝ → Space} {f' : Space} {τ : ℝ} (φ : ℝ) (i : Fin 3)
    (hf : HasDerivAt f f' τ) : HasDerivAt (fun t => axialRot φ (f t) i) (axialRot φ f' i) τ := by
  have h := ((EuclideanSpace.proj i).comp
    (LinearMap.toContinuousLinearMap (RotationInternal.axialRotLinear φ))).hasFDerivAt.comp_hasDerivAt τ hf
  exact h

theorem continuous_rot_family {K : ℝ → Space → (Space →L[ℝ] Space)} (hK : Continuous (fun z : ℝ × Space => K z.1 z.2))
    (σ : ℝ) (y : Space) (ij : Fin 3 × Fin 3) :
    Continuous (fun p : ℝ × ℝ =>
      axialRot (-p.2) (K (σ + p.1) (axialRot p.2 y) (axialRot p.2 (unitVector ij.2))) ij.1) := by
  have h1 : Continuous (fun p : ℝ × ℝ => K (σ + p.1) (axialRot p.2 y)) :=
    hK.comp ((continuous_const.add continuous_fst).prodMk
      (continuous_axialRot_of continuous_snd continuous_const))
  have h2 := h1.clm_apply (continuous_axialRot_of continuous_snd
    (continuous_const : Continuous fun _ : ℝ × ℝ => unitVector ij.2))
  exact GainInternal.continuous_coord (continuous_axialRot_of continuous_snd.neg h2) ij.1

/-- For a smooth perturbation, the mode `ι` of `∇(∂σv)` is `2π i ι₁` times the mode `ι` of `∇v`. -/
theorem modeGrad_time {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ) (σ : ℝ)
    (y : Space) (ij : Fin 3 × Fin 3) :
    modeGrad ι (gradField (fun t x => deriv (fun r => v r x) t)) σ y ij =
      (((2 * Real.pi * ι.1 : ℝ) : ℂ) * Complex.I) * modeGrad ι (gradField v) σ y ij := by
  have hV1 : ContDiff ℝ 1 (fun z : ℝ × Space => v z.1 z.2) := hv.smooth.of_le (by simp)
  have hU1 : ContDiff ℝ 1 (fun z : ℝ × Space => deriv (fun s => v s z.2) z.1) :=
    (joint_time hv.smooth).of_le (by simp)
  have cG : Continuous (fun z : ℝ × Space => gradField v z.1 z.2) := continuous_gradField_of_smooth hV1
  have cGt : Continuous (fun z : ℝ × Space => gradField (fun t x => deriv (fun r => v r x) t) z.1 z.2) :=
    continuous_gradField_of_smooth hU1
  have hF := continuous_rot_family cG σ y ij
  have hF' := continuous_rot_family cGt σ y ij
  have hd : ∀ τ φ : ℝ, HasDerivAt
      (fun t => axialRot (-φ) (gradField v (σ + t) (axialRot φ y) (axialRot φ (unitVector ij.2))) ij.1)
      (axialRot (-φ) (gradField (fun t x => deriv (fun r => v r x) t) (σ + τ) (axialRot φ y)
        (axialRot φ (unitVector ij.2))) ij.1) τ := by
    intro τ φ
    have h0 := hasDerivAt_gradField_time hv.smooth (σ + τ) (axialRot φ y) (axialRot φ (unitVector ij.2))
    have h1 := h0.scomp τ ((hasDerivAt_id' τ).const_add σ)
    rw [one_smul] at h1
    exact hasDerivAt_rot_coord (-φ) ij.1 h1
  have hp : ∀ φ : ℝ,
      axialRot (-φ) (gradField v (σ + 1) (axialRot φ y) (axialRot φ (unitVector ij.2))) ij.1 =
        axialRot (-φ) (gradField v (σ + 0) (axialRot φ y) (axialRot φ (unitVector ij.2))) ij.1 := by
    intro φ
    have e : v (σ + 1) = v (σ + 0) := by
      funext x
      rw [add_zero, hv.periodic σ x]
    simp only [gradField, e]
  exact modeAverage_tau_ibp (β := Fin 3 × Fin 3) ι
    (fun τ φ (ab : Fin 3 × Fin 3) =>
      axialRot (-φ) (gradField v (σ + τ) (axialRot φ y) (axialRot φ (unitVector ab.2))) ab.1)
    (fun τ φ (ab : Fin 3 × Fin 3) => axialRot (-φ) (gradField (fun t x => deriv (fun r => v r x) t) (σ + τ)
      (axialRot φ y) (axialRot φ (unitVector ab.2))) ab.1) ij hF hF' hd hp

/-- If `ModeSquareSumHolds`, `ModeDerivativeHolds` and `SmoothPerturbationIsPerturbationHolds` hold,
the integral over a period of `Σ_ι ι₁² |ω_ι|²` is finite. Here `v` is a smooth perturbation, `|ω_ι|`
is `vortAmp (gradField v) ι σ y`, the amplitude of the mode `ι` of `curl v`, and `ι₁ = ι.1`. -/
theorem time_series_finite (hPars : ModeSquareSumHolds) (_hDer : ModeDerivativeHolds)
    (_hSP : SmoothPerturbationIsPerturbationHolds) (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ,
      ENNReal.ofReal ((ι.1 : ℝ) ^ 2 * vortAmp (gradField v) ι σ y ^ 2)) < ⊤ := by
  set Gt : ℝ → Space → (Space →L[ℝ] Space) := gradField (fun t x => deriv (fun r => v r x) t) with hGt
  have hV1 : ContDiff ℝ 1 (fun z : ℝ × Space => v z.1 z.2) := hv.smooth.of_le (by simp)
  have hU1 : ContDiff ℝ 1 (fun z : ℝ × Space => deriv (fun s => v s z.2) z.1) :=
    (joint_time hv.smooth).of_le (by simp)
  have cG : Continuous (fun z : ℝ × Space => gradField v z.1 z.2) := continuous_gradField_of_smooth hV1
  have cGt : Continuous (fun z : ℝ × Space => Gt z.1 z.2) := continuous_gradField_of_smooth hU1
  have hGtp : IsTimePeriodic Gt := by
    intro σ y
    have e : (fun x => deriv (fun r => v r x) (σ + 1)) = fun x => deriv (fun r => v r x) σ := by
      funext x
      rw [← deriv_comp_add_const (fun r => v r x) 1 σ]
      congr 1
      funext r
      exact hv.periodic r x
    simp only [hGt, gradField, e]
  have hfin : periodLIntegral (fun σ y => matSq (Gt σ y)) < ⊤ := by
    have h1 := hv.time_derivatives_finite 1 le_rfl
    simp only [norm_iteratedFDeriv_one] at h1
    have hle : periodLIntegral (fun σ y => matSq (Gt σ y)) ≤
        ENNReal.ofReal 3 * periodLIntegral (fun σ y => ‖fderiv ℝ (fun x => deriv (fun s => v s x) σ) y‖ ^ 2) := by
      unfold periodLIntegral
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun σ => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (matNorm_le _)
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1)
  have hpar := hPars.2.1 Gt cGt.aestronglyMeasurable hGtp hfin
  have hg : ∑' ι, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeGrad ι Gt σ y)) < ⊤ := by
    rw [← hpar]; exact hfin
  have hm : ∀ ι, AEMeasurable (fun z : ℝ × Space =>
      ENNReal.ofReal ((ι.1 : ℝ) ^ 2 * vortAmp (gradField v) ι z.1 z.2 ^ 2)) volume := fun ι =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((aem_vortAmp cG.aestronglyMeasurable ι).pow_const 2).const_mul _)
  rw [iter_tsum_eq hm]
  refine Internal.SmoothPieceEps.series_finite_of_le (c := ENNReal.ofReal (243 / (4 * Real.pi ^ 2)))
    ENNReal.ofReal_ne_top (g := fun ι σ y => cnormSq (modeGrad ι Gt σ y)) (fun ι σ y => ?_) hg
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : modeGrad ι Gt σ y = fun ij => (((2 * Real.pi * ι.1 : ℝ) : ℂ) * Complex.I) *
      modeGrad ι (gradField v) σ y ij := funext fun ij => modeGrad_time hv ι σ y ij
  rw [e1, cnormSq_const_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    vortAmp, Real.sq_sqrt (cnorm_nonneg _)]
  have hc := Internal.PieceAbsorb.cnormSq_curlOfGrad_le (modeGrad ι (gradField v) σ y)
  have hpi : 0 < Real.pi := Real.pi_pos
  have e2 : 243 / (4 * Real.pi ^ 2) * ((2 * Real.pi * ι.1) ^ 2 * cnormSq (modeGrad ι (gradField v) σ y)) =
      (ι.1 : ℝ) ^ 2 * (243 * cnormSq (modeGrad ι (gradField v) σ y)) := by
    field_simp
    ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

open GainInternal in
theorem contracted_le {β : Type*} [Fintype β] (M : β → Fin 3 → ℂ) (y : Space) :
    cnormSq (fun b => ∑ j, M b j * (azimuthalField y j : ℂ)) ≤ ‖y‖ ^ 2 * ∑ b, ∑ j, ‖M b j‖ ^ 2 := by
  have hrow : ∀ b, ‖∑ j, M b j * (azimuthalField y j : ℂ)‖ ^ 2 ≤ (∑ j, ‖M b j‖ ^ 2) * cylRadius y ^ 2 := by
    intro b
    have h1 : ‖∑ j, M b j * (azimuthalField y j : ℂ)‖ ≤ ∑ j, ‖M b j‖ * |azimuthalField y j| := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖M b j‖) (fun j => |azimuthalField y j|)
    simp only [sq_abs] at h2
    rw [azimuthalField_sq y] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hS : 0 ≤ ∑ b, ∑ j, ‖M b j‖ ^ 2 := by positivity
  calc cnormSq (fun b => ∑ j, M b j * (azimuthalField y j : ℂ))
      ≤ ∑ b, (∑ j, ‖M b j‖ ^ 2) * cylRadius y ^ 2 := Finset.sum_le_sum fun b _ => hrow b
    _ = cylRadius y ^ 2 * ∑ b, ∑ j, ‖M b j‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ ‖y‖ ^ 2 * ∑ b, ∑ j, ‖M b j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (FrequencySeminorm.Internal.cylRadius_sq_le_norm_sq y) hS

open GainInternal in
theorem angular_pointwise_general {β : Type*} [Fintype β] (w : β → ℂ) (M : β → Fin 3 → ℂ) (Bw : β → ℂ)
    (y : Space) (k : ℝ) (hB : cnormSq Bw ≤ (2 : ℝ) ^ 2 * cnormSq w)
    (hid : ∀ b, ∑ j, M b j * (azimuthalField y j : ℂ) = (k : ℂ) * Complex.I * w b + Bw b) :
    k ^ 2 * cnormSq w ≤ 8 * cnormSq w + 2 * ‖y‖ ^ 2 * ∑ b, ∑ j, ‖M b j‖ ^ 2 := by
  set u : β → ℂ := fun b => ∑ j, M b j * (azimuthalField y j : ℂ) with hu
  have hkw : (fun b => (k : ℂ) * Complex.I * w b) = u + -Bw := by
    funext b
    simp only [Pi.add_apply, Pi.neg_apply, hu, hid b]
    ring
  have hsq : cnormSq (fun b => (k : ℂ) * Complex.I * w b) = k ^ 2 * cnormSq w := by
    simp only [cnormSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 := cnormSq_add_le u (-Bw)
  rw [← hkw, hsq, FrequencySeminorm.Internal.cnormSq_neg'] at h1
  have h2 := contracted_le M y
  rw [← hu] at h2
  nlinarith

open GainInternal in
/-- If `ModeDerivativeHolds` and `ModeRotationHolds` hold, every perturbation `(v, G, H, g)`
satisfies `ι₂² |G_ι|² ≤ 8 |G_ι|² + 2 |y|² |H_ι|²` almost everywhere. Here `G_ι = modeGrad ι G` and
`H_ι = modeSecondDeriv ι H` are the modes `ι` of `G` and `H`, with the squared norm `cnormSq`, and
`ι₂ = ι.2`. -/
theorem angular_grad_mode_bound (hD : ModeDerivativeHolds) (hR : ModeRotationHolds) {Γ : Set Symmetry} {P : ℝ}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hv : IsPerturbation Γ P v G H g) (ι : ℤ × ℤ) :
    ∀ᵐ z : ℝ × Space, ((ι.2 : ℝ)) ^ 2 * cnormSq (modeGrad ι G z.1 z.2) ≤
      8 * cnormSq (modeGrad ι G z.1 z.2) + 2 * ‖z.2‖ ^ 2 * cnormSq (modeSecondDeriv ι H z.1 z.2) := by
  have hRot := axialRotationHolds_proof
  obtain ⟨-, hD2, -⟩ := hD Γ P v G H g hv ι
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hsdef
  have hs0 : ∀ n, s n ≠ 0 := fun n => by positivity
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hR2 := Measure.ae_ae_of_ae_prod (ae_all_iff.2 (fun n => (hR Γ P v G H g hv ι (s n)).2))
  have hslice : ∀ᵐ σ, ∀ᵐ y, ((ι.2 : ℝ)) ^ 2 * cnormSq (modeGrad ι G σ y) ≤
      8 * cnormSq (modeGrad ι G σ y) + 2 * ‖y‖ ^ 2 * cnormSq (modeSecondDeriv ι H σ y) := by
    filter_upwards [hD2, hR2] with σ h2 h4
    have hc2 := fun l => weak_components (fun y i => modeGrad ι G σ y (i, l))
      (fun y ij => modeSecondDeriv ι H σ y (ij.1, ij.2, l)) (h2 l).1 (h2 l).2
    have hid2 := angular_identity hRot (β := Fin 3 × Fin 3) (fun y => modeGrad ι G σ y)
      (fun y b j => modeSecondDeriv ι H σ y (b.1, j, b.2)) (ι.2 : ℝ)
      (fun ψ b c => ((axialRot ψ (unitVector c.1) b.1 : ℝ) : ℂ) * ((axialRot (-ψ) (unitVector b.2) c.2 : ℝ) : ℂ))
      (fun b c => ((azimuthalField (unitVector c.1) b.1 : ℝ) : ℂ) * (if b.2 = c.2 then 1 else 0)
        + (if b.1 = c.1 then 1 else 0) * ((-azimuthalField (unitVector b.2) c.2 : ℝ) : ℂ))
      (fun b => (hc2 b.2).1 b.1) (fun b j => (hc2 b.2).2.1 b.1 j)
      (fun φ hφ b j => (hc2 b.2).2.2 φ hφ b.1 j)
      (fun b c => by
        have e2 : axialRot (-0) (unitVector b.2) c.2 = if b.2 = c.2 then 1 else 0 := by
          rw [neg_zero, unit_apply hRot]; exact if_congr eq_comm rfl rfl
        rw [unit_apply hRot, e2]
        obtain ⟨b1, b2⟩ := b
        obtain ⟨c1, c2⟩ := c
        by_cases h1 : b1 = c1 <;> by_cases h2 : b2 = c2 <;> simp [h1, h2, Prod.ext_iff])
      (fun b c => by
        have d1 := (hasDerivAt_axialRot (unitVector c.1) b.1).ofReal_comp
        have d2 := (hasDerivAt_axialRot_neg (unitVector b.2) c.2).ofReal_comp
        have e1 : ((axialRot 0 (unitVector c.1) b.1 : ℝ) : ℂ) = if b.1 = c.1 then 1 else 0 := by
          rw [unit_apply hRot]; split_ifs <;> simp
        have e2 : ((axialRot (-0) (unitVector b.2) c.2 : ℝ) : ℂ) = if b.2 = c.2 then 1 else 0 := by
          rw [neg_zero, unit_apply hRot, if_congr eq_comm rfl rfl]; split_ifs <;> simp
        have := d1.mul d2
        rw [e1, e2] at this
        exact this)
      s hs0 hs
      (fun n => by
        filter_upwards [h4] with y hy b
        have := congrFun (hy n) b
        rw [this]
        simp only [rotCMat, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        ring)
    filter_upwards [hid2] with y hy2
    have := angular_pointwise_general (β := Fin 3 × Fin 3) (modeGrad ι G σ y)
      (fun b j => modeSecondDeriv ι H σ y (b.1, j, b.2)) _ y (ι.2 : ℝ) (grad_bound _) hy2
    refine this.trans (le_of_eq ?_)
    congr 2
    simp only [cnormSq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_comm
  refine ae_of_ae_ae ?_ hslice
  have hcn : ∀ {β : Type} [Fintype β], Continuous (cnormSq : (β → ℂ) → ℝ) := by
    intro β _
    unfold cnormSq
    fun_prop
  have mG := hcn.comp_aestronglyMeasurable (modeGrad_aesm hRot ι G hv.measurable_gradient)
  have mH := hcn.comp_aestronglyMeasurable (modeSecondDeriv_aesm hRot ι H hv.measurable_secondDeriv)
  have hy : AEStronglyMeasurable (fun z : ℝ × Space => 2 * ‖z.2‖ ^ 2) volume :=
    (continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2)).aestronglyMeasurable
  exact AEStronglyMeasurable.nullMeasurableSet_le (aestronglyMeasurable_const.mul mG)
    ((aestronglyMeasurable_const.mul mG).add (hy.mul mH))

theorem slab_mono_ae {f g : ℝ → Space → ℝ≥0∞} (h : ∀ᵐ z : ℝ × Space, f z.1 z.2 ≤ g z.1 z.2) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, f σ y) ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, g σ y := by
  have h2 : ∀ᵐ σ, ∀ᵐ y, f σ y ≤ g σ y := Measure.ae_ae_of_ae_prod h
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae h2] with σ hσ
  exact lintegral_mono_ae hσ

open GainInternal in
/-- If four propositions hold, the integral over a period of `Σ_ι wt |ι₂| |ω_ι|²` is finite, for a
smooth perturbation `v` and a weight `wt`. The propositions are `ModeSquareSumHolds`,
`ModeDerivativeHolds`, `ModeRotationHolds` and `SmoothPerturbationIsPerturbationHolds`, and `wt ≥ 0`
is continuous with `wt` and `|y| wt` bounded. Here `|ω_ι|` is `vortAmp (gradField v) ι σ y`, the
amplitude of the mode `ι` of `curl v`, and `ι₂ = ι.2`. -/
theorem angular_series_finite (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds)
    (hRotM : ModeRotationHolds) (hSP : SmoothPerturbationIsPerturbationHolds) (P : ℝ) (v : ℝ → Space → Space)
    (hv : IsSmoothPerturbation P v) (wt : Space → ℝ) (hwt0 : ∀ y, 0 ≤ wt y) (hwtc : Continuous wt)
    (hwd : ∃ B, ∀ y, ‖y‖ * wt y ≤ B) (hwb : ∃ B, ∀ y, wt y ≤ B) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ,
      ENNReal.ofReal (wt y * |(ι.2 : ℝ)| * vortAmp (gradField v) ι σ y ^ 2)) < ⊤ := by
  have hRot := axialRotationHolds_proof
  have hp := hSP P v hv
  have hG := hp.measurable_gradient
  have hH := hp.measurable_secondDeriv
  obtain ⟨Bd, hBd⟩ := hwd
  obtain ⟨Bw, hBw⟩ := hwb
  have hBw0 : 0 ≤ Bw := (hwt0 0).trans (hBw 0)
  have hBd0 : 0 ≤ Bd := by simpa using hBd 0
  have hcn : ∀ {β : Type} [Fintype β], Continuous (cnormSq : (β → ℂ) → ℝ) := by
    intro β _
    unfold cnormSq
    fun_prop
  set c : ℝ := 243 * (3 * Bw + Bd) with hc
  have mA : ∀ ι, AEMeasurable (fun z : ℝ × Space =>
      ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) z.1 z.2))) volume := fun ι =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hcn.comp_aestronglyMeasurable (modeGrad_aesm hRot ι _ hG)).aemeasurable
  have mB : ∀ ι, AEMeasurable (fun z : ℝ × Space =>
      ENNReal.ofReal (cnormSq (modeSecondDeriv ι (secondDerivField v) z.1 z.2))) volume := fun ι =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hcn.comp_aestronglyMeasurable (modeSecondDeriv_aesm hRot ι _ hH)).aemeasurable
  have hm : ∀ ι, AEMeasurable (fun z : ℝ × Space =>
      ENNReal.ofReal (wt z.2 * |(ι.2 : ℝ)| * vortAmp (gradField v) ι z.1 z.2 ^ 2)) volume := fun ι =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((hwtc.comp continuous_snd).aemeasurable).mul_const _).mul
        ((aem_vortAmp hG ι).pow_const 2))
  have hpt : ∀ ι, ∀ᵐ z : ℝ × Space,
      ENNReal.ofReal (wt z.2 * |(ι.2 : ℝ)| * vortAmp (gradField v) ι z.1 z.2 ^ 2) ≤
        ENNReal.ofReal c * ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) z.1 z.2)
          + cnormSq (modeSecondDeriv ι (secondDerivField v) z.1 z.2)) := by
    intro ι
    filter_upwards [angular_grad_mode_bound hDer hRotM hp ι] with z hz
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set a := cnormSq (modeGrad ι (gradField v) z.1 z.2) with ha
    set b := cnormSq (modeSecondDeriv ι (secondDerivField v) z.1 z.2) with hb
    have ha0 : 0 ≤ a := cnorm_nonneg _
    have hb0 : 0 ≤ b := cnorm_nonneg _
    have hV : vortAmp (gradField v) ι z.1 z.2 ^ 2 ≤ 243 * a := by
      rw [vortAmp, Real.sq_sqrt (cnorm_nonneg _)]
      exact Internal.PieceAbsorb.cnormSq_curlOfGrad_le _
    have hk := abs_mul_le_of_sq_mul_le (ι.2 : ℝ) a b ‖z.2‖ ha0 hb0 (norm_nonneg _) hz
    have hw0 := hwt0 z.2
    have hw1 := hBw z.2
    have hw2 := hBd z.2
    calc wt z.2 * |(ι.2 : ℝ)| * vortAmp (gradField v) ι z.1 z.2 ^ 2
        ≤ wt z.2 * |(ι.2 : ℝ)| * (243 * a) :=
          mul_le_mul_of_nonneg_left hV (mul_nonneg hw0 (abs_nonneg _))
      _ = 243 * (wt z.2 * (|(ι.2 : ℝ)| * a)) := by ring
      _ ≤ 243 * (wt z.2 * (3 * a + ‖z.2‖ * (a + b))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hw0) (by norm_num)
      _ = 243 * (3 * wt z.2 * a + (‖z.2‖ * wt z.2) * (a + b)) := by ring
      _ ≤ 243 * (3 * Bw * a + Bd * (a + b)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have e1 : 3 * wt z.2 * a ≤ 3 * Bw * a := by nlinarith
          have e2 : (‖z.2‖ * wt z.2) * (a + b) ≤ Bd * (a + b) :=
            mul_le_mul_of_nonneg_right hw2 (add_nonneg ha0 hb0)
          linarith
      _ ≤ c * (a + b) := by
          rw [hc]
          nlinarith [mul_nonneg hBw0 hb0]
  have hGpar := hPars.2.1 (gradField v) hG hp.periodic_gradient hp.gradient_finite
  have hHfin : periodLIntegral (fun σ y => secondDerivSq (secondDerivField v σ y)) < ⊤ :=
    lt_of_le_of_lt (perturbationSecondDerivBoundHolds_proof ∅ P v _ _ _ hp) hp.sumSecondPartials_finite
  have hHpar := hPars.2.2.1 (secondDerivField v) hH hp.periodic_secondDeriv hHfin
  have fA : ∑' ι, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
      ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) σ y)) < ⊤ := by
    rw [← hGpar]; exact hp.gradient_finite
  have fB : ∑' ι, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
      ENNReal.ofReal (cnormSq (modeSecondDeriv ι (secondDerivField v) σ y)) < ⊤ := by
    rw [← hHpar]; exact hHfin
  have hsum : ∑' ι, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
      ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) σ y) + cnormSq (modeSecondDeriv ι (secondDerivField v) σ y)) < ⊤ := by
    have mAB : ∀ ι, AEMeasurable (fun z : ℝ × Space =>
        ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) z.1 z.2)
          + cnormSq (modeSecondDeriv ι (secondDerivField v) z.1 z.2))) volume := fun ι =>
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((hcn.comp_aestronglyMeasurable (modeGrad_aesm hRot ι _ hG)).aemeasurable.add
          (hcn.comp_aestronglyMeasurable (modeSecondDeriv_aesm hRot ι _ hH)).aemeasurable)
    rw [← Internal.SmoothPieceEps.slab_tsum_eq mAB]
    have e : ∀ z : ℝ × Space, ∑' ι : ℤ × ℤ, ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) z.1 z.2)
          + cnormSq (modeSecondDeriv ι (secondDerivField v) z.1 z.2)) =
        ∑' ι : ℤ × ℤ, ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) z.1 z.2))
          + ∑' ι : ℤ × ℤ, ENNReal.ofReal (cnormSq (modeSecondDeriv ι (secondDerivField v) z.1 z.2)) := by
      intro z
      rw [← tsum_add]
      refine tsum_congr fun ι => ?_
      exact ENNReal.ofReal_add (cnorm_nonneg _) (cnorm_nonneg _)
    simp_rw [e]
    rw [lintegral_add_left' (PieceAbsorb.aem_slab (AEMeasurable.tsum mA)),
      Internal.SmoothPieceEps.slab_tsum_eq (f := fun ι σ y => cnormSq (modeGrad ι (gradField v) σ y)) mA,
      Internal.SmoothPieceEps.slab_tsum_eq (f := fun ι σ y => cnormSq (modeSecondDeriv ι (secondDerivField v) σ y)) mB]
    exact ENNReal.add_lt_top.2 ⟨fA, fB⟩
  rw [iter_tsum_eq hm]
  calc ∑' ι, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
        ENNReal.ofReal (wt y * |(ι.2 : ℝ)| * vortAmp (gradField v) ι σ y ^ 2)
      ≤ ∑' ι, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal c *
          ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) σ y) + cnormSq (modeSecondDeriv ι (secondDerivField v) σ y)) :=
        tsum_le_tsum fun ι => slab_mono_ae (hpt ι)
    _ = ENNReal.ofReal c * ∑' ι, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
          ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) σ y) + cnormSq (modeSecondDeriv ι (secondDerivField v) σ y)) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [ENNReal.tsum_mul_left]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum

end Internal.SmoothPieceEpsFrequency

end Coercive

end Breakdown
