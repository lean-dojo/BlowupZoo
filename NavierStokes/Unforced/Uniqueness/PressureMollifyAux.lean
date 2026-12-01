/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.FundSolDecay

/-!
# Integration by parts and small facts on divergence, components and second derivatives

## Motivation

The pressure argument for uniqueness moves derivatives between a smooth function and a
compactly supported one many times (question `unforced`). This module collects the rules
and the small facts on components of vector fields that these steps use. It serves the
uniqueness step of the chain `space`, and other folders reuse it.

## The idea

For smooth `f` and smooth compactly supported `g`, the product `f g` has compact support, so
the integral of its derivative in any direction vanishes; this is integration by parts
without boundary terms. Applied twice it moves a second partial derivative. Applied to the
components of a vector field it turns `∫ ∇p·ψ` into `-∫ p div ψ`. The divergence is a fixed
linear function of the derivative, so the divergence of a smooth or compactly supported
field is smooth or compactly supported.

## Main results

* **general lemma** `Breakdown.Internal.PressureMollify.integral_mul_fderiv`: for `f` smooth and `g`
  smooth with compact support, `∫ f ∂_w g = -∫ ∂_w f g`.
* **general lemma** `Breakdown.Internal.PressureMollify.integral_mul_secondPartial`:
  `∫ f ∂ᵢ∂ⱼg = ∫ ∂ⱼ∂ᵢf g` for such `f` and `g`.
* **general lemma** `Breakdown.Internal.PressureMollify.integral_inner_gradientAt`: for `p` smooth
  and `ψ` smooth with compact support, `∫ ∇p·ψ = -∫ p div ψ`.
* **general lemma** `Breakdown.Internal.PressureMollify.integrable_stress`: `wᵢ wⱼ ∂ᵢ∂ⱼθ` is
  integrable when `|w|²` is integrable and the second derivative of `θ` is bounded.
* **general lemma** `Breakdown.Internal.PressureMollify.bound_iteratedFDeriv_two_potential`: the
  second derivative of the potential of a smooth compactly supported function is bounded.

And seventeen further lemmas on components, second partial derivatives and the divergence.

* **general lemma** `Breakdown.FundSol.integral_mul_scalarTraceSecondDeriv`,
  `Breakdown.grad_fderiv`, in the last section of the file: basic facts that several modules use.
  Each has its own docstring.

## Relations

The module uses `Breakdown.FundSol.potential_decay` of
`NavierStokes.Unforced.Uniqueness.FundSolDecay`. Eight modules import it: five pressure
modules of this folder, `NavierStokes.Unforced.Frac.SpacePressureTime`,
`NavierStokes.Unforced.Frac.SpaceSolenoidal` and
`NavierStokes.Unforced.FracCert.DriftPowerSolenoidal`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Internal.PressureMollify

theorem infty_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp

theorem two_le_infty : ((2 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := 
  WithTop.coe_le_coe.2 le_top

/-- For `f` smooth and `g` smooth with compact support, `∫ f ∂_w g = -∫ ∂_w f g`. -/
theorem integral_mul_fderiv {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (w : Space) :
    ∫ x, f x * fderiv ℝ g x w = -∫ x, fderiv ℝ f x w * g x := by
  have h1 : Continuous (fun x => fderiv ℝ f x w) := (smooth_dir_scalar hf w).continuous
  have h2 : Continuous (fun x => fderiv ℝ g x w) := (smooth_dir_scalar hg w).continuous
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (h1.mul hg.continuous).integrable_of_hasCompactSupport
      (hgc.mul_left (f := fun x => fderiv ℝ f x w))
  · exact (hf.continuous.mul h2).integrable_of_hasCompactSupport
      ((Breakdown.FundSol.hasCompactSupport_fderiv_apply hgc w).mul_left (f := f))
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hgc.mul_left (f := f))
  · exact fun x _ => (hf.differentiable infty_ne_zero) x
  · exact fun x _ => (hg.differentiable infty_ne_zero) x

/-- For `f` smooth and `g` smooth with compact support, `∫ f ∂ᵢ∂ⱼg = ∫ ∂ⱼ∂ᵢf g`. -/
theorem integral_mul_secondPartial {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (i j : Fin 3) :
    ∫ x, f x * FundSol.secondPartial g i j x = ∫ x, FundSol.secondPartial f j i x * g x := by
  have e1 : (fun x => f x * FundSol.secondPartial g i j x) =
      fun x => f x * fderiv ℝ (fun y => fderiv ℝ g y (unitVector j)) x (unitVector i) := by
    funext x; rw [FundSol.secondPartial_eq hg]
  have e2 : (fun x => FundSol.secondPartial f j i x * g x) =
      fun x => fderiv ℝ (fun y => fderiv ℝ f y (unitVector i)) x (unitVector j) * g x := by
    funext x; rw [FundSol.secondPartial_eq hf]
  have h1 := integral_mul_fderiv hf (smooth_dir_scalar hg (unitVector j))
    (Breakdown.FundSol.hasCompactSupport_fderiv_apply hgc (unitVector j)) (unitVector i)
  have h2 := integral_mul_fderiv (smooth_dir_scalar hf (unitVector i)) hg hgc (unitVector j)
  rw [e1, e2, h1]
  linarith [h2]

def divergenceMap : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ Space (unitVector i))

theorem divergenceMap_apply (A : Space →L[ℝ] Space) :
    divergenceMap A = ∑ i : Fin 3, A (unitVector i) i := by
  simp [divergenceMap]

theorem divergenceAt_eq_comp (ψ : Space → Space) :
    divergenceAt ψ = divergenceMap ∘ fderiv ℝ ψ := by
  funext x; rw [Function.comp_apply, divergenceMap_apply]; rfl

/-- For `p` smooth and `ψ` smooth with compact support, `∫ ∇p·ψ = -∫ p div ψ`. -/
theorem integral_inner_gradientAt {p : Space → ℝ} (hp : ContDiff ℝ ∞ p) {ψ : Space → Space}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x, inner ℝ (gradientAt p x) (ψ x) = -∫ x, p x * divergenceAt ψ x := by
  have hI : ∀ i : Fin 3, Integrable (fun x => fderiv ℝ p x (unitVector i) * ψ x i) := fun i =>
    ((smooth_dir_scalar hp _).continuous.mul (coord_smooth hψ i).continuous
      ).integrable_of_hasCompactSupport
      ((coord_hasCompactSupport hc i).mul_left (f := fun x => fderiv ℝ p x (unitVector i)))
  have hJ : ∀ i : Fin 3, Integrable
      (fun x => p x * fderiv ℝ (fun y => ψ y i) x (unitVector i)) := fun i =>
    (hp.continuous.mul (smooth_dir_scalar (coord_smooth hψ i) _).continuous
      ).integrable_of_hasCompactSupport
      ((Breakdown.FundSol.hasCompactSupport_fderiv_apply (coord_hasCompactSupport hc i) _).mul_left (f := p))
  have e1 : (fun x => inner ℝ (gradientAt p x) (ψ x)) =
      fun x => ∑ i : Fin 3, fderiv ℝ p x (unitVector i) * ψ x i := by
    funext x; exact inner_gradientAt p x (ψ x)
  have e2 : (fun x => p x * divergenceAt ψ x) =
      fun x => ∑ i : Fin 3, p x * fderiv ℝ (fun y => ψ y i) x (unitVector i) := by
    funext x; simp only [divergenceAt, Finset.mul_sum, coord_dir hψ]
  rw [e1, e2, integral_finsetSum _ (fun i _ => hI i), integral_finsetSum _ (fun i _ => hJ i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := integral_mul_fderiv hp (coord_smooth hψ i) (coord_hasCompactSupport hc i)
    (unitVector i)
  rw [h, neg_neg]

/-- For `w` continuous with `|w|²` integrable and `θ` smooth with bounded second derivative,
`wᵢ wⱼ ∂ᵢ∂ⱼθ` is integrable for all `i`, `j`. -/
theorem integrable_stress {w : Space → Space} (hw : Continuous w)
    (hE : Integrable (fun x => ‖w x‖ ^ 2)) {θ : Space → ℝ} (hθ : ContDiff ℝ ∞ θ) {C : ℝ}
    (hb : ∀ x, ‖iteratedFDeriv ℝ 2 θ x‖ ≤ C) (i j : Fin 3) :
    Integrable (fun x => w x i * w x j * FundSol.secondPartial θ i j x) := by
  refine (hE.mul_const C).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (((continuous_component hw i).mul (continuous_component hw j)).mul
      (FundSol.contDiff_secondPartial hθ i j).continuous).aestronglyMeasurable
  · have hi : ‖w x i‖ ≤ ‖w x‖ := PiLp.norm_apply_le _ _
    have hj : ‖w x j‖ ≤ ‖w x‖ := PiLp.norm_apply_le _ _
    have hs : ‖FundSol.secondPartial θ i j x‖ ≤ C :=
      (Real.norm_eq_abs _ ▸ FundSol.abs_secondPartial_le θ i j x).trans (hb x)
    rw [norm_mul, norm_mul, sq]
    gcongr

/-- The second derivative of the potential of a smooth compactly supported function is bounded. -/
theorem bound_iteratedFDeriv_two_potential {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ 2 (FundSol.potential g) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := FundSol.potential_decay hg hc
  refine ⟨|C|, fun x => (hC 2 (by norm_num) x).trans ?_⟩
  have h0 : 0 ≤ (1 + ‖x‖)⁻¹ := by positivity
  have h1 : (1 + ‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])
  have h3 : (1 + ‖x‖)⁻¹ ^ (2 + 1) ≤ 1 := pow_le_one₀ h0 h1
  calc C * (1 + ‖x‖)⁻¹ ^ (2 + 1) ≤ |C| * (1 + ‖x‖)⁻¹ ^ (2 + 1) := by
        gcongr; exact le_abs_self C
    _ ≤ |C| * 1 := by gcongr
    _ = |C| := mul_one _

theorem secondPartial_sub {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : Fin 3) (x : Space) :
    FundSol.secondPartial (f - g) i j x =
      FundSol.secondPartial f i j x - FundSol.secondPartial g i j x := by
  simp only [FundSol.secondPartial]
  rw [iteratedFDeriv_sub_apply (hf.contDiffAt.of_le two_le_infty) (hg.contDiffAt.of_le two_le_infty)]
  rfl

end Breakdown.Internal.PressureMollify

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Real in
open scoped ContDiff in
/-- For a smooth `ξ : ℝ³ → ℝ` and `x`, `w` in `ℝ³`,
`fderiv ℝ (gradientAt ξ) x w = gradientAt (fun y => fderiv ℝ ξ y w) x`: the derivative of
the gradient in the direction `w` is the gradient of the derivative in the direction `w`.
By the symmetry of the second derivative. -/
theorem grad_fderiv {ξ : Space → ℝ} (hξ : ContDiff ℝ ∞ ξ) (x w : Space) :
    fderiv ℝ (Breakdown.gradientAt ξ) x w = Breakdown.gradientAt (fun y => fderiv ℝ ξ y w) x := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y => fderiv ℝ ξ y (unitVector i)) := fun i =>
    smooth_dir_scalar hξ _
  have hH : HasFDerivAt (Breakdown.gradientAt ξ)
      (∑ i : Fin 3, (fderiv ℝ (fun y => fderiv ℝ ξ y (unitVector i)) x).smulRight (unitVector i)) x := by
    show HasFDerivAt (fun y => ∑ i : Fin 3, fderiv ℝ ξ y (unitVector i) • unitVector i) _ x
    exact HasFDerivAt.fun_sum fun i _ =>
      (((hc i).differentiable Internal.PressureMollify.infty_ne_zero) x).hasFDerivAt.smul_const _
  rw [hH.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  show _ = ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ ξ y w) x (unitVector i) • unitVector i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mixed3 hξ]

end Breakdown

namespace Breakdown.FundSol

open MeasureTheory Set Real in
open scoped ContDiff ENNReal Convolution in
/-- For smooth `f, g : ℝ³ → ℝ` with `g` of compact support,
`∫ x, f x * scalarSumSecondPartials g x = ∫ x, scalarSumSecondPartials f x * g x`. Each
second partial derivative `∂ᵢ∂ᵢ` is moved from `g` to `f` by integration by parts. -/
theorem integral_mul_scalarTraceSecondDeriv {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ x, f x * scalarSumSecondPartials g x = ∫ x, scalarSumSecondPartials f x * g x := by
  have hI : ∀ i : Fin 3, Integrable (fun x => f x * secondPartial g i i x) := fun i =>
    (hf.continuous.mul (contDiff_secondPartial hg i i).continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_secondPartial hg hgc i i).mul_left (f := f))
  have hJ : ∀ i : Fin 3, Integrable (fun x => secondPartial f i i x * g x) := fun i =>
    ((contDiff_secondPartial hf i i).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hgc.mul_left (f := secondPartial f i i))
  have e1 : (fun x => f x * scalarSumSecondPartials g x) =
      fun x => ∑ i : Fin 3, f x * secondPartial g i i x := by
    funext x; simp only [scalarSumSecondPartials, Finset.mul_sum]
  have e2 : (fun x => scalarSumSecondPartials f x * g x) =
      fun x => ∑ i : Fin 3, secondPartial f i i x * g x := by
    funext x; simp only [scalarSumSecondPartials, Finset.sum_mul]
  rw [e1, e2, integral_finsetSum _ (fun i _ => hI i), integral_finsetSum _ (fun i _ => hJ i)]
  exact Finset.sum_congr rfl fun i _ => Internal.PressureMollify.integral_mul_secondPartial hf hg hgc i i

end Breakdown.FundSol
