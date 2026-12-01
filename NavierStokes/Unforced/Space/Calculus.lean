/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Defs
public import NavierStokes.Unforced.Space.Coord
public import NavierStokes.Unforced.Space.Measure
import Core.Calculus.IteratedDeriv
import PDE.Analysis.Calculus.SpaceTime.TimeFirst
import PDE.Analysis.Scalar.ElementaryBounds
public import PDE.Analysis.Calculus.FDeriv

/-!
# Calculus on `ℝ³` and on `ℝ × ℝ³`: slices, coordinates, divergence and gradient

Differentiation facts for fields on `ℝ³` and on `ℝ × ℝ³` are needed all over the library, and we
prove each of them once here. For example, `Breakdown.contDiff_fderiv_slice` says that if `V` is
`Cᵐ` jointly on `E × ℝ³` and `n + 1 ≤ m`, its space derivative `fderiv ℝ (V e) y` is `Cⁿ` jointly.
`Breakdown.contDiff_slice` treats a slice `V σ`, other lemmas the coordinates, the divergence and
the gradient of a smooth field, and `NavierStokes.Unforced.Profile.Parts` is one of the many modules
that use them.

## Motivation

Which differentiation facts for fields on `Breakdown.Space = ℝ³`, and for fields that depend on a
time and a point, do the modules of the library use again and again? This module proves each of them
once, so that no module proves it again (question `unforced`: the facts serve every chain of the
library).

## The idea

Two lemmas carry the slices. A slice `V σ` of a field that is `Cⁿ` jointly on `ℝ × ℝ³` is `Cⁿ`
(`contDiff_slice`), and the space derivative of a field that is `Cᵐ` jointly is `Cⁿ` jointly when
`n + 1 ≤ m` (`contDiff_fderiv_slice`); the continuity of the space derivative of a `C¹` or `C²`
field and the smoothness of the space derivative of a smooth field are cases of the second. For a
field `f` on `ℝ × ℝ³` that is `C¹` jointly, each slice `f σ` is differentiable, its derivative
is the joint derivative composed with the inclusion `y ↦ (σ, y)`, and the time derivative is
jointly continuous. Coordinates of a smooth
field are smooth, and the derivative of a coordinate is the coordinate of the derivative. For smooth
fields, `divergenceAt`, `gradientAt`, `advectionAt` and `sumSecondPartialsAt` are continuous or
smooth, the derivative of a `C¹` field is a weak gradient of it, and the integral of a derivative of
a smooth function of compact support is zero (integration by parts). Away from the origin the norm
is differentiable, with derivative `w ↦ ⟪y, w⟫ / ‖y‖`, and so are radial functions. The proofs
compose with the continuous linear inclusions of `ℝ³` and of `ℝ` in `ℝ × ℝ³` and use the chain rule
and `fun_prop`.

## Main results

* **general lemma** `Breakdown.contDiff_slice`: if `(s, y) ↦ V s y` is `Cⁿ` from `ℝ × ℝ³` to a real
  normed space, for any order `n`, then every slice `V σ` is `Cⁿ` on `ℝ³`.
* **general lemma** `Breakdown.contDiff_fderiv_slice`: if `(e, y) ↦ V e y` is `Cᵐ` from `E × ℝ³` to
  a real normed space, with `E` a real normed space, and `n + 1 ≤ m`, then the space derivative
  `(e, y) ↦ fderiv ℝ (V e) y` is `Cⁿ` on `E × ℝ³`.
* **general lemma** `Breakdown.continuous_slice_fderiv`: if `(s, y) ↦ F s y` is `C¹` from `ℝ × ℝ³`
  to `ℝ³`, then the space derivative `(s, y) ↦ fderiv ℝ (F s) y` is continuous on `ℝ × ℝ³`: the
  case `m = 1`, `n = 0` of `contDiff_fderiv_slice` (used in 27 modules).
* **general lemma** `Breakdown.continuous_fderiv_slice`: the same for a `C²` field, which is `C¹`
  (used in 24 modules).
* **general lemma** `Breakdown.coord_smooth`: if `φ : ℝ³ → ℝ³` is smooth, then for every index `i`
  the coordinate function `y ↦ φ y i` is smooth (used in 13 modules).
* **general lemma** `Breakdown.coord_dir`: if `Φ : ℝ³ → ℝ³` is smooth, then for every index `c` and
  all `y`, `v` in `ℝ³` the derivative of the coordinate `z ↦ Φ z c` at `y` in the direction `v` is
  the coordinate `c` of `fderiv ℝ Φ y v` (used in 11 modules).
* **general lemma** `Breakdown.contDiff_divergence_field`: if the vector field `ψ` on `ℝ³` is
  smooth, then its divergence `divergenceAt ψ` is smooth (used in 10 modules).
* **general lemma** `Breakdown.smooth_dir_scalar`: if `h : ℝ³ → ℝ` is smooth, then for every vector
  `v` the directional derivative `y ↦ fderiv ℝ h y v` is smooth (used in 10 modules).
* **general lemma** `Breakdown.continuous_sumSecondPartialsAt`: if `f : ℝ³ → ℝ³` is smooth, then
  `sumSecondPartialsAt f`, the sum over `i` of the second derivative of `f` taken twice in the
  direction `unitVector i`, is continuous (used in 8 modules).
* **general lemma** `Breakdown.coord_cd`: for every index `i`, the coordinate function `y ↦ y i` on
  `ℝ³` is smooth (used in 8 modules).

There are 90 further lemmas of the same kind. Each has its own docstring.

* **definition** `Breakdown.partialOf`, `Breakdown.dirDeriv`; **general lemma**
  `Breakdown.contDiff_dirDeriv`, `Breakdown.ssp_eq`, `Breakdown.contDiff_partialOf`,
  `Breakdown.dirDeriv_dirDeriv_comm`, `Breakdown.advectionAt_component_of_divergence_free` and 8
  more, in the last section of the file: definitions and basic facts that several modules use. Each
  has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Defs`, `NavierStokes.Unforced.Space.Coord`,
`NavierStokes.Unforced.Space.Measure` and `PDE.Analysis.Calculus.FDeriv`. 218 modules of
the library use at least one of its lemmas; those that use the most are
`NavierStokes.Unforced.FracCell.GivenProfileSmoothModes`,
`NavierStokes.Unforced.CertCell.ShapeSphericalDivFrame` and
`NavierStokes.Unforced.Uniqueness.PressureAverageAuxIdentity`. Some proofs cite lemmas of
`Core.Calculus.IteratedDeriv`, and `contDiff_fderiv_slice` is proved from `ContDiffOn.fderiv_snd` of
`PDE.Analysis.Calculus.SpaceTime.TimeFirst`; both modules are imported for the proofs only, so that
no module that imports this one sees them. The slice of a field that is smooth on a set of times
`T ×ˢ univ` only (`[0, T]`, `(-∞, T)`, `[0, ∞)`) is `ContDiffOn.contDiff_prodMk_right` of the same
PDEAtlas module, which the modules that need it import.

## What stays open

Nothing is left unproved. The statements are about `ℝ³` only, because the package fixes
`Breakdown.Space`; most hold in every dimension with the same proof, and some are in Mathlib or
PDEAtlas in that generality under other names.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

open Filter in
open scoped ContDiff Topology in
/-- Let `A : ℝ³ → E`, with `E` a real normed space, satisfy `A (s • y) = A y` for every `s > 0` and
every `y`. If `s > 0` and `A` is differentiable at `s⁻¹ • z`, then
`fderiv ℝ A z = s⁻¹ • fderiv ℝ A (s⁻¹ • z)`. By the chain rule for `w ↦ A (s⁻¹ • w)`, which
equals `A`. -/
theorem hom_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Breakdown.Space → E} (hhom : ∀ s : ℝ, 0 < s → ∀ y, A (s • y) = A y) {s : ℝ} (hs : 0 < s)
    {z : Breakdown.Space} (hd : DifferentiableAt ℝ A (s⁻¹ • z)) :
    fderiv ℝ A z = s⁻¹ • fderiv ℝ A (s⁻¹ • z) := by
  have h : HasFDerivAt (fun w => A (s⁻¹ • w))
      ((fderiv ℝ A (s⁻¹ • z)).comp (s⁻¹ • ContinuousLinearMap.id ℝ Breakdown.Space)) z :=
    hd.hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul s⁻¹)
  have h2 : HasFDerivAt A ((fderiv ℝ A (s⁻¹ • z)).comp (s⁻¹ • ContinuousLinearMap.id ℝ Breakdown.Space)) z :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => (hhom s⁻¹ (inv_pos.2 hs) w).symm)
  rw [h2.fderiv]
  ext1 v
  simp

open MeasureTheory in
/-- For all `y`, `v` in `ℝ³`, the line `s ↦ y + s • v` has the derivative `v` at `s = 0`. -/
theorem rs_line_deriv (y v : Space) : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y

section

open MeasureTheory
open scoped ContDiff

/-- For a `C¹` function `S : ℝ³ → ℝ` with compact support and every vector `v`, the directional
derivative `x ↦ fderiv ℝ S x v` is integrable and its integral over `ℝ³` is zero. By integration
by parts against the constant function one. -/
theorem deriv_integral_zero {S : Space → ℝ} (hS : ContDiff ℝ 1 S) (hc : HasCompactSupport S)
    (v : Space) : Integrable (fun x => fderiv ℝ S x v) ∧ ∫ x, fderiv ℝ S x v = 0 := by
  have hi : Integrable (fun x => fderiv ℝ S x v) := by
    refine Continuous.integrable_of_hasCompactSupport
      ((hS.continuous_fderiv one_ne_zero).clm_apply continuous_const) ?_
    exact (hc.fderiv (𝕜 := ℝ)).mono fun x hx h0 => hx (by simp [h0])
  refine ⟨hi, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Space => (1 : ℝ)) (g := S) (v := v) (by simp) (by simpa using hi)
    (by simpa using hS.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _)
    (fun x _ => (hS.differentiable one_ne_zero).differentiableAt)
  simpa using h

/-- If a curve `u : ℝ → ℝ³` has the derivative `u'` at `φ`, then for every index `j` the coordinate
`t ↦ u t j` has the derivative `u' j` at `φ`. -/
theorem coord_hasDerivAt {u : ℝ → Space} {u' : Space} {φ : ℝ} (h : HasDerivAt u u' φ) (j : Fin 3) :
    HasDerivAt (fun t => u t j) (u' j) φ :=
  (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt φ h

end

section

open MeasureTheory
open scoped ContDiff Convolution

/-- For a smooth bump function `φ` centred at the origin of `ℝ³` and all `z`, `w`, `e` in `ℝ³`, the
derivative of `w' ↦ φ.normed volume (z - w')` at `w` in the direction `e` is
`-(fderiv ℝ (φ.normed volume) (z - w) e)`. Here `φ.normed volume` is `φ` divided by its
integral. By the chain rule. -/
theorem fderiv_reflect (φ : ContDiffBump (0 : Space)) (z w e : Space) :
    fderiv ℝ (fun w' => φ.normed volume (z - w')) w e = -(fderiv ℝ (φ.normed volume) (z - w) e) := by
  have hd : DifferentiableAt ℝ (φ.normed volume) (z - w) :=
    (φ.contDiff_normed (n := 1)).differentiable one_ne_zero _
  have h : HasFDerivAt (fun w' => φ.normed volume (z - w'))
      ((fderiv ℝ (φ.normed volume) (z - w)).comp (0 - ContinuousLinearMap.id ℝ Space)) w :=
    hd.hasFDerivAt.comp w ((hasFDerivAt_const z w).sub (hasFDerivAt_id w))
  rw [h.fderiv]
  simp

/-- For a smooth bump function `ρ` centred at the origin of `ℝ³` and every `x`, the function
`t ↦ ρ.normed volume (x - t)` is a test function: smooth with compact support. Here
`ρ.normed volume` is `ρ` divided by its integral, and `t ↦ x - t` is a smooth homeomorphism. -/
theorem test_reflect (ρ : ContDiffBump (0 : Space)) (x : Space) :
    IsTestFunction (fun t => ρ.normed volume (x - t)) := by
  refine ⟨(ρ.contDiff_normed (μ := volume)).comp (contDiff_const.sub contDiff_id), ?_⟩
  exact (ρ.hasCompactSupport_normed (μ := volume)).comp_homeomorph (Homeomorph.subLeft x)

end

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- If `(s, y) ↦ v s y` is differentiable from `ℝ × ℝ³` to `ℝ³`, then for all `σ`, `y` the time
derivative `deriv (fun s => v s y) σ` is the derivative of the joint map at `(σ, y)` applied to
`(1, 0)`. By the chain rule along `s ↦ (s, y)`. -/
theorem deriv_time_eq {v : ℝ → Space → Space} (hV : Differentiable ℝ (fun z : ℝ × Space => v z.1 z.2))
    (σ : ℝ) (y : Space) :
    deriv (fun s => v s y) σ = fderiv ℝ (fun z : ℝ × Space => v z.1 z.2) (σ, y) ((1 : ℝ), (0 : Space)) := by
  have h1 : HasDerivAt (fun s : ℝ => ((s, y) : ℝ × Space)) ((1 : ℝ), (0 : Space)) σ :=
    (hasDerivAt_id σ).prodMk (hasDerivAt_const σ y)
  exact (((hV (σ, y)).hasFDerivAt).comp_hasDerivAt σ h1).deriv

/-- Let `V : ℝ → ℝ³ → G` with `G` a real normed space. If `(s, y) ↦ V s y` is `C^n` on `ℝ × ℝ³`,
for any order `n`, then for every `σ` the slice `V σ` is `C^n` on `ℝ³`: it is the joint map composed
with `y ↦ (σ, y)` (Mathlib's `contDiff_prodMk_right`). For a field that is regular only on a set
`T ×ˢ univ` of times, PDEAtlas has `ContDiffOn.contDiff_prodMk_right`. -/
theorem contDiff_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : WithTop ℕ∞}
    {V : ℝ → Space → G} (hV : ContDiff ℝ n (fun z : ℝ × Space => V z.1 z.2)) (σ : ℝ) :
    ContDiff ℝ n (V σ) :=
  hV.comp (contDiff_prodMk_right σ)

/-- Let `E` and `G` be real normed spaces and `V : E → ℝ³ → G`. If `(e, y) ↦ V e y` is `C^m` on
`E × ℝ³` and `n + 1 ≤ m`, then the space derivative `(e, y) ↦ fderiv ℝ (V e) y` is `C^n` on
`E × ℝ³`. This is the case of the whole space of `ContDiffOn.fderiv_snd` of PDEAtlas, which states
it on a product `T ×ˢ Ω` with `Ω` open. -/
theorem contDiff_fderiv_slice {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {V : E → Space → G} {m n : WithTop ℕ∞}
    (hV : ContDiff ℝ m (fun z : E × Space => V z.1 z.2)) (hnm : n + 1 ≤ m) :
    ContDiff ℝ n (fun z : E × Space => fderiv ℝ (V z.1) z.2) :=
  contDiffOn_univ.1 (Set.univ_prod_univ ▸ hV.contDiffOn.fderiv_snd isOpen_univ hnm)

/-- Let `F : ℝ → ℝ³ → E` with `E` a real normed space. If `(s, y) ↦ F s y` is smooth on `ℝ × ℝ³`,
then the space derivative `(s, y) ↦ fderiv ℝ (F s) y` is smooth on `ℝ × ℝ³`. The case
`m = n = ∞` of `contDiff_fderiv_slice`. -/
theorem joint_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → Space → E}
    (hF : ContDiff ℝ ∞ (fun z : ℝ × Space => F z.1 z.2)) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (F z.1) z.2) :=
  contDiff_fderiv_slice hF (by simp)

/-- If `(s, y) ↦ F s y` is `C¹` from `ℝ × ℝ³` to `ℝ³`, then the space derivative
`(s, y) ↦ fderiv ℝ (F s) y` is continuous on `ℝ × ℝ³`. The case `m = 1`, `n = 0` of
`contDiff_fderiv_slice`. -/
theorem continuous_slice_fderiv {F : ℝ → Space → Space} (hF : ContDiff ℝ 1 (fun z : ℝ × Space => F z.1 z.2)) :
    Continuous (fun z : ℝ × Space => fderiv ℝ (F z.1) z.2) :=
  (contDiff_fderiv_slice (n := 0) hF (by simp)).continuous

/-- If `Φ : ℝ³ → ℝ³` is smooth, then for every index `c` and all `y`, `v` in `ℝ³` the derivative of
the coordinate `z ↦ Φ z c` at `y` in the direction `v` is the coordinate `c` of
`fderiv ℝ Φ y v`. By the chain rule with the coordinate projection. -/
theorem coord_dir {Φ : Space → Space} (hΦ : ContDiff ℝ ∞ Φ) (c : Fin 3) (y v : Space) :
    fderiv ℝ (fun z => Φ z c) y v = fderiv ℝ Φ y v c := by
  have h := ((EuclideanSpace.proj c : Space →L[ℝ] ℝ).hasFDerivAt).comp y
    ((hΦ.differentiable (by simp)) y).hasFDerivAt
  rw [show (fun z => Φ z c) = (EuclideanSpace.proj c : Space →L[ℝ] ℝ) ∘ Φ from rfl, h.fderiv]
  rfl

/-- For a smooth vector field `f` on `ℝ³`, the derivative `fderiv ℝ f` is a weak gradient of `f`
(`IsWeakGradient`). By integration by parts against a test function, where the products are
continuous with compact support, hence integrable. -/
theorem isWeakGradient_of {f : Space → Space} (hf : ContDiff ℝ ∞ f) :
    IsWeakGradient f (fderiv ℝ f) := by
  refine ⟨hf.continuous.locallyIntegrable, (hf.continuous_fderiv (by simp)).locallyIntegrable, ?_⟩
  intro φ hφ i
  have hφc : Continuous φ := hφ.1.continuous
  have hφd : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have i1 : Integrable (fun x => ContinuousLinearMap.lsmul ℝ ℝ (fderiv ℝ φ x (unitVector i)) (f x)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hφd.clm_apply continuous_const).smul hf.continuous)
    · exact (hφ.2.fderiv_apply (𝕜 := ℝ) (unitVector i)).smul_right
  have i2 : Integrable (fun x => ContinuousLinearMap.lsmul ℝ ℝ (φ x) (fderiv ℝ f x (unitVector i))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact hφc.smul (hfd.clm_apply continuous_const)
    · exact hφ.2.smul_right
  have i3 : Integrable (fun x => ContinuousLinearMap.lsmul ℝ ℝ (φ x) (f x)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact hφc.smul hf.continuous
    · exact hφ.2.smul_right
  have := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (v := unitVector i) i1 i2 i3
    (fun x _ => (hφ.1.differentiable (by simp)) x) (fun x _ => (hf.differentiable (by simp)) x)
  simpa using this

/-- If `(s, y) ↦ W s y` is `C²` from `ℝ × ℝ³` to `ℝ³`, then the second space derivative
`(s, y) ↦ fderiv ℝ (fun x => fderiv ℝ (W s) x) y` is continuous on `ℝ × ℝ³`. The first space
derivative is jointly `C¹`, and its space derivative is then jointly continuous. -/
theorem cont_secondDerivField {W : ℝ → Breakdown.Space → Breakdown.Space} (hW : ContDiff ℝ 2 (fun z : ℝ × Breakdown.Space => W z.1 z.2)) :
    Continuous (fun z : ℝ × Breakdown.Space => fderiv ℝ (fun x => fderiv ℝ (W z.1) x) z.2) := by
  have hg : ContDiff ℝ 1 (fun z : ℝ × Breakdown.Space => fderiv ℝ (W z.1) z.2) :=
    ContDiff.fderiv (f := fun (p : ℝ × Breakdown.Space) (x : Breakdown.Space) => W p.1 x) (g := fun p => p.2)
      (hW.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by norm_num)
  exact (ContDiff.fderiv (m := 1) (n := 0) (f := fun (p : ℝ × Breakdown.Space) (x : Breakdown.Space) => fderiv ℝ (W p.1) x)
    (g := fun p => p.2) (hg.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by norm_num)).continuous

/-- If `(s, y) ↦ W s y` is `C²` from `ℝ × ℝ³` to `ℝ³`, then for every `σ` the slice `W σ` is
differentiable on `ℝ³`. -/
theorem slice_differentiable_of {W : ℝ → Space → Space} (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2))
    (σ : ℝ) : Differentiable ℝ (W σ) :=
  (hW.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)

/-- For a `C¹` vector field `v` on `ℝ³`, the derivative `y ↦ fderiv ℝ v y` is a weak gradient of
`v` (`IsWeakGradient`). By integration by parts against a test function, where the products are
continuous with compact support, hence integrable. -/
theorem weak_smooth {v : Space → Space} (hv : ContDiff ℝ 1 v) :
    IsWeakGradient v (fun y => fderiv ℝ v y) := by
  have hvc : Continuous fun y => fderiv ℝ v y := hv.continuous_fderiv one_ne_zero
  refine ⟨hv.continuous.locallyIntegrable, hvc.locallyIntegrable, fun φ hφ j => ?_⟩
  have hφd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hvd : Differentiable ℝ v := hv.differentiable one_ne_zero
  have hφ' : Continuous fun y => fderiv ℝ φ y (unitVector j) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hv' : Continuous fun y => fderiv ℝ v y (unitVector j) := hvc.clm_apply continuous_const
  have hi1 : Integrable (fun y => fderiv ℝ φ y (unitVector j) • v y) :=
    (hφ'.smul hv.continuous).integrable_of_hasCompactSupport
      ((hφ.2.fderiv_apply (𝕜 := ℝ) (unitVector j)).smul_right)
  have hi2 : Integrable (fun y => φ y • fderiv ℝ v y (unitVector j)) :=
    (hφ.1.continuous.smul hv').integrable_of_hasCompactSupport hφ.2.smul_right
  have hi3 : Integrable (fun y => φ y • v y) :=
    (hφ.1.continuous.smul hv.continuous).integrable_of_hasCompactSupport hφ.2.smul_right
  rw [integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hi1 hi2 hi3 (fun y _ => hφd y) (fun y _ => hvd y)]

/-- If `(s, x) ↦ f s x` is `C¹` from `ℝ × ℝ³` to `ℝ³`, then for every `σ` and `y` the function
`s ↦ f s y` has at `σ` the derivative given by the joint derivative at `(σ, y)` applied to the
direction `(1, 0)`. By the chain rule along `s ↦ (s, y)`. -/
theorem time_hasDerivAt {f : ℝ → Space → Space}
    (hf : ContDiff ℝ 1 (fun z : ℝ × Space => f z.1 z.2)) (σ : ℝ) (y : Space) :
    HasDerivAt (fun s => f s y) (fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) (σ, y) (1, 0)) σ := by
  have h := (hf.differentiable one_ne_zero (σ, y)).hasFDerivAt
  have hi : HasDerivAt (fun s : ℝ => ((s, y) : ℝ × Space)) ((1 : ℝ), (0 : Space)) σ :=
    (hasDerivAt_id σ).prodMk (hasDerivAt_const σ y)
  exact h.comp_hasDerivAt σ hi

end

open MeasureTheory in
open scoped ContDiff ENNReal Topology in
/-- If `f : ℝ³ → ℝ` is `C²` at `y`, then the complex-valued function `z ↦ (f z : ℂ)` is `C²` at
`y`, with derivatives taken over `ℝ`. -/
theorem ofReal2 {f : Space → ℝ} {y : Space} (hf : ContDiffAt ℝ 2 f y) :
    ContDiffAt ℝ 2 (fun z => (f z : ℂ)) y :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp y hf

open MeasureTheory Filter in
open scoped ContDiff ENNReal in
/-- If `(s, y) ↦ V s y` is smooth from `ℝ × ℝ³` to `ℝ³`, then the time derivative
`(s, y) ↦ deriv (fun σ => V σ y) s` is smooth on `ℝ × ℝ³`. The Fréchet derivative in the time
variable is jointly smooth, and `deriv` is its value at `1`. -/
theorem joint_time {V : ℝ → Breakdown.Space → Breakdown.Space} (hV : ContDiff ℝ ∞ (fun z : ℝ × Breakdown.Space => V z.1 z.2)) :
    ContDiff ℝ ∞ (fun z : ℝ × Breakdown.Space => deriv (fun s => V s z.2) z.1) := by
  have dt : ContDiff ℝ ∞ (fun z : ℝ × Breakdown.Space => fderiv ℝ (fun s => V s z.2) z.1) :=
    ContDiff.fderiv (f := fun (z : ℝ × Breakdown.Space) (s : ℝ) => V s z.2) (g := fun z => z.1)
      (hV.comp (contDiff_snd.prodMk contDiff_fst.snd)) contDiff_fst (by exact_mod_cast le_rfl)
  exact dt.clm_apply contDiff_const

section

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology

/-- If `ψ : ℝ³ → ℝ³` is smooth with compact support, then for every index `k` the coordinate
`y ↦ ψ y k` is a test function. -/
theorem isTestFunction_coord {ψ : Space → Space} (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ)
    (k : Fin 3) : IsTestFunction (fun y => ψ y k) :=
  ⟨(EuclideanSpace.proj k : Space →L[ℝ] ℝ).contDiff.comp hψ,
    hψs.comp_left (g := fun w : Space => w k) (by simp)⟩

/-- For a test function `φ` on `ℝ³` and every index `j`, the partial derivative
`y ↦ fderiv ℝ φ y (unitVector j)` is continuous. -/
theorem test_deriv_continuous {φ : Space → ℝ} (hφ : IsTestFunction φ) (j : Fin 3) :
    Continuous (fun y => fderiv ℝ φ y (unitVector j)) :=
  ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- For a test function `φ` on `ℝ³` and every index `j`, the partial derivative
`y ↦ fderiv ℝ φ y (unitVector j)` has compact support. -/
theorem test_deriv_support {φ : Space → ℝ} (hφ : IsTestFunction φ) (j : Fin 3) :
    HasCompactSupport (fun y => fderiv ℝ φ y (unitVector j)) :=
  (hφ.2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] ℝ => L (unitVector j)) (by simp)

/-- If `(s, y) ↦ W s y` is `C²` from `ℝ × ℝ³` to `ℝ³`, then the space derivative
`(s, y) ↦ fderiv ℝ (W s) y` is continuous on `ℝ × ℝ³`. A `C²` field is `C¹`, so this is
`continuous_slice_fderiv`. -/
theorem continuous_fderiv_slice {W : ℝ → Space → Space}
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) :
    Continuous (fun z : ℝ × Space => fderiv ℝ (W z.1) z.2) :=
  continuous_slice_fderiv (hW.of_le one_le_two)

/-- If `(s, y) ↦ f s y` is `C¹` from `ℝ × ℝ³` to `ℝ³`, then for every `s` and `y` the slice `f s`
has at `y` the Fréchet derivative obtained from the derivative of the joint map at `(s, y)` by
composing with the inclusion `v ↦ (0, v)`. By the chain rule along `y ↦ (s, y)`. -/
theorem slice_hasSpaceDeriv {f : ℝ → Breakdown.Space → Breakdown.Space}
    (hf : ContDiff ℝ 1 (fun z : ℝ × Breakdown.Space => f z.1 z.2)) (s : ℝ) (y : Breakdown.Space) :
    HasFDerivAt (f s) ((fderiv ℝ (fun z : ℝ × Breakdown.Space => f z.1 z.2) (s, y)).comp
      (ContinuousLinearMap.inr ℝ ℝ Breakdown.Space)) y := by
  have h1 : HasFDerivAt (fun z : ℝ × Breakdown.Space => f z.1 z.2)
      (fderiv ℝ (fun z : ℝ × Breakdown.Space => f z.1 z.2) (s, y)) (s, y) :=
    (hf.differentiable one_ne_zero (s, y)).hasFDerivAt
  exact h1.comp y (hasFDerivAt_prodMk_right s y)

end

open MeasureTheory Filter Set in
open scoped ContDiff ENNReal Topology in
/-- If `φ : ℝ³ → ℝ³` is smooth, then for every index `i` the coordinate function `y ↦ φ y i` is
smooth. -/
theorem coord_smooth {φ : Space → Space} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) :
    ContDiff ℝ ∞ (fun y => φ y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hφ

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal in
/-- If `(s, x) ↦ Φ s x` is `C¹` on `ℝ × ℝ³` with values in a real normed space, then for every `σ`
and `y` the slice `Φ σ` has at `y` the derivative given by the joint derivative at `(σ, y)`
composed with the inclusion `v ↦ (0, v)` of `ℝ³` into `ℝ × ℝ³`. By the chain rule along
`x ↦ (σ, x)`. -/
theorem joint_slice_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : ℝ → Breakdown.Space → E} (hΦ : ContDiff ℝ 1 (fun z : ℝ × Breakdown.Space => Φ z.1 z.2))
    (σ : ℝ) (y : Breakdown.Space) :
    HasFDerivAt (Φ σ) ((fderiv ℝ (fun z : ℝ × Breakdown.Space => Φ z.1 z.2) (σ, y)).comp
      ((0 : Breakdown.Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Breakdown.Space))) y := by
  have h1 : HasFDerivAt (fun y' : Breakdown.Space => ((σ, y') : ℝ × Breakdown.Space))
      ((0 : Breakdown.Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Breakdown.Space)) y :=
    (hasFDerivAt_const σ y).prodMk (hasFDerivAt_id y)
  have h2 := ((hΦ.differentiable one_ne_zero) (σ, y)).hasFDerivAt
  exact h2.comp y h1

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal Convolution in
/-- If `w : ℝ³ → ℝ³` is differentiable at `y`, then for every index `c` the coordinate `x ↦ w x c`
has at `y` the Fréchet derivative `(EuclideanSpace.proj c).comp (fderiv ℝ w y)`, the map
`v ↦ fderiv ℝ w y v c`. -/
theorem coord_hasFDerivAt {w : Space → Space} {y : Space} (hw : DifferentiableAt ℝ w y) (c : Fin 3) :
    HasFDerivAt (fun x => w x c) ((EuclideanSpace.proj c : Space →L[ℝ] ℝ).comp (fderiv ℝ w y)) y :=
  (EuclideanSpace.proj c : Space →L[ℝ] ℝ).hasFDerivAt.comp y hw.hasFDerivAt

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal NNReal InnerProductSpace in
/-- For every `ψ : ℝ³ → ℝ` and all `y`, `w` in `ℝ³`, `fderiv ℝ ψ y w = ⟪gradientAt ψ y, w⟫`. The
vector `w` is expanded in the three unit vectors, and the derivative is linear. -/
theorem fderiv_eq_inner (ψ : Space → ℝ) (y w : Space) :
    fderiv ℝ ψ y w = inner ℝ (gradientAt ψ y) w := by
  have hw : w = ∑ i : Fin 3, w i • Breakdown.unitVector i := by
    simpa [Breakdown.unitVector] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w).symm
  conv_lhs => rw [hw]
  simp [gradientAt, sum_inner, real_inner_smul_left, Breakdown.unitVector, EuclideanSpace.inner_single_left,
    map_sum, mul_comm]

section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

/-- If `φ : ℝ³ → ℝ³` is smooth, then for all indices `m` and `i` the function
`z ↦ fderiv ℝ φ z (unitVector m) i`, the coordinate `i` of the derivative of `φ` in the
direction of the basis vector `unitVector m`, is smooth. -/
theorem d1_smooth {φ : Space → Space} (hφ : ContDiff ℝ ∞ φ) (m i : Fin 3) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ φ z (unitVector m) i) :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

end

open MeasureTheory Filter Topology ContinuousLinearMap in
open scoped ContDiff Convolution in
/-- If `ρ : ℝ³ → ℝ` is smooth, then for all `x`, `y`, `e` in `ℝ³` the derivative of `z ↦ ρ (x - z)`
at `y` in the direction `e` is `-(fderiv ℝ ρ (x - y) e)`. By the chain rule. -/
theorem shift_fderiv {ρ : Breakdown.Space → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x y e : Breakdown.Space) :
    fderiv ℝ (fun z => ρ (x - z)) y e = -(fderiv ℝ ρ (x - y) e) := by
  have h1 : HasFDerivAt (fun z : Breakdown.Space => x - z) (-ContinuousLinearMap.id ℝ Breakdown.Space) y :=
    (hasFDerivAt_id y).const_sub x
  have h2 := ((hρ.differentiable (by simp)) (x - y)).hasFDerivAt.comp y h1
  rw [show (fun z => ρ (x - z)) = ρ ∘ (fun z : Breakdown.Space => x - z) from rfl, h2.fderiv]
  simp

open MeasureTheory Set in
open scoped ContDiff in
/-- For every index `i`, the coordinate function `y ↦ y i` on `ℝ³` is smooth. -/
theorem coord_cd (i : Fin 3) : ContDiff ℝ ∞ (fun y : Space => y i) :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff

open MeasureTheory Set Filter in
open scoped ContDiff ENNReal Topology in
/-- Let `F : ℝ × ℝ³ → X` with `X` a real normed space. If `F` is differentiable at `(s, y)`, then
for every `e` in `ℝ³`, `fderiv ℝ (fun u => F (s, u)) y e = fderiv ℝ F (s, y) (0, e)`. By the
chain rule along `u ↦ (s, u)`. -/
theorem partial_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : ℝ × Space → X}
    {s : ℝ} {y : Space} (h : DifferentiableAt ℝ F (s, y)) (e : Space) :
    fderiv ℝ (fun u => F (s, u)) y e = fderiv ℝ F (s, y) (0, e) := by
  have h1 := (h.hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)).fderiv
  have h2 : (fun u => F (s, u)) = F ∘ fun u => (s, u) := rfl
  rw [h2, h1]
  simp

section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- If `w : ℝ³ → ℝ³` is differentiable, then for every index `i` and all `y`, `v` in `ℝ³` the
derivative of the coordinate `x ↦ w x i` at `y` in the direction `v` is the coordinate `i` of
`fderiv ℝ w y v`. By the chain rule with the coordinate projection. -/
theorem coord_fderiv {w : Space → Space} (hw : Differentiable ℝ w) (i : Fin 3) (y v : Space) :
    fderiv ℝ (fun x => w x i) y v = fderiv ℝ w y v i := by
  have h := ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt).comp y (hw y).hasFDerivAt
  rw [show (fun x => w x i) = (EuclideanSpace.proj i : Space →L[ℝ] ℝ) ∘ w from rfl, h.fderiv]
  rfl

/-- If `(s, x) ↦ f s x` is `C¹` on `ℝ × ℝ³` with values in a real normed space, then for every `σ`
and `y` the derivative of the slice `f σ` at `y` is the joint derivative at `(σ, y)` composed
with the inclusion `v ↦ (0, v)` of `ℝ³` into `ℝ × ℝ³`. -/
theorem slice_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Breakdown.Space → E} (hf : ContDiff ℝ 1 (fun z : ℝ × Breakdown.Space => f z.1 z.2)) (σ : ℝ) (y : Breakdown.Space) :
    fderiv ℝ (f σ) y =
      (fderiv ℝ (fun z : ℝ × Breakdown.Space => f z.1 z.2) (σ, y)).comp (ContinuousLinearMap.inr ℝ ℝ Breakdown.Space) := by
  have hd : DifferentiableAt ℝ (fun z : ℝ × Breakdown.Space => f z.1 z.2) (σ, y) := hf.differentiable (by simp) _
  exact (hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right σ y)).fderiv

end

open MeasureTheory Set Filter Topology in
open scoped ContDiff Real in
/-- If `φ : ℝ³ → ℝ` is smooth, then for all `y`, `u`, `w` in `ℝ³`,
`fderiv ℝ (fun x => fderiv ℝ φ x u) y w = fderiv ℝ (fun x => fderiv ℝ φ x w) y u`. Both sides
are values of the second derivative of `φ` at `y`, which is symmetric. -/
theorem mixed3 {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (y u w : Space) :
    fderiv ℝ (fun x => fderiv ℝ φ x u) y w = fderiv ℝ (fun x => fderiv ℝ φ x w) y u := by
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).differentiable (by simp)
  have e : ∀ u', fderiv ℝ (fun x => fderiv ℝ φ x u') y = (fderiv ℝ (fderiv ℝ φ) y).flip u' := by
    intro u'
    rw [fderiv_clm_apply (hd y) (differentiableAt_const u')]
    simp
  rw [e, e]
  simp only [ContinuousLinearMap.flip_apply]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) w u

section

open MeasureTheory Set Real
open scoped ContDiff

/-- A smooth map `f : ℝ³ → ℝ³` is `C¹`. -/
theorem contDiff_one {f : Space → Space} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 1 f :=
  hf.of_le (mod_cast le_top)

/-- For a linear isometry `R` of `ℝ³`, a differentiable `φ : ℝ³ → ℝ` and every `y`,
`gradientAt (fun z => φ (R.symm z)) y = R (gradientAt φ (R.symm y))`. By the chain rule, and
because `R` preserves the inner product. -/
theorem gradientAt_pushForward (R : Space ≃ₗᵢ[ℝ] Space) {φ : Space → ℝ}
    (hφ : Differentiable ℝ φ) (y : Space) :
    gradientAt (fun z => φ (R.symm z)) y = R (gradientAt φ (R.symm y)) := by
  have hd : ∀ v, fderiv ℝ (fun z => φ (R.symm z)) y v = fderiv ℝ φ (R.symm y) (R.symm v) := by
    intro v
    have h2 : HasFDerivAt (fun z => φ (R.symm z)) ((fderiv ℝ φ (R.symm y)).comp
        ((R.symm.toContinuousLinearEquiv : Space ≃L[ℝ] Space) : Space →L[ℝ] Space)) y :=
      (hφ (R.symm y)).hasFDerivAt.comp y (R.symm.toContinuousLinearEquiv).hasFDerivAt
    rw [h2.fderiv]
    rfl
  simp only [gradientAt, hd]
  have hg : ∀ i, fderiv ℝ φ (R.symm y) (R.symm (Breakdown.unitVector i)) =
      (R (∑ j : Fin 3, fderiv ℝ φ (R.symm y) (Breakdown.unitVector j) • Breakdown.unitVector j)) i := by
    intro i
    rw [apply_eq_inner, ← R.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    simp [Breakdown.unitVector, EuclideanSpace.inner_single_right]
  simp only [hg]
  exact (vec_expand _).symm

end

section

open MeasureTheory Set Real
open scoped ContDiff ENNReal

/-- If `f : ℝ³ → ℝ` is smooth (`ContDiff ℝ ∞ f`), then its derivative `fderiv ℝ f`, a map from `ℝ³`
to the continuous linear maps from `ℝ³` to `ℝ`, is smooth. -/
theorem contDiff_fderiv_of_smooth {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fderiv ℝ f) :=
  (contDiff_infty_iff_fderiv.1 hf).2

/-- If `h : ℝ³ → ℝ` is smooth with compact support, then for every vector `a`,
`∫ x, fderiv ℝ h x a = 0`. By integration by parts against the constant function one. -/
theorem ibp_integral_fderiv_eq_zero {h : Space → ℝ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (a : Space) : ∫ x, fderiv ℝ h x a = 0 := by
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Space => (1 : ℝ)) (g := h) (v := a) ?_ ?_ ?_ ?_ ?_
  · simpa using key
  · simp
  · simp only [one_mul]
    exact ((hh.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] ℝ => L a) (by simp))
  · simpa using hh.continuous.integrable_of_hasCompactSupport hc
  · intro x _
    exact differentiableAt_const _
  · intro x _
    exact (hh.differentiable (by simp)) x

/-- Let `f : ℝ³ → F` with `F` a real normed space. If `f` is smooth, then for every vector `e` the
directional derivative `y ↦ fderiv ℝ f y e` is smooth. -/
theorem contDiff_partial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space → F} (hf : ContDiff ℝ ∞ f) (e : Space) : ContDiff ℝ ∞ (fun y => fderiv ℝ f y e) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Let `g : ℝ × ℝ³ → E` with `E` a real normed space. If `g` is differentiable at `(t, x)`, then
`τ ↦ g (τ, x)` has the derivative `fderiv ℝ g (t, x) (1, 0)` at `t`. By the chain rule along
`τ ↦ (τ, x)`. -/
theorem hasDerivAt_slice_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × Space → E} {t : ℝ} {x : Space} (hg : DifferentiableAt ℝ g (t, x)) :
    HasDerivAt (fun τ => g (τ, x)) (fderiv ℝ g (t, x) (1, 0)) t := by
  have h : HasFDerivAt (fun τ : ℝ => g (τ, x))
      ((fderiv ℝ g (t, x)).comp (ContinuousLinearMap.inl ℝ ℝ Space)) t :=
    hg.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)
  simpa using h.hasDerivAt

/-- At every `z ≠ 0` of `ℝ³` the norm `w ↦ ‖w‖` has the derivative `‖z‖⁻¹ • innerSL ℝ z`, the map
`v ↦ ⟪z, v⟫ / ‖z‖`. The norm is the square root of `‖w‖ ^ 2`, whose derivative at `z` is
`2 • innerSL ℝ z`. -/
theorem hasFDerivAt_norm_of_ne {z : Breakdown.Space} (hz : z ≠ 0) :
    HasFDerivAt (fun w : Breakdown.Space => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (pow_ne_zero 2 hr)
  have hf : (fun w : Breakdown.Space => √(‖w‖ ^ 2)) = fun w => ‖w‖ :=
    funext fun w => Real.sqrt_sq (norm_nonneg w)
  rw [hf, Real.sqrt_sq (norm_nonneg z)] at h
  refine h.congr_fderiv ?_
  rw [two_smul, smul_add, ← add_smul]
  congr 1
  field_simp
  ring

/-- If the curve `g : ℝ → ℝ³` is differentiable at `t / ν`, then for every real `c` the curve
`τ ↦ c • g (τ / ν)` has the derivative `c • (1 / ν) • deriv g (t / ν)` at `t`. By the chain
rule. -/
theorem hasDerivAt_rescale_time {g : ℝ → Space} {ν t : ℝ}
    (hg : DifferentiableAt ℝ g (t / ν)) (c : ℝ) :
    HasDerivAt (fun τ => c • g (τ / ν)) (c • (1 / ν) • deriv g (t / ν)) t := by
  have hh : HasDerivAt (fun τ : ℝ => τ / ν) (1 / ν) t := (hasDerivAt_id' t).div_const ν
  exact (hg.hasDerivAt.scomp t hh).const_smul c

/-- Let `f : ℝ → ℝ³ → F` with `F` a real normed space. If `(t, x) ↦ f t x` is smooth on
`[0, ∞) × ℝ³`, `0 < ν` and `c` is real, then `(t, x) ↦ c • f (t / ν) x` is smooth on
`[0, ∞) × ℝ³`. The map `(t, x) ↦ (t / ν, x)` is smooth and maps this set into itself. -/
theorem contDiffOn_rescale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Breakdown.Space → F}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Breakdown.Space => f z.1 z.2) (Ici 0 ×ˢ univ))
    {ν : ℝ} (hν : 0 < ν) (c : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Breakdown.Space => c • f (z.1 / ν) z.2) (Ici 0 ×ˢ univ) := by
  have hL : ContDiff ℝ ∞ (fun z : ℝ × Breakdown.Space => (z.1 / ν, z.2)) :=
    (contDiff_fst.div_const ν).prodMk contDiff_snd
  have hmaps : MapsTo (fun z : ℝ × Breakdown.Space => (z.1 / ν, z.2)) (Ici 0 ×ˢ univ) (Ici 0 ×ˢ univ) :=
    fun z hz => ⟨div_nonneg (mem_Ici.mp (mem_prod.mp hz).1) hν.le, mem_univ _⟩
  exact (hf.comp hL.contDiffOn hmaps).const_smul c

/-- If the vector field `v` on `ℝ³` is differentiable at `x`, then for every real `c`,
`advectionAt (fun y => c • v y) x = (c * c) • advectionAt v x`. -/
theorem advectionAt_const_smul {v : Space → Space} {x : Space}
    (hv : DifferentiableAt ℝ v x) (c : ℝ) :
    advectionAt (fun y => c • v y) x = (c * c) • advectionAt v x := by
  simp [advectionAt, fderiv_fun_const_smul hv, map_smul, smul_smul]

/-- Let `f : ℝ → ℝ³ → F` with `F` a real normed space. If `(t, x) ↦ f t x` is smooth on
`[0, ∞) × ℝ³`, then for every `s > 0` and every `x` the function `τ ↦ f τ x` is differentiable
at `s`. Since `s > 0`, the set `[0, ∞) × ℝ³` is a neighbourhood of `(s, x)`. -/
theorem differentiableAt_time_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → Breakdown.Space → F}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Breakdown.Space => f z.1 z.2) (Ici 0 ×ˢ univ))
    {s : ℝ} (hs : 0 < s) (x : Breakdown.Space) : DifferentiableAt ℝ (fun τ => f τ x) s := by
  have hmem : Ici (0 : ℝ) ×ˢ (univ : Set Breakdown.Space) ∈ nhds (s, x) :=
    prod_mem_nhds (Ici_mem_nhds hs) Filter.univ_mem
  have h1 : DifferentiableAt ℝ (fun z : ℝ × Breakdown.Space => f z.1 z.2) (s, x) :=
    (hf.contDiffAt hmem).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun τ : ℝ => (τ, x)) s :=
    differentiableAt_id.prodMk (differentiableAt_const x)
  exact h1.comp s h2

end

open MeasureTheory Set Real in
open scoped ContDiff ENNReal NNReal in
/-- There is a constant `S ≥ 0` such that every `C¹` vector field `u` on `ℝ³` with compact support
satisfies `eLpNorm u 6 volume ≤ S * eLpNorm (fderiv ℝ u) 2 volume`: the `L⁶` norm is bounded by
the `L²` norm of the derivative. This is the Gagliardo-Nirenberg-Sobolev inequality of Mathlib
in dimension three, where `1 / 6 = 1 / 2 - 1 / 3`. -/
theorem hs_space : ∃ S : ℝ≥0, ∀ u : Space → Space, ContDiff ℝ 1 u →
    HasCompactSupport u →
      eLpNorm u (6 : ℝ≥0) volume ≤ S * eLpNorm (fderiv ℝ u) (2 : ℝ≥0) volume := by
  refine ⟨_, fun u hu hc => eLpNorm_le_eLpNorm_fderiv_of_eq (μ := volume) hu hc ?_ ?_ ?_⟩
  · norm_num
  · rw [finrank_euclideanSpace_fin]; norm_num
  · rw [finrank_euclideanSpace_fin]; norm_num

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

/-- For a smooth `g : ℝ³ → ℝ³` and vectors `x`, `u`, `v`, the derivative at `x` in the direction `u`
of `y ↦ fderiv ℝ g y v` is the second derivative `fderiv ℝ (fderiv ℝ g) x u v`. The map
`fderiv ℝ g` is differentiable and the evaluation at `v` is linear. -/
theorem fderiv_dir_eq {g : Space → Space} (hg : ContDiff ℝ ∞ g) (x u v : Space) :
    fderiv ℝ (fun y => fderiv ℝ g y v) x u = fderiv ℝ (fderiv ℝ g) x u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((contDiff_infty_iff_fderiv.1 hg).2.differentiable (by simp)) x
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- For a differentiable `f : ℝ³ → ℝ³`, a real `s` and a point `y`, the field `y ↦ s • f (s • y)`
has derivative `(s * s) • fderiv ℝ f (s • y)` at `y`. By the chain rule. -/
theorem hasFDerivAt_scaled {f : Breakdown.Space → Breakdown.Space} (hf : Differentiable ℝ f) (s : ℝ) (y : Breakdown.Space) :
    HasFDerivAt (fun y => s • f (s • y)) ((s * s) • fderiv ℝ f (s • y)) y := by
  have h := ((hf (s • y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul s)).const_smul s
  have e : s • (fderiv ℝ f (s • y)).comp (s • ContinuousLinearMap.id ℝ Breakdown.Space) =
      (s * s) • fderiv ℝ f (s • y) := by
    ext v
    simp [smul_smul]
  rw [e] at h
  exact h

/-- For a differentiable `f : ℝ³ → ℝ³`, a point `a`, a real `r` and vectors `y`, `v`, the derivative
of `y ↦ r • f (a + r • y)` at `y` in the direction `v` is `(r * r) • fderiv ℝ f (a + r • y) v`.
By the chain rule. -/
theorem fderiv_affine_apply {f : Breakdown.Space → Breakdown.Space} (hf : Differentiable ℝ f) (a : Breakdown.Space) (r : ℝ)
    (y v : Breakdown.Space) :
    fderiv ℝ (fun y : Breakdown.Space => r • f (a + r • y)) y v = (r * r) • fderiv ℝ f (a + r • y) v := by
  have h1 : HasFDerivAt (fun y : Breakdown.Space => a + r • y) (r • ContinuousLinearMap.id ℝ Breakdown.Space) y :=
    ((hasFDerivAt_id y).const_smul r).const_add a
  have h2 : HasFDerivAt (fun y : Breakdown.Space => r • f (a + r • y))
      (r • (fderiv ℝ f (a + r • y)).comp (r • ContinuousLinearMap.id ℝ Breakdown.Space)) y :=
    ((hf (a + r • y)).hasFDerivAt.comp y h1).const_smul r
  rw [h2.fderiv]
  simp [smul_smul]

/-- For a differentiable `f : ℝ³ → ℝ³`, a point `a`, a real `r` and a point `y`, the derivative of
`y ↦ r • f (a + r • y)` at `y` is `(r * r) • fderiv ℝ f (a + r • y)`. By the chain rule. -/
theorem fderiv_affine {f : Breakdown.Space → Breakdown.Space} (hf : Differentiable ℝ f) (a : Breakdown.Space) (r : ℝ) (y : Breakdown.Space) :
    fderiv ℝ (fun y : Breakdown.Space => r • f (a + r • y)) y = (r * r) • fderiv ℝ f (a + r • y) := by
  have h1 : HasFDerivAt (fun y : Breakdown.Space => a + r • y) (r • ContinuousLinearMap.id ℝ Breakdown.Space) y :=
    ((hasFDerivAt_id y).const_smul r).const_add a
  have h2 : HasFDerivAt (fun y : Breakdown.Space => r • f (a + r • y))
      (r • (fderiv ℝ f (a + r • y)).comp (r • ContinuousLinearMap.id ℝ Breakdown.Space)) y :=
    ((hf (a + r • y)).hasFDerivAt.comp y h1).const_smul r
  rw [h2.fderiv]
  ext v
  simp [smul_smul]

/-- For three differentiable fields `h i : ℝ³ → ℝ³` and vectors `y`, `v`, the derivative at `y` in
the direction `v` of the scalar function `z ↦ ∑ i, h i z i` is `∑ i, fderiv ℝ (h i) y v i`, the
sum over `i` of the coordinate `i` of the derivative of `h i`. -/
theorem fderiv_sum_comp (h : Fin 3 → Space → Space) (hh : ∀ i, Differentiable ℝ (h i))
    (y v : Space) :
    fderiv ℝ (fun z => ∑ i : Fin 3, h i z i) y v = ∑ i : Fin 3, fderiv ℝ (h i) y v i := by
  have hd : HasFDerivAt (fun z => ∑ i : Fin 3, h i z i)
      (∑ i : Fin 3, (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (fderiv ℝ (h i) y)) y := by
    exact HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp y ((hh i) y).hasFDerivAt)
  rw [hd.fderiv]
  simp

/-- If `h : ℝ³ → ℝ³` is smooth, then for every vector `v` the directional derivative
`y ↦ fderiv ℝ h y v` is smooth. -/
theorem smooth_dir {h : Space → Space} (hh : ContDiff ℝ ∞ h) (v : Space) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ h y v) :=
  (hh.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

/-- If `f : ℝ³ → ℝ³` is differentiable, then for every real `r` and all `y`, `v` in `ℝ³`,
`fderiv ℝ (fun z => r • f (r • z)) y v = (r * r) • fderiv ℝ f (r • y) v`. By the chain rule. -/
theorem fderiv_dilate {f : Breakdown.Space → Breakdown.Space} (hf : Differentiable ℝ f) (r : ℝ) (y v : Breakdown.Space) :
    fderiv ℝ (fun z => r • f (r • z)) y v = (r * r) • fderiv ℝ f (r • y) v := by
  have h1 : HasFDerivAt (fun z : Breakdown.Space => r • z) (r • ContinuousLinearMap.id ℝ Breakdown.Space) y :=
    (hasFDerivAt_id y).const_smul r
  have h2 : HasFDerivAt (fun z => r • f (r • z)) _ y := ((hf (r • y)).hasFDerivAt.comp y h1).const_smul r
  rw [h2.fderiv]
  simp [smul_smul]

/-- If `N : ℝ³ → ℝ³` is differentiable, then for all reals `c`, `b` and all `y`, `v` in `ℝ³`,
`fderiv ℝ (fun z => c • N (b • z)) y v = (c * b) • fderiv ℝ N (b • y) v`. By the chain rule. -/
theorem fderiv_scaled {N : Breakdown.Space → Breakdown.Space} (hN : Differentiable ℝ N) (c b : ℝ) (y v : Breakdown.Space) :
    fderiv ℝ (fun z : Breakdown.Space => c • N (b • z)) y v = (c * b) • fderiv ℝ N (b • y) v := by
  have h : HasFDerivAt (fun z : Breakdown.Space => c • N (b • z))
      (c • ((fderiv ℝ N (b • y)).comp (b • ContinuousLinearMap.id ℝ Breakdown.Space))) y :=
    ((hN (b • y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul b)).const_smul c
  rw [h.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul]

end

open MeasureTheory Set Real in
open scoped ENNReal ContDiff FourierTransform SchwartzMap in
/-- If `P : ℝ³ → ℝ` is smooth, then its gradient `gradientAt P` is continuous. The derivative of
`P` is continuous and the sum is finite. -/
theorem continuous_gradientAt {P : Space → ℝ} (hP : ContDiff ℝ ∞ P) : Continuous (gradientAt P) := by
  have hD := hP.continuous_fderiv (by simp)
  unfold gradientAt
  exact continuous_finsetSum _ fun i _ => (hD.clm_apply continuous_const).smul continuous_const

open MeasureTheory Set Real in
open scoped ENNReal ContDiff SchwartzMap FourierTransform LineDeriv in
/-- For a smooth `φ : ℝ³ → ℝ³` and vectors `x`, `v`, the second iterated derivative of `φ` at `x`
applied to `(v, v)` equals the derivative at `x` in the direction `v` of `y ↦ fderiv ℝ φ y v`. -/
theorem iteratedFDeriv_two_eq_fderiv_apply {φ : Space → Space} (hφ : ContDiff ℝ ∞ φ) (x v : Space) :
    iteratedFDeriv ℝ 2 φ x ![v, v] = fderiv ℝ (fun y => fderiv ℝ φ y v) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).differentiable (by simp) x
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const v)]
  simp

section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal Topology

/-- If the vector field `ψ` on `ℝ³` is smooth, then its divergence `divergenceAt ψ` is smooth. The
divergence is a finite sum of coordinates of directional derivatives of `ψ`. -/
theorem contDiff_divergence_field {ψ : Space → Space} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (Breakdown.divergenceAt ψ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (m := ∞) le_rfl
  have e : Breakdown.divergenceAt ψ = fun x => ∑ i : Fin 3,
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ) (fderiv ℝ ψ x (unitVector i)) := by
    funext x; simp [Breakdown.divergenceAt]
  rw [e]
  exact ContDiff.sum fun i _ => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
    (hd.clm_apply contDiff_const)

/-- If `(t, x) ↦ f t x` is real-valued and smooth on `[0, T] × ℝ³` and `τ ∈ [0, T]`, then for all
`x`, `w` in `ℝ³`, `fderiv ℝ (f τ) x w` is the derivative of the joint map within `[0, T] × ℝ³`
at `(τ, x)`, applied to `(0, w)`. By the chain rule along `y ↦ (τ, y)`, which maps `ℝ³` into
the set. -/
theorem fderiv_slice_eq_fderivWithin {T : ℝ} {f : ℝ → Breakdown.Space → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Breakdown.Space => f z.1 z.2) (Icc 0 T ×ˢ univ)) {τ : ℝ}
    (hτ : τ ∈ Icc 0 T) (x w : Breakdown.Space) :
    fderiv ℝ (f τ) x w =
      fderivWithin ℝ (fun z : ℝ × Breakdown.Space => f z.1 z.2) (Icc 0 T ×ˢ univ) (τ, x) (0, w) := by
  have hd : DifferentiableWithinAt ℝ (fun z : ℝ × Breakdown.Space => f z.1 z.2) (Icc 0 T ×ˢ univ) (τ, x) :=
    (hf.differentiableOn (by simp)) _ ⟨hτ, mem_univ _⟩
  have hg : HasFDerivWithinAt (fun y : Breakdown.Space => (τ, y)) (ContinuousLinearMap.inr ℝ ℝ Breakdown.Space)
      univ x := (hasFDerivAt_prodMk_right τ x).hasFDerivWithinAt
  have h := hd.hasFDerivWithinAt.comp x hg (fun y _ => ⟨hτ, mem_univ y⟩)
  rw [hasFDerivWithinAt_univ] at h
  have e : f τ = (fun z : ℝ × Breakdown.Space => f z.1 z.2) ∘ fun y : Breakdown.Space => (τ, y) := rfl
  rw [e, h.fderiv]
  simp

end

section

open MeasureTheory Set Real Filter
open scoped ContDiff Topology

/-- If `h : ℝ³ → ℝ` is smooth, then for every vector `v` the directional derivative
`y ↦ fderiv ℝ h y v` is smooth. -/
theorem smooth_dir_scalar {h : Space → ℝ} (hh : ContDiff ℝ ∞ h) (v : Space) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ h y v) :=
  (hh.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

/-- If the vector field `v` on `ℝ³` is smooth, then its advection term `advectionAt v`, the map
`x ↦ fderiv ℝ v x (v x)`, is continuous. -/
theorem continuous_advectionAt {v : Space → Space} (hv : ContDiff ℝ ∞ v) :
    Continuous (advectionAt v) := by
  unfold advectionAt
  exact (hv.continuous_fderiv (by simp)).clm_apply hv.continuous

end

section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

/-- If `χ : ℝ³ → ℝ` is smooth, then its gradient `gradientAt χ` is smooth. The derivative of `χ` is
smooth and the sum is finite. -/
theorem gradient_contDiff {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (gradientAt χ) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ χ) := (contDiff_infty_iff_fderiv.1 hχ).2
  unfold gradientAt
  exact ContDiff.sum fun i _ => (hfd.clm_apply contDiff_const).smul contDiff_const

/-- Let `f : ℝ³ → E` with `E : Type` a real normed space. If `f` is smooth with compact support,
then for every `j` there is `K ≥ 0` with `‖iteratedFDeriv ℝ j f x‖ ≤ K` for every `x`. The
derivative of order `j` is continuous with compact support. -/
theorem bounded_iteratedFDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ K := by
  obtain ⟨K, hK⟩ := (hf.continuous_iteratedFDeriv (Core.natCast_le_infty j)).bounded_above_of_compact_support
    (hs.iteratedFDeriv j)
  exact ⟨max K 0, le_max_right _ _, fun x => (hK x).trans (le_max_left _ _)⟩

/-- Let `g : ℝ³ → ℝ³` be smooth and `0 ≤ s`. For all `c`, `x` in `ℝ³` and every `k`, the norm of
`iteratedFDeriv ℝ k (fun y => g (c + s • (y - c))) x` is at most
`‖iteratedFDeriv ℝ k g (c + s • (x - c))‖ * s ^ k`. The inner map is, up to translations, the
linear map `s • id`, whose norm is at most `s`. -/
theorem dilate_norm_le {g : Breakdown.Space → Breakdown.Space} (hg : ContDiff ℝ ∞ g) {s : ℝ} (hs : 0 ≤ s)
    (c x : Breakdown.Space) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => g (c + s • (y - c))) x‖ ≤
      ‖iteratedFDeriv ℝ k g (c + s • (x - c))‖ * s ^ k := by
  obtain ⟨L, hL⟩ : ∃ L : Breakdown.Space →L[ℝ] Breakdown.Space, L = s • ContinuousLinearMap.id ℝ Breakdown.Space := ⟨_, rfl⟩
  have hh : ContDiff ℝ ∞ (fun z => g (z + c)) := hg.comp (contDiff_id.add contDiff_const)
  have hfun : (fun y => g (c + s • (y - c))) = fun y => ((fun z => g (z + c)) ∘ L) (y - c) := by
    funext y
    rw [hL]
    simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply, add_comm]
  have hLn : ‖L‖ ≤ s := by
    rw [hL]
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg hs]
    exact mul_le_of_le_one_right hs ContinuousLinearMap.norm_id_le
  rw [hfun, iteratedFDeriv_comp_sub, L.iteratedFDeriv_comp_right hh _ (Core.natCast_le_infty k)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, iteratedFDeriv_comp_add_right]
  have e : L (x - c) + c = c + s • (x - c) := by
    rw [hL, smul_apply, ContinuousLinearMap.id_apply, add_comm]
  rw [e]
  gcongr

/-- If `f : ℝ³ → ℝ³` is smooth, then `sumSecondPartialsAt f`, the sum over `i` of the second
derivative of `f` taken twice in the direction `unitVector i`, is continuous. The second
derivative is continuous and the sum is finite. -/
theorem continuous_sumSecondPartialsAt {f : Space → Space} (hf : ContDiff ℝ ∞ f) :
    Continuous (sumSecondPartialsAt f) := by
  unfold sumSecondPartialsAt
  refine continuous_finsetSum _ fun i _ => ?_
  exact continuous_eval_const _ |>.comp (hf.continuous_iteratedFDeriv (by norm_cast))

end

section

open MeasureTheory Set Real Filter Topology Metric
open scoped ContDiff

/-- Let `f : ℝ → ℝ³ → E` with `E` a real normed space, and let `O` be an open subset of `ℝ × ℝ³` on
which `(t, x) ↦ f t x` is smooth. If `(t, v) ∈ O`, then `deriv (fun τ => f τ v) t` is the
derivative of the joint map at `(t, v)` applied to `(1, 0)`. By the chain rule along
`τ ↦ (τ, v)`. -/
theorem time_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Breakdown.Space → E}
    {O : Set (ℝ × Breakdown.Space)} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Breakdown.Space => f z.1 z.2) O)
    {t : ℝ} {v : Breakdown.Space} (hz : (t, v) ∈ O) :
    deriv (fun τ => f τ v) t = fderiv ℝ (fun z : ℝ × Breakdown.Space => f z.1 z.2) (t, v) (1, 0) := by
  have hd : DifferentiableAt ℝ (fun z : ℝ × Breakdown.Space => f z.1 z.2) (t, v) :=
    (hf.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
  have h := HasFDerivAt.comp (g := fun z : ℝ × Breakdown.Space => f z.1 z.2) t hd.hasFDerivAt
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) t v)
  rw [show (fun τ => f τ v) = (fun z : ℝ × Breakdown.Space => f z.1 z.2) ∘ (fun e => (e, v)) from rfl,
    h.hasDerivAt.deriv]
  rfl

end

open MeasureTheory Set Real LineDeriv FourierTransform SchwartzMap in
open scoped ENNReal ContDiff in
/-- A smooth function from `ℝ³` to a real normed space is differentiable. -/
theorem differentiable_of {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space → F} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

section

open MeasureTheory Set Real Metric Filter Topology
open scoped ContDiff ENNReal

/-- If `x` is outside the closed support `tsupport Φ` of `Φ : ℝ³ → ℝ³`, then `Φ x = 0`,
`fderiv ℝ Φ x = 0` and `iteratedFDeriv ℝ 2 Φ x = 0`. -/
theorem idt_vanish {Φ : Space → Space} {x : Space} (hx : x ∉ tsupport Φ) :
    Φ x = 0 ∧ fderiv ℝ Φ x = 0 ∧ iteratedFDeriv ℝ 2 Φ x = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx,
    Function.notMem_support.1 fun h => hx (support_iteratedFDeriv_subset 2 h)⟩

/-- A smooth function `h : ℝ³ → ℝ` is differentiable. -/
theorem differentiable_of_contDiff_infty {h : Space → ℝ} (hh : ContDiff ℝ ∞ h) : Differentiable ℝ h :=
  (contDiff_infty_iff_fderiv.1 hh).1

end

open Set Filter in
open scoped ContDiff Topology in
/-- For every `y ≠ 0` of `ℝ³` and every index `i`, the function `z ↦ z i / ‖z‖` is `C²` at `y`. -/
theorem ratio_cdAt {y : Space} (hy : y ≠ 0) (i : Fin 3) : ContDiffAt ℝ 2 (fun y : Space => y i / ‖y‖) y :=
  ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt).div (contDiffAt_norm ℝ hy) (norm_ne_zero_iff.2 hy)

open Set Filter Topology in
open scoped ContDiff in
/-- For every `q : ℝ³ → ℝ`, every `x` and every index `j`, the coordinate `j` of `gradientAt q x`
is the partial derivative `fderiv ℝ q x (unitVector j)`. -/
theorem gradientAt_apply (q : Space → ℝ) (x : Space) (j : Fin 3) :
    gradientAt q x j = fderiv ℝ q x (unitVector j) := by
  simp [gradientAt, unitVector, Pi.single_apply]

section

open scoped ContDiff

/-- If `c : ℝ³ → ℝ` and `W : ℝ³ → ℝ³` are differentiable at `y`, then
`divergenceAt (fun z => c z • W z) y = fderiv ℝ c y (W y) + c y * divergenceAt W y`. By the
product rule, with `W y` expanded in the three unit vectors. -/
theorem div_smul {c : Space → ℝ} {W : Space → Space} {y : Space} (hc : DifferentiableAt ℝ c y)
    (hW : DifferentiableAt ℝ W y) :
    divergenceAt (fun z => c z • W z) y = fderiv ℝ c y (W y) + c y * divergenceAt W y := by
  unfold divergenceAt
  rw [fderiv_fun_smul hc hW]
  have hW' : W y = ∑ i : Fin 3, (W y i) • Breakdown.unitVector i := by
    ext j
    fin_cases j <;> simp [Breakdown.unitVector, Fin.sum_univ_three]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_comm]
  congr 1
  conv_rhs => rw [hW', map_sum]
  simp [mul_comm]

/-- For every index `j` and all `y`, `w` in `ℝ³`, the derivative of the coordinate function
`z ↦ z j` at `y` in the direction `w` is `w j`. The coordinate function is linear. -/
theorem g_coord_fderiv (j : Fin 3) (y w : Breakdown.Space) : fderiv ℝ (fun z : Breakdown.Space => z j) y w = w j := by
  have h : HasFDerivAt (fun z : Breakdown.Space => z j) (EuclideanSpace.proj j : Breakdown.Space →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj j : Breakdown.Space →L[ℝ] ℝ).hasFDerivAt
  rw [h.fderiv]
  simp

/-- If the vector fields `F` and `G` on `ℝ³` are differentiable at `y`, then
`divergenceAt (fun z => F z + G z) y = divergenceAt F y + divergenceAt G y`. -/
theorem div_add {F G : Space → Space} {y : Space} (hF : DifferentiableAt ℝ F y)
    (hG : DifferentiableAt ℝ G y) :
    divergenceAt (fun z => F z + G z) y = divergenceAt F y + divergenceAt G y := by
  unfold divergenceAt
  rw [fderiv_fun_add hF hG]
  simp [Finset.sum_add_distrib]

/-- At every `y ≠ 0` of `ℝ³` the norm `z ↦ ‖z‖` has the derivative
`(1 / (2 * ‖y‖)) • (2 • innerSL ℝ y)`, where `innerSL ℝ y` is the map `w ↦ ⟪y, w⟫`. The norm is
the square root of `‖z‖ ^ 2`, whose derivative at `y` is `2 • innerSL ℝ y`. -/
theorem norm_hasFDerivAt {y : Breakdown.Space} (hy : y ≠ 0) :
    HasFDerivAt (fun z : Breakdown.Space => ‖z‖) ((1 / (2 * ‖y‖)) • (2 • innerSL ℝ y)) y := by
  have h := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).sqrt (by positivity)
  have e : (fun z : Breakdown.Space => Real.sqrt (‖z‖ ^ 2)) = fun z => ‖z‖ := funext fun z => Real.sqrt_sq (norm_nonneg z)
  rw [e, Real.sqrt_sq (norm_nonneg y)] at h
  exact h

end

end Breakdown

namespace Breakdown.Cert.Internal

open MeasureTheory Filter Set in
open scoped ContDiff ENNReal in
/-- For a `C¹` vector field `W` on `ℝ³`, the derivative `fderiv ℝ W` is a weak gradient of `W`
(`IsWeakGradient`). This is `weak_smooth`. -/
theorem isWeakGradient_of_contDiff {W : Space → Space} (hW : ContDiff ℝ 1 W) :
    IsWeakGradient W (fderiv ℝ W) := weak_smooth hW

end Breakdown.Cert.Internal

namespace Breakdown

section

open MeasureTheory
open scoped ContDiff

/-- If `y ≠ 0` in `ℝ³` and `h : ℝ → ℝ` is differentiable at `‖y‖`, then the radial function
`z ↦ h ‖z‖` is differentiable at `y`. -/
theorem radial_diff {h : ℝ → ℝ} {y : Space} (hy : y ≠ 0) (hh : DifferentiableAt ℝ h ‖y‖) :
    DifferentiableAt ℝ (fun z : Space => h ‖z‖) y :=
  (hh.hasDerivAt.comp_hasFDerivAt y (norm_hasFDerivAt hy)).differentiableAt

/-- For every `y ≠ 0` and every `w` in `ℝ³`, the derivative of the norm at `y` in the direction `w`
is `(y 0 * w 0 + y 1 * w 1 + y 2 * w 2) / ‖y‖`, the inner product of `y` and `w` divided by
`‖y‖`. -/
theorem norm_fderiv {y : Space} (hy : y ≠ 0) (w : Space) :
    fderiv ℝ (fun z : Space => ‖z‖) y w = (y 0 * w 0 + y 1 * w 1 + y 2 * w 2) / ‖y‖ := by
  rw [(norm_hasFDerivAt hy).fderiv]
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  simp [Fin.sum_univ_three, PiLp.inner_apply]
  field_simp

end

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- If `(s, x) ↦ f s x` is `C¹` on `ℝ × ℝ³` with values in a real normed space, then the derivative
in space `(s, x) ↦ fderiv ℝ (f s) x` is continuous on `ℝ × ℝ³`. It is the joint derivative,
which is continuous, composed with the inclusion of `ℝ³` into `ℝ × ℝ³`. -/
theorem joint_fderiv_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Breakdown.Space → E}
    (hf : ContDiff ℝ 1 (fun z : ℝ × Breakdown.Space => f z.1 z.2)) :
    Continuous (fun z : ℝ × Breakdown.Space => fderiv ℝ (f z.1) z.2) := by
  have h : (fun z : ℝ × Breakdown.Space => fderiv ℝ (f z.1) z.2) =
      fun z => (fderiv ℝ (fun z : ℝ × Breakdown.Space => f z.1 z.2) z).comp (ContinuousLinearMap.inr ℝ ℝ Breakdown.Space) := by
    funext z
    exact slice_fderiv hf z.1 z.2
  rw [h]
  exact (hf.continuous_fderiv one_ne_zero).clm_comp continuous_const

open MeasureTheory Filter in
open scoped ContDiff ENNReal Topology in
/-- Suppose that for every `j` the map `y ↦ (H y).flip (unitVector j)` is a weak gradient of
`y ↦ G y (unitVector j)`, and that `ψ : ℝ³ → ℝ³` is smooth with compact support. Then for all
`j`, `k`, with `e = unitVector j`, `∫ y, ψ y k * H y e e k = -∫ y, fderiv ℝ ψ y e k * G y e k`.
The weak gradient identity is tested against the coordinate `y ↦ ψ y k` in the direction `j`. -/
theorem coord_by_parts {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hw : ∀ j : Fin 3, IsWeakGradient (fun y => G y (Breakdown.unitVector j)) (fun y => (H y).flip (Breakdown.unitVector j)))
    {ψ : Space → Space} (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) (j k : Fin 3) :
    ∫ y, ψ y k * H y (Breakdown.unitVector j) (Breakdown.unitVector j) k =
      -∫ y, fderiv ℝ ψ y (Breakdown.unitVector j) k * G y (Breakdown.unitVector j) k := by
  have ht := isTestFunction_coord hψ hψs k
  have h := (hw j).2.2 _ ht j
  have hi1 : Integrable (fun y => ψ y k • (H y).flip (Breakdown.unitVector j) (Breakdown.unitVector j)) :=
    (locallyIntegrable_column (hw j).2.1 j).integrable_smul_left_of_hasCompactSupport ht.1.continuous ht.2
  have hi2 : Integrable (fun y => fderiv ℝ (fun y => ψ y k) y (Breakdown.unitVector j) • G y (Breakdown.unitVector j)) :=
    (hw j).1.integrable_smul_left_of_hasCompactSupport
      ((ht.1.continuous_fderiv (by simp)).clm_apply continuous_const) (ht.2.fderiv_apply (𝕜 := ℝ) _)
  have e1 := congrArg (fun w : Space => w k) h
  simp only [PiLp.neg_apply] at e1
  have e2 : ∫ y, (ψ y k • (H y).flip (Breakdown.unitVector j) (Breakdown.unitVector j)) k =
      (∫ y, ψ y k • (H y).flip (Breakdown.unitVector j) (Breakdown.unitVector j)) k :=
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ).integral_comp_comm hi1
  have e3 : ∫ y, (fderiv ℝ (fun y => ψ y k) y (Breakdown.unitVector j) • G y (Breakdown.unitVector j)) k =
      (∫ y, fderiv ℝ (fun y => ψ y k) y (Breakdown.unitVector j) • G y (Breakdown.unitVector j)) k :=
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ).integral_comp_comm hi2
  rw [← e2, ← e3] at e1
  simp only [PiLp.smul_apply, smul_eq_mul, ContinuousLinearMap.flip_apply,
    coord_dir hψ] at e1
  exact e1

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal in
/-- If `(s, x) ↦ f s x` is `C¹` on `ℝ × ℝ³` with values in a real normed space, then for every `σ`
and `y` the slice `f σ` is differentiable at `y`. -/
theorem joint_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : ℝ → Space → E} (hΦ : ContDiff ℝ 1 (fun z : ℝ × Space => Φ z.1 z.2))
    (σ : ℝ) (y : Space) : DifferentiableAt ℝ (Φ σ) y :=
  (joint_slice_hasFDerivAt hΦ σ y).differentiableAt

section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

/-- Let `(s, y) ↦ V s y` be `C¹` from `ℝ × ℝ³` to `ℝ³` and let `P` be real. Then the two maps
`(s, y) ↦ (1 / P) • ∂ₛV + (1 / 2) • V s y + (1 / 2) • fderiv ℝ (V s) y y`, with `∂ₛV` the time
derivative, and `(s, y) ↦ advectionAt (V s) y` are continuous. The time and space derivatives
of a jointly `C¹` map are jointly continuous. -/
theorem continuous_weak_part {P : ℝ} {V : ℝ → Breakdown.Space → Breakdown.Space}
    (hV : ContDiff ℝ 1 (fun z : ℝ × Breakdown.Space => V z.1 z.2)) :
    Continuous (fun z : ℝ × Breakdown.Space => (1 / P) • deriv (fun s => V s z.2) z.1 + (1 / 2 : ℝ) • V z.1 z.2
      + (1 / 2 : ℝ) • fderiv ℝ (V z.1) z.2 z.2) ∧
    Continuous (fun z : ℝ × Breakdown.Space => advectionAt (V z.1) z.2) := by
  have hVc : Continuous (fun z : ℝ × Breakdown.Space => V z.1 z.2) := hV.continuous
  have h1 : ContDiff ℝ 0 (fun z : ℝ × Breakdown.Space => fderiv ℝ (V z.1) z.2) :=
    contDiff_fderiv_slice hV (by rw [zero_add])
  have h1c := h1.continuous
  have ht : ContDiff ℝ 0 (fun z : ℝ × Breakdown.Space => fderiv ℝ (fun s => V s z.2) z.1) :=
    ContDiff.fderiv (f := fun (z : ℝ × Breakdown.Space) (s : ℝ) => V s z.2) (g := fun z => z.1)
      (hV.comp (contDiff_snd.prodMk contDiff_fst.snd)) contDiff_fst (by rw [zero_add])
  have htc : Continuous (fun z : ℝ × Breakdown.Space => deriv (fun s => V s z.2) z.1) :=
    ht.continuous.clm_apply continuous_const
  exact ⟨((htc.const_smul (1 / P)).add (hVc.const_smul (1 / 2 : ℝ))).add
    ((h1c.clm_apply continuous_snd).const_smul (1 / 2 : ℝ)), h1c.clm_apply hVc⟩

/-- Let `V : ℝ → ℝ³ → ℝ³` be jointly `C²`, `Q : ℝ → ℝ³ → ℝ` jointly `C¹` and `P` real. Then
`(1 / P) • ∂ₛV + (1 / 2) • V s y + (1 / 2) • fderiv ℝ (V s) y y - sumSecondPartialsAt (V s) y`
plus `advectionAt (V s) y` is continuous in `(s, y)`, with `∂ₛV` the time derivative, and so is
`gradientAt (Q s) y`. All the derivatives involved are jointly continuous. -/
theorem continuous_defect_smooth {P : ℝ} {V : ℝ → Breakdown.Space → Breakdown.Space} {Q : ℝ → Breakdown.Space → ℝ}
    (hV : ContDiff ℝ 2 (fun z : ℝ × Breakdown.Space => V z.1 z.2))
    (hQ : ContDiff ℝ 1 (fun z : ℝ × Breakdown.Space => Q z.1 z.2)) :
    Continuous (fun z : ℝ × Breakdown.Space => (1 / P) • deriv (fun s => V s z.2) z.1 + (1 / 2 : ℝ) • V z.1 z.2
      + (1 / 2 : ℝ) • fderiv ℝ (V z.1) z.2 z.2 - sumSecondPartialsAt (V z.1) z.2 + advectionAt (V z.1) z.2)
    ∧ Continuous (fun z : ℝ × Breakdown.Space => gradientAt (Q z.1) z.2) := by
  have hVc : Continuous (fun z : ℝ × Breakdown.Space => V z.1 z.2) := hV.continuous
  have h1 : ContDiff ℝ 1 (fun z : ℝ × Breakdown.Space => fderiv ℝ (V z.1) z.2) :=
    contDiff_fderiv_slice hV one_add_one_eq_two.le
  have h1c := h1.continuous
  have h2 : ContDiff ℝ 0 (fun z : ℝ × Breakdown.Space => fderiv ℝ (fun y => fderiv ℝ (V z.1) y) z.2) :=
    contDiff_fderiv_slice (V := fun (s : ℝ) y => fderiv ℝ (V s) y) h1 (by rw [zero_add])
  have h2c := h2.continuous
  have ht : ContDiff ℝ 1 (fun z : ℝ × Breakdown.Space => fderiv ℝ (fun s => V s z.2) z.1) :=
    ContDiff.fderiv (f := fun (z : ℝ × Breakdown.Space) (s : ℝ) => V s z.2) (g := fun z => z.1)
      (hV.comp (contDiff_snd.prodMk contDiff_fst.snd)) contDiff_fst one_add_one_eq_two.le
  have htc : Continuous (fun z : ℝ × Breakdown.Space => deriv (fun s => V s z.2) z.1) :=
    ht.continuous.clm_apply continuous_const
  have hssp : (fun z : ℝ × Breakdown.Space => sumSecondPartialsAt (V z.1) z.2) = fun z =>
      ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ (V z.1) y) z.2 (unitVector i) (unitVector i) := by
    funext z
    simp [sumSecondPartialsAt, iteratedFDeriv_two_apply]
  have hsspc : Continuous (fun z : ℝ × Breakdown.Space => sumSecondPartialsAt (V z.1) z.2) := by
    rw [hssp]
    exact continuous_finsetSum _ fun i _ =>
      (h2c.clm_apply continuous_const).clm_apply continuous_const
  have hq : ContDiff ℝ 0 (fun z : ℝ × Breakdown.Space => fderiv ℝ (Q z.1) z.2) :=
    contDiff_fderiv_slice hQ (by rw [zero_add])
  refine ⟨((((htc.const_smul (1 / P)).add (hVc.const_smul (1 / 2 : ℝ))).add
    ((h1c.clm_apply continuous_snd).const_smul (1 / 2 : ℝ))).sub hsspc).add (h1c.clm_apply hVc), ?_⟩
  exact continuous_finsetSum _ fun i _ =>
    (hq.continuous.clm_apply continuous_const).smul continuous_const

end

section

open MeasureTheory Set Real
open scoped ContDiff ENNReal

/-- If the three functions `h i : ℝ³ → ℝ` are smooth with compact support, then
`∫ x, ∑ i, fderiv ℝ (h i) x (unitVector i) = 0`: the integral of the divergence of the field
with components `h i` is zero. The integral of each partial derivative vanishes. -/
theorem integral_sum_fderiv_eq_zero {h : Fin 3 → Space → ℝ}
    (hs : ∀ i, ContDiff ℝ ∞ (h i)) (hc : ∀ i, HasCompactSupport (h i)) :
    ∫ x, ∑ i, fderiv ℝ (h i) x (unitVector i) = 0 := by
  have hint : ∀ i, Integrable (fun x => fderiv ℝ (h i) x (unitVector i)) := fun i =>
    (((hs i).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (((hc i).fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] ℝ => L (unitVector i)) (by simp))
  rw [integral_finsetSum _ (fun i _ => hint i)]
  simp [ibp_integral_fderiv_eq_zero (hs _) (hc _)]

/-- If `f : ℝ³ → ℝ` is smooth and `ϕ : ℝ³ → ℝ³` is continuous with compact support, then
`x ↦ ⟪gradientAt f x, ϕ x⟫` is integrable on `ℝ³`. The function is continuous and vanishes
where `ϕ` vanishes, so it has compact support. -/
theorem integrable_inner_gradientAt {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    {ϕ : Space → Space} (hϕ : Continuous ϕ) (hc : HasCompactSupport ϕ) :
    Integrable (fun x => inner ℝ (gradientAt f x) (ϕ x)) := by
  refine ((continuous_gradientAt hf).inner hϕ).integrable_of_hasCompactSupport ?_
  refine hc.mono fun x hx => ?_
  rw [Function.mem_support] at hx ⊢
  intro h
  apply hx
  simp [h]

end

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- For a differentiable `f : ℝ³ → ℝ³`, a point `a`, a real `r` and a point `y`, the divergence of
`y ↦ r • f (a + r • y)` at `y` is `(r * r) * divergenceAt f (a + r • y)`. Each of the three
terms of the divergence is multiplied by `r * r`. -/
theorem divergence_affine {f : Space → Space} (hf : Differentiable ℝ f) (a : Space) (r : ℝ)
    (y : Space) :
    divergenceAt (fun y : Space => r • f (a + r • y)) y = (r * r) * divergenceAt f (a + r • y) := by
  unfold divergenceAt
  simp_rw [fderiv_affine_apply hf a r y]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal Topology in
/-- Let `0 < T`, let `(t, x) ↦ q t x` be real-valued and smooth on `[0, T] × ℝ³`, and let
`ϕ : ℝ³ → ℝ³` be continuous with compact support. Then `t ↦ ∫ x, ⟪gradientAt (q t) x, ϕ x⟫` is
continuous on `[0, T]`. The gradient is jointly continuous on `[0, T] × ℝ³`, and the integrand
vanishes outside the compact support of `ϕ`. -/
theorem continuousOn_integral_inner_gradient {T : ℝ} (hT : 0 < T) {q : ℝ → Breakdown.Space → ℝ}
    (hq : ContDiffOn ℝ ∞ (fun z : ℝ × Breakdown.Space => q z.1 z.2) (Icc 0 T ×ˢ univ))
    {ϕ : Breakdown.Space → Breakdown.Space} (hϕ : Continuous ϕ) (hc : HasCompactSupport ϕ) :
    ContinuousOn (fun t => ∫ x, inner ℝ (gradientAt (q t) x) (ϕ x)) (Icc 0 T) := by
  have hs : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set Breakdown.Space)) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hD := hq.continuousOn_fderivWithin hs (by simp)
  have h1 : ContinuousOn (fun z : ℝ × Breakdown.Space => ∑ i : Fin 3,
      fderivWithin ℝ (fun z : ℝ × Breakdown.Space => q z.1 z.2) (Icc 0 T ×ˢ univ) z (0, unitVector i) •
        unitVector i) (Icc 0 T ×ˢ univ) :=
    continuousOn_finsetSum _ fun i _ => (hD.clm_apply continuousOn_const).smul continuousOn_const
  have hG : ContinuousOn (fun z : ℝ × Breakdown.Space => gradientAt (q z.1) z.2) (Icc 0 T ×ˢ univ) := by
    refine h1.congr fun z hz => ?_
    simp only [gradientAt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_slice_eq_fderivWithin hq hz.1]
  refine continuousOn_integral_of_compact_support (f := fun t x => inner ℝ (gradientAt (q t) x) (ϕ x))
    hc.isCompact (hG.inner (hϕ.comp continuous_snd).continuousOn) ?_
  intro t x _ hx
  simp [image_eq_zero_of_notMem_tsupport hx]

section

open MeasureTheory
open scoped ContDiff

/-- If `y ≠ 0` in `ℝ³` and `h : ℝ → ℝ` is differentiable at `‖y‖`, then for every `w` the
derivative of `z ↦ h ‖z‖` at `y` in the direction `w` is
`deriv h ‖y‖ * ((y 0 * w 0 + y 1 * w 1 + y 2 * w 2) / ‖y‖)`. By the chain rule with the norm. -/
theorem radial_fderiv {h : ℝ → ℝ} {y : Space} (hy : y ≠ 0) (hh : DifferentiableAt ℝ h ‖y‖) (w : Space) :
    fderiv ℝ (fun z : Space => h ‖z‖) y w = deriv h ‖y‖ * ((y 0 * w 0 + y 1 * w 1 + y 2 * w 2) / ‖y‖) := by
  have hc := hh.hasDerivAt.comp_hasFDerivAt y (norm_hasFDerivAt hy)
  rw [show (fun z : Space => h ‖z‖) = h ∘ fun z => ‖z‖ from rfl, hc.fderiv, ← norm_fderiv hy w,
    (norm_hasFDerivAt hy).fderiv]
  simp

/-- At every `y ≠ 0` of `ℝ³` the function `z ↦ ‖z‖⁻¹` is differentiable. -/
theorem inv_diff {y : Space} (hy : y ≠ 0) : DifferentiableAt ℝ (fun z : Space => ‖z‖⁻¹) y :=
  radial_diff (h := fun u => u⁻¹) hy (differentiableAt_inv (norm_ne_zero_iff.2 hy))

end

open MeasureTheory Set Real Metric Filter Topology in
open scoped ContDiff ENNReal in
/-- Let `w` and `Φ` be smooth vector fields on `ℝ³`, with `divergenceAt w x = 0` at every `x` and
`Φ` of compact support. Then `∫ x, ⟪advectionAt w x, Φ x⟫` equals
`-∫ x, ∑ i, ∑ j, w x i * w x j * fderiv ℝ Φ x (unitVector i) j`. The left integrand plus the
double sum is the divergence of the compactly supported field `⟪w, Φ⟫ • w`, of integral zero. -/
theorem advection_identity {w Φ : Breakdown.Space → Breakdown.Space} (hw : ContDiff ℝ ∞ w)
    (hdiv : ∀ x, divergenceAt w x = 0) (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    ∫ x, inner ℝ (Breakdown.advectionAt w x) (Φ x) =
      -∫ x, ∑ i, ∑ j, w x i * w x j * fderiv ℝ Φ x (Breakdown.unitVector i) j := by
  set h : Fin 3 → Breakdown.Space → ℝ := fun i y => w y i * inner ℝ (w y) (Φ y) with hh
  have hhs : ∀ i, ContDiff ℝ ∞ (h i) := fun i =>
    (coord_smooth hw i).mul (hw.inner ℝ hΦ)
  have hhc : ∀ i, HasCompactSupport (h i) := fun i => HasCompactSupport.intro hc fun x hx => by
    simp [hh, (idt_vanish hx).1]
  have hadv : ∀ x, inner ℝ (Breakdown.advectionAt w x) (Φ x) =
      ∑ i, w x i * inner ℝ (fderiv ℝ w x (Breakdown.unitVector i)) (Φ x) := by
    intro x
    have e : Breakdown.advectionAt w x = ∑ i, w x i • fderiv ℝ w x (Breakdown.unitVector i) := by
      unfold Breakdown.advectionAt
      conv_lhs => rw [← sum_coord (w x)]
      simp [map_sum, map_smul]
    rw [e, sum_inner]
    exact Finset.sum_congr rfl fun i _ => real_inner_smul_left _ _ _
  have hpt : ∀ x, inner ℝ (Breakdown.advectionAt w x) (Φ x) +
      ∑ i, w x i * inner ℝ (w x) (fderiv ℝ Φ x (Breakdown.unitVector i)) =
      ∑ i, fderiv ℝ (h i) x (Breakdown.unitVector i) := by
    intro x
    have hd : ∀ i, fderiv ℝ (h i) x (Breakdown.unitVector i) =
        w x i * (inner ℝ (w x) (fderiv ℝ Φ x (Breakdown.unitVector i)) +
          inner ℝ (fderiv ℝ w x (Breakdown.unitVector i)) (Φ x)) +
        inner ℝ (w x) (Φ x) * fderiv ℝ w x (Breakdown.unitVector i) i := by
      intro i
      have e : h i = fun y => w y i * inner ℝ (w y) (Φ y) := rfl
      rw [e, fderiv_fun_mul ((differentiable_of (coord_smooth hw i)) x)
        (((differentiable_of hw) x).inner ℝ ((differentiable_of hΦ) x))]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [fderiv_inner_apply ℝ ((differentiable_of hw) x) ((differentiable_of hΦ) x),
        coord_dir hw i x]
    simp only [hd]
    have hdv := hdiv x
    unfold divergenceAt at hdv
    rw [hadv]
    have e2 : ∑ i, inner ℝ (w x) (Φ x) * fderiv ℝ w x (Breakdown.unitVector i) i = 0 := by
      rw [← Finset.mul_sum, hdv, mul_zero]
    rw [Finset.sum_add_distrib, e2, add_zero]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  have hadvc : Continuous (Breakdown.advectionAt w) :=
    ((contDiff_infty_iff_fderiv.1 hw).2.continuous).clm_apply hw.continuous
  have hI1 : Integrable (fun x => inner ℝ (Breakdown.advectionAt w x) (Φ x)) :=
    idt_integrable (hadvc.inner hΦ.continuous) hc fun x hx => by simp [(idt_vanish hx).1]
  have hI2 : Integrable (fun x => ∑ i, w x i * inner ℝ (w x) (fderiv ℝ Φ x (Breakdown.unitVector i))) :=
    idt_integrable (continuous_finsetSum _ fun i _ =>
      (continuous_component hw.continuous i).mul
        (hw.continuous.inner (contDiff_partial hΦ _).continuous)) hc fun x hx => by
      simp [(idt_vanish hx).2.1]
  have h1 : ∫ x, (inner ℝ (Breakdown.advectionAt w x) (Φ x) +
      ∑ i, w x i * inner ℝ (w x) (fderiv ℝ Φ x (Breakdown.unitVector i))) = 0 := by
    rw [show (fun x => inner ℝ (Breakdown.advectionAt w x) (Φ x) +
      ∑ i, w x i * inner ℝ (w x) (fderiv ℝ Φ x (Breakdown.unitVector i))) =
      fun x => ∑ i, fderiv ℝ (h i) x (Breakdown.unitVector i) from funext hpt]
    exact integral_sum_fderiv_eq_zero hhs hhc
  rw [integral_add hI1 hI2] at h1
  have e3 : (fun x => ∑ i, w x i * inner ℝ (w x) (fderiv ℝ Φ x (Breakdown.unitVector i))) =
      fun x => ∑ i, ∑ j, w x i * w x j * fderiv ℝ Φ x (Breakdown.unitVector i) j := by
    funext x
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [e3] at h1
  linarith

open MeasureTheory in
open scoped ContDiff in
/-- For every `y ≠ 0` and every `w` in `ℝ³`, the derivative of `z ↦ ‖z‖⁻¹` at `y` in the direction
`w` is `-((y 0 * w 0 + y 1 * w 1 + y 2 * w 2) / ‖y‖ ^ 3)`. This is the radial chain rule with
`h u = u⁻¹`. -/
theorem inv_fderiv {y : Space} (hy : y ≠ 0) (w : Space) :
    fderiv ℝ (fun z : Space => ‖z‖⁻¹) y w = -((y 0 * w 0 + y 1 * w 1 + y 2 * w 2) / ‖y‖ ^ 3) := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  rw [radial_fderiv (h := fun u => u⁻¹) hy (differentiableAt_inv hn) w, deriv_inv]
  field_simp

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- For a smooth `Φ : ℝ³ → ℝ³`, the sum of the second partial derivatives is the sum of the
derivatives of the first partial derivatives:
`sumSecondPartialsAt Φ y = ∑ i, fderiv ℝ (fun z => fderiv ℝ Φ z (unitVector i)) y (unitVector i)`.
-/
theorem ssp_eq {Φ : Space → Space} (hΦ : ContDiff ℝ ∞ Φ) (y : Space) :
    sumSecondPartialsAt Φ y = ∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ Φ z (unitVector i)) y (unitVector i) := by
  unfold sumSecondPartialsAt
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ Φ) y :=
    ((hΦ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

open MeasureTheory Set Filter in
open scoped ENNReal ContDiff Topology in
/-- For a smooth `φ : ℝ³ → ℝ³` with compact support and every `h` in `ℝ³`, the squared `L²` distance
of `φ` and its translate by `h` is at most `‖h‖ ^ 2` times the integral of
`∑ i, ‖fderiv ℝ φ y (unitVector i)‖ ^ 2`. -/
theorem translation_bound {φ : Breakdown.Space → Breakdown.Space} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (h : Breakdown.Space) :
    ∫⁻ y, ENNReal.ofReal (‖φ (y + h) - φ y‖ ^ 2) ≤
      ENNReal.ofReal (‖h‖ ^ 2 * ∫ y, ∑ i : Fin 3, ‖fderiv ℝ φ y (unitVector i)‖ ^ 2) := by
  have hD : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  set k : Breakdown.Space → ℝ := fun y => ∑ i : Fin 3, ‖fderiv ℝ φ y (unitVector i)‖ ^ 2 with hk_def
  have hk : Continuous k :=
    continuous_finsetSum _ fun i _ => (hD.clm_apply continuous_const).norm.pow 2
  have hks : HasCompactSupport k := by
    have := (hs.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : Breakdown.Space →L[ℝ] Breakdown.Space => ∑ i : Fin 3, ‖L (unitVector i)‖ ^ 2) (by simp)
    exact this
  have hki : Integrable k := hk.integrable_of_hasCompactSupport hks
  set F : Breakdown.Space → ℝ → ℝ := fun y t => ‖fderiv ℝ φ (y + t • h) h‖ ^ 2 with hF_def
  have hFc : Continuous (Function.uncurry F) :=
    ((hD.comp (continuous_fst.add (continuous_snd.smul continuous_const))).clm_apply
      continuous_const).norm.pow 2
  have hpt : ∀ y, ENNReal.ofReal (‖φ (y + h) - φ y‖ ^ 2) ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (F y t) := by
    intro y
    have hcy : Continuous (fun t : ℝ => fderiv ℝ φ (y + t • h) h) :=
      (hD.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const
    have h1 := norm_intervalIntegral_sq_le hcy
    rw [← sub_eq_intervalIntegral hφ y h, intervalIntegral.integral_of_le zero_le_one] at h1
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · exact ENNReal.ofReal_le_ofReal h1
    · exact (hcy.norm.pow 2).integrableOn_Ioc
    · exact ae_of_all _ fun t => sq_nonneg _
  calc ∫⁻ y, ENNReal.ofReal (‖φ (y + h) - φ y‖ ^ 2)
      ≤ ∫⁻ y, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (F y t) := lintegral_mono hpt
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (F y t) :=
        lintegral_lintegral_swap (ENNReal.continuous_ofReal.comp hFc).measurable.aemeasurable
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖fderiv ℝ φ y h‖ ^ 2) := by
        congr 1
        funext t
        exact lintegral_add_right_eq_self (fun y => ENNReal.ofReal (‖fderiv ℝ φ y h‖ ^ 2)) (t • h)
    _ = ∫⁻ y, ENNReal.ofReal (‖fderiv ℝ φ y h‖ ^ 2) := by
        rw [setLIntegral_const, Real.volume_Ioc]
        simp
    _ ≤ ∫⁻ y, ENNReal.ofReal (‖h‖ ^ 2 * k y) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (norm_clm_apply_sq_le _ _)
    _ = ENNReal.ofReal (‖h‖ ^ 2 * ∫ y, k y) := by
        rw [← integral_const_mul]
        exact (ofReal_integral_eq_lintegral_ofReal (hki.const_mul _)
          (ae_of_all _ fun y => mul_nonneg (sq_nonneg _)
            (Finset.sum_nonneg fun i _ => sq_nonneg _))).symm

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- The partial derivative of `f : ℝ³ → ℝ` in the coordinate `j`:
`partialOf j f y = fderiv ℝ f y (unitVector j)`. -/
def partialOf (j : Fin 3) (f : Space → ℝ) : Space → ℝ := fun y => fderiv ℝ f y (unitVector j)

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- The partial derivative `partialOf j f` of a smooth `f : ℝ³ → ℝ` is smooth. -/
theorem contDiff_partialOf {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    ContDiff ℝ ∞ (partialOf j f) :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const

open MeasureTheory Set Real in
open scoped ContDiff ENNReal in
/-- The derivative of `f : ℝ³ → ℝ` in the direction `a`: `dirDeriv a f z = fderiv ℝ f z a`. -/
def dirDeriv (a : Space) (f : Space → ℝ) : Space → ℝ := fun z => fderiv ℝ f z a

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

section

open MeasureTheory Set Real
open scoped ContDiff ENNReal

/-- The derivative in a direction `a` of a sum of three smooth functions is the sum of their
derivatives in that direction. -/
theorem dirDeriv_sum {f : Fin 3 → Space → ℝ} (hf : ∀ k, ContDiff ℝ ∞ (f k)) (a : Space) :
    dirDeriv a (fun z => ∑ k, f k z) = fun z => ∑ k, dirDeriv a (f k) z := by
  funext z
  unfold dirDeriv
  rw [fderiv_fun_sum (fun k _ => (hf k).differentiable (by simp) z)]
  simp

/-- The product rule for the derivative in a direction `a`, for smooth `f`, `g : ℝ³ → ℝ`:
`dirDeriv a (f * g) = f * dirDeriv a g + g * dirDeriv a f`. -/
theorem dirDeriv_mul {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (a : Space) :
    dirDeriv a (fun z => f z * g z) = fun z => f z * dirDeriv a g z + g z * dirDeriv a f z := by
  funext z
  unfold dirDeriv
  rw [fderiv_fun_mul (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  simp

/-- For a smooth `f : ℝ³ → ℝ`, two derivatives in the directions `b` and then `a` give the second
derivative: `dirDeriv a (dirDeriv b f) z = fderiv ℝ (fderiv ℝ f) z a b`. -/
theorem dirDeriv_dirDeriv {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (a b : Space) (z : Space) :
    dirDeriv a (dirDeriv b f) z = fderiv ℝ (fderiv ℝ f) z a b := by
  unfold dirDeriv
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).differentiable (by simp) z
  exact fderiv_clm_comp_apply (ContinuousLinearMap.apply ℝ ℝ b) hd a

/-- For a smooth field `w` on `ℝ³`, the derivative of the coordinate `i` of `w` in the direction `a`
is the coordinate `i` of the derivative: `dirDeriv a (fun z => w z i) z = fderiv ℝ w z a i`. -/
theorem dirDeriv_component {w : Space → Space} (hw : ContDiff ℝ ∞ w) (i : Fin 3)
    (a z : Space) : dirDeriv a (fun z => w z i) z = fderiv ℝ w z a i :=
  PDE.Analysis.fderiv_coordinate (hw.differentiable (by simp) z) i a

/-- Let `F` be smooth on `(0, T) × ℝ³` with divergence zero in space at each time. Then at each time
`t` in `(0, T)` the time derivative of every coordinate of `F` is differentiable in space, and the
sum over `i` of the derivative in the direction `unitVector i` of the time derivative of the
coordinate `i` is zero: the time derivative has divergence zero. -/
theorem sum_dirDeriv_timeDeriv_eq_zero {T : ℝ} {F : ℝ × Breakdown.Space → Breakdown.Space}
    (hF : ∀ τ ∈ Ioo 0 T, ∀ y, ContDiffAt ℝ ∞ F (τ, y))
    (hdiv : ∀ τ ∈ Ioo 0 T, ∀ y, divergenceAt (fun y => F (τ, y)) y = 0)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Breakdown.Space) :
    (∀ i, DifferentiableAt ℝ (fun y => deriv (fun τ => F (τ, y)) t i) x) ∧
    ∑ i, Breakdown.dirDeriv (Breakdown.unitVector i) (fun y => deriv (fun τ => F (τ, y)) t i) x = 0 := by
  have hD : ∀ z, ContDiffAt ℝ ∞ F z → DifferentiableAt ℝ (fderiv ℝ F) z := fun z hz =>
    (hz.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).differentiableAt (by simp)
  have hte : ∀ y, deriv (fun τ => F (τ, y)) t = fderiv ℝ F (t, y) (1, 0) := fun y =>
    (hasDerivAt_slice_left ((hF t ht y).differentiableAt (by simp))).deriv
  simp only [hte]
  let ℓ : Fin 3 → (ℝ × Breakdown.Space →L[ℝ] Breakdown.Space) →L[ℝ] ℝ := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp
      (ContinuousLinearMap.apply ℝ Breakdown.Space ((1 : ℝ), (0 : Breakdown.Space)))
  have hcomp : ∀ i, DifferentiableAt ℝ (fun z => ℓ i (fderiv ℝ F z)) (t, x) := fun i =>
    (ℓ i).differentiableAt.comp (t, x) (hD _ (hF t ht x))
  have hfun : ∀ i, (fun y => fderiv ℝ F (t, y) (1, 0) i) = fun y => ℓ i (fderiv ℝ F (t, y)) :=
    fun i => rfl
  have hsym := (hF t ht x).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  refine ⟨fun i => ?_, ?_⟩
  · rw [hfun i]
    exact (hcomp i).comp x (hasFDerivAt_prodMk_right t x).differentiableAt
  have hpart : ∀ i, Breakdown.dirDeriv (Breakdown.unitVector i) (fun y => fderiv ℝ F (t, y) (1, 0) i) x =
      fderiv ℝ (fderiv ℝ F) (t, x) ((1 : ℝ), (0 : Breakdown.Space)) ((0 : ℝ), Breakdown.unitVector i) i := by
    intro i
    unfold Breakdown.dirDeriv
    rw [hfun i, partial_apply (F := fun z => ℓ i (fderiv ℝ F z)) (hcomp i),
      fderiv_clm_comp_apply (ℓ i) (hD _ (hF t ht x)), hsym]
    rfl
  simp only [hpart]
  let Λ : (ℝ × Breakdown.Space →L[ℝ] Breakdown.Space) →L[ℝ] ℝ := ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp
      (ContinuousLinearMap.apply ℝ Breakdown.Space ((0 : ℝ), Breakdown.unitVector i))
  have hΛ : ∀ φ : ℝ × Breakdown.Space →L[ℝ] Breakdown.Space, Λ φ = ∑ i, φ ((0 : ℝ), Breakdown.unitVector i) i := by
    intro φ
    simp [Λ]
  have h1 : HasDerivAt (fun τ => fderiv ℝ F (τ, x)) (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0)) t :=
    hasDerivAt_slice_left (hD _ (hF t ht x))
  have h2 := Λ.hasFDerivAt.comp_hasDerivAt t h1
  have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhds t] (Λ ∘ fun τ => fderiv ℝ F (τ, x)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    have hd := hdiv τ hτ x
    simp only [divergenceAt] at hd
    simp only [Function.comp_apply, hΛ]
    refine Eq.symm (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hd)
    rw [partial_apply ((hF τ hτ x).differentiableAt (by simp))]
  have h3 := (h2.congr_of_eventuallyEq hev).unique (hasDerivAt_const t (0 : ℝ))
  rw [hΛ] at h3
  exact h3

/-- The derivative `dirDeriv a f` of a smooth `f : ℝ³ → ℝ` in a direction `a` is smooth. -/
theorem contDiff_dirDeriv {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (a : Space) :
    ContDiff ℝ ∞ (dirDeriv a f) :=
  (hf.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

end

section

open MeasureTheory Set Real
open scoped ContDiff ENNReal

/-- Derivatives of a smooth `f : ℝ³ → ℝ` in two directions commute:
`dirDeriv u (dirDeriv v f) = dirDeriv v (dirDeriv u f)`. -/
theorem dirDeriv_dirDeriv_comm {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (u v : Space) :
    dirDeriv u (dirDeriv v f) = dirDeriv v (dirDeriv u f) := by
  funext x
  rw [dirDeriv_dirDeriv hf, dirDeriv_dirDeriv hf]
  exact hf.contDiffAt.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out) u v

/-- The divergence of a smooth field `w` on `ℝ³` is the sum of the derivatives of its coordinates in
the coordinate directions: `divergenceAt w y = ∑ i, dirDeriv (unitVector i) (fun z => w z i) y`. -/
theorem divergenceAt_eq_sum_dirDeriv {w : Space → Space} (hw : ContDiff ℝ ∞ w) (y : Space) :
    divergenceAt w y = ∑ i, dirDeriv (unitVector i) (fun z => w z i) y := by
  simp only [divergenceAt, dirDeriv_component hw]

/-- For a smooth field `w` on `ℝ³`, the coordinate `i` of the advection term is
`∑ j, w y j * dirDeriv (unitVector j) (fun z => w z i) y`. -/
theorem advectionAt_component {w : Space → Space} (hw : ContDiff ℝ ∞ w) (i : Fin 3) (y : Space) :
    advectionAt w y i = ∑ j, w y j * dirDeriv (unitVector j) (fun z => w z i) y := by
  simp only [dirDeriv_component hw, advectionAt]
  conv_lhs => rw [vec_expand (w y)]
  simp

end

open MeasureTheory Set Real in
open scoped ContDiff ENNReal in
/-- For a smooth field `w` on `ℝ³` with divergence zero, the coordinate `i` of the advection term is a
divergence: `advectionAt w y i = ∑ j, dirDeriv (unitVector j) (fun z => w z i * w z j) y`. -/
theorem advectionAt_component_of_divergence_free {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hdiv : ∀ y, divergenceAt w y = 0) (i : Fin 3) :
    (fun y => advectionAt w y i) =
      fun y => ∑ j, dirDeriv (unitVector j) (fun z => w z i * w z j) y := by
  funext y
  rw [advectionAt_component hw]
  have h0 := hdiv y
  rw [divergenceAt_eq_sum_dirDeriv hw] at h0
  simp only [dirDeriv_mul (coord_smooth hw i) (coord_smooth hw _), Finset.sum_add_distrib,
    ← Finset.mul_sum, h0, mul_zero, zero_add]

end Breakdown
