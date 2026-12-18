/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TruncatedParentProjectedMomentum.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.PeriodicLerayHolderLift
public import Euler.Torus.Fourier.SmoothPeriodicHolder
public import Euler.Torus.Fourier.TruncationFourierCommutation
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# The projected momentum of the truncated velocity on a closed time slab: formula (5.58)

The cutoff commutes with the time derivative within a slab `[a, b]`, and the Leray projection `ℙ`
removes the cutoff of a pressure gradient. `TorusEuler.closedSlabLerayMomentum_realFourierCutoff`:
if `∂ₜV + (V·∇)V + ∇Π = R_V` and `u = S_Λ V`, then `ℙ(∂ₜu + (u·∇)u)` is
`ℙ[S_Λ R_V + div(v ⊗ u + V ⊗ v + (Id - S_Λ)(V ⊗ V))]` with `v = u - V`. Here `a < b`, `V` is jointly
smooth, periodic and divergence free, each `Π(t)` is smooth and periodic and `ψ` is even.
`Euler.Torus.Induction.TruncatedChildStage` uses it.

## Motivation

Is the residual of the truncated velocity `u = S_Λ V`, taken with the actual Leray projection and
with one-sided time derivatives at the ends of the time interval, equal to the right side of (5.58)?
Proposition 5.11 of the paper obtains (5.58) by applying `S_Λ` and then `ℙ` to the equation of `V`.
The algebra of that step is proved elsewhere under two hypotheses. This module proves them on a
closed slab `[a, b]`: the cutoff commutes with the time derivative taken within the slab, and the
Leray projection removes the cutoff of a pressure gradient. It concludes the closed-slab projected
momentum equation, which is (5.58).

## The idea

The cutoff of `V(t)` is a finite sum of modes, and its coefficients are integrals over the cell of
`V(t)` against the conjugate modes. Since `V` is smooth in time and space up to the ends of
`[a, b]`, one can differentiate under the integral, so the time derivative of each coefficient is
the coefficient of `∂ₜV`. Hence `∂ₜ S_Λ V = S_Λ ∂ₜV`, with the derivative taken within `[a, b]`. The
cutoff commutes with spatial derivatives, so the cutoff of a gradient `∇Π` is the gradient of the
cutoff of `Π`, which is again smooth and periodic. The Leray projection agrees with the orthogonal
projection of `L²` onto the divergence-free fields, and a smooth periodic gradient is orthogonal to
these fields, so its projection vanishes. The projection is additive on periodic fields of class
`C^{0,1/2}`. So the cutoff pressure gradient drops out of the projected momentum.

## Main results

* **lemma** `TorusEuler.contDiffOn_sliceTimeDerivWithin_Icc`: for a field that is jointly smooth on
  `[a, b] × ℝ³`, `a < b`, the time derivative within `[a, b]` is jointly smooth on `[a, b] × ℝ³`.
* **lemma** `TorusEuler.hasDerivWithinAt_realVectorFourierCutoff_time`: for `V` jointly smooth on
  `[a, b] × ℝ³`, `a < b`, every symbol and every `Λ`, the cutoff of `V` has at each `t ∈ [a, b]`,
  within `[a, b]`, the time derivative given by the cutoff of the time derivative of `V`.
* **lemma** `TorusEuler.realVectorFourierCutoff_gradient`: for a continuous real function `p` on the
  torus with a lift of class `C¹`, the cutoff of the gradient of `p` is the gradient of the scalar
  cutoff of `p`.
* **lemma** `TorusEuler.periodicLerayHolderLift_gradient_eq_zero`: the Leray projection of the
  gradient of a smooth periodic function is zero.
* **lemma** `TorusEuler.periodicLerayHolderLift_add_cutoff_pressure_gradient`: for a periodic field
  `mom` of class `C^{0,1/2}` and a smooth periodic function `p`, `ℙ(mom + S_Λ ∇p) = ℙ(mom)`.
* **definition** `TorusEuler.closedSlabLerayMomentum`: the field `ℙ(∂ₜu + (u·∇)u)` at a time `t`,
  with the time derivative taken within `[a, b]`.
* **all** `TorusEuler.closedSlabLerayMomentum_realFourierCutoff`: the identity (5.58). Let `a < b`,
  let `V` be jointly smooth on `[a, b] × ℝ³` and periodic and divergence free at each time, with
  `∂ₜV + (V·∇)V + ∇Π = R_V` on `[a, b] × ℝ³` for smooth periodic pressures `Π(t)` and a field `R_V`
  whose time slices come from continuous fields on the torus. Let `ψ` be even and `Λ` real. Then for
  `u = S_Λ V` and every `t ∈ [a, b]`, `ℙ(∂ₜu + (u·∇)u)(t)` is
  `TorusEuler.truncatedEulerProjectedResidual` with the Leray projection.

## Relations

The module uses `projectedMomentum_realFourierCutoff_eq_residual` and `realScalarFourierCutoff` of
`Euler.Torus.Fourier.TruncationFourierCommutation`, the projection `periodicLerayHolderLift` with
`periodicLerayHolderLift_add` and `periodicLerayHolderLift_pullback`
(`Euler.Torus.Fourier.PeriodicLerayHolderLift`), `hasDerivWithinAt_integral_prod_Icc` and
`divergence_free_lift_realVectorFourierCutoff` (`Euler.Torus.Fourier.TruncatedParentAdmissibility`),
`centeredCell_fourier_coordinate_deriv` (`Euler.Torus.Fourier.PressureHessianMultiplier`), and from
the folder `Endpoint` the smooth periodic potentials `EndpointSmoothPotential` and the agreement of
the Leray projection with the projection on `L²` (`endpointStrongSpatialLeray_agrees_L2`).
`Euler.Torus.Induction.TruncatedChildStage` uses `closedSlabLerayMomentum_realFourierCutoff` for the
residual of the truncated stage, and `Euler.Torus.Fourier.TruncatedParentPoissonPressure` identifies
`closedSlabLerayMomentum` with the residual of the Euler equations for the Poisson pressure. The
modules of the folders `Induction` and `Limit` use `closedSlabLerayMomentum` as the residual of a
stage. `contDiffOn_sliceTimeDerivWithin_Icc` is used in the folders `Limit` and `Terminal`.

## What stays open

The module proves the identity (5.58) and no estimate. The bounds for its right side are in
`Euler.Torus.Fourier.TruncatedParentResidual`, and `Euler.Torus.Induction.TruncatedChildStage`
combines the two. That `closedSlabLerayMomentum` is `∂ₜu + (u·∇)u + ∇p` for the pressure `p` with
`Δp = -tr((∇u)²)` is proved in `Euler.Torus.Fourier.TruncatedParentPoissonPressure`. The symbol only
needs to be even, and `V` need not be odd here.
-/

@[expose] public section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff InnerProductSpace Pointwise

namespace TorusEuler

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)

/-- The within-slab time derivative is jointly smooth, including at both time endpoints: for `f`
jointly smooth on `[a, b] × ℝ³` with `a < b`, the function `(t, x) ↦ ∂ₜf(t, x)`, with the derivative
taken within `[a, b]`, is jointly smooth on `[a, b] × ℝ³`. So the time derivative of an approximate
solution is again a smooth field on the closed slab, with one-sided derivatives at the ends; the
folders `Induction`, `Limit` and `Terminal` use this. It is the joint derivative within the slab,
applied to the time direction. -/
theorem contDiffOn_sliceTimeDerivWithin_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (hab : a < b)
    {f : ℝ → Vec3 → E} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set Vec3))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Vec3 => derivWithin (fun t => f t p.2) (Icc a b) p.1)
      (Icc a b ×ˢ (univ : Set Vec3)) := by
  let S : Set (ℝ × Vec3) := Icc a b ×ˢ univ
  let L : ((ℝ × Vec3) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (1, 0)
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ (Function.uncurry f) S) S :=
    hf.fderivWithin ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ) (by simp)
  refine (L.contDiff.comp_contDiffOn hD).congr ?_
  rintro ⟨t, x⟩ ⟨ht, _⟩
  have hd := (hf.differentiableOn (by simp) (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
  have hslice := hd.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasFDerivWithinAt
    (fun r hr => (show (r, x) ∈ S from ⟨hr, mem_univ x⟩))
  have htime : HasDerivWithinAt (fun r => f r x)
      (fderivWithin ℝ (Function.uncurry f) S (t, x) (1, 0)) (Icc a b) t := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using hslice.hasDerivWithinAt
  exact htime.derivWithin (uniqueDiffOn_Icc hab t ht)

private theorem periodic_sliceTimeDerivWithin_Icc {a b : ℝ} {f : Velocity}
    (hf : ∀ t ∈ Icc a b, SpatiallyPeriodic (f t)) {t : ℝ} (ht : t ∈ Icc a b) :
    SpatiallyPeriodic (fun x => derivWithin (fun r => f r x) (Icc a b) t) := by
  intro n x
  exact derivWithin_congr (fun r hr => hf r hr n x) (hf t ht n x)

/-- Coefficient differentiation commutes with restriction to the closed time slab. -/
theorem hasDerivWithinAt_mFourierCoeff_closedSlab
    {a b : ℝ} {V Vt : Velocity} (g gt : ℝ → C(Labels, Vec3))
    (hV : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ (univ : Set Vec3)))
    (hVt : ContinuousOn (Function.uncurry Vt) (Icc a b ×ˢ (univ : Set Vec3)))
    (hrep : ∀ t ∈ Icc a b, ∀ x, g t (toUnitTorus x) = V t x)
    (hrept : ∀ t ∈ Icc a b, ∀ x, gt t (toUnitTorus x) = Vt t x)
    (hder : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r => V r x) (Vt t x) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) (k : Fin 3 → ℤ) :
    HasDerivWithinAt (fun r => mFourierCoeff (endpointComplexifyContinuous (g r)) k)
      (mFourierCoeff (endpointComplexifyContinuous (gt t)) k) (Icc a b) t := by
  let F (r : ℝ) (x : Vec3) := fourierMode (-k) x • periodicComplexifyVector (V r x)
  let D (r : ℝ) (x : Vec3) := fourierMode (-k) x • periodicComplexifyVector (Vt r x)
  have hmode : Continuous (fun p : ℝ × Vec3 => fourierMode (-k) p.2) :=
    (contDiff_fourierMode (-k)).continuous.comp continuous_snd
  have hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ centeredCell) :=
    (hmode.continuousOn.smul (periodicComplexifyVector.continuous.comp_continuousOn hV)).mono
      (prod_mono_right (subset_univ centeredCell))
  have hD : ContinuousOn (Function.uncurry D) (Icc a b ×ˢ centeredCell) :=
    (hmode.continuousOn.smul (periodicComplexifyVector.continuous.comp_continuousOn hVt)).mono
      (prod_mono_right (subset_univ centeredCell))
  have hdiff (r : ℝ) (hr : r ∈ Icc a b) (x : Vec3) (_ : x ∈ centeredCell) :
      HasDerivWithinAt (fun s => F s x) (D r x) (Icc a b) r :=
    (periodicComplexifyVector.hasFDerivAt.comp_hasDerivWithinAt r (hder r hr x)).const_smul (fourierMode (-k) x)
  have hd := hasDerivWithinAt_integral_prod_Icc isCompact_centeredCell ht hF hD hdiff
  have hcoeff (r : ℝ) (hr : r ∈ Icc a b) :
      mFourierCoeff (endpointComplexifyContinuous (g r)) k = ∫ x in centeredCell, F r x := by
    rw [fourierCoeff_eq_centeredCell]
    change (∫ x in centeredCell, fourierMode (-k) x • periodicComplexifyVector (g r (toUnitTorus x))) = _
    simp_rw [hrep r hr, F]
  have hcoefft : mFourierCoeff (endpointComplexifyContinuous (gt t)) k = ∫ x in centeredCell, D t x := by
    rw [fourierCoeff_eq_centeredCell]
    change (∫ x in centeredCell, fourierMode (-k) x • periodicComplexifyVector (gt t (toUnitTorus x))) = _
    simp_rw [hrept t ht, D]
  rw [hcoefft]
  exact hd.congr_of_mem hcoeff ht

/-- Differentiating the actual real cutoff in time gives the cutoff of the within-slab derivative.
Let `V` be jointly smooth on `[a, b] × ℝ³` with `a < b`, and let `g t` and `gt t` be continuous
fields on the torus that represent `V t` and the time derivative of `V` within `[a, b]` at `t`. Then
for every symbol `ψ`, every `Λ`, every `t ∈ [a, b]` and every `x`, the function `r ↦ S_Λ V(r)(x)`
has at `t`, within `[a, b]`, the derivative `S_Λ ∂ₜV(t)(x)`. This is the commutation of the cutoff
with the time derivative in the derivation of (5.58), including at the ends of the slab. Each
Fourier coefficient is differentiated under the integral over the cell
(`hasDerivWithinAt_integral_prod_Icc`), and the cutoff is a finite sum. -/
theorem hasDerivWithinAt_realVectorFourierCutoff_time
    {a b : ℝ} (hab : a < b) {V : Velocity}
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Icc a b ×ˢ (univ : Set Vec3)))
    (g gt : ℝ → C(Labels, Vec3))
    (hrep : ∀ t ∈ Icc a b, ∀ x, g t (toUnitTorus x) = V t x)
    (hrept : ∀ t ∈ Icc a b, ∀ x, gt t (toUnitTorus x) = derivWithin (fun r => V r x) (Icc a b) t)
    (ψ : Vec3 → ℝ) (Λ : ℝ) {t : ℝ} (ht : t ∈ Icc a b) (x : Vec3) :
    HasDerivWithinAt (fun r => realVectorFourierCutoff ψ Λ (g r) (toUnitTorus x))
      (realVectorFourierCutoff ψ Λ (gt t) (toUnitTorus x)) (Icc a b) t := by
  let Vt (r : ℝ) (y : Vec3) := derivWithin (fun s => V s y) (Icc a b) r
  have hVt : ContDiffOn ℝ ∞ (Function.uncurry Vt) (Icc a b ×ˢ (univ : Set Vec3)) :=
    contDiffOn_sliceTimeDerivWithin_Icc hab hV
  have hder (r : ℝ) (hr : r ∈ Icc a b) (y : Vec3) :
      HasDerivWithinAt (fun s => V s y) (Vt r y) (Icc a b) r := by
    have hj : ContDiff ℝ ∞ (fun q : ℝ => (q, y)) := contDiff_id.prodMk contDiff_const
    have hslice : ContDiffOn ℝ ∞ (fun s => V s y) (Icc a b) :=
      hV.comp hj.contDiffOn fun q hq => ⟨hq, mem_univ y⟩
    exact (hslice.differentiableOn (by simp) r hr).hasDerivWithinAt
  let term (k : Fin 3 → ℤ) (r : ℝ) := fourierMode k x •
    (ψ (Λ⁻¹ • latticeVector k) • mFourierCoeff (endpointComplexifyContinuous (g r)) k)
  let termD (k : Fin 3 → ℤ) := fourierMode k x •
    (ψ (Λ⁻¹ • latticeVector k) • mFourierCoeff (endpointComplexifyContinuous (gt t)) k)
  have hterm (k : Fin 3 → ℤ) : HasDerivWithinAt (term k) (termD k) (Icc a b) t :=
    ((hasDerivWithinAt_mFourierCoeff_closedSlab g gt hV.continuousOn hVt.continuousOn
      hrep hrept hder ht k).const_smul (ψ (Λ⁻¹ • latticeVector k))).const_smul (fourierMode k x)
  let s := frequencyBand (2 * Λ)
  have hsynth : HasDerivWithinAt (fun r => ∑ k ∈ s, term k r) (∑ k ∈ s, termD k) (Icc a b) t :=
    HasDerivWithinAt.fun_sum (fun k _ => hterm k)
  exact periodicRealPartVector.hasFDerivAt.comp_hasDerivWithinAt t hsynth



private theorem cutoff_pressure_gradient_coord (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    (gradient f x) i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  calc
    _ = ⟪gradient f x, EuclideanSpace.single i 1⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = _ := inner_gradient_left

/-- The vector cutoff of a spatial gradient is the gradient of the scalar cutoff: for a continuous
real function `p` on the torus whose lift is of class `C¹` and a continuous vector field `g` on the
torus that represents the gradient of that lift, the lift of the vector cutoff of `g` is the
gradient of the lift of `realScalarFourierCutoff ψ Λ p`, for every symbol and every `Λ`. So the
cutoff of a pressure gradient is again the gradient of a smooth periodic function, which the Leray
projection removes. The proof compares Fourier coefficients: the `i`-th component of `ĝ(k)` is
`2πi kᵢ p̂(k)`. -/
theorem realVectorFourierCutoff_gradient (ψ : Vec3 → ℝ) (Λ : ℝ)
    (p : C(Labels, ℝ)) (g : C(Labels, Vec3))
    (hp : ContDiff ℝ 1 (fun x => p (toUnitTorus x)))
    (hg : ∀ x, g (toUnitTorus x) = gradient (fun y => p (toUnitTorus y)) x) :
    (fun x => realVectorFourierCutoff ψ Λ g (toUnitTorus x)) =
      gradient (fun x => realScalarFourierCutoff ψ Λ p (toUnitTorus x)) := by
  let pc := fun a : Labels => (p a : ℂ)
  let gc := endpointComplexifyContinuous g
  let s := frequencyBand (2 * Λ)
  let a := fun k => ψ (Λ⁻¹ • latticeVector k) • mFourierCoeff pc k
  let b := fun k => ψ (Λ⁻¹ • latticeVector k) • mFourierCoeff gc k
  let Q := fun x => finiteFourierSum s a (toUnitTorus x)
  have hpc : ContDiff ℝ 1 (fun x => pc (toUnitTorus x)) := Complex.ofRealCLM.contDiff.comp hp
  have hperiod : SpatiallyPeriodic (fun x => pc (toUnitTorus x)) := by
    intro n _
    exact congrArg pc ((toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩)
  -- the `i`-th component of the coefficient of the gradient is `2πi kᵢ` times the coefficient of
  -- `p`, by integration by parts over the cell
  have hb (k : Fin 3 → ℤ) (i : Fin 3) : (b k) i = fourierDerivativeSymbol k i • a k := by
    let L : ComplexEuclideanVec3 →L[ℂ] ℂ := EuclideanSpace.proj i
    have hInt : IntegrableOn (fun x => fourierMode (-k) x • gc (toUnitTorus x)) centeredCell := by
      apply ContinuousOn.integrableOn_compact isCompact_centeredCell
      exact (((contDiff_fourierMode (-k)).continuous).smul (gc.continuous.comp
        isOpenQuotientMap_toUnitTorus.continuous)).continuousOn
    have hD (x : Vec3) : L (gc (toUnitTorus x)) =
        fderiv ℝ (fun y => pc (toUnitTorus y)) x (EuclideanSpace.single i 1) := by
      have hd := (Complex.ofRealCLM.hasFDerivAt.comp x (hp.differentiable one_ne_zero x).hasFDerivAt).fderiv
      change fderiv ℝ (fun y => pc (toUnitTorus y)) x = _ at hd
      rw [hd]
      change ((g (toUnitTorus x) i : ℝ) : ℂ) = _
      rw [hg, cutoff_pressure_gradient_coord]
      rfl
    have hcoeff : L (mFourierCoeff gc k) = fourierDerivativeSymbol k i • mFourierCoeff pc k := by
      rw [fourierCoeff_eq_centeredCell, fourierCoeff_eq_centeredCell, ← L.integral_comp_comm hInt]
      simp_rw [map_smul, hD, smul_eq_mul]
      exact centeredCell_fourier_coordinate_deriv hpc hperiod k i
    change L (ψ (Λ⁻¹ • latticeVector k) • mFourierCoeff gc k) = _
    rw [L.map_smul_of_tower, hcoeff]
    exact smul_comm _ _ _
  funext x
  apply PiLp.ext
  intro i
  let L : ComplexEuclideanVec3 →L[ℂ] ℂ := EuclideanSpace.proj i
  rw [cutoff_pressure_gradient_coord]
  -- differentiate the scalar cutoff, a trigonometric polynomial, term by term
  have hQ := ((contDiff_lift_finiteFourierSum s a).differentiable (by simp) x).hasFDerivAt
  have hD := (Complex.reCLM.hasFDerivAt.comp x hQ).fderiv
  change (L (finiteFourierSum s b (toUnitTorus x))).re =
    fderiv ℝ (fun y => (Q y).re) x (EuclideanSpace.single i 1)
  change fderiv ℝ (fun y => (Q y).re) x = _ at hD
  rw [hD, ContinuousLinearMap.comp_apply]
  change (L (finiteFourierSum s b (toUnitTorus x))).re =
    (fderiv ℝ Q x (EuclideanSpace.single i 1)).re
  rw [show fderiv ℝ Q x (EuclideanSpace.single i 1) =
    finiteFourierSum s (fun k => fourierDerivativeSymbol k i • a k) (toUnitTorus x) from
    fderiv_lift_finiteFourierSum_single s a x i]
  apply congrArg Complex.re
  simp only [finiteFourierSum, map_sum, map_smul]
  exact Finset.sum_congr rfl fun k _ => congrArg (fun z : ℂ => mFourier k (toUnitTorus x) • z) (hb k i)

/-- A continuously differentiable periodic lift belongs to the spatial half-Hölder domain. -/
theorem spatialHolderHalf_zero_of_contDiff_spatiallyPeriodic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Vec3 → E} (hf : ContDiff ℝ 1 f) (hper : SpatiallyPeriodic f) :
    SpatialHolderHalf 0 f := by
  obtain ⟨g, hg⟩ := hper.exists_continuousTorusFunction hf.continuous
  have hd := hf.differentiable one_ne_zero
  obtain ⟨D, hD⟩ := (hper.fderiv hd).exists_continuousTorusFunction (hf.continuous_fderiv one_ne_zero)
  have hval (x : Vec3) : ‖f x‖ ≤ ‖g‖ := (hg x) ▸ g.norm_coe_le_norm (toUnitTorus x)
  have hder (x : Vec3) : ‖fderiv ℝ f x‖ ≤ ‖D‖ := (hD x) ▸ D.norm_coe_le_norm (toUnitTorus x)
  refine (spatialHolderHalf_zero_iff f).2 ⟨hf.continuous, ⟨‖g‖, forall_mem_range.mpr hval⟩,
    ⟨Real.sqrt (2 * ‖g‖ * ‖D‖), forall_mem_range.mpr ?_⟩⟩
  rintro ⟨x, v⟩
  have hv : ‖f (x + v) - f x‖ ≤ ‖D‖ * ‖v‖ := by
    have h := (convex_univ : Convex ℝ (univ : Set Vec3)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd y) (fun y _ => hder y) (mem_univ x) (mem_univ (x + v))
    simpa only [add_sub_cancel_left] using h
  have hsum : ‖f (x + v) - f x‖ ≤ 2 * ‖g‖ := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hval _) (hval _))
  have hsq : ‖f (x + v) - f x‖ ^ 2 ≤ (2 * ‖g‖ * ‖D‖) * ‖v‖ := by
    rw [sq, mul_assoc]
    exact mul_le_mul hsum hv (norm_nonneg _) (by positivity)
  have hinc : ‖f (x + v) - f x‖ ≤ Real.sqrt (2 * ‖g‖ * ‖D‖) * Real.sqrt ‖v‖ := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hsq
  change ‖f (x + v) - f x‖ / Real.sqrt ‖v‖ ≤ _
  by_cases hv0 : v = 0
  · simp only [hv0, add_zero, sub_self, norm_zero, Real.sqrt_zero, div_zero]
    positivity
  · exact (div_le_iff₀ (Real.sqrt_pos_of_pos (norm_pos_iff.mpr hv0))).2 hinc

/-- The concrete torus Leray projection kills a smooth periodic pressure gradient: for a smooth
periodic function `p` on `ℝ³`, `periodicLerayHolderLift (∇p) = 0`. This is why the pressure does not
appear in the projected momentum. `Euler.Torus.Fourier.TruncatedParentPoissonPressure` and
`Euler.Torus.Paper.PhysicalCutoff` use it. The Leray projection agrees with the orthogonal
projection of `L²` onto the divergence-free fields, and a smooth gradient is orthogonal to them. -/
theorem periodicLerayHolderLift_gradient_eq_zero (p : EndpointSmoothPotential) :
    periodicLerayHolderLift (gradient p.lift) = 0 := by
  have hp := p.smooth.differentiable (by simp)
  have hper := p.periodic.gradient hp
  have hs : ContDiff ℝ 1 (gradient p.lift) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (p.smooth.fderiv_right (by simp))
  obtain ⟨g, hg, _⟩ := exists_halfHolder_of_spatialHolderHalf_zero hper
    (spatialHolderHalf_zero_of_contDiff_spatiallyPeriodic hs hper)
  have hrep (a : Labels) : HalfHolder.eval a g = endpointPotentialGradient p a := by
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective a
    rw [hg, endpointPotentialGradient_toUnitTorus]
  have hLp : endpointHalfHolderToL2 g = (endpointPotentialGradient p).toLp 2 unitTorusMeasure ℝ := by
    apply Lp.ext
    filter_upwards [endpointHalfHolderToL2_apply_ae g,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) unitTorusMeasure (endpointPotentialGradient p)] with a ha hb
    rw [ha, hb, hrep]
  have hk : endpointStrongSpatialLeray g = 0 := by
    apply endpointHalfHolderToL2_injective
    rw [endpointStrongSpatialLeray_agrees_L2, map_zero, hLp]
    let : CompleteSpace endpointSpatialSolenoidal := isClosed_endpointSpatialSolenoidal.completeSpace_coe
    change endpointSpatialSolenoidal.starProjection _ = _
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (zero_mem _) fun w hw => ?_
    rw [sub_zero]
    change endpointSpatialDivergenceTest p w = 0
    rw [endpointSpatialDivergenceTest_apply]
    exact (mem_endpointSpatialSolenoidal w).mp hw p
  rw [← funext hg, periodicLerayHolderLift_pullback, hk]
  simp only [map_zero]
  rfl

/-- The periodic Leray projection removes the Fourier-truncated pressure gradient: for every symbol
`ψ`, every `Λ`, every smooth periodic function `p` and every periodic field `mom` of class
`C^{0,1/2}`, `ℙ(mom + S_Λ ∇p) = ℙ(mom)`. This is the hypothesis on the projection in
`projectedMomentum_realFourierCutoff_eq_residual`. The cutoff of `∇p` is the gradient of the cutoff
of `p` (`realVectorFourierCutoff_gradient`), its projection vanishes, and the projection is
additive. -/
theorem periodicLerayHolderLift_add_cutoff_pressure_gradient (ψ : Vec3 → ℝ) (Λ : ℝ)
    (p : EndpointSmoothPotential) (mom : Vec3 → Vec3) (hmomPer : SpatiallyPeriodic mom)
    (hmom : SpatialHolderHalf 0 mom) :
    periodicLerayHolderLift (mom + fun x => realVectorFourierCutoff ψ Λ (endpointPotentialGradient p)
      (toUnitTorus x)) = periodicLerayHolderLift mom := by
  obtain ⟨pTorus, hpTorus⟩ := p.periodic.exists_continuousTorusFunction p.smooth.continuous
  have hpEq : (fun x => pTorus (toUnitTorus x)) = p.lift := funext hpTorus
  have hp : ContDiff ℝ 1 (fun x => pTorus (toUnitTorus x)) := by
    rw [hpEq]
    exact p.smooth.of_le (by simp)
  have hg (x : Vec3) : endpointPotentialGradient p (toUnitTorus x) =
      gradient (fun y => pTorus (toUnitTorus y)) x := by
    rw [hpEq, endpointPotentialGradient_toUnitTorus]
  let q : EndpointSmoothPotential :=
    ⟨fun x => realScalarFourierCutoff ψ Λ pTorus (toUnitTorus x),
      Complex.reCLM.contDiff.comp (contDiff_lift_smoothFourierCutoff ψ Λ (fun a => (pTorus a : ℂ))),
      fun n _ => congrArg (realScalarFourierCutoff ψ Λ pTorus) ((toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩)⟩
  have hcut : (fun x => realVectorFourierCutoff ψ Λ (endpointPotentialGradient p) (toUnitTorus x)) =
      gradient q.lift := realVectorFourierCutoff_gradient ψ Λ pTorus _ hp hg
  have hper := q.periodic.gradient (q.smooth.differentiable (by simp))
  have hs : ContDiff ℝ 1 (gradient q.lift) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (q.smooth.fderiv_right (by simp))
  rw [hcut, periodicLerayHolderLift_add hmomPer hper hmom
    (spatialHolderHalf_zero_of_contDiff_spatiallyPeriodic hs hper),
    periodicLerayHolderLift_gradient_eq_zero, add_zero]


private theorem exists_closedSlab_torusSlices {a b : ℝ} {V : Velocity}
    (hc : ∀ t ∈ Icc a b, Continuous (V t)) (hp : ∀ t ∈ Icc a b, SpatiallyPeriodic (V t)) :
    ∃ g : ℝ → C(Labels, Vec3), ∀ t ∈ Icc a b, ∀ x, g t (toUnitTorus x) = V t x := by
  classical
  have h (t : ℝ) (ht : t ∈ Icc a b) := (hp t ht).exists_continuousTorusFunction (hc t ht)
  refine ⟨fun t => if ht : t ∈ Icc a b then (h t ht).choose else 0, ?_⟩
  intro t ht x
  simp only [dite_eq_left ht]
  exact (h t ht).choose_spec x

/-- The actual periodic Leray projection of the closed-slab time derivative and Euler advection:
`closedSlabLerayMomentum a b u t` is `ℙ(∂ₜu(t) + (u(t)·∇)u(t))`, with the time derivative taken
within `[a, b]` and `ℙ = periodicLerayHolderLift`. For a divergence-free velocity it is the residual
of `u` in the Euler equations for the pressure that makes the residual divergence free
(`Euler.Torus.Fourier.TruncatedParentPoissonPressure`). The modules of the folder `Induction` use it
as the residual of a stage. -/
def closedSlabLerayMomentum (a b : ℝ) (u : Velocity) (t : ℝ) : Vec3 → Vec3 :=
  periodicLerayHolderLift (fun x => derivWithin (fun r => u r x) (Icc a b) t + fderiv ℝ (u t) x (u t x))

/-- Applying the actual real cutoff and periodic Leray projection to the approximate momentum
equation gives (5.58), including at the two time endpoints. Let `a < b`, let `V` be jointly smooth
on `[a, b] × ℝ³` and periodic and divergence free at each time of `[a, b]`, and let
`∂ₜV + (V·∇)V + ∇Π(t) = R_V` hold on `[a, b] × ℝ³`, with the time derivative within `[a, b]`, smooth
periodic pressures `Π(t)`, and continuous fields `gV t`, `gRV t` on the torus that represent `V t`
and `R_V t`. Let `ψ` be even, `Λ` real and `u = S_Λ V`. Then for every `t ∈ [a, b]`,
`closedSlabLerayMomentum a b u t` equals `truncatedEulerProjectedResidual periodicLerayHolderLift ψ
Λ (gV t) (gRV t)`.

This is formula (5.58) of the paper for the residual of the truncated velocity.
`Euler.Torus.Induction.TruncatedChildStage` uses it to bound the residual of the truncated stage by
`truncatedEulerProjectedResidual_holder_bound`. The proof checks the hypotheses of
`projectedMomentum_realFourierCutoff_eq_residual`: the cutoff commutes with the time derivative, and
the projection removes the cutoff pressure gradient. -/
theorem closedSlabLerayMomentum_realFourierCutoff
    {a b : ℝ} (hab : a < b) {V RV : Velocity} (pressure : ℝ → EndpointSmoothPotential)
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Icc a b ×ˢ (univ : Set Vec3)))
    (hVper : ∀ t ∈ Icc a b, SpatiallyPeriodic (V t))
    (hVdiv : ∀ t ∈ Icc a b, ∀ x, divergence (V t) x = 0)
    (hMom : ∀ t ∈ Icc a b, ∀ x, derivWithin (fun r => V r x) (Icc a b) t +
      fderiv ℝ (V t) x (V t x) + gradient (pressure t).lift x = RV t x)
    (gV gRV : ℝ → C(Labels, Vec3))
    (hgV : ∀ t ∈ Icc a b, ∀ x, gV t (toUnitTorus x) = V t x)
    (hgRV : ∀ t ∈ Icc a b, ∀ x, gRV t (toUnitTorus x) = RV t x)
    {ψ : Vec3 → ℝ} (hEven : Function.Even ψ) (Λ : ℝ) :
    let u : Velocity := fun t x => realVectorFourierCutoff ψ Λ (gV t) (toUnitTorus x)
    ∀ t ∈ Icc a b, closedSlabLerayMomentum a b u t =
      truncatedEulerProjectedResidual periodicLerayHolderLift ψ Λ (gV t) (gRV t) := by
  intro u
  let Vt : Velocity := fun t x => derivWithin (fun r => V r x) (Icc a b) t
  let A : Velocity := fun t x => fderiv ℝ (V t) x (V t x)
  have hVs (t : ℝ) (ht : t ∈ Icc a b) : ContDiff ℝ ∞ (V t) := contDiff_spatialSlice hV ht
  have hVts (t : ℝ) (ht : t ∈ Icc a b) : ContDiff ℝ ∞ (Vt t) :=
    contDiff_spatialSlice (f := Vt) (contDiffOn_sliceTimeDerivWithin_Icc hab hV) ht
  -- represent the time derivative and the advection term of `V` by continuous fields on the torus
  obtain ⟨gVt, hgVt⟩ := exists_closedSlab_torusSlices (fun t ht => (hVts t ht).continuous)
    (fun _ ht => periodic_sliceTimeDerivWithin_Icc hVper ht)
  have hAc (t : ℝ) (ht : t ∈ Icc a b) : Continuous (A t) :=
    ((hVs t ht).continuous_fderiv (by simp)).clm_apply (hVs t ht).continuous
  have hAper (t : ℝ) (ht : t ∈ Icc a b) : SpatiallyPeriodic (A t) := by
    intro n x
    change fderiv ℝ (V t) (x + latticeVector n) (V t (x + latticeVector n)) = fderiv ℝ (V t) x (V t x)
    rw [(hVper t ht).fderiv ((hVs t ht).differentiable (by simp)) n x, hVper t ht n x]
  obtain ⟨gA, hgA⟩ := exists_closedSlab_torusSlices hAc hAper
  intro t ht
  let ut := fun x => derivWithin (fun r => u r x) (Icc a b) t
  let mom := ut + fun x => fderiv ℝ (u t) x (u t x)
  -- the time derivative of the cutoff is the cutoff of the time derivative
  have hut : ut = fun x => realVectorFourierCutoff ψ Λ (gVt t) (toUnitTorus x) := by
    funext x
    exact (hasDerivWithinAt_realVectorFourierCutoff_time hab hV gV gVt hgV hgVt ψ Λ ht x).derivWithin
      (uniqueDiffOn_Icc hab t ht)
  -- the equation of `V` at the time `t`, written on the torus
  have hEq : gVt t + gA t + endpointPotentialGradient (pressure t) = gRV t := by
    ext z : 1
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective z
    simp only [add_apply, hgVt t ht, hgA t ht, endpointPotentialGradient_toUnitTorus, hgRV t ht]
    exact hMom t ht x
  have hVG : (fun x => gV t (toUnitTorus x)) = V t := funext (hgV t ht)
  have hV₁ : ContDiff ℝ 1 (fun x => gV t (toUnitTorus x)) := by
    rw [hVG]
    exact (hVs t ht).of_le (by simp)
  have hD (x : Vec3) : gA t (toUnitTorus x) = momentumTensorDivergence
      (fderiv ℝ (fun y => momentumTensor (gV t (toUnitTorus y)) (gV t (toUnitTorus y))) x) := by
    rw [hgA t ht]
    have hA := congrFun (momentumTensorDivergence_self_eq_advection
      ((hVs t ht).differentiable (by simp)) (hVdiv t ht)) x
    change A t x = _
    simpa only [hgV t ht, Function.comp_apply, A] using hA.symm
  -- the truncated velocity is divergence free
  have huDiv : ∀ x, divergence (u t) x = 0 := by
    apply divergence_free_lift_realVectorFourierCutoff hEven Λ (gV t)
    · rw [hVG]; exact hVs t ht
    · rw [hVG]; exact hVdiv t ht
  have hu : ContDiff ℝ ∞ (u t) := contDiff_lift_realVectorFourierCutoff ψ Λ (gV t)
  have huper : SpatiallyPeriodic (u t) := spatiallyPeriodic_lift_realVectorFourierCutoff ψ Λ (gV t)
  have hm : ContDiff ℝ 1 mom := by
    have htime : ContDiff ℝ ∞ ut := by
      rw [hut]
      exact contDiff_lift_realVectorFourierCutoff ψ Λ (gVt t)
    exact (htime.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).add
      ((hu.fderiv_right (m := 1) (by simp)).clm_apply (hu.of_le (by simp)))
  have hmper : SpatiallyPeriodic mom := by
    have htper : SpatiallyPeriodic ut := by
      rw [hut]
      exact spatiallyPeriodic_lift_realVectorFourierCutoff ψ Λ (gVt t)
    intro n x
    change ut (x + latticeVector n) + fderiv ℝ (u t) (x + latticeVector n) (u t (x + latticeVector n)) =
      ut x + fderiv ℝ (u t) x (u t x)
    rw [htper n x, huper.fderiv (hu.differentiable (by simp)) n x, huper n x]
  -- apply the algebraic identity; the projection removes the cutoff pressure gradient
  change periodicLerayHolderLift mom = _
  exact projectedMomentum_realFourierCutoff_eq_residual periodicLerayHolderLift ψ Λ
    (gV t) (gVt t) (gA t) (endpointPotentialGradient (pressure t)) (gRV t) ut hV₁ hut hEq hD huDiv
    (periodicLerayHolderLift_add_cutoff_pressure_gradient ψ Λ (pressure t) mom hmper
      (spatialHolderHalf_zero_of_contDiff_spatiallyPeriodic hm hmper))


end

end TorusEuler
