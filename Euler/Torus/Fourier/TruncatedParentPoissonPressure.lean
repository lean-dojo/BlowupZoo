/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TruncatedParentPoissonPressure.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.PressureRecovery
public import Euler.Torus.Fourier.TruncatedParentProjectedMomentum
public import Euler.Torus.Induction.ParentVelocityEstimates
public import Euler.Torus.Launch.StationaryShear
public import Euler.Torus.Limit.EulerLimitClosure

/-!
# The pressure of the truncated velocity: periodic, of mean zero, with `Δp = -tr((∇u)²)`

A smooth divergence-free velocity `u` on `[0, T] × ℝ³` with frequencies at most `2Λ` has the
pressure `p = -Δ⁻¹ div((u·∇)u)`, a finite sum of modes that is smooth, periodic and of mean zero,
with `Δp = -tr((∇u)²)`. `TorusEuler.exists_realFourierCutoffPoissonPressure` gives it for the cutoff
`u = S_Λ V` of a smooth periodic divergence-free `V` with `∂ₜV + (V·∇)V + ∇Π = R_V`. Then, for
`T > 0`, an even symbol and smooth periodic `Π(t)`, `∂ₜu + (u·∇)u + ∇p` is
`TorusEuler.truncatedEulerProjectedResidual` with the Leray projection.
`Euler.Torus.Induction.TruncatedChildStage` uses this pressure.

## Motivation

Proposition 5.11 of the paper lets `p` be the function of zero mean with `Δp = -tr((∇u)²)` and
defines the residual of the truncated parent as `R_u = ∂ₜu + (u·∇)u + ∇p`. Does this pressure exist
as a smooth function on the closed time slab, and is `R_u` the projected momentum `ℙ(∂ₜu + (u·∇)u)`,
so that formula (5.58) applies to it? This module constructs the mean-zero periodic pressure of the
truncated parent and proves both.

## The idea

The velocity `u` has frequencies at most `2Λ`, so the advection term `(u·∇)u` is a trigonometric
polynomial with frequencies at most `4Λ`. Define `p` mode by mode as minus the inverse Laplacian of
the divergence of the advection term, with the zero mode set to zero. It is a finite sum of modes
whose coefficients depend smoothly on time. So `p` is smooth on the closed slab, periodic, and of
mean zero, and `Δp = -div((u·∇)u)`, which is `-tr((∇u)²)` because `u` is divergence free. The field
`(u·∇)u + ∇p` is smooth, periodic and divergence free, so the Leray projection fixes it, and the
projection of `∇p` vanishes. Hence `(u·∇)u + ∇p = ℙ((u·∇)u)`. The time derivative of a
divergence-free velocity is divergence free, also at the ends of the slab, and it is fixed by the
projection. Adding the two gives `∂ₜu + (u·∇)u + ∇p = ℙ(∂ₜu + (u·∇)u)`.

## Main results

* **definition** `TorusEuler.truncatedParentSlicePressure`: for a continuous vector field `A` on the
  torus and a radius `r`, the real function `-Δ⁻¹ div A`, computed mode by mode on the frequencies
  `|k| ≤ r`, with mean zero.
* **lemma** `TorusEuler.periodicLerayHolderLift_eq_self_of_divergence_free`: the Leray projection
  fixes every smooth periodic divergence-free vector field on `ℝ³`.
* **lemma** `TorusEuler.divergence_gradient_truncatedParentSlicePressure`: if the Fourier
  coefficients of `A` vanish for `|k| > r`, the slice pressure `q` of `A` satisfies `Δq = -div A`.
* **lemma** `TorusEuler.add_gradient_truncatedParentSlicePressure_eq_projected`: if moreover the
  lift of `A` is smooth, then `A + ∇q = ℙA`.
* **lemma** `TorusEuler.divergence_slabVelocityTimeDerivative`: for `T > 0` and a velocity of class
  `C²` on `[0, T] × ℝ³` that is divergence free at each time, the time derivative within `[0, T]` is
  divergence free at each time of `[0, T]`.
* **all** `TorusEuler.exists_truncatedParentPoissonPressure`: for `T > 0` and every velocity `u`
  that is jointly smooth on `[0, T] × ℝ³`, given by continuous fields on the torus, divergence free
  and with Fourier coefficients zero for `|k| > 2Λ` at each time, there is a pressure `p`, jointly
  smooth on `[0, T] × ℝ³`, periodic and with integral zero over the cell at each time, with
  `Δp = -tr((∇u)²)` and `∂ₜu + (u·∇)u + ∇p = ℙ(∂ₜu + (u·∇)u)` on `[0, T]`.
* **all** `TorusEuler.exists_realFourierCutoffPoissonPressure`: for `T > 0`, every `V` that is
  jointly smooth on `[0, T] × ℝ³`, periodic and divergence free at each time, with
  `∂ₜV + (V·∇)V + ∇Π = R_V` for smooth periodic pressures `Π(t)`, and every even symbol, the cutoff
  `u = S_Λ V` has such a pressure `p`, and `∂ₜu + (u·∇)u + ∇p` is the right side of (5.58) with the
  Leray projection.

## Relations

The module uses the finite Fourier pressure `endpointFiniteFourierPressure` of
`Euler.Torus.Endpoint.PressureRecovery`, the symbol identities
`complexLaplacian_lift_pressureCorrectionMode` and `complexGradient_lift_finiteFourierSum` of
`Euler.Torus.Fourier.TorusLerayModes`, `finiteFourierSum_mFourierCoeff_eq_of_band`
(`Euler.Torus.Fourier.CutoffBounds`), the band condition `RealTorusFourierBand` with
`mFourierCoeff_advection_eq_zero_outside_band` (`Euler.Torus.Induction.ParentVelocityEstimates`),
`divergence_advection_eq_trace_square` (`Euler.Torus.Fourier.CutoffResidual`),
`periodicLerayHolderLift_gradient_eq_zero`, `closedSlabLerayMomentum` and
`closedSlabLerayMomentum_realFourierCutoff`
(`Euler.Torus.Fourier.TruncatedParentProjectedMomentum`), and the residual `momentumResidual` of
`Euler.Torus.Endpoint.ResidualGradient`. `Euler.Torus.Induction.TruncatedChildStage` takes the
pressure of the truncated stage from `exists_realFourierCutoffPoissonPressure`, and
`Euler.Torus.Paper.PhysicalCutoff` states Proposition 5.11 for that stage.

## What stays open

Uniqueness of the pressure of mean zero is not proved here; it is
`TorusEuler.periodicPoissonPressure_unique` in `Euler.Torus.Paper.PhysicalCutoff`. The module proves
no estimate for `p`: the bound for `D²(p - Π)` is in
`Euler.Torus.Fourier.PressureHessianMultiplier`. The time slab is `[0, T]` with `T > 0`. In the
first existence theorem the bound `2Λ` on the frequencies of the velocity is a hypothesis; for the
cutoff of a velocity it holds by `mFourierCoeff_realVectorFourierCutoff_of_even`.
-/

@[expose] public section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)

/-- The pressure obtained by applying the negative inverse Laplacian to the divergence of the
advective momentum on a slice of the given band. For a continuous vector field `A` on the torus and
a radius `r`, it is the real function on `ℝ³` whose Fourier coefficients are minus
`pressureCorrectionMode k` of the coefficients of `A` for `|k| ≤ r`: the function `-Δ⁻¹ div A` with
its zero mode removed. It is smooth, periodic and of mean zero. With `A = (u·∇)u` it is the pressure
`p` of Proposition 5.11 of the paper. -/
def truncatedParentSlicePressure (r : ℝ) (A : C(Labels, Vec3)) : Vec3 → ℝ :=
  -endpointFiniteFourierPressure (frequencyBand r)
    (fun k => (mFourierCoeff (endpointComplexifyContinuous A) k).ofLp)

/-- The slice pressure is a smooth function on `ℝ³`. -/
theorem contDiff_truncatedParentSlicePressure (r : ℝ) (A : C(Labels, Vec3)) :
    ContDiff ℝ ∞ (truncatedParentSlicePressure r A) :=
  (contDiff_endpointFiniteFourierPressure _ _).neg

/-- The slice pressure is periodic with respect to the integer lattice. -/
theorem spatiallyPeriodic_truncatedParentSlicePressure (r : ℝ) (A : C(Labels, Vec3)) :
    SpatiallyPeriodic (truncatedParentSlicePressure r A) := by
  intro n x
  simp only [truncatedParentSlicePressure, Pi.neg_apply,
    spatiallyPeriodic_endpointFiniteFourierPressure _ _ n x]

/-- The slice pressure has integral zero over the centered cell. -/
theorem integral_truncatedParentSlicePressure (r : ℝ) (A : C(Labels, Vec3)) :
    (∫ x in centeredCell, truncatedParentSlicePressure r A x) = 0 := by
  simp only [truncatedParentSlicePressure, Pi.neg_apply, integral_neg,
    integral_endpointFiniteFourierPressure, neg_zero]

/-- The Leray projection fixes divergence-free fields: for a smooth periodic vector field `v` on
`ℝ³` with `div v = 0`, `periodicLerayHolderLift v = v`. It is applied to the time derivative of the
velocity and to `(u·∇)u + ∇p`, and it is used in `Euler.Torus.Induction.TruncatedChildStage` and
`Euler.Torus.Paper.PhysicalCutoff`. The field descends to a divergence-free element of the Hölder
space of the torus, which the projection fixes (`endpointStrongSpatialLeray_fixed_iff`). -/
theorem periodicLerayHolderLift_eq_self_of_divergence_free {v : Vec3 → Vec3}
    (hv : ContDiff ℝ ∞ v) (hper : SpatiallyPeriodic v) (hdiv : ∀ x, divergence v x = 0) :
    periodicLerayHolderLift v = v := by
  obtain ⟨g, hg, _⟩ := exists_halfHolder_of_spatialHolderHalf_zero hper
    (spatialHolderHalf_zero_of_contDiff_spatiallyPeriodic (hv.of_le (by simp)) hper)
  have hmem : g ∈ endpointHalfHolderSolenoidal :=
    (mem_endpointHalfHolderSolenoidal g).mpr
      ((endpointTorusGradientPairing_iff_divergence_free hv hg).mpr hdiv)
  rw [← funext hg, periodicLerayHolderLift_pullback, (endpointStrongSpatialLeray_fixed_iff g).mpr hmem]

/-- The divergence of a sum of two fields that are differentiable at a point is the sum of their
divergences. -/
theorem divergence_add {f g : Vec3 → Vec3} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    divergence (f + g) x = divergence f x + divergence g x := by
  change divergence (fun y => f y + g y) x = _
  simp only [divergence, fderiv_fun_add hf hg, _root_.add_apply, PiLp.add_apply,
    Finset.sum_add_distrib]

private theorem gradient_truncatedParent_neg (f : Vec3 → ℝ) :
    gradient (-f) = -gradient f := by
  funext x
  simp only [gradient, fderiv_neg, map_neg, Pi.neg_apply]

private theorem divergence_truncatedParent_neg (f : Vec3 → Vec3) (x : Vec3) :
    divergence (-f) x = -divergence f x := by
  change divergence (fun y => -f y) x = _
  simp only [divergence, fderiv_fun_neg, _root_.neg_apply, PiLp.neg_apply,
    Finset.sum_neg_distrib]

private def finitePressureRealPart : ComplexVec3 →L[ℝ] Vec3 :=
  periodicRealPartVector.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).symm.toContinuousLinearMap

private theorem finitePressureRealPart_apply (w : ComplexVec3) (i : Fin 3) :
    finitePressureRealPart w i = (w i).re := rfl

private theorem divergence_finitePressureRealPart {v : Vec3 → ComplexVec3} {x : Vec3}
    (hv : DifferentiableAt ℝ v x) :
    divergence (finitePressureRealPart ∘ v) x = (complexDivergence v x).re := by
  rw [divergence, (finitePressureRealPart.hasFDerivAt.comp x hv.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, finitePressureRealPart_apply, complexDivergence]
  exact (map_sum Complex.reCLM
    (fun i : Fin 3 => (fderiv ℝ v x (EuclideanSpace.single i 1)) i) Finset.univ).symm

private theorem gradient_re_eq_finitePressureRealPart {f : Vec3 → ℂ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) :
    gradient (Complex.reCLM ∘ f) x = finitePressureRealPart (complexGradient f x) := by
  apply PiLp.ext
  intro i
  rw [finitePressureRealPart_apply]
  calc
    _ = ⟪gradient (Complex.reCLM ∘ f) x, EuclideanSpace.single i 1⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ (Complex.reCLM ∘ f) x (EuclideanSpace.single i 1) := inner_gradient_left
    _ = _ := by rw [(Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]; rfl

private theorem ofLp_finiteFourierSum (s : Finset (Fin 3 → ℤ))
    (a : (Fin 3 → ℤ) → ComplexEuclideanVec3) (z : UnitAddTorus (Fin 3)) :
    (finiteFourierSum s a z).ofLp = finiteFourierSum s (fun k => (a k).ofLp) z := by
  exact map_sum (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => ℂ))
    (fun k => mFourier k z • a k) s

/-- The real mean-zero Fourier potential solves the Poisson equation with the
divergence of the real trigonometric polynomial as its source. -/
theorem divergence_gradient_endpointFiniteFourierPressure
    (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ComplexEuclideanVec3) (x : Vec3) :
    divergence (gradient (endpointFiniteFourierPressure s (fun k => (a k).ofLp))) x =
      divergence (fun y => periodicRealPartVector (finiteFourierSum s a (toUnitTorus y))) x := by
  let b : (Fin 3 → ℤ) → ComplexVec3 := fun k => (a k).ofLp
  let P (y : Vec3) := finiteFourierSum s (fun k => pressureCorrectionMode k (b k)) (toUnitTorus y)
  let V (y : Vec3) := finiteFourierSum s b (toUnitTorus y)
  let G (y : Vec3) := complexGradient P y
  have hP : ContDiff ℝ ∞ P := contDiff_lift_finiteFourierSum s _
  have hG : ContDiff ℝ ∞ G := by
    rw [show G = fun y => finiteFourierSum s
      (fun k => gradientMode k (pressureCorrectionMode k (b k))) (toUnitTorus y)
      from funext (complexGradient_lift_finiteFourierSum s _)]
    exact contDiff_lift_finiteFourierSum s _
  have hV : ContDiff ℝ ∞ V := contDiff_lift_finiteFourierSum s _
  have hg : gradient (endpointFiniteFourierPressure s b) = finitePressureRealPart ∘ G :=
    funext fun y => gradient_re_eq_finitePressureRealPart (hP.differentiable (by simp) y)
  have hv : (fun y => periodicRealPartVector (finiteFourierSum s a (toUnitTorus y))) =
      finitePressureRealPart ∘ V := by
    funext y
    change periodicRealPartVector (finiteFourierSum s a (toUnitTorus y)) =
      finitePressureRealPart (finiteFourierSum s b (toUnitTorus y))
    rw [← ofLp_finiteFourierSum s a]
    rfl
  rw [hg, hv, divergence_finitePressureRealPart (hG.differentiable (by simp) x),
    divergence_finitePressureRealPart (hV.differentiable (by simp) x)]
  exact congrArg Complex.re (complexLaplacian_lift_pressureCorrectionMode s b x)

/-- The finite pressure potential solves the negative divergence equation on the entire slice: if
the Fourier coefficients of the continuous field `A` vanish for `|k| > r`
(`RealTorusFourierBand r A`), then `Δ(truncatedParentSlicePressure r A) = -div A` at every point of
`ℝ³`. With `A` the advection term this is the Poisson equation `Δp = -tr((∇u)²)` of Proposition 5.11
of the paper. The field `A` is the trigonometric polynomial of its coefficients, and the identity
holds mode by mode (`divergence_gradient_endpointFiniteFourierPressure`). -/
theorem divergence_gradient_truncatedParentSlicePressure (r : ℝ) (A : C(Labels, Vec3))
    (hA : RealTorusFourierBand r A) (x : Vec3) :
    divergence (gradient (truncatedParentSlicePressure r A)) x =
      -divergence (fun y => A (toUnitTorus y)) x := by
  let s := frequencyBand r
  let a := mFourierCoeff (endpointComplexifyContinuous A)
  have hSyn : finiteFourierSum s a = ⇑(endpointComplexifyContinuous A) :=
    finiteFourierSum_mFourierCoeff_eq_of_band _ r hA
  have hReal : (fun y => periodicRealPartVector (finiteFourierSum s a (toUnitTorus y))) =
      fun y => A (toUnitTorus y) := by
    funext y
    rw [hSyn]
    exact periodicRealPartVector_complexifyVector _
  unfold truncatedParentSlicePressure
  rw [gradient_truncatedParent_neg, divergence_truncatedParent_neg,
    divergence_gradient_endpointFiniteFourierPressure, hReal]

/-- Adding the slice pressure gradient gives the actual periodic Leray projection: for a continuous
field `A` on the torus with a smooth lift and Fourier coefficients zero for `|k| > r`,
`A + ∇(truncatedParentSlicePressure r A) = periodicLerayHolderLift A`. So the pressure of the
Poisson equation is the one that the projection subtracts, and the residual with this pressure is
the projected momentum. The left side is smooth, periodic and divergence free, hence fixed by the
projection, and the projection of the gradient vanishes. -/
theorem add_gradient_truncatedParentSlicePressure_eq_projected (r : ℝ)
    (A : C(Labels, Vec3)) (hA : RealTorusFourierBand r A)
    (hSmooth : ContDiff ℝ ∞ (fun x => A (toUnitTorus x))) :
    (fun x => A (toUnitTorus x)) + gradient (truncatedParentSlicePressure r A) =
      periodicLerayHolderLift (fun x => A (toUnitTorus x)) := by
  let f (x : Vec3) := A (toUnitTorus x)
  let p : EndpointSmoothPotential :=
    ⟨truncatedParentSlicePressure r A, contDiff_truncatedParentSlicePressure r A,
      spatiallyPeriodic_truncatedParentSlicePressure r A⟩
  let g := gradient p.lift
  have hfper : SpatiallyPeriodic f := spatiallyPeriodic_pullback A
  have hgper : SpatiallyPeriodic g := p.periodic.gradient (p.smooth.differentiable (by simp))
  have hgSmooth : ContDiff ℝ ∞ g := contDiff_gradient p.smooth
  have hsumPer : SpatiallyPeriodic (f + g) := fun n x => by
    change f (x + latticeVector n) + g (x + latticeVector n) = f x + g x
    rw [hfper, hgper]
  have hsumDiv (x : Vec3) : divergence (f + g) x = 0 := by
    rw [divergence_add (hSmooth.differentiable (by simp) x)
      (hgSmooth.differentiable (by simp) x)]
    change divergence f x + divergence (gradient (truncatedParentSlicePressure r A)) x = 0
    rw [divergence_gradient_truncatedParentSlicePressure r A hA, add_neg_cancel]
  have hfixed : periodicLerayHolderLift (f + g) = f + g :=
    periodicLerayHolderLift_eq_self_of_divergence_free (hSmooth.add hgSmooth) hsumPer hsumDiv
  have hAdd := periodicLerayHolderLift_add hfper hgper
    (spatialHolderHalf_zero_of_contDiff_spatiallyPeriodic (hSmooth.of_le (by simp)) hfper)
    (spatialHolderHalf_zero_of_contDiff_spatiallyPeriodic (hgSmooth.of_le (by simp)) hgper)
  change f + g = periodicLerayHolderLift f
  rw [← hfixed, hAdd, show periodicLerayHolderLift g = 0 from
    periodicLerayHolderLift_gradient_eq_zero p, add_zero]

/-- The time derivative of an incompressible velocity on a closed slab is incompressible, including
at the endpoints: for `T > 0` and a velocity `u` of class `C²` on `[0, T] × ℝ³` with `div u(r) = 0`
for all `r ∈ [0, T]`, the time derivative of `u` within `[0, T]` is divergence free at every
`t ∈ [0, T]`. With the Poisson equation for the pressure, this makes the residual of a
divergence-free velocity divergence free. The proof exchanges the time derivative with the spatial
derivative and differentiates the constant `div u = 0` in time. -/
theorem divergence_slabVelocityTimeDerivative {u : Velocity} {T t : ℝ}
    (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hdiv : ∀ r ∈ Icc 0 T, ∀ x, divergence (u r) x = 0) (x : Vec3) :
    divergence (fun y => derivWithin (fun r => u r y) (Icc 0 T) t) x = 0 := by
  let I := Icc (0 : ℝ) T
  let C : (Vec3 →L[ℝ] Vec3) →L[ℝ] ℝ :=
    ∑ i : Fin 3, (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℝ Vec3 (EuclideanSpace.single i 1))
  have hC (D : Vec3 →L[ℝ] Vec3) :
      C D = ∑ i : Fin 3, (D (EuclideanSpace.single i 1)) i := by
    simp [C]
  have hD : ContDiffOn ℝ 1 (fun z : ℝ × Vec3 => fderiv ℝ (u z.1) z.2) (I ×ˢ univ) :=
    contDiffOn_spatialDerivative_of_joint_contDiff (uniqueDiffOn_Icc hT) hu
  have hx : ContDiffOn ℝ 1 (fun r => fderiv ℝ (u r) x) I :=
    hD.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun r hr => ⟨hr, mem_univ x⟩)
  have hd := (hx.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hc : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ))
      (C (derivWithin (fun r => fderiv ℝ (u r) x) I t)) I t :=
    (C.hasFDerivAt.comp_hasDerivWithinAt t hd).congr_of_mem (fun r hr => by
      change 0 = C (fderiv ℝ (u r) x)
      rw [hC]
      exact (hdiv r hr x).symm) ht
  have hzero : C (derivWithin (fun r => fderiv ℝ (u r) x) I t) = 0 := by
    rw [← hc.derivWithin (uniqueDiffOn_Icc hT t ht), derivWithin_fun_const]
    rfl
  rw [divergence, (hasFDerivAt_slabVelocityTimeDerivative hT ht hu x).fderiv, ← hC]
  exact hzero

/-- Smooth Fourier coefficient paths give joint smoothness of the finite pressure
on the closed slab. -/
theorem contDiffOn_truncatedParentSlicePressure {a b : ℝ} (hab : a < b)
    (r : ℝ) (A : ℝ → C(Labels, Vec3))
    (hA : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => A z.1 (toUnitTorus z.2))
      (Icc a b ×ˢ (univ : Set Vec3))) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t => truncatedParentSlicePressure r (A t)))
      (Icc a b ×ˢ (univ : Set Vec3)) := by
  let c (t : ℝ) (k : Fin 3 → ℤ) := mFourierCoeff (endpointComplexifyContinuous (A t)) k
  change ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 =>
    -(finiteFourierSum (frequencyBand r) (fun k => pressureCorrectionMode k (c z.1 k).ofLp)
      (toUnitTorus z.2)).re) _
  apply ContDiffOn.neg
  apply Complex.reCLM.contDiff.comp_contDiffOn
  change ContDiffOn ℝ ∞
    (fun z : ℝ × Vec3 => ∑ k ∈ frequencyBand r, fourierMode k z.2 •
      pressureCorrectionMode k (c z.1 k).ofLp) _
  apply ContDiffOn.sum
  intro k _
  have hc : ContDiffOn ℝ ∞ (fun t => c t k) (Icc a b) :=
    contDiffOn_mFourierCoeff_of_truncatedParentLift
      (V := fun t x => A t (toUnitTorus x)) hab hA
      (fun t z => A t z) (fun _ _ _ => rfl) k
  have hp : ContDiffOn ℝ ∞ (fun t => pressureCorrectionMode k (c t k).ofLp) (Icc a b) := by
    unfold pressureCorrectionMode divergenceMode
    refine contDiffOn_const.mul (ContDiffOn.sum ?_)
    intro i _
    let L : ComplexEuclideanVec3 →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ
    exact contDiffOn_const.mul (L.contDiff.comp_contDiffOn hc)
  exact ((contDiff_fourierMode k).comp contDiff_snd).contDiffOn.smul
    (hp.comp contDiff_fst.contDiffOn (fun z hz => hz.1))

/-- A jointly smooth solenoidal velocity in the cutoff band admits the real mean-zero Poisson
pressure on the full slab. The true Euler residual is its actual periodic projected momentum. Let
`T > 0` and let `u t x = U t (toUnitTorus x)` be jointly smooth on `[0, T] × ℝ³`, with `U t`
continuous on the torus, divergence free, and with Fourier coefficients zero for `|k| > 2Λ` at each
time of `[0, T]`. Then there is a pressure `p`, jointly smooth on `[0, T] × ℝ³`, such that at each
time of `[0, T]`: `p t` is periodic, its integral over the centered cell is zero,
`Δ(p t) = -tr((∇u t)²)`, and `∂ₜu + (u·∇)u + ∇p = closedSlabLerayMomentum 0 T u t`.

This is the pressure of Proposition 5.11 of the paper, and the last identity is the formula
`R_u = ∂ₜu + ℙ div(u ⊗ u)` of its proof. The pressure is the slice pressure, with the radius `4Λ`,
of the advection term, which has frequencies at most `4Λ`. -/
theorem exists_truncatedParentPoissonPressure {T Λ : ℝ} (hT : 0 < T)
    (U : ℝ → C(Labels, Vec3))
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => U z.1 (toUnitTorus z.2))
      (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hband : ∀ t ∈ Icc 0 T, RealTorusFourierBand (2 * Λ) (U t))
    (hdiv : ∀ t ∈ Icc 0 T, ∀ x, divergence (fun y => U t (toUnitTorus y)) x = 0) :
    let u : Velocity := fun t x => U t (toUnitTorus x)
    ∃ p : Pressure, ContDiffOn ℝ ∞ (Function.uncurry p) (Icc 0 T ×ˢ (univ : Set Vec3)) ∧
      ∀ t ∈ Icc 0 T, SpatiallyPeriodic (p t) ∧ (∫ x in centeredCell, p t x) = 0 ∧
        (∀ x, divergence (gradient (p t)) x =
          -LinearMap.trace ℝ Vec3 ((fderiv ℝ (u t) x).comp (fderiv ℝ (u t) x)).toLinearMap) ∧
        momentumResidual (Icc 0 T) u p t = closedSlabLerayMomentum 0 T u t := by
  classical
  intro u
  let adv : Velocity := fun t x => fderiv ℝ (u t) x (u t x)
  have hUj : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Vec3)) := hU
  have hUs (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (u t) :=
    contDiff_spatialSlice hUj ht
  have hUp (t : ℝ) : SpatiallyPeriodic (u t) := spatiallyPeriodic_pullback (U t)
  -- the advection term is smooth on the slab and periodic; represent it on the torus
  have hAdv : ContDiffOn ℝ ∞ (Function.uncurry adv) (Icc 0 T ×ˢ (univ : Set Vec3)) := by
    exact (contDiffOn_spatialDerivative_of_joint_contDiff (uniqueDiffOn_Icc hT)
      (by simpa using hUj)).clm_apply hUj
  have hAdvPer (t : ℝ) (ht : t ∈ Icc 0 T) : SpatiallyPeriodic (adv t) := by
    intro n x
    change fderiv ℝ (u t) (x + latticeVector n) (u t (x + latticeVector n)) =
      fderiv ℝ (u t) x (u t x)
    rw [(hUp t).fderiv ((hUs t ht).differentiable (by simp)), hUp]
  have hEither (t : ℝ) : ∃ A : C(Labels, Vec3), t ∈ Icc 0 T →
      ∀ x, A (toUnitTorus x) = adv t x := by
    by_cases ht : t ∈ Icc 0 T
    · obtain ⟨A, hA⟩ := (hAdvPer t ht).exists_continuousTorusFunction
        (contDiff_spatialSlice hAdv ht).continuous
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun ht' => (ht ht').elim⟩
  choose A hA using hEither
  have hArep {t : ℝ} (ht : t ∈ Icc 0 T) : (fun x => A t (toUnitTorus x)) = adv t :=
    funext (hA t ht)
  -- the advection term has frequencies at most `4Λ`
  have hAb (t : ℝ) (ht : t ∈ Icc 0 T) : RealTorusFourierBand (4 * Λ) (A t) :=
    fun k hk => mFourierCoeff_advection_eq_zero_outside_band (U t) (A t)
      (hband t ht) (hA t ht) k hk
  -- the pressure: minus the inverse Laplacian of the divergence of the advection term
  let p : Pressure := fun t => truncatedParentSlicePressure (4 * Λ) (A t)
  have hPj : ContDiffOn ℝ ∞ (Function.uncurry p) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    contDiffOn_truncatedParentSlicePressure hT (4 * Λ) A
      (hAdv.congr (fun z hz => hA z.1 hz.1 z.2))
  refine ⟨p, hPj, fun t ht => ⟨spatiallyPeriodic_truncatedParentSlicePressure _ _,
    integral_truncatedParentSlicePressure _ _, ?_, ?_⟩⟩
  · intro x
    -- the Poisson equation: `div ((u·∇)u) = tr((∇u)²)` for the divergence-free `u`
    have h := divergence_gradient_truncatedParentSlicePressure (4 * Λ) (A t) (hAb t ht) x
    rw [hArep ht, divergence_advection_eq_trace_square ((hUs t ht).of_le (by simp))
      (hdiv t ht)] at h
    exact h
  -- the residual: the time derivative `W` is divergence free, hence fixed by the projection, and
  -- the advection term plus the pressure gradient is the projection of the advection term
  · let W (x : Vec3) := derivWithin (fun r => u r x) (Icc 0 T) t
    have hWj : ContDiffOn ℝ ∞
        (Function.uncurry (fun t x => derivWithin (fun r => u r x) (Icc 0 T) t))
        (Icc 0 T ×ˢ (univ : Set Vec3)) :=
      contDiffOn_sliceTimeDerivWithin_Icc hT hUj
    have hWs : ContDiff ℝ ∞ W := contDiff_spatialSlice hWj ht
    have hWp : SpatiallyPeriodic W := fun n x =>
      derivWithin_congr (fun r _ => hUp r n x) (hUp t n x)
    have hWdiv : ∀ x, divergence W x = 0 :=
      divergence_slabVelocityTimeDerivative hT ht (hUj.of_le (by simp)) hdiv
    have hW := periodicLerayHolderLift_eq_self_of_divergence_free hWs hWp hWdiv
    have hAs := contDiff_spatialSlice hAdv ht
    have hAp := hAdvPer t ht
    have hG := add_gradient_truncatedParentSlicePressure_eq_projected
      (4 * Λ) (A t) (hAb t ht) (by rw [hArep ht]; exact hAs)
    rw [hArep ht] at hG
    change W + adv t + gradient (p t) = periodicLerayHolderLift (W + adv t)
    rw [periodicLerayHolderLift_add hWp hAp
      (spatialHolderHalf_zero_of_contDiff_spatiallyPeriodic (hWs.of_le (by simp)) hWp)
      (spatialHolderHalf_zero_of_contDiff_spatiallyPeriodic (hAs.of_le (by simp)) hAp),
      hW, add_assoc]
    exact congrArg (W + ·) hG

/-- For the actual cutoff of the approximate velocity, the constructed pressure turns the projected
cutoff equation into the true residual equation. Let `T > 0`, let `V` be jointly smooth on
`[0, T] × ℝ³` and periodic and divergence free at each time, with `∂ₜV + (V·∇)V + ∇Π(t) = R_V` for
smooth periodic pressures `Π(t)`, and let `gV t`, `gRV t` be continuous fields on the torus that
represent `V t` and `R_V t`. Let `ψ` be even and `u = S_Λ V`. Then there is a pressure `p`, jointly
smooth on `[0, T] × ℝ³`, periodic and of mean zero at each time, with `Δp = -tr((∇u)²)`, such that
`∂ₜu + (u·∇)u + ∇p` equals `truncatedEulerProjectedResidual periodicLerayHolderLift ψ Λ (gV t) (gRV
t)` at each time of `[0, T]`.

So the residual `R_u` of Proposition 5.11 of the paper, defined with the pressure of mean zero, is
the right side of (5.58). `Euler.Torus.Induction.TruncatedChildStage` takes the pressure of the
truncated stage from here. The proof combines `exists_truncatedParentPoissonPressure` with
`closedSlabLerayMomentum_realFourierCutoff`. -/
theorem exists_realFourierCutoffPoissonPressure {T Λ : ℝ} (hT : 0 < T)
    {V RV : Velocity} (pressure : ℝ → EndpointSmoothPotential)
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hVper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (V t))
    (hVdiv : ∀ t ∈ Icc 0 T, ∀ x, divergence (V t) x = 0)
    (hMom : ∀ t ∈ Icc 0 T, ∀ x, derivWithin (fun r => V r x) (Icc 0 T) t +
      fderiv ℝ (V t) x (V t x) + gradient (pressure t).lift x = RV t x)
    (gV gRV : ℝ → C(Labels, Vec3))
    (hgV : ∀ t ∈ Icc 0 T, ∀ x, gV t (toUnitTorus x) = V t x)
    (hgRV : ∀ t ∈ Icc 0 T, ∀ x, gRV t (toUnitTorus x) = RV t x)
    {ψ : Vec3 → ℝ} (hEven : Function.Even ψ) :
    let u : Velocity := fun t x => realVectorFourierCutoff ψ Λ (gV t) (toUnitTorus x)
    ∃ p : Pressure, ContDiffOn ℝ ∞ (Function.uncurry p) (Icc 0 T ×ˢ (univ : Set Vec3)) ∧
      ∀ t ∈ Icc 0 T, SpatiallyPeriodic (p t) ∧ (∫ x in centeredCell, p t x) = 0 ∧
        (∀ x, divergence (gradient (p t)) x =
          -LinearMap.trace ℝ Vec3 ((fderiv ℝ (u t) x).comp (fderiv ℝ (u t) x)).toLinearMap) ∧
        momentumResidual (Icc 0 T) u p t =
          truncatedEulerProjectedResidual periodicLerayHolderLift ψ Λ (gV t) (gRV t) := by
  intro u
  let U (t : ℝ) : C(Labels, Vec3) := by
    refine ⟨realVectorFourierCutoff ψ Λ (gV t), periodicRealPartVector.continuous.comp ?_⟩
    unfold smoothFourierCutoff finiteFourierSum
    exact continuous_finsetSum _ fun k _ => (mFourier k).continuous.smul continuous_const
  have hU : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => U z.1 (toUnitTorus z.2))
      (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    contDiffOn_lift_realVectorFourierCutoff_of_coefficients ψ Λ gV fun k _ =>
      contDiffOn_mFourierCoeff_of_truncatedParentLift hT hV (fun t z => gV t z) hgV k
  have hB (t : ℝ) (_ : t ∈ Icc 0 T) : RealTorusFourierBand (2 * Λ) (U t) := by
    intro k hk
    change mFourierCoeff (fun z => periodicComplexifyVector (realVectorFourierCutoff ψ Λ (gV t) z)) k = 0
    rw [mFourierCoeff_realVectorFourierCutoff_of_even hEven,
      ite_eq_right (fun hm => (not_lt_of_ge ((mem_frequencyBand _ _).mp hm)) hk)]
  have hD (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ x, divergence (fun y => U t (toUnitTorus y)) x = 0 := by
    change ∀ x, divergence (fun y => realVectorFourierCutoff ψ Λ (gV t) (toUnitTorus y)) x = 0
    have hrep : (fun y => gV t (toUnitTorus y)) = V t := funext (hgV t ht)
    apply divergence_free_lift_realVectorFourierCutoff hEven Λ (gV t)
    · rw [hrep]; exact contDiff_spatialSlice hV ht
    · rw [hrep]; exact hVdiv t ht
  obtain ⟨p, hp, hSlice⟩ := exists_truncatedParentPoissonPressure hT U hU hB hD
  refine ⟨p, hp, fun t ht => ?_⟩
  obtain ⟨hper, hmean, hPois, hRes⟩ := hSlice t ht
  have hProj := closedSlabLerayMomentum_realFourierCutoff hT pressure hV hVper hVdiv hMom
    gV gRV hgV hgRV hEven Λ t ht
  exact ⟨hper, hmean, hPois, hRes.trans hProj⟩

end

end TorusEuler
