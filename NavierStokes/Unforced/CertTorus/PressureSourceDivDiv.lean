/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.DecayStatements
import PDE.Analysis.Calculus.ContDiff

/-!
# The source of the pressure equation is a double divergence

For a divergence free field, the source `Σ ∂ᵢWⱼ ∂ⱼWᵢ` of the pressure equation equals the double
divergence `Σ ∂ᵢ∂ⱼ (WᵢWⱼ)`. `Breakdown.FarField.pressureSourceDivDiv_holds` proves this proposition,
`PressureSourceDivDiv`: for every smooth orbit field `(W, q, P, R)` and all `s`, `z`,
`pressureSource W s z = divDivSource (pairTensor W W s) z`. In this form two derivatives can be
moved to the kernel. `Breakdown.FarField.farFieldDecay_holds` of
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed` uses it to bring the far part of the pressure
gradient into the form of `NewtonFar`.

## Motivation

The source `Σ ∂ᵢWⱼ ∂ⱼWᵢ` of the pressure equation decays like `(1 + |z|)⁻⁴`, which is not enough
to give the decay `|y|⁻³` of the far part of the pressure gradient. For a divergence free
field the source is also `Σ ∂ᵢ∂ⱼ (WᵢWⱼ)`, and in this form two derivatives can be moved to the
kernel. This module proves the identity: the proposition `PressureSourceDivDiv`. It serves
the decay of the far field in the proof that a weak profile gives a profile, on the way from
a cell system to the statement on the torus (question `unforced`).

## The idea

The second derivative `∂ᵢ∂ⱼ (WᵢWⱼ)` has four terms: `Wᵢ ∂ᵢ∂ⱼWⱼ`, `∂ᵢWᵢ ∂ⱼWⱼ`, `∂ⱼWᵢ ∂ᵢWⱼ` and
`Wⱼ ∂ᵢ∂ⱼWᵢ`. Sum over `i` and `j`. The first and the last contain a derivative of the
divergence of `W`, which is zero; for the last one this uses the symmetry of second
derivatives. The second is the square of the divergence. The third is the source.

## Main results

* **all** `Breakdown.FarField.pressureSourceDivDiv_holds`: the proposition
  `PressureSourceDivDiv`. For every smooth orbit field `(W, q, P, R)` and all `s`, `z`,
  `pressureSource W s z = divDivSource (pairTensor W W s) z`.
* **general lemma** `Breakdown.FarField.Internal.DivDivSource.product_second_apply`: for a smooth
  `V`, the second derivative of `VᵢVⱼ` in the directions `a`, `b`, as the sum of the four terms.
* **general lemma** `Breakdown.FarField.Internal.DivDivSource.sum_second_eq_zero`: for a smooth
  divergence free `V` and every direction `a`, `Σₖ ∂_a ∂ₖ Vₖ = 0`.
* **general lemma** `Breakdown.FarField.Internal.DivDivSource.product_fderiv_apply`: the derivative
  of `VᵢVⱼ` in a direction `b`.

There are 5 further lemmas on derivatives of components.

## Relations

`Breakdown.FarField.PressureSourceDivDiv`, `Breakdown.FarField.pressureSource` and
`Breakdown.FarField.divDivSource` are defined in
`NavierStokes.Unforced.CertTorus.DecayStatements`. The theorem is used in
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`, as a hypothesis of
`Breakdown.FarField.farFieldDecay_of_parts`, where it brings the far part of the pressure
gradient into the form of `Breakdown.FarField.NewtonFar`.

## What stays open

Nothing: the identity is proved for every smooth orbit field. It uses only the smoothness and
the zero divergence of `W`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown.FarField

namespace Internal.DivDivSource

lemma differentiable_fderiv_of_smooth {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Space → G} (hg : ContDiff ℝ ∞ g) : Differentiable ℝ (fderiv ℝ g) :=
  (hg.fderiv_right (m := ∞) infty_add_one_le_infty).differentiable (by simp)

lemma slot_hasFDerivAt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Space → G} {x : Space} (hg : DifferentiableAt ℝ (fderiv ℝ g) x) (b : Space) :
    HasFDerivAt (fun y => fderiv ℝ g y b)
      ((ContinuousLinearMap.apply ℝ G b).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
  (ContinuousLinearMap.apply ℝ G b).hasFDerivAt.comp x hg.hasFDerivAt

lemma slot_coord_hasFDerivAt {V : Space → Space} (hV : ContDiff ℝ ∞ V) (b : Space) (k : Fin 3)
    (x : Space) :
    HasFDerivAt (fun y => fderiv ℝ V y b k)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).comp
        ((ContinuousLinearMap.apply ℝ Space b).comp (fderiv ℝ (fderiv ℝ V) x))) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).hasFDerivAt.comp x
    (slot_hasFDerivAt (differentiable_fderiv_of_smooth hV x) b)

/-- For a differentiable `V`, the derivative of `VᵢVⱼ` at `x` in a direction `b` is
`Vᵢ ∂_b Vⱼ + ∂_b Vᵢ Vⱼ`. -/
lemma product_fderiv_apply {V : Space → Space} (hV : Differentiable ℝ V) (i j : Fin 3)
    (x b : Space) :
    fderiv ℝ (fun y => V y i * V y j) x b =
      V x i * fderiv ℝ V x b j + fderiv ℝ V x b i * V x j := by
  have hP : HasFDerivAt (fun y => V y i * V y j) _ x :=
    (coord_hasFDerivAt (hV x) i).mul (coord_hasFDerivAt (hV x) j)
  rw [hP.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, PiLp.proj_apply]
  ring

/-- For a smooth `V`, the second derivative of `VᵢVⱼ` in the directions `a`, `b` is a sum of four
terms. It is `Vᵢ ∂_a∂_b Vⱼ + ∂_a Vᵢ ∂_b Vⱼ + ∂_b Vᵢ ∂_a Vⱼ + Vⱼ ∂_a∂_b Vᵢ`. -/
lemma product_second_apply {V : Space → Space} (hV : ContDiff ℝ ∞ V) (i j : Fin 3)
    (z a b : Space) :
    iteratedFDeriv ℝ 2 (fun y => V y i * V y j) z ![a, b] =
      V z i * fderiv ℝ (fderiv ℝ V) z a b j + fderiv ℝ V z a i * fderiv ℝ V z b j +
        (fderiv ℝ V z b i * fderiv ℝ V z a j + V z j * fderiv ℝ (fderiv ℝ V) z a b i) := by
  have hV1 : Differentiable ℝ V := hV.differentiable (by simp)
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ (fun y => V y k) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).contDiff.comp hV
  have hg : ContDiff ℝ ∞ (fun y => V y i * V y j) := (hc i).mul (hc j)
  have e1 : fderiv ℝ (fderiv ℝ (fun y => V y i * V y j)) z a b =
      fderiv ℝ (fun y => fderiv ℝ (fun x => V x i * V x j) y b) z a := by
    rw [(slot_hasFDerivAt (differentiable_fderiv_of_smooth hg z) b).fderiv]
    rfl
  have e2 : (fun y => fderiv ℝ (fun x => V x i * V x j) y b) =
      fun y => V y i * fderiv ℝ V y b j + fderiv ℝ V y b i * V y j :=
    funext fun y => product_fderiv_apply hV1 i j y b
  have hT : HasFDerivAt (fun y => V y i * fderiv ℝ V y b j + fderiv ℝ V y b i * V y j) _ z :=
    ((coord_hasFDerivAt (hV1 z) i).mul (slot_coord_hasFDerivAt hV b j z)).add
    ((slot_coord_hasFDerivAt hV b i z).mul (coord_hasFDerivAt (hV1 z) j))
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e1, e2, hT.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, PiLp.proj_apply,
    ContinuousLinearMap.apply_apply]
  ring

/-- For a smooth divergence free `V` and every direction `a`, `Σₖ ∂_a ∂ₖ Vₖ = 0`. -/
lemma sum_second_eq_zero {V : Space → Space} (hV : ContDiff ℝ ∞ V)
    (hdiv : ∀ y, divergenceAt V y = 0) (z a : Space) :
    ∑ k : Fin 3, fderiv ℝ (fderiv ℝ V) z a (unitVector k) k = 0 := by
  have hS : HasFDerivAt (fun y => ∑ k ∈ Finset.univ, fderiv ℝ V y (unitVector k) k) _ z :=
    HasFDerivAt.sum (u := Finset.univ)
    (fun k (_ : k ∈ Finset.univ) => slot_coord_hasFDerivAt hV (unitVector k) k z)
  have hc : (fun y => ∑ k ∈ Finset.univ, fderiv ℝ V y (unitVector k) k) = fun _ => (0 : ℝ) :=
    funext hdiv
  rw [hc] at hS
  have h0 := congrArg (fun L => L a) (hS.unique (hasFDerivAt_const (0 : ℝ) z))
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, ContinuousLinearMap.apply_apply,
    _root_.zero_apply] at h0
  exact h0

end Internal.DivDivSource

open Internal.DivDivSource in
/-- The proposition `PressureSourceDivDiv`. For every smooth orbit field `(W, q, P, R)` and all `s`,
`z`, `pressureSource W s z = divDivSource (pairTensor W W s) z`. -/
theorem pressureSourceDivDiv_holds : PressureSourceDivDiv := by
  intro W q P R hW s z
  have hw : ContDiff ℝ ∞ (W s) := hW.smooth_field.comp (contDiff_const.prodMk contDiff_id)
  have hdiv : ∀ y, divergenceAt (W s) y = 0 := hW.divergence s
  have hsym : IsSymmSndFDerivAt ℝ (W s) z := hw.contDiffAt.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top)
  have h1 : ∑ i : Fin 3, ∑ j : Fin 3,
      W s z i * fderiv ℝ (fderiv ℝ (W s)) z (unitVector i) (unitVector j) j = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, sum_second_eq_zero hw hdiv, mul_zero]
  have h2 : ∑ i : Fin 3, ∑ j : Fin 3,
      fderiv ℝ (W s) z (unitVector i) i * fderiv ℝ (W s) z (unitVector j) j = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum]
    have h := hdiv z
    simp only [divergenceAt] at h
    rw [h, mul_zero]
  have h3 : ∑ i : Fin 3, ∑ j : Fin 3,
      fderiv ℝ (W s) z (unitVector j) i * fderiv ℝ (W s) z (unitVector i) j =
        pressureSource W s z := by
    simp only [pressureSource]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h4 : ∑ i : Fin 3, ∑ j : Fin 3,
      W s z j * fderiv ℝ (fderiv ℝ (W s)) z (unitVector i) (unitVector j) i = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum]
    have h : ∑ i : Fin 3, fderiv ℝ (fderiv ℝ (W s)) z (unitVector i) (unitVector j) i =
        ∑ i : Fin 3, fderiv ℝ (fderiv ℝ (W s)) z (unitVector j) (unitVector i) i :=
      Finset.sum_congr rfl fun i _ => by rw [hsym]
    rw [h, sum_second_eq_zero hw hdiv, mul_zero]
  simp only [divDivSource, pairTensor, tensorField, product_second_apply hw,
    Finset.sum_add_distrib]
  rw [h1, h2, h3, h4]
  ring

end Breakdown.FarField
