/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeSplineDeriv
public import NavierStokes.Unforced.CertCell.ShapeOriginProfile
public import PDE.Analysis.Calculus.ContDiff
public import PDE.Analysis.Calculus.Deriv
public import PDE.Analysis.Calculus.FDeriv

/-!
# Each key field is divergence free

In shape data the model profile is a sum of key fields, so it is divergence free if each key field
is. The main result is `Breakdown.CertCell.GivenShape.keyDivergenceFree_of`: if
`FramedDivergenceFormula`, `JoinedSplineSmooth`, `TypeOneKeySmooth` and `TypeTwoKeySmooth` hold,
then `complexDivergence (keyVector P κ (D.amp κ) σ) y = 0` at every `σ` and `y`
(`KeyDivergenceFree`). This is for valid shape parameters `P`, valid field data `D` and
`κ ∈ D.keys`. `Breakdown.CertCell.GivenShape.keyDivergenceFree_closed` discharges the four
hypotheses.

## Motivation

The model profile of a certificate must be divergence free. In shape data it is a sum of key
fields, so it is enough that each key field is divergence free. The key fields are built so
that this holds: this module checks it. It serves the shape step of the cell layer
(question `unforced`).

## The idea

A key field is `e^{iψ} (U₀ r̂ + U₁ p̂ + U₂ â)`, where `r̂` is the radial unit vector, `p̂` and
`â` are the polar and azimuthal unit vectors times the sine of the polar angle, and `U` depends
on the chart coordinates `(t, x)`. Away from the axis its divergence is `e^{iψ} / ‖y‖` times
`S U₀ + 2 U₀ - ∂ₓ((1 - x²) U₁) + i k U₂`, where `S = t (1 - t) ∂ₜ + i j s(t)` is the radial
derivative `r ∂ᵣ` together with the derivative of the radial phase, and `k` is the angular
wavenumber (`FramedDivergenceFormula`). For a key with `k ≠ 0` (type one) the third component
is defined as `(i / k) (S U₀ + 2 U₀ - ∂ₓ((1 - x²) U₁))`, and the bracket vanishes by algebra.
For a key with `k = 0` (type two) the first two components come from a stream function
`Φ = p(t) (1 - x²) Ψ`: `U₀ = -∂ₓ Φ` and `(1 - x²) U₁ = -(S Φ + 2 Φ)`. The bracket is then
`∂ₓ S Φ - S ∂ₓ Φ`, which vanishes because the mixed second derivatives of a twice continuously
differentiable function are equal. This gives zero divergence at the points with `y 1 ≠ 0`.
These points are dense and the divergence of a continuously differentiable field is
continuous, so it vanishes everywhere.

## Main results

* **definition** `Breakdown.CertCell.GivenShape.FramedDivergenceFormula`: the proposition that
  for all valid shape parameters, all keys, all component functions `U` that are differentiable
  at the chart point of `y`, and all `y` with `y 1 ≠ 0`, the divergence of the framed field is
  given by the formula above.
* **all** `Breakdown.CertCell.GivenShape.keyDivergenceFree_of`: assume
  `FramedDivergenceFormula`, `JoinedSplineSmooth`, `TypeOneKeySmooth` and `TypeTwoKeySmooth`.
  Then `KeyDivergenceFree` holds: for valid shape parameters `P`, valid field data `D` and
  `κ` in `D.keys`, `complexDivergence (keyVector P κ (D.amp κ) σ) y = 0` at every `σ` and `y`.

The 21 private lemmas are the two cancellations, the equality of mixed partial derivatives,
the density argument, and the differentiability of the reduced components at chart times
`t < 1`.

## Relations

The module uses `Breakdown.CertCell.GivenShape.splineDerivatives_holds` of
`NavierStokes.Unforced.CertCell.ShapeSplineDeriv` and
`Breakdown.CertCell.GivenShape.originProfileSmooth` of
`NavierStokes.Unforced.CertCell.ShapeOriginProfile`. The divergence formula is proved in
`NavierStokes.Unforced.CertCell.ShapeSphericalDiv`. In
`NavierStokes.Unforced.CertCell.CellLayerJunctions` the theorem
`Breakdown.CertCell.GivenShape.keyDivergenceFree_closed` discharges the four hypotheses, and
`NavierStokes.Unforced.CertCell.ShapeFieldDiv` passes from the keys to the field.

## What stays open

The divergence formula and the smoothness of splines and of key fields are hypotheses of
`keyDivergenceFree_of`. The library proves all four, so nothing is left to a certificate.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline radialVec polarVecQ azimVecQ heightRatio heightDeriv radialScale weightPoly)

namespace Internal

private theorem typeOne_reduced_cancel (P : ShapeParams) (hP : IsShapeParams P) (κ : FieldKey) (A : KeyAmp)
    (h : κ.label.1 ≠ 0) (t x : ℝ) :
    shiftedScale P κ.phaseIndex (fun t x => reducedComps P κ A t x 0) t x + 2 * reducedComps P κ A t x 0 -
      heightDeriv (fun t x => polarFactor x * reducedComps P κ A t x 1) t x +
      Complex.I * (labelAzimuth P.azimuthOrder κ.label : ℂ) * reducedComps P κ A t x 2 = 0 := by
  have hk : (labelAzimuth P.azimuthOrder κ.label : ℂ) ≠ 0 := by
    have hm : (P.azimuthOrder : ℤ) ≠ 0 := by exact_mod_cast hP.azimuthOrder_pos.ne'
    exact_mod_cast mul_ne_zero h hm
  simp only [reducedComps, ite_eq_right h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  generalize (labelAzimuth P.azimuthOrder κ.label : ℂ) = k at hk ⊢
  generalize shiftedScale P κ.phaseIndex _ t x + _ - _ = X
  field_simp
  rw [Complex.I_sq]
  ring

private theorem typeTwo_reduced_cancel (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (h : κ.label.1 = 0) {t x : ℝ}
    (hΦ : ContDiffAt ℝ 2 (fun z : ℝ × ℝ =>
      weightPoly 1 A.highOrder z.1 * (polarFactor z.2 * streamValue P A z.1 z.2)) (t, x)) :
    shiftedScale P κ.phaseIndex (fun t x => reducedComps P κ A t x 0) t x + 2 * reducedComps P κ A t x 0 -
      heightDeriv (fun t x => polarFactor x * reducedComps P κ A t x 1) t x +
      Complex.I * (labelAzimuth P.azimuthOrder κ.label : ℂ) * reducedComps P κ A t x 2 = 0 := by
  set Φ : ℝ → ℝ → ℂ := fun t x => weightPoly 1 A.highOrder t * (polarFactor x * streamValue P A t x) with hΦdef
  set c : ℝ → ℂ := fun t => Complex.I * (((κ.phaseIndex : ℝ) * phaseSlope P t : ℝ) : ℂ) with hcdef
  have hk : (labelAzimuth P.azimuthOrder κ.label : ℂ) = 0 := by simp [labelAzimuth, h]
  have h0 : (fun t x => reducedComps P κ A t x 0) = fun t x => -deriv (fun x' => Φ t x') x := by
    funext t x
    simp only [reducedComps, ite_eq_left h, Matrix.cons_val_zero, heightDeriv, hΦdef]
    rw [deriv_const_mul_field']
  have h1 : (fun t x => polarFactor x * reducedComps P κ A t x 1) =
      fun t x => -(((t * (1 - t) : ℝ) : ℂ) * deriv (fun t' => Φ t' x) t + c t * Φ t x + 2 * Φ t x) := by
    funext t x
    simp only [reducedComps, ite_eq_left h, Matrix.cons_val_one, Matrix.cons_val_zero, shiftedScale, radialScale,
      hΦdef, hcdef]
    have : (fun t' => weightPoly 1 A.highOrder t' * (polarFactor x * streamValue P A t' x)) =
        fun t' => polarFactor x * (weightPoly 1 A.highOrder t' * streamValue P A t' x) := by
      funext t'
      ring
    rw [this, deriv_const_mul_field']
    ring
  have h0' : reducedComps P κ A t x 0 = -deriv (fun x' => Φ t x') x := congrFun (congrFun h0 t) x
  rw [hk, h0, h1, h0']
  unfold shiftedScale radialScale heightDeriv
  have := mul_deriv_add_mul_comm_neg_deriv (Φ := Φ) c hΦ
  simp only [hcdef] at this ⊢
  linear_combination this

private theorem divergence_of_dense {f : Space → Fin 3 → ℂ} (hf : ContDiff ℝ 1 f)
    (h : ∀ y : Space, y 1 ≠ 0 → complexDivergence f y = 0) (y : Space) : complexDivergence f y = 0 := by
  have hc : Continuous (complexDivergence f) := by
    unfold complexDivergence
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_apply i).comp ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  set g : ℝ → ℂ := fun ε => complexDivergence f (y + ε • unitVector 1) with hg
  have hgc : Continuous g := hc.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hext : g = fun _ => 0 := by
    refine Continuous.ext_on (dense_compl_singleton (-y 1)) hgc continuous_const fun ε hε => ?_
    apply h
    have hne : ε ≠ -y 1 := hε
    intro h0
    simp [unitVector] at h0
    exact hne (by linear_combination h0)
  have := congrFun hext 0
  simpa [hg] using this


private theorem weightPoly_c2 (e0 e1 : ℕ) : ContDiff ℝ 2 (weightPoly e0 e1) :=
  contDiff_ofReal_comp (g := fun t : ℝ => t ^ e0 * (1 - t) ^ e1) (by fun_prop)

private theorem polarFactor_c2 : ContDiff ℝ 2 polarFactor :=
  contDiff_ofReal_comp (g := fun x : ℝ => 1 - x ^ 2) (by fun_prop)

private theorem axisFactor_c2 : ContDiff ℝ 2 axisFactor :=
  contDiff_ofReal_comp (g := fun x : ℝ => (1 - x ^ 2) ^ 2) (by fun_prop)

private theorem phaseSlope_differentiableAt {P : ShapeParams} (hP : IsShapeParams P) {t : ℝ} (ht : t < 1) :
    DifferentiableAt ℝ (phaseSlope P) t := by
  obtain ⟨δ, hδ, hf⟩ := hP.phase.smooth
  have hd : ContDiffOn ℝ 2 (deriv P.radialPhase) (Set.Ioi (-δ)) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 2) isOpen_Ioi).1 (show ContDiffOn ℝ (2 + 1) _ _ from hf)).2.2
  have hr : DifferentiableAt ℝ (chartRadius P) t := by
    unfold chartRadius
    exact (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => P.chartLength * t) t).div (by fun_prop)
      (sub_ne_zero.2 ht.ne')
  have hmem : chartRadius P t ^ 2 ∈ Set.Ioi (-δ) := by
    simp only [Set.mem_Ioi]
    nlinarith [sq_nonneg (chartRadius P t)]
  have hdd : DifferentiableAt ℝ (deriv P.radialPhase) (chartRadius P t ^ 2) :=
    (hd.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hmem)
  unfold phaseSlope
  have hc := hdd.comp t (hr.pow 2)
  exact ((hr.pow 2).const_mul 2).mul hc


private theorem streamValue_contDiffAt (hsm : JoinedSplineSmooth) {P : ShapeParams} (hP : IsShapeParams P) {A : KeyAmp}
    (hS : IsJoinedSpline 2 2 A.stream) {t x : ℝ} (ht : t < 1) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => streamValue P A z.1 z.2) (t, x) := by
  have hg0 : ContDiffAt ℝ 2 P.origin.eval t :=
    ((originProfileSmooth P.origin hP.origin).1).contDiffAt (Iio_mem_nhds ht)
  have hg : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => P.origin.eval z.1 * z.2) (t, x) :=
    (hg0.comp (t, x) contDiffAt_fst).mul contDiffAt_snd
  have hc : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => ((P.origin.eval z.1 * z.2 : ℝ) : ℂ)) (t, x) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (t, x) hg
  have hs : ContDiff ℝ 2 (fun z : ℝ × ℝ => A.stream.evalHalf z.1 z.2) := by
    simpa using hsm 2 2 A.stream hS
  unfold streamValue
  exact (contDiffAt_const.mul hc).add hs.contDiffAt

private theorem typeTwo_product_contDiffAt (hsm : JoinedSplineSmooth) {P : ShapeParams} (hP : IsShapeParams P)
    {A : KeyAmp} (hS : IsJoinedSpline 2 2 A.stream) {t x : ℝ} (ht : t < 1) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ =>
      weightPoly 1 A.highOrder z.1 * (polarFactor z.2 * streamValue P A z.1 z.2)) (t, x) :=
  ((weightPoly_c2 1 A.highOrder).contDiffAt.comp (t, x) contDiffAt_fst).mul
    ((polarFactor_c2.contDiffAt.comp (t, x) contDiffAt_snd).mul (streamValue_contDiffAt hsm hP hS ht))

private theorem typeTwo_components_differentiableAt (hsm : JoinedSplineSmooth) {P : ShapeParams} (hP : IsShapeParams P)
    {κ : FieldKey} {A : KeyAmp} (h : κ.label.1 = 0) (hS : IsJoinedSpline 2 2 A.stream)
    (hG : IsJoinedSpline 1 1 A.swirl) {t x : ℝ} (ht : t < 1) (c : Fin 3) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ => reducedComps P κ A z.1 z.2 c) (t, x) := by
  have hp := (weightPoly_c2 1 A.highOrder).differentiable (by norm_num)
  have hpf : DifferentiableAt ℝ (fun z : ℝ × ℝ => weightPoly 1 A.highOrder z.1) (t, x) :=
    differentiableAt_comp_fst (hp t)
  have hΨ := streamValue_contDiffAt hsm hP hS (x := x) ht
  have hH : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => polarFactor z.2 * streamValue P A z.1 z.2) (t, x) :=
    (polarFactor_c2.contDiffAt.comp (t, x) contDiffAt_snd).mul hΨ
  have hK : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => weightPoly 1 A.highOrder z.1 * streamValue P A z.1 z.2) (t, x) :=
    ((weightPoly_c2 1 A.highOrder).contDiffAt.comp (t, x) contDiffAt_fst).mul hΨ
  have dH := (differentiableAt_partial_deriv_of_contDiffAt (F := fun t x => polarFactor x * streamValue P A t x) hH).2
  have dK := (differentiableAt_partial_deriv_of_contDiffAt (F := fun t x => weightPoly 1 A.highOrder t * streamValue P A t x) hK).1
  have dΨ : DifferentiableAt ℝ (fun z : ℝ × ℝ => streamValue P A z.1 z.2) (t, x) :=
    hΨ.differentiableAt (by norm_num)
  have dG : DifferentiableAt ℝ (fun z : ℝ × ℝ => A.swirl.evalHalf z.1 z.2) (t, x) :=
    spline_differentiable hsm hG le_rfl le_rfl (t, x)
  have hs : DifferentiableAt ℝ (fun z : ℝ × ℝ => phaseSlope P z.1) (t, x) :=
    differentiableAt_comp_fst (phaseSlope_differentiableAt hP ht)
  have hs' : DifferentiableAt ℝ (fun z : ℝ × ℝ =>
      Complex.I * (((κ.phaseIndex : ℝ) * phaseSlope P z.1 : ℝ) : ℂ)) (t, x) :=
    (differentiableAt_const _).mul (Complex.ofRealCLM.differentiableAt.comp (t, x) (hs.const_mul _))
  have hr : DifferentiableAt ℝ (fun z : ℝ × ℝ => ((z.1 * (1 - z.1) : ℝ) : ℂ)) (t, x) :=
    differentiableAt_comp_fst (g := fun s : ℝ => ((s * (1 - s) : ℝ) : ℂ))
      ((Complex.ofRealCLM.differentiable.comp (by fun_prop : Differentiable ℝ fun s : ℝ => s * (1 - s))) t)
  fin_cases c
  · simp only [reducedComps, ite_eq_left h, heightDeriv]
    exact (hpf.mul dH).neg
  · simp only [reducedComps, ite_eq_left h, shiftedScale, radialScale]
    exact (((hr.mul dK).add (hs'.mul (hpf.mul dΨ))).add ((differentiableAt_const _).mul (hpf.mul dΨ))).neg
  · simp only [reducedComps, ite_eq_left h]
    exact hpf.mul dG


private theorem typeOne_components_differentiableAt (hsm : JoinedSplineSmooth) {P : ShapeParams} (hP : IsShapeParams P)
    {κ : FieldKey} {A : KeyAmp} (h : κ.label.1 ≠ 0) (hA : IsJoinedSpline 2 1 A.radial)
    (hB : IsJoinedSpline 1 2 A.polar) {t x : ℝ} (ht : t < 1) (c : Fin 3) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ => reducedComps P κ A z.1 z.2 c) (t, x) := by
  obtain ⟨hw, hwd⟩ := differentiable_deriv_of_contDiff_two (weightPoly_c2 A.lowOrder A.highOrder)
  obtain ⟨hq, hqd⟩ := differentiable_deriv_of_contDiff_two polarFactor_c2
  obtain ⟨ha, had⟩ := differentiable_deriv_of_contDiff_two axisFactor_c2
  have dA := spline_differentiable hsm hA (by norm_num) (by norm_num)
  have dB := spline_differentiable hsm hB (by norm_num) (by norm_num)
  have dAt := spline_differentiable hsm ((splineDerivatives_holds 2 1 A.radial hA).1 (by norm_num)).1 le_rfl le_rfl
  have dBx := spline_differentiable hsm ((splineDerivatives_holds 1 2 A.polar hB).2 (by norm_num)).1 le_rfl le_rfl
  have wf : DifferentiableAt ℝ (fun z : ℝ × ℝ => weightPoly A.lowOrder A.highOrder z.1) (t, x) :=
    differentiableAt_comp_fst (hw t)
  have wdf : DifferentiableAt ℝ (fun z : ℝ × ℝ => deriv (weightPoly A.lowOrder A.highOrder) z.1) (t, x) :=
    differentiableAt_comp_fst (hwd t)
  have af : DifferentiableAt ℝ (fun z : ℝ × ℝ => axisFactor z.2) (t, x) := differentiableAt_comp_snd (ha x)
  have adf : DifferentiableAt ℝ (fun z : ℝ × ℝ => deriv axisFactor z.2) (t, x) := differentiableAt_comp_snd (had x)
  have qf : DifferentiableAt ℝ (fun z : ℝ × ℝ => polarFactor z.2) (t, x) := differentiableAt_comp_snd (hq x)
  have qdf : DifferentiableAt ℝ (fun z : ℝ × ℝ => deriv polarFactor z.2) (t, x) := differentiableAt_comp_snd (hqd x)
  have U0 : DifferentiableAt ℝ (fun z : ℝ × ℝ =>
      weightPoly A.lowOrder A.highOrder z.1 * axisFactor z.2 * A.radial.evalHalf z.1 z.2) (t, x) :=
    (wf.mul af).mul (dA (t, x))
  have U1 : DifferentiableAt ℝ (fun z : ℝ × ℝ =>
      weightPoly A.lowOrder A.highOrder z.1 * axisFactor z.2 * A.polar.evalHalf z.1 z.2) (t, x) :=
    (wf.mul af).mul (dB (t, x))
  have D1 : DifferentiableAt ℝ (fun z : ℝ × ℝ => deriv (fun t' =>
      weightPoly A.lowOrder A.highOrder t' * axisFactor z.2 * A.radial.evalHalf t' z.2) z.1) (t, x) := by
    have e : (fun z : ℝ × ℝ => deriv (fun t' =>
        weightPoly A.lowOrder A.highOrder t' * axisFactor z.2 * A.radial.evalHalf t' z.2) z.1) =
        fun z => deriv (weightPoly A.lowOrder A.highOrder) z.1 * axisFactor z.2 * A.radial.evalHalf z.1 z.2 +
          weightPoly A.lowOrder A.highOrder z.1 * axisFactor z.2 * (tDerivSpline A.radial).evalHalf z.1 z.2 := by
      funext z
      exact ((((hw z.1).hasDerivAt).mul_const (axisFactor z.2)).mul
        (spline_hasDerivAt_t hsm hA (by norm_num) (by norm_num) z.1 z.2)).deriv
    rw [e]
    exact ((wdf.mul af).mul (dA (t, x))).add ((wf.mul af).mul (dAt (t, x)))
  have D2 : DifferentiableAt ℝ (fun z : ℝ × ℝ => deriv (fun x' => polarFactor x' *
      (weightPoly A.lowOrder A.highOrder z.1 * axisFactor x' * A.polar.evalHalf z.1 x')) z.2) (t, x) := by
    have e : (fun z : ℝ × ℝ => deriv (fun x' => polarFactor x' *
        (weightPoly A.lowOrder A.highOrder z.1 * axisFactor x' * A.polar.evalHalf z.1 x')) z.2) =
        fun z => deriv polarFactor z.2 *
            (weightPoly A.lowOrder A.highOrder z.1 * axisFactor z.2 * A.polar.evalHalf z.1 z.2) +
          polarFactor z.2 * (weightPoly A.lowOrder A.highOrder z.1 * deriv axisFactor z.2 * A.polar.evalHalf z.1 z.2 +
            weightPoly A.lowOrder A.highOrder z.1 * axisFactor z.2 * (xDerivSpline A.polar).evalHalf z.1 z.2) := by
      funext z
      exact ((hq z.2).hasDerivAt.mul ((((ha z.2).hasDerivAt).const_mul (weightPoly A.lowOrder A.highOrder z.1)).mul
        (spline_hasDerivAt_x hsm hB (by norm_num) (by norm_num) z.1 z.2))).deriv
    rw [e]
    exact (qdf.mul U1).add (qf.mul (((wf.mul adf).mul (dB (t, x))).add ((wf.mul af).mul (dBx (t, x)))))
  have hs : DifferentiableAt ℝ (fun z : ℝ × ℝ => phaseSlope P z.1) (t, x) :=
    differentiableAt_comp_fst (phaseSlope_differentiableAt hP ht)
  have hs' : DifferentiableAt ℝ (fun z : ℝ × ℝ =>
      Complex.I * (((κ.phaseIndex : ℝ) * phaseSlope P z.1 : ℝ) : ℂ)) (t, x) :=
    (differentiableAt_const _).mul (Complex.ofRealCLM.differentiableAt.comp (t, x) (hs.const_mul _))
  have hr : DifferentiableAt ℝ (fun z : ℝ × ℝ => ((z.1 * (1 - z.1) : ℝ) : ℂ)) (t, x) :=
    differentiableAt_comp_fst (g := fun s : ℝ => ((s * (1 - s) : ℝ) : ℂ))
      ((Complex.ofRealCLM.differentiable.comp (by fun_prop : Differentiable ℝ fun s : ℝ => s * (1 - s))) t)
  fin_cases c
  · simp only [reducedComps, ite_eq_right h]
    exact U0
  · simp only [reducedComps, ite_eq_right h]
    exact U1
  · simp only [reducedComps, ite_eq_right h, shiftedScale, radialScale, heightDeriv]
    exact (differentiableAt_const _).mul ((((hr.mul D1).add (hs'.mul U0)).add
      ((differentiableAt_const _).mul U0)).sub D2)

end Internal

/-- The proposition that gives the divergence of a key phase times a field with components `U` in
the frame `radialVec`, `polarVecQ`, `azimVecQ`. For valid shape parameters `P`, `y 1 ≠ 0` and `U`
differentiable at `(t, x) = (chartCoord P y, heightRatio y)`, the `complexDivergence` at `y` is
`keyPhase P κ σ y / ‖y‖` times a bracket. The bracket is `shiftedScale P κ.phaseIndex (fun t x => U
t x 0) t x + 2 * U t x 0 - heightDeriv (fun t x => polarFactor x * U t x 1) t x + Complex.I *
labelAzimuth P.azimuthOrder κ.label * U t x 2`. -/
def FramedDivergenceFormula : Prop :=
  ∀ (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (U : ℝ → ℝ → Fin 3 → ℂ) (y : Space), IsShapeParams P → y 1 ≠ 0 →
    (∀ c, DifferentiableAt ℝ (fun z : ℝ × ℝ => U z.1 z.2 c) (chartCoord P y, heightRatio y)) →
    complexDivergence (fun z i => keyPhase P κ σ z *
      (U (chartCoord P z) (heightRatio z) 0 * (radialVec z i : ℂ) +
        U (chartCoord P z) (heightRatio z) 1 * (polarVecQ z i : ℂ) +
        U (chartCoord P z) (heightRatio z) 2 * (azimVecQ z i : ℂ))) y =
      keyPhase P κ σ y / (‖y‖ : ℂ) *
        (shiftedScale P κ.phaseIndex (fun t x => U t x 0) (chartCoord P y) (heightRatio y) +
          2 * U (chartCoord P y) (heightRatio y) 0 -
          heightDeriv (fun t x => polarFactor x * U t x 1) (chartCoord P y) (heightRatio y) +
          Complex.I * (labelAzimuth P.azimuthOrder κ.label : ℂ) * U (chartCoord P y) (heightRatio y) 2)

/-- Each key field of valid shape data is divergence free, given the divergence formula and
smoothness. If `FramedDivergenceFormula`, `JoinedSplineSmooth`, `TypeOneKeySmooth` and
`TypeTwoKeySmooth` hold, then `KeyDivergenceFree` holds: for valid shape parameters `P`, valid field
data `D` and `κ ∈ D.keys`, `complexDivergence (keyVector P κ (D.amp κ) σ) y = 0` at every `σ` and
`y`. The proof applies the divergence formula at the points with `y 1 ≠ 0`, where the bracket
vanishes by `typeOne_reduced_cancel` for keys with `κ.label.1 ≠ 0` and by `typeTwo_reduced_cancel`
for keys with `κ.label.1 = 0`, and extends to all points because these are dense and the divergence
of a `C¹` field is continuous (`divergence_of_dense`). -/
theorem keyDivergenceFree_of (hdiv : FramedDivergenceFormula) (hsm : JoinedSplineSmooth)
    (h1 : TypeOneKeySmooth) (h2 : TypeTwoKeySmooth) : KeyDivergenceFree := by
  intro P D κ σ y hP hD hκ
  have hf : ContDiff ℝ 1 (keyVector P κ (D.amp κ) σ) := by
    by_cases h : κ.label.1 = 0
    · exact (h2 P D κ σ hP hD hκ h).smooth
    · exact (h1 P D κ σ hP hD hκ h).smooth
  refine Internal.divergence_of_dense hf (fun y hy => ?_) y
  have ht : chartCoord P y < 1 := by
    unfold chartCoord
    rw [div_lt_one (by positivity [hP.chartLength_pos])]
    linarith [hP.chartLength_pos]
  have hU : ∀ c, DifferentiableAt ℝ (fun z : ℝ × ℝ => reducedComps P κ (D.amp κ) z.1 z.2 c)
      (chartCoord P y, heightRatio y) := by
    intro c
    by_cases h : κ.label.1 = 0
    · exact Internal.typeTwo_components_differentiableAt hsm hP h (hD.stream_class κ hκ h)
        (hD.swirl_class κ hκ h) ht c
    · exact Internal.typeOne_components_differentiableAt hsm hP h (hD.radial_class κ hκ h)
        (hD.polar_class κ hκ h) ht c
  refine (hdiv P κ σ (reducedComps P κ (D.amp κ)) y hP hy hU).trans ?_
  by_cases h : κ.label.1 = 0
  · rw [Internal.typeTwo_reduced_cancel P κ (D.amp κ) h
      (Internal.typeTwo_product_contDiffAt hsm hP (hD.stream_class κ hκ h) ht), mul_zero]
  · rw [Internal.typeOne_reduced_cancel P hP κ (D.amp κ) h, mul_zero]

end GivenShape

end CertCell

end Breakdown
