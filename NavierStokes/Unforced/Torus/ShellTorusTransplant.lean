/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.ShellTorusBase
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic

/-!
# The product field of a transplanted test field is the advection term of the shell data

## Motivation

The shell data of an element of the torus are defined by its Fourier series at rescaled
points. Do they give back the advection term with a transplanted test field? The factorization
of the linearized term on the torus needs this (question `unforced`), for the chain `torus`.

## The idea

Almost every point of the cell lies in the open cell, and there `simCoord μ x` is
`(x - center)/√μ`. For a test field `φ` with support in the ball of radius `b` and a shell
scale `(μ, b)`, the chain rule gives the derivative of `μ^(1/4) transplantField μ φ` at such
a point as `μ^(1/4) μ⁻¹` times the derivative of `φ` at the rescaled point. The shell data of
`z` carry the factors `μ^(3/4)` for the gradient and `μ^(1/4)` for the values. So the product
field of the transplanted field and `z` is `μ⁻¹` times the advection term of the shell data,
taken at `simCoord μ x`.

## Main results

* **all** `Breakdown.Periodic.ShellTorus.Internal.productField_transplant`: if
  `TransplantSmooth` holds, then for every test field `φ` with support in the ball of radius
  `b`, every shell scale `(μ, b)` and every `z` in `V`, almost everywhere on the cell
  `productField (μ^(1/4) transplantField μ φ) z x`
  `= μ⁻¹ (advectShell φ b (restrictTorus μ b z)) (simCoord μ x)`.
* **all** `Breakdown.Periodic.ShellTorus.Internal.advectShell_restrict_ae`: the function
  `advectShell φ b (restrictTorus μ b z)` written out almost everywhere on `ℝ³`.
* **all** `Breakdown.Periodic.ShellTorus.Internal.fderiv_transplant_open_cell`: the derivative
  of the transplanted test field in the open cell.

And three further lemmas on the open cell and on the affine change of variables.

## Relations

The module uses the definitions of `NavierStokes.Unforced.Torus.ShellDefs` and lemmas of
`NavierStokes.Unforced.Torus.ShellTorusBase`. `NavierStokes.Unforced.Torus.ShellTorus` uses
`productField_transplant` in `Breakdown.Periodic.ShellTorus.Internal.advCoef_transplant`.

## What stays open

`TransplantSmooth` is a hypothesis; `NavierStokes.Unforced.Torus.Transplant` proves it.
Nothing else is assumed.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Breakdown.Periodic

namespace ShellTorus.Internal

theorem ae_mem_open_cell : ∀ᵐ x ∂(volume.restrict cell), ∀ i, x i ∈ Ioo (0 : ℝ) 1 := by
  have hnull : volume (⋃ i : Fin 3, ({x : Space | x i = 0} ∪ {x : Space | x i = 1})) = 0 :=
    measure_iUnion_null fun i => measure_union_null (volume_coord_eq i 0) (volume_coord_eq i 1)
  refine (ae_restrict_iff' isCompact_cell.isClosed.measurableSet).mpr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx hxc i
  have h1 : x i ∈ Icc (0 : ℝ) 1 := hxc i
  exact ⟨lt_of_le_of_ne h1.1 fun h => hx (mem_iUnion.mpr ⟨i, Or.inl h.symm⟩),
    lt_of_le_of_ne h1.2 fun h => hx (mem_iUnion.mpr ⟨i, Or.inr h⟩)⟩

theorem simCoord_open_cell (μ : ℝ) {x : Space} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) :
    simCoord μ x = (Real.sqrt μ)⁻¹ • (x - center) := by
  rw [simCoord, wrap_eq_self fun i => Ioo_subset_Ico_self (hx i)]

/-- At a point `x` of the open cell, the derivative of `μ^(1/4) transplantField μ φ` is
`μ^(1/4) (√μ)⁻¹ (√μ)⁻¹` times that of `φ` at `(√μ)⁻¹ (x - center)`. Here `φ` is a test field and the
open cell is the set of `x` with `0 < xᵢ < 1` for all `i`. -/
theorem fderiv_transplant_open_cell (μ : ℝ) (φ : Space → Space) (hφ : IsTestField φ) {x : Space}
    (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (v : Space) :
    fderiv ℝ (fun x' => μ ^ (1 / 4 : ℝ) • transplantField μ φ x') x v =
      (μ ^ (1 / 4 : ℝ) * ((Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹)) •
        fderiv ℝ φ ((Real.sqrt μ)⁻¹ • (x - center)) v := by
  have hev : (fun x' => μ ^ (1 / 4 : ℝ) • transplantField μ φ x') =ᶠ[𝓝 x]
      fun x' => μ ^ (1 / 4 : ℝ) • ((Real.sqrt μ)⁻¹ • φ ((Real.sqrt μ)⁻¹ • (x' - center))) := by
    have h : ∀ᶠ x' in 𝓝 x, ∀ i, x' i ∈ Ioo (0 : ℝ) 1 :=
      Filter.eventually_all.2 fun i =>
        (PiLp.continuous_apply 2 _ i).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (hx i))
    filter_upwards [h] with x' hx'
    rw [transplantField, simCoord_open_cell μ hx']
  have hL0 := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const center).const_smul (Real.sqrt μ)⁻¹
  have hL : HasFDerivAt (fun x' : Space => (Real.sqrt μ)⁻¹ • (x' - center))
      ((Real.sqrt μ)⁻¹ • ContinuousLinearMap.id ℝ Space) x := hL0
  have hφd : HasFDerivAt φ (fderiv ℝ φ ((Real.sqrt μ)⁻¹ • (x - center))) ((Real.sqrt μ)⁻¹ • (x - center)) :=
    ((contDiff_one hφ.1).differentiable one_ne_zero _).hasFDerivAt
  have hd0 := ((hφd.comp x hL).const_smul (Real.sqrt μ)⁻¹).const_smul (μ ^ (1 / 4 : ℝ))
  have hd : HasFDerivAt (fun x' => μ ^ (1 / 4 : ℝ) • ((Real.sqrt μ)⁻¹ • φ ((Real.sqrt μ)⁻¹ • (x' - center))))
      (μ ^ (1 / 4 : ℝ) • ((Real.sqrt μ)⁻¹ • ((fderiv ℝ φ ((Real.sqrt μ)⁻¹ • (x - center))).comp
        ((Real.sqrt μ)⁻¹ • ContinuousLinearMap.id ℝ Space)))) x := hd0
  rw [hev.fderiv_eq, hd.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul, mul_assoc]

theorem qmp_simAffine {μ : ℝ} (hμ : 0 < μ) :
    QuasiMeasurePreserving (fun x : Space => (Real.sqrt μ)⁻¹ • (x - center)) volume volume :=
  (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero (Real.sqrt_pos.2 hμ).ne')).comp
    (measurePreserving_sub_right volume center).quasiMeasurePreserving

/-- For a shell scale `(μ, b)` and a test field `φ`, `advectShell φ b (restrictTorus μ b z)` is
almost everywhere an explicit field cut to the ball of radius `b`. At `y` in the ball it is
`∑ⱼ (φⱼ(y) μ^(3/4) gⱼ(c) + μ^(1/4) Zⱼ(c) ∂ⱼφ(y))` with `c = center + √μ y`. Here
`gⱼ = realVec (torusSeries 2 (gradCoef j z) ·)` and `Z = realVec (torusSeries 6 (coeff z) ·)`. -/
theorem advectShell_restrict_ae (φ : Space → Space) (hφ : IsTestField φ) (b μ : ℝ)
    (hμ : IsShellScale μ b) (z : V) :
    ∀ᵐ y ∂volume, (advectShell φ hφ b (restrictTorus μ b z) : Space → Space) y =
      (Metric.closedBall (0 : Space) b).indicator (fun y => ∑ j : Fin 3,
        (φ y j • (μ ^ (3 / 4 : ℝ) • Freq.realVec (torusSeries 2 (gradCoef j z) (center + Real.sqrt μ • y))) +
          (μ ^ (1 / 4 : ℝ) • Freq.realVec (torusSeries 6 (coeff z) (center + Real.sqrt μ • y))) j •
            Freq.partialField φ j y)) y := by
  set ζ := restrictTorus μ b z with hζdef
  have hζ : ζ = ((fun j => Freq.toLpOrZero 2 ((Metric.closedBall (0 : Space) b).indicator
        (fun y => (μ ^ (3 / 4 : ℝ)) •
          Freq.realVec (torusSeries 2 (gradCoef j z) (center + Real.sqrt μ • y))))),
      Freq.toLpOrZero 6 ((Metric.closedBall (0 : Space) b).indicator
        (fun y => (μ ^ (1 / 4 : ℝ)) •
          Freq.realVec (torusSeries 6 (coeff z) (center + Real.sqrt μ • y))))) := by
    show restrictTorusFun μ b z = _
    rw [restrictTorusFun, ite_eq_left hμ]
  have h1 : ∀ j, (ζ.1 j : Space → Space) =ᵐ[volume] (Metric.closedBall (0 : Space) b).indicator
      (fun y => (μ ^ (3 / 4 : ℝ)) • Freq.realVec (torusSeries 2 (gradCoef j z) (center + Real.sqrt μ • y))) := by
    intro j
    have hm := (ShellDefs.Internal.norm_shell_le 2 (by norm_num) hμ three_quarters_eq_mul_toReal_half
      (torusSeries 2 (gradCoef j z))).1
    rw [hζ]
    simp only
    rw [Freq.toLpOrZero_eq hm]
    exact hm.coeFn_toLp
  have h2 : (ζ.2 : Space → Space) =ᵐ[volume] (Metric.closedBall (0 : Space) b).indicator
      (fun y => (μ ^ (1 / 4 : ℝ)) • Freq.realVec (torusSeries 6 (coeff z) (center + Real.sqrt μ • y))) := by
    have hm := (ShellDefs.Internal.norm_shell_le 6 (by norm_num) hμ quarter_eq_mul_toReal_sixth
      (torusSeries 6 (coeff z))).1
    rw [hζ]
    simp only
    rw [Freq.toLpOrZero_eq hm]
    exact hm.coeFn_toLp
  obtain ⟨M0, M1, -, hM1, hb0, hb1⟩ := ShellDefs.Internal.test_bounds hφ
  have hmA : MemLp ((Metric.closedBall (0 : Space) b).indicator
      (fun y => ∑ j : Fin 3, (φ y j • (ζ.1 j : Space → Space) y +
        (ζ.2 : Space → Space) y j • Freq.partialField φ j y))) 2 volume :=
    (ShellDefs.Internal.advect_bound hφ hM1 hb0 hb1 b ζ).1
  have hA : (advectShell φ hφ b ζ : Space → Space) =ᵐ[volume] (Metric.closedBall (0 : Space) b).indicator
      (fun y => ∑ j : Fin 3, (φ y j • (ζ.1 j : Space → Space) y +
        (ζ.2 : Space → Space) y j • Freq.partialField φ j y)) := by
    show (advectShellFun φ b ζ : Space → Space) =ᵐ[volume] _
    unfold advectShellFun
    rw [Freq.toLpOrZero_eq hmA]
    exact hmA.coeFn_toLp
  filter_upwards [hA, ae_all_iff.2 h1, h2] with y hyA hy1 hy2
  rw [hyA]
  by_cases hb : y ∈ Metric.closedBall (0 : Space) b
  · rw [indicator_of_mem hb, indicator_of_mem hb]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy1 j, hy2, indicator_of_mem hb, indicator_of_mem hb]
  · rw [indicator_of_notMem hb, indicator_of_notMem hb]

/-- If `TransplantSmooth` holds, the product field of a transplanted test field and `z` is `μ⁻¹`
times the advection term of the shell data of `z`. Precisely, almost everywhere on the cell,
`productField (μ^(1/4) transplantField μ φ) z x = μ⁻¹ (advectShell φ b (restrictTorus μ b z))
(simCoord μ x)`. It is for every test field `φ` with support in the ball of radius `b`, every shell
scale `(μ, b)` and every `z` in `V`. -/
theorem productField_transplant (_hT : TransplantSmooth) (φ : Space → Space) (hφ : IsTestField φ)
    (b μ : ℝ) (hμ : IsShellScale μ b) (hsupp : tsupport φ ⊆ Metric.closedBall 0 b) (z : V) :
    productField (fun x => μ ^ (1 / 4 : ℝ) • transplantField μ φ x) z =ᵐ[volume.restrict cell]
      fun x => μ⁻¹ • (advectShell φ hφ b (restrictTorus μ b z) : Space → Space) (simCoord μ x) := by
  have hμ0 : 0 < μ := hμ.1
  have hs0 : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ0
  have hss : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ0.le
  have hpull := ae_restrict_of_ae (s := cell) ((qmp_simAffine hμ0).ae (advectShell_restrict_ae φ hφ b μ hμ z))
  filter_upwards [ae_mem_open_cell, hpull] with x hx hxA
  have hcy : center + Real.sqrt μ • ((Real.sqrt μ)⁻¹ • (x - center)) = x := by
    rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, add_sub_cancel]
  simp only [productField]
  simp only [fderiv_transplant_open_cell μ φ hφ hx]
  simp only [transplantField, simCoord_open_cell μ hx]
  rw [hxA]
  by_cases hb : (Real.sqrt μ)⁻¹ • (x - center) ∈ Metric.closedBall (0 : Space) b
  · rw [indicator_of_mem hb]
    simp only [hcy, gField, zField, Freq.partialField, Finset.smul_sum]
    have e1 : μ ^ (1 / 4 : ℝ) * (Real.sqrt μ)⁻¹ = μ⁻¹ * μ ^ (3 / 4 : ℝ) := by
      have h34 : μ ^ (3 / 4 : ℝ) = μ ^ (1 / 4 : ℝ) * Real.sqrt μ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hμ0]
        norm_num
      have hinv : μ⁻¹ = (Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ := by rw [← mul_inv, hss]
      rw [h34, hinv, show (Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ * (μ ^ (1 / 4 : ℝ) * Real.sqrt μ) =
        μ ^ (1 / 4 : ℝ) * (Real.sqrt μ)⁻¹ * ((Real.sqrt μ)⁻¹ * Real.sqrt μ) by ring,
        inv_mul_cancel₀ hs0.ne', mul_one]
    have e2 : μ ^ (1 / 4 : ℝ) * ((Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹) = μ⁻¹ * μ ^ (1 / 4 : ℝ) := by
      rw [← mul_inv, hss, mul_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
    rw [e2]
    congr 2
    · rw [e1]
      ring
    · ring
  · have hφy : φ ((Real.sqrt μ)⁻¹ • (x - center)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hb (hsupp h)
    have hdy : fderiv ℝ φ ((Real.sqrt μ)⁻¹ • (x - center)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hb (hsupp (tsupport_fderiv_subset ℝ h))
    rw [indicator_of_notMem hb, hφy, hdy]
    simp

end ShellTorus.Internal

end Breakdown.Periodic
