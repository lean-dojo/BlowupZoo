/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.Basic
public import NavierStokes.Unforced.FreqTr.Realization
public import NavierStokes.Unforced.Torus.HeatDivFreeCont
import PDE.Analysis.Evolution.Semigroup.Duhamel.ForwardSmoothing
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Lp.Functions
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.Scalar.Inequalities
public import PDE.Analysis.Scalar.Powers.Basic
public import PDE.Analysis.Topology.Limits

/-!
# The propagator of the free problem: bounds, continuity and the defining integral

The gradient part of the free solution is the integral over `τ > 0` of `slicePropagator τ` applied
to the right side shifted in time by `-τ/P`. `Breakdown.Cert.exists_gradInvSpec` shows that for
every `P` there is a bounded operator `T` on `HH` with `T f = ∫_{τ>0} propagatorIntegrand P f τ`.
The integral exists because `‖slicePropagator τ x‖ ≤ e^(-τ/4) (2 e (1 - e^(-τ)))^(-1/2) ‖x‖` by
`Breakdown.Cert.norm_slicePropagator_le`, a bound that is integrable on `(0, ∞)`.
`Breakdown.certificate_orbit_proved` and `Breakdown.extended_certificate_orbit_proved` build
`PropagatorBoundHolds` and `GradInvHolds` from these lemmas.

## Motivation

The gradient part of the solution of the free problem is defined as the integral over `τ > 0`
of `slicePropagator τ` applied to the right side shifted in time by `-τ/P`. Does this integral
exist, and is the result a bounded operator on right sides? This module proves both, from a
bound of the propagator with an integrable singularity at `τ = 0`. It serves the free problem
in the fixed point argument that leads from a certificate, in either form, to a weak profile
(question `unforced`); the chains certificate and cell reach it.

## The idea

The operator `smoothH t` multiplies the Fourier transform by `2π|ξ| exp(-4π² t |ξ|²)`, whose
supremum over `ξ` is `(2 e t)^(-1/2)`. The dilation by `μ` multiplies the norm of `Freq.X` by
`μ^(1/4)`. So `slicePropagator τ`, the dilation by `e^(-τ)` after `smoothH (1 - e^(-τ))`, has
norm at most `kernel τ = e^(-τ/4) (2 e (1 - e^(-τ)))^(-1/2)`. This kernel behaves like
`τ^(-1/2)` at zero and decays exponentially, so it is integrable on `(0, ∞)`. Time shifts are
isometries of `HH` and act continuously, and the propagator is strongly continuous in `τ > 0`.
Hence the integrand is continuous and dominated by `kernel τ ‖f‖`, the Bochner integral
exists, and it is linear in `f` with norm at most the integral of the kernel.

## Main results

* **general lemma** `Breakdown.Cert.norm_smoothH_le`: for `t > 0`,
  `‖smoothH t x‖ ≤ (2 e t)^(-1/2) ‖x‖`.
* **general lemma** `Breakdown.Cert.norm_slicePropagator_le`: for `τ > 0`,
  `‖slicePropagator τ x‖ ≤ e^(-τ/4) (2 e (1 - e^(-τ)))^(-1/2) ‖x‖`.
* **definition** `Breakdown.Cert.GradInv.Internal.kernel`, `Breakdown.Cert.propagatorBound`:
  the function `e^(-τ/4) (2 e (1 - e^(-τ)))^(-1/2)` and its integral over `(0, ∞)`.
* **general lemma** `Breakdown.Cert.GradInv.Internal.integrableOn_kernel`,
  `Breakdown.Cert.GradInv.Internal.kernel_le`: the kernel is integrable on `(0, ∞)`, and
  `kernel τ ≤ τ^(-1/2) e^(-τ/4) + e^(-τ/4)`.
* **general lemma** `Breakdown.Cert.GradInv.Internal.norm_slicePropagator_op_le`,
  `Breakdown.Cert.GradInv.Internal.norm_propagatorIntegrand_le`: for `τ > 0`,
  `‖slicePropagator τ‖ ≤ kernel τ` and `‖propagatorIntegrand P f τ‖ ≤ kernel τ ‖f‖`.
* **general lemma** `Breakdown.Cert.GradInv.Internal.continuousOn_slicePropagator`: for each `x` the
  map `τ ↦ slicePropagator τ x` is continuous on `(0, ∞)`.
* **general lemma** `Breakdown.Cert.integrable_propagatorIntegrand`: for every `P` and `f` the map
  `τ ↦ propagatorIntegrand P f τ` is integrable on `(0, ∞)`.
* **construction** `Breakdown.Cert.exists_gradInvSpec`, `Breakdown.Cert.gradInv_spec`: for
  every `P` there is a bounded operator `T` on `HH` with
  `T f = ∫_{τ>0} propagatorIntegrand P f τ`, and `gradInv P` is such an operator.

The other 26 reachable public declarations are steps of these proofs: properties of the
Fourier multiplier, continuity of shifts, and linearity of the integral.

## Relations

The module uses the operators of `NavierStokes.Unforced.FreqTr.Realization` and one continuity
lemma of `NavierStokes.Unforced.Torus.HeatDivFreeCont`. `Breakdown.certificate_orbit_proved`
and `Breakdown.extended_certificate_orbit_proved` build the propositions
`Breakdown.Cert.PropagatorBoundHolds` and `Breakdown.Cert.GradInvHolds` from these lemmas.
`NavierStokes.Unforced.Cert.FreeTransportCirclePairing`,
`NavierStokes.Unforced.Cert.FreeTransportMild`, `NavierStokes.Unforced.Cert.FreeTransportRescaled`
and `NavierStokes.Unforced.Cert.PeriodContinuity` use the kernel and its bounds.

The proofs use `PDE.Analysis.Evolution.rpow_neg_one_half_eq_inv_sqrt` of PDEAtlas
(`PDE.Analysis.Evolution.Semigroup.Duhamel.ForwardSmoothing`), which is imported for the proofs
only, so that no other module sees it.

## What stays open

Nothing: the lemmas are proved as stated. They give the gradient part of the solution only;
the second derivative and the energy estimate are in `NavierStokes.Unforced.Cert.FreeInv`.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal Topology Real
open MeasureTheory Filter Set

noncomputable section

namespace Breakdown.Cert

open Freq

def propagatorBound : ℝ :=
  ∫ τ in Set.Ioi 0, Real.exp (-τ / 4) * (2 * Real.exp 1 * (1 - Real.exp (-τ))) ^ (-(1 / 2 : ℝ))

namespace GradInv.Internal

def kernel (τ : ℝ) : ℝ := Real.exp (-τ / 4) * (2 * Real.exp 1 * (1 - Real.exp (-τ))) ^ (-(1 / 2 : ℝ))

theorem phiFactor_sq_le_sharp {t : ℝ} (ht : 0 < t) (ξ : Space) :
    phiFactor t ξ ^ 2 ≤ (2 * Real.exp 1 * t)⁻¹ := by
  have hx : Real.exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) ^ 2 = Real.exp (-(8 * π ^ 2 * t * ‖ξ‖ ^ 2)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have e1 : phiFactor t ξ ^ 2 =
      (8 * π ^ 2 * t * ‖ξ‖ ^ 2) * Real.exp (-(8 * π ^ 2 * t * ‖ξ‖ ^ 2)) / (2 * t) := by
    unfold phiFactor
    rw [mul_pow, hx, eq_div_iff (by positivity)]
    ring
  have e2 : (2 * Real.exp 1 * t)⁻¹ = Real.exp (-1) / (2 * t) := by
    rw [Real.exp_neg, div_eq_mul_inv, ← mul_inv]
    ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (Real.mul_exp_neg_le_exp_neg_one _) (by positivity)

theorem abs_phiFactor_le {t : ℝ} (ht : 0 < t) (ξ : Space) :
    |phiFactor t ξ| ≤ (2 * Real.exp 1 * t) ^ (-(1 / 2 : ℝ)) := by
  have hc : 0 < 2 * Real.exp 1 * t := by positivity
  have h0 : 0 ≤ phiFactor t ξ := Freq.phiFactor_nonneg (τ := t) ξ
  rw [PDE.Analysis.Evolution.rpow_neg_one_half_eq_inv_sqrt hc.le, ← Real.sqrt_inv, abs_of_nonneg h0, ← Real.sqrt_sq h0]
  exact Real.sqrt_le_sqrt (phiFactor_sq_le_sharp ht ξ)

theorem smoothH_mem {t : ℝ} (ht : 0 < t) : ∀ x ∈ Sig,
    fieldOp id (fun ξ => phiFactor t ξ • ContinuousLinearMap.id ℝ Coef) x ∈ Sig :=
  fun _ hx => Freq.Internal.Phi.scalarOp_mem fieldOpRealized (Freq.continuous_phiFactor t)
    (Freq.Internal.Phi.phiFactor_le ht) (Freq.phiFactor_neg t) hx

theorem smoothH_coe {t : ℝ} (ht : 0 < t) (x : HBar) :
    (smoothH t x : L2C) = fieldOp id (fun ξ => phiFactor t ξ • ContinuousLinearMap.id ℝ Coef) x :=
  restrictX_coe (smoothH_mem ht) x

theorem norm_dilX_le_one {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) : ‖dilX μ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [dilation_holds.1 μ hμ x]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_one hμ.le hμ1 (by norm_num)) (norm_nonneg _)

end GradInv.Internal

open GradInv.Internal

/-- For `t > 0`, `‖smoothH t x‖ ≤ (2 e t)^(-1/2) ‖x‖`. -/
theorem norm_smoothH_le (t : ℝ) (ht : 0 < t) (x : HBar) :
    ‖smoothH t x‖ ≤ (2 * Real.exp 1 * t) ^ (-(1 / 2 : ℝ)) * ‖x‖ := by
  have h := Freq.Internal.Phi.scalarOp_norm_le fieldOpRealized
    (Freq.continuous_phiFactor t) (abs_phiFactor_le ht) (x : L2C)
  rw [← smoothH_coe ht] at h
  exact h

/-- For `τ > 0`, `‖slicePropagator τ x‖ ≤ e^(-τ/4) (2 e (1 - e^(-τ)))^(-1/2) ‖x‖`. -/
theorem norm_slicePropagator_le (τ : ℝ) (hτ : 0 < τ) (x : HBar) :
    ‖slicePropagator τ x‖ ≤
      Real.exp (-τ / 4) * (2 * Real.exp 1 * (1 - Real.exp (-τ))) ^ (-(1 / 2 : ℝ)) * ‖x‖ := by
  have h1 := one_sub_exp_neg_pos hτ
  have hd := dilation_holds.1 (Real.exp (-τ)) (Real.exp_pos _) (smoothH (1 - Real.exp (-τ)) x)
  have he : Real.exp (-τ) ^ (1 / 4 : ℝ) = Real.exp (-τ / 4) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [slicePropagator, ContinuousLinearMap.comp_apply, hd, he, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_smoothH_le _ h1 x) (Real.exp_pos _).le

namespace GradInv.Internal

theorem kernel_pos {τ : ℝ} (hτ : 0 < τ) : 0 < kernel τ :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (mul_pos (by positivity) (one_sub_exp_neg_pos hτ)) _)

theorem continuousOn_kernel : ContinuousOn kernel (Ioi 0) := by
  have hc : Continuous fun τ : ℝ => 2 * Real.exp 1 * (1 - Real.exp (-τ)) := by fun_prop
  unfold kernel
  refine (Continuous.continuousOn (by fun_prop)).mul
    (hc.continuousOn.rpow_const fun τ hτ => Or.inl ?_)
  exact (mul_pos (by positivity) (one_sub_exp_neg_pos hτ)).ne'

theorem kernel_le {τ : ℝ} (hτ : 0 < τ) :
    kernel τ ≤ τ ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 4) * τ) + Real.exp (-(1 / 4) * τ) := by
  have h1 := one_sub_exp_neg_pos hτ
  have hy0 : 0 < 2 * Real.exp 1 * (1 - Real.exp (-τ)) := mul_pos (by positivity) h1
  have hEt : Real.exp (-τ) * (1 + τ) ≤ 1 := by
    calc Real.exp (-τ) * (1 + τ) ≤ Real.exp (-τ) * Real.exp τ :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp τ]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hyt : τ ≤ 2 * Real.exp 1 * (1 - Real.exp (-τ)) * (1 + τ) := by
    nlinarith [mul_pos h1 (show 0 < 1 + τ by linarith)]
  have hA : (2 * Real.exp 1 * (1 - Real.exp (-τ))) ^ (-(1 / 2 : ℝ)) ≤ τ ^ (-(1 / 2 : ℝ)) + 1 := by
    rw [PDE.Analysis.Evolution.rpow_neg_one_half_eq_inv_sqrt hy0.le, PDE.Analysis.Evolution.rpow_neg_one_half_eq_inv_sqrt hτ.le]
    refine inv_le_inv_add_one (Real.sqrt_pos.mpr hy0) (Real.sqrt_pos.mpr hτ) ?_
    rw [Real.sq_sqrt hy0.le, Real.sq_sqrt hτ.le]
    exact hyt
  have hexp : Real.exp (-τ / 4) = Real.exp (-(1 / 4) * τ) := by
    congr 1
    ring
  unfold kernel
  rw [hexp]
  calc Real.exp (-(1 / 4) * τ) * (2 * Real.exp 1 * (1 - Real.exp (-τ))) ^ (-(1 / 2 : ℝ))
      ≤ Real.exp (-(1 / 4) * τ) * (τ ^ (-(1 / 2 : ℝ)) + 1) :=
        mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
    _ = τ ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 4) * τ) + Real.exp (-(1 / 4) * τ) := by ring

theorem integrableOn_kernel : IntegrableOn kernel (Ioi 0) := by
  refine Integrable.mono' integrableOn_Ioi_rpow_mul_exp_add_exp
    (continuousOn_kernel.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (kernel_pos hτ)]
  exact kernel_le hτ

end GradInv.Internal

namespace GradInv.Internal

theorem norm_shiftLp (a : ℝ) (f : HH) : ‖shiftLp a f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun t : UnitAddCircle => t + (a : UnitAddCircle))
    (measurePreserving_add_right volume (a : UnitAddCircle))).norm_map f

theorem norm_slicePropagator_op_le {τ : ℝ} (hτ : 0 < τ) : ‖slicePropagator τ‖ ≤ kernel τ :=
  ContinuousLinearMap.opNorm_le_bound _ (kernel_pos hτ).le (norm_slicePropagator_le τ hτ)

theorem norm_propagatorIntegrand_le (P : ℝ) (f : HH) {τ : ℝ} (hτ : 0 < τ) :
    ‖propagatorIntegrand P f τ‖ ≤ kernel τ * ‖f‖ := by
  unfold propagatorIntegrand
  calc _ ≤ ‖ContinuousLinearMap.compLpL 2 (volume : Measure UnitAddCircle) (slicePropagator τ)‖ *
        ‖shiftLp (-(τ / P)) f‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖ContinuousLinearMap.compLpL 2 (volume : Measure UnitAddCircle) (slicePropagator τ)‖ * ‖f‖ :=
        congrArg (‖ContinuousLinearMap.compLpL 2 (volume : Measure UnitAddCircle) (slicePropagator τ)‖ * ·)
          (norm_shiftLp _ _)
    _ ≤ kernel τ * ‖f‖ := mul_le_mul_of_nonneg_right
          ((ContinuousLinearMap.norm_compLpL_le _).trans (norm_slicePropagator_op_le hτ)) (norm_nonneg _)

theorem continuousOn_smoothH (x : HBar) : ContinuousOn (fun t => smoothH t x) (Ioi 0) := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine (Periodic.HeatDivFreeCont.Internal.phiOp_continuousOn fieldOpRealized (x : L2C)).congr
    fun t ht => ?_
  exact smoothH_coe ht x

/-- For each `x` the map `τ ↦ slicePropagator τ x` is continuous on `(0, ∞)`. -/
theorem continuousOn_slicePropagator (x : HBar) :
    ContinuousOn (fun τ => slicePropagator τ x) (Ioi 0) := by
  intro τ₀ hτ₀
  have hmaps : MapsTo (fun τ : ℝ => 1 - Real.exp (-τ)) (Ioi 0) (Ioi 0) :=
    fun τ hτ => one_sub_exp_neg_pos hτ
  have hu : Tendsto (fun τ => smoothH (1 - Real.exp (-τ)) x) (𝓝[Ioi 0] τ₀)
      (𝓝 (smoothH (1 - Real.exp (-τ₀)) x)) :=
    (continuousOn_smoothH x).comp (Continuous.continuousOn (by fun_prop)) hmaps τ₀ hτ₀
  have hD : Tendsto (fun τ => dilX (Real.exp (-τ)) (smoothH (1 - Real.exp (-τ₀)) x)) (𝓝[Ioi 0] τ₀)
      (𝓝 (dilX (Real.exp (-τ₀)) (smoothH (1 - Real.exp (-τ₀)) x))) :=
    (dilationCont_holds (smoothH (1 - Real.exp (-τ₀)) x)).comp
      (Continuous.continuousOn (f := fun τ : ℝ => Real.exp (-τ)) (by fun_prop))
      (fun τ _ => Real.exp_pos (-τ)) τ₀ hτ₀
  have hC : ∀ᶠ τ in 𝓝[Ioi 0] τ₀, ‖dilX (Real.exp (-τ))‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact norm_dilX_le_one (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (by have : (0 : ℝ) < τ := hτ; linarith))
  exact tendsto_apply_of_norm_le (A := fun τ => dilX (Real.exp (-τ)))
    (B := dilX (Real.exp (-τ₀))) (u := fun τ => smoothH (1 - Real.exp (-τ)) x) hD hC hu

theorem eventually_norm_slicePropagator_le {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∀ᶠ τ in 𝓝[Ioi 0] τ₀, ‖slicePropagator τ‖ ≤ kernel τ₀ + 1 := by
  have hk : ContinuousAt kernel τ₀ := continuousOn_kernel.continuousAt (Ioi_mem_nhds hτ₀)
  have h1 : ∀ᶠ τ in 𝓝 τ₀, kernel τ < kernel τ₀ + 1 :=
    hk.eventually_lt continuousAt_const (lt_add_one _)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with τ hτ hτ'
  exact (norm_slicePropagator_op_le hτ').trans hτ.le

theorem continuous_shift (P : ℝ) (f : HH) : Continuous (fun τ : ℝ => shiftLp (-(τ / P)) f) := by
  let F : C(ℝ × UnitAddCircle, UnitAddCircle) :=
    ⟨fun q => q.2 + (((-(q.1 / P)) : ℝ) : UnitAddCircle),
      continuous_snd.add ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_fst.div_const P).neg)⟩
  exact continuous_const.compMeasurePreservingLp (ContinuousMap.curry F).continuous
    (fun τ => measurePreserving_add_right volume (((-(τ / P)) : ℝ) : UnitAddCircle)) (by norm_num)

theorem continuousOn_propagatorIntegrand (P : ℝ) (f : HH) :
    ContinuousOn (propagatorIntegrand P f) (Ioi 0) := by
  intro τ₀ hτ₀
  have hτ₀' : (0 : ℝ) < τ₀ := hτ₀
  have hL := tendsto_compLpL_of_tendsto_of_norm_le (fun y => continuousOn_slicePropagator y τ₀ hτ₀)
    (eventually_norm_slicePropagator_le hτ₀') (shiftLp (-(τ₀ / P)) f)
  have hC : ∀ᶠ τ in 𝓝[Ioi 0] τ₀,
      ‖ContinuousLinearMap.compLpL 2 (volume : Measure UnitAddCircle) (slicePropagator τ)‖ ≤ kernel τ₀ + 1 := by
    filter_upwards [eventually_norm_slicePropagator_le hτ₀'] with τ hτ
    exact (ContinuousLinearMap.norm_compLpL_le _).trans hτ
  exact tendsto_apply_of_norm_le
    (A := fun τ => ContinuousLinearMap.compLpL 2 (volume : Measure UnitAddCircle) (slicePropagator τ))
    (B := ContinuousLinearMap.compLpL 2 (volume : Measure UnitAddCircle) (slicePropagator τ₀))
    (u := fun τ => shiftLp (-(τ / P)) f) hL hC
    ((continuous_shift P f).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

end GradInv.Internal

/-- For every `P` and `f` the map `τ ↦ propagatorIntegrand P f τ` is integrable on `(0, ∞)`. -/
theorem integrable_propagatorIntegrand (P : ℝ) (f : HH) :
    MeasureTheory.IntegrableOn (propagatorIntegrand P f) (Set.Ioi 0) := by
  refine Integrable.mono' (Integrable.mul_const integrableOn_kernel ‖f‖)
    ((continuousOn_propagatorIntegrand P f).aestronglyMeasurable measurableSet_Ioi) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun τ hτ => norm_propagatorIntegrand_le P f hτ)

namespace GradInv.Internal

theorem norm_integral_propagator_le (P : ℝ) (f : HH) :
    ‖∫ τ in Ioi (0 : ℝ), propagatorIntegrand P f τ‖ ≤ propagatorBound * ‖f‖ := by
  calc ‖∫ τ in Ioi (0 : ℝ), propagatorIntegrand P f τ‖ ≤ ∫ τ in Ioi (0 : ℝ), kernel τ * ‖f‖ :=
        norm_integral_le_of_norm_le (Integrable.mul_const integrableOn_kernel ‖f‖)
          ((ae_restrict_iff' measurableSet_Ioi).mpr
            (Eventually.of_forall fun τ hτ => norm_propagatorIntegrand_le P f hτ))
    _ = propagatorBound * ‖f‖ := integral_mul_const ‖f‖ kernel

theorem propagatorIntegrand_add (P : ℝ) (f g : HH) :
    propagatorIntegrand P (f + g) = fun τ => propagatorIntegrand P f τ + propagatorIntegrand P g τ := by
  funext τ
  unfold propagatorIntegrand
  simp only [map_add]

theorem propagatorIntegrand_smul (P c : ℝ) (f : HH) :
    propagatorIntegrand P (c • f) = fun τ => c • propagatorIntegrand P f τ := by
  funext τ
  unfold propagatorIntegrand
  simp only [map_smul]

theorem integral_propagatorIntegrand_add (P : ℝ) (f g : HH) :
    ∫ τ in Ioi (0 : ℝ), propagatorIntegrand P (f + g) τ =
      (∫ τ in Ioi (0 : ℝ), propagatorIntegrand P f τ) + ∫ τ in Ioi (0 : ℝ), propagatorIntegrand P g τ :=
  calc _ = ∫ τ in Ioi (0 : ℝ), (propagatorIntegrand P f τ + propagatorIntegrand P g τ) :=
        congrArg (fun F : ℝ → HH => ∫ τ in Ioi (0 : ℝ), F τ) (propagatorIntegrand_add P f g)
    _ = _ := integral_add (integrable_propagatorIntegrand P f) (integrable_propagatorIntegrand P g)

theorem integral_propagatorIntegrand_smul (P c : ℝ) (f : HH) :
    ∫ τ in Ioi (0 : ℝ), propagatorIntegrand P (c • f) τ = c • ∫ τ in Ioi (0 : ℝ), propagatorIntegrand P f τ :=
  calc _ = ∫ τ in Ioi (0 : ℝ), c • propagatorIntegrand P f τ :=
        congrArg (fun F : ℝ → HH => ∫ τ in Ioi (0 : ℝ), F τ) (propagatorIntegrand_smul P c f)
    _ = _ := integral_smul c _

def integralLinear (P : ℝ) : HH →ₗ[ℝ] HH where
  toFun f := ∫ τ in Ioi (0 : ℝ), propagatorIntegrand P f τ
  map_add' f g := integral_propagatorIntegrand_add P f g
  map_smul' c f := integral_propagatorIntegrand_smul P c f

end GradInv.Internal

theorem exists_gradInvSpec (P : ℝ) : ∃ T, GradInvSpec P T :=
  ⟨(integralLinear P).mkContinuous propagatorBound (norm_integral_propagator_le P), fun _ => rfl⟩

theorem gradInv_spec (P : ℝ) : GradInvSpec P (gradInv P) := by
  have h := exists_gradInvSpec P
  unfold gradInv
  rw [dite_eq_left h]
  exact h.choose_spec

end Breakdown.Cert
