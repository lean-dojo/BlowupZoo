/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.Nodes
public import NavierStokes.Unforced.Cert.PeriodIntegral
public import NavierStokes.Unforced.Cert.SliceFields
import PDE.Analysis.MeasureTheory.Lp.L2Pairing
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.MeasureTheory.Integral
public import PDE.Analysis.ODE.DifferentialInequalities

/-!
# The supremum in time of the gradient norm is bounded by the weighted energy

The coercive estimate controls the gradient norm in a time integral, but the nonlinear term needs
its supremum. `Breakdown.Cert.supBoundHolds_of` proves `SupBoundHolds` from seven propositions: for
a certificate `d`, `p` in its box with period `P` and an invariant `f`, `supGrad (freeInv P f)` is
finite, with square at most `c₁ E + c₂ √E` for the weighted energy `E` of `freeInv P f`. The
coefficients involve numbers of the certificate, `|κ|` and the first component of
`bordered d p (f, κ)`. `NavierStokes.Unforced.Cert.Main` uses the theorem and
`NavierStokes.Unforced.Cert.ExtendedSupBound` three lemmas.

## Motivation

The nonlinear term is bounded with the supremum over the time of `‖∇v(t)‖_{L²}`, but the
coercive estimate of a certificate controls only an integral over the period. This module
bounds the supremum by the weighted energy. Here the condition `frozen_form` and the number
`twist` of a certificate enter. It serves the step "the frozen form" of the fixed point of
a certificate (question `unforced`), in the chain certificate.

## The idea

Let `u = freeInv P f` and let `y(σ)` be the squared gradient norm of the slice at `σ`, a
continuous function of period one. The energy identity of the free problem reads
`(1/2P) (y(b) - y(a)) = ∫ₐᵇ (⟨f, k⟩ - ‖k‖² - ¼ y)`, with `k` the second part of the slice.
Write `f = B - C - A`: `B` is the first component of `bordered d p (f, κ)`, `C` the
convection term and `A` the actuator term. The frozen form bounds `-‖k‖² - ¼ y - ⟨C, k⟩`
from above by `formBound` times the energy density. So the increments of `y` are at most
`2P ∫ g` with `g = (‖B‖ + ‖A‖) ‖k‖ + formBound (‖k‖² + ∫ w |∇v|²) ≥ 0`. A continuous function
of period one with such increments is at most its mean plus `2P ∫₀¹ g`: start at a point
where it is minimal. If a symmetry shifts the time by one half (`twist = 2`), `y` has period
one half and half of the integral suffices. The mean of `y` is at most the energy divided
by the lower bound of the weight.

## Main results

* **all** `Breakdown.Cert.supBoundHolds_of`: from `FreeEnergyLocalHolds`,
  `FrozenBridgeHolds`, `InvarianceHolds`, `DataHolds`, `ReadingEnergyHolds`,
  `ConvectionHolds` and `FreeEquivariantHolds`, the proposition `SupBoundHolds`. For a
  certificate `d`, `p` in its box, an invariant `f` and any `κ`, with
  `E = energyW weightFn (freeInv f)`, `P = d.period p` and `T = 2 (P/twist)`: the number
  `supGrad (freeInv f)` is finite and its square is at most
  `(1/weight + T formBound) E + T (‖B‖ + actuatorBound |κ|) √E`.
* **all** `Breakdown.Cert.Internal.SupBound.core_bound`: the bound for an element `u` of
  `XX` that satisfies the energy identity and the frozen inequality, with `B = f + C + A`
  and `‖A‖ ≤ Ab · vn`.
* **all** `Breakdown.Cert.Internal.SupBound.supGrad_bound`: if a function `y ≤ M` is almost
  everywhere the squared gradient norm of the slices of `u`, then `supGrad u < ∞` and
  `(supGrad u)² ≤ M`.
* **all** `Breakdown.Cert.Internal.SupBound.half_periodic`: if `Γ` contains a pair with the
  time shift one half and `u` is invariant, then a continuous `y` that is almost everywhere
  the squared gradient norm has period one half.
* **all** `Breakdown.Cert.Internal.SupBound.sliceWeightedGrad_ge`,
  `Breakdown.Cert.Internal.SupBound.sliceWeightedGrad_le`,
  `Breakdown.Cert.Internal.SupBound.continuous_sliceWeightedGrad`: for a measurable weight
  with `w₀ ≤ w ≤ C` and `w ≥ 0`, `w₀ ‖h‖² ≤ sliceWeightedGrad w h ≤ C ‖h‖²`, and the weighted
  gradient norm is continuous in `h`.

The other 7 public declarations are steps of these proofs.

## Relations

The propositions are stated in `NavierStokes.Unforced.Cert.Nodes`. The energy identity is
`Breakdown.Cert.FreeEnergyLocalHolds`, proved by `Breakdown.Cert.freeEnergyLocalHolds_of`;
the frozen inequality is `Breakdown.Cert.FrozenBridgeHolds`, proved by
`Breakdown.Cert.frozenBridgeHolds_of` from the condition `frozen_form`.
`NavierStokes.Unforced.Cert.Main` passes the result to `Breakdown.Cert.heldMapsToHolds_of`
and `Breakdown.Cert.heldContractsHolds_of`. `NavierStokes.Unforced.Cert.ExtendedSupBound`
reuses `core_bound`, `supGrad_bound` and `half_periodic`.

The proofs use `MeasureTheory.L2.integral_norm_sq_eq_norm_sq` of PDEAtlas
(`PDE.Analysis.MeasureTheory.Lp.L2Pairing`), which is imported for the proofs only, so that no other
module sees it.

The module uses the shared lemmas `PDE.Analysis.le_integral_add_mul_integral_of_periodic` and
`PDE.Analysis.sub_le_mul_intervalIntegral_of_ae_le` of `PDE.Analysis.ODE.DifferentialInequalities`, and
`PDE.Analysis.integral_norm_mul_norm_le_Lp_two` of `PDE.Analysis.MeasureTheory.Integral`.

## What stays open

The seven propositions are hypotheses here; other modules prove them from the conditions of
a certificate. The frozen inequality rests on the condition `frozen_form`, an estimate for
every field of a class that only a certificate can supply.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter Set

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.SupBound

open Internal.SliceFields


theorem integrable_weighted {w : Space → ℝ} {C : ℝ} (hw : Measurable w) (h0 : ∀ y, 0 ≤ w y)
    (hC : ∀ y, w y ≤ C) (F : L2R) : Integrable (fun y => w y * ‖(F : Space → Space) y‖ ^ 2) volume := by
  refine Integrable.mono' ((integrable_norm_sq_L2R F).const_mul C)
    (hw.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable F).norm.pow 2)) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 y) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hC y) (sq_nonneg _)

theorem weighted_sub_le {w : Space → ℝ} {C : ℝ} (hw : Measurable w) (h0 : ∀ y, 0 ≤ w y)
    (hC : ∀ y, w y ≤ C) (F G : L2R) :
    |(∫ y, w y * ‖(F : Space → Space) y‖ ^ 2) - ∫ y, w y * ‖(G : Space → Space) y‖ ^ 2| ≤
      C * (‖F - G‖ * ‖F‖ + ‖F - G‖ * ‖G‖) := by
  have hC0 : 0 ≤ C := (h0 0).trans (hC 0)
  rw [← integral_sub (integrable_weighted hw h0 hC F) (integrable_weighted hw h0 hC G)]
  refine abs_integral_le_integral_abs.trans ?_
  have hi := ((integrable_norm_mul_norm_Lp_two (F - G) F).add (integrable_norm_mul_norm_Lp_two (F - G) G)).const_mul C
  refine (integral_mono_ae (integrable_weighted hw h0 hC F |>.sub
    (integrable_weighted hw h0 hC G)).abs hi ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub F G] with y hy
    show |w y * ‖F y‖ ^ 2 - w y * ‖G y‖ ^ 2| ≤ C * (‖(F - G) y‖ * ‖F y‖ + ‖(F - G) y‖ * ‖G y‖)
    rw [hy, Pi.sub_apply, ← mul_sub, abs_mul, abs_of_nonneg (h0 y)]
    have e : ‖F y‖ ^ 2 - ‖G y‖ ^ 2 = (‖F y‖ - ‖G y‖) * (‖F y‖ + ‖G y‖) := by ring
    have h1 : |‖F y‖ ^ 2 - ‖G y‖ ^ 2| ≤ ‖F y - G y‖ * ‖F y‖ + ‖F y - G y‖ * ‖G y‖ := by
      rw [e, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), ← mul_add]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    exact mul_le_mul (hC y) h1 (abs_nonneg _) hC0
  · rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (integrable_norm_mul_norm_Lp_two (F - G) F) (integrable_norm_mul_norm_Lp_two (F - G) G)]
    exact mul_le_mul_of_nonneg_left (add_le_add (integral_norm_mul_norm_le_Lp_two _ _) (integral_norm_mul_norm_le_Lp_two _ _)) hC0

theorem continuous_weighted {w : Space → ℝ} {C : ℝ} (hw : Measurable w) (h0 : ∀ y, 0 ≤ w y)
    (hC : ∀ y, w y ≤ C) : Continuous fun F : L2R => ∫ y, w y * ‖(F : Space → Space) y‖ ^ 2 := by
  refine continuous_iff_continuousAt.2 fun F => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun G => ?_) (g := fun G : L2R => C * (‖G - F‖ * ‖G‖ + ‖G - F‖ * ‖F‖)) ?_
  · rw [Real.norm_eq_abs]
    exact weighted_sub_le hw h0 hC G F
  · have : Continuous fun G : L2R => C * (‖G - F‖ * ‖G‖ + ‖G - F‖ * ‖F‖) := by fun_prop
    simpa using this.tendsto F

theorem sliceWeightedGrad_eq {w : Space → ℝ} {C : ℝ} (hw : Measurable w) (h0 : ∀ y, 0 ≤ w y)
    (hC : ∀ y, w y ≤ C) (h : Freq.X) :
    sliceWeightedGrad w h = ∑ j : Fin 3, ∫ y, w y * ‖(Freq.partialX j h : Space → Space) y‖ ^ 2 := by
  unfold sliceWeightedGrad
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum _ fun j _ => integrable_weighted hw h0 hC _

theorem continuous_sliceWeightedGrad {w : Space → ℝ} {C : ℝ} (hw : Measurable w) (h0 : ∀ y, 0 ≤ w y)
    (hC : ∀ y, w y ≤ C) : Continuous (sliceWeightedGrad w) := by
  have : sliceWeightedGrad w = fun h : Freq.X =>
      ∑ j : Fin 3, ∫ y, w y * ‖(Freq.partialX j h : Space → Space) y‖ ^ 2 :=
    funext (sliceWeightedGrad_eq hw h0 hC)
  rw [this]
  exact continuous_finsetSum _ fun j _ => (continuous_weighted hw h0 hC).comp (Freq.partialX j).continuous

theorem sliceWeightedGrad_ge {w : Space → ℝ} {C w₀ : ℝ} (hw : Measurable w) (hl : ∀ y, w₀ ≤ w y)
    (h0 : ∀ y, 0 ≤ w y) (hC : ∀ y, w y ≤ C) (h : Freq.X) :
    w₀ * ‖h‖ ^ 2 ≤ sliceWeightedGrad w h := by
  rw [sliceWeightedGrad_eq hw h0 hC, ← sum_norm_partialX_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Breakdown.Freq.Internal.BilinCompact.integral_sq_norm, ← integral_const_mul]
  exact integral_mono ((integrable_norm_sq_L2R _).const_mul w₀) (integrable_weighted hw h0 hC _)
    fun y => mul_le_mul_of_nonneg_right (hl y) (sq_nonneg _)

theorem sliceWeightedGrad_le {w : Space → ℝ} {C : ℝ} (hw : Measurable w)
    (h0 : ∀ y, 0 ≤ w y) (hC : ∀ y, w y ≤ C) (h : Freq.X) :
    sliceWeightedGrad w h ≤ C * ‖h‖ ^ 2 := by
  rw [sliceWeightedGrad_eq hw h0 hC, ← sum_norm_partialX_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Breakdown.Freq.Internal.BilinCompact.integral_sq_norm, ← integral_const_mul]
  exact integral_mono (integrable_weighted hw h0 hC _) ((integrable_norm_sq_L2R _).const_mul C)
    fun y => mul_le_mul_of_nonneg_right (hC y) (sq_nonneg _)

/-- If a function `y ≤ M` is almost everywhere the squared gradient norm of the slices of `u`, then
`supGrad u < ∞` and `(supGrad u)² ≤ M`. -/
theorem supGrad_bound (u : XX) (y : ℝ → ℝ) (M : ℝ)
    (hy : ∀ᵐ σ : ℝ, y σ = ‖gradPart (sliceOf u (σ : UnitAddCircle))‖ ^ 2) (hM : ∀ σ, y σ ≤ M) :
    supGrad u < ⊤ ∧ (supGrad u).toReal ^ 2 ≤ M := by
  have hae : ∀ᵐ t : UnitAddCircle, ‖gradPart ((u : UnitAddCircle → XBar) t)‖ ≤ Real.sqrt M := by
    rw [ae_coe_iff]
    filter_upwards [hy] with σ hσ
    have hσ' : y σ = ‖gradPart ((u : UnitAddCircle → XBar) σ)‖ ^ 2 := hσ
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [← hσ']
    exact hM σ
  have hle : supGrad u ≤ ENNReal.ofReal (Real.sqrt M) := by
    unfold supGrad
    rw [eLpNorm_exponent_top (gradPart.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))]
    exact eLpNormEssSup_le_of_ae_bound hae
  have hM0 : 0 ≤ M := by
    obtain ⟨σ, hσ⟩ := hy.exists
    have := hM σ
    rw [hσ] at this
    exact (sq_nonneg _).trans this
  refine ⟨hle.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have := ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hle
  calc (supGrad u).toReal ^ 2 ≤ Real.sqrt M ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg this 2
    _ = M := Real.sq_sqrt hM0


set_option maxHeartbeats 1000000 in
/-- If `Γ` contains a pair with the time shift one half and `u` is invariant under `Γ`, the squared
gradient norm of the slices of `u` has period one half. Precisely, a continuous `y` that is almost
everywhere this norm satisfies `y (σ + 1/2) = y σ` for all `σ`. -/
theorem half_periodic (u : XX) (Γ : Set Symmetry) (Q : Space ≃ₗᵢ[ℝ] Space)
    (hQ : (Q, (1 / 2 : ℝ)) ∈ Γ) (hu : IsInvariantXX Γ u) (y : ℝ → ℝ) (hyc : Continuous y)
    (hy : ∀ᵐ σ : ℝ, y σ = ‖gradPart (sliceOf u (σ : UnitAddCircle))‖ ^ 2) :
    ∀ σ, y (σ + 1 / 2) = y σ := by
  have hGd : (gradCLM u : UnitAddCircle → Freq.X) =ᵐ[volume] fun t => gradPart (sliceOf u t) :=
    ContinuousLinearMap.coeFn_compLpL gradPart u
  have hm := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hu (Q, (1 / 2 : ℝ))) hQ
  rw [LinearMap.mem_ker] at hm
  have heq : shiftLp (1 / 2 : ℝ) (gradCLM u) = rotHH Q (gradCLM u) := by
    have : shiftLp (1 / 2 : ℝ) (gradCLM u) - rotHH Q (gradCLM u) = 0 := hm
    exact sub_eq_zero.1 this
  have hmp := measurePreserving_add_right (volume : Measure UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle)
  have hsh : (shiftLp (1 / 2 : ℝ) (gradCLM u) : UnitAddCircle → Freq.X) =ᵐ[volume]
      fun t => (gradCLM u : UnitAddCircle → Freq.X) (t + ((1 / 2 : ℝ) : UnitAddCircle)) :=
    Lp.coeFn_compMeasurePreserving (gradCLM u) hmp
  have hrot : (rotHH Q (gradCLM u) : UnitAddCircle → Freq.X) =ᵐ[volume]
      fun t => rotX Q ((gradCLM u : UnitAddCircle → Freq.X) t) :=
    ContinuousLinearMap.coeFn_compLpL _ (gradCLM u)
  have hGd' : ∀ᵐ t : UnitAddCircle, (gradCLM u : UnitAddCircle → Freq.X) (t + ((1 / 2 : ℝ) : UnitAddCircle)) =
      gradPart (sliceOf u (t + ((1 / 2 : ℝ) : UnitAddCircle))) :=
    hmp.quasiMeasurePreserving.ae (p := fun t => (gradCLM u : UnitAddCircle → Freq.X) t = gradPart (sliceOf u t)) hGd
  have hcirc : ∀ᵐ t : UnitAddCircle, ‖gradPart (sliceOf u (t + ((1 / 2 : ℝ) : UnitAddCircle)))‖ =
      ‖gradPart (sliceOf u t)‖ := by
    filter_upwards [hsh, hrot, hGd, hGd'] with t a b c e
    have h3 : (shiftLp (1 / 2 : ℝ) (gradCLM u) : UnitAddCircle → Freq.X) t =
        (rotHH Q (gradCLM u) : UnitAddCircle → Freq.X) t :=
      congrFun (congrArg (fun F : HH => (F : UnitAddCircle → Freq.X)) heq) t
    have h5 : ‖rotX Q ((gradCLM u : UnitAddCircle → Freq.X) t)‖ = ‖(gradCLM u : UnitAddCircle → Freq.X) t‖ :=
      LinearIsometryEquiv.norm_map _ _
    exact (congrArg norm e.symm).trans ((congrArg norm (a.symm.trans (h3.trans b))).trans
      (h5.trans (congrArg norm c)))
  rw [ae_coe_iff] at hcirc
  have hmpR := measurePreserving_add_right (volume : Measure ℝ) (1 / 2 : ℝ)
  have hy' : ∀ᵐ σ : ℝ, y (σ + 1 / 2) = ‖gradPart (sliceOf u ((σ + 1 / 2 : ℝ) : UnitAddCircle))‖ ^ 2 :=
    hmpR.quasiMeasurePreserving.ae (p := fun σ => y σ = ‖gradPart (sliceOf u (σ : UnitAddCircle))‖ ^ 2) hy
  have hae : (fun σ => y (σ + 1 / 2)) =ᵐ[volume] y := by
    filter_upwards [hy, hy', hcirc] with σ a b c
    have hc : ((σ + 1 / 2 : ℝ) : UnitAddCircle) = (σ : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) := rfl
    rw [b, a, hc]
    exact congrArg (· ^ 2) c
  have hcont : Continuous fun σ => y (σ + 1 / 2) := hyc.comp (continuous_add_const _)
  exact congrFun ((hcont.ae_eq_iff_eq volume hyc).1 hae)

set_option maxHeartbeats 1000000 in
/-- A bound for `u` in `XX`: `y σ ≤ (1/w₀ + 2 (P/N) fb) E + 2 (P/N) (‖B‖ + Ab · vn) √E`, where
`E = energyW w u`. Here `y` is continuous, of period one and almost everywhere the squared gradient
norm of the slices of `u`, and satisfies the energy identity with right side `f` and the frozen
inequality with constant `fb` and convection term `C`. Further `B = f + C + A`, `‖A‖ ≤ Ab · vn`, `w`
is measurable with `0 < w₀ ≤ w ≤ Wm`, and `N` is 1 or 2, with `y` of period one half if `N = 2`. -/
theorem core_bound {N : ℕ} (hN : N = 1 ∨ N = 2) {P w₀ Wm fb Ab vn : ℝ} (hP : 0 < P) (hw0 : 0 < w₀)
    {w : Space → ℝ} (hwm : Measurable w) (hwl : ∀ y, w₀ ≤ w y) (hwu : ∀ y, w y ≤ Wm) (hfb : 0 ≤ fb)
    (u : XX) (f B A C : HH) (cv : UnitAddCircle → HBar) (y : ℝ → ℝ)
    (hyc : Continuous y) (hyper : ∀ σ, y (σ + 1) = y σ)
    (hyae : ∀ᵐ σ : ℝ, y σ = ‖gradPart (sliceOf u (σ : UnitAddCircle))‖ ^ 2)
    (hid : ∀ a b, a ≤ b → (1 / (2 * P)) * (y b - y a) =
      ∫ σ in a..b, (inner ℝ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle))
          (secondPart (sliceOf u (σ : UnitAddCircle)))
        - ‖secondPart (sliceOf u (σ : UnitAddCircle))‖ ^ 2 - (1 / 4 : ℝ) * y σ))
    (hhalf : N = 2 → ∀ σ, y (σ + 1 / 2) = y σ)
    (hbr : ∀ᵐ t : UnitAddCircle, -fb * (‖secondPart (sliceOf u t)‖ ^ 2
        + sliceWeightedGrad w (gradPart (sliceOf u t))) ≤
      ‖secondPart (sliceOf u t)‖ ^ 2 + (1 / 4 : ℝ) * ‖gradPart (sliceOf u t)‖ ^ 2
        + inner ℝ (cv t) (secondPart (sliceOf u t)))
    (hconv : (C : UnitAddCircle → HBar) =ᵐ[volume] cv)
    (hB : B = f + C + A) (hA : ‖A‖ ≤ Ab * vn) (σ : ℝ) :
    y σ ≤ (1 / w₀ + 2 * (P / N) * fb) * energyW w u
      + 2 * (P / N) * (‖B‖ + Ab * vn) * Real.sqrt (energyW w u) := by
  have hwn : ∀ y, 0 ≤ w y := fun y => hw0.le.trans (hwl y)
  have hS : (secondCLM u : UnitAddCircle → HBar) =ᵐ[volume] fun t => secondPart (sliceOf u t) :=
    ContinuousLinearMap.coeFn_compLpL secondPart u
  have hGd : (gradCLM u : UnitAddCircle → Freq.X) =ᵐ[volume] fun t => gradPart (sliceOf u t) :=
    ContinuousLinearMap.coeFn_compLpL gradPart u
  have hwc := continuous_sliceWeightedGrad hwm hwn hwu
  have hgpm : AEStronglyMeasurable (fun t => gradPart (sliceOf u t)) volume :=
    gradPart.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  have hgp2 : Integrable (fun t => ‖gradPart (sliceOf u t)‖ ^ 2) volume :=
    ((Lp.memLp (gradCLM u)).integrable_norm_pow two_ne_zero).congr
      (hGd.mono fun t ht => by simp only [ht])
  have hsp2 : Integrable (fun t => ‖secondPart (sliceOf u t)‖ ^ 2) volume :=
    ((Lp.memLp (secondCLM u)).integrable_norm_pow two_ne_zero).congr
      (hS.mono fun t ht => by simp only [ht])
  have hwg0 : ∀ t, 0 ≤ sliceWeightedGrad w (gradPart (sliceOf u t)) := fun t =>
    (mul_nonneg hw0.le (sq_nonneg _)).trans (sliceWeightedGrad_ge hwm hwl hwn hwu _)
  have hwgi : Integrable (fun t => sliceWeightedGrad w (gradPart (sliceOf u t))) volume := by
    refine Integrable.mono' (hgp2.const_mul Wm) (hwc.comp_aestronglyMeasurable hgpm)
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hwg0 t)]
    exact sliceWeightedGrad_le hwm hwn hwu _
  obtain ⟨G, hG⟩ : ∃ G : UnitAddCircle → ℝ, ∀ t, G t =
      ‖(B : UnitAddCircle → HBar) t‖ * ‖secondPart (sliceOf u t)‖
        + ‖(A : UnitAddCircle → HBar) t‖ * ‖secondPart (sliceOf u t)‖
        + fb * (‖secondPart (sliceOf u t)‖ ^ 2 + sliceWeightedGrad w (gradPart (sliceOf u t))) :=
    ⟨_, fun t => rfl⟩
  have hBi : Integrable (fun t => ‖(B : UnitAddCircle → HBar) t‖ * ‖secondPart (sliceOf u t)‖) volume :=
    (integrable_norm_mul_norm_Lp_two B (secondCLM u)).congr (hS.mono fun t ht => by simp only [ht])
  have hAi : Integrable (fun t => ‖(A : UnitAddCircle → HBar) t‖ * ‖secondPart (sliceOf u t)‖) volume :=
    (integrable_norm_mul_norm_Lp_two A (secondCLM u)).congr (hS.mono fun t ht => by simp only [ht])
  have hBA : Integrable (fun t => ‖(B : UnitAddCircle → HBar) t‖ * ‖secondPart (sliceOf u t)‖
      + ‖(A : UnitAddCircle → HBar) t‖ * ‖secondPart (sliceOf u t)‖) volume := hBi.add hAi
  have hsw : Integrable (fun t => ‖secondPart (sliceOf u t)‖ ^ 2
      + sliceWeightedGrad w (gradPart (sliceOf u t))) volume := hsp2.add hwgi
  have hrest : Integrable (fun t => fb * (‖secondPart (sliceOf u t)‖ ^ 2
      + sliceWeightedGrad w (gradPart (sliceOf u t)))) volume := hsw.const_mul fb
  have hGi : Integrable G volume := by
    have := hBA.add hrest
    refine this.congr (ae_of_all _ fun t => ?_)
    simp only [Pi.add_apply, hG]
  have hG0 : ∀ t, 0 ≤ G t := fun t => by
    rw [hG]
    exact add_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (mul_nonneg hfb (add_nonneg (sq_nonneg _) (hwg0 t)))
  have hE : energyW w u = ‖secondCLM u‖ ^ 2 + ∫ t, sliceWeightedGrad w (gradPart (sliceOf u t)) := rfl
  have hwgI : 0 ≤ ∫ t, sliceWeightedGrad w (gradPart (sliceOf u t)) := integral_nonneg hwg0
  have hSE : ‖secondCLM u‖ ≤ Real.sqrt (energyW w u) := by
    rw [← Real.sqrt_sq (norm_nonneg (secondCLM u))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq : ∫ t, ‖secondPart (sliceOf u t)‖ ^ 2 = ‖secondCLM u‖ ^ 2 := by
    rw [← MeasureTheory.L2.integral_norm_sq_eq_norm_sq (secondCLM u)]
    exact integral_congr_ae (hS.mono fun t ht => by simp only [ht])
  have eB : ∫ t, ‖(B : UnitAddCircle → HBar) t‖ * ‖secondPart (sliceOf u t)‖ =
      ∫ t, ‖(B : UnitAddCircle → HBar) t‖ * ‖(secondCLM u : UnitAddCircle → HBar) t‖ :=
    integral_congr_ae (hS.mono fun t ht => by simp only [ht])
  have eA : ∫ t, ‖(A : UnitAddCircle → HBar) t‖ * ‖secondPart (sliceOf u t)‖ =
      ∫ t, ‖(A : UnitAddCircle → HBar) t‖ * ‖(secondCLM u : UnitAddCircle → HBar) t‖ :=
    integral_congr_ae (hS.mono fun t ht => by simp only [ht])
  have hIG : ∫ t, G t ≤ (‖B‖ + Ab * vn) * Real.sqrt (energyW w u) + fb * energyW w u := by
    have a0 : ∫ t, G t = ∫ t, (‖(B : UnitAddCircle → HBar) t‖ * ‖secondPart (sliceOf u t)‖
        + ‖(A : UnitAddCircle → HBar) t‖ * ‖secondPart (sliceOf u t)‖)
        + fb * (‖secondPart (sliceOf u t)‖ ^ 2 + sliceWeightedGrad w (gradPart (sliceOf u t))) :=
      integral_congr_ae (ae_of_all _ fun t => hG t)
    have a1 := integral_add hBA hrest
    have a2 := integral_add hBi hAi
    have a3 := integral_const_mul (μ := (volume : Measure UnitAddCircle)) fb
      (fun t => ‖secondPart (sliceOf u t)‖ ^ 2 + sliceWeightedGrad w (gradPart (sliceOf u t)))
    have a4 := integral_add hsp2 hwgi
    have hE' := congrArg (HMul.hMul fb) hE
    have a5 := congrArg (HMul.hMul fb) a4
    have a6 : fb * ((∫ t, ‖secondPart (sliceOf u t)‖ ^ 2)
        + ∫ t, sliceWeightedGrad w (gradPart (sliceOf u t))) =
        fb * (‖secondCLM u‖ ^ 2 + ∫ t, sliceWeightedGrad w (gradPart (sliceOf u t))) :=
      congrArg (fun z => fb * (z + ∫ t, sliceWeightedGrad w (gradPart (sliceOf u t)))) hsq
    have i1 := integral_norm_mul_norm_le_Lp_two B (secondCLM u)
    have i2 := integral_norm_mul_norm_le_Lp_two A (secondCLM u)
    have j1 : ‖B‖ * ‖secondCLM u‖ ≤ ‖B‖ * Real.sqrt (energyW w u) :=
      mul_le_mul_of_nonneg_left hSE (norm_nonneg _)
    have j2 : ‖A‖ * ‖secondCLM u‖ ≤ Ab * vn * Real.sqrt (energyW w u) :=
      (mul_le_mul_of_nonneg_left hSE (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _))
    linarith
  have hcirc : ∀ g : UnitAddCircle → ℝ, ∫ s in (0 : ℝ)..1, g (s : UnitAddCircle) = ∫ t, g t := by
    intro g
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, integral_Icc_coe_addCircle]
  have hmean : ∫ s in (0 : ℝ)..1, y s ≤ energyW w u / w₀ := by
    have e1 : ∫ s in (0 : ℝ)..1, y s = ∫ s in (0 : ℝ)..1, ‖gradPart (sliceOf u (s : UnitAddCircle))‖ ^ 2 :=
      intervalIntegral.integral_congr_ae (hyae.mono fun s hs _ => hs)
    rw [e1, hcirc (fun t => ‖gradPart (sliceOf u t)‖ ^ 2)]
    have h3 : w₀ * ∫ t, ‖gradPart (sliceOf u t)‖ ^ 2 ≤ ∫ t, sliceWeightedGrad w (gradPart (sliceOf u t)) := by
      rw [← integral_const_mul]
      exact integral_mono (hgp2.const_mul w₀) hwgi fun t => sliceWeightedGrad_ge hwm hwl hwn hwu _
    rw [le_div_iff₀ hw0]
    have := sq_nonneg ‖secondCLM u‖
    linarith [hE]
  have hid' : ∀ a b, a ≤ b → y b - y a = (2 * P) * ∫ σ in a..b,
      (inner ℝ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)) (secondPart (sliceOf u (σ : UnitAddCircle)))
        - ‖secondPart (sliceOf u (σ : UnitAddCircle))‖ ^ 2 - (1 / 4 : ℝ) * y σ) := by
    intro a b hab
    rw [← hid a b hab, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  have hadd : (B : UnitAddCircle → HBar) =ᵐ[volume] fun t => (f : UnitAddCircle → HBar) t
      + (C : UnitAddCircle → HBar) t + (A : UnitAddCircle → HBar) t := by
    rw [hB]
    filter_upwards [Lp.coeFn_add (f + C) A, Lp.coeFn_add f C] with t h1 h2
    exact h1.trans (congrArg (· + (A : UnitAddCircle → HBar) t) h2)
  have hpt : ∀ᵐ t : UnitAddCircle, ∀ r : ℝ, r = ‖gradPart (sliceOf u t)‖ ^ 2 →
      inner ℝ ((f : UnitAddCircle → HBar) t) (secondPart (sliceOf u t))
        - ‖secondPart (sliceOf u t)‖ ^ 2 - (1 / 4 : ℝ) * r ≤ G t := by
    filter_upwards [hbr, hconv, hadd] with t hb hc ha r hr
    rw [hG, hr]
    have q0 : inner ℝ ((B : UnitAddCircle → HBar) t) (secondPart (sliceOf u t)) =
        inner ℝ ((f : UnitAddCircle → HBar) t + (C : UnitAddCircle → HBar) t + (A : UnitAddCircle → HBar) t)
          (secondPart (sliceOf u t)) :=
      congrArg (fun z => inner ℝ z (secondPart (sliceOf u t))) ha
    have q1 := inner_add_left (𝕜 := ℝ) ((f : UnitAddCircle → HBar) t + (C : UnitAddCircle → HBar) t)
      ((A : UnitAddCircle → HBar) t) (secondPart (sliceOf u t))
    have q2 := inner_add_left (𝕜 := ℝ) ((f : UnitAddCircle → HBar) t) ((C : UnitAddCircle → HBar) t)
      (secondPart (sliceOf u t))
    have q3 : inner ℝ ((C : UnitAddCircle → HBar) t) (secondPart (sliceOf u t)) =
        inner ℝ (cv t) (secondPart (sliceOf u t)) :=
      congrArg (fun z => inner ℝ z (secondPart (sliceOf u t))) hc
    have i1 := real_inner_le_norm ((B : UnitAddCircle → HBar) t) (secondPart (sliceOf u t))
    have i2 := (neg_le_abs (inner ℝ ((A : UnitAddCircle → HBar) t) (secondPart (sliceOf u t)))).trans
      (abs_real_inner_le_norm ((A : UnitAddCircle → HBar) t) (secondPart (sliceOf u t)))
    linarith
  have hhg : ∀ᵐ σ : ℝ, (inner ℝ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle))
        (secondPart (sliceOf u (σ : UnitAddCircle)))
      - ‖secondPart (sliceOf u (σ : UnitAddCircle))‖ ^ 2 - (1 / 4 : ℝ) * y σ) ≤ G (σ : UnitAddCircle) := by
    filter_upwards [(ae_coe_iff _).1 hpt, hyae] with σ a b
    exact a _ b
  have hgper : ∀ σ : ℝ, G ((σ + 1 : ℝ) : UnitAddCircle) = G (σ : UnitAddCircle) := fun σ => by
    rw [AddCircle.coe_add_period]
  have hgi : IntervalIntegrable (fun σ : ℝ => G (σ : UnitAddCircle)) volume 0 1 := by
    have hmp := AddCircle.measurePreserving_mk (1 : ℝ) (0 : ℝ)
    have := (hmp.integrable_comp hGi.aestronglyMeasurable).2 hGi
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
    have h' : Integrable (G ∘ QuotientAddGroup.mk) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      simpa using this
    exact h'
  have hmain := le_integral_add_mul_integral_of_periodic (g := fun σ : ℝ => G (σ : UnitAddCircle)) hN (by positivity) hyc hyper
    hhalf hid' hhg (fun σ => hG0 _) hgper hgi σ
  rw [hcirc G] at hmain
  have hc' : 0 ≤ 2 * P / N := div_nonneg (by positivity) (Nat.cast_nonneg N)
  have key := mul_le_mul_of_nonneg_left hIG hc'
  have e1 : 2 * P / (N : ℝ) = 2 * (P / N) := by ring
  have e2 : energyW w u / w₀ = 1 / w₀ * energyW w u := by ring
  rw [e1] at key hmain
  rw [e2] at hmean
  linarith

end Internal.SupBound

set_option maxHeartbeats 4000000 in
open Internal.SupBound in
theorem supBoundHolds_of (h1 : FreeEnergyLocalHolds) (h2 : FrozenBridgeHolds) (_h3 : InvarianceHolds)
    (h4 : DataHolds) (_h5 : ReadingEnergyHolds) (h6 : ConvectionHolds) (h7 : FreeEquivariantHolds) :
    SupBoundHolds := by
  intro k d hd p hp f hf κ
  have hP : 0 < d.period p := hd.period_pos p hp
  obtain ⟨y, hyc, hyper, hyae, hid⟩ := h1 (d.period p) hP f
  have hN : d.twist = 1 ∨ d.twist = 2 := hd.twist_mem.imp id fun h => h.1
  have hhalf : d.twist = 2 → ∀ σ, y (σ + 1 / 2) = y σ := by
    intro htw
    rcases hd.twist_mem with h | ⟨_, Q, hQ⟩
    · omega
    · exact half_periodic _ d.symmetries Q hQ (h7 d.symmetries (d.period p) hP f hf) y hyc hyae
  have hex := (h6 d hd p hp).1
  have hconv : ConvectionSpec d p (convection d p) := by
    unfold convection
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have hB : (bordered d p (f, κ)).1 = f + convection d p (freeInv (d.period p) f) + actuatorH d κ := by unfold bordered; simp
  have hb := core_bound hN hP hd.weight_pos hd.weightFn_measurable hd.weightFn_lower
    hd.weightFn_upper hd.formBound_nonneg (freeInv (d.period p) f) f (bordered d p (f, κ)).1
    (actuatorH d κ) (convection d p (freeInv (d.period p) f))
    (fun t => solField (sliceConvection (d.profile p (circleRep t))
      (gradPart (sliceOf (freeInv (d.period p) f) t))))
    y hyc hyper hyae hid hhalf (h2 d hd p hp f hf) (hconv _) hB ((h4 d hd p hp).2.2.2.1 κ)
  exact supGrad_bound _ y _ hyae hb

end Breakdown.Cert
