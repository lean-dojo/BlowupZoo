/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpace
public import NavierStokes.Unforced.Uniqueness.LocalEnergyAuxTime
import PDE.Analysis.Calculus.SpaceTime.TimeFirst
import PDE.Analysis.ODE.DifferentialInequalities

/-!
# Uniqueness of smooth solutions of bounded energy for the fractional equations

## Motivation

The chain on `ℝ³` compares a hypothetical global smooth solution of bounded energy with the
smooth solution that the mild solution defines. This module proves that two such solutions
with the same datum agree, if one of them has bounded velocity and gradient. It is the
uniqueness step of the analogue with fractional dissipation on `ℝ³` (question `unforced`).

## The idea

Let `u`, `v` be the two solutions and `w = v - u`. Both are forced solutions with the forces
`(-Δ)^α u` and `(-Δ)^α v`. The energy identity with the cutoff `χ = cutoffPow r` gives the
derivative of `E_r(t) = ½ ∫ χ |w|²`. The force term is `∫ χ w · (-Δ)^α w`, by additivity of
the operator, and it equals `∫ w · (-Δ)^α (χ w)` by symmetry. The pressure term is rewritten
as stress pairings. The result is the right side that the difference estimate bounds by
`2B E_r + K (1 + B)(A² + A⁶)/r`, with `B` the bound of `u` and `∇u` and `A²` a bound of the
energy of `w`. Since `E_r(0) = 0`, a Gronwall argument gives `E_r(t) ≤ M/r` on `[0, T]`. For a
fixed radius `R ≤ r` the cutoff energy at `R` is at most the one at `r`, so it is zero, and
`w` vanishes on the ball where the cutoff is one. Every point lies in such a ball.

## Main results

* **all** `Breakdown.fracUniqueness_of`:
  `ForcedLocalEnergyStatement`, `ForcedPressureDifferenceStatement`, `FracForcedStatement`,
  `FracDifferenceStatement`, `SymmetryCompactStatement`, `AdditivityStatement` and
  `RemainderIntegrableStatement` imply `FracUniquenessStatement`: for `1 < α < 5/4`, if
  `FracSolutionOn α T u p` and `FracSolutionOn α T v q`, both with bounded energy on
  `[0, T]`, `u` has bounded velocity and gradient, and `u 0 = v 0`, then `u t = v t` for all
  `t` in `[0, T]`.
* **all** `Breakdown.FracInternal.SpaceUniqueness.dissipation_eq`: under the symmetry
  statement, for a smooth `w` in `L²` and `r > 0`,
  `∫ cutoffPow r ⟨w, (-Δ)^α w⟩ = ∫ ⟨w, (-Δ)^α (cutoffPow r • w)⟩`.
* **all** `Breakdown.FracInternal.SpaceUniqueness.power_sub_eq`: under the additivity and
  integrability statements, `(-Δ)^α f - (-Δ)^α g = (-Δ)^α (f - g)` for smooth `f`, `g` in `L²`.

The other 2 public declarations bound the energy of a difference and place a continuous
field of finite energy in `L²`.

## Relations

`Breakdown.FracUniquenessStatement` and the other propositions are defined in
`NavierStokes.Unforced.Frac.StSpace` and `NavierStokes.Unforced.Frac.StOperator`. The module
uses `NavierStokes.Unforced.Uniqueness.LocalEnergyAuxTime`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`
(`Breakdown.FracInternal.SpaceAssembly.uniqueness`), as a hypothesis of
`Breakdown.fracSpaceUnitBreakdown_of`.

The module uses the shared lemmas `PDE.Analysis.le_of_hasDerivAt_le_mul_add` of
`PDE.Analysis.ODE.DifferentialInequalities`, and `Breakdown.cutoffPow_mono` of
`NavierStokes.Unforced.Uniqueness.CutoffBounds`.

## What stays open

The seven statements are hypotheses here; the export module supplies them. The uniqueness is
among smooth solutions of bounded energy, for `1 < α < 5/4`, and one of the two solutions
must have bounded velocity and gradient.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.FracInternal.SpaceUniqueness

open Breakdown.Internal.CutoffEnergy


theorem power_sub_eq (h6 : AdditivityStatement) (h7 : RemainderIntegrableStatement) {α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 3 / 2) {f g : Space → Space} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfL : MemLp f 2 volume) (hgL : MemLp g 2 volume) (x : Space) :
    fractionalPowerAt α f x - fractionalPowerAt α g x = fractionalPowerAt α (f - g) x := by
  have hd : ContDiff ℝ ∞ (f - g) := hf.sub hg
  have key := h6 α g (f - g) x (h7 α hα1 hα2 g hg (Or.inl hgL) x)
    (h7 α hα1 hα2 (f - g) hd (Or.inl (hfL.sub hgL)) x)
    (hg.differentiable (by simp) x) (hd.differentiable (by simp) x)
    (show ContDiff ℝ 2 g from hg.of_le (by norm_cast)).contDiffAt
    (show ContDiff ℝ 2 (f - g) from hd.of_le (by norm_cast)).contDiffAt
  rw [add_sub_cancel] at key
  rw [key, add_sub_cancel_left]

theorem dissipation_eq (h5 : SymmetryCompactStatement) {α : ℝ} (hα1 : 1 < α) (hα2 : α < 3 / 2)
    {w : Space → Space} (hw : ContDiff ℝ ∞ w) (hwL : MemLp w 2 volume) {r : ℝ} (hr : 0 < r) :
    (∫ x, cutoffPow r x * inner ℝ (w x) (fractionalPowerAt α w x)) =
      ∫ x, inner ℝ (w x) (fractionalPowerAt α (fun y => cutoffPow r y • w y) x) := by
  have hφ : ContDiff ℝ ∞ (fun y => cutoffPow r y • w y) := (Breakdown.contDiff_cutoffPow hr).smul hw
  have hφc : HasCompactSupport (fun y => cutoffPow r y • w y) :=
    hasCompactSupport_of_cutoffPow hr fun x h => by simp [h]
  obtain ⟨-, -, hsym⟩ := h5 α hα1 hα2 w _ hw (Or.inl hwL) hφ hφc
  rw [← hsym]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [inner_smul_right, real_inner_comm]

end FracInternal.SpaceUniqueness

open FracInternal.SpaceUniqueness Internal.CutoffEnergy in
theorem fracUniqueness_of (h1 : ForcedLocalEnergyStatement) (h2 : ForcedPressureDifferenceStatement)
    (h3 : FracForcedStatement) (h4 : FracDifferenceStatement) (h5 : SymmetryCompactStatement)
    (h6 : AdditivityStatement) (h7 : RemainderIntegrableStatement) : FracUniquenessStatement := by
  intro α hα1 hα5 T u v p q hu hv hEu hEv hB h0 t ht
  have hα2 : α < 3 / 2 := by linarith
  rcases eq_or_lt_of_le ht.1 with h | htpos
  · rw [← h]; exact h0
  have hFu := h3 α hα1 hα2 T u p hu hEu
  have hFv := h3 α hα1 hα2 T v q hv hEv
  obtain ⟨Au, hAu⟩ := id hEu
  obtain ⟨Av, hAv⟩ := id hEv
  obtain ⟨B, hBd⟩ := id hB
  obtain ⟨K, r₀, hr₀, hK⟩ := h4 α hα1 hα5
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hus : ∀ τ ∈ Icc 0 T, ContDiff ℝ ∞ (u τ) := fun τ hτ => ContDiffOn.contDiff_prodMk_right hu.smooth_velocity hτ
  have hvs : ∀ τ ∈ Icc 0 T, ContDiff ℝ ∞ (v τ) := fun τ hτ => ContDiffOn.contDiff_prodMk_right hv.smooth_velocity hτ
  set A := Real.sqrt (2 * |Au| + 2 * |Av|) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = 2 * |Au| + 2 * |Av| := Real.sq_sqrt (by positivity)
  have hdata : ∀ τ ∈ Ioo 0 T, IsDifferenceData A B B (u τ) (v τ - u τ) := by
    intro τ hτ
    have hτ' := Ioo_subset_Icc_self hτ
    have hus := hus τ hτ'
    have hvs := hvs τ hτ'
    refine ⟨⟨hvs.sub hus, ?_, hA0, ?_⟩, hus, hu.incompressible τ hτ',
      fun x => (hBd τ hτ' x).1, fun x => (hBd τ hτ' x).2⟩
    · intro x
      have hf : fderiv ℝ (v τ - u τ) x = fderiv ℝ (v τ) x - fderiv ℝ (u τ) x :=
        fderiv_sub (hvs.differentiable (by simp) x) (hus.differentiable (by simp) x)
      have e1 := hv.incompressible τ hτ' x
      have e2 := hu.incompressible τ hτ' x
      unfold divergenceAt at e1 e2 ⊢
      rw [hf]
      simp only [sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib, e1, e2,
        sub_zero]
    · rw [hA2]
      simpa only [Pi.sub_apply] using
        lintegral_norm_sub_sq_le hus.continuous (hAu τ hτ') (hAv τ hτ')
  set M := exp (|2 * B| * T) * exp (|2 * B| * T) * T * |K * (1 + B) * (A ^ 2 + A ^ 6)| with hM
  have hbound : ∀ r : ℝ, r₀ ≤ r → cutoffEnergy r (v t - u t) ≤ M / r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le one_pos (hr₀.trans hr)
    have hderiv : ∀ τ ∈ Ioo 0 T, HasDerivAt (fun τ => cutoffEnergy r (v τ - u τ))
        (fracDifferenceRHS α r (u τ) (v τ - u τ)) τ := by
      intro τ hτ
      have hτ' := Ioo_subset_Icc_self hτ
      have huL := memLp_of_energy (hus τ hτ').continuous (hAu τ hτ')
      have hvL := memLp_of_energy (hvs τ hτ').continuous (hAv τ hτ')
      have e1 : (∫ x, cutoffPow r x * inner ℝ (v τ x - u τ x)
          (fractionalPowerAt α (v τ) x - fractionalPowerAt α (u τ) x)) =
          ∫ x, inner ℝ ((v τ - u τ) x)
            (fractionalPowerAt α (fun y => cutoffPow r y • (v τ - u τ) y) x) := by
        rw [← dissipation_eq (w := v τ - u τ) h5 hα1 hα2 ((hvs τ hτ').sub (hus τ hτ')) (hvL.sub huL) hr0]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [power_sub_eq h6 h7 hα1 hα2 (hvs τ hτ') (hus τ hτ') hvL huL x, Pi.sub_apply]
      have hD := (h1 T u v p q _ _ hFu hFv r hr0).2 τ hτ
      rw [h2 T u v p q _ _ hFu hFv hEu hEv r hr0 τ hτ] at hD
      beta_reduce at hD
      rw [e1] at hD
      convert hD using 1
      simp only [fracDifferenceRHS, Pi.sub_apply, add_sub_cancel]
    have hy0 : cutoffEnergy r (v 0 - u 0) = 0 := by
      simp [cutoffEnergy, h0]
    have key := le_of_hasDerivAt_le_mul_add (L := 2 * B) (c := K * (1 + B) * (A ^ 2 + A ^ 6) / r)
      hT (h1 T u v p q _ _ hFu hFv r hr0).1 hderiv
      (fun τ hτ => hK A B B (u τ) (v τ - u τ) (hdata τ hτ) r hr) hy0 t ht
    rw [abs_div, abs_of_pos hr0] at key
    rw [hM, mul_div_assoc]
    simpa only [mul_div_assoc] using key
  have hw : ContDiff ℝ ∞ (v t - u t) := (hvs t ht).sub (hus t ht)
  have hwc : Continuous (fun x => ‖(v t - u t) x‖ ^ 2) := hw.continuous.norm.pow 2
  funext x₀
  set R := max r₀ ‖x₀‖ with hR
  have hR1 : r₀ ≤ R := le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (hr₀.trans hR1)
  have hint : ∀ r : ℝ, 0 < r → Integrable (fun x => cutoffPow r x * ‖(v t - u t) x‖ ^ 2) :=
    fun r hr => integrable_cutoffPow_mul hr hwc
  have hFR : ∀ r : ℝ, R ≤ r →
      (∫ x, cutoffPow R x * ‖(v t - u t) x‖ ^ 2) ≤ 2 * M / r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hR0 hr
    have h1 : (∫ x, cutoffPow R x * ‖(v t - u t) x‖ ^ 2) ≤
        ∫ x, cutoffPow r x * ‖(v t - u t) x‖ ^ 2 :=
      integral_mono (hint R hR0) (hint r hr0)
        (fun x => mul_le_mul_of_nonneg_right (cutoffPow_mono hR0 hr x) (by positivity))
    have h2 := hbound r (hR1.trans hr)
    unfold cutoffEnergy at h2
    rw [mul_div_assoc]
    linarith
  have htend : Tendsto (fun r : ℝ => 2 * M / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hle : (∫ x, cutoffPow R x * ‖(v t - u t) x‖ ^ 2) ≤ 0 :=
    ge_of_tendsto htend ((eventually_ge_atTop R).mono hFR)
  have hnn : ∀ x, 0 ≤ cutoffPow R x * ‖(v t - u t) x‖ ^ 2 := fun x =>
    mul_nonneg (pow_nonneg (radialCutoff_nonneg R x) 4) (by positivity)
  have hzero : (∫ x, cutoffPow R x * ‖(v t - u t) x‖ ^ 2) = 0 :=
    le_antisymm hle (integral_nonneg hnn)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => hnn x) (hint R hR0)).1 hzero
  have hcont : Continuous (fun x => cutoffPow R x * ‖(v t - u t) x‖ ^ 2) :=
    (Breakdown.contDiff_cutoffPow hR0).continuous.mul hwc
  have hfun := (Continuous.ae_eq_iff_eq volume hcont continuous_zero).1 hae
  have hx := congrFun hfun x₀
  have hone : cutoffPow R x₀ = 1 := by
    simp [cutoffPow, radialCutoff_eq_one hR0 (le_max_right r₀ ‖x₀‖)]
  rw [hone, one_mul, Pi.zero_apply] at hx
  have hw0 : (v t - u t) x₀ = 0 := norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hx)
  rw [Pi.sub_apply, sub_eq_zero] at hw0
  exact hw0.symm

end Breakdown
