/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StRealize
public import NavierStokes.Unforced.FreqTr.FieldOp
public import PDE.Analysis.Complex.Definitions

/-!
# The bilinear term under the heat flow, and its continuity in `τ`

## Motivation

The framework asks that the heat flow for the time `s` applied to `K τ u v` is
`K (s + τ) u v`, and that `τ ↦ K τ u v` is continuous for `τ > 0`. This module proves both
for the fractional bilinear term. It serves the realization of the fractional equations, in
the analogue with fractional dissipation (question `unforced`).

## The idea

The multipliers satisfy `φ_τ(ξ) e^{-s(2π|ξ|)^{2α}} = φ_{s+τ}(ξ)` for `s ≥ 0`, where
`φ_τ(ξ) = 2π|ξ| e^{-τ(2π|ξ|)^{2α}}`. So `fracPhiX α τ (fracHeatX α s ψ) = fracPhiX α (s + τ) ψ`.
The heat flow is symmetric on `X`; testing `fracHeatX α s (fracBilinX α τ u v)` against `ψ`
moves the heat flow to `ψ` and gives the form at the time `s + τ`. Continuity at `τ₀ > 0`
follows from the shift: near `τ₀`, `K τ u v = fracHeatX α (τ - τ₀/2) (K (τ₀/2) u v)`, and the
heat flow is strongly continuous. The module also contains tools for scalar multipliers on
`L²`. Among them is a split of `φ_τ` into its part on the frequencies `2π|ξ| ≤ 1` and
`φ_{s+τ}` times a factor on the other frequencies; the factor is bounded when `α ≤ 0`, the
case in which the split is applied.

## Main results

* **all** `Breakdown.Freq.fracBilinShift`: `FracBilinExists α` and `FracHeatSemigroup α` imply
  `FracBilinShift α`: for `s ≥ 0`, `τ > 0` and `u`, `v` in `X`,
  `fracHeatX α s (fracBilinX α τ u v) = fracBilinX α (s + τ) u v`.
* **all** `Breakdown.Freq.fracBilinContinuous`: `FracBilinExists α` and
  `FracHeatSemigroup α` imply `FracBilinContinuous α`: `τ ↦ fracBilinX α τ u v` is continuous
  on `(0, ∞)`. The further hypotheses of the theorem (`1 < α`, `FracBilinBound α`,
  `FracPhiBounds α`, `FracPhiVelocity α`) are not used in the proof.
* **all** `Breakdown.Freq.FracInternal.BilinShiftCont.phiX_heatX`: under
  `FracHeatSemigroup α`, for `s ≥ 0` and `τ > 0`,
  `fracPhiX α τ (fracHeatX α s ψ) = fracPhiX α (s + τ) ψ`.
* **general lemma** `Breakdown.Freq.FracInternal.BilinShiftCont.phi_mul_heat`: for `s ≥ 0`,
  `fracPhiFactor α τ ξ * fracHeatFactor α s ξ = fracPhiFactor α (s + τ) ξ`.
* **general lemma** `Breakdown.Freq.FracInternal.BilinShiftCont.phi_bound`: for `α > 0` and `τ > 0`,
  `|fracPhiFactor α τ ξ| ≤ 1 + n!/τⁿ` with `n = ⌈1/(2α)⌉`.
* **general lemma** `Breakdown.Freq.FracInternal.BilinShiftCont.bounded_realized`: a bounded
  measurable real multiplier `m` is realized on `L²` by `fieldOp id (scalarMul m)`.
* **general lemma** `Breakdown.Freq.FracInternal.BilinShiftCont.split_eq`: the split
  `fracPhiFactor α τ ξ = lowPart α τ ξ + fracPhiFactor α (s + τ) ξ * highPart α s ξ`.

The other 16 public declarations define `scalarMul`, `lowPart` and `highPart`, prove their
measurability and bounds, realize the heat operator as a scalar multiplier, and restate the
specification of `fracBilinX`.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StRealize`; the module uses
`NavierStokes.Unforced.FreqTr.FieldOp`. Both end theorems are used by
`NavierStokes.Unforced.Frac.RExports` and the two export modules; `fracBilinShift` is also
used by `NavierStokes.Unforced.FracCert.SmoothFirstGain`.

## What stays open

Nothing beyond the two hypotheses, which `Breakdown.Freq.fracBilin_holds` and
`Breakdown.Freq.fracHeatSemigroup` prove.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff Nat

noncomputable section

namespace Breakdown.Freq

namespace FracInternal.BilinShiftCont

def scalarMul (m : Space → ℝ) : Space → Coef →L[ℝ] Coef :=
  fun ξ => m ξ • ContinuousLinearMap.id ℝ Coef

theorem realized_ae {T : L2C →L[ℝ] L2C} {m : Space → ℝ} (hT : IsRealizedBy T id (scalarMul m))
    (f : L2C) : (T f : Space → Coef) =ᵐ[volume] fun ξ => m ξ • (f : Space → Coef) ξ := by
  filter_upwards [hT f] with ξ h
  simpa [scalarMul] using h

theorem realized_of_ae {T : L2C →L[ℝ] L2C} {m : Space → ℝ}
    (h : ∀ f : L2C, (T f : Space → Coef) =ᵐ[volume] fun ξ => m ξ • (f : Space → Coef) ξ) :
    IsRealizedBy T id (scalarMul m) := by
  intro f
  filter_upwards [h f] with ξ hξ
  simpa [scalarMul] using hξ

theorem bounded_realized {m : Space → ℝ} (hm : Measurable m) {C : ℝ} (hC : ∀ ξ, |m ξ| ≤ C) :
    IsRealizedBy (fieldOp id (scalarMul m)) id (scalarMul m) := by
  have hF : AEStronglyMeasurable (scalarMul m) volume :=
    hm.aestronglyMeasurable.smul aestronglyMeasurable_const
  have hB : ∀ ξ, ‖scalarMul m ξ‖ ≤ C := by
    intro ξ
    calc ‖scalarMul m ξ‖ ≤ ‖m ξ‖ * ‖ContinuousLinearMap.id ℝ Coef‖ := norm_smul_le _ _
      _ ≤ |m ξ| * 1 := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
      _ ≤ C := by rw [mul_one]; exact hC ξ
  exact isRealizedBy_fieldOp (ContinuousLinearEquiv.refl ℝ Space) ContinuousLinearEquiv.coe_refl' hF hB

theorem heat_eq (α s : ℝ) : fracHeatL2 α s = fieldOp id (scalarMul (fracHeatFactor α s)) := rfl

theorem heat_realized (α s : ℝ) :
    IsRealizedBy (fracHeatL2 α s) id (scalarMul (fracHeatFactor α s)) := by
  rw [heat_eq]
  refine bounded_realized (C := 1) (by unfold fracHeatFactor; fun_prop) fun ξ => ?_
  unfold fracHeatFactor
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  have := le_max_right s 0
  positivity

theorem phi_measurable (α τ : ℝ) : Measurable (fracPhiFactor α τ) := by
  unfold fracPhiFactor; fun_prop

theorem phi_mul_heat (α τ : ℝ) {s : ℝ} (hs : 0 ≤ s) (ξ : Space) :
    fracPhiFactor α τ ξ * fracHeatFactor α s ξ = fracPhiFactor α (s + τ) ξ := by
  unfold fracPhiFactor fracHeatFactor
  rw [max_eq_left hs, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem phi_bound {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) (ξ : Space) :
    |fracPhiFactor α τ ξ| ≤ 1 + ((⌈1 / (2 * α)⌉₊)! : ℝ) / τ ^ ⌈1 / (2 * α)⌉₊ := by
  set n := ⌈1 / (2 * α)⌉₊ with hn
  unfold fracPhiFactor
  set a := 2 * π * ‖ξ‖ with ha
  have ha0 : 0 ≤ a := by positivity
  have hE : 0 < Real.exp (-(τ * a ^ (2 * α))) := Real.exp_pos _
  have hE1 : Real.exp (-(τ * a ^ (2 * α))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; positivity
  have hF : 0 ≤ ((n)! : ℝ) / τ ^ n := by positivity
  rw [abs_of_nonneg (by positivity)]
  rcases le_or_gt a 1 with h1 | h1
  · calc a * Real.exp (-(τ * a ^ (2 * α))) ≤ a * 1 := mul_le_mul_of_nonneg_left hE1 ha0
      _ ≤ 1 + ((n)! : ℝ) / τ ^ n := by linarith
  · have hb : a ≤ (a ^ (2 * α)) ^ n := by
      have hn1 : 1 ≤ 2 * α * n := by
        have h := Nat.le_ceil (1 / (2 * α))
        rw [← hn, div_le_iff₀ (by positivity)] at h
        linarith
      calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
        _ ≤ a ^ (2 * α * n) := Real.rpow_le_rpow_of_exponent_le h1.le hn1
        _ = (a ^ (2 * α)) ^ n := by rw [Real.rpow_mul ha0, Real.rpow_natCast]
    set x := τ * a ^ (2 * α) with hxdef
    have hx0 : 0 ≤ x := by positivity
    have hxn : x ^ n * Real.exp (-x) ≤ n ! := by
      have h := Real.pow_div_factorial_le_exp x hx0 n
      rw [div_le_iff₀ (by positivity)] at h
      calc x ^ n * Real.exp (-x) ≤ (Real.exp x * n !) * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right h hE.le
        _ = n ! := by
            rw [mul_comm (Real.exp x), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
              mul_one]
    have hxe : (a ^ (2 * α)) ^ n = x ^ n / τ ^ n := by
      rw [hxdef, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ hτ.ne')]
    calc a * Real.exp (-x) ≤ (a ^ (2 * α)) ^ n * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hb hE.le
      _ = (x ^ n * Real.exp (-x)) / τ ^ n := by rw [hxe]; ring
      _ ≤ (n ! : ℝ) / τ ^ n := by gcongr
      _ ≤ 1 + ((n)! : ℝ) / τ ^ n := by linarith

def lowPart (α τ : ℝ) (ξ : Space) : ℝ :=
  fracPhiFactor α τ ξ * (if 2 * π * ‖ξ‖ ≤ 1 then 1 else 0)

def highPart (α s : ℝ) (ξ : Space) : ℝ :=
  Real.exp (s * (2 * π * ‖ξ‖) ^ (2 * α)) * (1 - if 2 * π * ‖ξ‖ ≤ 1 then 1 else 0)

theorem cut_measurable : Measurable (fun ξ : Space => if 2 * π * ‖ξ‖ ≤ 1 then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const

theorem lowPart_measurable (α τ : ℝ) : Measurable (lowPart α τ) :=
  (phi_measurable α τ).mul cut_measurable

theorem highPart_measurable (α s : ℝ) : Measurable (highPart α s) :=
  (by fun_prop : Measurable fun ξ : Space => Real.exp (s * (2 * π * ‖ξ‖) ^ (2 * α))).mul
    (measurable_const.sub cut_measurable)

theorem lowPart_bound (α : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (ξ : Space) : |lowPart α τ ξ| ≤ 1 := by
  unfold lowPart fracPhiFactor
  by_cases h : 2 * π * ‖ξ‖ ≤ 1
  · rw [ite_eq_left h, mul_one, abs_of_nonneg (by positivity)]
    have hE : Real.exp (-(τ * (2 * π * ‖ξ‖) ^ (2 * α))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    calc 2 * π * ‖ξ‖ * Real.exp (-(τ * (2 * π * ‖ξ‖) ^ (2 * α)))
        ≤ 2 * π * ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ 1 := by linarith
  · rw [ite_eq_right h, mul_zero, abs_zero]; exact zero_le_one

theorem highPart_bound {α s : ℝ} (hα : α ≤ 0) (hs : 0 ≤ s) (ξ : Space) :
    |highPart α s ξ| ≤ Real.exp s := by
  unfold highPart
  by_cases h : 2 * π * ‖ξ‖ ≤ 1
  · rw [ite_eq_left h, sub_self, mul_zero, abs_zero]; exact (Real.exp_pos s).le
  · rw [ite_eq_right h, sub_zero, mul_one, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have hb : (2 * π * ‖ξ‖) ^ (2 * α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt (not_le.mp h)) (by linarith)
    exact mul_le_of_le_one_right hs hb

theorem split_eq (α τ : ℝ) {s : ℝ} (ξ : Space) :
    fracPhiFactor α τ ξ = lowPart α τ ξ + fracPhiFactor α (s + τ) ξ * highPart α s ξ := by
  have e : fracPhiFactor α (s + τ) ξ * Real.exp (s * (2 * π * ‖ξ‖) ^ (2 * α)) =
      fracPhiFactor α τ ξ := by
    unfold fracPhiFactor
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  unfold lowPart highPart
  linear_combination (-(1 - if 2 * π * ‖ξ‖ ≤ 1 then (1 : ℝ) else 0)) * e

theorem realized_of_shift {α s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ) {T : L2C →L[ℝ] L2C}
    (hT : IsRealizedBy T id (scalarMul (fracPhiFactor α (s + τ)))) :
    ∃ T', IsRealizedBy T' id (scalarMul (fracPhiFactor α τ)) := by
  rcases lt_or_ge 0 α with hα | hα
  · exact ⟨_, bounded_realized (phi_measurable α τ) (phi_bound hα hτ)⟩
  · have h1 := bounded_realized (lowPart_measurable α τ) (lowPart_bound α hτ.le)
    have h2 := bounded_realized (highPart_measurable α s) (highPart_bound hα hs)
    refine ⟨fieldOp id (scalarMul (lowPart α τ)) + T ∘L fieldOp id (scalarMul (highPart α s)),
      realized_of_ae fun f => ?_⟩
    change ((fieldOp id (scalarMul (lowPart α τ)) f +
      T (fieldOp id (scalarMul (highPart α s)) f) : L2C) : Space → Coef) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_add (fieldOp id (scalarMul (lowPart α τ)) f)
        (T (fieldOp id (scalarMul (highPart α s)) f)), realized_ae h1 f,
      realized_ae hT (fieldOp id (scalarMul (highPart α s)) f), realized_ae h2 f]
      with ξ e0 e1 e2 e3
    rw [e0, Pi.add_apply, e1, e2, e3, smul_smul, ← add_smul, ← split_eq]

theorem phi_heat (α : ℝ) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ) (f : L2C) :
    fieldOp id (scalarMul (fracPhiFactor α τ)) (fracHeatL2 α s f) =
      fieldOp id (scalarMul (fracPhiFactor α (s + τ))) f := by
  by_cases hA : ∃ T, IsRealizedBy T id (scalarMul (fracPhiFactor α τ))
  · obtain ⟨T, hT⟩ := hA
    have hH := heat_realized α s
    have hB : IsRealizedBy (T ∘L fracHeatL2 α s) id (scalarMul (fracPhiFactor α (s + τ))) :=
      realized_of_ae fun g => by
        filter_upwards [realized_ae hT (fracHeatL2 α s g), realized_ae hH g] with ξ e1 e2
        rw [ContinuousLinearMap.comp_apply, e1, e2, smul_smul, phi_mul_heat α τ hs]
    rw [fieldOp_eq_of_isRealizedBy hB, fieldOp_eq_of_isRealizedBy hT]
    rfl
  · have hB : ¬ ∃ T, IsRealizedBy T id (scalarMul (fracPhiFactor α (s + τ))) :=
      fun ⟨_, hT⟩ => hA (realized_of_shift hs hτ hT)
    have e1 : fieldOp id (scalarMul (fracPhiFactor α τ)) = 0 := by
      unfold fieldOp; exact dite_eq_right hA
    have e2 : fieldOp id (scalarMul (fracPhiFactor α (s + τ))) = 0 := by
      unfold fieldOp; exact dite_eq_right hB
    rw [e1, e2]
    rfl

theorem phiX_heatX {α : ℝ} (h2 : FracHeatSemigroup α) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (ψ : X) : fracPhiX α τ (fracHeatX α s ψ) = fracPhiX α (s + τ) ψ := by
  have e1 : fracPhiX α τ (fracHeatX α s ψ) =
      toPhys (fieldOp id (scalarMul (fracPhiFactor α τ)) ((fracHeatX α s ψ : X) : L2C)) := rfl
  have e2 : fracPhiX α (s + τ) ψ =
      toPhys (fieldOp id (scalarMul (fracPhiFactor α (s + τ))) (ψ : L2C)) := rfl
  rw [e1, e2, h2.2.2.2.2.2 s ψ, phi_heat α hs hτ]

end FracInternal.BilinShiftCont

open FracInternal.BilinShiftCont in
theorem fracBilinShift (α : ℝ) (h1 : FracBilinExists α) (h2 : FracHeatSemigroup α) :
    FracBilinShift α := by
  intro s τ hs hτ u v
  have hst : 0 < s + τ := by linarith
  apply ext_inner_right ℝ
  intro ψ
  rw [h2.2.2.2.2.1 s, spec_of_exists h1 hτ, spec_of_exists h1 hst, fracBilinForm, fracBilinForm,
    phiX_heatX h2 hs hτ]

theorem fracBilinContinuous (α : ℝ) (_hα : 1 < α) (h1 : FracBilinExists α)
    (_h2 : FracBilinBound α) (_h3 : FracPhiBounds α) (_h4 : FracPhiVelocity α)
    (h5 : FracHeatSemigroup α) : FracBilinContinuous α := by
  intro u v τ₀ hτ₀
  have hτ : (0 : ℝ) < τ₀ := hτ₀
  have hs : 0 < τ₀ / 2 := by positivity
  have hc : ContinuousAt (fun t => fracHeatX α t (fracBilinX α (τ₀ / 2) u v)) (τ₀ - τ₀ / 2) :=
    (h5.2.2.2.1 (fracBilinX α (τ₀ / 2) u v)).continuousAt (Ici_mem_nhds (by linarith))
  have hcont : ContinuousAt (fun τ => fracHeatX α (τ - τ₀ / 2) (fracBilinX α (τ₀ / 2) u v)) τ₀ :=
    ContinuousAt.comp_of_eq (g := fun t => fracHeatX α t (fracBilinX α (τ₀ / 2) u v))
      (f := fun τ => τ - τ₀ / 2) hc (continuous_sub_right (τ₀ / 2)).continuousAt rfl
  have heq : (fun τ => fracHeatX α (τ - τ₀ / 2) (fracBilinX α (τ₀ / 2) u v)) =ᶠ[nhds τ₀]
      (fun τ => fracBilinX α τ u v) := by
    filter_upwards [Ioi_mem_nhds (show τ₀ / 2 < τ₀ by linarith)] with τ hτ'
    have hlt : τ₀ / 2 < τ := hτ'
    have hd : 0 ≤ τ - τ₀ / 2 := by linarith
    have e : τ - τ₀ / 2 + τ₀ / 2 = τ := by ring
    exact (fracBilinShift α h1 h5 _ _ hd hs u v).trans (congrArg (fun r => fracBilinX α r u v) e)
  exact (hcont.congr heq).continuousWithinAt

end Breakdown.Freq
