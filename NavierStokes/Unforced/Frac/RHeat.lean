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
# The fractional heat flow on `Freq.X` is a symmetric contraction semigroup

## Motivation

The linear part of the fractional equations is `∂ₜu = -(-Δ)^α u`. In `Freq.X` its flow is the
multiplier `e^{-t(2π|ξ|)^{2α}}`. This module proves the properties that the framework asks of
the flow. It serves the realization of the fractional equations, in the analogue with
fractional dissipation (question `unforced`).

## The idea

The factor `fracHeatFactor α t ξ = e^{-max(t, 0)(2π|ξ|)^{2α}}` is positive, at most one, even
in `ξ`, continuous in `t` and multiplicative: the factor at `s + t` is the product of the
factors at `s` and `t` for `s, t ≥ 0`. The operator `fracHeatL2 α t` on `L²` multiplies by
this factor almost everywhere. A real even multiplier keeps conjugate symmetry and
orthogonality to `ξ`, so the operator maps the subspace `X` to itself. The semigroup law,
the bound of the norm and the symmetry follow from the factor. Strong continuity in `t`
follows by dominated convergence.

## Main results

* **all** `Breakdown.Freq.fracHeatSemigroup`: `FracHeatSemigroup α` for every real `α`:
  `fracHeatX α 0` is the identity; `fracHeatX α (s + t)` is the composition for `s, t ≥ 0`;
  `‖fracHeatX α t‖ ≤ 1` for `t ≥ 0`; `t ↦ fracHeatX α t x` is continuous on `[0, ∞)`; the
  operator is symmetric; and `fracHeatX α t x` is `fracHeatL2 α t x` in `L²`.
* **general lemma** `Breakdown.FracInternal.RHeat.op_ae`: for every `f` in `L²`, almost everywhere
  `fracHeatL2 α t f (ξ) = fracHeatFactor α t ξ • f(ξ)`.
* **general lemma** `Breakdown.Freq.factor_pos` (in `NavierStokes.Unforced.Frac.StRealize`),
  `Breakdown.Freq.factor_le_one` (in `NavierStokes.Unforced.Frac.StRealize`),
  `Breakdown.FracInternal.RHeat.factor_add`, `Breakdown.Freq.heatF_neg` (in
  `NavierStokes.Unforced.Frac.StRealize`): the heat factor is positive, at most one, multiplicative
  in the time for nonnegative times, and even in `ξ`.
* **general lemma** `Breakdown.FracInternal.RHeat.op_mem`: `fracHeatL2 α t` maps `Sig` to itself.
* **general lemma** `Breakdown.FracInternal.RHeat.opX_coe`: `fracHeatX α t x` is `fracHeatL2 α t x`.
* **general lemma** `Breakdown.FracInternal.RHeat.op_comm`: the heat operator commutes with a field
  operator `fieldOp A G` when `A` keeps the heat factor and is quasi measure preserving.
* **general lemma** `Breakdown.FracInternal.RHeat.op_continuous`: `t ↦ fracHeatL2 α t f` is
  continuous.

The other 4 public declarations are the measurability of the factor, its continuity in the
time, the realization of the operator, and the fact that `ξ ↦ -ξ` is quasi measure
preserving.

## Relations

`Breakdown.Freq.FracHeatSemigroup` is defined in `NavierStokes.Unforced.Frac.StRealize`; the
module uses `NavierStokes.Unforced.FreqTr.FieldOp`. The end theorem is used in 9 other
modules, among them `NavierStokes.Unforced.Frac.RExports`,
`NavierStokes.Unforced.Frac.RegPowerHeatSolenoidal` and
`NavierStokes.Unforced.FracCert.MildAnnihilator`.

## What stays open

Nothing: the statement is proved for every real `α`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracInternal.RHeat

open Breakdown.Freq

theorem measurable_factor (α t : ℝ) : Measurable (fracHeatFactor α t) := by
  unfold fracHeatFactor
  fun_prop

theorem continuous_factor_time (α : ℝ) (ξ : Space) :
    Continuous (fun t => fracHeatFactor α t ξ) := by
  unfold fracHeatFactor
  fun_prop

theorem factor_add (α s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (ξ : Space) :
    fracHeatFactor α (s + t) ξ = fracHeatFactor α s ξ * fracHeatFactor α t ξ := by
  unfold fracHeatFactor
  rw [max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht), ← Real.exp_add]
  congr 1
  ring

theorem realized (α t : ℝ) :
    IsRealizedBy (fracHeatL2 α t) id
      (fun ξ => fracHeatFactor α t ξ • ContinuousLinearMap.id ℝ Coef) := by
  have hm : AEStronglyMeasurable
      (fun ξ : Space => fracHeatFactor α t ξ • ContinuousLinearMap.id ℝ Coef) volume :=
    ((measurable_factor α t).smul_const _).aestronglyMeasurable
  have hb : ∀ ξ, ‖fracHeatFactor α t ξ • ContinuousLinearMap.id ℝ Coef‖ ≤ 1 := by
    intro ξ
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (Freq.factor_pos α t ξ)]
    calc fracHeatFactor α t ξ * ‖ContinuousLinearMap.id ℝ Coef‖ ≤ 1 * 1 :=
          mul_le_mul (Freq.factor_le_one α t ξ) ContinuousLinearMap.norm_id_le (norm_nonneg _)
            zero_le_one
      _ = 1 := one_mul 1
  have h := fieldOpRealized (ContinuousLinearEquiv.refl ℝ Space) _ 1 hm hb
  rw [ContinuousLinearEquiv.coe_refl'] at h
  exact h

theorem op_ae (α t : ℝ) (f : L2C) :
    ∀ᵐ ξ ∂volume, (fracHeatL2 α t f : Space → Coef) ξ =
      fracHeatFactor α t ξ • (f : Space → Coef) ξ := by
  filter_upwards [realized α t f] with ξ hξ
  rw [hξ]
  rfl

theorem op_comm (α t : ℝ) (A : Space → Space)
    (G : Space → Coef →L[ℝ] Coef) (hA : QuasiMeasurePreserving A volume volume)
    (hc : ∀ ξ, fracHeatFactor α t (A ξ) = fracHeatFactor α t ξ) (f : L2C) :
    fieldOp A G (fracHeatL2 α t f) = fracHeatL2 α t (fieldOp A G f) := by
  by_cases h : ∃ T, IsRealizedBy T A G
  · have hT : IsRealizedBy (fieldOp A G) A G := by
      unfold fieldOp
      rw [dite_eq_left h]
      exact h.choose_spec
    apply Lp.ext
    have e4 : ∀ᵐ ξ ∂volume, (fracHeatL2 α t f : Space → Coef) (A ξ) =
        fracHeatFactor α t (A ξ) • (f : Space → Coef) (A ξ) := hA.ae (op_ae α t f)
    filter_upwards [hT (fracHeatL2 α t f), op_ae α t (fieldOp A G f), hT f, e4]
      with ξ ha hb hd he
    rw [ha, hb, hd, he, hc, map_smul]
  · have h0 : fieldOp A G = 0 := by
      unfold fieldOp
      rw [dite_eq_right h]
    simp [h0]

theorem op_mem (α t : ℝ) (x : L2C) (hx : x ∈ Sig) : fracHeatL2 α t x ∈ Sig := by
  simp only [Sig, Submodule.mem_inf, LinearMap.mem_ker] at hx ⊢
  obtain ⟨hr, hl⟩ := hx
  have hr' : reflConj x = x := by
    have := hr
    simp only [ContinuousLinearMap.coe_coe, sub_apply,
      ContinuousLinearMap.id_apply] at this
    exact sub_eq_zero.1 this
  have hl' : fieldOp id longitudinal x = 0 := by simpa using hl
  have hcr : reflConj (fracHeatL2 α t x) = fracHeatL2 α t (reflConj x) :=
    op_comm α t (fun ξ => -ξ) (fun _ => conjVec) (MeasureTheory.quasiMeasurePreserving_neg_of_right_invariant MeasureTheory.volume) (fun ξ => Freq.heatF_neg α t ξ) x
  have hcl : fieldOp id longitudinal (fracHeatL2 α t x) =
      fracHeatL2 α t (fieldOp id longitudinal x) :=
    op_comm α t id longitudinal (QuasiMeasurePreserving.id volume) (fun ξ => rfl) x
  refine ⟨?_, ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, sub_apply,
      ContinuousLinearMap.id_apply]
    rw [hcr, hr', sub_self]
  · simp only [ContinuousLinearMap.coe_coe]
    rw [hcl, hl', map_zero]

theorem opX_coe (α t : ℝ) (x : X) : (fracHeatX α t x : L2C) = fracHeatL2 α t x := by
  unfold fracHeatX restrictX
  rw [dite_eq_left (fun y hy => op_mem α t y hy)]
  rfl

theorem op_continuous (α : ℝ) (f : L2C) : Continuous (fun t => fracHeatL2 α t f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set Φ : ℝ → Space → ℝ := fun t ξ =>
    (fracHeatFactor α t ξ - fracHeatFactor α t₀ ξ) ^ 2 * ‖(f : Space → Coef) ξ‖ ^ 2 with hΦ
  have heq : ∀ t, ‖fracHeatL2 α t f - fracHeatL2 α t₀ f‖ ^ 2 = ∫ ξ, Φ t ξ := by
    intro t
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (fracHeatL2 α t f) (fracHeatL2 α t₀ f), op_ae α t f,
      op_ae α t₀ f] with ξ hs ha hb
    rw [hs, Pi.sub_apply, ha, hb, ← sub_smul, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
  have hint : Integrable (fun ξ => ‖(f : Space → Coef) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hlim : Filter.Tendsto (fun t => ∫ ξ, Φ t ξ) (nhds t₀) (nhds (∫ ξ, Φ t₀ ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => ‖(f : Space → Coef) ξ‖ ^ 2) ?_ ?_ hint ?_
    · refine Filter.Eventually.of_forall fun t => ?_
      exact (((measurable_factor α t).sub (measurable_factor α t₀)).pow_const
        2).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).norm.pow 2)
    · refine Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun ξ => ?_
      have ha := Freq.factor_pos α t ξ
      have hb := Freq.factor_pos α t₀ ξ
      have ha' := Freq.factor_le_one α t ξ
      have hb' := Freq.factor_le_one α t₀ ξ
      have hsq : (fracHeatFactor α t ξ - fracHeatFactor α t₀ ξ) ^ 2 ≤ 1 := by nlinarith
      rw [hΦ, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) hsq
    · refine Filter.Eventually.of_forall fun ξ => ?_
      have hc : Continuous (fun t => Φ t ξ) := by
        rw [hΦ]
        exact ((((continuous_factor_time α ξ).sub continuous_const).pow 2).mul continuous_const)
      exact hc.tendsto t₀
  have h0 : ∫ ξ, Φ t₀ ξ = 0 := by simp [hΦ]
  rw [h0] at hlim
  have hsq : Filter.Tendsto (fun t => ‖fracHeatL2 α t f - fracHeatL2 α t₀ f‖ ^ 2)
      (nhds t₀) (nhds 0) := by
    simpa only [heq] using hlim
  have := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

end Breakdown.FracInternal.RHeat

namespace Breakdown.Freq

open Breakdown.FracInternal.RHeat in
theorem fracHeatSemigroup (α : ℝ) : FracHeatSemigroup α := by
  refine ⟨?_, ?_, ?_, ?_, ?_, opX_coe α⟩
  · refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    rw [opX_coe α]
    apply Lp.ext
    filter_upwards [op_ae α 0 x] with ξ h
    rw [h]
    simp [fracHeatFactor]
  · intro s t hs ht
    refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    rw [opX_coe α, ContinuousLinearMap.comp_apply, opX_coe α, opX_coe α]
    apply Lp.ext
    filter_upwards [op_ae α (s + t) x, op_ae α s (fracHeatL2 α t x), op_ae α t x]
      with ξ ha hb hc
    rw [ha, hb, hc, smul_smul, factor_add α s t hs ht]
  · intro t _
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    change ‖(fracHeatX α t x : L2C)‖ ≤ ‖(x : L2C)‖
    rw [opX_coe α]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [op_ae α t x] with ξ h
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (factor_pos α t ξ)]
    exact mul_le_of_le_one_left (norm_nonneg _) (factor_le_one α t ξ)
  · intro x
    apply Continuous.continuousOn
    apply continuous_induced_rng.2
    have h : (fun t => ((fracHeatX α t x : X) : L2C)) = fun t => fracHeatL2 α t x := by
      funext t
      exact opX_coe α t x
    rw [Function.comp_def, h]
    exact op_continuous α x
  · intro t x y
    change inner ℝ (fracHeatX α t x : L2C) (y : L2C) = inner ℝ (x : L2C) (fracHeatX α t y : L2C)
    rw [opX_coe α, opX_coe α, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [op_ae α t x, op_ae α t y] with ξ hx hy
    rw [hx, hy, real_inner_smul_left, real_inner_smul_right]

end Breakdown.Freq
