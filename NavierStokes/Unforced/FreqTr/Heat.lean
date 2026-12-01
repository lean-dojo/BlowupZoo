/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
public import PDE.Analysis.Complex.Definitions

/-!
# The heat flow on symbols is a self-adjoint contraction semigroup

The heat flow multiplies a symbol by `h_t(ξ) = exp(-4π² t |ξ|²)`, and its rules on `X` come from
this multiplier: `h_0 = 1`, `h_{s+t} = h_s h_t`, `0 < h_t ≤ 1`, real and even. This is
`Breakdown.Freq.heatSemigroup`: if `FieldOpRealized` holds, then `heatX 0 = id`, the `heatX t` with
`t ≥ 0` form a semigroup of self-adjoint contractions, and `t ↦ heatX t x` is continuous on
`[0, ∞)`. `NavierStokes.Unforced.FreqTr.Realization` closes it as `Breakdown.Freq.heat_holds`, which
fills the fields `G_zero`, `G_add`, `G_norm` and `G_cont` of the framework.

## Motivation

The abstract setting asks for a strongly continuous semigroup of contractions `G(t)` (fields
`G_zero`, `G_add`, `G_norm`, `G_cont` of `Breakdown.MildFramework`). In the model it is the
heat flow, which multiplies a symbol by `exp(-4π² t |ξ|²)`. The module proves the semigroup
properties. It serves the realization of the equations on the Fourier side (step 1 of the
chain; question `unforced`). Every headline chain reaches it.

## The idea

All properties are properties of the multiplier `h_t(ξ) = exp(-4π² t |ξ|²)` for `t ≥ 0`:
`h_0 = 1`, `h_{s+t} = h_s h_t`, `0 < h_t ≤ 1`, and `h_t` is real and even in `ξ`. The first
three give the identity at `t = 0`, the semigroup law and the contraction. Real values give
self-adjointness. Evenness, together with the fact that a scalar multiplier commutes with the
projection along `ξ`, shows that the heat flow keeps the subspace `Sig`. Strong continuity in
`t` follows from dominated convergence, with the square of the symbol as the dominating
function.

## Main results

* **all** `Breakdown.Freq.heatSemigroup`: if `FieldOpRealized` holds, then `heatX 0 = id`,
  `heatX (s + t) = heatX s ∘ heatX t` for `s, t ≥ 0`, `‖heatX t‖ ≤ 1` for `t ≥ 0`,
  `t ↦ heatX t x` is continuous on `[0, ∞)`, `heatX t` is self-adjoint, and `heatX t` is the
  restriction of `heatL2 t` to `X` (`HeatSemigroup`).
* **all** `Breakdown.Freq.Internal.Heat.heat_ae`: almost everywhere, `heatL2 t f` is the
  product of `f` with `heatFactor t`.
* **all** `Breakdown.Freq.Internal.Heat.heat_mem`: `heatL2 t` maps `Sig` into `Sig`.
* **all** `Breakdown.Freq.Internal.Heat.heatX_coe`: `heatX t x`, seen in `L²`, is `heatL2 t x`.
* **all** `Breakdown.Freq.Internal.Heat.heatL2_continuous`: `t ↦ heatL2 t f` is continuous for
  every `f` in `L²`.
* **all** `Breakdown.Freq.Internal.Heat.heat_comm`: `heatL2 t` commutes with `fieldOp A G` when
  `A` keeps null sets and leaves `heatFactor t` unchanged.
* **general lemma** `Breakdown.Freq.Internal.Heat.heatFactor_add`:
  `heatFactor (s + t) ξ = heatFactor s ξ · heatFactor t ξ` for `s, t ≥ 0`.

There are 6 further lemmas on the multiplier.

## Relations

The hypothesis `Breakdown.Freq.FieldOpRealized` is proved in
`NavierStokes.Unforced.FreqTr.FieldOp`. `NavierStokes.Unforced.FreqTr.Realization` closes the
theorem as `Breakdown.Freq.heat_holds`; it enters the framework and most later statements.
`NavierStokes.Unforced.Cert.DenseEnergyCurveBand`, `NavierStokes.Unforced.CertTorus.DerivHeat`,
`NavierStokes.Unforced.CertTorus.HeatConvTest` and `NavierStokes.Unforced.Torus.CompareHeatDivFree`
reuse the lemmas.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.FieldOp` proves the hypothesis. The
definition of `heatFactor` uses `max t 0`, so for `t < 0` the operator is the identity; the
statements are for `t ≥ 0`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.Heat

theorem continuous_heatFactor_time (ξ : Space) : Continuous (fun t => heatFactor t ξ) := by
  unfold heatFactor
  fun_prop

/-- `heatFactor (s + t) ξ = heatFactor s ξ · heatFactor t ξ` for `s, t ≥ 0`. -/
theorem heatFactor_add (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (ξ : Space) :
    heatFactor (s + t) ξ = heatFactor s ξ * heatFactor t ξ := by
  unfold heatFactor
  rw [max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht), ← Real.exp_add]
  congr 1
  ring

theorem heat_realized (h1 : FieldOpRealized) (t : ℝ) :
    IsRealizedBy (heatL2 t) id (fun ξ => heatFactor t ξ • ContinuousLinearMap.id ℝ Coef) := by
  have hm : AEStronglyMeasurable
      (fun ξ : Space => heatFactor t ξ • ContinuousLinearMap.id ℝ Coef) volume :=
    ((continuous_heatFactor t).smul continuous_const).aestronglyMeasurable
  have hb : ∀ ξ, ‖heatFactor t ξ • ContinuousLinearMap.id ℝ Coef‖ ≤ 1 := by
    intro ξ
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (heatFactor_pos t ξ)]
    calc heatFactor t ξ * ‖ContinuousLinearMap.id ℝ Coef‖ ≤ 1 * 1 :=
          mul_le_mul (heatFactor_le_one t ξ) ContinuousLinearMap.norm_id_le (norm_nonneg _)
            zero_le_one
      _ = 1 := one_mul 1
  have h := h1 (ContinuousLinearEquiv.refl ℝ Space) _ 1 hm hb
  rw [ContinuousLinearEquiv.coe_refl'] at h
  exact h

/-- If `FieldOpRealized` holds, then almost everywhere `heatL2 t f` is the product of `f` with
`heatFactor t`, for every `t` and every `f` in `L²`. -/
theorem heat_ae (h1 : FieldOpRealized) (t : ℝ) (f : L2C) :
    ∀ᵐ ξ ∂volume, (heatL2 t f : Space → Coef) ξ = heatFactor t ξ • (f : Space → Coef) ξ := by
  filter_upwards [heat_realized h1 t f] with ξ hξ
  rw [hξ]
  rfl

/-- If `FieldOpRealized` holds, `heatL2 t` commutes with `fieldOp A G` when `A` keeps null sets and
leaves `heatFactor t` unchanged. -/
theorem heat_comm (h1 : FieldOpRealized) (t : ℝ) (A : Space → Space)
    (G : Space → Coef →L[ℝ] Coef) (hA : QuasiMeasurePreserving A volume volume)
    (hc : ∀ ξ, heatFactor t (A ξ) = heatFactor t ξ) (f : L2C) :
    fieldOp A G (heatL2 t f) = heatL2 t (fieldOp A G f) := by
  by_cases h : ∃ T, IsRealizedBy T A G
  · have hT : IsRealizedBy (fieldOp A G) A G := by
      unfold fieldOp
      rw [dite_eq_left h]
      exact h.choose_spec
    apply Lp.ext
    have e4 : ∀ᵐ ξ ∂volume, (heatL2 t f : Space → Coef) (A ξ) =
        heatFactor t (A ξ) • (f : Space → Coef) (A ξ) := hA.ae (heat_ae h1 t f)
    filter_upwards [hT (heatL2 t f), heat_ae h1 t (fieldOp A G f), hT f, e4] with ξ ha hb hd he
    rw [ha, hb, hd, he, hc, map_smul]
  · have h0 : fieldOp A G = 0 := by
      unfold fieldOp
      rw [dite_eq_right h]
    simp [h0]

/-- If `FieldOpRealized` holds, `heatL2 t` maps `Sig` into `Sig`. -/
theorem heat_mem (h1 : FieldOpRealized) (t : ℝ) (x : L2C) (hx : x ∈ Sig) : heatL2 t x ∈ Sig := by
  simp only [Sig, Submodule.mem_inf, LinearMap.mem_ker] at hx ⊢
  obtain ⟨hr, hl⟩ := hx
  have hr' : reflConj x = x := by
    have := hr
    simp only [ContinuousLinearMap.coe_coe, sub_apply,
      ContinuousLinearMap.id_apply] at this
    exact sub_eq_zero.1 this
  have hl' : fieldOp id longitudinal x = 0 := by simpa using hl
  have hcr : reflConj (heatL2 t x) = heatL2 t (reflConj x) :=
    heat_comm h1 t (fun ξ => -ξ) (fun _ => conjVec) (MeasureTheory.quasiMeasurePreserving_neg_of_right_invariant MeasureTheory.volume)
      (fun ξ => by simp [heatFactor]) x
  have hcl : fieldOp id longitudinal (heatL2 t x) = heatL2 t (fieldOp id longitudinal x) :=
    heat_comm h1 t id longitudinal (QuasiMeasurePreserving.id volume) (fun ξ => rfl) x
  refine ⟨?_, ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, sub_apply,
      ContinuousLinearMap.id_apply]
    rw [hcr, hr', sub_self]
  · simp only [ContinuousLinearMap.coe_coe]
    rw [hcl, hl', map_zero]

/-- If `FieldOpRealized` holds, `heatX t x`, seen in `L²`, is `heatL2 t x`. -/
theorem heatX_coe (h1 : FieldOpRealized) (t : ℝ) (x : X) : (heatX t x : L2C) = heatL2 t x := by
  unfold heatX restrictX
  rw [dite_eq_left (fun y hy => heat_mem h1 t y hy)]
  rfl

/-- If `FieldOpRealized` holds, `t ↦ heatL2 t f` is continuous for every `f` in `L²`. -/
theorem heatL2_continuous (h1 : FieldOpRealized) (f : L2C) : Continuous (fun t => heatL2 t f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set Φ : ℝ → Space → ℝ := fun t ξ =>
    (heatFactor t ξ - heatFactor t₀ ξ) ^ 2 * ‖(f : Space → Coef) ξ‖ ^ 2 with hΦ
  have heq : ∀ t, ‖heatL2 t f - heatL2 t₀ f‖ ^ 2 = ∫ ξ, Φ t ξ := by
    intro t
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (heatL2 t f) (heatL2 t₀ f), heat_ae h1 t f, heat_ae h1 t₀ f]
      with ξ hs ha hb
    rw [hs, Pi.sub_apply, ha, hb, ← sub_smul, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
  have hint : Integrable (fun ξ => ‖(f : Space → Coef) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hlim : Filter.Tendsto (fun t => ∫ ξ, Φ t ξ) (nhds t₀) (nhds (∫ ξ, Φ t₀ ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => ‖(f : Space → Coef) ξ‖ ^ 2) ?_ ?_ hint ?_
    · refine Filter.Eventually.of_forall fun t => ?_
      exact (((continuous_heatFactor t).sub (continuous_heatFactor t₀)).pow 2).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable f).norm.pow 2)
    · refine Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun ξ => ?_
      have ha := heatFactor_pos t ξ
      have hb := heatFactor_pos t₀ ξ
      have ha' := heatFactor_le_one t ξ
      have hb' := heatFactor_le_one t₀ ξ
      have hsq : (heatFactor t ξ - heatFactor t₀ ξ) ^ 2 ≤ 1 := by nlinarith
      rw [hΦ, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) hsq
    · refine Filter.Eventually.of_forall fun ξ => ?_
      have hc : Continuous (fun t => Φ t ξ) := by
        rw [hΦ]
        exact ((((continuous_heatFactor_time ξ).sub continuous_const).pow 2).mul continuous_const)
      exact hc.tendsto t₀
  have h0 : ∫ ξ, Φ t₀ ξ = 0 := by simp [hΦ]
  rw [h0] at hlim
  have hsq : Filter.Tendsto (fun t => ‖heatL2 t f - heatL2 t₀ f‖ ^ 2) (nhds t₀) (nhds 0) := by
    simpa only [heq] using hlim
  have := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

end Internal.Heat

open Internal.Heat in
/-- If `FieldOpRealized` holds, then `HeatSemigroup` holds: `heatX` is a contraction semigroup of
self-adjoint operators on `X`. Precisely, `heatX 0 = id`, `heatX (s + t) = heatX s ∘ heatX t` for
`s, t ≥ 0`, `‖heatX t‖ ≤ 1` for `t ≥ 0`, `t ↦ heatX t x` is continuous on `[0, ∞)`, `heatX t` is
self-adjoint, and `heatX t` is the restriction of `heatL2 t` to `X`. -/
theorem heatSemigroup (h1 : FieldOpRealized) :
    HeatSemigroup := by
  refine ⟨?_, ?_, ?_, ?_, ?_, heatX_coe h1⟩
  · refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    rw [heatX_coe h1]
    apply Lp.ext
    filter_upwards [heat_ae h1 0 x] with ξ h
    rw [h]
    simp [heatFactor]
  · intro s t hs ht
    refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    rw [heatX_coe h1, ContinuousLinearMap.comp_apply, heatX_coe h1, heatX_coe h1]
    apply Lp.ext
    filter_upwards [heat_ae h1 (s + t) x, heat_ae h1 s (heatL2 t x), heat_ae h1 t x]
      with ξ ha hb hc
    rw [ha, hb, hc, smul_smul, heatFactor_add s t hs ht]
  · intro t _
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    change ‖(heatX t x : L2C)‖ ≤ ‖(x : L2C)‖
    rw [heatX_coe h1]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [heat_ae h1 t x] with ξ h
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (heatFactor_pos t ξ)]
    exact mul_le_of_le_one_left (norm_nonneg _) (heatFactor_le_one t ξ)
  · intro x
    apply Continuous.continuousOn
    apply continuous_induced_rng.2
    have h : (fun t => ((heatX t x : X) : L2C)) = fun t => heatL2 t x := by
      funext t
      exact heatX_coe h1 t x
    rw [Function.comp_def, h]
    exact heatL2_continuous h1 x
  · intro t x y
    change inner ℝ (heatX t x : L2C) (y : L2C) = inner ℝ (x : L2C) (heatX t y : L2C)
    rw [heatX_coe h1, heatX_coe h1, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [heat_ae h1 t x, heat_ae h1 t y] with ξ hx hy
    rw [hx, hy, real_inner_smul_left, real_inner_smul_right]

end Breakdown.Freq
