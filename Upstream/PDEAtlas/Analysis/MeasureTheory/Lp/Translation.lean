/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Translation is continuous in `Lᵖ(G; E)`

## Motivation

The product rule for two weak solutions of an evolution equation compares one of them at time
`t` with the other at time `t + ρ`. What makes the error small is that a function in
`Lᵖ(ℝ; E)`, `p < ∞`, moves little in `Lᵖ` under a small translation. In the uniqueness theorem
of Prodi and Serrin (the condition (1.3) of Hou, Wang and Yang, arXiv:2509.25116v3) the space is
`L²_t H¹_x` for the weak solution and `Lˢ_t L^q_x` for the strong one. Does this hold for
functions, with the `eLpNorm` of the difference, and on which groups?

## The idea

Mathlib proves that a group acts continuously on `Lᵖ` by translation of the argument
(`Lp.instContinuousVAddDomAddAct`). We read this at the point `0` and write the norm of the
difference as an `eLpNorm`. A weight `m ∈ L^{p'}` is then paired with the difference by
Hölder's inequality. Nothing in the argument is special to the real line: it needs a
commutative topological group `G` with its Borel sets and a measure that is locally finite,
inner regular for compact sets on sets of finite measure, and invariant under translation.

## Main results

* `MeasureTheory.tendsto_eLpNorm_comp_add_sub` (**all** such groups `G` and measures `μ`, all
  `1 ≤ p < ∞`, all normed groups `E`, all `f ∈ Lᵖ(G; E)`): `‖f(· + ρ) - f‖_p → 0` as `ρ → 0`.
* `MeasureTheory.tendsto_lintegral_mul_enorm_comp_add_sub` (**all** such `G` and `μ`, all
  conjugate exponents `1 < p, p' < ∞`, all sets `s`, all weights with `∫_s m^{p'} < ∞`): the
  integrals `∫_s m(t) ‖f(t + ρ) - f(t)‖ dμ(t)` tend to `0` as `ρ → 0`.

## Relations

Uses Mathlib's `Lp.instContinuousVAddDomAddAct`, `DomAddAct.mk_vadd_toLp` and
`ENNReal.lintegral_mul_le_Lp_mul_Lq`. PDEAtlas's `continuous_translateL2` reads the same instance
for classes in `L²` of a normed space with its Lebesgue measure; PDEAtlas's
`continuous_translateLp` is for scalar classes on `ℝⁿ` and calls Mathlib's
`Continuous.compMeasurePreservingLp`. The statements here are for functions and their `eLpNorm`.
Used on the real line with Lebesgue measure by
`PDE.Analysis.Evolution.WeakStrong.exists_delta_strong` and `exists_delta_weak`, in the abstract
weak-strong uniqueness theorem.

## What stays open

Groups that are not commutative, where left and right translation differ, are not covered.
The two statements of PDEAtlas named above are not derived from these in Lean.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MeasureTheory

set_option linter.missingDocs true

variable {G E : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] {μ : Measure G}
  [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [μ.IsAddLeftInvariant]

/-- **Translation is continuous in `Lᵖ(G; E)`.** Let `G` be a commutative topological group
with its Borel sets and a measure `μ` that is locally finite, inner regular for compact sets on
sets of finite measure, and invariant under translation (the real line with Lebesgue measure,
for one). For `1 ≤ p < ∞` and `f ∈ Lᵖ(G; E)`, `‖f(· + ρ) - f‖_p → 0` as `ρ → 0`.

Why it matters: it is the continuity in mean that the two-time product rule needs. Proof:
Mathlib's continuity of the translation action on `Lᵖ`, written with `eLpNorm`. -/
theorem tendsto_eLpNorm_comp_add_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {f : G → E}
    (hf : MemLp f p μ) :
    Tendsto (fun ρ : G ↦ eLpNorm (fun t ↦ f (t + ρ) - f t) p μ) (𝓝 0) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have : Fact (p ≠ ∞) := ⟨hp⟩
  set F : Lp E p μ := hf.toLp f with hF
  -- the orbit of `F` under translation is continuous
  have hcont : Continuous fun ρ : G ↦ DomAddAct.mk ρ +ᵥ F :=
    Continuous.vadd DomAddAct.continuous_mk continuous_const
  have h0 : DomAddAct.mk (0 : G) +ᵥ F = F := by
    rw [hF, DomAddAct.mk_vadd_toLp]
    simp only [zero_vadd]
  have hlim : Tendsto (fun ρ : G ↦ ‖(DomAddAct.mk ρ +ᵥ F) - F‖ₑ) (𝓝 0) (𝓝 0) := by
    have h := ((hcont.tendsto 0).sub_const F).eNorm
    rwa [h0, sub_self, eNorm_zero] at h
  refine hlim.congr fun ρ ↦ ?_
  have hρ : MemLp (fun t ↦ f (ρ +ᵥ t)) p μ :=
    hf.comp_measurePreserving (measurePreserving_vadd ρ μ)
  rw [hF, DomAddAct.mk_vadd_toLp, ← MemLp.toLp_sub hρ hf, Lp.eNorm_toLp]
  refine eLpNorm_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.sub_apply, vadd_eq_add, add_comm ρ t]

/-- **A weight in `L^{p'}` against a translation difference in `Lᵖ`.** Let `G` and `μ` be as
in `tendsto_eLpNorm_comp_add_sub`. Let `p` and `p'` be conjugate exponents, `f ∈ Lᵖ(G; E)`, and
`m ≥ 0` measurable on a set `s` with `∫_s m^{p'}` finite. Then

`∫_s m(t) ‖f(t + ρ) - f(t)‖ dμ(t) → 0` as `ρ → 0`.

Proof: Hölder's inequality and `tendsto_eLpNorm_comp_add_sub`. -/
theorem tendsto_lintegral_mul_enorm_comp_add_sub {p p' : ℝ} (hpp : p.HolderConjugate p')
    {f : G → E} (hf : MemLp f (ENNReal.ofReal p) μ) {s : Set G} {m : G → ℝ≥0∞}
    (hm : AEMeasurable m (μ.restrict s)) (hmp : ∫⁻ t in s, m t ^ p' ∂μ ≠ ∞) :
    Tendsto (fun ρ : G ↦ ∫⁻ t in s, m t * ‖f (t + ρ) - f t‖ₑ ∂μ) (𝓝 0) (𝓝 0) := by
  have hp0 : 0 < p := hpp.pos
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hpp.lt.le
  have hlim := tendsto_eLpNorm_comp_add_sub hp1 ENNReal.ofReal_ne_top hf
  -- the bound by Hölder's inequality
  have hbound : ∀ ρ : G, ∫⁻ t in s, m t * ‖f (t + ρ) - f t‖ₑ ∂μ ≤
      (∫⁻ t in s, m t ^ p' ∂μ) ^ (1 / p') *
        eLpNorm (fun t ↦ f (t + ρ) - f t) (ENNReal.ofReal p) μ := fun ρ ↦ by
    have hfρ : AEStronglyMeasurable (fun t ↦ f (t + ρ)) μ :=
      hf.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_right μ ρ)
    have hdm : AEStronglyMeasurable (fun t ↦ f (t + ρ) - f t) μ :=
      hfρ.sub hf.aestronglyMeasurable
    have hd : AEMeasurable (fun t ↦ ‖f (t + ρ) - f t‖ₑ) (μ.restrict s) :=
      hdm.eNorm.restrict
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict s) hpp.symm hm hd
    refine hH.trans (mul_le_mul_right ?_ _)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hdm, ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl)
      (by positivity)
  have hzero : Tendsto (fun ρ : G ↦ (∫⁻ t in s, m t ^ p' ∂μ) ^ (1 / p') *
      eLpNorm (fun t ↦ f (t + ρ) - f t) (ENNReal.ofReal p) μ) (𝓝 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := (∫⁻ t in s, m t ^ p' ∂μ) ^ (1 / p')) hlim
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by have := hpp.symm.pos; positivity) hmp))
    rwa [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun ρ ↦ zero_le) hbound

end MeasureTheory
