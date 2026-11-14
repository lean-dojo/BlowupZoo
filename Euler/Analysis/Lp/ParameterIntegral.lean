/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

import PDE.Analysis.MeasureTheory.LpNorm
import Euler.Analysis.Transport.Flow.EscapeBound
import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Integrals of L²-bounded parameter families

A jointly measurable family `f(s, x)` with `‖f(s, ·)‖_{L²} ≤ C` for almost every `s ∈ [0, T]` has
time integral `∫₀ᵀ f(s, ·) ds` in L² with norm at most `T C`. The proof works with the raw
representatives and does not assume that the family is already a Bochner path in L².

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace Euler.LpParameterIntegral

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The integral of `‖f‖²` is the squared L² norm. -/
theorem integral_norm_sq_eq (μ : Measure α) (f : α → E) (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
  have he := Lp.norm_sq_eq_integral_norm_sq (hf.toLp f)
  rw [Lp.norm_toLp] at he
  apply Eq.trans _ he.symm
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- The integral of a raw family with uniform L² bound C has L² bound
`measure(parameter space) * C`.  This applies to time integration on a
finite interval and to periodic parameter averaging. -/
private theorem integral_memLp_and_bound
    (ν : Measure α) [IsFiniteMeasure ν] (μ : Measure β) [SFinite μ]
    (f : α × β → E) (hf : AEStronglyMeasurable f (ν.prod μ))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ s ∂ν, MemLp (fun x ↦ f (s, x)) 2 μ ∧
      (eLpNorm (fun x ↦ f (s, x)) 2 μ).toReal ≤ C) :
    MemLp (fun x ↦ ∫ s, f (s, x) ∂ν) 2 μ ∧
      (eLpNorm (fun x ↦ ∫ s, f (s, x) ∂ν) 2 μ).toReal ≤ ν.real univ * C := by
  have hsq : AEStronglyMeasurable (fun p ↦ ‖f p‖ ^ 2) (ν.prod μ) := hf.norm.pow 2
  have houterBound : ∀ᵐ s ∂ν, (∫ x, ‖f (s, x)‖ ^ 2 ∂μ) ≤ C ^ 2 := by
    filter_upwards [hbound] with s hs
    rw [integral_norm_sq_eq μ _ hs.1]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hs.2 2
  have houter : Integrable (fun s ↦ ∫ x, ‖f (s, x)‖ ^ 2 ∂μ) ν := by
    apply (integrable_const (C ^ 2)).mono' hsq.integral_prod_right'
    filter_upwards [houterBound] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg (fun x ↦ sq_nonneg ‖f (s, x)‖))]
    exact hs
  have hprod : Integrable (fun p ↦ ‖f p‖ ^ 2) (ν.prod μ) := by
    apply (integrable_prod_iff hsq).2
    constructor
    · filter_upwards [hbound] with s hs
      exact (memLp_two_iff_integrable_sq_norm hs.1.aestronglyMeasurable).1 hs.1
    · simpa only [norm_pow, norm_norm] using houter
  have htime : ∀ᵐ x ∂μ, MemLp (fun s ↦ f (s, x)) 2 ν := by
    filter_upwards [hprod.prod_left_ae, hf.prodMk_right] with x hi hm
    exact (memLp_two_iff_integrable_sq_norm hm).2 hi
  have hg : AEStronglyMeasurable (fun x ↦ ∫ s, f (s, x) ∂ν) μ :=
    hf.prod_swap.integral_prod_right'
  have hdom : ∀ᵐ x ∂μ, ‖∫ s, f (s, x) ∂ν‖ ^ 2 ≤
      ν.real univ * (∫ s, ‖f (s, x)‖ ^ 2 ∂ν) := by
    filter_upwards [htime] with x hx
    exact Euler.ComparatorBridge.norm_integral_sq_le_action ν _ hx
  have hright : Integrable (fun x ↦ ν.real univ * (∫ s, ‖f (s, x)‖ ^ 2 ∂ν)) μ :=
    hprod.integral_prod_right.const_mul _
  have hg2 : Integrable (fun x ↦ ‖∫ s, f (s, x) ∂ν‖ ^ 2) μ := by
    apply hright.mono' (hg.norm.pow 2)
    filter_upwards [hdom] with x hx
    simpa only [Pi.pow_apply, norm_pow, norm_norm] using hx
  have hgLp : MemLp (fun x ↦ ∫ s, f (s, x) ∂ν) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hg).2 hg2
  refine ⟨hgLp, ?_⟩
  have hfinal : (eLpNorm (fun x ↦ ∫ s, f (s, x) ∂ν) 2 μ).toReal ^ 2 ≤
      (ν.real univ * C) ^ 2 := by
    calc
      _ = ∫ x, ‖∫ s, f (s, x) ∂ν‖ ^ 2 ∂μ := (integral_norm_sq_eq μ _ hgLp).symm
      _ ≤ ∫ x, ν.real univ * (∫ s, ‖f (s, x)‖ ^ 2 ∂ν) ∂μ := integral_mono_ae hg2 hright hdom
      _ = ν.real univ * (∫ s, ∫ x, ‖f (s, x)‖ ^ 2 ∂μ ∂ν) := by
        rw [integral_const_mul]
        exact congrArg (fun r ↦ ν.real univ * r) (integral_integral_swap hprod).symm
      _ ≤ ν.real univ * (∫ _ : α, C ^ 2 ∂ν) :=
        mul_le_mul_of_nonneg_left (integral_mono_ae houter (integrable_const _) houterBound)
          measureReal_nonneg
      _ = _ := by rw [integral_const]; simp only [smul_eq_mul]; ring
  exact (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg measureReal_nonneg hC)).mp hfinal

/-- The time integral of a uniformly L²-bounded family is in L², with norm at most `T C`. -/
theorem intervalIntegral_memLp_and_bound
    (T : ℝ) (hT : 0 ≤ T) (μ : Measure β) [SFinite μ]
    (f : ℝ × β → E)
    (hf : AEStronglyMeasurable f ((volume.restrict (Icc 0 T)).prod μ))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ s ∂volume.restrict (Icc 0 T), MemLp (fun x ↦ f (s, x)) 2 μ ∧
      (eLpNorm (fun x ↦ f (s, x)) 2 μ).toReal ≤ C) :
    MemLp (fun x ↦ ∫ s in 0..T, f (s, x)) 2 μ ∧
      (eLpNorm (fun x ↦ ∫ s in 0..T, f (s, x)) 2 μ).toReal ≤ T * C := by
  have he := integral_memLp_and_bound (volume.restrict (Icc 0 T)) μ f hf C hC hbound
  have hfun : (fun x ↦ ∫ s in 0..T, f (s, x)) =
      (fun x ↦ ∫ s in Icc 0 T, f (s, x)) := by
    funext x
    rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
  have hmass : (volume.restrict (Icc 0 T)).real univ = T := by cas
  rw [hmass] at he
  rw [hfun]
  exact he

end Euler.LpParameterIntegral
