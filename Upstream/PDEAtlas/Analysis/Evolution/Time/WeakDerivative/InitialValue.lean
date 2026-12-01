/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# A weak equation in time with an initial value, integrated

## Motivation

Definition 1 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 2) tests a Leray–Hopf solution
against fields that need not vanish at `t = 0`, and puts the datum on the right side. For a
field `θ(t) ψ(x)` this is a scalar statement about `f(t) = ⟨u(t), ψ⟩`:

`-∫₀ᵀ θ' f + ∫₀ᵀ θ γ = θ(0) c` for every smooth `θ` with compact support in `(-∞, T)`.

What does it say about `f` itself?

## The idea

It says `f' = -γ` on `(0, T)` and `f(0) = c`, both in one identity. Put
`F(t) = f(t) + ∫₀ᵗ γ - c`. For a test function `η` with compact support in `(0, T)` take
`θ(t) = ∫₀ᵗ η - ∫₀ᵀ η`, cut off smoothly on the left of `0`. Then `θ' = η` on `(0, T)`,
`θ(0) = -∫ η`, and one integration by parts turns the identity into `∫ η F = 0`. So `F = 0`
almost everywhere.

## Main results

* `ae_eq_sub_intervalIntegral_of_forall_test` (**all** `T`, all `f` and `γ` integrable on
  `(0, T)`, all `c`): the identity above for every `θ` gives `f(t) = c - ∫₀ᵗ γ` for almost
  every `t ∈ (0, T)`.

## Relations

Uses Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` and
`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`. The tests that vanish at
`0` say that `f` has the weak derivative `-γ` on `(0, T)`. For that half PDEAtlas has
`HasWeakTimeDerivativeOn.exists_continuous_representative_Icc`, for functions with values in a
Banach space: a continuous representative `v` with `v(t) - v(s) = ∫ₛᵗ g`. What is new here is
the initial value: the tests with `θ(0) ≠ 0` give `v(0) = c`.
`PDE.Analysis.Evolution.WeakStrong.IsWeakSolution.ae_inner_eq_of_mem` uses this lemma.

## What stays open

The lemma is scalar, and it is proved directly: it is not derived in Lean from PDEAtlas's theorem
for the weak derivative. The initial value of a function with values in a Banach space is not
stated.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace PDE.Analysis.Evolution

set_option linter.missingDocs true

/-- A smooth function `η` with compact support in `(0, T)` is the derivative on `(0, ∞)` of a
smooth function `θ` with compact support in `(-∞, T)`, and `θ(0) = -∫₀ᵀ η`. On `(0, ∞)` the
function `θ` is `t ↦ ∫₀ᵗ η - ∫₀ᵀ η`. This is the test function that turns the weak equation
with an initial value into `∫ η F = 0`. -/
theorem exists_test_deriv_eq {η : ℝ → ℝ} {T : ℝ} (hη : ContDiff ℝ ∞ η)
    (hcs : HasCompactSupport η) (hsupp : tsupport η ⊆ Ioo 0 T) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Iio T ∧
      (∀ t ∈ Ioi (0 : ℝ), θ t = (∫ s in (0 : ℝ)..t, η s) - ∫ s in (0 : ℝ)..T, η s) ∧
      (∀ t ∈ Ioi (0 : ℝ), deriv θ t = η t) ∧ θ 0 = -∫ s in (0 : ℝ)..T, η s := by
  rcases (tsupport η).eq_empty_or_nonempty with hempty | hne
  · -- `η = 0`
    have hη0 : η = 0 := by
      ext x
      exact image_eq_zero_of_notMem_tsupport (by simp [hempty])
    subst hη0
    exact ⟨0, contDiff_const, hcs, by simp, by simp, by simp, by simp⟩
  obtain ⟨r, hr⟩ := hcs.exists_isGreatest hne
  have hrT : r < T := (hsupp hr.1).2
  have hr0 : 0 < r := (hsupp hr.1).1
  have hzero : ∀ x, r < x → η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ (not_lt_of_ge (hr.2 hmem)) hx
  set Q : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, η s with hQ
  have hd (x : ℝ) : HasDerivAt Q (η x) x :=
    intervalIntegral.integral_hasDerivAt_right (hη.continuous.intervalIntegrable 0 x)
      hη.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hη.continuous.continuousAt
  have hQs : ContDiff ℝ ∞ Q := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
    have heq : deriv Q = η := funext fun x ↦ (hd x).deriv
    rwa [heq]
  -- past `r` the primitive is constant
  have hconst : ∀ t, r ≤ t → Q t = Q T := fun t ht ↦ by
    have h := intervalIntegral.integral_interval_sub_left
      (hη.continuous.intervalIntegrable (μ := volume) 0 t)
      (hη.continuous.intervalIntegrable (μ := volume) 0 T)
    have h0 : ∫ x in T..t, η x = 0 := by
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun x hx ↦ hzero x ?_)
      exact lt_of_le_of_lt (le_min hrT.le ht) hx.1
    simp only [hQ]
    linarith
  set χ : ℝ → ℝ := fun t ↦ Real.smoothTransition (t + 1) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have hχ1 : ∀ t, 0 ≤ t → χ t = 1 := fun t ht ↦
    Real.smoothTransition.one_of_one_le (by linarith)
  have hχ0 : ∀ t, t ≤ -1 → χ t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  set θ : ℝ → ℝ := fun t ↦ χ t * (Q t - Q T) with hθ
  have hsupport : Function.support θ ⊆ Icc (-1) r := by
    intro t ht
    by_contra hnot
    apply ht
    simp only [mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h | h
    · simp only [hθ, hχ0 t h.le, zero_mul]
    · simp only [hθ, hconst t h.le, sub_self, mul_zero]
  have heq : ∀ t ∈ Ioi (0 : ℝ), θ t = Q t - Q T := fun t ht ↦ by
    simp only [hθ, hχ1 t (le_of_lt ht), one_mul]
  refine ⟨θ, hχs.mul (hQs.sub contDiff_const),
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupport,
    (closure_minimal hsupport isClosed_Icc).trans fun t ht ↦ lt_of_le_of_lt ht.2 hrT,
    heq, fun t ht ↦ ?_, ?_⟩
  · have hev : θ =ᶠ[𝓝 t] fun s ↦ Q s - Q T :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) heq
    rw [hev.deriv_eq]
    exact ((hd t).sub_const (Q T)).deriv
  · simp only [hθ, hχ1 0 le_rfl, one_mul, hQ, intervalIntegral.integral_same, zero_sub]

/-- **A weak equation in time with an initial value, integrated.** Let `f` and `γ` be
integrable on `(0, T)` and let `c` be a number. If

`-∫₀ᵀ θ' f + ∫₀ᵀ θ γ = θ(0) c`

for every smooth `θ` with compact support in `(-∞, T)`, then `f(t) = c - ∫₀ᵗ γ` for almost
every `t ∈ (0, T)`. So `f` has the weak derivative `-γ` and the initial value `c`.

Proof: with `F(t) = f(t) + ∫₀ᵗ γ - c`, the test function `θ` of `exists_test_deriv_eq` and one
integration by parts give `∫ η F = 0` for every `η` with compact support in `(0, T)`. -/
theorem ae_eq_sub_intervalIntegral_of_forall_test {f γ : ℝ → ℝ} {T c : ℝ}
    (hf : IntegrableOn f (Ioo 0 T)) (hγ : IntegrableOn γ (Ioo 0 T))
    (h : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Iio T →
      -(∫ t in Ioo 0 T, deriv θ t * f t) + (∫ t in Ioo 0 T, θ t * γ t) = θ 0 * c) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), f t = c - ∫ s in (0 : ℝ)..t, γ s := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty (not_lt.mpr hT), Measure.restrict_empty]
    simp
  have hγI : IntervalIntegrable γ volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hγ
  set Γ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, γ s with hΓ
  have hΓac : AbsolutelyContinuousOnInterval Γ 0 T :=
    hγI.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hΓint : IntegrableOn Γ (Ioo 0 T) := by
    have hc : ContinuousOn Γ (Icc 0 T) := by
      have := hΓac.continuousOn
      rwa [uIcc_of_le hT.le] at this
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  -- the function that vanishes
  have hFint : IntegrableOn (fun t ↦ f t + Γ t - c) (Ioo 0 T) :=
    (hf.add hΓint).sub (integrableOn_const (by simp))
  have key : ∀ᵐ x ∂volume, x ∈ Ioo 0 T → f x + Γ x - c = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hFint.locallyIntegrableOn
      fun η hη hcs hsupp ↦ ?_
    obtain ⟨θ, hθs, hθc, hθT, hθeq, hθd, hθ0⟩ := exists_test_deriv_eq hη hcs hsupp
    have hηb : ∃ C, ∀ x, ‖η x‖ ≤ C := hcs.exists_bound_of_continuous hη.continuous
    obtain ⟨C, hC⟩ := hηb
    have hηm : AEStronglyMeasurable η (volume.restrict (Ioo 0 T)) :=
      hη.continuous.aestronglyMeasurable
    have i₁ : IntegrableOn (fun t ↦ η t * f t) (Ioo 0 T) :=
      hf.bdd_mul hηm (Eventually.of_forall hC)
    have i₂ : IntegrableOn (fun t ↦ η t * Γ t) (Ioo 0 T) :=
      hΓint.bdd_mul hηm (Eventually.of_forall hC)
    have i₃ : IntegrableOn (fun t ↦ η t * c) (Ioo 0 T) :=
      (hη.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mul_const c
    -- the hypothesis for `θ`, with `θ' = η` and `θ = ∫₀ᵗ η - ∫₀ᵀ η` on `(0, T)`
    have hθ := h θ hθs hθc hθT
    rw [hθ0, setIntegral_congr_fun measurableSet_Ioo
        (fun t ht ↦ by rw [hθd t ht.1] : ∀ t ∈ Ioo 0 T, deriv θ t * f t = η t * f t),
      setIntegral_congr_fun measurableSet_Ioo
        (fun t ht ↦ by rw [hθeq t ht.1] : ∀ t ∈ Ioo 0 T, θ t * γ t =
          ((∫ s in (0 : ℝ)..t, η s) - ∫ s in (0 : ℝ)..T, η s) * γ t)] at hθ
    -- integration by parts for `Γ` and the primitive of `η`
    set Q : ℝ → ℝ := fun t ↦ (∫ s in (0 : ℝ)..t, η s) - ∫ s in (0 : ℝ)..T, η s with hQ
    have hQac : AbsolutelyContinuousOnInterval Q 0 T :=
      ((hη.continuous.intervalIntegrable 0 T).absolutelyContinuousOnInterval_intervalIntegral
        (c := 0) (by simp)).sub
        (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    have hQd : ∀ x, deriv Q x = η x := fun x ↦
      ((intervalIntegral.integral_hasDerivAt_right (hη.continuous.intervalIntegrable 0 x)
        hη.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
        hη.continuous.continuousAt).sub_const _).deriv
    have hparts := hΓac.integral_mul_deriv_eq_deriv_mul hQac
    have hQT : Q T = 0 := by simp only [hQ, sub_self]
    have hΓ0 : Γ 0 = 0 := by simp only [hΓ, intervalIntegral.integral_same]
    rw [hQT, hΓ0, mul_zero, zero_mul, sub_zero, zero_sub] at hparts
    have hl : ∫ x in (0 : ℝ)..T, Γ x * deriv Q x = ∫ t in Ioo 0 T, η t * Γ t := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [hQd t, mul_comm]
    have hrr : ∫ x in (0 : ℝ)..T, deriv Γ x * Q x = ∫ t in Ioo 0 T, Q t * γ t := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      have hae : ∀ᵐ x ∂volume.restrict (Ioo 0 T), HasDerivAt Γ (γ x) x := by
        refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
        filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hγI] with x hx hxm
        exact hx (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self hxm) 0 (by simp)
      filter_upwards [hae] with x hx
      rw [hx.deriv, mul_comm]
    rw [hl, hrr] at hparts
    -- the integral of `η F`
    have hmass : ∫ t in Ioo 0 T, η t * c = (∫ s in (0 : ℝ)..T, η s) * c := by
      rw [integral_mul_const, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo]
    have hwhole : ∫ x, η x • (f x + Γ x - c) = ∫ x in Ioo 0 T, η x • (f x + Γ x - c) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsupp hmem), zero_smul]).symm
    have hsplit : ∫ x in Ioo 0 T, η x • (f x + Γ x - c) =
        (∫ t in Ioo 0 T, η t * f t) + (∫ t in Ioo 0 T, η t * Γ t) - ∫ t in Ioo 0 T, η t * c := by
      have i₁₂ : IntegrableOn (fun t ↦ η t * f t + η t * Γ t) (Ioo 0 T) := i₁.add i₂
      rw [← integral_add i₁ i₂, ← integral_sub i₁₂ i₃]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [smul_eq_mul]; ring)
    rw [hwhole, hsplit, hparts, hmass]
    linarith
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr key] with t ht
  linarith

end PDE.Analysis.Evolution
