/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StOperator
public import NavierStokes.Unforced.Frac.DefsLemmas

/-!
# `(-Δ)^α` is symmetric against smooth fields with compact support

## Motivation

The uniqueness argument on `ℝ³` and the weak form of the fractional equations move the
operator from the solution to a test field. This module proves the identity
`∫ (-Δ)^α v · φ = ∫ v · (-Δ)^α φ` when `φ` is smooth with compact support and `v` is only
smooth and square integrable or bounded. It serves the statement on `ℝ³` of the analogue with
fractional dissipation (question `unforced`). The cell layer of the unforced equations also
reaches it.

## The idea

Write both sides as double integrals over `x` and the increment `z` of the kernel
`|z|^{-(3+2α)}` times `⟨R_v(x, z), φ(x)⟩` and times `⟨v(x), R_φ(x, z)⟩`, where `R` is the
second-order remainder. For a fixed `z`, a translation of `x` and two integrations by parts
(for the terms with the first and second derivative) give
`∫ ⟨R_v(x, z), φ(x)⟩ dx = ∫ ⟨v(x), R_φ(x, -z)⟩ dx`. The kernel is even in `z`, so the two
double integrals agree after the exchange of the order of integration. The exchange needs
integrability on the product: near `z = 0` the remainder bound gives `|z|³`, and far away the
compact support of `φ` confines `x` or `x + z` to a bounded set.

## Main results

* **all** `Breakdown.symmetryCompact_of`: `RemainderBoundStatement` and
  `RemainderIntegrableStatement` imply `SymmetryCompactStatement`: for `1 < α < 3/2`, a smooth
  `v` that is square integrable or bounded and a smooth `φ` with compact support, the
  functions `⟨(-Δ)^α v, φ⟩` and `⟨v, (-Δ)^α φ⟩` are integrable and have the same integral.

The 14 private declarations are the far bound of the remainder, integrability criteria on
the product, the integration by parts against a field with compact support, and the identity
for a fixed increment.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StOperator`. The theorem is closed
in `NavierStokes.Unforced.Frac.OpExports` as `Breakdown.symmetryCompact`, which
`NavierStokes.Unforced.Frac.SpaceLocalization` and the space chain use.

## What stays open

Nothing beyond the two hypotheses, which `Breakdown.remainderBound` and
`Breakdown.remainderIntegrable` prove.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace FracInternal


private lemma integral_inner_fderiv_eq_neg (f g : Space → Space) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (z : Space) :
    ∫ x, inner ℝ (fderiv ℝ f x z) (g x) = -∫ x, inner ℝ (f x) (fderiv ℝ g x z) := by
  obtain ⟨hfd, hf1⟩ := contDiff_infty_iff_fderiv.1 hf
  obtain ⟨hgd, hg1⟩ := contDiff_infty_iff_fderiv.1 hg
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
    (B := innerSL ℝ) (f := f) (g := g) (v := z)
    (integrable_inner_compact_right (hf1.continuous.clm_apply continuous_const) hg.continuous hgc)
    (integrable_inner_compact_right hf.continuous (hg1.continuous.clm_apply continuous_const)
      (HasCompactSupport.fderiv_apply ℝ hgc z))
    (integrable_inner_compact_right hf.continuous hg.continuous hgc)
    (fun x _ => hfd x) (fun x _ => hgd x)
  have h' : ∫ x, inner ℝ (f x) (fderiv ℝ g x z) = -∫ x, inner ℝ (fderiv ℝ f x z) (g x) := h
  rw [h', neg_neg]

private theorem integral_inner_remainder_eq (v φ : Space → Space) (hv : ContDiff ℝ ∞ v) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (z : Space) :
    ∫ x, inner ℝ (secondOrderRemainder v x z) (φ x) =
      ∫ x, inner ℝ (v x) (secondOrderRemainder φ x (-z)) := by
  obtain ⟨hvd, hv1⟩ := contDiff_infty_iff_fderiv.1 hv
  obtain ⟨hφd, hφ1⟩ := contDiff_infty_iff_fderiv.1 hφ
  have hw : ContDiff ℝ ∞ (fun y => fderiv ℝ v y z) := hv1.clm_apply contDiff_const
  have hψ : ContDiff ℝ ∞ (fun y => fderiv ℝ φ y z) := hφ1.clm_apply contDiff_const
  have hψc := HasCompactSupport.fderiv_apply ℝ hφc z
  have hψ2 : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun u => fderiv ℝ φ u z) y z) :=
    (contDiff_infty_iff_fderiv.1 hψ).2.clm_apply contDiff_const
  have hw2 : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun u => fderiv ℝ v u z) y z) :=
    (contDiff_infty_iff_fderiv.1 hw).2.clm_apply contDiff_const
  have hψ2c := HasCompactSupport.fderiv_apply ℝ hψc z
  have hφt : HasCompactSupport (fun x => φ (x - z)) := by
    simpa [Function.comp_def] using hφc.comp_homeomorph (Homeomorph.subRight z)
  have T0 : ∫ x, inner ℝ (v (x + z)) (φ x) = ∫ x, inner ℝ (v x) (φ (x - z)) := by
    have := integral_add_right_eq_self (μ := volume) (fun x => inner ℝ (v x) (φ (x - z))) z
    simpa using this
  have T2 := integral_inner_fderiv_eq_neg v φ hv hφ hφc z
  have T3a := integral_inner_fderiv_eq_neg (fun y => fderiv ℝ v y z) φ hw hφ hφc z
  have T3b := integral_inner_fderiv_eq_neg v (fun y => fderiv ℝ φ y z) hv hψ hψc z
  have i0 : Integrable (fun x => inner ℝ (v (x + z)) (φ x)) :=
    integrable_inner_compact_right (hv.continuous.comp (continuous_add_const z)) hφ.continuous hφc
  have i1 : Integrable (fun x => inner ℝ (v x) (φ x)) :=
    integrable_inner_compact_right hv.continuous hφ.continuous hφc
  have i2 : Integrable (fun x => inner ℝ (fderiv ℝ v x z) (φ x)) :=
    integrable_inner_compact_right hw.continuous hφ.continuous hφc
  have i3 : Integrable (fun x => inner ℝ (fderiv ℝ (fun u => fderiv ℝ v u z) x z) (φ x)) :=
    integrable_inner_compact_right hw2.continuous hφ.continuous hφc
  have j0 : Integrable (fun x => inner ℝ (v x) (φ (x - z))) :=
    integrable_inner_compact_right hv.continuous (hφ.continuous.comp (continuous_sub_right z)) hφt
  have j2 : Integrable (fun x => inner ℝ (v x) (fderiv ℝ φ x z)) :=
    integrable_inner_compact_right hv.continuous hψ.continuous hψc
  have j3 : Integrable (fun x => inner ℝ (v x) (fderiv ℝ (fun u => fderiv ℝ φ u z) x z)) :=
    integrable_inner_compact_right hv.continuous hψ2.continuous hψ2c
  have hL : ∀ x, inner ℝ (secondOrderRemainder v x z) (φ x) =
      inner ℝ (v (x + z)) (φ x) - inner ℝ (v x) (φ x) - inner ℝ (fderiv ℝ v x z) (φ x)
        - (1 / 2 : ℝ) * inner ℝ (fderiv ℝ (fun u => fderiv ℝ v u z) x z) (φ x) := by
    intro x
    simp only [secondOrderRemainder, iteratedFDeriv_two_eq_fderiv_apply hv x z, inner_sub_left,
      real_inner_smul_left]
  have hR : ∀ x, inner ℝ (v x) (secondOrderRemainder φ x (-z)) =
      inner ℝ (v x) (φ (x - z)) - inner ℝ (v x) (φ x) + inner ℝ (v x) (fderiv ℝ φ x z)
        - (1 / 2 : ℝ) * inner ℝ (v x) (fderiv ℝ (fun u => fderiv ℝ φ u z) x z) := by
    intro x
    have e : iteratedFDeriv ℝ 2 φ x ![-z, -z] = iteratedFDeriv ℝ 2 φ x ![z, z] := by
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      simp
    simp only [secondOrderRemainder, e, iteratedFDeriv_two_eq_fderiv_apply hφ x z, inner_sub_right,
      real_inner_smul_right, map_neg, inner_neg_right, ← sub_eq_add_neg]
    ring
  simp_rw [hL, hR]
  rw [integral_sub, integral_sub, integral_sub, integral_const_mul, integral_sub, integral_add,
    integral_sub, integral_const_mul]
  · rw [T0, T2, T3a, T3b]
    ring
  all_goals first
    | exact i0 | exact i1 | exact i2 | exact j0 | exact j2 | exact i0.sub i1 | exact j0.sub i1
    | exact (i0.sub i1).sub i2 | exact (j0.sub i1).add j2 | exact i3.const_mul _
    | exact j3.const_mul _

private theorem integrable_prod_left_side (h1 : RemainderBoundStatement) (α : ℝ) (hα1 : 1 < α) (hα2 : α < 3 / 2)
    (v φ : Space → Space) (hv : ContDiff ℝ ∞ v) (hv2 : MemLp v 2 volume ∨ ∃ C : ℝ, ∀ y, ‖v y‖ ≤ C)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun p : Space × Space =>
      ‖p.2‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder v p.1 p.2) (φ p.1)) (volume.prod volume) := by
  have hSc : IsCompact (tsupport φ) := hφc
  have hT : IsCompact (Metric.cthickening 1 (tsupport φ)) := hSc.cthickening
  obtain ⟨C3, hC3⟩ := hT.exists_bound_of_continuousOn
    (hv.continuous_iteratedFDeriv (m := 3) (by norm_cast)).continuousOn
  have hR := continuous_remainder_pair v hv
  have hRc : ∀ z, Continuous (fun x => secondOrderRemainder v x z) := continuous_remainder_section v hv
  have hφ0 : Continuous φ := hφ.continuous
  have hin : Continuous (fun p : Space × Space => inner ℝ (secondOrderRemainder v p.1 p.2) (φ p.1)) :=
    hR.inner (hφ0.comp continuous_fst)
  have hKm : Measurable (fun p : Space × Space => ‖p.2‖ ^ (-(3 + 2 * α))) :=
    (measurable_snd.norm).pow_const _
  have hFm : Measurable (fun p : Space × Space =>
      ‖p.2‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder v p.1 p.2) (φ p.1)) :=
    hKm.mul hin.measurable
  have hsec : ∀ z : Space, Integrable (fun x =>
      ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder v x z) (φ x)) := by
    intro z
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_const.mul ((hRc z).inner hφ0)
    · apply hφc.mono
      intro x hx
      by_contra h
      exact hx (by simp [Function.notMem_support.mp h])
  rw [integrable_prod_iff' hFm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall hsec, ?_⟩
  obtain ⟨A, hA⟩ := exists_bound_translate v φ hv.continuous hv2 hφ0 hφc
  have hA0 : 0 ≤ A := le_trans (integral_nonneg (fun x => by positivity)) (hA 0).2
  have hv3 : ContDiff ℝ 3 v := hv.of_le (by norm_cast)
  have hPc : Continuous (fun x => (‖v x‖ + ‖fderiv ℝ v x‖ + ‖iteratedFDeriv ℝ 2 v x‖) * ‖φ x‖) :=
    ((hv.continuous.norm.add (hv.continuous_fderiv (by simp)).norm).add
      (hv.continuous_iteratedFDeriv (m := 2) (by norm_cast)).norm).mul hφ0.norm
  have hPi : Integrable (fun x => (‖v x‖ + ‖fderiv ℝ v x‖ + ‖iteratedFDeriv ℝ 2 v x‖) * ‖φ x‖) :=
    hPc.integrable_of_hasCompactSupport hφc.norm.mul_left
  have hφi : Integrable (fun x => ‖φ x‖) := hφ0.norm.integrable_of_hasCompactSupport hφc.norm
  set cP := ∫ x, (‖v x‖ + ‖fderiv ℝ v x‖ + ‖iteratedFDeriv ℝ 2 v x‖) * ‖φ x‖ with hcP
  set cφ := ∫ x, ‖φ x‖ with hcφ
  have hcP0 : 0 ≤ cP := integral_nonneg (fun x => by positivity)
  have hcφ0 : 0 ≤ cφ := integral_nonneg (fun x => by positivity)
  set C3' := max C3 0 with hC3'
  have hC3'0 : 0 ≤ C3' := le_max_right _ _
  have hα0 : 0 < α := by linarith
  apply integrable_of_near_far (a := 2 * α) (b := 1 + 2 * α) (C := C3' * cφ + (A + cP))
  · exact (hFm.norm.stronglyMeasurable.integral_prod_left' (μ := volume)).aestronglyMeasurable
  · linarith
  · linarith
  · intro z hz
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hK0 : 0 ≤ ‖z‖ ^ (-(3 + 2 * α)) := Real.rpow_nonneg (norm_nonneg _) _
    have hpt : ∀ x, ‖‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder v x z) (φ x)‖ ≤
        (‖z‖ ^ (-(3 + 2 * α)) * C3' * ‖z‖ ^ 3) * ‖φ x‖ := by
      intro x
      rw [norm_mul, Real.norm_of_nonneg hK0, Real.norm_eq_abs, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK0
      refine le_trans (abs_real_inner_le_norm _ _) ?_
      by_cases hx : x ∈ tsupport φ
      · rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine h1 v hv3 x z C3' (fun y hy => le_trans (hC3 y ?_) (le_max_left _ _))
        exact Metric.cthickening_mono hz _ (Metric.closedBall_subset_cthickening hx _ hy)
      · rw [image_eq_zero_of_notMem_tsupport hx]
        simp
    calc ∫ x, ‖‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder v x z) (φ x)‖
        ≤ ∫ x, (‖z‖ ^ (-(3 + 2 * α)) * C3' * ‖z‖ ^ 3) * ‖φ x‖ :=
          integral_mono (hsec z).norm (hφi.const_mul _) hpt
      _ = (C3' * cφ) * ‖z‖ ^ (-(2 * α)) := by
          rw [integral_const_mul]
          have := (Real.rpow_add_natCast' (x := ‖z‖) (y := -(3 + 2 * α)) (n := 3) (norm_nonneg _) (by push_cast; linarith)).symm
          have he : -(3 + 2 * α) + ((3 : ℕ) : ℝ) = -(2 * α) := by push_cast; ring
          rw [he] at this
          rw [← this]
          ring
      _ ≤ (C3' * cφ + (A + cP)) * ‖z‖ ^ (-(2 * α)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  · intro z hz
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hK0 : 0 ≤ ‖z‖ ^ (-(3 + 2 * α)) := Real.rpow_nonneg (norm_nonneg _) _
    have hg : Integrable (fun x => ‖v (x + z)‖ * ‖φ x‖) := by
      have := ((hA (-z)).1).comp_add_right z
      simpa using this
    have hgA : ∫ x, ‖v (x + z)‖ * ‖φ x‖ ≤ A := by
      have h2 := integral_add_right_eq_self (μ := volume) (fun x => ‖v x‖ * ‖φ (x + -z)‖) z
      simp only [add_neg_cancel_right] at h2
      rw [h2]
      exact (hA (-z)).2
    have hpt : ∀ x, ‖‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder v x z) (φ x)‖ ≤
        ‖z‖ ^ (-(3 + 2 * α)) * (‖v (x + z)‖ * ‖φ x‖ +
          (‖v x‖ + ‖fderiv ℝ v x‖ + ‖iteratedFDeriv ℝ 2 v x‖) * ‖φ x‖ * ‖z‖ ^ 2) := by
      intro x
      rw [norm_mul, Real.norm_of_nonneg hK0, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ hK0
      refine le_trans (abs_real_inner_le_norm _ _) ?_
      have := mul_le_mul_of_nonneg_right (norm_remainder_le_far v x z hz) (norm_nonneg (φ x))
      refine le_trans this (le_of_eq ?_)
      ring
    have hz2 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hz
    calc ∫ x, ‖‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder v x z) (φ x)‖
        ≤ ∫ x, ‖z‖ ^ (-(3 + 2 * α)) * (‖v (x + z)‖ * ‖φ x‖ +
          (‖v x‖ + ‖fderiv ℝ v x‖ + ‖iteratedFDeriv ℝ 2 v x‖) * ‖φ x‖ * ‖z‖ ^ 2) :=
          integral_mono (hsec z).norm ((hg.add (hPi.mul_const _)).const_mul _) hpt
      _ = ‖z‖ ^ (-(3 + 2 * α)) * ((∫ x, ‖v (x + z)‖ * ‖φ x‖) + cP * ‖z‖ ^ 2) := by
          rw [integral_const_mul, integral_add hg (hPi.mul_const _), integral_mul_const]
      _ ≤ ‖z‖ ^ (-(3 + 2 * α)) * ((A + cP) * ‖z‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hK0
          nlinarith
      _ = (A + cP) * ‖z‖ ^ (-(1 + 2 * α)) := by
          have := (Real.rpow_add_natCast' (x := ‖z‖) (y := -(3 + 2 * α)) (n := 2) (norm_nonneg _) (by push_cast; linarith)).symm
          have he : -(3 + 2 * α) + ((2 : ℕ) : ℝ) = -(1 + 2 * α) := by push_cast; ring
          rw [he] at this
          rw [← this]
          ring
      _ ≤ (C3' * cφ + (A + cP)) * ‖z‖ ^ (-(1 + 2 * α)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (norm_nonneg _) _)

private theorem integrable_prod_right_side (h1 : RemainderBoundStatement) (α : ℝ) (hα1 : 1 < α) (hα2 : α < 3 / 2)
    (v φ : Space → Space) (hv : ContDiff ℝ ∞ v) (hv2 : MemLp v 2 volume ∨ ∃ C : ℝ, ∀ y, ‖v y‖ ≤ C)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun p : Space × Space =>
      ‖p.2‖ ^ (-(3 + 2 * α)) * inner ℝ (v p.1) (secondOrderRemainder φ p.1 p.2)) (volume.prod volume) := by
  have hα0 : 0 < α := by linarith
  have hvc : Continuous v := hv.continuous
  have hφ0 : Continuous φ := hφ.continuous
  have hRj := continuous_remainder_pair φ hφ
  have hRc : ∀ z, Continuous (fun x => secondOrderRemainder φ x z) := continuous_remainder_section φ hφ
  have hjoint : Continuous (fun p : Space × Space => inner ℝ (v p.1) (secondOrderRemainder φ p.1 p.2)) :=
    (hvc.comp continuous_fst).inner hRj
  have hFm : Measurable (fun p : Space × Space =>
      ‖p.2‖ ^ (-(3 + 2 * α)) * inner ℝ (v p.1) (secondOrderRemainder φ p.1 p.2)) :=
    ((measurable_snd.norm).pow_const _).mul hjoint.measurable
  have hSc : IsCompact (tsupport φ) := hφc
  have hsec : ∀ z : Space, Integrable (fun x =>
      ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (v x) (secondOrderRemainder φ x z)) := by
    intro z
    refine (continuous_const.mul (hvc.inner (hRc z))).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (hSc.cthickening (r := ‖z‖)) (fun x hx => ?_)
    simp [remainder_eq_zero_of_far φ x z le_rfl hx]
  rw [integrable_prod_iff' hFm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall hsec, ?_⟩
  have hT : IsCompact (Metric.cthickening 1 (tsupport φ)) := hSc.cthickening
  obtain ⟨C3, hC3⟩ := (hφ.continuous_iteratedFDeriv (m := 3) (by norm_cast)).bounded_above_of_compact_support
    (hφc.iteratedFDeriv 3)
  obtain ⟨A, hA⟩ := exists_bound_translate v φ hvc hv2 hφ0 hφc
  have hA0 : 0 ≤ A := le_trans (integral_nonneg (fun x => by positivity)) (hA 0).2
  have hφ3 : ContDiff ℝ 3 φ := hφ.of_le (by norm_cast)
  have hvT : Integrable ((Metric.cthickening 1 (tsupport φ)).indicator (fun x => ‖v x‖)) :=
    (hvc.norm.continuousOn.integrableOn_compact hT).integrable_indicator hT.measurableSet
  have hzero : ∀ x, x ∉ tsupport φ →
      ‖φ x‖ + ‖fderiv ℝ φ x‖ + ‖iteratedFDeriv ℝ 2 φ x‖ = 0 := by
    intro x hx0
    have e1 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx0
    have e2 : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx0
    have e3 : iteratedFDeriv ℝ 2 φ x = 0 := by
      by_contra h
      exact hx0 (support_iteratedFDeriv_subset 2 (Function.mem_support.mpr h))
    simp [e1, e2, e3]
  have hPc : Continuous (fun x => ‖v x‖ * (‖φ x‖ + ‖fderiv ℝ φ x‖ + ‖iteratedFDeriv ℝ 2 φ x‖)) :=
    hvc.norm.mul ((hφ0.norm.add (hφ.continuous_fderiv (by simp)).norm).add
      (hφ.continuous_iteratedFDeriv (m := 2) (by norm_cast)).norm)
  have hPi : Integrable (fun x => ‖v x‖ * (‖φ x‖ + ‖fderiv ℝ φ x‖ + ‖iteratedFDeriv ℝ 2 φ x‖)) := by
    refine hPc.integrable_of_hasCompactSupport (HasCompactSupport.intro hSc (fun x hx => ?_))
    rw [hzero x hx, mul_zero]
  set cP := ∫ x, ‖v x‖ * (‖φ x‖ + ‖fderiv ℝ φ x‖ + ‖iteratedFDeriv ℝ 2 φ x‖) with hcP
  set I1 := ∫ x, (Metric.cthickening 1 (tsupport φ)).indicator (fun x => ‖v x‖) x with hI1
  have hcP0 : 0 ≤ cP := integral_nonneg (fun x => by positivity)
  have hI10 : 0 ≤ I1 := integral_nonneg (fun x => Set.indicator_nonneg (fun y _ => norm_nonneg (v y)) x)
  set C3' := max C3 0 with hC3'
  have hC3'0 : 0 ≤ C3' := le_max_right _ _
  apply integrable_of_near_far (a := 2 * α) (b := 1 + 2 * α) (C := C3' * I1 + (A + cP))
  · exact (hFm.norm.stronglyMeasurable.integral_prod_left' (μ := volume)).aestronglyMeasurable
  · linarith
  · linarith
  · intro z hz
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hK0 : 0 ≤ ‖z‖ ^ (-(3 + 2 * α)) := Real.rpow_nonneg (norm_nonneg _) _
    have hpt : ∀ x, ‖‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (v x) (secondOrderRemainder φ x z)‖ ≤
        (‖z‖ ^ (-(3 + 2 * α)) * C3' * ‖z‖ ^ 3) *
          (Metric.cthickening 1 (tsupport φ)).indicator (fun x => ‖v x‖) x := by
      intro x
      rw [norm_mul, Real.norm_of_nonneg hK0, Real.norm_eq_abs, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK0
      by_cases hx : x ∈ Metric.cthickening 1 (tsupport φ)
      · rw [Set.indicator_of_mem hx]
        calc |inner ℝ (v x) (secondOrderRemainder φ x z)| ≤ ‖v x‖ * ‖secondOrderRemainder φ x z‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖v x‖ * (C3' * ‖z‖ ^ 3) :=
              mul_le_mul_of_nonneg_left
                (h1 φ hφ3 x z C3' (fun y _ => (hC3 y).trans (le_max_left _ _))) (norm_nonneg _)
          _ = C3' * (‖z‖ ^ 3 * ‖v x‖) := by ring
      · rw [Set.indicator_of_notMem hx, remainder_eq_zero_of_far φ x z hz hx]
        simp
    calc ∫ x, ‖‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (v x) (secondOrderRemainder φ x z)‖
        ≤ ∫ x, (‖z‖ ^ (-(3 + 2 * α)) * C3' * ‖z‖ ^ 3) *
          (Metric.cthickening 1 (tsupport φ)).indicator (fun x => ‖v x‖) x :=
          integral_mono (hsec z).norm (hvT.const_mul _) hpt
      _ = (C3' * I1) * ‖z‖ ^ (-(2 * α)) := by
          rw [integral_const_mul]
          have := (Real.rpow_add_natCast' (x := ‖z‖) (y := -(3 + 2 * α)) (n := 3) (norm_nonneg _) (by push_cast; linarith)).symm
          have he : -(3 + 2 * α) + ((3 : ℕ) : ℝ) = -(2 * α) := by push_cast; ring
          rw [he] at this
          rw [← this]
          ring
      _ ≤ (C3' * I1 + (A + cP)) * ‖z‖ ^ (-(2 * α)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  · intro z hz
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hK0 : 0 ≤ ‖z‖ ^ (-(3 + 2 * α)) := Real.rpow_nonneg (norm_nonneg _) _
    have hg : Integrable (fun x => ‖v x‖ * ‖φ (x + z)‖) := (hA z).1
    have hgA : ∫ x, ‖v x‖ * ‖φ (x + z)‖ ≤ A := (hA z).2
    have hpt : ∀ x, ‖‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (v x) (secondOrderRemainder φ x z)‖ ≤
        ‖z‖ ^ (-(3 + 2 * α)) * (‖v x‖ * ‖φ (x + z)‖ +
          ‖v x‖ * (‖φ x‖ + ‖fderiv ℝ φ x‖ + ‖iteratedFDeriv ℝ 2 φ x‖) * ‖z‖ ^ 2) := by
      intro x
      rw [norm_mul, Real.norm_of_nonneg hK0, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ hK0
      refine le_trans (abs_real_inner_le_norm _ _) ?_
      have := mul_le_mul_of_nonneg_left (norm_remainder_le_far φ x z hz) (norm_nonneg (v x))
      refine le_trans this (le_of_eq ?_)
      ring
    have hz2 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hz
    calc ∫ x, ‖‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (v x) (secondOrderRemainder φ x z)‖
        ≤ ∫ x, ‖z‖ ^ (-(3 + 2 * α)) * (‖v x‖ * ‖φ (x + z)‖ +
          ‖v x‖ * (‖φ x‖ + ‖fderiv ℝ φ x‖ + ‖iteratedFDeriv ℝ 2 φ x‖) * ‖z‖ ^ 2) :=
          integral_mono (hsec z).norm ((hg.add (hPi.mul_const _)).const_mul _) hpt
      _ = ‖z‖ ^ (-(3 + 2 * α)) * ((∫ x, ‖v x‖ * ‖φ (x + z)‖) + cP * ‖z‖ ^ 2) := by
          rw [integral_const_mul, integral_add hg (hPi.mul_const _), integral_mul_const]
      _ ≤ ‖z‖ ^ (-(3 + 2 * α)) * ((A + cP) * ‖z‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hK0
          nlinarith
      _ = (A + cP) * ‖z‖ ^ (-(1 + 2 * α)) := by
          have := (Real.rpow_add_natCast' (x := ‖z‖) (y := -(3 + 2 * α)) (n := 2) (norm_nonneg _) (by push_cast; linarith)).symm
          have he : -(3 + 2 * α) + ((2 : ℕ) : ℝ) = -(1 + 2 * α) := by push_cast; ring
          rw [he] at this
          rw [← this]
          ring
      _ ≤ (C3' * I1 + (A + cP)) * ‖z‖ ^ (-(1 + 2 * α)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (norm_nonneg _) _)

end FracInternal

open FracInternal in
theorem symmetryCompact_of (h1 : RemainderBoundStatement) (h2 : RemainderIntegrableStatement) :
    SymmetryCompactStatement := by
  intro α hα1 hα2 v φ hv hv2 hφ hφc
  have hPL := integrable_prod_left_side h1 α hα1 hα2 v φ hv hv2 hφ hφc
  have hPR := integrable_prod_right_side h1 α hα1 hα2 v φ hv hv2 hφ hφc
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hLx : ∀ x, inner ℝ (fractionalPowerAt α v x) (φ x) = (fractionalNormalizer α)⁻¹ *
      ∫ z, ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder v x z) (φ x) := by
    intro x
    unfold fractionalPowerAt
    rw [real_inner_smul_left, real_inner_comm, ← integral_inner (h2 α hα1 hα2 v hv hv2 x)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [real_inner_smul_right, real_inner_comm]
  have hRx : ∀ x, inner ℝ (v x) (fractionalPowerAt α φ x) = (fractionalNormalizer α)⁻¹ *
      ∫ z, ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (v x) (secondOrderRemainder φ x z) := by
    intro x
    unfold fractionalPowerAt
    rw [real_inner_smul_right, ← integral_inner (h2 α hα1 hα2 φ hφ (Or.inr ⟨Cφ, hCφ⟩) x)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [real_inner_smul_right]
  have hLfun : (fun x => inner ℝ (fractionalPowerAt α v x) (φ x)) = fun x =>
      (fractionalNormalizer α)⁻¹ *
        ∫ z, ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder v x z) (φ x) := funext hLx
  have hRfun : (fun x => inner ℝ (v x) (fractionalPowerAt α φ x)) = fun x =>
      (fractionalNormalizer α)⁻¹ *
        ∫ z, ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (v x) (secondOrderRemainder φ x z) := funext hRx
  refine ⟨?_, ?_, ?_⟩
  · rw [hLfun]
    exact hPL.integral_prod_left.const_mul _
  · rw [hRfun]
    exact hPR.integral_prod_left.const_mul _
  · rw [hLfun, hRfun, integral_const_mul, integral_const_mul]
    congr 1
    have sL := integral_integral_swap (f := fun x z : Space =>
      ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder v x z) (φ x)) hPL
    have sR := integral_integral_swap (f := fun x z : Space =>
      ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (v x) (secondOrderRemainder φ x z)) hPR
    rw [sL, sR]
    have e1 : ∀ z : Space, ∫ x, ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder v x z) (φ x) =
        (fun w : Space => ‖w‖ ^ (-(3 + 2 * α)) *
          ∫ x, inner ℝ (v x) (secondOrderRemainder φ x w)) (-z) := by
      intro z
      rw [integral_const_mul, integral_inner_remainder_eq v φ hv hφ hφc z]
      simp only [norm_neg]
    refine (integral_congr_ae (Filter.Eventually.of_forall e1)).trans ?_
    refine (integral_neg_eq_self (fun w : Space => ‖w‖ ^ (-(3 + 2 * α)) *
      ∫ x, inner ℝ (v x) (secondOrderRemainder φ x w)) (volume : Measure Space)).trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [integral_const_mul]

end Breakdown
