/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpace
public import NavierStokes.Unforced.Frac.OpRemainder
public import NavierStokes.Unforced.Frac.OpIntegrable
public import NavierStokes.Unforced.Uniqueness.PressureMollifyAux
public import NavierStokes.Unforced.Frac.DefsLemmas

/-!
# `(-Δ)^α` of a divergence-free field of finite energy is divergence free, in the weak sense

## Motivation

In the uniqueness proof the dissipation term plays the part of a force, and the pressure
analysis needs this force to be divergence free. For a field that is only smooth and square
integrable the divergence of `(-Δ)^α v` is first obtained against test functions. This
module proves that weak statement. It serves the uniqueness of smooth solutions in the
analogue with fractional dissipation on `ℝ³` (question `unforced`).

## The idea

For a test function `ξ` the field `∇ξ` is smooth with compact support, so the symmetry of
the operator gives `∫ (-Δ)^α v · ∇ξ = ∫ v · (-Δ)^α ∇ξ`. The right side is `c_α⁻¹` times a
double integral over `x` and the increment `z` of the kernel times
`⟨v(x), R(x, z)⟩`, where `R` is the second-order remainder of `∇ξ`. For a fixed `z` this
remainder is itself the gradient of a smooth function of compact support, the remainder of
`ξ`. A divergence-free field in `L²` is orthogonal to such gradients, so the inner integral
over `x` vanishes for every `z`. The exchange of the two integrals is justified as in the
proof of the symmetry.

## Main results

* **all** `Breakdown.fracWeakSolenoidal_of`: `SymmetryCompactStatement` implies
  `FracWeakSolenoidalStatement`: for `1 < α < 3/2`, a smooth divergence-free `v` in `L²` and
  a smooth `ξ` with compact support, `∫ ⟨fractionalPowerAt α v x, ∇ξ(x)⟩ dx = 0`. The
  hypotheses `FracCompactDecayStatement` and `CovarianceStatement` of the theorem are not
  used.

The 16 private declarations repeat the integrability lemmas of the symmetry proof for this
setting and add the gradient field of a test function, its compact support, the symmetry
of its derivative, and the vanishing of the pairing of a divergence-free field with it and
with its remainder.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpace` and
`NavierStokes.Unforced.Frac.StOperator`. The module uses `Breakdown.remainderBound`,
`NavierStokes.Unforced.Frac.OpIntegrable` and
`NavierStokes.Unforced.Uniqueness.PressureMollifyAux`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, as a hypothesis of `Breakdown.fracForced_of`.

## What stays open

Nothing beyond `Breakdown.SymmetryCompactStatement`, which `Breakdown.symmetryCompact`
proves.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace FracInternal


private theorem integrable_prod_right_side (α : ℝ) (hα1 : 1 < α) (hα2 : α < 3 / 2)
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
                (remainderBound φ hφ3 x z C3' (fun y _ => (hC3 y).trans (le_max_left _ _))) (norm_nonneg _)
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


private theorem integral_inner_gradField_eq_zero {v : Space → Space} (hv : ContDiff ℝ ∞ v)
    (hdiv : ∀ x, divergenceAt v x = 0) {h : Space → ℝ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) :
    ∫ x, inner ℝ (v x) (gradientAt h x) = 0 := by
  have hI : ∀ i : Fin 3, Integrable (fun x => v x i * fderiv ℝ h x (unitVector i)) := fun i =>
    ((coord_smooth hv i).continuous.mul
      (smooth_dir_scalar hh _).continuous).integrable_of_hasCompactSupport
      ((Breakdown.FundSol.hasCompactSupport_fderiv_apply hc _).mul_left
        (f := fun x => v x i))
  have hJ : ∀ i : Fin 3, Integrable
      (fun x => fderiv ℝ (fun y => v y i) x (unitVector i) * h x) := fun i =>
    ((smooth_dir_scalar
      (coord_smooth hv i) _).continuous.mul
        hh.continuous).integrable_of_hasCompactSupport
      (hc.mul_left (f := fun x => fderiv ℝ (fun y => v y i) x (unitVector i)))
  have e1 : (fun x => inner ℝ (v x) (gradientAt h x)) =
      fun x => ∑ i : Fin 3, v x i * fderiv ℝ h x (unitVector i) := by
    funext x
    rw [real_inner_comm, inner_gradientAt]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e2 : ∀ i : Fin 3, ∫ x, v x i * fderiv ℝ h x (unitVector i) =
      -∫ x, fderiv ℝ (fun y => v y i) x (unitVector i) * h x := fun i =>
    Internal.PressureMollify.integral_mul_fderiv
      (coord_smooth hv i) hh hc (unitVector i)
  have e3 : (fun x => ∑ i : Fin 3, fderiv ℝ (fun y => v y i) x (unitVector i) * h x) =
      fun _ => 0 := by
    funext x
    rw [← Finset.sum_mul]
    simp only [coord_dir hv]
    have hx := hdiv x
    unfold divergenceAt at hx
    rw [hx, zero_mul]
  rw [e1, integral_finsetSum _ (fun i _ => hI i), Finset.sum_congr rfl (fun i _ => e2 i),
    Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hJ i), e3]
  simp

private theorem integral_inner_remainder_gradField {v : Space → Space} (hv : ContDiff ℝ ∞ v)
    (hdiv : ∀ x, divergenceAt v x = 0) {ξ : Space → ℝ} (hξ : ContDiff ℝ ∞ ξ)
    (hc : HasCompactSupport ξ) (z : Space) :
    ∫ x, inner ℝ (v x) (secondOrderRemainder (gradientAt ξ) x z) = 0 := by
  set η : Space → ℝ := fun y => fderiv ℝ ξ y z with hηdef
  have hη : ContDiff ℝ ∞ η := smooth_dir_scalar hξ z
  have hηc : HasCompactSupport η := Breakdown.FundSol.hasCompactSupport_fderiv_apply hc z
  have hθ : ContDiff ℝ ∞ (fun y => fderiv ℝ η y z) :=
    smooth_dir_scalar hη z
  have hθc : HasCompactSupport (fun y => fderiv ℝ η y z) :=
    Breakdown.FundSol.hasCompactSupport_fderiv_apply hηc z
  have ht : ContDiff ℝ ∞ (fun y => ξ (y + z)) := hξ.comp (contDiff_id.add contDiff_const)
  have htc : HasCompactSupport (fun y => ξ (y + z)) := hc.comp_homeomorph (Homeomorph.addRight z)
  have hg : ContDiff ℝ ∞ (gradientAt ξ) := gradient_contDiff hξ
  have g0 : ∀ x, gradientAt ξ (x + z) = gradientAt (fun y => ξ (y + z)) x := by
    intro x
    simp only [gradientAt, fderiv_comp_add_right]
  have g1 : ∀ x, fderiv ℝ (gradientAt ξ) x z = gradientAt η x := fun x => grad_fderiv hξ x z
  have g2 : ∀ x, iteratedFDeriv ℝ 2 (gradientAt ξ) x ![z, z] =
      gradientAt (fun y => fderiv ℝ η y z) x := by
    intro x
    rw [iteratedFDeriv_two_eq_fderiv_apply hg]
    have e : (fun y => fderiv ℝ (gradientAt ξ) y z) = gradientAt η := funext g1
    rw [e, grad_fderiv hη]
  have hR : ∀ x, inner ℝ (v x) (secondOrderRemainder (gradientAt ξ) x z) =
      inner ℝ (v x) (gradientAt (fun y => ξ (y + z)) x) - inner ℝ (v x) (gradientAt ξ x)
        - inner ℝ (v x) (gradientAt η x)
        - (1 / 2 : ℝ) * inner ℝ (v x) (gradientAt (fun y => fderiv ℝ η y z) x) := by
    intro x
    rw [secondOrderRemainder, g0, g1, g2, inner_sub_right, inner_sub_right, inner_sub_right,
      real_inner_smul_right]
  have i0 : Integrable (fun x => inner ℝ (v x) (gradientAt (fun y => ξ (y + z)) x)) :=
    integrable_inner_compact_right hv.continuous (gradient_contDiff ht).continuous
      (grad_support htc)
  have i1 : Integrable (fun x => inner ℝ (v x) (gradientAt ξ x)) :=
    integrable_inner_compact_right hv.continuous hg.continuous (grad_support hc)
  have i2 : Integrable (fun x => inner ℝ (v x) (gradientAt η x)) :=
    integrable_inner_compact_right hv.continuous (gradient_contDiff hη).continuous
      (grad_support hηc)
  have i3 : Integrable (fun x => inner ℝ (v x) (gradientAt (fun y => fderiv ℝ η y z) x)) :=
    integrable_inner_compact_right hv.continuous (gradient_contDiff hθ).continuous
      (grad_support hθc)
  simp_rw [hR]
  rw [integral_sub, integral_sub, integral_sub, integral_const_mul,
    integral_inner_gradField_eq_zero hv hdiv ht htc, integral_inner_gradField_eq_zero hv hdiv hξ hc,
    integral_inner_gradField_eq_zero hv hdiv hη hηc, integral_inner_gradField_eq_zero hv hdiv hθ hθc]
  · ring
  all_goals first
    | exact i0 | exact i1 | exact i2 | exact i0.sub i1 | exact (i0.sub i1).sub i2
    | exact i3.const_mul _

end FracInternal

open FracInternal in
theorem fracWeakSolenoidal_of (h1 : SymmetryCompactStatement) (_h2 : FracCompactDecayStatement)
    (_h3 : CovarianceStatement) : FracWeakSolenoidalStatement := by
  intro α hα1 hα2 v hv hv2 hdiv ξ hξ hξc
  have hφ := gradient_contDiff hξ
  have hφc := grad_support hξc
  rw [(h1 α hα1 hα2 v (gradientAt ξ) hv (Or.inl hv2) hφ hφc).2.2]
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hRI := remainderIntegrable_of remainderBound α hα1 hα2 (gradientAt ξ) hφ (Or.inr ⟨Cφ, hCφ⟩)
  have hRx : ∀ x, inner ℝ (v x) (fractionalPowerAt α (gradientAt ξ) x) =
      (fractionalNormalizer α)⁻¹ *
        ∫ z, ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (v x) (secondOrderRemainder (gradientAt ξ) x z) := by
    intro x
    unfold fractionalPowerAt
    rw [real_inner_smul_right, ← integral_inner (hRI x)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [real_inner_smul_right]
  have hPR := integrable_prod_right_side α hα1 hα2 v (gradientAt ξ) hv (Or.inl hv2) hφ hφc
  have hfun : (fun x => inner ℝ (v x) (fractionalPowerAt α (gradientAt ξ) x)) = fun x =>
      (fractionalNormalizer α)⁻¹ *
        ∫ z, ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (v x) (secondOrderRemainder (gradientAt ξ) x z) :=
    funext hRx
  rw [hfun, integral_const_mul]
  have sR := integral_integral_swap (f := fun x z : Space =>
    ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (v x) (secondOrderRemainder (gradientAt ξ) x z)) hPR
  rw [sR]
  have e : ∀ z : Space,
      ∫ x, ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (v x) (secondOrderRemainder (gradientAt ξ) x z) = 0 := by
    intro z
    rw [integral_const_mul, integral_inner_remainder_gradField hv hdiv hξ hξc z, mul_zero]
  simp only [e, integral_zero, mul_zero]

end Breakdown
