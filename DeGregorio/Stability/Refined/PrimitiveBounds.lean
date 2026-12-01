/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Spaces.Sobolev.Inequalities.Hardy.BoundarySquares
public import PDE.Analysis.Fourier.HilbertTransform.QuotientBounds
public import DeGregorio.LinearStability.Nonlocal.Coercivity
import CAS.ExactTactic

/-!
# Primitive estimates for supplementary Section 8

The sharp Hardy constants are applied to the principal-value velocity. Quotient
Hilbert pairs give the derivative norms, and primitive Hardy theory gives
all singular domains and endpoint fluxes. Global C¹ vorticity is not required.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 8, equations (8.17) to (8.20).
-/

@[expose] public section

open Filter MeasureTheory Set PDE.Analysis SobolevSpace.Hardy
open scoped Topology NNReal

noncomputable section

namespace DeGregorio.LinearStability.Refined

/-- The origin `4/25` bound used in (8.17), with the Hilbert velocity. -/
theorem integral_origin_primitive_six_le
    {L : ℝ} {omega u : ℝ → ℝ} {K : ℝ≥0}
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hsecond : MemLp (fun x ↦ omega x / x ^ 2) 2 volume)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0) :
    (∫ x in Ioo 0 L, ((u x - hilbertPV omega 0 * x) / x ^ 3) ^ 2) ≤
      (4 / 25 : ℝ) * ∫ x in Ioo 0 L, (omega x / x ^ 2) ^ 2 := by
  have hc := hasCompactSupport_of_odd hodd hsupport
  have hd := interactionHardyDomain_of_hilbertPV hL homega hc hodd
    (hsupport L le_rfl) hsecond hu hu0
  have hv : ∀ x, HasDerivAt (fun y ↦ u y - hilbertPV omega 0 * y)
      (hilbertPV omega x - hilbertPV omega 0) x :=
    fun x ↦ (hu x).sub (hasDerivAt_const_mul _)
  have hh := integral_weighted_hardy_four_twentyfifths hL (fun x _ ↦ hv x)
    ((isHilbertPair_div_sq homega hc hodd hsecond).memLp_right.restrict _)
    hd.origin_memLp hd.origin_trace ((hv L).continuousAt.tendsto.mono_left inf_le_left)
  have hn := integral_origin_divided_difference_sq_le homega hc hodd hsupport hsecond
  have hb : 0 ≤ 2 * (u L - hilbertPV omega 0 * L) ^ 2 / (5 * L ^ 5) := by positivity
  linarith

/-- The second origin term in (8.17) uses `4/9` and only one quotient. -/
theorem integral_origin_primitive_four_le
    {L : ℝ} {omega u : ℝ → ℝ} {K : ℝ≥0}
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0) :
    (∫ x in Ioo 0 L, ((u x - hilbertPV omega 0 * x) / x ^ 2) ^ 2) ≤
      (4 / 9 : ℝ) * ∫ x in Ioo 0 L, (omega x / x) ^ 2 := by
  have hc := hasCompactSupport_of_odd hodd hsupport
  let v : ℝ → ℝ := fun x ↦ u x - hilbertPV omega 0 * x
  let vX : ℝ → ℝ := fun x ↦ hilbertPV omega x - hilbertPV omega 0
  have hv : ∀ x, HasDerivAt v (vX x) x :=
    fun x ↦ (hu x).sub (hasDerivAt_const_mul _)
  have hv0 : v 0 = 0 := by simp only [v, hu0, mul_zero, sub_zero]
  have hq : MemLp (fun x ↦ vX x / x ^ 1) 2 volume := by
    simpa only [sub_zero, pow_one, vX] using
      (isHilbertPair_div_sub homega hc hodd.map_zero).memLp_right
  have hb := memLp_primitive_div_pow (by norm_num : 0 < (1 : ℕ)) hv hv0 hq hL
  have ht := tendsto_primitive_sq_div_pow_zero 1 hv hv0 hq
  have hh := integral_weighted_hardy_four_ninths hL (fun x _ ↦ hv x)
    (by simpa only [pow_one] using hq.restrict (Ioo 0 L)) hb ht
    ((hv L).continuousAt.tendsto.mono_left inf_le_left)
  have hn := integral_origin_first_quotient_sq_le homega hc hodd hsupport
  have hnonneg : 0 ≤ 2 * v L ^ 2 / (3 * L ^ 3) := by positivity
  simp only [div_pow, ← pow_mul] at hn ⊢
  dsimp only [v] at hh hnonneg
  linarith

/-- The right term in (8.19), from the reflected Hardy inequality and the
translated Hilbert pair. Both reflected endpoint weights are retained. -/
theorem integral_right_primitive_four_le
    {L : ℝ} {omega u : ℝ → ℝ} {K : ℝ≥0}
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hsecond : MemLp (fun x ↦ omega x / x ^ 2) 2 volume)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0) :
    (∫ x in Ioo 0 L,
      ((u x - u L - hilbertPV omega L * (x - L)) / (x - L) ^ 2) ^ 2) ≤
      (4 / 9 : ℝ) * ∫ x in Ioo 0 L,
        (omega x / (x - L)) ^ 2 + (omega x / (x + L)) ^ 2 := by
  have hc := hasCompactSupport_of_odd hodd hsupport
  have hd := interactionHardyDomain_of_hilbertPV hL homega hc hodd
    (hsupport L le_rfl) hsecond hu hu0
  have hv : ∀ x, HasDerivAt (fun y ↦ u y - u L - hilbertPV omega L * (y - L))
      (hilbertPV omega x - hilbertPV omega L) x := by
    intro x
    simpa only [mul_one, id_eq] using ((hu x).sub_const (u L)).fun_sub
      (((hasDerivAt_id x).sub_const L).const_mul (hilbertPV omega L))
  have hh := integral_weighted_hardy_right_four_ninths hL (fun x _ ↦ hv x)
    ((isHilbertPair_div_sub homega hc (hsupport L le_rfl)).memLp_right.restrict _)
    hd.right_memLp ((hv 0).continuousAt.tendsto.mono_left inf_le_left) hd.right_trace
  have hnormal : u L = -(-u L / L) * L := by field_simp
  have hn := integral_right_divided_difference_sq_le hL homega hc hodd hsupport hu hu0 hnormal
  rw [integral_div_sub_sq_eq_Ioo homega hc hodd hsupport] at hn
  have hb : 0 ≤ 2 * (u 0 - u L - hilbertPV omega L * (0 - L)) ^ 2 / (3 * L ^ 3) := by
    positivity
  have hc' : 0 ≤ 3 / (7 * L) * (-u L / L + hilbertPV omega L) ^ 2 := by positivity
  linarith

/-- The exact supplementary (8.20) contribution, derived from the normalized
origin jet and the weighted derivative norm. -/
theorem hardy_derivative_reserve_nonneg
    {L : ℝ} {omega omegaX : ℝ → ℝ} {K : ℝ≥0}
    (hL : 0 < L) (homega : LipschitzWith K omega) (hc : HasCompactSupport omega)
    (hodd : Function.Odd omega) (hregular : ContDiffAt ℝ 2 omega 0)
    (hderivzero : deriv omega 0 = 0)
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt omega (omegaX x) x)
    (hq : MemLp (fun x ↦ omegaX x / x) 2 (volume.restrict (Ioo 0 L))) :
    0 ≤ (10 / 9 : ℝ) * (∫ x in Ioo 0 L, (omegaX x / x) ^ 2) -
      (5 / 2 : ℝ) * ∫ x in Ioo 0 L, (omega x / x ^ 2) ^ 2 := by
  have hsecond := Calculus.memLp_div_sq_of_contDiffAt homega.continuous hc
    hregular hodd.map_zero hderivzero 2
  have h := weighted_hardy_damping_nonneg hL (by norm_num : 0 ≤ (5 / 2 : ℝ)) hd hq
    (hsecond.restrict _)
    (Calculus.tendsto_origin_hardy_flux_of_contDiffAt hregular hodd.map_zero hderivzero)
    ((homega.continuous.continuousAt (x := L)).tendsto.mono_left inf_le_left)
  simpa only [div_pow, ← pow_mul, show (4 : ℝ) * (5 / 2) / 9 = 10 / 9 by cas] using h

end DeGregorio.LinearStability.Refined
