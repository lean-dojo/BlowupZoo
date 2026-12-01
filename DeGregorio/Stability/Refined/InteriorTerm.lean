/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Boundary
public import DeGregorio.Stability.Refined.PrimitiveBounds
import CAS.ExactTactic

/-!
# The second refined velocity term

Equations (8.16)–(8.19) split the velocity about its two endpoint affine jets.
Weighted Young inequalities and the Hardy–Hilbert primitive estimates
produce the interior density, while the affine jets give `R₂` and `R₃`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 8, equations (8.16) to (8.19).
-/

@[expose] public section

open Filter MeasureTheory Set PDE.Analysis SobolevSpace.Hardy
open scoped Topology NNReal

noncomputable section

namespace DeGregorio.LinearStability.Refined

/-- The left Young inequality in (8.17), with its exact variable denominator. -/
theorem left_young {x v a w : ℝ} (hx : x ≠ 0) :
    v * a * stepLeft x * w ≤
      (225 / 8 : ℝ) * (v / x ^ 3) ^ 2 + (9 / 80 : ℝ) * (v / x ^ 2) ^ 2 +
        a ^ 2 * stepLeft x * w ^ 2 / leftDenominator x := by
  have hQ := leftDenominator_pos hx
  have hsq := sq_nonneg (leftDenominator x * v - 2 * (a * stepLeft x * w))
  have hchi : stepLeft x ^ 2 = stepLeft x := by unfold stepLeft; split <;> norm_num
  have h : v * (a * stepLeft x * w) ≤ leftDenominator x * v ^ 2 / 4 +
      (a * stepLeft x * w) ^ 2 / leftDenominator x := by
    apply (mul_le_mul_iff_right₀ hQ).mp
    rw [mul_add, mul_div_cancel₀ _ hQ.ne']
    nlinarith
  have hden : leftDenominator x * v ^ 2 / 4 =
      (225 / 8 : ℝ) * (v / x ^ 3) ^ 2 + (9 / 80 : ℝ) * (v / x ^ 2) ^ 2 := by
    unfold leftDenominator
    cas
  simpa only [hden, mul_pow, hchi, mul_assoc] using h

/-- The right Young inequality behind (8.19), with `d₆ = 0.03`. -/
theorem right_young {x L v a w : ℝ} (hx : x ≠ L) :
    v * a * stepRight x * w ≤
      (27 / 400 : ℝ) * (v / (x - L) ^ 2) ^ 2 +
        (100 / 27 : ℝ) * ((x - L) ^ 2 * a * stepRight x * w) ^ 2 := by
  have h := two_mul_le_add_mul_sq (a := v / (x - L) ^ 2)
    (b := (x - L) ^ 2 * a * stepRight x * w) (by norm_num : 0 < (27 / 200 : ℝ))
  have heq : (v / (x - L) ^ 2) * ((x - L) ^ 2 * a * stepRight x * w) =
      v * a * stepRight x * w := by field_simp
  rw [mul_assoc (2 : ℝ), heq] at h
  norm_num at h
  linarith

/-- The `T₂` bound of (8.16) to (8.19), for Lipschitz odd vorticity supported in `[-L, L]` with
`ω / x²` square integrable and its normalized Hilbert velocity. The other hypotheses are
integrability of the displayed profile pairings. -/
theorem integral_velocity_AX_le
    {L : ℝ} {omega u AX : ℝ → ℝ} {K : ℝ≥0}
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hsecond : MemLp (fun x ↦ omega x / x ^ 2) 2 volume)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0)
    (hleft : IntegrableOn
      (fun x ↦ (u x - hilbertPV omega 0 * x) * AX x * stepLeft x * omega x) (Ioo 0 L))
    (hright : IntegrableOn
      (fun x ↦ (u x - u L - hilbertPV omega L * (x - L)) * AX x * stepRight x * omega x)
      (Ioo 0 L))
    (hleftDensity : IntegrableOn
      (fun x ↦ AX x ^ 2 * stepLeft x * omega x ^ 2 / leftDenominator x) (Ioo 0 L))
    (hrightDensity : MemLp (fun x ↦ (x - L) ^ 2 * AX x * stepRight x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hR2 : IntegrableOn (fun x ↦ r2 AX x * omega x) (Ioo 0 L))
    (hR3 : IntegrableOn (fun x ↦ r3 L AX x * omega x) (Ioo 0 L)) :
    (∫ x in Ioo 0 L, (-u L / L * x + u x) * AX x * omega x) ≤
      (9 / 2 : ℝ) * (∫ x in Ioo 0 L, (omega x / x ^ 2) ^ 2) +
        (1 / 20 : ℝ) * (∫ x in Ioo 0 L, (omega x / x) ^ 2) +
        (∫ x in Ioo 0 L, AX x ^ 2 * stepLeft x * omega x ^ 2 / leftDenominator x) +
        (3 / 100 : ℝ) * (∫ x in Ioo 0 L,
          (omega x / (x - L)) ^ 2 + (omega x / (x + L)) ^ 2) +
        (100 / 27 : ℝ) * (∫ x in Ioo 0 L, ((x - L) ^ 2 * AX x * stepRight x * omega x) ^ 2) +
        (-u L / L + hilbertPV omega 0) * (∫ x in Ioo 0 L, r2 AX x * omega x) +
        (-u L / L + hilbertPV omega L) * ∫ x in Ioo 0 L, r3 L AX x * omega x := by
  have hc := hasCompactSupport_of_odd hodd hsupport
  let v : ℝ → ℝ := fun x ↦ u x - hilbertPV omega 0 * x
  let w : ℝ → ℝ := fun x ↦ u x - u L - hilbertPV omega L * (x - L)
  have hd := interactionHardyDomain_of_hilbertPV hL homega hc hodd
    (hsupport L le_rfl) hsecond hu hu0
  have hv : ∀ x, HasDerivAt v (hilbertPV omega x - hilbertPV omega 0) x :=
    fun x ↦ (hu x).sub (hasDerivAt_const_mul _)
  have hv0 : v 0 = 0 := by simp only [v, hu0, mul_zero, sub_zero]
  have hq : MemLp (fun x ↦ (hilbertPV omega x - hilbertPV omega 0) / x ^ 1) 2 volume := by
    simpa only [sub_zero, pow_one] using
      (isHilbertPair_div_sub homega hc hodd.map_zero).memLp_right
  have hv4 := memLp_primitive_div_pow (by norm_num : 0 < (1 : ℕ)) hv hv0 hq hL
  have hsum : IntegrableOn (fun x ↦ (225 / 8 : ℝ) * (v x / x ^ 3) ^ 2 +
      (9 / 80 : ℝ) * (v x / x ^ 2) ^ 2) (Ioo 0 L) :=
    (hd.origin_memLp.integrable_sq.const_mul _).add (hv4.integrable_sq.const_mul _)
  have hl : (∫ x in Ioo 0 L, v x * AX x * stepLeft x * omega x) ≤
      (225 / 8 : ℝ) * (∫ x in Ioo 0 L, (v x / x ^ 3) ^ 2) +
        (9 / 80 : ℝ) * (∫ x in Ioo 0 L, (v x / x ^ 2) ^ 2) +
        ∫ x in Ioo 0 L, AX x ^ 2 * stepLeft x * omega x ^ 2 / leftDenominator x := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hd.origin_memLp.integrable_sq.const_mul _)
        (hv4.integrable_sq.const_mul _),
      ← integral_add hsum hleftDensity]
    apply integral_mono_ae hleft (hsum.add hleftDensity)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact left_young hx.1.ne'
  have hr : (∫ x in Ioo 0 L, w x * AX x * stepRight x * omega x) ≤
      (27 / 400 : ℝ) * (∫ x in Ioo 0 L, (w x / (x - L) ^ 2) ^ 2) +
        (100 / 27 : ℝ) * ∫ x in Ioo 0 L, ((x - L) ^ 2 * AX x * stepRight x * omega x) ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hd.right_memLp.integrable_sq.const_mul _)
        (hrightDensity.integrable_sq.const_mul _)]
    apply integral_mono_ae hright
      ((hd.right_memLp.integrable_sq.const_mul _).add (hrightDensity.integrable_sq.const_mul _))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact right_young hx.2.ne
  have h6 := integral_origin_primitive_six_le hL homega hodd hsupport hsecond hu hu0
  have h4 := integral_origin_primitive_four_le hL homega hodd hsupport hu hu0
  have hR := integral_right_primitive_four_le hL homega hodd hsupport hsecond hu hu0
  have hexpand : (∫ x in Ioo 0 L, (-u L / L * x + u x) * AX x * omega x) =
      (∫ x in Ioo 0 L, v x * AX x * stepLeft x * omega x) +
        (∫ x in Ioo 0 L, w x * AX x * stepRight x * omega x) +
        (-u L / L + hilbertPV omega 0) * (∫ x in Ioo 0 L, r2 AX x * omega x) +
        (-u L / L + hilbertPV omega L) * ∫ x in Ioo 0 L, r3 L AX x * omega x := by
    have hs : IntegrableOn (fun x ↦ v x * AX x * stepLeft x * omega x +
        w x * AX x * stepRight x * omega x) (Ioo 0 L) := hleft.add hright
    have hs' : IntegrableOn (fun x ↦ v x * AX x * stepLeft x * omega x +
        w x * AX x * stepRight x * omega x +
        (-u L / L + hilbertPV omega 0) * (r2 AX x * omega x)) (Ioo 0 L) :=
      hs.add (hR2.const_mul _)
    rw [← integral_add hleft hright, ← integral_const_mul, ← integral_add hs (hR2.const_mul _),
      ← integral_const_mul, ← integral_add hs' (hR3.const_mul _)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by dsimp [v, w, r2, r3, stepRight]; field_simp; ring
  rw [hexpand]
  dsimp only [v] at hl
  dsimp only [w] at hr
  linarith

end DeGregorio.LinearStability.Refined
