/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.VelocityDifference
public import EulerBlowup.Boundary.Stability.TwoPointTendency
public import BoussinesqBlowup.Boundary.Analysis.HolderWeightRates

/-!
# The transport of the Hölder weights by the velocity difference

## Motivation

The Hölder components of the energy are weighted functions `W₁ⱼ ψⱼ`, and a velocity
transports the weight `ψⱼ` as well as the function. The Euler and the Boussinesq transport
velocities differ. Is the transport of the weight by their difference small in the two-point
estimate, although `ψⱼ` is singular at the origin? (step 4 of the Euler outline, the
comparison of Part I, Section 6.4.9; question `bb-euler`)

## The idea

In the two-point estimate of the Hölder component `J = W₁ⱼ ψⱼ`, the Euler and the Boussinesq
transport velocities differ on the active disc by the velocity difference `Δv`, which
transports the Hölder weight: the term `δ(T J) gⱼ` with `T = ψⱼ⁻¹ Δv·∇ψⱼ`
(`holderWeightTransport`). This module proves the field `transport` of `TwoPointComparisons`:
`μ_{h,j} |T(x) J(x) - T(z) J(z)| gⱼ(x - z) ≤ K σ` on the pairs of the active disc.

The weight `ψⱼ` is radial, so `T = Σₗ Aₗ Δvₗ` with the rates `Aₗ = Γ xₗ/|x|²` of the mean
degree `Γ` (`CAS.Numerics.radialRate`), and `∂ₘAₗ = (V - 2Γ) xₘ xₗ/|x|⁴ + Γ δₘₗ/|x|²` with the
degree variance `V`. For `ψⱼ` the exponents lie in `[-5/2, 1/6]`, so `|Γ| ≤ 5/2` and
`0 ≤ V ≤ 25/4`. With `|Δvₗ| ≤ ε xₗ` and `|∂Δv| ≤ ε` (`ε = K σ`): `|T| ≤ (5/2) ε` and
`|∂T| ≤ 33 ε/|x|`. Write `T(x)J(x) - T(z)J(z) = T(x)(J(x) - J(z)) + (T(x) - T(z)) J(z)`; the
first part is within `(5/2) ε` times the Hölder seminorm of `E_{4,m}`. For the second,
`|J(z)| ≲ |z|^{1/2}` (`|W₁ⱼ| φⱼ ≤ E_*` with `ψⱼ ≤ 3 |z|^{1/2} φⱼ` inside the unit circle, and
`|W₁ⱼ| ψⱼ ≲ E_*` outside), `gⱼ(h) ≤ Gⱼ |h|^{-1/2}`, and either `|h| ≤ |z|/2`, where the
segment stays beyond `|z|/2` and `|T(x) - T(z)| ≤ 132 ε |h|/|z|`, or `|h| > |z|/2`, where
`|T(x) - T(z)| ≤ 5 ε`.

## Main results

* `exists_transportComparison`: the field `transport` of `TwoPointComparisons`, for
  `γ ≤ 1/32`, with `K ≥ 0` and `ν₁ ≥ 1` chosen before `ν`, `δ`, the history and the time (all
  profiles with `P.Spec`, all data and budgets with the bundle `Certificates P D B`, all `b`
  with `ModeVorticityCertificates D b`).
* `holderWeightTransport_eq_sum`: `T = Σₗ Aₗ Uₗ` on the quadrant (all fields `U`).
* `abs_holderWeightTransport_sub_le`: for a `C¹` field `V` with `|Vₗ| ≤ ε xₗ` and `|∂Vₗ| ≤ ε`
  on the quadrant inside a radius, `|T_V(x) - T_V(z)| ≤ 132 ε |x - z|/|z|` if
  `|x - z| ≤ |z|/2`; `abs_partialDeriv_transportSum_le`: `|∂ₘ(Σₗ Aₗ Vₗ)(w)| ≤ 33 ε/|w|`.
* `abs_radialDegree_holder_le`: `|Γ| ≤ 5/2` and `0 ≤ V ≤ 25/4` for the Hölder weights.
* `holderWeight_le_mul_sqrt_mul_decayWeight`: `ψⱼ ≤ 3 |x|^{1/2} φⱼ` inside the unit circle;
  `SplitHistory.abs_remainder_mul_holderWeight_le_sqrt`:
  `|W₁ⱼ ψⱼ|(x) ≤ (3 E_* + 600 E_* Σ μ_{g,i}⁻¹) |x|^{1/2}` at a time with `E_{4,m} ≤ E_*`, for
  `ν ≥ 3`.

## Relations

The bound of the velocity difference is `exists_velocityDifference_le`
(`VelocityDifference.lean`), and the bound of `W₁` in the Hölder weights is
`SplitHistory.abs_remainder_mul_holderWeight_le` (`TwoPointTendency.lean`). The transport
`holderWeightTransport` is defined in
`BoussinesqBlowup/Boundary/Stability/HolderEstimate.lean`; the Hölder weights are radial
weights by `BoussinesqBlowup/Boundary/Analysis/HolderWeightRates.lean`, and the mean
degree and the degree variance of a radial weight are definitions of PDEAtlas.

`exists_twoPointComparisons` (`InnerInputs.lean`) uses `exists_transportComparison` for the
field `transport`. `FarXiLinear.lean` and `FarXiVelocity.lean` use
`abs_holderWeightTransport_sub_le`.

## What stays open

Nothing in this module beyond its hypotheses: `P.Spec`, the bundle and
`ModeVorticityCertificates D b`. The constants `K` and `ν₁` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.106b), Section 6.4.9;
  Supplementary material I, (8.14).
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE IncompressibleFlow
open CAS.Numerics
open scoped Topology ENNReal

set_option linter.missingDocs true

/-! ### The mean degree and the degree variance of the Hölder weights -/

/-- Moments of a list of terms with nonnegative coefficients and exponents in `[-K, K]`:
`|M_b| ≤ K M₁` and `M_{b²} ≤ K² M₁`. -/
private theorem abs_radialMoment_le {ts : List AxialTerm} {K : ℚ}
    (h : ∀ t ∈ ts, 0 ≤ t.coeff ∧ |t.radial| ≤ K) {R : ℝ} (hR : 0 ≤ R) :
    |radialMoment ts AxialTerm.radial R| ≤ K * radialMoment ts 1 R ∧
      radialMoment ts (fun t ↦ t.radial * t.radial) R ≤ K ^ 2 * radialMoment ts 1 R := by
  induction ts with
  | nil => simp [radialMoment]
  | cons t ts ih =>
    have ht := h t (by simp)
    obtain ⟨ih1, ih2⟩ := ih fun s hs ↦ h s (List.mem_cons_of_mem _ hs)
    rw [radialMoment_cons, radialMoment_cons, radialMoment_cons]
    have hc : (0 : ℝ) ≤ t.coeff := by exact_mod_cast ht.1
    have hb : |(t.radial : ℝ)| ≤ K := by exact_mod_cast ht.2
    have hp : 0 ≤ R ^ ((t.radial : ℝ) / 2) := Real.rpow_nonneg hR _
    have hK : (0 : ℝ) ≤ K := (abs_nonneg _).trans hb
    have hb2 : (t.radial : ℝ) * t.radial ≤ (K : ℝ) ^ 2 := by
      have := abs_le.1 hb
      nlinarith [abs_nonneg (t.radial : ℝ), sq_abs (t.radial : ℝ)]
    simp only [Pi.one_apply, Rat.cast_one, one_mul, Rat.cast_mul]
    constructor
    · calc |(t.radial : ℝ) * t.coeff * R ^ ((t.radial : ℝ) / 2) +
            radialMoment ts AxialTerm.radial R|
          ≤ |(t.radial : ℝ)| * t.coeff * R ^ ((t.radial : ℝ) / 2) +
              |radialMoment ts AxialTerm.radial R| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hp]
        _ ≤ K * t.coeff * R ^ ((t.radial : ℝ) / 2) + K * radialMoment ts 1 R := by
            gcongr
        _ = K * (t.coeff * R ^ ((t.radial : ℝ) / 2) + radialMoment ts 1 R) := by ring
    · calc (t.radial : ℝ) * t.radial * t.coeff * R ^ ((t.radial : ℝ) / 2) +
            radialMoment ts (fun t ↦ t.radial * t.radial) R
          ≤ (K : ℝ) ^ 2 * t.coeff * R ^ ((t.radial : ℝ) / 2) + K ^ 2 * radialMoment ts 1 R := by
            gcongr
        _ = (K : ℝ) ^ 2 * (t.coeff * R ^ ((t.radial : ℝ) / 2) + radialMoment ts 1 R) := by ring

/-- The exponents of the Hölder weights lie in `[-5/2, 5/2]`, with nonnegative coefficients. -/
private theorem holderTerms_bound (j : Fin 3) :
    ∀ t ∈ (Weights.holder j).terms, 0 ≤ t.coeff ∧ |t.radial| ≤ 5 / 2 := by
  fin_cases j <;> decide +kernel

/-- **The mean degree and the degree variance of `ψⱼ`**: `|Γ| ≤ 5/2` and `0 ≤ V ≤ 25/4`. -/
theorem abs_radialDegree_holder_le (j : Fin 3) {R : ℝ} (hR : 0 < R) :
    |radialDegree (Weights.holder j).terms R| ≤ 5 / 2 ∧
      0 ≤ radialVariance (Weights.holder j).terms R ∧
      radialVariance (Weights.holder j).terms R ≤ 25 / 4 := by
  have hM := (Weights.holder_isRadialWeight j).moment_pos hR
  obtain ⟨h1, h2⟩ := abs_radialMoment_le (holderTerms_bound j) hR.le
  have hΓ : |radialDegree (Weights.holder j).terms R| ≤ 5 / 2 := by
    simp only [radialDegree, radialMean]
    rw [abs_div, abs_of_pos hM, div_le_iff₀ hM]
    push_cast at h1
    linarith
  refine ⟨hΓ, radialVariance_nonneg (Weights.holder j).nonneg hR hM, ?_⟩
  have hb2 : radialMean (Weights.holder j).terms (fun t ↦ t.radial * t.radial) R ≤ 25 / 4 := by
    simp only [radialMean]
    rw [div_le_iff₀ hM]
    push_cast at h2
    linarith
  simp only [radialVariance]
  nlinarith [sq_nonneg (radialDegree (Weights.holder j).terms R)]

/-! ### The weight transport as a sum of rates -/

/-- **The weight transport by a field `U` on the quadrant**: `T_U(ψⱼ) = Σₗ Aₗ Uₗ` with the rates
`Aₗ = ∂ₗψⱼ/ψⱼ = Γ xₗ/|x|²` of the radial weight. -/
theorem holderWeightTransport_eq_sum (j : Fin 3) (U : ℝ^2 → ℝ^2) {x : ℝ^2} (hx : x ∈ quadrant) :
    holderWeightTransport j U x =
      ∑ l, radialRate (Weights.holder j).terms l x * U x l := by
  have hψ := holderWeight_pos j (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hx)
  have hA : ∀ l : Fin 2, (∂[l] (holderWeight j)) x / holderWeight j x =
      radialRate (Weights.holder j).terms l x := fun l ↦ by
    rw [← weightRateCoefficient_eq j l hx, weightRateCoefficient,
      partialDerivWithin_of_mem_nhds l (setOf_nonneg_mem_nhds hx)]
  rw [holderWeightTransport, fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two,
    Fin.sum_univ_two, ← hA 0, ← hA 1]
  field_simp


/-- One term of the derivative of `Σₗ Aₗ Vₗ`: with `|u|, |v|, |d| ≤ 1`, `|c|, |a| ≤ ε`,
`|Γ| ≤ 5/2` and `0 ≤ V ≤ 25/4`, `|((V - 2Γ) u v + Γ d) c + Γ v a| ≤ (65/4) ε`. -/
private theorem abs_rateTerm_le {Vv Γ u v d c a ε : ℝ} (hΓ : |Γ| ≤ 5 / 2) (hV0 : 0 ≤ Vv)
    (hV1 : Vv ≤ 25 / 4) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hd : |d| ≤ 1) (hc : |c| ≤ ε)
    (ha : |a| ≤ ε) :
    |((Vv - 2 * Γ) * u * v + Γ * d) * c + Γ * v * a| ≤ 65 / 4 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hc
  have hX : |Vv - 2 * Γ| ≤ 45 / 4 := by
    have := abs_sub (Vv) (2 * Γ)
    rw [abs_of_nonneg hV0, abs_mul, abs_two] at this
    linarith
  have huv : |u| * |v| ≤ 1 := by nlinarith [abs_nonneg u, abs_nonneg v]
  have h1 : |(Vv - 2 * Γ) * u * v + Γ * d| ≤ 45 / 4 + 5 / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have e1 : |Vv - 2 * Γ| * |u| * |v| ≤ 45 / 4 := by
      calc |Vv - 2 * Γ| * |u| * |v| = |Vv - 2 * Γ| * (|u| * |v|) := by ring
        _ ≤ 45 / 4 * 1 := mul_le_mul hX huv (by positivity) (by norm_num)
        _ = 45 / 4 := by ring
    have e2 : |Γ| * |d| ≤ 5 / 2 := by
      calc |Γ| * |d| ≤ 5 / 2 * 1 := mul_le_mul hΓ hd (abs_nonneg _) (by norm_num)
        _ = 5 / 2 := by ring
    linarith
  have h2 : |Γ * v * a| ≤ 5 / 2 * ε := by
    rw [abs_mul, abs_mul]
    calc |Γ| * |v| * |a| ≤ 5 / 2 * 1 * ε := by
          gcongr
      _ = 5 / 2 * ε := by ring
  calc |((Vv - 2 * Γ) * u * v + Γ * d) * c + Γ * v * a|
      ≤ |(Vv - 2 * Γ) * u * v + Γ * d| * |c| + |Γ * v * a| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ (45 / 4 + 5 / 2) * ε + 5 / 2 * ε := by
        gcongr
    _ = 65 / 4 * ε := by ring

/-- **The derivative of the weight transport by a small field**: at a point `w` of the quadrant
where `V` is `C¹`, `|Vₗ(w)| ≤ ε wₗ` and `|∂ₖVₗ(w)| ≤ ε`, the function `Σₗ Aₗ Vₗ` is
differentiable and `|∂ₘ(Σₗ Aₗ Vₗ)(w)| ≤ 33 ε/|w|`. -/
theorem abs_partialDeriv_transportSum_le (j : Fin 3) {V : ℝ^2 → ℝ^2} {w : ℝ^2}
    (hw : w ∈ quadrant) {ε : ℝ} (hV : ContDiffAt ℝ 1 V w) (h0 : |V w 0| ≤ ε * w 0)
    (h1 : |V w 1| ≤ ε * w 1) (hd : ∀ k l : Fin 2, |(∂[k] fun y ↦ V y l) w| ≤ ε) (m : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ ∑ l, radialRate (Weights.holder j).terms l y * V y l) w ∧
      |(∂[m] fun y ↦ ∑ l, radialRate (Weights.holder j).terms l y * V y l) w| ≤
        33 * ε / ‖w‖ := by
  have hr : 0 < ‖w‖ := norm_pos_iff.2 (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hw)
  have hR : 0 < ‖w‖ ^ 2 := by positivity
  have hM := (Weights.holder_isRadialWeight j).moment_pos hR
  obtain ⟨hΓ, hV0, hV1⟩ := abs_radialDegree_holder_le j hR
  have hε : 0 ≤ ε := by
    by_contra hneg
    have : ε * w 0 < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hw.1
    linarith [abs_nonneg (V w 0)]
  have hVl : ∀ l : Fin 2, DifferentiableAt ℝ (fun y ↦ V y l) w := fun l ↦
    (EuclideanSpace.proj l : ℝ^2 →L[ℝ] ℝ).differentiableAt.comp w
      (hV.differentiableAt one_ne_zero)
  have hwl : ∀ l : Fin 2, |w l| ≤ ‖w‖ := fun l ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w l
  have hVb : ∀ l : Fin 2, |V w l| ≤ ε * ‖w‖ := fun l ↦ by
    have h' : |V w l| ≤ ε * w l := by fin_cases l; exacts [h0, h1]
    exact h'.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hwl l)) hε)
  have hA := fun k l ↦ partialDeriv_radialRate (ts := (Weights.holder j).terms) hR hM k l
  have e : (fun y ↦ ∑ l, radialRate (Weights.holder j).terms l y * V y l) = fun y ↦
      radialRate (Weights.holder j).terms 0 y * V y 0 +
        radialRate (Weights.holder j).terms 1 y * V y 1 := by
    funext y; rw [Fin.sum_univ_two]
  have hp : ∀ l, DifferentiableAt ℝ (fun y ↦ radialRate (Weights.holder j).terms l y * V y l) w :=
    fun l ↦ (hA 0 l).1.mul (hVl l)
  refine ⟨by rw [e]; exact (hp 0).add (hp 1), ?_⟩
  rw [e, partialDeriv_add (hp 0) (hp 1), partialDeriv_mul (hA m 0).1 (hVl 0),
    partialDeriv_mul (hA m 1).1 (hVl 1), (hA m 0).2, (hA m 1).2]
  set Γ := radialDegree (Weights.holder j).terms (‖w‖ ^ 2) with hΓdef
  set Vv := radialVariance (Weights.holder j).terms (‖w‖ ^ 2) with hVvdef
  have key : ∀ l : Fin 2,
      |(2 * ((Vv - 2 * Γ) / (2 * (‖w‖ ^ 2) ^ 2)) * w m * w l +
          Γ / ‖w‖ ^ 2 * (if m = l then 1 else 0)) * V w l +
        radialRate (Weights.holder j).terms l w * (∂[m] fun y ↦ V y l) w| ≤
        65 / 4 * ε / ‖w‖ := by
    intro l
    have er : radialRate (Weights.holder j).terms l w = Γ / ‖w‖ ^ 2 * w l := rfl
    rw [er]
    have hexp : (2 * ((Vv - 2 * Γ) / (2 * (‖w‖ ^ 2) ^ 2)) * w m * w l +
          Γ / ‖w‖ ^ 2 * (if m = l then 1 else 0)) * V w l +
        Γ / ‖w‖ ^ 2 * w l * (∂[m] fun y ↦ V y l) w =
        (((Vv - 2 * Γ) * (w m / ‖w‖) * (w l / ‖w‖) + Γ * (if m = l then 1 else 0)) *
            (V w l / ‖w‖) + Γ * (w l / ‖w‖) * (∂[m] fun y ↦ V y l) w) / ‖w‖ := by
      field_simp
    rw [hexp, abs_div, abs_of_pos hr, div_le_div_iff_of_pos_right hr]
    refine abs_rateTerm_le hΓ hV0 hV1 ?_ ?_ ?_ ?_ (hd m l)
    · rw [abs_div, abs_of_pos hr, div_le_one hr]; exact hwl m
    · rw [abs_div, abs_of_pos hr, div_le_one hr]; exact hwl l
    · split_ifs <;> simp
    · rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; exact hVb l
  have k0 := key 0
  have k1 := key 1
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 65 / 4 * ε / ‖w‖ + 65 / 4 * ε / ‖w‖ := add_le_add k0 k1
    _ ≤ 33 * ε / ‖w‖ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hr.le


/-- **The increment of the weight transport on comparable radii**: if on `quadrant ∩ B(0, R)` the
field `V` is `C¹` with `|Vₗ| ≤ ε xₗ` and `|∂Vₗ| ≤ ε`, then for `x`, `z` there with
`|x - z| ≤ |z|/2`, `|T_V(x) - T_V(z)| ≤ 132 ε |x - z|/|z|`: on the segment `|w| ≥ |z|/2` and
`|∂(Σₗ Aₗ Vₗ)(w)| ≤ 33 ε/|w|`. -/
theorem abs_holderWeightTransport_sub_le (j : Fin 3) {V : ℝ^2 → ℝ^2} {R ε : ℝ}
    (hV : ∀ y ∈ quadrant, ‖y‖ < R → ContDiffAt ℝ 1 V y ∧
      (|V y 0| ≤ ε * y 0 ∧ |V y 1| ≤ ε * y 1) ∧ ∀ k l : Fin 2, |(∂[k] fun y ↦ V y l) y| ≤ ε)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxR : ‖x‖ < R) (hzR : ‖z‖ < R)
    (hxz : ‖x - z‖ ≤ ‖z‖ / 2) :
    |holderWeightTransport j V x - holderWeightTransport j V z| ≤ 132 * ε * ‖x - z‖ / ‖z‖ := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hz)
  set f : ℝ^2 → ℝ := fun y ↦ ∑ l, radialRate (Weights.holder j).terms l y * V y l with hfdef
  rw [holderWeightTransport_eq_sum j V hx, holderWeightTransport_eq_sum j V hz]
  change |f x - f z| ≤ _
  -- the segment from `z` to `x` stays in the quadrant, inside `R` and beyond `|z|/2`
  have hseg : ∀ w ∈ segment ℝ z x, w ∈ quadrant ∧ ‖w‖ < R ∧ ‖z‖ / 2 ≤ ‖w‖ := by
    intro w hw
    have hq := Boussinesq.BoundaryBlowup.convex_quadrant.segment_subset hz hx hw
    have hb := (convex_closedBall (0 : ℝ^2) (max ‖x‖ ‖z‖)).segment_subset
      (by simp) (by simp) hw
    have hc := (convex_closedBall z ‖x - z‖).segment_subset (Metric.mem_closedBall_self
      (norm_nonneg _)) (by rw [Metric.mem_closedBall, dist_eq_norm]) hw
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    rw [Metric.mem_closedBall, dist_eq_norm] at hc
    refine ⟨hq, hb.trans_lt (max_lt hxR hzR), ?_⟩
    have := norm_sub_norm_le z w
    rw [norm_sub_rev] at this
    linarith
  have hε : 0 ≤ ε := by
    obtain ⟨-, ⟨h0, -⟩, -⟩ := hV z hz hzR
    by_contra hneg
    have : ε * z 0 < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hz.1
    linarith [abs_nonneg (V z 0)]
  -- on the segment the sum of the rates is differentiable, with gradient at most `132 ε/|z|`
  have hd : ∀ w ∈ segment ℝ z x, DifferentiableAt ℝ f w := fun w hw ↦ by
    obtain ⟨hwq, hwR, -⟩ := hseg w hw
    obtain ⟨hc, ⟨h0, h1⟩, hdV⟩ := hV w hwq hwR
    exact (abs_partialDeriv_transportSum_le j hwq hc h0 h1 hdV 0).1
  have hb : ∀ w ∈ segment ℝ z x, ‖fderiv ℝ f w‖ ≤ 132 * ε / ‖z‖ := fun w hw ↦ by
    obtain ⟨hwq, hwR, hwz⟩ := hseg w hw
    obtain ⟨hc, ⟨h0, h1⟩, hdV⟩ := hV w hwq hwR
    have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hwz
    have e0 := (abs_partialDeriv_transportSum_le j hwq hc h0 h1 hdV 0).2
    have e1 := (abs_partialDeriv_transportSum_le j hwq hc h0 h1 hdV 1).2
    refine (norm_fderiv_le_sum_norm_partialDeriv f w).trans ?_
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    have h33 : 33 * ε / ‖w‖ ≤ 66 * ε / ‖z‖ := by
      rw [div_le_div_iff₀ hw0 hz0]
      nlinarith
    calc |(∂[(0 : Fin 2)] f) w| + |(∂[(1 : Fin 2)] f) w|
        ≤ 33 * ε / ‖w‖ + 33 * ε / ‖w‖ := add_le_add e0 e1
      _ ≤ 66 * ε / ‖z‖ + 66 * ε / ‖z‖ := add_le_add h33 h33
      _ = 132 * ε / ‖z‖ := by ring
  -- the mean value inequality on the segment
  have h := (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le hd hb
    (left_mem_segment ℝ z x) (right_mem_segment ℝ z x)
  rw [Real.norm_eq_abs] at h
  calc |f x - f z| ≤ 132 * ε / ‖z‖ * ‖x - z‖ := h
    _ = 132 * ε * ‖x - z‖ / ‖z‖ := by ring

/-! ### The weighted components near the origin -/

/-- **The Hölder weights against `|x|^{1/2}` times the decaying weights** inside the unit circle:
`ψⱼ ≤ 3 |x|^{1/2} φⱼ`, from `ψⱼ ≤ (Σ coefficients) |x|^{e_min}` and
`φⱼ ≥ |x₀|^{-1/2} p₁ |x|^{e₁} ≥ p₁ |x|^{e₁ - 1/2}`, `e₁ = e_min - 2/5, e_min`. -/
theorem holderWeight_le_mul_sqrt_mul_decayWeight (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant)
    (h1 : ‖x‖ ≤ 1) : holderWeight j x ≤ 3 * √‖x‖ * decayWeight j x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hx)
  have mono : ∀ a b : ℝ, a ≤ b → ‖x‖ ^ b ≤ ‖x‖ ^ a := fun a b hab ↦
    Real.rpow_le_rpow_of_exponent_ge hr h1 hab
  have hpos : ∀ a : ℝ, 0 ≤ ‖x‖ ^ a := fun a ↦ Real.rpow_nonneg hr.le a
  have hx0 : 0 < |x 0| := abs_pos.2 hx.1.ne'
  have hx0r : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have hax : ‖x‖ ^ (-(1 / 2) : ℝ) ≤ |x 0| ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hx0 hx0r (by norm_num)
  have hmul : ∀ a b : ℝ, ‖x‖ ^ a * ‖x‖ ^ b = ‖x‖ ^ (a + b) := fun a b ↦
    (Real.rpow_add hr a b).symm
  have hA0 : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have hs : √‖x‖ = ‖x‖ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  rw [hs]
  have hsa := hmul (1 / 2) (-(1 / 2))
  have h0 : ‖x‖ ^ (0 : ℝ) = 1 := Real.rpow_zero _
  have hsx : ‖x‖ ^ (1 / 2 : ℝ) * |x 0| ^ (-(1 / 2) : ℝ) ≥ 1 := by
    have := mul_le_mul_of_nonneg_left hax (hpos (1 / 2))
    rw [hsa] at this
    norm_num at this ⊢
    linarith
  fin_cases j
  · have hψ : holderWeight 0 x =
        ‖x‖ ^ (-2 : ℝ) + 1 / 2 * ‖x‖ ^ (-1 : ℝ) + 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ) := by
      simp [holderWeight, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]
      norm_num
    have hd : decayWeight 0 x = |x 0| ^ (-(1 / 2) : ℝ) *
        (‖x‖ ^ (-(12 / 5) : ℝ) + 3 / 5 * ‖x‖ ^ (-(1 / 2) : ℝ)) +
          3 / 10 * ‖x‖ ^ (-(1 / 6) : ℝ) := by
      simp [decayWeight, Fin.sum_univ_three, Fin.sum_univ_two, decayCoeff, decayExponent]
      norm_num
    simp only [Fin.zero_eta]
    rw [hψ, hd]
    have e1 := mono (-2) (-1) (by norm_num)
    have e2 := mono (-2) (-(1 / 6)) (by norm_num)
    have e4 := mono (-(12 / 5)) (-2) (by norm_num)
    have key : ‖x‖ ^ (-(12 / 5) : ℝ) ≤
        ‖x‖ ^ (1 / 2 : ℝ) * (|x 0| ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(12 / 5) : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤
        ‖x‖ ^ (1 / 2 : ℝ) * |x 0| ^ (-(1 / 2) : ℝ) from hsx) (hpos (-(12 / 5)))
      calc ‖x‖ ^ (-(12 / 5) : ℝ) = 1 * ‖x‖ ^ (-(12 / 5) : ℝ) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    nlinarith [hpos (-2), hpos (-1), hpos (-(1 / 6)), hpos (-(1 / 2)), hpos (1 / 2),
      mul_nonneg hA0 (hpos (-(1 / 2))), mul_nonneg hA0 (hpos (-(12 / 5))),
      mul_nonneg (hpos (1 / 2)) (mul_nonneg hA0 (hpos (-(1 / 2)))),
      mul_nonneg (hpos (1 / 2)) (hpos (-(1 / 6)))]
  · have hψ : holderWeight 1 x = 46 / 100 * ‖x‖ ^ (-(5 / 2) : ℝ) + 49 / 200 * ‖x‖ ^ (-1 : ℝ) +
        3 / 10 * ‖x‖ ^ (-(1 / 2) : ℝ) + 14 / 125 * ‖x‖ ^ (1 / 6 : ℝ) := by
      simp [holderWeight, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]
      norm_num
    have hd : decayWeight 1 x = |x 0| ^ (-(1 / 2) : ℝ) *
        (42 / 100 * (917 / 1000) * ‖x‖ ^ (-(5 / 2) : ℝ) +
          144 / 1000 * (917 / 1000) * ‖x‖ ^ (-(3 / 2) : ℝ) +
          198 / 1000 * (917 / 1000) * ‖x‖ ^ (-(1 / 6) : ℝ)) +
        (172 / 1000 * (917 / 1000) * ‖x‖ ^ (-(1 / 4) : ℝ) +
          383 / 10000 * (917 / 1000) * ‖x‖ ^ (1 / 7 : ℝ)) := by
      simp [decayWeight, Fin.sum_univ_three, Fin.sum_univ_two, decayCoeff, decayExponent]
      norm_num
    simp only [Fin.mk_one]
    rw [hψ, hd]
    have e1 := mono (-(5 / 2)) (-1) (by norm_num)
    have e2 := mono (-(5 / 2)) (-(1 / 2)) (by norm_num)
    have e2' := mono (-(5 / 2)) (1 / 6) (by norm_num)
    have key : ‖x‖ ^ (-(5 / 2) : ℝ) ≤
        ‖x‖ ^ (1 / 2 : ℝ) * (|x 0| ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(5 / 2) : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤
        ‖x‖ ^ (1 / 2 : ℝ) * |x 0| ^ (-(1 / 2) : ℝ) from hsx) (hpos (-(5 / 2)))
      calc ‖x‖ ^ (-(5 / 2) : ℝ) = 1 * ‖x‖ ^ (-(5 / 2) : ℝ) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    nlinarith [hpos (-(5 / 2)), hpos (-1), hpos (-(1 / 2)), hpos (1 / 6), hpos (-(3 / 2)),
      hpos (-(1 / 6)), hpos (-(1 / 4)), hpos (1 / 7), hpos (1 / 2),
      mul_nonneg (hpos (1 / 2)) (mul_nonneg hA0 (hpos (-(3 / 2)))),
      mul_nonneg (hpos (1 / 2)) (mul_nonneg hA0 (hpos (-(1 / 6)))),
      mul_nonneg (hpos (1 / 2)) (hpos (-(1 / 4))), mul_nonneg (hpos (1 / 2)) (hpos (1 / 7))]
  · have hψ : holderWeight 2 x = 46 / 100 * ‖x‖ ^ (-(5 / 2) : ℝ) + 49 / 200 * ‖x‖ ^ (-1 : ℝ) +
        3 / 10 * ‖x‖ ^ (-(1 / 2) : ℝ) + 14 / 125 * ‖x‖ ^ (1 / 6 : ℝ) := by
      simp [holderWeight, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]
      norm_num
    have hd : decayWeight 2 x = |x 0| ^ (-(1 / 2) : ℝ) *
        (19257 / 20000 * ‖x‖ ^ (-(5 / 2) : ℝ) + 8253 / 31250 * ‖x‖ ^ (-(3 / 2) : ℝ) +
          1724877 / 2500000 * ‖x‖ ^ (-(1 / 6) : ℝ)) +
        (6742701 / 25000000 * ‖x‖ ^ (-(1 / 4) : ℝ) +
          83939429 / 1000000000 * ‖x‖ ^ (1 / 7 : ℝ)) := by
      simp [decayWeight, Fin.sum_univ_three, Fin.sum_univ_two, decayCoeff, decayExponent]
      norm_num
    simp only [Fin.reduceFinMk]
    rw [hψ, hd]
    have e1 := mono (-(5 / 2)) (-1) (by norm_num)
    have e2 := mono (-(5 / 2)) (-(1 / 2)) (by norm_num)
    have e2' := mono (-(5 / 2)) (1 / 6) (by norm_num)
    have key : ‖x‖ ^ (-(5 / 2) : ℝ) ≤
        ‖x‖ ^ (1 / 2 : ℝ) * (|x 0| ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(5 / 2) : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤
        ‖x‖ ^ (1 / 2 : ℝ) * |x 0| ^ (-(1 / 2) : ℝ) from hsx) (hpos (-(5 / 2)))
      calc ‖x‖ ^ (-(5 / 2) : ℝ) = 1 * ‖x‖ ^ (-(5 / 2) : ℝ) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    nlinarith [hpos (-(5 / 2)), hpos (-1), hpos (-(1 / 2)), hpos (1 / 6), hpos (-(3 / 2)),
      hpos (-(1 / 6)), hpos (-(1 / 4)), hpos (1 / 7), hpos (1 / 2),
      mul_nonneg (hpos (1 / 2)) (mul_nonneg hA0 (hpos (-(3 / 2)))),
      mul_nonneg (hpos (1 / 2)) (mul_nonneg hA0 (hpos (-(1 / 6)))),
      mul_nonneg (hpos (1 / 2)) (hpos (-(1 / 4))), mul_nonneg (hpos (1 / 2)) (hpos (1 / 7))]


variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
  {χ : ℝ → ℝ} {ν : ℝ}

/-- **The weighted components of `W₁` grow at most like `|x|^{1/2}`**: at a time with
`E_{4,m} ≤ E_*`, for `ν ≥ 3`, `|W₁ⱼ ψⱼ|(x) ≤ (3 E_* + 600 E_* Σ μ_{g,i}⁻¹) |x|^{1/2}` on the
quadrant, from `|W₁ⱼ| φⱼ ≤ E_*` and `ψⱼ ≤ 3 |x|^{1/2} φⱼ` inside the unit circle and
`|W₁ⱼ| ψⱼ ≤ 600 E_* Σ μ_{g,i}⁻¹` outside. -/
theorem SplitHistory.abs_remainder_mul_holderWeight_le_sqrt {t : ℝ}
    (hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold) (hν : 3 ≤ ν) {x : ℝ^2}
    (hx : x ∈ quadrant) (j : Fin 3) :
    |(S.remainder t).component j x * holderWeight j x| ≤
      (3 * energyThreshold + remainderHolderBound) * √‖x‖ := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hψ0 := (holderWeight_pos j (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hx)).le
  have hEψ := remainderHolderBound_nonneg
  rw [abs_mul, abs_of_nonneg hψ0]
  rcases le_total ‖x‖ 1 with h1 | h1
  · have hd := (abs_mul_weight_le_of_modifiedEnergy₄ hE0 hEt hx j fun _ ↦ by linarith).1
    have hw := holderWeight_le_mul_sqrt_mul_decayWeight j hx h1
    have hs := Real.sqrt_nonneg ‖x‖
    calc |(S.remainder t).component j x| * holderWeight j x
        ≤ |(S.remainder t).component j x| * (3 * √‖x‖ * decayWeight j x) :=
          mul_le_mul_of_nonneg_left hw (abs_nonneg _)
      _ = 3 * √‖x‖ * (|(S.remainder t).component j x| * decayWeight j x) := by ring
      _ ≤ 3 * √‖x‖ * energyThreshold := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ (3 * energyThreshold + remainderHolderBound) * √‖x‖ := by nlinarith
  · have hW := S.abs_remainder_mul_holderWeight_le hEt (by linarith) hx j
    have hs : 1 ≤ √‖x‖ := Real.one_le_sqrt.2 h1
    nlinarith

/-! ### The field `transport` -/

/-- **The field `transport` of `TwoPointComparisons`**, Part I, Section 6.4.9: from `P.Spec`, the
bundle and the hypothesis `ModeVorticityCertificates D b`, for `γ ≤ 1/32`, under the bootstrap
premise on `[0, t]`, on the pairs of the active disc the transport of the Hölder weight by the
velocity difference is at most `K σ`. With `ε = K₀ σ` the bound of `Δv` on `|x| < R₄`
(`exists_velocityDifference_le`), `T = T_{Δv}(ψⱼ)` and `J = W₁ⱼ ψⱼ`:
`δ(T J) g = T(x) δJ g + (T(x) - T(z)) J(z) g`, `|T| ≤ (5/2) ε`, `μ_{h,j} |δJ| g ≤ E_*`,
`|J(z)| ≤ C_J |z|^{1/2}`, `g(h) |h|^{1/2} ≤ Gⱼ`, and `|T(x) - T(z)| ≤ 132 ε |h|/|z|` if
`|h| ≤ |z|/2`, `≤ 5 ε` otherwise. -/
theorem exists_transportComparison (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D b) {ν₂ γ : ℝ} (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
        ∀ q ∈ (EnergyComponent.holder j).domain,
          (‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t) →
          ‖q.1‖ ≤ S.activeRadius B t → ‖q.2‖ ≤ S.activeRadius B t →
          (holderScale j : ℝ) *
            |(holderWeightTransport j (S.velocityDifference P ψ t) q.1 *
                  ((S.remainder t).component j q.1 * holderWeight j q.1) -
                holderWeightTransport j (S.velocityDifference P ψ t) q.2 *
                  ((S.remainder t).component j q.2 * holderWeight j q.2)) *
              holderGap j (q.1 - q.2)| ≤ K * (δ + ν ^ (-γ)) := by
  obtain ⟨K₀, ν₀, hK₀, hν₀, hΔ⟩ := exists_velocityDifference_le (χ := χ) hP C hV (ν₂ := ν₂) hγ
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hEψ := remainderHolderBound_nonneg
  set CJ : ℝ := 3 * energyThreshold + remainderHolderBound with hCJ
  have hCJ0 : 0 ≤ CJ := by positivity
  set G : ℝ := ∑ k, holderGapBound k with hGdef
  have hGk : ∀ k, 0 ≤ holderGapBound k := fun k ↦ holderGap_nonneg k _
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun k _ ↦ hGk k
  refine ⟨K₀ * (5 / 2 * energyThreshold + 132 * CJ * G),
    max ν₀ (max 3 (4 * B.spaceTime.support + 1)), by positivity, hν₀.trans (le_max_left _ _),
    fun ν hν δ hδ S t ht ψ hψ j q hq _ h1 h2 ↦ ?_⟩
  -- the thresholds and the energy
  have hν0' : ν₀ ≤ ν := (le_max_left _ _).trans hν
  have hν3 : 3 ≤ ν := ((le_max_left _ _).trans (le_max_right _ _)).trans hν
  have hνL : 4 * B.spaceTime.support < ν := by
    have := ((le_max_right 3 (4 * B.spaceTime.support + 1)).trans (le_max_right _ _)).trans hν
    linarith
  have hδ0' : δ ≤ ν₀⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  have hν0 : 0 < ν := by linarith
  have hs := ht.history.toIsSupportedHistory
  have hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t
      ⟨ht.mem.1, le_rfl⟩).trans ht.energy_lt.le
  set σ := δ + ν ^ (-γ) with hσdef
  have hσ : 0 ≤ σ := add_nonneg hs.delta_pos.le (Real.rpow_nonneg hν0.le _)
  set ε := K₀ * σ with hεdef
  have hε : 0 ≤ ε := mul_nonneg hK₀ hσ
  -- the velocity difference on `|x| < R₄`
  have hΔt := hΔ ν hν0' δ hδ0' S t ht ψ hψ
  have hR1 := hs.norm_lt_cutoffRadius_of_le_activeRadius hνL ht.mem h1
  have hR2 := hs.norm_lt_cutoffRadius_of_le_activeRadius hνL ht.mem h2
  obtain ⟨hx, hz, hxz⟩ := hq
  have hKj : holderWeightExponentBound j ≤ 5 / 2 := by
    fin_cases j <;> norm_num [holderWeightExponentBound]
  have hT : ∀ y ∈ quadrant, ‖y‖ < cutoffRadius (S.scale t) 4 →
      |holderWeightTransport j (S.velocityDifference P ψ t) y| ≤ 5 / 2 * ε := fun y hy hyR ↦ by
    obtain ⟨-, ⟨h0, h1⟩, -⟩ := hΔt y hy hyR
    exact (abs_holderWeightTransport_le j hy h0 h1).trans
      (mul_le_mul_of_nonneg_right hKj hε)
  have hTx := hT q.1 hx hR1
  have hTz := hT q.2 hz hR2
  -- the Hölder seminorm, the size of `J(z)` and the gap
  have hδJ := holderScale_mul_abs_sub_le hE0 j
    ((holderScale_mul_weightedHolder_le_modifiedEnergy₄ ν _ _ j).trans hEt) hx hz
  have hJz := S.abs_remainder_mul_holderWeight_le_sqrt hEt hν3 hz j
  have hh : 0 < ‖q.1 - q.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  have hz0 : 0 < ‖q.2‖ := norm_pos_iff.2 (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hz)
  have hg := (holderGap_mul_sqrt_norm_le j (q.1 - q.2)).trans
    (Finset.single_le_sum (f := fun k ↦ holderGapBound k) (fun k _ ↦ hGk k) (Finset.mem_univ j))
  have hg0 := holderGap_nonneg j (q.1 - q.2)
  set T₁ := holderWeightTransport j (S.velocityDifference P ψ t) q.1
  set T₂ := holderWeightTransport j (S.velocityDifference P ψ t) q.2
  set J₁ := (S.remainder t).component j q.1 * holderWeight j q.1
  set J₂ := (S.remainder t).component j q.2 * holderWeight j q.2
  set g := holderGap j (q.1 - q.2)
  -- the second part: `|T(x) - T(z)| |J(z)| g ≤ 132 ε C_J G`
  have hsec : |T₁ - T₂| * |J₂| * g ≤ 132 * ε * CJ * G := by
    have ha := Real.sqrt_pos.2 hh
    have hb := Real.sqrt_pos.2 hz0
    have hJz' : |J₂| ≤ CJ * √‖q.2‖ := hJz
    have hd0 := abs_nonneg (T₁ - T₂)
    by_cases hc : ‖q.1 - q.2‖ ≤ ‖q.2‖ / 2
    · have hinc := abs_holderWeightTransport_sub_le j (fun y hy hyR ↦ hΔt y hy hyR) hx hz hR1 hR2
        hc
      have hab : √‖q.1 - q.2‖ ≤ √‖q.2‖ := Real.sqrt_le_sqrt (by linarith)
      have hsq : ∀ r : ℝ, 0 ≤ r → √r * √r = r := fun r hr ↦ Real.mul_self_sqrt hr
      have e1 : |T₁ - T₂| * √‖q.2‖ * √‖q.2‖ ≤ 132 * ε * (√‖q.1 - q.2‖ * √‖q.1 - q.2‖) := by
        rw [mul_assoc, hsq _ hz0.le, hsq _ hh.le]
        rw [le_div_iff₀ hz0] at hinc
        linarith
      have e2 : |T₁ - T₂| * √‖q.2‖ ≤ 132 * ε * √‖q.1 - q.2‖ := by
        have := mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 132 * ε * √‖q.1 - q.2‖)
        nlinarith
      calc |T₁ - T₂| * |J₂| * g ≤ |T₁ - T₂| * (CJ * √‖q.2‖) * g := by gcongr
        _ = CJ * (|T₁ - T₂| * √‖q.2‖) * g := by ring
        _ ≤ CJ * (132 * ε * √‖q.1 - q.2‖) * g := by gcongr
        _ = 132 * ε * CJ * (g * √‖q.1 - q.2‖) := by ring
        _ ≤ 132 * ε * CJ * G := by gcongr
    · have hc' : ‖q.2‖ ≤ 2 * ‖q.1 - q.2‖ := by linarith
      have hT12 : |T₁ - T₂| ≤ 5 * ε := (abs_sub _ _).trans (by linarith)
      have hb2 : √‖q.2‖ ≤ 2 * √‖q.1 - q.2‖ := by
        have h4 : √‖q.2‖ ≤ √(4 * ‖q.1 - q.2‖) := Real.sqrt_le_sqrt (by linarith)
        rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h4
        exact h4
      calc |T₁ - T₂| * |J₂| * g ≤ 5 * ε * (CJ * (2 * √‖q.1 - q.2‖)) * g := by
            gcongr
            exact hJz'.trans (mul_le_mul_of_nonneg_left hb2 hCJ0)
        _ = 10 * ε * CJ * (g * √‖q.1 - q.2‖) := by ring
        _ ≤ 10 * ε * CJ * G := by gcongr
        _ ≤ 132 * ε * CJ * G := by
            have : 0 ≤ ε * CJ * G := by positivity
            nlinarith
  -- the sum
  have hμ : (holderScale j : ℝ) ≤ 1 := by fin_cases j <;> norm_num [holderScale]
  have hμ0 : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
  have hsplit : (T₁ * J₁ - T₂ * J₂) * g = T₁ * ((J₁ - J₂) * g) + (T₁ - T₂) * J₂ * g := by ring
  have hfirst : (holderScale j : ℝ) * |T₁ * ((J₁ - J₂) * g)| ≤ 5 / 2 * ε * energyThreshold := by
    rw [abs_mul, abs_mul, abs_of_nonneg hg0]
    calc (holderScale j : ℝ) * (|T₁| * (|J₁ - J₂| * g))
        = |T₁| * ((holderScale j : ℝ) * (|J₁ - J₂| * g)) := by ring
      _ ≤ 5 / 2 * ε * energyThreshold := mul_le_mul hTx hδJ (by positivity) (by positivity)
  have hsecond : (holderScale j : ℝ) * |(T₁ - T₂) * J₂ * g| ≤ 132 * ε * CJ * G := by
    rw [abs_mul, abs_mul, abs_of_nonneg hg0]
    calc (holderScale j : ℝ) * (|T₁ - T₂| * |J₂| * g) ≤ 1 * (|T₁ - T₂| * |J₂| * g) :=
          mul_le_mul_of_nonneg_right hμ (by positivity)
      _ ≤ 132 * ε * CJ * G := by rw [one_mul]; exact hsec
  rw [hsplit]
  calc (holderScale j : ℝ) * |T₁ * ((J₁ - J₂) * g) + (T₁ - T₂) * J₂ * g|
      ≤ (holderScale j : ℝ) * |T₁ * ((J₁ - J₂) * g)| +
          (holderScale j : ℝ) * |(T₁ - T₂) * J₂ * g| := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hμ0
    _ ≤ 5 / 2 * ε * energyThreshold + 132 * ε * CJ * G := add_le_add hfirst hsecond
    _ = K₀ * (5 / 2 * energyThreshold + 132 * CJ * G) * σ := by rw [hεdef]; ring

end Euler.BoundaryBlowup
