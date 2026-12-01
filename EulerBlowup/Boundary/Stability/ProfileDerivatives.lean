/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FarFieldBounds
public import PDE.Analysis.Calculus.PowerBounds
import PDE.FDeriv.PartialDeriv.Norm
import PDE.FDeriv.PartialDeriv.Energy
import PDE.FDeriv.Reflection.Coordinate
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# Derivatives of the truncated profile

## Motivation

The lower order operator of the Euler linearization multiplies the remainder of the 3D velocity
by derivatives of the truncated profile. How fast do these derivatives vanish near the origin
and decay far from it, with constants that do not depend on the truncation radius `ν`? (step 3
of the Euler outline, the truncated profile of Part I (6.64)-(6.66), used for (6.83); question
`bb-euler`)

## The idea

The truncated profile `Q = (ω̄₀, θ̄₀) = (χ_ν ω̄, χ_ν (m_ν + θ̄))` of Part I (6.64)-(6.66) enters
the lower order part of the Euler linear operator through `∇ω̄₀` and `∇θ̄₀, ∇²θ̄₀`, multiplied by
the velocity remainder. The weighted and Hölder estimates of these products need, uniformly in
`ν ≥ 2`, two-scale power bounds (`PDE.Analysis.IsPowerBoundOn`) of these derivatives and of their
gradients on the part `x₀ ≥ 0`, `x₁ > 0` of the open upper half-plane:

* far from the origin the decay `|∇ⁱω̄₀| ≲ ⟨x⟩^{-1/3-i}` (`i = 1, 2`) and
  `|∇ⁱθ̄₀| ≲ ⟨x⟩^{1/3-i}` (`i = 1, 2, 3`), from the decay of the profile (`ᾱ₁ < -1/3`) and the
  derivatives of the cutoff, which are `O(ν^{-i})` on the annulus `ν ≤ |x| ≤ 2ν`
  (`exists_norm_iteratedFDeriv_truncatedProfile_le`);
* near the origin the vanishing on the axis `x₀ = 0`: `ω̄` is odd and `θ̄` even in `x₀` with
  `θ̄(0, x₁) = 0`, so `∂₁ω̄₀`, `∂₀θ̄₀`, `∂₁∂₀θ̄₀`, `∂₀∂₁θ̄₀`, `∂₁∂₁θ̄₀` vanish on the axis and
  `∂₁θ̄₀ = O(x₀²)` (`partialDeriv_one_truncatedProfile_snd_eq_zero`).

The far bounds are the Leibniz rule for `χ_ν ω̄` and `χ_ν (m_ν + θ̄)`. The near bounds are the
mean value theorem along the horizontal segment from the foot `(0, x₁)` on the axis.

## Main results

* `exists_isPowerBoundOn_truncatedProfile`: uniformly in `ν ≥ 2`, on every set of points with
  `x₀ ≥ 0`, `x₁ > 0`, `∂₀ω̄₀` has the exponents `(0, -4/3)`, `∂₁ω̄₀` has `(1, -4/3)`, `∂₀θ̄₀` has
  `(1, -2/3)`, `∂₁θ̄₀` has `(2, -2/3)`, `∂₀∂₀θ̄₀` has `(0, -5/3)` and the other second
  derivatives of `θ̄₀` have `(1, -5/3)` (all profiles with `P.Spec`, all truncation cutoffs).
* `exists_norm_iteratedFDeriv_truncatedProfile_le`: for `ν ≥ 1`, both components are `C⁴` at
  every point of the open upper half-plane and, for `1 ≤ k ≤ 3`,
  `‖∇ᵏω̄₀(x)‖ ≤ K ⟨x⟩^{-1/3-k}` and `‖∇ᵏθ̄₀(x)‖ ≤ K ⟨x⟩^{1/3-k}` (the same scope).
* `exists_norm_iteratedFDeriv_truncationCutoff_le_div_pow`: `‖∇ᵏχ_ν(x)‖ ≤ L ⟨x⟩^{-k}` for
  `1 ≤ k ≤ 3` and `ν ≥ 1`, and `∇ᵏχ_ν(x) = 0` for `|x| < ν` (all truncation cutoffs);
  `truncationCutoff_eq_comp_smul`: `χ_ν` is the dilation of `χ₁`.
* `partialDeriv_one_truncatedProfile_snd_eq_zero`: `∂₁θ̄₀ = 0` on the axis inside the disc of
  radius `ν` (all profiles with `P.Spec`, all truncation cutoffs).

## Relations

The cutoff `truncationCutoff` and its values are in `ProfileBounds.lean`; the parities and the
values of the truncated profile near the origin are in `TruncatedProfile.lean`. The decay of
the profile is a field of `FrozenProfile.Spec`. The class `IsPowerBoundOn` is defined in
PDEAtlas.

`exists_lowerOperator_split` (`LowerOperatorSplit.lean`) and `LowerOperatorHolder.lean` use the
power bounds for the terms of the lower order operator. `LowerOperatorTerms.lean` uses the
regularity and the vanishing of `∂₁θ̄₀` on the axis.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`. The constants are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.64)-(6.66), (6.83).
-/

@[expose] public noncomputable section

open Set Filter Boussinesq Boussinesq.BoundaryBlowup
open scoped Topology ContDiff

open PDE (norm_fderiv_le_sum_norm_partialDeriv norm_iteratedPartialDeriv_le_norm_iteratedFDeriv
  partialDeriv_congr_nhds partialDeriv_eq_deriv_coordinateLine)

open PDE (coordinateLine partialDeriv_neg)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-! ### The cutoff to third order -/

/-- The cutoff at the scale `ν > 0` is the dilation of the cutoff at the scale `1`. -/
theorem truncationCutoff_eq_comp_smul {ν : ℝ} (hν : 0 < ν) :
    truncationCutoff χ ν = fun x ↦ truncationCutoff χ 1 (ν⁻¹ • x) := by
  funext x
  simp only [truncationCutoff, div_one, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hν]
  rw [div_eq_inv_mul]

/-- The derivatives of order `1` to `3` of the cutoff at the scale `1` are bounded and vanish
off the annulus `1 ≤ |y| ≤ 2`. -/
private theorem exists_norm_iteratedFDeriv_truncationCutoff_one_le (hχ : IsTruncationCutoff χ) :
    ∃ B, 0 ≤ B ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ y : ℝ^2,
      ‖iteratedFDeriv ℝ k (truncationCutoff χ 1) y‖ ≤ B ∧
      (‖y‖ < 1 ∨ 2 < ‖y‖ → iteratedFDeriv ℝ k (truncationCutoff χ 1) y = 0) := by
  have hh : ContDiff ℝ 4 (truncationCutoff χ 1) := contDiff_truncationCutoff hχ
  have hb : ∀ k : ℕ, k ≤ 3 → ∃ B, ∀ y ∈ Metric.closedBall (0 : ℝ^2) 2,
      ‖iteratedFDeriv ℝ k (truncationCutoff χ 1) y‖ ≤ B := fun k hk ↦
    (isCompact_closedBall (0 : ℝ^2) 2).exists_bound_of_continuousOn
      ((hh.continuous_iteratedFDeriv (by exact_mod_cast (by omega : k ≤ 4))).continuousOn)
  obtain ⟨B₁, hB₁⟩ := hb 1 (by norm_num)
  obtain ⟨B₂, hB₂⟩ := hb 2 (by norm_num)
  obtain ⟨B₃, hB₃⟩ := hb 3 le_rfl
  have hconst : ∀ (c : ℝ) (y : ℝ^2), truncationCutoff χ 1 =ᶠ[𝓝 y] (fun _ ↦ c) →
      ∀ k : ℕ, k ≠ 0 → iteratedFDeriv ℝ k (truncationCutoff χ 1) y = 0 :=
    fun c y hc k hk ↦ by
      rw [(hc.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, iteratedFDeriv_const_of_ne hk]
      rfl
  have hzero : ∀ k : ℕ, k ≠ 0 → ∀ y : ℝ^2, ‖y‖ < 1 ∨ 2 < ‖y‖ →
      iteratedFDeriv ℝ k (truncationCutoff χ 1) y = 0 := by
    intro k hk y hy
    rcases hy with hy | hy
    · refine hconst 1 y ?_ k hk
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
      exact truncationCutoff_eq_one hχ one_pos (mem_ball_zero_iff.1 hz).le
    · refine hconst 0 y ?_ k hk
      have hopen : IsOpen {z : ℝ^2 | 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact truncationCutoff_eq_zero hχ one_pos (by have : 2 < ‖z‖ := hz; linarith)
  refine ⟨|B₁| + |B₂| + |B₃|, by positivity, fun k hk1 hk3 y ↦ ⟨?_, hzero k (by omega) y⟩⟩
  by_cases hy : ‖y‖ ≤ 2
  · have hy' : y ∈ Metric.closedBall (0 : ℝ^2) 2 := mem_closedBall_zero_iff.2 hy
    interval_cases k
    · linarith [hB₁ y hy', le_abs_self B₁, abs_nonneg B₂, abs_nonneg B₃]
    · linarith [hB₂ y hy', le_abs_self B₂, abs_nonneg B₁, abs_nonneg B₃]
    · linarith [hB₃ y hy', le_abs_self B₃, abs_nonneg B₁, abs_nonneg B₂]
  · push Not at hy
    rw [hzero k (by omega) y (Or.inr hy), norm_zero]
    positivity

/-- **The cutoff `χ_ν` to third order**: for `ν ≥ 1` and `1 ≤ k ≤ 3`,
`‖∇ᵏχ_ν(x)‖ ≤ L ⟨x⟩^{-k}`, and `∇ᵏχ_ν(x) = 0` for `|x| < ν`. -/
theorem exists_norm_iteratedFDeriv_truncationCutoff_le_div_pow (hχ : IsTruncationCutoff χ) :
    ∃ L, 0 ≤ L ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ x : ℝ^2,
      ‖iteratedFDeriv ℝ k (truncationCutoff χ ν) x‖ ≤ L / (1 + ‖x‖) ^ k ∧
      (‖x‖ < ν → iteratedFDeriv ℝ k (truncationCutoff χ ν) x = 0) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedFDeriv_truncationCutoff_one_le hχ
  have hh : ContDiff ℝ 4 (truncationCutoff χ 1) := contDiff_truncationCutoff hχ
  refine ⟨27 * B, by positivity, fun ν hν k hk1 hk3 x ↦ ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  have hk4 : ContDiff ℝ k (truncationCutoff χ 1) := hh.of_le (by exact_mod_cast (by omega))
  have heq : iteratedFDeriv ℝ k (truncationCutoff χ ν) x =
      (ν⁻¹) ^ k • iteratedFDeriv ℝ k (truncationCutoff χ 1) (ν⁻¹ • x) := by
    rw [truncationCutoff_eq_comp_smul hν0]
    exact congrFun (iteratedFDeriv_comp_const_smul ν⁻¹ hk4) x
  have hnx : ‖ν⁻¹ • x‖ = ‖x‖ / ν := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hν0, div_eq_inv_mul]
  have hlow : ‖x‖ < ν → iteratedFDeriv ℝ k (truncationCutoff χ ν) x = 0 := by
    intro hx
    rw [heq, (hB k hk1 hk3 _).2 (Or.inl (by rw [hnx, div_lt_one hν0]; exact hx)), smul_zero]
  refine ⟨?_, hlow⟩
  have hp : 0 < (1 + ‖x‖) ^ k := by positivity
  by_cases hmid : ν ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ν
  · rw [heq, norm_smul, norm_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hν0, le_div_iff₀ hp]
    have h1 : (1 + ‖x‖) ^ k ≤ (3 * ν) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
    have h2 : (3 * ν) ^ k ≤ 27 * ν ^ k := by
      rw [mul_pow]
      have : (3 : ℝ) ^ k ≤ 27 := by
        calc (3 : ℝ) ^ k ≤ 3 ^ 3 := pow_le_pow_right₀ (by norm_num) hk3
          _ = 27 := by norm_num
      have := pow_pos hν0 k
      nlinarith
    have hbk := (hB k hk1 hk3 (ν⁻¹ • x)).1
    have hνk : 0 < ν ^ k := pow_pos hν0 k
    calc (ν⁻¹) ^ k * ‖iteratedFDeriv ℝ k (truncationCutoff χ 1) (ν⁻¹ • x)‖ * (1 + ‖x‖) ^ k
        ≤ (ν⁻¹) ^ k * B * (27 * ν ^ k) := by gcongr; exact h1.trans h2
      _ = 27 * B := by rw [inv_pow]; field_simp
  · rcases not_and_or.1 hmid with h | h
    · push Not at h
      rw [hlow h, norm_zero]; positivity
    · push Not at h
      rw [heq, (hB k hk1 hk3 _).2 (Or.inr (by rw [hnx, lt_div_iff₀ hν0]; linarith)), smul_zero,
        norm_zero]
      positivity

/-! ### The Leibniz bound -/

/-- **The Leibniz bound** on an open set: if every product
`‖∇ⁱc(x)‖ ‖∇^{k-i}g(x)‖`, `i ≤ k`, is at most `A`, then `‖∇ᵏ(c g)(x)‖ ≤ 2ᵏ A`. -/
private theorem norm_iteratedFDeriv_mul_le_of_le {c g : ℝ^2 → ℝ} {U : Set (ℝ^2)} (hU : IsOpen U)
    {x : ℝ^2} (hx : x ∈ U) {k : ℕ} (hc : ContDiffOn ℝ k c U) (hg : ContDiffOn ℝ k g U) {A : ℝ}
    (h : ∀ i ≤ k, ‖iteratedFDeriv ℝ i c x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ ≤ A) :
    ‖iteratedFDeriv ℝ k (fun y ↦ c y * g y) x‖ ≤ 2 ^ k * A := by
  have hW : ∀ (j : ℕ) (f : ℝ^2 → ℝ), iteratedFDerivWithin ℝ j f U x = iteratedFDeriv ℝ j f x :=
    fun j f ↦ iteratedFDerivWithin_of_isOpen j hU hx
  have hL := norm_iteratedFDerivWithin_mul_le hc hg hU.uniqueDiffOn hx (n := k) le_rfl
  simp only [hW] at hL
  refine hL.trans ?_
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i c x‖ *
        ‖iteratedFDeriv ℝ (k - i) g x‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h i (by simpa [Nat.lt_succ_iff] using hi))
          (Nat.cast_nonneg _)
    _ = 2 ^ k * A := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose k

/-- `a^e / a^n = a^{e - n}` and `a^{e - (k - i)} / a^i = a^{e - k}` for `a > 0`, `i ≤ k`. -/
private theorem rpow_sub_div_pow {a : ℝ} (ha : 0 < a) (e : ℝ) {i k : ℕ} (hik : i ≤ k) :
    a ^ (e - ((k - i : ℕ) : ℝ)) / a ^ i = a ^ (e - k) := by
  rw [rpow_div_pow_eq_rpow_sub ha]
  congr 1
  push_cast [Nat.cast_sub hik]
  ring

/-- **The truncated profile to third order**: for `ν ≥ 1`, at every point of the open upper
half-plane both components are `C⁴` and, for `1 ≤ k ≤ 3`,
`‖∇ᵏω̄₀(x)‖ ≤ K ⟨x⟩^{-1/3-k}` and `‖∇ᵏθ̄₀(x)‖ ≤ K ⟨x⟩^{1/3-k}`, with `K` independent of `ν`. -/
theorem exists_norm_iteratedFDeriv_truncatedProfile_le (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ x ∈ upperHalfPlane,
      ContDiffAt ℝ 4 (truncatedProfile P χ ν).1 x ∧ ContDiffAt ℝ 4 (truncatedProfile P χ ν).2 x ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        ‖iteratedFDeriv ℝ k (truncatedProfile P χ ν).1 x‖ ≤
          K * (1 + ‖x‖) ^ (-(1 / 3 : ℝ) - k) ∧
        ‖iteratedFDeriv ℝ k (truncatedProfile P χ ν).2 x‖ ≤
          K * (1 + ‖x‖) ^ ((1 / 3 : ℝ) - k) := by
  obtain ⟨Cω₀, hCω₀⟩ := hP.vorticity_decay
  obtain ⟨Cθ₀, hCθ₀⟩ := hP.temperature_decay
  obtain ⟨Ct, hCt, hθ0, -⟩ := hP.exists_temperature_bounds
  obtain ⟨L, hL0, hcut⟩ := exists_norm_iteratedFDeriv_truncationCutoff_le_div_pow hχ
  have ha := hP.farFieldExponent_mem
  set C := max (max Cω₀ Cθ₀) Ct with hCdef
  have hC0 : 0 ≤ C := le_trans hCt (le_max_right _ _)
  refine ⟨8 * (5 * C + 5 * L * C), by positivity, fun ν hν x hx ↦ ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  set r := ‖x‖ with hr
  have hr1 : 0 < 1 + r := by positivity
  have hr11 : 1 ≤ 1 + r := by linarith [norm_nonneg x]
  set m := temperatureLevel P ν with hm
  obtain ⟨hm0, hmle⟩ := temperatureLevel_le hCt hθ0 hν0.le
  set c := truncationCutoff χ ν with hc
  have hU := isOpen_upperHalfPlane.mem_nhds hx
  have hcc : ContDiff ℝ 4 c := contDiff_truncationCutoff hχ
  have hω4 : ContDiffOn ℝ 4 P.vorticity upperHalfPlane :=
    hP.vorticity_regular.contDiffOn.mono fun y (hy : 0 < y 1) ↦ hy.le
  have hθ4 : ContDiffOn ℝ 4 P.temperature upperHalfPlane :=
    hP.temperature_regular.contDiffOn.mono fun y (hy : 0 < y 1) ↦ hy.le
  set g : ℝ^2 → ℝ := fun y ↦ m + P.temperature y with hg
  have hg4 : ContDiffOn ℝ 4 g upperHalfPlane := contDiffOn_const.add hθ4
  have heq1 : (truncatedProfile P χ ν).1 = fun y ↦ c y * P.vorticity y := rfl
  have heq2 : (truncatedProfile P χ ν).2 = fun y ↦ c y * g y := rfl
  -- the decay of the profile, with exponents `-1/3 - j` and `1/3 - j`
  have hωd : ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j P.vorticity x‖ ≤ C * (1 + r) ^ (-(1 / 3 : ℝ) - j) := by
    intro j hj
    refine (hCω₀ j hj x hx).trans ?_
    have hCω : Cω₀ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    calc Cω₀ * (1 + r) ^ (P.farFieldExponent - j) ≤ C * (1 + r) ^ (P.farFieldExponent - j) :=
          mul_le_mul_of_nonneg_right hCω (by positivity)
      _ ≤ C * (1 + r) ^ (-(1 / 3 : ℝ) - j) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr11 (by linarith [ha.2]))
            hC0
  have hθd : ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j P.temperature x‖ ≤ C * (1 + r) ^ ((1 / 3 : ℝ) - j) := by
    intro j hj
    refine (hCθ₀ j hj x hx).trans ?_
    have hCθ : Cθ₀ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    calc Cθ₀ * (1 + r) ^ (1 + 2 * P.farFieldExponent - j) ≤
          C * (1 + r) ^ (1 + 2 * P.farFieldExponent - j) :=
          mul_le_mul_of_nonneg_right hCθ (by positivity)
      _ ≤ C * (1 + r) ^ ((1 / 3 : ℝ) - j) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr11 (by linarith [ha.2]))
            hC0
  -- the derivatives of `g` of positive order are those of `θ̄`
  have hθx : ContDiffAt ℝ 4 P.temperature x := hθ4.contDiffAt hU
  have hDg : ∀ j : ℕ, j ≠ 0 → j ≤ 3 →
      iteratedFDeriv ℝ j g x = iteratedFDeriv ℝ j P.temperature x := by
    intro j hj hj3
    have hθj : ContDiffAt ℝ j P.temperature x := hθx.of_le (by exact_mod_cast (by omega : j ≤ 4))
    rw [show g = (fun _ ↦ m) + P.temperature from rfl,
      iteratedFDeriv_add_apply contDiffAt_const hθj, iteratedFDeriv_const_of_ne hj]
    simp
  -- the value of `g` on the support of the cutoff derivatives
  have hgx : ν ≤ r → |g x| ≤ 5 * C * (1 + r) ^ (1 / 3 : ℝ) := by
    intro hrν
    have h1 : (1 + 2 * ν) ^ (1 / 3 : ℝ) ≤ 2 * (1 + r) ^ (1 / 3 : ℝ) := by
      calc (1 + 2 * ν) ^ (1 / 3 : ℝ) ≤ (2 * (1 + r)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = 2 ^ (1 / 3 : ℝ) * (1 + r) ^ (1 / 3 : ℝ) := Real.mul_rpow (by norm_num) hr1.le
        _ ≤ 2 * (1 + r) ^ (1 / 3 : ℝ) := by
            gcongr
            calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have h2 := hθ0 x (le_of_lt hx)
    have hCtC : Ct ≤ C := le_max_right _ _
    calc |g x| = |m + P.temperature x| := rfl
      _ ≤ m + |P.temperature x| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg hm0]
      _ ≤ 2 * (Ct * (2 * (1 + r) ^ (1 / 3 : ℝ))) + Ct * (1 + r) ^ (1 / 3 : ℝ) := by
          gcongr
          exact hmle.trans (by gcongr)
      _ ≤ 5 * C * (1 + r) ^ (1 / 3 : ℝ) := by
          have := Real.rpow_nonneg hr1.le (1 / 3 : ℝ)
          nlinarith
  have hc0 : ‖iteratedFDeriv ℝ 0 c x‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have := truncationCutoff_mem_Icc hχ ν x
    rw [abs_of_nonneg this.1]; exact this.2
  refine ⟨by rw [heq1]; exact (hcc.contDiffAt.mul (hω4.contDiffAt hU)),
    by rw [heq2]; exact (hcc.contDiffAt.mul (hg4.contDiffAt hU)), fun k hk1 hk3 ↦ ⟨?_, ?_⟩⟩
  · -- the vorticity
    rw [heq1]
    refine (norm_iteratedFDeriv_mul_le_of_le isOpen_upperHalfPlane hx (hcc.contDiffOn.of_le
      (by exact_mod_cast (by omega : k ≤ 4))) (hω4.of_le (by exact_mod_cast (by omega : k ≤ 4)))
      (A := (5 * C + 5 * L * C) * (1 + r) ^ (-(1 / 3 : ℝ) - k)) fun i hi ↦ ?_).trans ?_
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [Nat.sub_zero]
        calc ‖iteratedFDeriv ℝ 0 c x‖ * ‖iteratedFDeriv ℝ k P.vorticity x‖ ≤
              1 * (C * (1 + r) ^ (-(1 / 3 : ℝ) - k)) :=
              mul_le_mul hc0 (hωd k hk3) (norm_nonneg _) zero_le_one
          _ ≤ (5 * C + 5 * L * C) * (1 + r) ^ (-(1 / 3 : ℝ) - k) := by
              have := Real.rpow_nonneg hr1.le (-(1 / 3 : ℝ) - k)
              nlinarith [mul_nonneg hL0 hC0]
      · have hci := (hcut ν hν i hi0 (by omega) x).1
        have hgi := hωd (k - i) (by omega)
        calc ‖iteratedFDeriv ℝ i c x‖ * ‖iteratedFDeriv ℝ (k - i) P.vorticity x‖ ≤
              L / (1 + r) ^ i * (C * (1 + r) ^ (-(1 / 3 : ℝ) - ((k - i : ℕ) : ℝ))) :=
              mul_le_mul hci hgi (norm_nonneg _) (by positivity)
          _ = L * C * ((1 + r) ^ (-(1 / 3 : ℝ) - ((k - i : ℕ) : ℝ)) / (1 + r) ^ i) := by ring
          _ = L * C * (1 + r) ^ (-(1 / 3 : ℝ) - k) := by rw [rpow_sub_div_pow hr1 _ hi]
          _ ≤ (5 * C + 5 * L * C) * (1 + r) ^ (-(1 / 3 : ℝ) - k) := by
              have := Real.rpow_nonneg hr1.le (-(1 / 3 : ℝ) - k)
              nlinarith [mul_nonneg hL0 hC0]
    · have h2k : (2 : ℝ) ^ k ≤ 8 := by
        calc (2 : ℝ) ^ k ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hk3
          _ = 8 := by norm_num
      have := Real.rpow_nonneg hr1.le (-(1 / 3 : ℝ) - k)
      have : 0 ≤ (5 * C + 5 * L * C) * (1 + r) ^ (-(1 / 3 : ℝ) - k) := by positivity
      nlinarith
  · -- the temperature
    rw [heq2]
    refine (norm_iteratedFDeriv_mul_le_of_le isOpen_upperHalfPlane hx (hcc.contDiffOn.of_le
      (by exact_mod_cast (by omega : k ≤ 4))) (hg4.of_le (by exact_mod_cast (by omega : k ≤ 4)))
      (A := (5 * C + 5 * L * C) * (1 + r) ^ ((1 / 3 : ℝ) - k)) fun i hi ↦ ?_).trans ?_
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [Nat.sub_zero, hDg k (by omega) hk3]
        calc ‖iteratedFDeriv ℝ 0 c x‖ * ‖iteratedFDeriv ℝ k P.temperature x‖ ≤
              1 * (C * (1 + r) ^ ((1 / 3 : ℝ) - k)) :=
              mul_le_mul hc0 (hθd k hk3) (norm_nonneg _) zero_le_one
          _ ≤ (5 * C + 5 * L * C) * (1 + r) ^ ((1 / 3 : ℝ) - k) := by
              have := Real.rpow_nonneg hr1.le ((1 / 3 : ℝ) - k)
              nlinarith [mul_nonneg hL0 hC0]
      · by_cases hrν : r < ν
        · rw [(hcut ν hν i hi0 (by omega) x).2 hrν, norm_zero, zero_mul]
          positivity
        · push Not at hrν
          have hci := (hcut ν hν i hi0 (by omega) x).1
          have hgi : ‖iteratedFDeriv ℝ (k - i) g x‖ ≤
              5 * C * (1 + r) ^ ((1 / 3 : ℝ) - ((k - i : ℕ) : ℝ)) := by
            rcases Nat.eq_zero_or_pos (k - i) with hki | hki
            · rw [hki, norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero]
              exact hgx hrν
            · rw [hDg (k - i) hki.ne' (by omega)]
              have := Real.rpow_nonneg hr1.le ((1 / 3 : ℝ) - ((k - i : ℕ) : ℝ))
              nlinarith [hθd (k - i) (by omega)]
          calc ‖iteratedFDeriv ℝ i c x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ ≤
                L / (1 + r) ^ i * (5 * C * (1 + r) ^ ((1 / 3 : ℝ) - ((k - i : ℕ) : ℝ))) :=
                mul_le_mul hci hgi (norm_nonneg _) (by positivity)
            _ = 5 * L * C * ((1 + r) ^ ((1 / 3 : ℝ) - ((k - i : ℕ) : ℝ)) / (1 + r) ^ i) := by
                ring
            _ = 5 * L * C * (1 + r) ^ ((1 / 3 : ℝ) - k) := by rw [rpow_sub_div_pow hr1 _ hi]
            _ ≤ (5 * C + 5 * L * C) * (1 + r) ^ ((1 / 3 : ℝ) - k) := by
                have := Real.rpow_nonneg hr1.le ((1 / 3 : ℝ) - k)
                nlinarith
    · have h2k : (2 : ℝ) ^ k ≤ 8 := by
        calc (2 : ℝ) ^ k ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hk3
          _ = 8 := by norm_num
      have : 0 ≤ (5 * C + 5 * L * C) * (1 + r) ^ ((1 / 3 : ℝ) - k) := by positivity
      nlinarith

/-! ### Coordinate derivatives from the Fréchet derivatives -/

private theorem abs_partialDeriv_le {f : ℝ^2 → ℝ} {x : ℝ^2} (hf : ContDiffAt ℝ 1 f x)
    (a : Fin 2) : |(∂[a] f) x| ≤ ‖iteratedFDeriv ℝ 1 f x‖ := by
  have h := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [a] (f := f) (x := x) hf
  rw [Real.norm_eq_abs] at h
  exact h

private theorem abs_partialDeriv_partialDeriv_partialDeriv_le {f : ℝ^2 → ℝ} {x : ℝ^2}
    (hf : ContDiffAt ℝ 3 f x) (a b c : Fin 2) :
    |(∂[a] (∂[b] (∂[c] f))) x| ≤ ‖iteratedFDeriv ℝ 3 f x‖ := by
  have h := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [a, b, c] (f := f) (x := x) hf
  rw [Real.norm_eq_abs] at h
  exact h

private theorem norm_fderiv_partialDeriv_le {f : ℝ^2 → ℝ} {x : ℝ^2} (hf : ContDiffAt ℝ 2 f x)
    (b : Fin 2) : ‖fderiv ℝ (∂[b] f) x‖ ≤ 2 * ‖iteratedFDeriv ℝ 2 f x‖ := by
  refine (norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
  rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [abs_partialDeriv_partialDeriv_le hf 0 b, abs_partialDeriv_partialDeriv_le hf 1 b]

private theorem norm_fderiv_partialDeriv_partialDeriv_le {f : ℝ^2 → ℝ} {x : ℝ^2}
    (hf : ContDiffAt ℝ 3 f x) (a b : Fin 2) :
    ‖fderiv ℝ (∂[a] (∂[b] f)) x‖ ≤ 2 * ‖iteratedFDeriv ℝ 3 f x‖ := by
  refine (norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
  rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [abs_partialDeriv_partialDeriv_partialDeriv_le hf 0 a b,
    abs_partialDeriv_partialDeriv_partialDeriv_le hf 1 a b]

/-! ### Parity on the open upper half-plane -/

/-- A function odd in `x₀` on the open upper half-plane and differentiable there has `∂₀f` even
and `∂₁f` odd there. -/
private theorem partialDeriv_of_odd {f : ℝ^2 → ℝ} (hf : ∀ y : ℝ^2, 0 < y 1 → f (𝐑 0 y) = -f y)
    (hd : ∀ y : ℝ^2, 0 < y 1 → DifferentiableAt ℝ f y) {y : ℝ^2} (hy : 0 < y 1) :
    (∂[0] f) (𝐑 0 y) = (∂[0] f) y ∧ (∂[1] f) (𝐑 0 y) = -(∂[1] f) y := by
  have hev : (fun z ↦ f (𝐑 0 z)) =ᶠ[𝓝 y] fun z ↦ -f z := by
    filter_upwards [isOpen_upperHalfPlane.mem_nhds hy] with z hz using hf z hz
  have hd' := hd (𝐑 0 y) (by rwa [coordinateReflection_zero_apply_one])
  have h0 := PDE.Common.partialDeriv_comp_coordinateReflection_same 0 f y hd'
  have h1 := PDE.Common.partialDeriv_comp_coordinateReflection_of_ne 0 1 (by decide) f y hd'
  rw [partialDeriv_congr_nhds 0 hev] at h0
  rw [partialDeriv_congr_nhds 1 hev] at h1
  have hn : ∀ i : Fin 2, (∂[i] (fun z ↦ -f z)) y = -(∂[i] f) y := fun i ↦
    partialDeriv_neg (f := f)
  rw [hn] at h0 h1
  constructor <;> linarith

/-- A function even in `x₀` on the open upper half-plane and differentiable there has `∂₀f` odd
and `∂₁f` even there. -/
private theorem partialDeriv_of_even {f : ℝ^2 → ℝ} (hf : ∀ y : ℝ^2, 0 < y 1 → f (𝐑 0 y) = f y)
    (hd : ∀ y : ℝ^2, 0 < y 1 → DifferentiableAt ℝ f y) {y : ℝ^2} (hy : 0 < y 1) :
    (∂[0] f) (𝐑 0 y) = -(∂[0] f) y ∧ (∂[1] f) (𝐑 0 y) = (∂[1] f) y := by
  have hev : (fun z ↦ f (𝐑 0 z)) =ᶠ[𝓝 y] f := by
    filter_upwards [isOpen_upperHalfPlane.mem_nhds hy] with z hz using hf z hz
  have hd' := hd (𝐑 0 y) (by rwa [coordinateReflection_zero_apply_one])
  have h0 := PDE.Common.partialDeriv_comp_coordinateReflection_same 0 f y hd'
  have h1 := PDE.Common.partialDeriv_comp_coordinateReflection_of_ne 0 1 (by decide) f y hd'
  rw [partialDeriv_congr_nhds 0 hev] at h0
  rw [partialDeriv_congr_nhds 1 hev] at h1
  constructor <;> linarith

/-- An odd function vanishes on the axis. -/
private theorem eq_zero_of_odd {f : ℝ^2 → ℝ} (hf : ∀ y : ℝ^2, 0 < y 1 → f (𝐑 0 y) = -f y)
    {y : ℝ^2} (hy0 : y 0 = 0) (hy1 : 0 < y 1) : f y = 0 := by
  have h := hf y hy1
  rw [(PDE.Common.coordinateReflection_eq_self_iff 0 y).2 hy0] at h
  linarith

/-! ### The axis -/

/-- If `f` is constant on the segment `{0} × (a, b)` of the axis and differentiable at a point of
it, then `∂₁f = 0` there. -/
private theorem partialDeriv_one_eq_zero_of_axis {f : ℝ^2 → ℝ} {x : ℝ^2} {a b c : ℝ}
    (hx0 : x 0 = 0) (hxa : a < x 1) (hxb : x 1 < b) (hd : DifferentiableAt ℝ f x)
    (hf : ∀ y : ℝ^2, y 0 = 0 → a < y 1 → y 1 < b → f y = c) : (∂[1] f) x = 0 := by
  rw [partialDeriv_eq_deriv_coordinateLine 1 x hd]
  have hev : f ∘ coordinateLine 1 x =ᶠ[𝓝 (x 1)] fun _ ↦ c := by
    filter_upwards [Ioo_mem_nhds hxa hxb] with t ht
    have e0 : coordinateLine 1 x t 0 = 0 := by
      simp [coordinateLine, hx0]
    have e1 : coordinateLine 1 x t 1 = t := by
      simp [coordinateLine]
    exact hf _ e0 (by rw [e1]; exact ht.1) (by rw [e1]; exact ht.2)
  rw [hev.deriv_eq, deriv_const]

/-- The norm of a point of the axis. -/
private theorem norm_eq_of_apply_zero_eq_zero {y : ℝ^2} (hy0 : y 0 = 0) (hy1 : 0 ≤ y 1) :
    ‖y‖ = y 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hy0, norm_zero, Real.norm_eq_abs, sq_abs]
  simp [Real.sqrt_sq hy1]

/-- **The horizontal mean value bound**: if `f` vanishes at the foot `(0, x₁)` of `x` on the axis
and `‖Df‖ ≤ B` on the horizontal segment between them, then `|f(x)| ≤ B x₀`. -/
private theorem abs_le_mul_of_axis {f : ℝ^2 → ℝ} {x : ℝ^2} (hx0 : 0 ≤ x 0) {B : ℝ}
    (hf0 : f (x - x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0)
    (hd : ∀ p : ℝ^2, p 1 = x 1 → 0 ≤ p 0 → p 0 ≤ x 0 →
      DifferentiableAt ℝ f p ∧ ‖fderiv ℝ f p‖ ≤ B) :
    |f x| ≤ B * x 0 := by
  set x' := x - x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with hx'
  have hmem : ∀ p ∈ segment ℝ x' x, p 1 = x 1 ∧ 0 ≤ p 0 ∧ p 0 ≤ x 0 := by
    rintro p ⟨a, b, ha, hb, hab, rfl⟩
    have s0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
    have s1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
    have e1 : (a • x' + b • x) 1 = x 1 := by
      simp only [hx', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, s1]
      linear_combination x 1 * hab
    have e0 : (a • x' + b • x) 0 = b * x 0 := by
      simp only [hx', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, s0]
      ring
    refine ⟨e1, ?_, ?_⟩
    · rw [e0]; positivity
    · rw [e0]; nlinarith
  have h := (convex_segment x' x).norm_image_sub_le_of_norm_fderiv_le
    (fun p hp ↦ (hd p (hmem p hp).1 (hmem p hp).2.1 (hmem p hp).2.2).1)
    (fun p hp ↦ (hd p (hmem p hp).1 (hmem p hp).2.1 (hmem p hp).2.2).2)
    (left_mem_segment ℝ x' x) (right_mem_segment ℝ x' x)
  rw [hf0, sub_zero, Real.norm_eq_abs] at h
  have hn : ‖x - x'‖ = x 0 := by
    rw [hx', sub_sub_cancel, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hx0]
  rwa [hn] at h

/-- **The truncated temperature has no vertical derivative on the axis** inside the disc of
radius `ν`: there `θ̄₀ = m_ν + θ̄` and `θ̄(0, x₁) = 0`. -/
theorem partialDeriv_one_truncatedProfile_snd_eq_zero (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    {ν : ℝ} (hν : 0 < ν) {x : ℝ^2} (hx0 : x 0 = 0) (hx1 : 0 < x 1) (hxν : ‖x‖ < ν) :
    (∂[1] (truncatedProfile P χ ν).2) x = 0 := by
  have hθ4 : ContDiffOn ℝ 4 P.temperature upperHalfPlane :=
    hP.temperature_regular.contDiffOn.mono fun y (hy : 0 < y 1) ↦ hy.le
  have hd : DifferentiableAt ℝ (truncatedProfile P χ ν).2 x := by
    rw [truncatedProfile_snd]
    exact ((contDiff_truncationCutoff hχ).contDiffAt.mul (contDiffAt_const.add
      (hθ4.contDiffAt (isOpen_upperHalfPlane.mem_nhds hx1)))).differentiableAt (by norm_num)
  refine partialDeriv_one_eq_zero_of_axis (a := 0) (b := ν) (c := truncationLevel P ν) hx0 hx1
    (by rwa [norm_eq_of_apply_zero_eq_zero hx0 hx1.le] at hxν) hd fun y hy0 hy1 hyν ↦ ?_
  have hyn : ‖y‖ ≤ ν := by rw [norm_eq_of_apply_zero_eq_zero hy0 hy1.le]; exact hyν.le
  rw [truncatedProfile_snd_eq hχ hν hyn, hP.symmetric.temperature_axis y hy0 hy1.le, add_zero]

/-! ### The power bounds -/

/-- Far bounds in terms of `⟨x⟩` with a nonpositive exponent and near bounds give the two-scale
bounds. -/
private theorem isPowerBoundOn_of_bounds {s : Set (ℝ^2)} {f : ℝ^2 → ℝ} {p q K : ℝ} (hK : 0 ≤ K)
    (hq : q ≤ 0) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hfar : ∀ x ∈ s, |f x| ≤ K * (1 + ‖x‖) ^ q ∧ ‖fderiv ℝ f x‖ ≤ K * (1 + ‖x‖) ^ q)
    (hnear : ∀ x ∈ s, ‖x‖ ≤ 1 → |f x| ≤ K * ‖x‖ ^ p ∧ ‖fderiv ℝ f x‖ ≤ K * ‖x‖ ^ (p - 1)) :
    PDE.Analysis.IsPowerBoundOn s f p q K :=
  PDE.Analysis.IsPowerBoundOn.of_near_far hd hnear fun x hx h1 ↦ by
    have hr : 0 < ‖x‖ := lt_of_lt_of_le one_pos h1
    have hle : (1 + ‖x‖) ^ q ≤ ‖x‖ ^ q := Real.rpow_le_rpow_of_nonpos hr (by linarith) hq
    exact ⟨(hfar x hx).1.trans (mul_le_mul_of_nonneg_left hle hK),
      (hfar x hx).2.trans (mul_le_mul_of_nonneg_left hle hK)⟩

private theorem far_bound {K a b r e₁ e₂ q : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (h1 : e₁ ≤ q)
    (h2 : e₂ ≤ q) (ha : a ≤ K * (1 + r) ^ e₁) (hb : b ≤ 2 * K * (1 + r) ^ e₂) :
    a ≤ 4 * K * (1 + r) ^ q ∧ b ≤ 4 * K * (1 + r) ^ q := by
  have hr1 : 1 ≤ 1 + r := by linarith
  have k1 := Real.rpow_le_rpow_of_exponent_le hr1 h1
  have k2 := Real.rpow_le_rpow_of_exponent_le hr1 h2
  have hq := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + r) q
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left k1 hK, mul_le_mul_of_nonneg_left k2 hK]

private theorem near_zero {K a b r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) (hr1 : r ≤ 1) (ha : a ≤ K)
    (hb : b ≤ 2 * K) : a ≤ 4 * K * r ^ (0 : ℝ) ∧ b ≤ 4 * K * r ^ ((0 : ℝ) - 1) := by
  have h1 : 1 ≤ r ^ ((0 : ℝ) - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by norm_num)
  rw [Real.rpow_zero]
  constructor <;> nlinarith

private theorem near_one {K a b r x₀ : ℝ} (hK : 0 ≤ K) (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ r)
    (ha : a ≤ 2 * K * x₀) (hb : b ≤ 2 * K) :
    a ≤ 4 * K * r ^ (1 : ℝ) ∧ b ≤ 4 * K * r ^ ((1 : ℝ) - 1) := by
  rw [Real.rpow_one, sub_self, Real.rpow_zero]
  constructor <;> nlinarith

/-- **The two-scale power bounds of the derivatives of the truncated profile**, uniformly in
`ν ≥ 2`, on every set of points with `x₀ ≥ 0`, `x₁ > 0`: `∂₀ω̄₀` with the exponents
`(0, -4/3)`, `∂₁ω̄₀` with `(1, -4/3)`, `∂₀θ̄₀` with `(1, -2/3)`, `∂₁θ̄₀` with `(2, -2/3)`,
`∂₀∂₀θ̄₀` with `(0, -5/3)` and the other second derivatives of `θ̄₀` with `(1, -5/3)`. These are
the factors of the lower order operator that carry the profile. Proof: far from the origin the
bounds of `exists_norm_iteratedFDeriv_truncatedProfile_le`; near it the vanishing on the axis,
by parity or because `θ̄₀` is constant on the axis below `ν`, and the mean value theorem along
the horizontal segment from the axis. -/
theorem exists_isPowerBoundOn_truncatedProfile (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ν : ℝ, 2 ≤ ν → ∀ s : Set (ℝ^2), (∀ x ∈ s, 0 ≤ x 0 ∧ 0 < x 1) →
      PDE.Analysis.IsPowerBoundOn s (∂[0] (truncatedProfile P χ ν).1) 0 (-(4 / 3)) K ∧
      PDE.Analysis.IsPowerBoundOn s (∂[1] (truncatedProfile P χ ν).1) 1 (-(4 / 3)) K ∧
      PDE.Analysis.IsPowerBoundOn s (∂[0] (truncatedProfile P χ ν).2) 1 (-(2 / 3)) K ∧
      PDE.Analysis.IsPowerBoundOn s (∂[1] (truncatedProfile P χ ν).2) 2 (-(2 / 3)) K ∧
      PDE.Analysis.IsPowerBoundOn s (∂[0] (∂[0] (truncatedProfile P χ ν).2)) 0 (-(5 / 3)) K ∧
      PDE.Analysis.IsPowerBoundOn s (∂[1] (∂[0] (truncatedProfile P χ ν).2)) 1 (-(5 / 3)) K ∧
      PDE.Analysis.IsPowerBoundOn s (∂[0] (∂[1] (truncatedProfile P χ ν).2)) 1 (-(5 / 3)) K ∧
      PDE.Analysis.IsPowerBoundOn s (∂[1] (∂[1] (truncatedProfile P χ ν).2)) 1 (-(5 / 3)) K := by
  obtain ⟨K₀, hK₀, hQ⟩ := exists_norm_iteratedFDeriv_truncatedProfile_le hP hχ
  refine ⟨4 * K₀, by positivity, fun ν hν s hs ↦ ?_⟩
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  set Q₁ := (truncatedProfile P χ ν).1 with hQ₁
  set Q₂ := (truncatedProfile P χ ν).2 with hQ₂
  -- the bounds at the points of the open upper half-plane
  have hint : ∀ p : ℝ^2, 0 < p 1 →
      (∀ i : Fin 2, DifferentiableAt ℝ (∂[i] Q₁) p ∧
        |(∂[i] Q₁) p| ≤ K₀ * (1 + ‖p‖) ^ (-(4 / 3) : ℝ) ∧
        ‖fderiv ℝ (∂[i] Q₁) p‖ ≤ 2 * K₀ * (1 + ‖p‖) ^ (-(7 / 3) : ℝ)) ∧
      (∀ i : Fin 2, DifferentiableAt ℝ (∂[i] Q₂) p ∧
        |(∂[i] Q₂) p| ≤ K₀ * (1 + ‖p‖) ^ (-(2 / 3) : ℝ) ∧
        ‖fderiv ℝ (∂[i] Q₂) p‖ ≤ 2 * K₀ * (1 + ‖p‖) ^ (-(5 / 3) : ℝ)) ∧
      (∀ i j : Fin 2, DifferentiableAt ℝ (∂[i] (∂[j] Q₂)) p ∧
        |(∂[i] (∂[j] Q₂)) p| ≤ K₀ * (1 + ‖p‖) ^ (-(5 / 3) : ℝ) ∧
        ‖fderiv ℝ (∂[i] (∂[j] Q₂)) p‖ ≤ 2 * K₀ * (1 + ‖p‖) ^ (-(8 / 3) : ℝ)) := by
    intro p hp
    obtain ⟨h1, h2, hk⟩ := hQ ν hν1 p hp
    have k1 := hk 1 le_rfl (by norm_num)
    have k2 := hk 2 (by norm_num) (by norm_num)
    have k3 := hk 3 (by norm_num) le_rfl
    rw [show (-(1 / 3 : ℝ) - ((1 : ℕ) : ℝ)) = -(4 / 3) by norm_num,
      show ((1 / 3 : ℝ) - ((1 : ℕ) : ℝ)) = -(2 / 3) by norm_num] at k1
    rw [show (-(1 / 3 : ℝ) - ((2 : ℕ) : ℝ)) = -(7 / 3) by norm_num,
      show ((1 / 3 : ℝ) - ((2 : ℕ) : ℝ)) = -(5 / 3) by norm_num] at k2
    rw [show ((1 / 3 : ℝ) - ((3 : ℕ) : ℝ)) = -(8 / 3) by norm_num] at k3
    refine ⟨fun i ↦ ⟨?_, ?_, ?_⟩, fun i ↦ ⟨?_, ?_, ?_⟩, fun i j ↦ ⟨?_, ?_, ?_⟩⟩
    · exact (h1.partialDeriv i (k := 3) (by norm_num)).differentiableAt (by norm_num)
    · exact (abs_partialDeriv_le (h1.of_le (by norm_num)) i).trans k1.1
    · exact (norm_fderiv_partialDeriv_le (h1.of_le (by norm_num)) i).trans (by linarith [k2.1])
    · exact (h2.partialDeriv i (k := 3) (by norm_num)).differentiableAt (by norm_num)
    · exact (abs_partialDeriv_le (h2.of_le (by norm_num)) i).trans k1.2
    · exact (norm_fderiv_partialDeriv_le (h2.of_le (by norm_num)) i).trans (by linarith [k2.2])
    · exact ((h2.partialDeriv j (k := 3) (by norm_num)).partialDeriv i (k := 2)
        (by norm_num)).differentiableAt (by norm_num)
    · exact (abs_partialDeriv_partialDeriv_le (h2.of_le (by norm_num)) i j).trans k2.2
    · exact (norm_fderiv_partialDeriv_partialDeriv_le (h2.of_le (by norm_num)) i j).trans
        (by linarith [k3.2])
  have hle1 : ∀ (p : ℝ^2) (e : ℝ), e ≤ 0 → (1 + ‖p‖) ^ e ≤ 1 := fun p e he ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg p]) he
  have hD1 : ∀ (i : Fin 2) (y : ℝ^2), 0 < y 1 →
      DifferentiableAt ℝ (∂[i] Q₁) y ∧ ‖fderiv ℝ (∂[i] Q₁) y‖ ≤ 2 * K₀ := fun i y hy ↦
    ⟨((hint y hy).1 i).1, ((hint y hy).1 i).2.2.trans
      (mul_le_of_le_one_right (by positivity) (hle1 y _ (by norm_num)))⟩
  have hD2 : ∀ (i : Fin 2) (y : ℝ^2), 0 < y 1 →
      DifferentiableAt ℝ (∂[i] Q₂) y ∧ ‖fderiv ℝ (∂[i] Q₂) y‖ ≤ 2 * K₀ := fun i y hy ↦
    ⟨((hint y hy).2.1 i).1, ((hint y hy).2.1 i).2.2.trans
      (mul_le_of_le_one_right (by positivity) (hle1 y _ (by norm_num)))⟩
  have hD3 : ∀ (i j : Fin 2) (y : ℝ^2), 0 < y 1 →
      DifferentiableAt ℝ (∂[i] (∂[j] Q₂)) y ∧ ‖fderiv ℝ (∂[i] (∂[j] Q₂)) y‖ ≤ 2 * K₀ :=
    fun i j y hy ↦ ⟨((hint y hy).2.2 i j).1, ((hint y hy).2.2 i j).2.2.trans
      (mul_le_of_le_one_right (by positivity) (hle1 y _ (by norm_num)))⟩
  -- parity
  have hdQ₁ : ∀ y : ℝ^2, 0 < y 1 → DifferentiableAt ℝ Q₁ y := fun y hy ↦
    (hQ ν hν1 y hy).1.differentiableAt (by norm_num)
  have hdQ₂ : ∀ y : ℝ^2, 0 < y 1 → DifferentiableAt ℝ Q₂ y := fun y hy ↦
    (hQ ν hν1 y hy).2.1.differentiableAt (by norm_num)
  have hoddQ₁ : ∀ y : ℝ^2, 0 < y 1 → Q₁ (𝐑 0 y) = -Q₁ y := fun y hy ↦
    isTangentiallyOdd_truncatedProfile_fst hP y hy.le
  have hevenQ₂ : ∀ y : ℝ^2, 0 < y 1 → Q₂ (𝐑 0 y) = Q₂ y := fun y hy ↦
    isTangentiallyEven_truncatedProfile_snd hP y hy.le
  have hodd₁Q₁ : ∀ y : ℝ^2, 0 < y 1 → (∂[1] Q₁) (𝐑 0 y) = -(∂[1] Q₁) y := fun y hy ↦
    (partialDeriv_of_odd hoddQ₁ hdQ₁ hy).2
  have hodd₀Q₂ : ∀ y : ℝ^2, 0 < y 1 → (∂[0] Q₂) (𝐑 0 y) = -(∂[0] Q₂) y := fun y hy ↦
    (partialDeriv_of_even hevenQ₂ hdQ₂ hy).1
  have heven₁Q₂ : ∀ y : ℝ^2, 0 < y 1 → (∂[1] Q₂) (𝐑 0 y) = (∂[1] Q₂) y := fun y hy ↦
    (partialDeriv_of_even hevenQ₂ hdQ₂ hy).2
  have hodd₁₀Q₂ : ∀ y : ℝ^2, 0 < y 1 → (∂[1] (∂[0] Q₂)) (𝐑 0 y) = -(∂[1] (∂[0] Q₂)) y :=
    fun y hy ↦ (partialDeriv_of_odd hodd₀Q₂ (fun z hz ↦ (hD2 0 z hz).1) hy).2
  have hodd₀₁Q₂ : ∀ y : ℝ^2, 0 < y 1 → (∂[0] (∂[1] Q₂)) (𝐑 0 y) = -(∂[0] (∂[1] Q₂)) y :=
    fun y hy ↦ (partialDeriv_of_even heven₁Q₂ (fun z hz ↦ (hD2 1 z hz).1) hy).1
  -- the axis
  have haxis₁ : ∀ y : ℝ^2, y 0 = 0 → 0 < y 1 → y 1 < ν → (∂[1] Q₂) y = 0 :=
    fun y hy0 hy1 hyν ↦ partialDeriv_one_truncatedProfile_snd_eq_zero hP hχ hν0 hy0 hy1
      (by rwa [norm_eq_of_apply_zero_eq_zero hy0 hy1.le])
  have haxis₁₁ : ∀ y : ℝ^2, y 0 = 0 → 0 < y 1 → y 1 < ν → (∂[1] (∂[1] Q₂)) y = 0 :=
    fun y hy0 hy1 hyν ↦ partialDeriv_one_eq_zero_of_axis (a := 0) (b := ν) (c := 0) hy0 hy1 hyν
      (hD2 1 y hy1).1 fun z hz0 hz1 hzν ↦ haxis₁ z hz0 hz1 hzν
  have hfoot : ∀ x : ℝ^2, (x - x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 0 ∧
      (x - x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = x 1 := fun x ↦ by
    constructor <;> simp
  have hodd_bound : ∀ (g : ℝ^2 → ℝ) (B : ℝ), (∀ y : ℝ^2, 0 < y 1 → g (𝐑 0 y) = -g y) →
      (∀ y : ℝ^2, 0 < y 1 → DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y‖ ≤ B) →
      ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → |g x| ≤ B * x 0 := by
    intro g B hg hgd x hx0 hx1
    exact abs_le_mul_of_axis hx0 (eq_zero_of_odd hg (hfoot x).1 (by rw [(hfoot x).2]; exact hx1))
      fun p hp1 _ _ ↦ hgd p (by rw [hp1]; exact hx1)
  have haxis_bound : ∀ (g : ℝ^2 → ℝ) (B : ℝ),
      (∀ y : ℝ^2, y 0 = 0 → 0 < y 1 → y 1 < ν → g y = 0) →
      (∀ y : ℝ^2, 0 < y 1 → DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y‖ ≤ B) →
      ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → x 1 < ν → |g x| ≤ B * x 0 := by
    intro g B hg hgd x hx0 hx1 hxν
    exact abs_le_mul_of_axis hx0 (hg _ (hfoot x).1 (by rw [(hfoot x).2]; exact hx1)
      (by rw [(hfoot x).2]; exact hxν)) fun p hp1 _ _ ↦ hgd p (by rw [hp1]; exact hx1)
  have hx0n : ∀ x : ℝ^2, 0 ≤ x 0 → x 0 ≤ ‖x‖ := fun x hx ↦
    (le_abs_self _).trans (abs_apply_le_norm x 0)
  have hx1n : ∀ x : ℝ^2, x 1 ≤ ‖x‖ := fun x ↦ (le_abs_self _).trans (abs_apply_le_norm x 1)
  have hpos : ∀ x ∈ s, 0 < ‖x‖ := fun x hx ↦ lt_of_lt_of_le (hs x hx).2 (hx1n x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `∂₀ω̄₀`
    refine isPowerBoundOn_of_bounds (by positivity) (by norm_num)
      (fun x hx ↦ ((hint x (hs x hx).2).1 0).1) (fun x hx ↦ ?_) fun x hx h1 ↦ ?_
    · obtain ⟨-, ha, hb⟩ := (hint x (hs x hx).2).1 0
      exact far_bound hK₀ (norm_nonneg x) le_rfl (by norm_num) ha hb
    · obtain ⟨-, ha, -⟩ := (hint x (hs x hx).2).1 0
      exact near_zero hK₀ (hpos x hx) h1
        (ha.trans (mul_le_of_le_one_right hK₀ (hle1 x _ (by norm_num))))
        (hD1 0 x (hs x hx).2).2
  · -- `∂₁ω̄₀`
    refine isPowerBoundOn_of_bounds (by positivity) (by norm_num)
      (fun x hx ↦ ((hint x (hs x hx).2).1 1).1) (fun x hx ↦ ?_) fun x hx _ ↦ ?_
    · obtain ⟨-, ha, hb⟩ := (hint x (hs x hx).2).1 1
      exact far_bound hK₀ (norm_nonneg x) le_rfl (by norm_num) ha hb
    · exact near_one hK₀ (hs x hx).1 (hx0n x (hs x hx).1)
        (hodd_bound _ _ hodd₁Q₁ (hD1 1) x (hs x hx).1 (hs x hx).2) (hD1 1 x (hs x hx).2).2
  · -- `∂₀θ̄₀`
    refine isPowerBoundOn_of_bounds (by positivity) (by norm_num)
      (fun x hx ↦ ((hint x (hs x hx).2).2.1 0).1) (fun x hx ↦ ?_) fun x hx _ ↦ ?_
    · obtain ⟨-, ha, hb⟩ := (hint x (hs x hx).2).2.1 0
      exact far_bound hK₀ (norm_nonneg x) le_rfl (by norm_num) ha hb
    · exact near_one hK₀ (hs x hx).1 (hx0n x (hs x hx).1)
        (hodd_bound _ _ hodd₀Q₂ (hD2 0) x (hs x hx).1 (hs x hx).2) (hD2 0 x (hs x hx).2).2
  · -- `∂₁θ̄₀`, which vanishes to second order on the axis
    refine isPowerBoundOn_of_bounds (by positivity) (by norm_num)
      (fun x hx ↦ ((hint x (hs x hx).2).2.1 1).1) (fun x hx ↦ ?_) fun x hx h1 ↦ ?_
    · obtain ⟨-, ha, hb⟩ := (hint x (hs x hx).2).2.1 1
      exact far_bound hK₀ (norm_nonneg x) le_rfl (by norm_num) ha hb
    · obtain ⟨hx0, hx1⟩ := hs x hx
      have hxν : x 1 < ν := by linarith [hx1n x]
      have hseg : ∀ p : ℝ^2, p 1 = x 1 → 0 ≤ p 0 → p 0 ≤ x 0 →
          DifferentiableAt ℝ (∂[1] Q₂) p ∧ ‖fderiv ℝ (∂[1] Q₂) p‖ ≤ 4 * K₀ * x 0 := by
        intro p hp1 hp0 hpx
        have hp1' : 0 < p 1 := by rw [hp1]; exact hx1
        refine ⟨(hD2 1 p hp1').1, (norm_fderiv_le_sum_norm_partialDeriv _ p).trans ?_⟩
        rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
        have e0 := hodd_bound _ _ hodd₀₁Q₂ (hD3 0 1) p hp0 hp1'
        have e1 := haxis_bound _ _ haxis₁₁ (hD3 1 1) p hp0 hp1' (by rw [hp1]; exact hxν)
        nlinarith
      have hval := abs_le_mul_of_axis hx0 (haxis₁ _ (hfoot x).1
        (by rw [(hfoot x).2]; exact hx1) (by rw [(hfoot x).2]; exact hxν)) hseg
      have hder := (hseg x rfl hx0 le_rfl).2
      have hxn := hx0n x hx0
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
      have hsq : x 0 * x 0 ≤ ‖x‖ ^ 2 := by nlinarith
      have hK4 : (0 : ℝ) ≤ 4 * K₀ := by positivity
      constructor
      · calc |(∂[1] Q₂) x| ≤ 4 * K₀ * x 0 * x 0 := hval
          _ = 4 * K₀ * (x 0 * x 0) := by ring
          _ ≤ 4 * K₀ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hK4
      · exact hder.trans (mul_le_mul_of_nonneg_left hxn hK4)
  · -- `∂₀∂₀θ̄₀`
    refine isPowerBoundOn_of_bounds (by positivity) (by norm_num)
      (fun x hx ↦ ((hint x (hs x hx).2).2.2 0 0).1) (fun x hx ↦ ?_) fun x hx h1 ↦ ?_
    · obtain ⟨-, ha, hb⟩ := (hint x (hs x hx).2).2.2 0 0
      exact far_bound hK₀ (norm_nonneg x) le_rfl (by norm_num) ha hb
    · obtain ⟨-, ha, -⟩ := (hint x (hs x hx).2).2.2 0 0
      exact near_zero hK₀ (hpos x hx) h1
        (ha.trans (mul_le_of_le_one_right hK₀ (hle1 x _ (by norm_num))))
        (hD3 0 0 x (hs x hx).2).2
  · -- `∂₁∂₀θ̄₀`
    refine isPowerBoundOn_of_bounds (by positivity) (by norm_num)
      (fun x hx ↦ ((hint x (hs x hx).2).2.2 1 0).1) (fun x hx ↦ ?_) fun x hx _ ↦ ?_
    · obtain ⟨-, ha, hb⟩ := (hint x (hs x hx).2).2.2 1 0
      exact far_bound hK₀ (norm_nonneg x) le_rfl (by norm_num) ha hb
    · exact near_one hK₀ (hs x hx).1 (hx0n x (hs x hx).1)
        (hodd_bound _ _ hodd₁₀Q₂ (hD3 1 0) x (hs x hx).1 (hs x hx).2)
        (hD3 1 0 x (hs x hx).2).2
  · -- `∂₀∂₁θ̄₀`
    refine isPowerBoundOn_of_bounds (by positivity) (by norm_num)
      (fun x hx ↦ ((hint x (hs x hx).2).2.2 0 1).1) (fun x hx ↦ ?_) fun x hx _ ↦ ?_
    · obtain ⟨-, ha, hb⟩ := (hint x (hs x hx).2).2.2 0 1
      exact far_bound hK₀ (norm_nonneg x) le_rfl (by norm_num) ha hb
    · exact near_one hK₀ (hs x hx).1 (hx0n x (hs x hx).1)
        (hodd_bound _ _ hodd₀₁Q₂ (hD3 0 1) x (hs x hx).1 (hs x hx).2)
        (hD3 0 1 x (hs x hx).2).2
  · -- `∂₁∂₁θ̄₀`
    refine isPowerBoundOn_of_bounds (by positivity) (by norm_num)
      (fun x hx ↦ ((hint x (hs x hx).2).2.2 1 1).1) (fun x hx ↦ ?_) fun x hx h1 ↦ ?_
    · obtain ⟨-, ha, hb⟩ := (hint x (hs x hx).2).2.2 1 1
      exact far_bound hK₀ (norm_nonneg x) le_rfl (by norm_num) ha hb
    · have hxν : x 1 < ν := by linarith [hx1n x]
      exact near_one hK₀ (hs x hx).1 (hx0n x (hs x hx).1)
        (haxis_bound _ _ haxis₁₁ (hD3 1 1) x (hs x hx).1 (hs x hx).2 hxν)
        (hD3 1 1 x (hs x hx).2).2

end Euler.BoundaryBlowup
