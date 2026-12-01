/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.LowerOperatorSplit
public import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds

/-!
# Hölder bounds of the η and ξ components of the lower order operator

## Motivation

The lower order operator of the cylinder contains derivatives of the transport of the truncated
temperature by the velocity remainder `u_R`. Are they small, with the scale `C_l` as a factor,
in the weighted Hölder form that the norms of the energy need? (step 4 of the Euler outline, the
lower order operator of Part I, Section 6.4.4; questions `bb-steps` and `bb-euler`)

## The idea

On `quadrantDisc ρ` (`ρ ≥ 1`, `C_l ρ ≤ 1/256`) the weighted function `ψ₂ ∂ₖ(u_R·∇θ̄₀)` is bounded
and `1/2`-Hölder with the constant `K C_l M ρ`. With the split
`∂ₖ(u_R·∇θ̄₀) = -H₁ₖ E₀ + H₀ₖ E₁ + Tₖ`, `Eⱼ = (r^{-1/2} - 1) ∂ⱼθ̄₀`:

* the corrected-Hessian products of Part I, Section 6.4.4:
  `ψ₂ Hⱼₖ Eⱼ' = (ψ₁ Hⱼₖ)(Eⱼ' ψ₂/ψ₁)`, where `ψ₁ H` is bounded and `1/2`-Hölder by Lemma 6.12
  (`exists_abs_correctedHessian_sub_le`) and the multiplier `Eⱼ' ψ₂/ψ₁` is bounded and Lipschitz
  with a factor `C_l ρ^{2/3}` (exponents `(3/2, 2/3)`);
* the regular part: `ψ₂ Tₖ` has the exponents `(1/2, 1/2)`, so it is `1/2`-Hölder by
  `HolderSpace.norm_sub_le_of_rpow_bounds`.

The same split gives `|∂ₖ(u_R·∇θ̄₀)| ≤ K C_l M min(|x|, 1)³ max(|x|, 1)^{1/2}`.

## Main results

* `exists_holder_partialDeriv_advectiveDerivative`: `ψ₂ ∂ₖ(u_R·∇θ̄₀)` is bounded and
  `1/2`-Hölder on `quadrantDisc ρ` with the constant `K C_l M ρ` (all profiles with `P.Spec`,
  all truncation cutoffs, `ν ≥ 2`, all supported rescaled streams whose main source has
  `‖Ω‖_{X₁} ≤ M`; `K` is not computed).
* `exists_abs_partialDeriv_advectiveDerivative_le`: the pointwise bound
  `|∂ₖ(u_R·∇θ̄₀)| ≤ K C_l M min(|x|, 1)³ max(|x|, 1)^{1/2}` (the same scope).
* `exists_isPowerBoundOn_advectiveDerivative_fst`: `u_R·∇ω̄₀` has the exponents `(3, 2/3)` with
  the constant `K C_l M` (the same scope).
* `exists_isPowerBoundOn_wallFactor`: the wall factor `r^{-4} - 1` has the exponents `(1, 1)` and
  the multiplier `(r^{-4} - 1) ψ₁/ψ₂` the exponents `(1, 2/3)`, with the constant `K C_l` (all
  scales with `C_l ρ ≤ 1/256`).
* `exists_isBoundedHolderOn_correctedHessian`: `ψ₁ H` is a bounded Hölder function on the disc,
  with the constant `C M` (all `X₁` sources).

## Relations

The split is `exists_lowerOperator_split` (`LowerOperatorSplit.lean`), with the terms of
`LowerOperatorTerms.lean`; Lemma 6.12 is `exists_abs_correctedHessian_sub_le`
(`Velocity/HessianHolder.lean`); the power bounds `IsPowerBoundOn` of the weights and of the
truncated profile are those of the modules that `LowerOperatorSplit.lean` imports.
`LowerComparison.lean` uses the four bounds for the field `lower` of `InnerComparisons`
(`exists_lowerComparisons`). No other module uses them.

## What stays open

Nothing in this module. The bound `‖Ω‖_{X₁} ≤ M` of the main source is a hypothesis; at the
comparison times it comes from the energy. The constants are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Lemma 6.12, Section 6.4.4.
-/

@[expose] public section

noncomputable section

open Set Filter Metric Boussinesq.BoundaryBlowup PDE.Analysis PDE.Common
open SobolevSpace.Approximation (radialCutoff)
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- `ψ₁ H` as a bounded Hölder function on the disc, from Lemma 6.12. -/
theorem exists_isBoundedHolderOn_correctedHessian : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M → ∀ (ρ : ℝ) (j k : Fin 2),
      HolderSpace.IsBoundedHolderOn (1 / 2) (quadrantDisc ρ)
        (fun x ↦ holderWeight 0 x * correctedHessian (radialCutoff 1) Ω j k x) (C * M) := by
  have hχ : ContDiff ℝ 1 (radialCutoff (n := 2) 1) :=
    SobolevSpace.Approximation.contDiff_radialCutoff 1 (k := 1)
  obtain ⟨C, hC, hH⟩ := exists_abs_correctedHessian_sub_le (ρ₁ := 2) hχ one_pos
    (fun x hx ↦ SobolevSpace.Approximation.radialCutoff_eq_one one_pos hx)
    (fun x hx ↦ SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm one_pos
      (by linarith))
  refine ⟨C, hC, fun Ω M hΩ ρ j k ↦ ⟨fun x hx ↦ ?_, fun x hx z hz ↦ ?_⟩⟩
  · rw [abs_mul, abs_of_nonneg (holderWeight_zero_nonneg x)]
    exact ((hH hΩ j k).1 x hx.2.1)
  · exact (hH hΩ j k).2 x z hx.2.1 hz.2.1

/-- **The η and ξ components in Hölder form**: for `ν ≥ 2`, an `X₁` main source with
`‖Ω‖_{X₁} ≤ M`, `ρ ≥ 1` and `C_l ρ ≤ 1/256`, on `quadrantDisc ρ` the function
`ψ₂ ∂ₖ(u_R·∇θ̄₀)` is bounded and `1/2`-Hölder with the constant `K C_l M ρ`. This is the Hölder
part of the bound of the lower order operator in `X₂` and `X₃`. Proof: the split of
`∂ₖ(u_R·∇θ̄₀)` into two corrected-Hessian products and a regular part; each product is a bounded
Hölder function times a bounded Lipschitz multiplier, and the regular part is Hölder by its
value and gradient bounds. -/
theorem exists_holder_partialDeriv_advectiveDerivative (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃ν c S M ρ : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, 2 ≤ ν →
      IsSupportedRescaledStream c S ω φ → IsSource (mainSource c ω φ) M → 1 ≤ ρ →
      c * ρ ≤ 1 / 256 → ∀ k : Fin 2,
        HolderSpace.IsBoundedHolderOn (1 / 2) (quadrantDisc ρ)
          (fun x ↦ holderWeight 1 x * (∂[k] (PDE.advectiveDerivative (velocityRemainder c φ)
            (truncatedProfile P χ ν).2)) x) (K * c * M * ρ) := by
  obtain ⟨Ks, hKs, hsplit⟩ := exists_lowerOperator_split hP hχ
  obtain ⟨Kw, hKw, hw⟩ := exists_isPowerBoundOn_holderWeight
  obtain ⟨KQ, hKQ, hQ⟩ := exists_isPowerBoundOn_truncatedProfile hP hχ
  obtain ⟨CH, hCH, hH⟩ := exists_isBoundedHolderOn_correctedHessian
  refine ⟨1000 * ((1 + Ks) * (1 + Kw) ^ 3 * (1 + KQ) * (1 + CH)), by positivity,
    fun ν c S M ρ ω φ hν hS hΩ hρ hcρ k ↦ ?_⟩
  set Λ := (1 + Ks) * (1 + Kw) ^ 3 * (1 + KQ) * (1 + CH) with hΛ
  have hc := hS.scale_pos
  have hM := hΩ.nonneg
  have hcM : 0 ≤ c * M := mul_nonneg hc.le hM
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  have hsρ : ∀ x ∈ quadrantDisc ρ, ‖x‖ ≤ ρ := fun _ hx ↦ norm_le_of_mem_quadrantDisc hx
  obtain ⟨T, hT, hid⟩ := hsplit hν hS hΩ hρ hcρ k
  obtain ⟨-, hψ₂, hψ₁i, -⟩ := hw (quadrantDisc ρ) hs
  obtain ⟨-, -, hq0, hq1, -⟩ := hQ ν hν (quadrantDisc ρ) fun x hx ↦ ⟨hx.1, hx.2.1⟩
  have he := isPowerBoundOn_inverseFactor_sub_one hc hcρ
  set Ω := mainSource c ω φ
  set Q₂ := (truncatedProfile P χ ν).2
  set V := PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).2
  -- the multipliers
  have hm0 := (((he.mul hq0 hs).mul hψ₂ hs).mul hψ₁i hs).mono hs
    (by norm_num : (1 : ℝ) ≤ 1 + 1 + -(5 / 2) + 2)
    (by norm_num : (1 + -(2 / 3) + 1 / 6 + 1 / 6 : ℝ) ≤ 2 / 3) le_rfl
  have hm1 := (((he.mul hq1 hs).mul hψ₂ hs).mul hψ₁i hs).mono hs
    (by norm_num : (1 : ℝ) ≤ 1 + 2 + -(5 / 2) + 2)
    (by norm_num : (1 + -(2 / 3) + 1 / 6 + 1 / 6 : ℝ) ≤ 2 / 3) le_rfl
  have hm0H := hm0.isBoundedHolderOn_of_one (convex_quadrantDisc ρ) hs hρ hsρ (by norm_num)
    (α := 1 / 2) (by norm_num) (by norm_num)
  have hm1H := hm1.isBoundedHolderOn_of_one (convex_quadrantDisc ρ) hs hρ hsρ (by norm_num)
    (α := 1 / 2) (by norm_num) (by norm_num)
  have hP0 := (hH hΩ ρ 1 k).mul hm0H
  have hP1 := (hH hΩ ρ 0 k).mul hm1H
  -- the regular part
  have hψT := ((hψ₂.mul hT hs).of_eq (fun _ ↦ rfl) (p'' := 1 / 2) (q'' := 1 / 2) (by norm_num)
    (by norm_num) rfl).isBoundedHolderOn (convex_quadrantDisc ρ) hs hρ hsρ (by norm_num)
  have hψpos : ∀ x ∈ quadrantDisc ρ, holderWeight 0 x ≠ 0 := fun x hx ↦
    (lt_of_lt_of_le (Real.rpow_pos_of_pos (norm_pos_iff.2 (hs x hx)) _)
      (holderWeight_bounds (hs x hx)).1).ne'
  -- constants
  have hKs := hKs; have hKw := hKw; have hKQ := hKQ; have hCH := hCH
  have hΛ0 : 0 ≤ Λ := by positivity
  have hle1 : CH * KQ * Kw ^ 2 ≤ Λ := by
    have h1 : CH ≤ 1 + CH := by linarith
    have h2 : KQ ≤ 1 + KQ := by linarith
    have h3 : Kw ^ 2 ≤ (1 + Kw) ^ 3 := by nlinarith [sq_nonneg Kw]
    have h4 : 1 ≤ 1 + Ks := by linarith
    calc CH * KQ * Kw ^ 2 ≤ (1 + CH) * (1 + KQ) * (1 + Kw) ^ 3 := by gcongr
      _ ≤ (1 + Ks) * ((1 + CH) * (1 + KQ) * (1 + Kw) ^ 3) :=
          le_mul_of_one_le_left (by positivity) h4
      _ = Λ := by rw [hΛ]; ring
  have hle2 : Kw * Ks ≤ Λ := by
    have h3 : Kw ≤ (1 + Kw) ^ 3 := by nlinarith [sq_nonneg Kw]
    have h4 : 1 ≤ (1 + KQ) * (1 + CH) := by nlinarith
    calc Kw * Ks ≤ (1 + Kw) ^ 3 * (1 + Ks) := by gcongr; linarith
      _ ≤ (1 + Kw) ^ 3 * (1 + Ks) * ((1 + KQ) * (1 + CH)) :=
          le_mul_of_one_le_right (by positivity) h4
      _ = Λ := by rw [hΛ]; ring
  have hle3 : KQ * Kw ≤ Λ := by
    have h3 : Kw ≤ (1 + Kw) ^ 3 := by nlinarith [sq_nonneg Kw]
    have h4 : 1 ≤ (1 + Ks) * (1 + CH) := by nlinarith
    calc KQ * Kw ≤ (1 + KQ) * (1 + Kw) ^ 3 := by gcongr; linarith
      _ ≤ (1 + KQ) * (1 + Kw) ^ 3 * ((1 + Ks) * (1 + CH)) :=
          le_mul_of_one_le_right (by positivity) h4
      _ = Λ := by rw [hΛ]; ring
  have hρ23 : ρ ^ (2 / 3 : ℝ) ≤ ρ := by
    calc ρ ^ (2 / 3 : ℝ) ≤ ρ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hρ (by norm_num)
      _ = ρ := Real.rpow_one ρ
  have hρ1 : ρ ^ ((1 / 2 : ℝ) + 1 / 2) = ρ := by norm_num
  refine ((hP0.neg.add hP1).add hψT).congr (fun x hx ↦ ?_) |>.mono ?_
  · simp only [hid x hx]
    field_simp [hψpos x hx]
  · rw [hρ1]
    have hcMρ : 0 ≤ c * M * ρ := by positivity
    have hcMρ23 : c * M * ρ ^ (2 / 3 : ℝ) ≤ c * M * ρ := mul_le_mul_of_nonneg_left hρ23 hcM
    have := mul_le_mul_of_nonneg_left hle1 (by positivity : (0 : ℝ) ≤ 512 * (c * M * ρ))
    have := mul_le_mul_of_nonneg_left hle2 (by positivity : (0 : ℝ) ≤ 12 * (c * M * ρ))
    have := mul_le_mul_of_nonneg_left hcMρ23 (by positivity : (0 : ℝ) ≤ 512 * (CH * KQ * Kw ^ 2))
    nlinarith only [this, hcMρ, hΛ0, mul_le_mul_of_nonneg_left hle1
      (by positivity : (0 : ℝ) ≤ 512 * (c * M * ρ)), mul_le_mul_of_nonneg_left hle2
      (by positivity : (0 : ℝ) ≤ 12 * (c * M * ρ))]

/-- **The η and ξ components pointwise**: under the hypotheses of
`exists_holder_partialDeriv_advectiveDerivative`,
`|∂ₖ(u_R·∇θ̄₀)| ≤ K C_l M min(|x|, 1)³ max(|x|, 1)^{1/2}` on `quadrantDisc ρ`. -/
theorem exists_abs_partialDeriv_advectiveDerivative_le (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃ν c S M ρ : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, 2 ≤ ν →
      IsSupportedRescaledStream c S ω φ → IsSource (mainSource c ω φ) M → 1 ≤ ρ →
      c * ρ ≤ 1 / 256 → ∀ k : Fin 2, ∀ x ∈ quadrantDisc ρ,
        |(∂[k] (PDE.advectiveDerivative (velocityRemainder c φ)
          (truncatedProfile P χ ν).2)) x| ≤
          K * c * M * min ‖x‖ 1 ^ (3 : ℝ) * max ‖x‖ 1 ^ (1 / 2 : ℝ) := by
  obtain ⟨Ks, hKs, hsplit⟩ := exists_lowerOperator_split hP hχ
  obtain ⟨Kw, hKw, hw⟩ := exists_isPowerBoundOn_holderWeight
  obtain ⟨KQ, hKQ, hQ⟩ := exists_isPowerBoundOn_truncatedProfile hP hχ
  obtain ⟨CH, hCH, hH⟩ := exists_isBoundedHolderOn_correctedHessian
  refine ⟨1000 * ((1 + Ks) * (1 + Kw) ^ 3 * (1 + KQ) * (1 + CH)), by positivity,
    fun ν c S M ρ ω φ hν hS hΩ hρ hcρ k x hx ↦ ?_⟩
  set Λ := (1 + Ks) * (1 + Kw) ^ 3 * (1 + KQ) * (1 + CH) with hΛ
  have hc := hS.scale_pos
  have hM := hΩ.nonneg
  have hcM : 0 ≤ c * M := mul_nonneg hc.le hM
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  obtain ⟨T, hT, hid⟩ := hsplit hν hS hΩ hρ hcρ k
  obtain ⟨-, -, hψ₁i, -⟩ := hw (quadrantDisc ρ) hs
  obtain ⟨-, -, hq0, hq1, -⟩ := hQ ν hν (quadrantDisc ρ) fun x hx ↦ ⟨hx.1, hx.2.1⟩
  have he := isPowerBoundOn_inverseFactor_sub_one hc hcρ
  set Ω := mainSource c ω φ
  set Q₂ := (truncatedProfile P χ ν).2
  set V := PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).2
  have hψpos : holderWeight 0 x ≠ 0 :=
    (lt_of_lt_of_le (Real.rpow_pos_of_pos (norm_pos_iff.2 (hs x hx)) _)
      (holderWeight_bounds (hs x hx)).1).ne'
  have hΛ0 : 0 ≤ Λ := by positivity
  have hE0 := ((he.mul hq0 hs).mul hψ₁i hs).mono hs (by norm_num : (3 : ℝ) ≤ 1 + 1 + 2)
    (by norm_num : (1 + -(2 / 3) + 1 / 6 : ℝ) ≤ 1 / 2) le_rfl
  have hE1 := ((he.mul hq1 hs).mul hψ₁i hs).mono hs (by norm_num : (3 : ℝ) ≤ 1 + 2 + 2)
    (by norm_num : (1 + -(2 / 3) + 1 / 6 : ℝ) ≤ 1 / 2) le_rfl
  have hT' := hT.mono hs le_rfl (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) le_rfl
  have hH1 := (hH hΩ ρ 1 k).abs_le x hx
  have hH0 := (hH hΩ ρ 0 k).abs_le x hx
  have v0 := (hE0 x hx).abs_le
  have v1 := (hE1 x hx).abs_le
  have vT := (hT' x hx).abs_le
  set m := min ‖x‖ 1 ^ (3 : ℝ) * max ‖x‖ 1 ^ (1 / 2 : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have e : (∂[k] V) x = -((holderWeight 0 x * correctedHessian (radialCutoff 1) Ω 1 k x) *
      (((inverseFactor c x - 1) * (∂[0] Q₂) x) * (holderWeight 0 x)⁻¹)) +
      (holderWeight 0 x * correctedHessian (radialCutoff 1) Ω 0 k x) *
        (((inverseFactor c x - 1) * (∂[1] Q₂) x) * (holderWeight 0 x)⁻¹) + T x := by
    rw [hid x hx]; field_simp
  rw [e]
  have hb0 : |(holderWeight 0 x * correctedHessian (radialCutoff 1) Ω 1 k x) *
      (((inverseFactor c x - 1) * (∂[0] Q₂) x) * (holderWeight 0 x)⁻¹)| ≤
      CH * M * (2 * (2 * (8 * c) * KQ) * Kw * m) := by
    rw [abs_mul]
    refine mul_le_mul hH1 ?_ (abs_nonneg _) (by positivity)
    have := v0; rw [hm]; linarith
  have hb1 : |(holderWeight 0 x * correctedHessian (radialCutoff 1) Ω 0 k x) *
      (((inverseFactor c x - 1) * (∂[1] Q₂) x) * (holderWeight 0 x)⁻¹)| ≤
      CH * M * (2 * (2 * (8 * c) * KQ) * Kw * m) := by
    rw [abs_mul]
    refine mul_le_mul hH0 ?_ (abs_nonneg _) (by positivity)
    have := v1; rw [hm]; linarith
  have hbT : |T x| ≤ Ks * c * M * m := by have := vT; rw [hm]; linarith
  set A := (holderWeight 0 x * correctedHessian (radialCutoff 1) Ω 1 k x) *
    (((inverseFactor c x - 1) * (∂[0] Q₂) x) * (holderWeight 0 x)⁻¹)
  set B := (holderWeight 0 x * correctedHessian (radialCutoff 1) Ω 0 k x) *
    (((inverseFactor c x - 1) * (∂[1] Q₂) x) * (holderWeight 0 x)⁻¹)
  have htri : |-A + B + T x| ≤ |A| + |B| + |T x| := by
    have h1 := abs_add_le (-A + B) (T x)
    have h2 := abs_add_le (-A) B
    rw [abs_neg] at h2
    linarith
  have hcMm : 0 ≤ c * M * m := by positivity
  have hCHΛ : CH * (KQ * Kw) ≤ Λ := by
    have h3 : Kw ≤ (1 + Kw) ^ 3 := by nlinarith [sq_nonneg Kw]
    have h4 : 1 ≤ 1 + Ks := by linarith
    calc CH * (KQ * Kw) ≤ (1 + CH) * ((1 + KQ) * (1 + Kw) ^ 3) := by gcongr <;> linarith
      _ ≤ (1 + Ks) * ((1 + CH) * ((1 + KQ) * (1 + Kw) ^ 3)) :=
          le_mul_of_one_le_left (by positivity) h4
      _ = Λ := by rw [hΛ]; ring
  have h2 : Ks ≤ Λ := by
    have h5 : (1 : ℝ) ≤ (1 + Kw) ^ 3 * (1 + KQ) * (1 + CH) := by
      have : (1 : ℝ) ≤ (1 + Kw) ^ 3 := one_le_pow₀ (by linarith)
      have h6 : (1 : ℝ) ≤ (1 + Kw) ^ 3 * (1 + KQ) := by nlinarith
      nlinarith
    calc Ks ≤ 1 + Ks := by linarith
      _ ≤ (1 + Ks) * ((1 + Kw) ^ 3 * (1 + KQ) * (1 + CH)) :=
          le_mul_of_one_le_right (by positivity) h5
      _ = Λ := by rw [hΛ]; ring
  calc |-A + B + T x| ≤ |A| + |B| + |T x| := htri
    _ ≤ CH * M * (2 * (2 * (8 * c) * KQ) * Kw * m) + CH * M * (2 * (2 * (8 * c) * KQ) * Kw * m) +
        Ks * c * M * m := add_le_add (add_le_add hb0 hb1) hbT
    _ = 64 * (CH * (KQ * Kw)) * (c * M * m) + Ks * (c * M * m) := by ring
    _ ≤ 64 * Λ * (c * M * m) + Λ * (c * M * m) :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) hcMm)
          (mul_le_mul_of_nonneg_right h2 hcMm)
    _ ≤ 1000 * Λ * c * M * m := by nlinarith only [mul_nonneg hΛ0 hcMm]
    _ = 1000 * Λ * c * M * min ‖x‖ 1 ^ (3 : ℝ) * max ‖x‖ 1 ^ (1 / 2 : ℝ) := by rw [hm]; ring

/-- **The transport part of the ω component**: on `quadrantDisc ρ`, `u_R·∇ω̄₀` has the exponents
`(3, 2/3)` with the constant `K C_l M`. -/
theorem exists_isPowerBoundOn_advectiveDerivative_fst (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃ν c S M ρ : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, 2 ≤ ν →
      IsSupportedRescaledStream c S ω φ → IsSource (mainSource c ω φ) M → 1 ≤ ρ →
      c * ρ ≤ 1 / 256 →
        IsPowerBoundOn (quadrantDisc ρ)
          (PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).1) 3 (2 / 3)
          (K * c * M) := by
  obtain ⟨Ku, hKu, hu⟩ := exists_isPowerBoundOn_velocityRemainder
  obtain ⟨KQ, hKQ, hQ⟩ := exists_isPowerBoundOn_truncatedProfile hP hχ
  refine ⟨4 * Ku * KQ, by positivity, fun ν c S M ρ ω φ hν hS hΩ hρ hcρ ↦ ?_⟩
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  obtain ⟨hu0, hu1⟩ := hu hS hΩ hρ hcρ
  obtain ⟨hq0, hq1, -⟩ := hQ ν hν (quadrantDisc ρ) fun x hx ↦ ⟨hx.1, hx.2.1⟩
  rw [advectiveDerivative_velocityRemainder_eq]
  exact (((hu0.mul hq0 hs).mono hs le_rfl (by norm_num : (2 + -(4 / 3) : ℝ) ≤ 2 / 3)
    le_rfl).add ((hu1.mul hq1 hs).mono hs (by norm_num : (3 + 0 : ℝ) ≤ 2 + 1)
    (by norm_num : (2 + -(4 / 3) : ℝ) ≤ 2 / 3) le_rfl)).of_eq (fun _ ↦ rfl) (by norm_num) rfl
    (by ring)

/-- **The wall factor**: on `quadrantDisc ρ`, `r^{-4} - 1 = w⁸ - 1` has the exponents `(1, 1)`
and the multiplier `(r^{-4} - 1) ψ₁/ψ₂` the exponents `(1, 2/3)`, with the constant `K C_l`. -/
theorem exists_isPowerBoundOn_wallFactor : ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃c ρ : ℝ⦄, 0 < c → 1 ≤ ρ →
    c * ρ ≤ 1 / 256 →
      IsPowerBoundOn (quadrantDisc ρ) (fun x ↦ inverseFactor c x ^ 8 - 1) 1 1 (K * c) ∧
      IsPowerBoundOn (quadrantDisc ρ) (fun x ↦ (inverseFactor c x ^ 8 - 1) * holderWeight 0 x *
        (holderWeight 1 x)⁻¹) 1 (2 / 3) (K * c) := by
  obtain ⟨Kw, hKw, hw⟩ := exists_isPowerBoundOn_holderWeight
  refine ⟨2 * (2 * (2 * 8 * 4) * 19) * 649 * (1 + 4 * Kw * Kw), by positivity,
    fun c ρ hc hρ hcρ ↦ ?_⟩
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  obtain ⟨hw1, hw2, -, -⟩ := isPowerBoundOn_inverseFactor_pow hc hρ hcρ
  have he := isPowerBoundOn_inverseFactor_sub_one hc hcρ
  have hw4 : IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ inverseFactor c y ^ 4) 0 0 648 :=
    (hw2.mul hw2 hs).of_eq (fun y ↦ by ring) (by norm_num) (by norm_num) (by norm_num)
  have h1 : IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ inverseFactor c y + 1) 0 0 4 :=
    (hw1.add (IsPowerBoundOn.const 1)).of_eq (fun _ ↦ rfl) rfl rfl (by norm_num)
  have h2 : IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ inverseFactor c y ^ 2 + 1) 0 0 19 :=
    (hw2.add (IsPowerBoundOn.const 1)).of_eq (fun _ ↦ rfl) rfl rfl (by norm_num)
  have h4 : IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ inverseFactor c y ^ 4 + 1) 0 0 649 :=
    (hw4.add (IsPowerBoundOn.const 1)).of_eq (fun _ ↦ rfl) rfl rfl (by norm_num)
  have hf : IsPowerBoundOn (quadrantDisc ρ) (fun x ↦ inverseFactor c x ^ 8 - 1) 1 1
      (2 * (2 * (2 * (8 * c) * 4) * 19) * 649) :=
    (((he.mul h1 hs).mul h2 hs).mul h4 hs).of_eq (fun y ↦ by ring) (by norm_num) (by norm_num)
      rfl
  obtain ⟨hψ₁, -, -, hψ₂i⟩ := hw (quadrantDisc ρ) hs
  have hK1 : (2 * (2 * (2 * (8 * c) * 4) * 19) * 649 : ℝ) ≤
      2 * (2 * (2 * 8 * 4) * 19) * 649 * (1 + 4 * Kw * Kw) * c := by
    nlinarith [mul_nonneg (mul_nonneg hKw hKw) hc.le]
  refine ⟨hf.mono hs le_rfl le_rfl hK1, ((hf.mul hψ₁ hs).mul hψ₂i hs).mono hs
    (by norm_num : (1 : ℝ) ≤ 1 + -2 + 5 / 2) (by norm_num : (1 + -(1 / 6) + -(1 / 6) : ℝ) ≤ 2 / 3)
    ?_⟩
  nlinarith [mul_nonneg (mul_nonneg hKw hKw) hc.le]

end Euler.BoundaryBlowup
