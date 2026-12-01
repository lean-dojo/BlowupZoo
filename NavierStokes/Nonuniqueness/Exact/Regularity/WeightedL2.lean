/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.Forcing
public import PDE.Analysis.Integration.WeightedMoments
import Mathlib.MeasureTheory.Function.L2Space
import PDE.Analysis.Calculus.SymbolDecay.Global
import PDE.Analysis.MeasureTheory.Lp.SymbolDecay
import PDE.FDeriv.Calculus
import PDE.FDeriv.PartialDeriv.Regularity

/-!
# Step 1 of the proof of Proposition 4: `|ξ| U_near` and `|ξ| ∇U_near` are square integrable

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, pp. 13-14, "Step 1: `L²`-level
estimate", ending with

> `|ξ| U_near ∈ L²`, `|ξ| ∇U_near ∈ L²`. (2.19)

## Motivation

`U_near` is smooth and square integrable with all derivatives. Does it decay? The first step
towards the rate `O(|ξ|⁻²)` of Proposition 4 is a weighted `L²` bound: the equation (2.17) of
`U_near` has a drift `-½ ξ·∇` that produces a positive multiple of the weighted norm, and a
forcing that decays like `|ξ|⁻³`.

## The idea

Pair (2.17) with `χ_R φ_L U_near`, where `φ_L` is the bounded version of `|ξ|²` and `χ_R` a
cutoff, and let `R → ∞`. The weighted energy identity turns the left side into
`∫ φ_L |∇U_near|² + ¼ ∫ φ_L |U_near|²` plus terms with derivatives of the weight. Of these,
`¼ ξ·∇φ_L |U_near|²` is nonnegative because `φ_L` increases along rays, and the others are
controlled by `|Δφ_L| ≲ 1` and `|∇φ_L| ≲ √φ_L`. On the right the forcing and `(Ũ·∇)U_far`
carry one more power of decay than is needed, and the pressure is integrated by parts onto the
weight, where `|∇φ_L| ≲ √φ_L` and `P ∈ L²` suffice. Every product is split by Young's
inequality with fixed constants, so that a fraction of `∫ φ_L |U_near|²` is absorbed on the
left. The result is a bound that does not depend on `L`, and Fatou's lemma gives (2.19).

## Main results

* `NearFieldEquation`: what the proof of Proposition 4 uses about `U_near`, `U_far` and the
  pressure. It is a hypothesis on a triple `(u, b, P)`, with a bound `M` for `u + b`.
* `NearFieldEquation.integral_truncatedNormSq_le` (scope: all triples with `NearFieldEquation`,
  all `L > 0`): `∫ φ_L |∇u|² + (1/16) ∫ φ_L |u|² ≤ C` with `C` independent of `L`.
* `NearFieldEquation.integrable_norm_sq_mul` (scope: all such triples): `|ξ|² |u|²` and
  `|ξ|² Σᵢ|∂ᵢu|²` are integrable.
* `NearFieldEquation.memLp_norm_smul` (scope: all such triples): (2.19), the same in `L²` form.

## Readings

The paper writes the bounds with `≲` and the square root of the weighted norm, "`≲ 1 +
√⟨U_near, φ_L U_near⟩`". Here each product is split with Young's inequality, which gives the
same absorption without square roots of integrals.

## Relations

Uses `PDE.Analysis.integrable_norm_sq_mul_of_similarityPairing`, the second-moment theorem of
the self-similar equation. It contains the weighted energy estimate
`PDE.Analysis.integral_weight_mul_energy_le` with the weight `PDE.Analysis.truncatedNormSq` and
both limits, `R → ∞` and `L → ∞`. The equation enters through `similarityPairing_eq_inner`,
which is (2.17). Step 2 applies the same theorems to the derivatives of `U_near` and uses the
conclusion of this step.

## What stays open

Nothing here.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set SobolevSpace.Approximation
open PDE.Analysis
open scoped ContDiff Topology InnerProductSpace Gradient

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

/-- **The setting of the proof of Proposition 4** (pp. 13-16): a smooth field `u` (the near
field `U_near`) with all derivatives square integrable, a smooth background `b` (the far field
`U_far`) of symbol decay `-1` whose forcing (2.7) has symbol decay `-3`, both divergence free,
with `u + b` bounded by `M`, and a smooth square-integrable pressure `P` such that `u + b`
solves the profile equation at every point, which is (2.17). -/
structure NearFieldEquation (u b : ℝ^3 → ℝ^3) (P : ℝ^3 → ℝ) (M : ℝ) : Prop where
  /-- "`U_near` is smooth" (p. 13). -/
  contDiff_u : ContDiff ℝ ∞ u
  /-- "`U_far ∈ C^∞`" (p. 10). -/
  contDiff_b : ContDiff ℝ ∞ b
  /-- The pressure is smooth. -/
  contDiff_P : ContDiff ℝ ∞ P
  /-- "`U_near ∈ H^∞`" (p. 13): every derivative of `u` is square integrable. -/
  memLp_u : ∀ k, MemLp (iteratedFDeriv ℝ k u) 2 volume
  /-- "`∇ · U_near = 0`" (2.6). -/
  divergence_u : ∀ x, PDE.divergence u x = 0
  /-- "`div U_far = 0`" (2.2). -/
  divergence_b : ∀ x, PDE.divergence b x = 0
  /-- The far field decays like `|ξ|⁻¹` with all derivatives, from (2.5). -/
  decay_b : HasSymbolDecay (-1) b
  /-- "`∇ᵏF(ξ) = O(|ξ|^{-3-k})`" (2.7). -/
  decay_forcing : HasSymbolDecay (-3) (forcing b)
  /-- "`Ũ ∈ L^∞`" (2.16), with the bound `M`. -/
  bound : ∀ x, ‖u x + b x‖ ≤ M
  /-- "`‖P‖ ≲ ‖Ũ‖²_{L⁴} ≲ 1`" (p. 14): the pressure is square integrable. -/
  memLp_P : MemLp P 2 volume
  /-- "`‖∇P |ξ|^{α/2}‖ ≲ ‖∇(Ũ ⊗ Ũ) |ξ|^{α/2}‖`" for `α = 0` (p. 15): the pressure gradient is
  square integrable. -/
  memLp_gradP : MemLp (fderiv ℝ P) 2 volume
  /-- "(2.6) holds in a strong sense" (p. 13): the profile equation of `u + b` with the
  pressure `P`, at every point. -/
  eq : ∀ x, stationaryVelocityOperator (fun y ↦ u y + b y) x + gradient P x = 0

/-- The right side of the energy form of (2.17) without the pressure: `F - (Ũ·∇)U_far`. -/
def residual (u b : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ^3 :=
  forcing b x - fderiv ℝ b x (u x + b x)

namespace NearFieldEquation

variable {u b : ℝ^3 → ℝ^3} {P : ℝ^3 → ℝ} {M : ℝ} (D : NearFieldEquation u b P M)
include D

/-- The near field is square integrable. -/
theorem memLp_two : MemLp u 2 volume := by
  have h := (D.memLp_u 0).norm
  simp only [norm_iteratedFDeriv_zero] at h
  exact (memLp_norm_iff D.contDiff_u.continuous.aestronglyMeasurable).mp h

/-- The derivative of the near field is square integrable. -/
theorem memLp_fderiv : MemLp (fderiv ℝ u) 2 volume := by
  have h := (D.memLp_u 1).norm
  simp only [norm_iteratedFDeriv_one] at h
  exact (memLp_norm_iff (D.contDiff_u.continuous_fderiv (by simp)).aestronglyMeasurable).mp h

/-- `|u|²` is integrable. -/
theorem integrable_norm_sq : Integrable fun x ↦ ‖u x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm D.contDiff_u.continuous.aestronglyMeasurable).mp D.memLp_two

/-- `Σᵢ |∂ᵢu|²` is integrable. -/
theorem integrable_sum_norm_partialDeriv_sq :
    Integrable fun x ↦ ∑ i : Fin 3, ‖∂[i] u x‖ ^ 2 :=
  integrable_sum_norm_partialDeriv_sq_of_memLp (D.contDiff_u.of_le (by simp)) D.memLp_fderiv

/-- `P²` is integrable. -/
theorem integrable_sq_pressure : Integrable fun x ↦ P x ^ 2 := by
  have h := (memLp_two_iff_integrable_sq_norm
    D.contDiff_P.continuous.aestronglyMeasurable).mp D.memLp_P
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- The profile `u + b` is divergence free. -/
theorem divergence_add (x : ℝ^3) : PDE.divergence (fun y ↦ u y + b y) x = 0 := by
  rw [PDE.divergence_add_of_differentiableAt (D.contDiff_u.differentiable (by simp) x)
    (D.contDiff_b.differentiable (by simp) x), D.divergence_u, D.divergence_b, add_zero]

/-- The bound of the profile is nonnegative. -/
theorem bound_nonneg : 0 ≤ M :=
  (norm_nonneg _).trans (D.bound 0)

/-- The residual `F - (Ũ·∇)U_far` is continuous. -/
theorem continuous_residual : Continuous (residual u b) :=
  (contDiff_forcing D.contDiff_b).continuous.sub
    ((D.contDiff_b.continuous_fderiv (by simp)).clm_apply
      (D.contDiff_u.continuous.add D.contDiff_b.continuous))

/-- `|ξ| (F - (Ũ·∇)U_far)` is square integrable: `F = O(|ξ|⁻³)`, `∇U_far = O(|ξ|⁻²)`,
`U_far = O(|ξ|⁻¹)` and `U_near ∈ L²`. This is the bound "`‖|ξ| F‖`, `‖|ξ| Ũ·∇U_far‖ ≲ 1`" of
p. 14. -/
theorem integrable_norm_sq_mul_residual :
    Integrable fun x ↦ ‖x‖ ^ 2 * ‖residual u b x‖ ^ 2 := by
  obtain ⟨CF, hCF0, hCF⟩ := D.decay_forcing.exists_bound_one_add_norm
    (contDiff_forcing D.contDiff_b) (k := 0) (by norm_num)
  obtain ⟨C0, hC00, hC0⟩ := D.decay_b.exists_bound_one_add_norm D.contDiff_b (k := 0)
    (by norm_num)
  obtain ⟨C1, hC10, hC1⟩ := D.decay_b.exists_bound_one_add_norm D.contDiff_b (k := 1)
    (by norm_num)
  have hF : ∀ x, ‖forcing b x‖ ≤ CF / (1 + ‖x‖) ^ 3 := fun x ↦ by simpa using hCF x
  have hb0 : ∀ x, ‖b x‖ ≤ C0 / (1 + ‖x‖) := fun x ↦ by simpa using hC0 x
  have hb1 : ∀ x, ‖fderiv ℝ b x‖ ≤ C1 / (1 + ‖x‖) ^ 2 := fun x ↦ by
    simpa [norm_iteratedFDeriv_one] using hC1 x
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖x‖ • residual u b x) volume :=
    (continuous_norm.smul D.continuous_residual).aestronglyMeasurable
  have hC : 0 ≤ CF + C1 * C0 := add_nonneg hCF0 (mul_nonneg hC10 hC00)
  have hg₁ : MemLp (fun x : ℝ^3 ↦ (CF + C1 * C0) / (1 + ‖x‖) ^ 2) 2 volume :=
    Radial.memLp_const_div_one_add_norm_pow hC (by
      simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]
      norm_num)
  have hg₂ : MemLp (fun x ↦ C1 * ‖u x‖) 2 volume := D.memLp_two.norm.const_mul C1
  have hmem : MemLp (fun x ↦ ‖x‖ • residual u b x) 2 volume := by
    refine (hg₁.add hg₂).mono' hmeas (.of_forall fun x ↦ ?_)
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
    have hxt : ‖x‖ ≤ 1 + ‖x‖ := by linarith
    have hres : ‖residual u b x‖ ≤
        ‖forcing b x‖ + ‖fderiv ℝ b x‖ * (‖u x‖ + ‖b x‖) :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (((fderiv ℝ b x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))))
    have h1 : ‖x‖ * ‖forcing b x‖ ≤ CF / (1 + ‖x‖) ^ 2 := by
      calc ‖x‖ * ‖forcing b x‖ ≤ (1 + ‖x‖) * (CF / (1 + ‖x‖) ^ 3) :=
            mul_le_mul hxt (hF x) (norm_nonneg _) (by positivity)
        _ = CF / (1 + ‖x‖) ^ 2 := by
            field_simp
    have h2 : ‖x‖ * (‖fderiv ℝ b x‖ * ‖b x‖) ≤ C1 * C0 / (1 + ‖x‖) ^ 2 := by
      calc ‖x‖ * (‖fderiv ℝ b x‖ * ‖b x‖)
          ≤ (1 + ‖x‖) * (C1 / (1 + ‖x‖) ^ 2 * (C0 / (1 + ‖x‖))) :=
            mul_le_mul hxt (mul_le_mul (hb1 x) (hb0 x) (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = C1 * C0 / (1 + ‖x‖) ^ 2 := by
            field_simp
    have h3 : ‖x‖ * (‖fderiv ℝ b x‖ * ‖u x‖) ≤ C1 * ‖u x‖ := by
      have h : ‖x‖ * ‖fderiv ℝ b x‖ ≤ C1 := by
        calc ‖x‖ * ‖fderiv ℝ b x‖ ≤ (1 + ‖x‖) * (C1 / (1 + ‖x‖) ^ 2) :=
              mul_le_mul hxt (hb1 x) (norm_nonneg _) (by positivity)
          _ = C1 / (1 + ‖x‖) := by
              field_simp
          _ ≤ C1 := div_le_self hC10 (by linarith)
      calc ‖x‖ * (‖fderiv ℝ b x‖ * ‖u x‖) = ‖x‖ * ‖fderiv ℝ b x‖ * ‖u x‖ := by ring
        _ ≤ C1 * ‖u x‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    rw [Pi.add_apply, norm_smul, norm_norm]
    calc ‖x‖ * ‖residual u b x‖
        ≤ ‖x‖ * (‖forcing b x‖ + ‖fderiv ℝ b x‖ * (‖u x‖ + ‖b x‖)) :=
          mul_le_mul_of_nonneg_left hres hx0
      _ = ‖x‖ * ‖forcing b x‖ + ‖x‖ * (‖fderiv ℝ b x‖ * ‖b x‖) +
            ‖x‖ * (‖fderiv ℝ b x‖ * ‖u x‖) := by ring
      _ ≤ CF / (1 + ‖x‖) ^ 2 + C1 * C0 / (1 + ‖x‖) ^ 2 + C1 * ‖u x‖ := by linarith
      _ = (CF + C1 * C0) / (1 + ‖x‖) ^ 2 + C1 * ‖u x‖ := by ring
  have h := (memLp_two_iff_integrable_sq_norm hmeas).mp hmem
  simpa only [norm_smul, norm_norm, mul_pow] using h

/-- **Equation (2.17) paired with the near field**, in the form the weighted estimate takes:
the pairing of the self-similar operator with `u` is `⟨F - (Ũ·∇)U_far, u⟩ - ∇P·u`. -/
theorem similarityPairing_eq (x : ℝ^3) :
    similarityPairing (-(1 / 2)) u (fun y ↦ u y + b y) x =
      ⟪residual u b x, u x⟫_ℝ - fderiv ℝ P x (u x) := by
  rw [similarityPairing_eq_inner (D.contDiff_u.of_le (by simp)).contDiffAt
    (D.contDiff_b.of_le (by simp)).contDiffAt (D.eq x), inner_sub_left, inner_gradient_left]
  rfl

/-- **The estimate of Step 1, uniform in `L`** (p. 14): "`⟨U_near, φ_L U_near⟩ +
⟨∇U_near, φ_L ∇U_near⟩` has a uniform bound in `L`". It is the weighted energy estimate with the
weight `φ_L`, which increases along rays, so that the drift leaves the coefficient
`-½ + ¾ = ¼`, of which Young's inequality uses up `3/16`. -/
theorem integral_truncatedNormSq_le : ∃ C : ℝ, ∀ L : ℝ, 0 < L →
    (∫ x, truncatedNormSq L x * ∑ i : Fin 3, ‖∂[i] u x‖ ^ 2) +
      (1 / 16 : ℝ) * ∫ x, truncatedNormSq L x * ‖u x‖ ^ 2 ≤ C := by
  obtain ⟨C, hC⟩ := exists_integral_truncatedNormSq_mul_energy_le
    (D.contDiff_u.of_le (by simp)) D.divergence_u
    ((D.contDiff_u.add D.contDiff_b).of_le (by simp)) D.divergence_add D.bound
    (D.contDiff_P.of_le (by simp)) D.continuous_residual D.similarityPairing_eq
    D.integrable_sum_norm_partialDeriv_sq D.integrable_norm_sq
    D.integrable_norm_sq_mul_residual D.integrable_sq_pressure
  have e : (-(1 / 2) + ((3 : ℕ) : ℝ) / 4 - 3 / 16 : ℝ) = 1 / 16 := by norm_num
  refine ⟨C, fun L hL ↦ ?_⟩
  have h := hC L hL
  rwa [e] at h

/-- **Step 1 of the proof of Proposition 4** (pp. 13-14), as integrals: `|ξ|² |U_near|²` and
`|ξ|² Σᵢ|∂ᵢU_near|²` are integrable. This is the second-moment theorem of the self-similar
equation, `PDE.Analysis.integrable_norm_sq_mul_of_similarityPairing`, for (2.17): the
coefficient `c + n/4 = -½ + ¾` exceeds `3/16`. -/
theorem integrable_norm_sq_mul : Integrable (fun x ↦ ‖x‖ ^ 2 * ‖u x‖ ^ 2) ∧
    Integrable (fun x ↦ ‖x‖ ^ 2 * ∑ i : Fin 3, ‖∂[i] u x‖ ^ 2) :=
  integrable_norm_sq_mul_of_similarityPairing (D.contDiff_u.of_le (by simp)) D.divergence_u
    ((D.contDiff_u.add D.contDiff_b).of_le (by simp)) D.divergence_add D.bound
    (D.contDiff_P.of_le (by simp)) D.continuous_residual D.similarityPairing_eq (by norm_num)
    D.integrable_sum_norm_partialDeriv_sq D.integrable_norm_sq
    D.integrable_norm_sq_mul_residual D.integrable_sq_pressure

/-- **Equation (2.19)** (p. 14): `|ξ| U_near ∈ L²` and `|ξ| ∇U_near ∈ L²`. This is
`integrable_norm_sq_mul` in `L²` form, with `|∇u|² ≤ Σᵢ|∂ᵢu|²`. -/
theorem memLp_norm_smul : MemLp (fun x ↦ ‖x‖ • u x) 2 volume ∧
    MemLp (fun x ↦ ‖x‖ • fderiv ℝ u x) 2 volume :=
  ⟨memLp_two_smul_of_sq_mul_le
      (continuous_norm.smul D.contDiff_u.continuous).aestronglyMeasurable
      D.integrable_norm_sq_mul.1 fun _ ↦ le_rfl,
    memLp_two_smul_of_sq_mul_le
      (continuous_norm.smul (D.contDiff_u.continuous_fderiv (by simp))).aestronglyMeasurable
      D.integrable_norm_sq_mul.2 fun x ↦
        mul_le_mul_of_nonneg_left (PDE.norm_fderiv_sq_le_sum_norm_partialDeriv_sq u x)
          (by positivity)⟩

end NearFieldEquation

end NavierStokes.Nonuniqueness.Exact
