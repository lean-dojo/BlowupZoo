/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.WeightedL2
public import PDE.Fluid.NavierStokes.Stationary.HigherRegularity
public import PDE.Spaces.Sobolev.Inequalities.Ladyzhenskaya.Weighted
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space
import PDE.Analysis.Calculus.Gradient
import PDE.Analysis.Calculus.SymbolDecay.Global
import PDE.Analysis.MeasureTheory.Lp.SymbolDecay
import PDE.FDeriv.Calculus
import PDE.FDeriv.Laplacian.Commutation
import PDE.FDeriv.PartialDeriv.Regularity

/-!
# Step 2 of the proof of Proposition 4: `|ξ|² ∇U_near` and `|ξ|² ∇²U_near` are square integrable

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, pp. 14-16, "Step 2: `H¹`-level
estimate", from equation (2.20),

> `-∇U_near - ½ ξ·∇²U_near + (∇Ũ)² + Ũ·∇²Ũ + ∇²P - Δ∇U_near = ∇F`,

to

> `|ξ|² ∇U_near ∈ L²`, `|ξ|² ∇²U_near ∈ L²`. (2.22)

## Motivation

Step 1 bounds `|ξ| U_near` and `|ξ| ∇U_near` in `L²`. For the rate `O(|ξ|⁻²)` one needs two
more powers on the derivatives. Which equation do the derivatives of `U_near` solve, and does
the weighted estimate of Step 1 run again for it, with the weights `|ξ|²` and `|ξ|⁴`?

## The idea

Differentiate (2.17) in the direction `eₖ`. The drift `-½ ξ·∇` gives back itself plus `-½ ∂ₖ`,
so the zeroth-order coefficient changes from `-½` to `-1`. The convection term gives
`(Ũ·∇)∂ₖŨ + (∂ₖŨ·∇)Ũ`; the first contains the transport of `∂ₖU_near` by `Ũ`, which stays on
the left, and the rest goes to the right. The result has the same form as (2.17), with
`∂ₖU_near` for `U_near`, `∂ₖP` for `P`, and the right side
`Gₖ = ∂ₖF - (Ũ·∇)∂ₖU_far - (∂ₖŨ·∇)Ũ`.

The paper pairs this with `χ_R φ_L |ξ|^α ∇U_near` for `α = 0` and then `α = 2`.

* `α = 0`. The coefficient of `∫ φ_L |∂ₖu|²` is `-1 + ¾ = -¼`, which is negative, but
  `|ξ| ∂ₖu ∈ L²` is known from (2.19). The right side needs `|ξ| Gₖ ∈ L²`, where the only term
  that is not a matter of decay is `|ξ| |∇u|²`; it is bounded by `‖∇u‖_∞ |ξ| |∇u|`. The result
  is `|ξ| ∇²U_near ∈ L²`.
* `α = 2`. The weight `φ_L |ξ|²` gains `½` from the drift, so the coefficient is `¼`. The right
  side needs `|ξ|² Gₖ ∈ L²`, hence `|ξ| ∇u ∈ L⁴`. This holds because `|ξ| ∂ⱼu` is in `H¹(ℝ³)`,
  by (2.19) and the case `α = 0`. The pressure needs `|ξ| ∇P ∈ L²`, which is a hypothesis here.

## Main results

* `residualDeriv`: the right side of (2.20) for the `k`th derivative, without the pressure.
* `NearFieldEquation.similarityPairing_partialDeriv_eq` (scope: all triples with
  `NearFieldEquation`, all `k`): (2.20) for `∂ₖU_near`, paired with `∂ₖU_near`.
* `NearFieldEquation.integrable_norm_sq_mul_sum_partialDeriv_partialDeriv` (the same scope):
  the intermediate result `|ξ| ∇²U_near ∈ L²`, as integrals.
* `NearFieldEquation.integrable_norm_pow_four_mul_norm_fderiv_pow_four` (the same scope):
  `|ξ|² (∇U_near)² ∈ L²`, which is what (2.21) is used for when `α = 2`.
* `NearFieldEquation.integrable_norm_pow_four_mul` and `NearFieldEquation.memLp_norm_sq_smul_fderiv`
  (all such triples whose pressure has `|ξ| ∇P ∈ L²`): (2.22), as integrals and in `L²` form.
* `NearFieldEquation.integrable_norm_sq_mul_sq_partialDeriv_mul` (all such triples):
  `|ξ| ∇(Ũ ⊗ Ũ) ∈ L²`, the source of the weighted bound of the pressure gradient.

## Readings

In the displayed estimates of p. 15 the drift term of (2.20) is given the coefficient
`(α + 3)/4`. That is the contribution of `-½ ξ·∇²U_near` alone. The term `-∇U_near` of (2.20)
lowers it by one, to `(α - 1)/4`: `¼` for `α = 2`, as the collected estimate on p. 15 prints,
and `-¼` for `α = 0`, where the term is bounded by (2.19). Here the coefficient is the `c = -1`
of `similarityPairing`.

The paper bounds `‖ |ξ|² (∇Ũ)² ‖` by the Gagliardo–Nirenberg inequality with the exponents
`1/2` and `3/2`, and closes the estimate with the powers `3/2` and `3/4` in (2.21). Here only
the finiteness is used: `|ξ| ∇U_near ∈ L⁴` follows from `H¹(ℝ³) ⊂ L⁴(ℝ³)`, and the estimate is
closed by Young's inequality with fixed constants.

The weighted bound of the pressure gradient, "`‖∇P |ξ|^{α/2}‖ ≲ ‖∇(Ũ ⊗ Ũ) |ξ|^{α/2}‖`", is
used for `α = 0` as the field `memLp_gradP` of the setting, and for `α = 2` as the hypothesis
`hP` of (2.22).

## Relations

Uses `nearField_strong_pressure`, `PDE.partialDeriv_fderiv_apply`,
`PDE.partialDeriv_fderiv_apply_self`, `PDE.partialDeriv_gradient` and
`PDE.partialDeriv_laplacian_at` for (2.20);
`PDE.Analysis.integrable_norm_sq_mul_sum_of_similarityPairing` for `α = 0`;
`SobolevSpace.Inequalities.memLp_four_norm_smul` for the `L⁴` bound; and
`PDE.Analysis.integrable_norm_pow_four_mul_of_similarityPairing` for `α = 2`. Step 3 uses (2.19) and
(2.22).

## What stays open

The remark after (2.22), "`|ξ|^l ∇ᵏU_near ∈ L²` for any `l ⩽ k + 1`", is not formalized. The
paper does not use it. Its first new case, `|ξ|³ ∇²U_near ∈ L²`, needs the weight `|ξ|⁴` on
the Hessian of the pressure, which the route of this module (Hardy's inequality on the
Fourier side) does not give for a general function: the bound of
`∫ |x|⁴ |RᵢRⱼ f|²` by `∫ |x|⁴ |f|²` is false in `ℝ³`. The ledger in `Exact/README.md` has the
reason and what would replace it.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open PDE.Analysis
open scoped ContDiff Topology InnerProductSpace Gradient

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

/-- The right side of (2.20) for the `k`th derivative of the near field, without the pressure:
`∂ₖF - (Ũ·∇)∂ₖU_far - (∂ₖŨ·∇)Ũ`, with `Ũ = u + b`. -/
def residualDeriv (k : Fin 3) (u b : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ^3 :=
  ∂[k] (forcing b) x - fderiv ℝ (∂[k] b) x (u x + b x) -
    fderiv ℝ (fun y ↦ u y + b y) x (∂[k] (fun y ↦ u y + b y) x)

namespace NearFieldEquation

variable {u b : ℝ^3 → ℝ^3} {P : ℝ^3 → ℝ} {M : ℝ} (D : NearFieldEquation u b P M)
include D

/-- **Equation (2.20)** (p. 14) for the `k`th derivative of the near field, paired with that
derivative: the self-similar operator with zeroth-order coefficient `-1`, applied to `∂ₖu`, has
the pairing `⟨∂ₖF - (Ũ·∇)∂ₖU_far - (∂ₖŨ·∇)Ũ, ∂ₖu⟩ - ∇(∂ₖP)·∂ₖu`. It is (2.17) differentiated
in the direction `eₖ`. -/
theorem similarityPairing_partialDeriv_eq (k : Fin 3) (x : ℝ^3) :
    similarityPairing (-1) (∂[k] u) (fun y ↦ u y + b y) x =
      ⟪residualDeriv k u b x, ∂[k] u x⟫_ℝ - fderiv ℝ (∂[k] P) x (∂[k] u x) := by
  have hu := D.contDiff_u
  have hb := D.contDiff_b
  have hP := D.contDiff_P
  have hW : ContDiff ℝ ∞ (fun y ↦ u y + b y) := hu.add hb
  -- Equation (2.17) as an identity of functions.
  have hfun : (fun y ↦ (-(1 / 2) : ℝ) • u y - (1 / 2 : ℝ) • fderiv ℝ u y y +
      fderiv ℝ (fun z ↦ u z + b z) y (u y + b y) + gradient P y - PDE.laplacian u y) =
      forcing b :=
    funext fun y ↦ nearField_strong_pressure (hu.of_le (by simp)).contDiffAt
        (hb.of_le (by simp)).contDiffAt
      (D.eq y)
  -- Each of its five terms is differentiable.
  have hd₁ : DifferentiableAt ℝ (fun y ↦ (-(1 / 2) : ℝ) • u y) x :=
    (hu.differentiable (by simp) x).fun_const_smul _
  have hc₂ : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ u y y) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_id
  have hd₂ : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) • fderiv ℝ u y y) x :=
    (hc₂.differentiable (by simp) x).fun_const_smul _
  have hc₃ : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (fun z ↦ u z + b z) y (u y + b y)) :=
    (hW.fderiv_right (by simp)).clm_apply hW
  have hd₃ := hc₃.differentiable (by simp) x
  have hd₄ : DifferentiableAt ℝ (gradient P) x :=
    (PDE.Analysis.contDiff_top_gradient hP).differentiable (by simp) x
  have hc₅ : ContDiff ℝ ∞ (PDE.laplacian u) := by
    unfold PDE.laplacian
    exact ContDiff.sum fun i _ ↦
      ContDiff.partialDeriv (k := ∞) (ContDiff.partialDeriv (k := ∞) hu i) i
  have hd₅ := hc₅.differentiable (by simp) x
  have hs₂ : DifferentiableAt ℝ
      (fun y ↦ (-(1 / 2) : ℝ) • u y - (1 / 2 : ℝ) • fderiv ℝ u y y) x := hd₁.sub hd₂
  have hs₃ : DifferentiableAt ℝ (fun y ↦ (-(1 / 2) : ℝ) • u y - (1 / 2 : ℝ) • fderiv ℝ u y y +
      fderiv ℝ (fun z ↦ u z + b z) y (u y + b y)) x := hs₂.add hd₃
  have hs₄ : DifferentiableAt ℝ (fun y ↦ (-(1 / 2) : ℝ) • u y - (1 / 2 : ℝ) • fderiv ℝ u y y +
      fderiv ℝ (fun z ↦ u z + b z) y (u y + b y) + gradient P y) x := hs₃.add hd₄
  -- Differentiate in the direction `eₖ`, term by term.
  have hder := congrArg (fun g : ℝ^3 → ℝ^3 ↦ ∂[k] g x) hfun
  rw [PDE.partialDeriv_sub hs₄ hd₅, PDE.partialDeriv_add hs₃ hd₄, PDE.partialDeriv_add hs₂ hd₃,
    PDE.partialDeriv_sub hd₁ hd₂, PDE.partialDeriv_const_smul, PDE.partialDeriv_const_smul,
    PDE.partialDeriv_fderiv_apply_self k (hu.of_le (by simp)).contDiffAt,
    PDE.partialDeriv_fderiv_apply k (hW.of_le (by simp)).contDiffAt
      (hW.differentiable (by simp) x),
    PDE.partialDeriv_gradient k (hP.of_le (by simp)).contDiffAt,
    PDE.partialDeriv_laplacian_at k (hu.of_le (by simp)).contDiffAt] at hder
  -- The derivative of the profile splits into those of `u` and `b`.
  have hWk : ∂[k] (fun y ↦ u y + b y) = fun y ↦ ∂[k] u y + ∂[k] b y :=
    funext fun y ↦ PDE.partialDeriv_add (hu.differentiable (by simp) y)
      (hb.differentiable (by simp) y)
  have hDk : fderiv ℝ (∂[k] (fun y ↦ u y + b y)) x =
      fderiv ℝ (∂[k] u) x + fderiv ℝ (∂[k] b) x := by
    rw [hWk]
    exact fderiv_fun_add ((ContDiff.partialDeriv (k := ∞) hu k).differentiable (by simp) x)
      ((ContDiff.partialDeriv (k := ∞) hb k).differentiable (by simp) x)
  rw [hDk, add_apply] at hder
  have hkey : (-1 : ℝ) • ∂[k] u x - (1 / 2 : ℝ) • fderiv ℝ (∂[k] u) x x +
      fderiv ℝ (∂[k] u) x (u x + b x) - PDE.laplacian (∂[k] u) x =
      residualDeriv k u b x - gradient (∂[k] P) x := by
    rw [residualDeriv, ← hder]
    module
  rw [similarityPairing, hkey, inner_sub_left, inner_gradient_left]

/-- The right side of (2.20) is bounded, at every point, by
`|∇F| + |∇∂ₖU_far| (|u| + |U_far|) + (|∇u| + |∇U_far|)²`. -/
theorem norm_residualDeriv_le (k : Fin 3) (x : ℝ^3) :
    ‖residualDeriv k u b x‖ ≤ ‖fderiv ℝ (forcing b) x‖ +
      ‖fderiv ℝ (∂[k] b) x‖ * (‖u x‖ + ‖b x‖) +
      (‖fderiv ℝ u x‖ + ‖fderiv ℝ b x‖) ^ 2 := by
  have hD : fderiv ℝ (fun y ↦ u y + b y) x = fderiv ℝ u x + fderiv ℝ b x :=
    fderiv_fun_add (D.contDiff_u.differentiable (by simp) x)
      (D.contDiff_b.differentiable (by simp) x)
  have hW : ‖fderiv ℝ (fun y ↦ u y + b y) x‖ ≤ ‖fderiv ℝ u x‖ + ‖fderiv ℝ b x‖ := by
    rw [hD]
    exact norm_add_le _ _
  have h₁ : ‖∂[k] (forcing b) x‖ ≤ ‖fderiv ℝ (forcing b) x‖ :=
    PDE.norm_partialDeriv_le_norm_fderiv k _ x
  have h₂ : ‖fderiv ℝ (∂[k] b) x (u x + b x)‖ ≤ ‖fderiv ℝ (∂[k] b) x‖ * (‖u x‖ + ‖b x‖) :=
    ((fderiv ℝ (∂[k] b) x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
  have h₃ : ‖fderiv ℝ (fun y ↦ u y + b y) x (∂[k] (fun y ↦ u y + b y) x)‖ ≤
      (‖fderiv ℝ u x‖ + ‖fderiv ℝ b x‖) ^ 2 := by
    calc ‖fderiv ℝ (fun y ↦ u y + b y) x (∂[k] (fun y ↦ u y + b y) x)‖
        ≤ ‖fderiv ℝ (fun y ↦ u y + b y) x‖ * ‖∂[k] (fun y ↦ u y + b y) x‖ :=
          (fderiv ℝ (fun y ↦ u y + b y) x).le_opNorm _
      _ ≤ (‖fderiv ℝ u x‖ + ‖fderiv ℝ b x‖) * (‖fderiv ℝ u x‖ + ‖fderiv ℝ b x‖) :=
          mul_le_mul hW ((PDE.norm_partialDeriv_le_norm_fderiv k _ x).trans hW)
            (norm_nonneg _) (by positivity)
      _ = (‖fderiv ℝ u x‖ + ‖fderiv ℝ b x‖) ^ 2 := by ring
  rw [residualDeriv]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃)

/-! ### The derivative `∂ₖu` as data of the weighted estimate -/

/-- The right side of (2.20) is continuous. -/
theorem continuous_residualDeriv (k : Fin 3) : Continuous (residualDeriv k u b) := by
  have hu := D.contDiff_u
  have hb := D.contDiff_b
  have hW : ContDiff ℝ ∞ (fun y ↦ u y + b y) := hu.add hb
  have h1 : Continuous (∂[k] (forcing b)) :=
    (ContDiff.partialDeriv (k := ∞) (contDiff_forcing hb) k).continuous
  have h2 : Continuous fun x ↦ fderiv ℝ (∂[k] b) x (u x + b x) :=
    ((ContDiff.partialDeriv (k := ∞) hb k).continuous_fderiv (by simp)).clm_apply hW.continuous
  have h3 : Continuous fun x ↦
      fderiv ℝ (fun y ↦ u y + b y) x (∂[k] (fun y ↦ u y + b y) x) :=
    (hW.continuous_fderiv (by simp)).clm_apply (ContDiff.partialDeriv (k := ∞) hW k).continuous
  exact (h1.sub h2).sub h3

/-- Each coordinate derivative of the near field is square integrable. -/
theorem memLp_partialDeriv (k : Fin 3) : MemLp (∂[k] u) 2 volume :=
  D.memLp_fderiv.of_le
    ((D.contDiff_u.of_le (m := 1) (by simp)).continuous_partialDeriv k).aestronglyMeasurable
    (.of_forall fun x ↦ PDE.norm_partialDeriv_le_norm_fderiv k u x)

/-- `|∂ₖu|²` is integrable. -/
theorem integrable_norm_sq_partialDeriv (k : Fin 3) : Integrable fun x ↦ ‖∂[k] u x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm
    ((D.contDiff_u.of_le (m := 1) (by simp)).continuous_partialDeriv k).aestronglyMeasurable).mp
    (D.memLp_partialDeriv k)

/-- The derivative of `∂ₖu` is square integrable. -/
theorem memLp_fderiv_partialDeriv (k : Fin 3) : MemLp (fderiv ℝ (∂[k] u)) 2 volume :=
  (D.memLp_u 2).of_le
    ((ContDiff.partialDeriv (k := ∞) D.contDiff_u k).continuous_fderiv
      (by simp)).aestronglyMeasurable
    (.of_forall fun _ ↦
      PDE.norm_fderiv_partialDeriv_le k (D.contDiff_u.of_le (by simp)).contDiffAt)

/-- `(∂ₖP)²` is integrable. -/
theorem integrable_sq_partialDeriv_pressure (k : Fin 3) :
    Integrable fun x ↦ ∂[k] P x ^ 2 := by
  have hc : Continuous (∂[k] P) :=
    (D.contDiff_P.of_le (m := 1) (by simp)).continuous_partialDeriv k
  have h := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mp
    (D.memLp_gradP.of_le hc.aestronglyMeasurable
      (.of_forall fun x ↦ PDE.norm_partialDeriv_le_norm_fderiv k P x))
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- By (2.19), `|ξ|² |∂ₖu|²` is integrable. -/
theorem integrable_norm_sq_mul_partialDeriv (k : Fin 3) :
    Integrable fun x ↦ ‖x‖ ^ 2 * ‖∂[k] u x‖ ^ 2 := by
  have hc : Continuous (∂[k] u) :=
    (D.contDiff_u.of_le (m := 1) (by simp)).continuous_partialDeriv k
  refine D.integrable_norm_sq_mul.2.mono'
    ((continuous_norm.pow 2).mul (hc.norm.pow 2)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun i ↦ ‖∂[i] u x‖ ^ 2) (fun i _ ↦ by positivity)
      (Finset.mem_univ k)) (by positivity)

/-- "`‖∇U_near‖_{L^∞}`" (p. 15) is finite: `U_near ∈ H^∞` and `H³(ℝ³) ⊂ W^{1,∞}(ℝ³)`. -/
theorem exists_norm_fderiv_le : ∃ B : ℝ, ∀ x, ‖fderiv ℝ u x‖ ≤ B := by
  obtain ⟨B, hB⟩ := SobolevSpace.GraphSpace.exists_bound_iteratedFDeriv_euclidean_of_memLp_two
    D.contDiff_u (k := 1) fun m _ ↦ D.memLp_u m
  exact ⟨B, fun x ↦ by simpa only [norm_iteratedFDeriv_one] using hB x⟩

/-- `|ξ| (∇U_near)² ∈ L²`, by "`‖ |ξ| ∇U_near ‖_{L²} ‖∇U_near‖_{L^∞} ≲ 1`" (p. 15, the case
`α = 0`). -/
theorem integrable_norm_sq_mul_norm_fderiv_pow_four :
    Integrable fun x ↦ ‖x‖ ^ 2 * ‖fderiv ℝ u x‖ ^ 4 := by
  obtain ⟨B, hB⟩ := D.exists_norm_fderiv_le
  have hc : Continuous fun x ↦ ‖x‖ ^ 2 * ‖fderiv ℝ u x‖ ^ 4 :=
    (continuous_norm.pow 2).mul ((D.contDiff_u.continuous_fderiv (by simp)).norm.pow 4)
  refine (D.integrable_norm_sq_mul.2.const_mul (B ^ 2)).mono' hc.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖fderiv ℝ u x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
  have h2 := PDE.norm_fderiv_sq_le_sum_norm_partialDeriv_sq u x
  calc ‖x‖ ^ 2 * ‖fderiv ℝ u x‖ ^ 4
      = ‖x‖ ^ 2 * (‖fderiv ℝ u x‖ ^ 2 * ‖fderiv ℝ u x‖ ^ 2) := by ring
    _ ≤ ‖x‖ ^ 2 * (B ^ 2 * ∑ i : Fin 3, ‖∂[i] u x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
          (by positivity)
    _ = B ^ 2 * (‖x‖ ^ 2 * ∑ i : Fin 3, ‖∂[i] u x‖ ^ 2) := by ring

/-- **The weighted right side of (2.20).** For `m ≤ 2`, `|ξ|^m (∂ₖF - (Ũ·∇)∂ₖU_far -
(∂ₖŨ·∇)Ũ)` is square integrable as soon as `|ξ|^m (∇U_near)²` is. The other terms decay:
`∇F = O(|ξ|⁻⁴)`, `∇²U_far = O(|ξ|⁻³)`, `∇U_far = O(|ξ|⁻²)`, `U_far = O(|ξ|⁻¹)`, and `U_near`
is square integrable. These are the bounds "`‖ |ξ|² ∇F ‖`, `‖ |ξ|² Ũ·∇²U_far ‖ ≲ 1`" and
`‖ |ξ|^{(2+α)/2} (∇Ũ)² ‖` of p. 15, for `α = 2m - 2`. -/
theorem integrable_norm_pow_mul_residualDeriv (k : Fin 3) {m : ℕ} (hm : m ≤ 2)
    (h : Integrable fun x ↦ ‖x‖ ^ (2 * m) * ‖fderiv ℝ u x‖ ^ 4) :
    Integrable fun x ↦ ‖x‖ ^ (2 * m) * ‖residualDeriv k u b x‖ ^ 2 := by
  have hbc := D.contDiff_b
  obtain ⟨CF, hCF0, hCF⟩ := D.decay_forcing.exists_bound_one_add_norm
    (contDiff_forcing hbc) (k := 1) (by norm_num)
  obtain ⟨C0, hC00, hC0⟩ := D.decay_b.exists_bound_one_add_norm hbc (k := 0) (by norm_num)
  obtain ⟨C1, hC10, hC1⟩ := D.decay_b.exists_bound_one_add_norm hbc (k := 1) (by norm_num)
  obtain ⟨C2, hC20, hC2⟩ := D.decay_b.exists_bound_one_add_norm hbc (k := 2) (by norm_num)
  have hF : ∀ x, ‖fderiv ℝ (forcing b) x‖ ≤ CF / (1 + ‖x‖) ^ 4 := fun x ↦ by
    simpa [norm_iteratedFDeriv_one] using hCF x
  have hb0 : ∀ x, ‖b x‖ ≤ C0 / (1 + ‖x‖) := fun x ↦ by simpa using hC0 x
  have hb1 : ∀ x, ‖fderiv ℝ b x‖ ≤ C1 / (1 + ‖x‖) ^ 2 := fun x ↦ by
    simpa [norm_iteratedFDeriv_one] using hC1 x
  have hb2 : ∀ x, ‖fderiv ℝ (∂[k] b) x‖ ≤ C2 / (1 + ‖x‖) ^ 3 := fun x ↦
    (PDE.norm_fderiv_partialDeriv_le k (hbc.of_le (by simp)).contDiffAt).trans
      (by simpa using hC2 x)
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖x‖ ^ m • residualDeriv k u b x) volume :=
    ((continuous_norm.pow m).smul (D.continuous_residualDeriv k)).aestronglyMeasurable
  have hC : 0 ≤ CF + C2 * C0 + 2 * C1 ^ 2 := by positivity
  have hg₁ : MemLp (fun x : ℝ^3 ↦ (CF + C2 * C0 + 2 * C1 ^ 2) / (1 + ‖x‖) ^ 2) 2 volume :=
    Radial.memLp_const_div_one_add_norm_pow hC (by
      simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]
      norm_num)
  have hg₂ : MemLp (fun x ↦ C2 * ‖u x‖) 2 volume := D.memLp_two.norm.const_mul C2
  have hg₃ : MemLp (fun x ↦ 2 * (‖x‖ ^ m * ‖fderiv ℝ u x‖ ^ 2)) 2 volume := by
    have hc : Continuous fun x ↦ ‖x‖ ^ m * ‖fderiv ℝ u x‖ ^ 2 :=
      (continuous_norm.pow m).mul ((D.contDiff_u.continuous_fderiv (by simp)).norm.pow 2)
    refine ((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_).const_mul 2
    refine h.congr (.of_forall fun x ↦ ?_)
    beta_reduce
    rw [Real.norm_of_nonneg (by positivity)]
    ring
  have hmem : MemLp (fun x ↦ ‖x‖ ^ m • residualDeriv k u b x) 2 volume := by
    have hsum : MemLp (fun x : ℝ^3 ↦ (CF + C2 * C0 + 2 * C1 ^ 2) / (1 + ‖x‖) ^ 2 +
        C2 * ‖u x‖ + 2 * (‖x‖ ^ m * ‖fderiv ℝ u x‖ ^ 2)) 2 volume := (hg₁.add hg₂).add hg₃
    refine hsum.mono' hmeas (.of_forall fun x ↦ ?_)
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
    have hs1 : 1 ≤ 1 + ‖x‖ := by linarith
    have hpow : ‖x‖ ^ m ≤ (1 + ‖x‖) ^ 2 :=
      (pow_le_pow_left₀ hx0 (by linarith) m).trans (pow_le_pow_right₀ hs1 hm)
    have e1 : ‖x‖ ^ m * ‖fderiv ℝ (forcing b) x‖ ≤ CF / (1 + ‖x‖) ^ 2 := by
      calc ‖x‖ ^ m * ‖fderiv ℝ (forcing b) x‖ ≤ (1 + ‖x‖) ^ 2 * (CF / (1 + ‖x‖) ^ 4) :=
            mul_le_mul hpow (hF x) (norm_nonneg _) (by positivity)
        _ = CF / (1 + ‖x‖) ^ 2 := by
            field_simp
    have e2 : ‖x‖ ^ m * (‖fderiv ℝ (∂[k] b) x‖ * ‖b x‖) ≤ C2 * C0 / (1 + ‖x‖) ^ 2 := by
      calc ‖x‖ ^ m * (‖fderiv ℝ (∂[k] b) x‖ * ‖b x‖)
          ≤ (1 + ‖x‖) ^ 2 * (C2 / (1 + ‖x‖) ^ 3 * (C0 / (1 + ‖x‖))) :=
            mul_le_mul hpow (mul_le_mul (hb2 x) (hb0 x) (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = C2 * C0 / (1 + ‖x‖) ^ 2 := by
            field_simp
    have e3 : ‖x‖ ^ m * (‖fderiv ℝ (∂[k] b) x‖ * ‖u x‖) ≤ C2 * ‖u x‖ := by
      have h' : ‖x‖ ^ m * ‖fderiv ℝ (∂[k] b) x‖ ≤ C2 := by
        calc ‖x‖ ^ m * ‖fderiv ℝ (∂[k] b) x‖ ≤ (1 + ‖x‖) ^ 2 * (C2 / (1 + ‖x‖) ^ 3) :=
              mul_le_mul hpow (hb2 x) (norm_nonneg _) (by positivity)
          _ = C2 / (1 + ‖x‖) := by
              field_simp
          _ ≤ C2 := div_le_self hC20 hs1
      calc ‖x‖ ^ m * (‖fderiv ℝ (∂[k] b) x‖ * ‖u x‖)
          = ‖x‖ ^ m * ‖fderiv ℝ (∂[k] b) x‖ * ‖u x‖ := by ring
        _ ≤ C2 * ‖u x‖ := mul_le_mul_of_nonneg_right h' (norm_nonneg _)
    have e4 : ‖x‖ ^ m * (‖fderiv ℝ u x‖ + ‖fderiv ℝ b x‖) ^ 2 ≤
        2 * (‖x‖ ^ m * ‖fderiv ℝ u x‖ ^ 2) + 2 * C1 ^ 2 / (1 + ‖x‖) ^ 2 := by
      have hsq : (‖fderiv ℝ u x‖ + ‖fderiv ℝ b x‖) ^ 2 ≤
          2 * ‖fderiv ℝ u x‖ ^ 2 + 2 * ‖fderiv ℝ b x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖fderiv ℝ u x‖ - ‖fderiv ℝ b x‖)]
      have hb : ‖x‖ ^ m * ‖fderiv ℝ b x‖ ^ 2 ≤ C1 ^ 2 / (1 + ‖x‖) ^ 2 := by
        calc ‖x‖ ^ m * ‖fderiv ℝ b x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 * (C1 / (1 + ‖x‖) ^ 2) ^ 2 :=
              mul_le_mul hpow (pow_le_pow_left₀ (norm_nonneg _) (hb1 x) 2) (by positivity)
                (by positivity)
          _ = C1 ^ 2 / (1 + ‖x‖) ^ 2 := by
              field_simp
      calc ‖x‖ ^ m * (‖fderiv ℝ u x‖ + ‖fderiv ℝ b x‖) ^ 2
          ≤ ‖x‖ ^ m * (2 * ‖fderiv ℝ u x‖ ^ 2 + 2 * ‖fderiv ℝ b x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 2 * (‖x‖ ^ m * ‖fderiv ℝ u x‖ ^ 2) + 2 * (‖x‖ ^ m * ‖fderiv ℝ b x‖ ^ 2) := by
            ring
        _ ≤ 2 * (‖x‖ ^ m * ‖fderiv ℝ u x‖ ^ 2) + 2 * C1 ^ 2 / (1 + ‖x‖) ^ 2 := by
            have e : 2 * C1 ^ 2 / (1 + ‖x‖) ^ 2 = 2 * (C1 ^ 2 / (1 + ‖x‖) ^ 2) := by ring
            rw [e]
            linarith
    rw [norm_smul, norm_pow, norm_norm]
    calc ‖x‖ ^ m * ‖residualDeriv k u b x‖
        ≤ ‖x‖ ^ m * (‖fderiv ℝ (forcing b) x‖ + ‖fderiv ℝ (∂[k] b) x‖ * (‖u x‖ + ‖b x‖) +
            (‖fderiv ℝ u x‖ + ‖fderiv ℝ b x‖) ^ 2) :=
          mul_le_mul_of_nonneg_left (D.norm_residualDeriv_le k x) (by positivity)
      _ = ‖x‖ ^ m * ‖fderiv ℝ (forcing b) x‖ + ‖x‖ ^ m * (‖fderiv ℝ (∂[k] b) x‖ * ‖b x‖) +
            ‖x‖ ^ m * (‖fderiv ℝ (∂[k] b) x‖ * ‖u x‖) +
            ‖x‖ ^ m * (‖fderiv ℝ u x‖ + ‖fderiv ℝ b x‖) ^ 2 := by ring
      _ ≤ CF / (1 + ‖x‖) ^ 2 + C2 * C0 / (1 + ‖x‖) ^ 2 + C2 * ‖u x‖ +
            (2 * (‖x‖ ^ m * ‖fderiv ℝ u x‖ ^ 2) + 2 * C1 ^ 2 / (1 + ‖x‖) ^ 2) := by linarith
      _ = (CF + C2 * C0 + 2 * C1 ^ 2) / (1 + ‖x‖) ^ 2 + C2 * ‖u x‖ +
            2 * (‖x‖ ^ m * ‖fderiv ℝ u x‖ ^ 2) := by ring
  have h' := (memLp_two_iff_integrable_sq_norm hmeas).mp hmem
  simpa only [norm_smul, norm_pow, norm_norm, mul_pow, ← pow_mul'] using h'

/-! ### The estimate with `α = 0` -/

/-- **`|ξ| ∇²U_near ∈ L²`** (p. 15, "we first choose `α = 0` and take `R → ∞` to conclude a
uniform bound on `⟨∇²U_near, φ_L ∇²U_near⟩`. Taking the limit `L → ∞` yields
`|ξ| ∇²U_near ∈ L²`"), as integrals: `|ξ|² Σᵢ|∂ᵢ∂ₖU_near|²` is integrable for every `k`. It is
`PDE.Analysis.integrable_norm_sq_mul_sum_of_similarityPairing` for the equation (2.20) of
`∂ₖU_near`, whose second moment is known from (2.19). -/
theorem integrable_norm_sq_mul_sum_partialDeriv_partialDeriv (k : Fin 3) :
    Integrable fun x ↦ ‖x‖ ^ 2 * ∑ i : Fin 3, ‖∂[i] (∂[k] u) x‖ ^ 2 := by
  have hk : ContDiff ℝ ∞ (∂[k] u) := ContDiff.partialDeriv (k := ∞) D.contDiff_u k
  exact integrable_norm_sq_mul_sum_of_similarityPairing (hk.of_le (by simp))
    (NavierStokes.Stationary.divergence_partialDeriv_eq_zero D.contDiff_u D.divergence_u k)
    ((D.contDiff_u.add D.contDiff_b).of_le (by simp)) D.divergence_add D.bound
    ((ContDiff.partialDeriv (k := ∞) D.contDiff_P k).of_le (by simp))
    (D.continuous_residualDeriv k) (D.similarityPairing_partialDeriv_eq k)
    (integrable_sum_norm_partialDeriv_sq_of_memLp (hk.of_le (by simp))
      (D.memLp_fderiv_partialDeriv k))
    (D.integrable_norm_sq_partialDeriv k)
    (D.integrable_norm_pow_mul_residualDeriv k (m := 1) (by norm_num)
      D.integrable_norm_sq_mul_norm_fderiv_pow_four)
    (D.integrable_sq_partialDeriv_pressure k) (D.integrable_norm_sq_mul_partialDeriv k)

/-! ### The `L⁴` bound -/

/-- `|ξ| ∂ⱼU_near ∈ L⁴`: by (2.19) and the case `α = 0`, `|ξ| ∂ⱼU_near` is in `H¹(ℝ³)`. -/
theorem memLp_four_norm_smul_partialDeriv (j : Fin 3) :
    MemLp (fun x ↦ ‖x‖ • ∂[j] u x) 4 volume := by
  have hj : ContDiff ℝ ∞ (∂[j] u) := ContDiff.partialDeriv (k := ∞) D.contDiff_u j
  exact SobolevSpace.Inequalities.memLp_four_norm_smul (hj.of_le (by simp))
    (D.memLp_partialDeriv j)
    (memLp_two_smul_of_sq_mul_le (continuous_norm.smul hj.continuous).aestronglyMeasurable
      (D.integrable_norm_sq_mul_partialDeriv j) fun _ ↦ le_rfl)
    (memLp_two_smul_of_sq_mul_le
      (continuous_norm.smul (hj.continuous_fderiv (by simp))).aestronglyMeasurable
      (D.integrable_norm_sq_mul_sum_partialDeriv_partialDeriv j) fun x ↦
        mul_le_mul_of_nonneg_left (PDE.norm_fderiv_sq_le_sum_norm_partialDeriv_sq (∂[j] u) x)
          (by positivity))

/-- **`|ξ|² (∇U_near)² ∈ L²`**, the bound that (2.21) provides when `α = 2` (p. 15): "by the
Gagliardo–Nirenberg inequality" `‖ |ξ|² (∇U_near)² ‖_{L²}` is controlled by
`‖ |ξ| ∇U_near ‖_{L²}` and `‖ ∇(|ξ| ∇U_near) ‖_{L²}`. -/
theorem integrable_norm_pow_four_mul_norm_fderiv_pow_four :
    Integrable fun x ↦ ‖x‖ ^ 4 * ‖fderiv ℝ u x‖ ^ 4 := by
  have hc : Continuous fun x ↦ ‖x‖ ^ 4 * ‖fderiv ℝ u x‖ ^ 4 :=
    (continuous_norm.pow 4).mul ((D.contDiff_u.continuous_fderiv (by simp)).norm.pow 4)
  have h4 : ∀ j : Fin 3, Integrable fun x ↦ ‖‖x‖ • ∂[j] u x‖ ^ 4 := fun j ↦ by
    have h := D.memLp_four_norm_smul_partialDeriv j
    exact MemLp.integrable_norm_pow (p := 4) (by exact_mod_cast h) (by norm_num)
  have hsum : Integrable fun x ↦ 3 * ∑ j : Fin 3, ‖‖x‖ • ∂[j] u x‖ ^ 4 :=
    (integrable_finsetSum _ fun j _ ↦ h4 j).const_mul 3
  refine hsum.mono' hc.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := PDE.norm_fderiv_sq_le_sum_norm_partialDeriv_sq u x
  have h2 : (∑ j : Fin 3, ‖x‖ ^ 2 * ‖∂[j] u x‖ ^ 2) ^ 2 ≤
      3 * ∑ j : Fin 3, (‖x‖ ^ 2 * ‖∂[j] u x‖ ^ 2) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3)))
      (f := fun j ↦ ‖x‖ ^ 2 * ‖∂[j] u x‖ ^ 2)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  calc ‖x‖ ^ 4 * ‖fderiv ℝ u x‖ ^ 4 = (‖x‖ ^ 2 * ‖fderiv ℝ u x‖ ^ 2) ^ 2 := by ring
    _ ≤ (∑ j : Fin 3, ‖x‖ ^ 2 * ‖∂[j] u x‖ ^ 2) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 3 * ∑ j : Fin 3, (‖x‖ ^ 2 * ‖∂[j] u x‖ ^ 2) ^ 2 := h2
    _ = 3 * ∑ j : Fin 3, ‖‖x‖ • ∂[j] u x‖ ^ 4 := by
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, norm_norm]
        ring

/-! ### The estimate with `α = 2` -/

/-- **Step 2 of the proof of Proposition 4** (pp. 14-16), as integrals: if `|ξ| ∂ₖP ∈ L²`,
then `|ξ|⁴ |∂ₖU_near|²` and `|ξ|⁴ Σᵢ|∂ᵢ∂ₖU_near|²` are integrable. It is the fourth-moment
theorem `PDE.Analysis.integrable_norm_pow_four_mul_of_similarityPairing` for the equation
(2.20) of `∂ₖU_near`: the coefficient `c + n/4 + ½ = -1 + ¾ + ½` exceeds `3/16`.

The hypothesis `hP` is the weighted bound of the pressure gradient that the paper takes from
"the Calderón–Zygmund theory and the fact that `|ξ|^α` is an `A₂`-weight for `-3 < α < 3`"
(p. 15), for `α = 2`. -/
theorem integrable_norm_pow_four_mul (k : Fin 3)
    (hP : Integrable fun x ↦ ‖x‖ ^ 2 * ∂[k] P x ^ 2) :
    Integrable (fun x ↦ ‖x‖ ^ 4 * ‖∂[k] u x‖ ^ 2) ∧
      Integrable (fun x ↦ ‖x‖ ^ 4 * ∑ i : Fin 3, ‖∂[i] (∂[k] u) x‖ ^ 2) := by
  have hk : ContDiff ℝ ∞ (∂[k] u) := ContDiff.partialDeriv (k := ∞) D.contDiff_u k
  exact integrable_norm_pow_four_mul_of_similarityPairing (hk.of_le (by simp))
    (NavierStokes.Stationary.divergence_partialDeriv_eq_zero D.contDiff_u D.divergence_u k)
    ((D.contDiff_u.add D.contDiff_b).of_le (by simp)) D.divergence_add D.bound
    ((ContDiff.partialDeriv (k := ∞) D.contDiff_P k).of_le (by simp))
    (D.continuous_residualDeriv k) (D.similarityPairing_partialDeriv_eq k) (by norm_num)
    (D.integrable_norm_sq_partialDeriv k)
    (D.integrable_norm_sq_mul_sum_partialDeriv_partialDeriv k)
    (D.integrable_norm_sq_mul_partialDeriv k)
    (D.integrable_norm_pow_mul_residualDeriv k (m := 2) le_rfl
      D.integrable_norm_pow_four_mul_norm_fderiv_pow_four)
    hP

/-- **Step 2 of the proof of Proposition 4**, with the full derivatives: if `|ξ| ∇P ∈ L²`, then
`|ξ|⁴ |∇U_near|²` and `|ξ|⁴ |∇²U_near|²` are integrable. This is `integrable_norm_pow_four_mul`
summed over `k`, with `|∇u|² ≤ Σₖ|∂ₖu|²` and `|∇²u|² ≤ Σₖ Σᵢ|∂ᵢ∂ₖu|²`. -/
theorem integrable_norm_pow_four_mul_norm_fderiv_sq
    (hP : ∀ k : Fin 3, Integrable fun x ↦ ‖x‖ ^ 2 * ∂[k] P x ^ 2) :
    Integrable (fun x ↦ ‖x‖ ^ 4 * ‖fderiv ℝ u x‖ ^ 2) ∧
      Integrable (fun x ↦ ‖x‖ ^ 4 * ‖fderiv ℝ (fderiv ℝ u) x‖ ^ 2) := by
  have hu := D.contDiff_u
  have h1 : Integrable fun x ↦ ∑ k : Fin 3, ‖x‖ ^ 4 * ‖∂[k] u x‖ ^ 2 :=
    integrable_finsetSum _ fun k _ ↦ (D.integrable_norm_pow_four_mul k (hP k)).1
  have h2 : Integrable fun x ↦ ∑ k : Fin 3, ‖x‖ ^ 4 * ∑ i : Fin 3, ‖∂[i] (∂[k] u) x‖ ^ 2 :=
    integrable_finsetSum _ fun k _ ↦ (D.integrable_norm_pow_four_mul k (hP k)).2
  refine ⟨h1.mono' ((continuous_norm.pow 4).mul
      ((hu.continuous_fderiv (by simp)).norm.pow 2)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_),
    h2.mono' ((continuous_norm.pow 4).mul
      (((hu.fderiv_right (m := ∞) (by simp)).continuous_fderiv
        (by simp)).norm.pow 2)).aestronglyMeasurable (.of_forall fun x ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (by positivity), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (PDE.norm_fderiv_sq_le_sum_norm_partialDeriv_sq u x)
      (by positivity)
  · rw [Real.norm_of_nonneg (by positivity), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (norm_fderiv_fderiv_sq_le_sum (hu.of_le (by simp)).contDiffAt) (by positivity)

/-- **Equation (2.22)** (p. 16): `|ξ|² ∇U_near ∈ L²` and `|ξ|² ∇²U_near ∈ L²`, for a pressure
with `|ξ| ∇P ∈ L²`. This is `integrable_norm_pow_four_mul_norm_fderiv_sq` in `L²` form. -/
theorem memLp_norm_sq_smul_fderiv (hP : ∀ k : Fin 3, Integrable fun x ↦ ‖x‖ ^ 2 * ∂[k] P x ^ 2) :
    MemLp (fun x ↦ ‖x‖ ^ 2 • fderiv ℝ u x) 2 volume ∧
      MemLp (fun x ↦ ‖x‖ ^ 2 • fderiv ℝ (fderiv ℝ u) x) 2 volume := by
  have hu := D.contDiff_u
  obtain ⟨h1, h2⟩ := D.integrable_norm_pow_four_mul_norm_fderiv_sq hP
  have hb1 : ∀ x : ℝ^3, (‖x‖ ^ 2) ^ 2 * ‖fderiv ℝ u x‖ ^ 2 ≤ ‖x‖ ^ 4 * ‖fderiv ℝ u x‖ ^ 2 :=
    fun x ↦ le_of_eq (by ring)
  have hb2 : ∀ x : ℝ^3, (‖x‖ ^ 2) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ^ 2 ≤
      ‖x‖ ^ 4 * ‖fderiv ℝ (fderiv ℝ u) x‖ ^ 2 := fun x ↦ le_of_eq (by ring)
  exact ⟨memLp_two_smul_of_sq_mul_le
      ((continuous_norm.pow 2).smul (hu.continuous_fderiv (by simp))).aestronglyMeasurable
      h1 hb1,
    memLp_two_smul_of_sq_mul_le
      ((continuous_norm.pow 2).smul ((hu.fderiv_right (m := ∞) (by simp)).continuous_fderiv
        (by simp))).aestronglyMeasurable h2 hb2⟩

/-! ### The weighted source of the pressure -/

/-- "`‖∇(Ũ ⊗ Ũ) |ξ|^{α/2}‖_{L²}`" is finite for `α = 2` (p. 15): `|ξ| ∂ₗ(ŨᵢŨⱼ)` is square
integrable, by (2.19), the bound of `Ũ` and the decay of `U_far`. With the weighted bound of
the double Riesz transforms this gives the hypothesis `|ξ| ∇P ∈ L²` of (2.22) for the pressure
(2.18). -/
theorem integrable_norm_sq_mul_sq_partialDeriv_mul (i j l : Fin 3) :
    Integrable fun x ↦ ‖x‖ ^ 2 * ∂[l] (fun y ↦ (u y + b y) i * (u y + b y) j) x ^ 2 := by
  have hu := D.contDiff_u
  have hb := D.contDiff_b
  have hW : ContDiff ℝ ∞ (fun y ↦ u y + b y) := hu.add hb
  obtain ⟨C0, hC00, hC0⟩ := D.decay_b.exists_bound_one_add_norm hb (k := 0) (by norm_num)
  obtain ⟨C1, hC10, hC1⟩ := D.decay_b.exists_bound_one_add_norm hb (k := 1) (by norm_num)
  have hb0 : ∀ x, ‖b x‖ ≤ C0 / (1 + ‖x‖) := fun x ↦ by simpa using hC0 x
  have hb1 : ∀ x, ‖fderiv ℝ b x‖ ≤ C1 / (1 + ‖x‖) ^ 2 := fun x ↦ by
    simpa [norm_iteratedFDeriv_one] using hC1 x
  have hprod : ContDiff ℝ ∞ (fun y ↦ (u y + b y) i * (u y + b y) j) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hW).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hW)
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ‖x‖ • ∂[l] (fun y ↦ (u y + b y) i * (u y + b y) j) x) volume :=
    (continuous_norm.smul
      ((hprod.of_le (m := 1) (by simp)).continuous_partialDeriv l)).aestronglyMeasurable
  have hC : 0 ≤ 2 * (C1 * C0) := mul_nonneg zero_le_two (mul_nonneg hC10 hC00)
  have hsum : MemLp (fun x : ℝ^3 ↦ 2 * M * ‖‖x‖ • fderiv ℝ u x‖ + 2 * C1 * ‖u x‖ +
      2 * (C1 * C0) / (1 + ‖x‖) ^ 2) 2 volume :=
    ((D.memLp_norm_smul.2.norm.const_mul (2 * M)).add (D.memLp_two.norm.const_mul (2 * C1))).add
      (Radial.memLp_const_div_one_add_norm_pow hC (by
        simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]
        norm_num))
  have hmem : MemLp (fun x ↦ ‖x‖ • ∂[l] (fun y ↦ (u y + b y) i * (u y + b y) j) x) 2
      volume := by
    refine hsum.mono' hmeas (.of_forall fun x ↦ ?_)
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
    have hs1 : 1 ≤ 1 + ‖x‖ := by linarith
    have hk := PDE.abs_partialDeriv_mul_component_le (hW.differentiable (by simp) x) i j l
    have hDW : ‖fderiv ℝ (fun y ↦ u y + b y) x‖ ≤ ‖fderiv ℝ u x‖ + ‖fderiv ℝ b x‖ := by
      rw [fderiv_fun_add (hu.differentiable (by simp) x) (hb.differentiable (by simp) x)]
      exact norm_add_le _ _
    have hb1x : ‖x‖ * ‖fderiv ℝ b x‖ ≤ C1 / (1 + ‖x‖) := by
      calc ‖x‖ * ‖fderiv ℝ b x‖ ≤ (1 + ‖x‖) * (C1 / (1 + ‖x‖) ^ 2) :=
            mul_le_mul (by linarith) (hb1 x) (norm_nonneg _) (by positivity)
        _ = C1 / (1 + ‖x‖) := by
            field_simp
    have t1 : ‖x‖ * (‖u x + b x‖ * ‖fderiv ℝ u x‖) ≤ M * (‖x‖ * ‖fderiv ℝ u x‖) := by
      calc ‖x‖ * (‖u x + b x‖ * ‖fderiv ℝ u x‖)
          = ‖u x + b x‖ * (‖x‖ * ‖fderiv ℝ u x‖) := by ring
        _ ≤ M * (‖x‖ * ‖fderiv ℝ u x‖) :=
            mul_le_mul_of_nonneg_right (D.bound x) (by positivity)
    have t2 : ‖x‖ * (‖u x + b x‖ * ‖fderiv ℝ b x‖) ≤
        C1 * ‖u x‖ + C1 * C0 / (1 + ‖x‖) ^ 2 := by
      calc ‖x‖ * (‖u x + b x‖ * ‖fderiv ℝ b x‖)
          = ‖u x + b x‖ * (‖x‖ * ‖fderiv ℝ b x‖) := by ring
        _ ≤ (‖u x‖ + ‖b x‖) * (C1 / (1 + ‖x‖)) :=
            mul_le_mul (norm_add_le _ _) hb1x (by positivity) (by positivity)
        _ = ‖u x‖ * (C1 / (1 + ‖x‖)) + ‖b x‖ * (C1 / (1 + ‖x‖)) := by ring
        _ ≤ ‖u x‖ * C1 + C0 / (1 + ‖x‖) * (C1 / (1 + ‖x‖)) :=
            add_le_add (mul_le_mul_of_nonneg_left (div_le_self hC10 hs1) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hb0 x) (div_nonneg hC10 (by positivity)))
        _ = C1 * ‖u x‖ + C1 * C0 / (1 + ‖x‖) ^ 2 := by
            rw [div_mul_div_comm, ← pow_two]
            ring
    have key : ‖x‖ * (‖u x + b x‖ * ‖fderiv ℝ (fun y ↦ u y + b y) x‖) ≤
        M * (‖x‖ * ‖fderiv ℝ u x‖) + C1 * ‖u x‖ + C1 * C0 / (1 + ‖x‖) ^ 2 := by
      calc ‖x‖ * (‖u x + b x‖ * ‖fderiv ℝ (fun y ↦ u y + b y) x‖)
          ≤ ‖x‖ * (‖u x + b x‖ * (‖fderiv ℝ u x‖ + ‖fderiv ℝ b x‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDW (norm_nonneg _)) hx0
        _ = ‖x‖ * (‖u x + b x‖ * ‖fderiv ℝ u x‖) +
              ‖x‖ * (‖u x + b x‖ * ‖fderiv ℝ b x‖) := by ring
        _ ≤ M * (‖x‖ * ‖fderiv ℝ u x‖) + C1 * ‖u x‖ + C1 * C0 / (1 + ‖x‖) ^ 2 := by
            linarith
    rw [norm_smul, norm_norm, Real.norm_eq_abs]
    calc ‖x‖ * |∂[l] (fun y ↦ (u y + b y) i * (u y + b y) j) x|
        ≤ ‖x‖ * (2 * (‖u x + b x‖ * ‖fderiv ℝ (fun y ↦ u y + b y) x‖)) :=
          mul_le_mul_of_nonneg_left hk hx0
      _ = 2 * (‖x‖ * (‖u x + b x‖ * ‖fderiv ℝ (fun y ↦ u y + b y) x‖)) := by ring
      _ ≤ 2 * (M * (‖x‖ * ‖fderiv ℝ u x‖) + C1 * ‖u x‖ + C1 * C0 / (1 + ‖x‖) ^ 2) := by
          linarith
      _ = 2 * M * ‖‖x‖ • fderiv ℝ u x‖ + 2 * C1 * ‖u x‖ + 2 * (C1 * C0) / (1 + ‖x‖) ^ 2 := by
          rw [norm_smul, norm_norm]
          ring
  have h := (memLp_two_iff_integrable_sq_norm hmeas).mp hmem
  simpa only [norm_smul, norm_norm, mul_pow, Real.norm_eq_abs, sq_abs] using h

end NearFieldEquation

end NavierStokes.Nonuniqueness.Exact
