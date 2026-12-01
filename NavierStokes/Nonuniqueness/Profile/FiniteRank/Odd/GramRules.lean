/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.WeightedParity
public import PDE.CoordinateSystems.Spherical.CompactifiedQuadrant
public import PDE.Analysis.MeasureTheory.Integral.CollarEstimate

/-!
# Exact quadrature rules for the Gram matrices of odd fields

For two odd finite-rank fields `B`, `B'` with the same positive scale `s`, the mass pairing
`∫ φ · φ'` and the gradient pairing `∫ Σᵢⱼ ∂ⱼφᵢ ∂ⱼφ'ᵢ` are finite sums of values of trigonometric
tables. In the compactified variables `x = s tan β · ω` the integrand times `sin² β / cos⁴ β` is a
sum of products of weighted tables (the frame components and the Frobenius identity in the
spherical frame), so `∫_{ℝ³} = 4π s³ ∫₀^{π/2} ∫₀^{π/2} (∑ products) sin θ dθ dβ`
(`PDE.CoordinateSystems.Spherical.integral_eq_quadrant_of_compactified`). The products are even
about `β = 0` and `β = π/2` and in `θ` about `0` and `π/2`, so the trapezoid rule in `β` with the
sine rule in `θ` is exact (`integral_inner_cartesianVelocity_eq_nodes`,
`integral_gradient_cartesianVelocity_eq_nodes`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems
open CAS.Analysis
  PDE.CoordinateSystems.Spherical Set Finset
open scoped RealInnerProductSpace

namespace OddCoefficients

variable {M L : ℕ} (B B' : OddCoefficients M L)

/-- The weighted product of the fields is the sum of products of weighted velocity tables. -/
theorem weighted_inner_cartesianVelocity_point (hs : 0 < B.scale) (hss : B'.scale = B.scale)
    {β : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2)) (θ φ : ℝ) :
    Real.sin β ^ 2 / Real.cos β ^ 4 * ⟪B.cartesianVelocity (point (B.scale * Real.tan β) θ φ),
      B'.cartesianVelocity (point (B.scale * Real.tan β) θ φ)⟫ =
      ∑ k, (B.weightedVelocityTrig k).eval β θ * (B'.weightedVelocityTrig k).eval β θ := by
  have hs' : 0 < B'.scale := hss ▸ hs
  rw [inner_eq_sum_frame θ φ, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← B.inner_frame_cartesianVelocity_weighted hs hβ θ φ k,
    ← B'.inner_frame_cartesianVelocity_weighted hs' hβ θ φ k, hss]
  ring

/-- **Exact rule for the mass pairing.** -/
theorem integral_inner_cartesianVelocity_eq_nodes (hs : 0 < B.scale) (hss : B'.scale = B.scale)
    {N P : ℕ} (hN : 2 * M + 3 < 2 * N) (hP : 0 < P) (hLP : 2 * L ≤ P) :
    ∫ x, ⟪B.cartesianVelocity x, B'.cartesianVelocity x⟫ =
      4 * Real.pi * B.scale ^ 3 * ∑ j : Fin (N + 1), ∑ n : Fin (P + 1),
        quarterTrapezoidWeight N j * quarterSinWeight P n *
          ∑ k, (B.weightedVelocityTrig k).eval (j * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) *
            (B'.weightedVelocityTrig k).eval (j * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) := by
  have hs' : 0 < B'.scale := hss ▸ hs
  have hint := integrable_inner_of_memLp_two (B.memLp_two_cartesianVelocity hs)
    (B'.memLp_two_cartesianVelocity hs')
  rw [integral_eq_quadrant_of_compactified hint hs
    (G := fun β θ ↦ ∑ k, (B.weightedVelocityTrig k).eval β θ *
      (B'.weightedVelocityTrig k).eval β θ)
    (continuous_finsetSum _ fun k _ ↦ ((B.weightedVelocityTrig k).continuous_eval.mul
      (B'.weightedVelocityTrig k).continuous_eval))
    (fun β hβ θ _ φ ↦ B.weighted_inner_cartesianVelocity_point B' hs hss hβ θ φ)
    (fun β θ ↦ sum_eval_mul_eval_pi_sub univ _ _ (fun k _ ↦
      ⟨_, B.weightedVelocityTrig_parityAtθ_pi_div_two k,
        B'.weightedVelocityTrig_parityAtθ_pi_div_two k⟩) β θ)]
  rw [integral_integral_sum_mul_mul_sin_eq_rule univ _ _ hN hP hLP
    (fun k _ ↦ ⟨_, B.weightedVelocityTrig_parityAtβ_zero k,
      B'.weightedVelocityTrig_parityAtβ_zero k⟩)
    (fun k _ ↦ ⟨_, B.weightedVelocityTrig_parityAtβ_pi_div_two k,
      B'.weightedVelocityTrig_parityAtβ_pi_div_two k⟩)
    (fun k _ ↦ ⟨_, B.weightedVelocityTrig_parityAtθ_zero k,
      B'.weightedVelocityTrig_parityAtθ_zero k⟩)
    (fun k _ ↦ ⟨_, B.weightedVelocityTrig_parityAtθ_pi_div_two k,
      B'.weightedVelocityTrig_parityAtθ_pi_div_two k⟩)]

/-- The weighted Frobenius product of the derivatives is the sum of products of weighted
derivative tables. -/
theorem weighted_gradient_cartesianVelocity_point (hs : 0 < B.scale) (hss : B'.scale = B.scale)
    {β θ : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    Real.sin β ^ 2 / Real.cos β ^ 4 * ∑ i : Fin 3, ∑ j : Fin 3,
      PDE.partialDeriv j (fun y ↦ B.cartesianVelocity y i) (point (B.scale * Real.tan β) θ φ) *
        PDE.partialDeriv j (fun y ↦ B'.cartesianVelocity y i)
          (point (B.scale * Real.tan β) θ φ) =
      ∑ p : Fin 3, ∑ q : Fin 3, (B.weightedGradientTrig p q).eval β θ *
        (B'.weightedGradientTrig p q).eval β θ := by
  have hs' : 0 < B'.scale := hss ▸ hs
  rw [sum_partialDeriv_mul_partialDeriv_eq_frame (B.differentiable_cartesianVelocity _)
    (B'.differentiable_cartesianVelocity _) θ φ, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← B.inner_frame_fderiv_weighted hs hβ hθ φ p q,
    ← B'.inner_frame_fderiv_weighted hs' hβ hθ φ p q, hss]
  ring

/-- **Exact rule for the gradient pairing.** -/
theorem integral_gradient_cartesianVelocity_eq_nodes (hs : 0 < B.scale)
    (hss : B'.scale = B.scale) {N P : ℕ} (hN : 2 * M + 3 + 3 < 2 * N)
    (hLP : 2 * L + 1 ≤ P) :
    ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, PDE.partialDeriv j (fun y ↦ B.cartesianVelocity y i) x *
        PDE.partialDeriv j (fun y ↦ B'.cartesianVelocity y i) x =
      4 * Real.pi * B.scale ^ 3 * ∑ j : Fin (N + 1), ∑ n : Fin (P + 1),
        quarterTrapezoidWeight N j * quarterSinWeight P n *
          ∑ c : Fin 3 × Fin 3,
            (B.weightedGradientTrig c.1 c.2).eval (j * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) *
            (B'.weightedGradientTrig c.1 c.2).eval (j * Real.pi / (2 * N))
              (n * Real.pi / (2 * P)) := by
  have hP : 0 < P := by omega
  have hs' : 0 < B'.scale := hss ▸ hs
  have hint : Integrable (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      PDE.partialDeriv j (fun y ↦ B.cartesianVelocity y i) x *
        PDE.partialDeriv j (fun y ↦ B'.cartesianVelocity y i) x) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (B.memLp_partialDeriv_cartesianVelocity_component hs (p := 2) (by norm_num) i
        j).integrable_mul
        (B'.memLp_partialDeriv_cartesianVelocity_component hs' (p := 2) (by norm_num) i j)
  have hprod : ∀ β θ, ∑ p : Fin 3, ∑ q : Fin 3, (B.weightedGradientTrig p q).eval β θ *
      (B'.weightedGradientTrig p q).eval β θ = ∑ c : Fin 3 × Fin 3,
        (B.weightedGradientTrig c.1 c.2).eval β θ * (B'.weightedGradientTrig c.1 c.2).eval β θ :=
    fun β θ ↦ (Fintype.sum_prod_type (f := fun c : Fin 3 × Fin 3 ↦
      (B.weightedGradientTrig c.1 c.2).eval β θ * (B'.weightedGradientTrig c.1 c.2).eval β θ)).symm
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ → ℝ, G = fun β θ ↦ ∑ c : Fin 3 × Fin 3,
      (B.weightedGradientTrig c.1 c.2).eval β θ * (B'.weightedGradientTrig c.1 c.2).eval β θ :=
    ⟨_, rfl⟩
  have hGc : Continuous (Function.uncurry G) := by
    rw [hGdef]
    exact continuous_finsetSum _ fun c _ ↦ ((B.weightedGradientTrig c.1 c.2).continuous_eval.mul
      (B'.weightedGradientTrig c.1 c.2).continuous_eval)
  have hG : ∀ β ∈ Ioo 0 (Real.pi / 2), ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ,
      Real.sin β ^ 2 / Real.cos β ^ 4 * (∑ i : Fin 3, ∑ j : Fin 3,
        PDE.partialDeriv j (fun y ↦ B.cartesianVelocity y i) (point (B.scale * Real.tan β) θ φ) *
        PDE.partialDeriv j (fun y ↦ B'.cartesianVelocity y i)
          (point (B.scale * Real.tan β) θ φ)) = G β θ := fun β hβ θ hθ φ ↦ by
    rw [B.weighted_gradient_cartesianVelocity_point B' hs hss hβ hθ φ, hprod, hGdef]
  have hsym : ∀ β θ, G β (Real.pi - θ) = G β θ := fun β θ ↦ by
    rw [hGdef]
    exact sum_eval_mul_eval_pi_sub univ (fun c : Fin 3 × Fin 3 ↦ B.weightedGradientTrig c.1 c.2)
      (fun c ↦ B'.weightedGradientTrig c.1 c.2) (fun c _ ↦
        ⟨_, B.weightedGradientTrig_parityAtθ_pi_div_two c.1 c.2,
          B'.weightedGradientTrig_parityAtθ_pi_div_two c.1 c.2⟩) β θ
  refine (integral_eq_quadrant_of_compactified hint hs hGc hG hsym).trans ?_
  rw [hGdef]
  exact congrArg (4 * Real.pi * B.scale ^ 3 * ·) <| integral_integral_sum_mul_mul_sin_eq_rule univ
    (fun c : Fin 3 × Fin 3 ↦ B.weightedGradientTrig c.1 c.2)
    (fun c ↦ B'.weightedGradientTrig c.1 c.2) hN hP hLP
    (fun c _ ↦ ⟨_, B.weightedGradientTrig_parityAtβ_zero c.1 c.2,
      B'.weightedGradientTrig_parityAtβ_zero c.1 c.2⟩)
    (fun c _ ↦ ⟨_, B.weightedGradientTrig_parityAtβ_pi_div_two c.1 c.2,
      B'.weightedGradientTrig_parityAtβ_pi_div_two c.1 c.2⟩)
    (fun c _ ↦ ⟨_, B.weightedGradientTrig_parityAtθ_zero c.1 c.2,
      B'.weightedGradientTrig_parityAtθ_zero c.1 c.2⟩)
    (fun c _ ↦ ⟨_, B.weightedGradientTrig_parityAtθ_pi_div_two c.1 c.2,
      B'.weightedGradientTrig_parityAtθ_pi_div_two c.1 c.2⟩)

/-! ### The node sums -/

/-- The node sum of the mass pairing on the `(N + 1) × (P + 1)` quadrant nodes. -/
def massNodeSum (N P : ℕ) : ℝ :=
  ∑ j : Fin (N + 1), ∑ n : Fin (P + 1), quarterTrapezoidWeight N j * quarterSinWeight P n *
    ∑ k, (B.weightedVelocityTrig k).eval (j * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) *
      (B'.weightedVelocityTrig k).eval (j * Real.pi / (2 * N)) (n * Real.pi / (2 * P))

/-- The node sum of the gradient pairing on the `(N + 1) × (P + 1)` quadrant nodes. -/
def gradientNodeSum (N P : ℕ) : ℝ :=
  ∑ j : Fin (N + 1), ∑ n : Fin (P + 1), quarterTrapezoidWeight N j * quarterSinWeight P n *
    ∑ c : Fin 3 × Fin 3,
      (B.weightedGradientTrig c.1 c.2).eval (j * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) *
        (B'.weightedGradientTrig c.1 c.2).eval (j * Real.pi / (2 * N)) (n * Real.pi / (2 * P))

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
