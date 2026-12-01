/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.WeightedGradient
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradNorms
public import PDE.Analysis.MeasureTheory.Integral.CollarEstimate

/-!
# Exact rules for the mass and gradient Gram matrices of decaying fields

## Motivation

(4.79) and (4.80) of arXiv:2509.25116v3 (p. 43) need, through Remark 8 (p. 33), the two
quadratic forms `c ↦ ∫ |∑ⱼ cⱼ φⱼ|²` and `c ↦ ∑ᵢ ∫ |∑ⱼ cⱼ ∂ᵢφⱼ|²` of the 18 even inverse fields
over `ℝ³`. Are they finite sums of values of trigonometric tables, with no remainder?

## The idea

Yes. With `x = s tan β · ω` the integrand times `sin² β / cos⁴ β` is a sum of squares of
combinations of the weighted tables: three weighted velocity tables for the mass (level 8), nine
weighted gradient tables for the gradient (`Exact/Trial/WeightedGradient.lean`). The Frobenius
norm of a matrix is the same in the standard basis and in the spherical frame, and the frame
matrix of a combination of derivatives is the combination of the frame matrices. All tables of
one kind have the same parities about `β = 0`, `β = π/2`, `θ = 0` and `θ = π/2`, so the trapezoid
rule in `β` and the sine rule in `θ` are exact for the sums of their products (Section 7.1 of the
paper names this evaluation; the authors use the seven-point rule instead).

## Main results

* `TrigPoly2.ParityAtβ.sum`, `ParityAtθ.sum` (scope: all finite families of real tables): a sum
  of tables of one parity has that parity. Candidates for PDEAtlas.
* `DecayingCoefficients.integral_inner_cartesianVelocity_eq_nodes` (all pairs of decaying fields
  of one positive scale, all `N`, `P` with `2M+2 < 2N`, `0 < P`, `2L ≤ P`): the mass pairing as
  a node sum.
* `combinedWeightedGradient`, `eval_combinedWeightedGradient` and its four parities (all
  families, all coefficients).
* `sum_integral_norm_sq_sum_smul_fderiv_eq_nodes` (all families of decaying fields of one
  positive scale, all coefficients, all `N`, `P` with `2M+5 < 2N`, `2L+1 ≤ P`):
  `∑ᵢ ∫ |∑ⱼ cⱼ ∂ᵢφⱼ|² = 4π s³ ∑ₐ ∑_b wₐ w'_b ∑_{pq} (∑ⱼ cⱼ WGⱼ,pq(βₐ, θ_b))²`.

## Relations

The mass rule for a combination is level 8's
`integral_norm_sq_sum_smul_cartesianVelocity_eq_nodes` (`Profile/FiniteRank/MassRule.lean`); the
pairing rule here is its bilinear form and the twin of
`OddCoefficients.integral_inner_cartesianVelocity_eq_nodes`
(`Profile/FiniteRank/Odd/GramRules.lean`). The gradient rule uses
`sum_sq_apply_single_eq_sum_sq_inner_frame` (`Profile/FiniteRank/GradNorms.lean`),
`PDE.CoordinateSystems.Spherical.integral_eq_quadrant_of_compactified` and
`TrigPoly2.integral_integral_sum_mul_mul_sin_eq_rule`. Its left side is the left side of the
hypothesis `hV` of `November.even_grad_amplification_le_of_upper`
(`Exact/Candidates/FiniteRankBounds.lean`) for the fields `Φⱼ = -φⱼ`. `Exact/Trial/NodeGram.lean`
bounds the node sum from approximate node values.

## What stays open

The gradient pairing of two different fields is not stated; the quadratic form is what Remark 8
needs. The mixed forcing fields of (4.83) are not treated. Nothing in this module is stated
for the November fields. For the mass the instance for `rawInverseEven`, with the sign of
`phiEven`, is `November.integral_norm_sq_sum_smul_phiEven_le` (`Exact/Trial/MassFinal.lean`): it
gives `hV` of `even_amplification_le_of_upper` from the 76 checks of the batches of
`ExactCert/TrialGram/`. It rests on level 8's rule for a combination, not on the pairing rule of
this module. For the gradient the instance is
`November.sum_integral_norm_sq_sum_smul_fderiv_phiEven_le` (`Exact/Trial/GradFinal.lean`): it gives
`hV` of `even_grad_amplification_le_of_upper` from the 302 row checks of
`ExactCert/TrialGram/GradRows*.lean` and the sound stored columns. It rests on the gradient rule of
this module, through `sum_integral_norm_sq_sum_smul_fderiv_le_of_nodes`
(`Exact/Trial/NodeGram.lean`).
-/

@[expose] public noncomputable section

namespace PDE.Analysis.TrigPoly2

variable {Mβ Mθ : ℕ}

/-- A finite sum of real tables of one parity in `β` about `a` has that parity. Candidate for
PDEAtlas, next to `ParityAtβ.add`. -/
theorem ParityAtβ.sum {a : ℝ} {e : Bool} {ι : Type*} (s : Finset ι)
    {p : ι → TrigPoly2 Mβ Mθ ℝ} (h : ∀ i ∈ s, ParityAtβ a e (p i)) :
    ParityAtβ a e (∑ i ∈ s, p i) := fun θ x ↦ by
  simp only [eval_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ h i hi θ x

/-- A finite sum of real tables of one parity in `θ` about `a` has that parity. Candidate for
PDEAtlas, next to `ParityAtθ.add`. -/
theorem ParityAtθ.sum {a : ℝ} {e : Bool} {ι : Type*} (s : Finset ι)
    {p : ι → TrigPoly2 Mβ Mθ ℝ} (h : ∀ i ∈ s, ParityAtθ a e (p i)) :
    ParityAtθ a e (∑ i ∈ s, p i) := fun β x ↦ by
  simp only [eval_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ h i hi β x

end PDE.Analysis.TrigPoly2

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems
open CAS.Analysis
  PDE.CoordinateSystems.Spherical Set Finset
open scoped RealInnerProductSpace

/-- The operator norm on `ℝ^3 →L[ℝ] ℝ^3`, named so that instance search finds it at once. -/
local instance gramRulesOpNormedAddCommGroup : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) :=
  inferInstance
/-- The real scalar action on `ℝ^3 →L[ℝ] ℝ^3`, for the operator norm. -/
local instance gramRulesOpNormedSpace : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance

/-! ### The mass pairing of two fields -/

namespace DecayingCoefficients

variable {M L : ℕ} (B B' : DecayingCoefficients M L)

/-- The weighted product of two decaying fields of one scale is the sum of the products of their
weighted velocity tables. -/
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

/-- **Exact rule for the mass pairing of two decaying fields of one scale**:
`∫ ⟪φ, φ'⟫ = 4π s³ ∑ₐ ∑_b wₐ w'_b ∑ₖ Tₖ(βₐ, θ_b) T'ₖ(βₐ, θ_b)`, with no remainder, when
`2M+2 < 2N`, `0 < P` and `2L ≤ P`. -/
theorem integral_inner_cartesianVelocity_eq_nodes (hs : 0 < B.scale) (hss : B'.scale = B.scale)
    {N P : ℕ} (hN : 2 * M + 2 < 2 * N) (hP : 0 < P) (hLP : 2 * L ≤ P) :
    ∫ x, ⟪B.cartesianVelocity x, B'.cartesianVelocity x⟫ =
      4 * Real.pi * B.scale ^ 3 * ∑ j : Fin (N + 1), ∑ n : Fin (P + 1),
        quarterTrapezoidWeight N j * quarterSinWeight P n *
          ∑ k, (B.weightedVelocityTrig k).eval (j * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) *
            (B'.weightedVelocityTrig k).eval (j * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) := by
  -- The proof of `OddCoefficients.integral_inner_cartesianVelocity_eq_nodes`, word for word.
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

end DecayingCoefficients

/-! ### The gradient energy of a combination -/

variable {M L n : ℕ}

/-- The combined weighted gradient table `∑ⱼ cⱼ WGⱼ` of a family, for the entry `p` of the frame
matrix. -/
def combinedWeightedGradient (F : Fin n → DecayingCoefficients M L) (c : Fin n → ℝ)
    (p : Fin 3 × Fin 3) : TrigPoly2 (2 * M + 5) (2 * L + 1) ℝ :=
  ∑ j, c j • (F j).weightedGradientTrig p.1 p.2

/-- The combined weighted gradient table evaluates to the same linear combination of the
individual weighted gradient tables. -/
theorem eval_combinedWeightedGradient (F : Fin n → DecayingCoefficients M L) (c : Fin n → ℝ)
    (p : Fin 3 × Fin 3) (β θ : ℝ) : (combinedWeightedGradient F c p).eval β θ =
      ∑ j, c j * ((F j).weightedGradientTrig p.1 p.2).eval β θ := by
  simp only [combinedWeightedGradient, eval_sum, eval_smul, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- The combined weighted gradient tables are odd about `β = 0`. -/
theorem combinedWeightedGradient_parityAtβ_zero (F : Fin n → DecayingCoefficients M L)
    (c : Fin n → ℝ) (p : Fin 3 × Fin 3) :
    ParityAtβ 0 false (combinedWeightedGradient F c p) := by
  unfold combinedWeightedGradient
  exact ParityAtβ.sum _ fun j _ ↦
    ((F j).weightedGradientTrig_parityAtβ_zero p.1 p.2).smul (c j)

/-- The combined weighted gradient tables are odd about `β = π/2`. -/
theorem combinedWeightedGradient_parityAtβ_pi_div_two (F : Fin n → DecayingCoefficients M L)
    (c : Fin n → ℝ) (p : Fin 3 × Fin 3) :
    ParityAtβ (Real.pi / 2) false (combinedWeightedGradient F c p) := by
  unfold combinedWeightedGradient
  exact ParityAtβ.sum _ fun j _ ↦
    ((F j).weightedGradientTrig_parityAtβ_pi_div_two p.1 p.2).smul (c j)

/-- The combined weighted gradient tables have the parities `gradientParityθ₀` about `θ = 0`. -/
theorem combinedWeightedGradient_parityAtθ_zero (F : Fin n → DecayingCoefficients M L)
    (c : Fin n → ℝ) (p : Fin 3 × Fin 3) :
    ParityAtθ 0 (gradientParityθ₀ p.1 p.2) (combinedWeightedGradient F c p) := by
  unfold combinedWeightedGradient
  exact ParityAtθ.sum _ fun j _ ↦
    ((F j).weightedGradientTrig_parityAtθ_zero p.1 p.2).smul (c j)

/-- The combined weighted gradient tables have the parities `evenGradientParityθπ` about
`θ = π/2`. -/
theorem combinedWeightedGradient_parityAtθ_pi_div_two (F : Fin n → DecayingCoefficients M L)
    (c : Fin n → ℝ) (p : Fin 3 × Fin 3) :
    ParityAtθ (Real.pi / 2) (evenGradientParityθπ p.1 p.2) (combinedWeightedGradient F c p) := by
  unfold combinedWeightedGradient
  exact ParityAtθ.sum _ fun j _ ↦
    ((F j).weightedGradientTrig_parityAtθ_pi_div_two p.1 p.2).smul (c j)

/-- **The gradient energy of a combination of decaying fields as a node sum.** For fields of one
scale `s > 0`, `∑ᵢ ∫ ‖∑ⱼ cⱼ ∂ᵢφⱼ‖² = 4π s³ ∑ₐ ∑_b wₐ w'_b ∑_{pq} (∑ⱼ cⱼ WGⱼ,pq(βₐ, θ_b))²` with
the trapezoid weights `w` on `N + 1` nodes and the sine weights `w'` on `P + 1` nodes, when
`2M + 5 < 2N` and `2L + 1 ≤ P`. The left side is the sum over the three columns of the squared
`L²` norms of the combination of the columns of the derivatives. -/
theorem sum_integral_norm_sq_sum_smul_fderiv_eq_nodes
    (F : Fin n → DecayingCoefficients M L) {s : ℝ} (hs : 0 < s) (hF : ∀ j, (F j).scale = s)
    (c : Fin n → ℝ) {N P : ℕ} (hN : 2 * M + 5 < 2 * N) (hLP : 2 * L + 1 ≤ P) :
    ∑ i : Fin 3, ∫ y, ‖∑ k, c k • fderiv ℝ (F k).cartesianVelocity y
        (EuclideanSpace.single i 1)‖ ^ 2 =
      4 * Real.pi * s ^ 3 * ∑ a : Fin (N + 1), ∑ b : Fin (P + 1),
        quarterTrapezoidWeight N a * quarterSinWeight P b *
          ∑ p : Fin 3 × Fin 3, ((combinedWeightedGradient F c p).eval (a * Real.pi / (2 * N))
            (b * Real.pi / (2 * P))) ^ 2 := by
  have hP : 0 < P := by omega
  have hFs : ∀ j, 0 < (F j).scale := fun j ↦ (hF j).symm ▸ hs
  -- the columns of the derivatives are square integrable
  have hcol : ∀ (k : Fin n) (v : ℝ^3),
      MemLp (fun y ↦ fderiv ℝ (F k).cartesianVelocity y v) 2 volume := fun k v ↦
    (ContinuousLinearMap.apply ℝ (ℝ^3) v).comp_memLp'
      ((F k).memLp_two_fderiv_cartesianVelocity (hFs k))
  have hint : ∀ i : Fin 3, Integrable fun y ↦
      ‖∑ k, c k • fderiv ℝ (F k).cartesianVelocity y (EuclideanSpace.single i 1)‖ ^ 2 :=
    fun i ↦ (memLp_finsetSum Finset.univ fun k _ ↦
      (hcol k (EuclideanSpace.single i 1)).const_smul (c k)).norm.integrable_sq
  have hsum : ∑ i : Fin 3, ∫ y, ‖∑ k, c k • fderiv ℝ (F k).cartesianVelocity y
      (EuclideanSpace.single i 1)‖ ^ 2 = ∫ y, ∑ i : Fin 3, ‖∑ k, c k •
        fderiv ℝ (F k).cartesianVelocity y (EuclideanSpace.single i 1)‖ ^ 2 :=
    (integral_finsetSum _ fun i _ ↦ hint i).symm
  rw [hsum, integral_eq_quadrant_of_compactified (integrable_finsetSum _ fun i _ ↦ hint i) hs
    (G := fun β θ ↦ ∑ p, (combinedWeightedGradient F c p).eval β θ ^ 2)
    (continuous_finsetSum _ fun p _ ↦ (combinedWeightedGradient F c p).continuous_eval.pow 2)
    ?_ ?_]
  · have hrule := integral_integral_sum_mul_mul_sin_eq_rule univ (combinedWeightedGradient F c)
      (combinedWeightedGradient F c) (N := N) (P := P) hN hP hLP
      (fun p _ ↦ ⟨false, combinedWeightedGradient_parityAtβ_zero F c p,
        combinedWeightedGradient_parityAtβ_zero F c p⟩)
      (fun p _ ↦ ⟨false, combinedWeightedGradient_parityAtβ_pi_div_two F c p,
        combinedWeightedGradient_parityAtβ_pi_div_two F c p⟩)
      (fun p _ ↦ ⟨_, combinedWeightedGradient_parityAtθ_zero F c p,
        combinedWeightedGradient_parityAtθ_zero F c p⟩)
      (fun p _ ↦ ⟨_, combinedWeightedGradient_parityAtθ_pi_div_two F c p,
        combinedWeightedGradient_parityAtθ_pi_div_two F c p⟩)
    simp only [← sq] at hrule
    rw [hrule]
  · -- the weighted integrand at a point off the axis
    intro β hβ θ hθ φ
    obtain ⟨A, hA⟩ : ∃ A : ℝ^3 →L[ℝ] ℝ^3,
        A = ∑ k, c k • fderiv ℝ (F k).cartesianVelocity (point (s * Real.tan β) θ φ) :=
      ⟨_, rfl⟩
    have hAv : ∀ v : ℝ^3, ∑ k, c k • fderiv ℝ (F k).cartesianVelocity
        (point (s * Real.tan β) θ φ) v = A v := fun v ↦ by
      rw [hA, _root_.sum_apply]
      exact sum_congr rfl fun k _ ↦ by rw [_root_.smul_apply]
    have hnorm : ∑ i : Fin 3, ‖A (EuclideanSpace.single i 1)‖ ^ 2 =
        ∑ p, ∑ q, ⟪frame θ φ p, A (frame θ φ q)⟫ ^ 2 := by
      rw [← sum_sq_apply_single_eq_sum_sq_inner_frame A θ φ, Finset.sum_comm]
      exact sum_congr rfl fun i _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]
    have hentry : ∀ p : Fin 3 × Fin 3, Real.sin β / Real.cos β ^ 2 *
        ⟪frame θ φ p.1, A (frame θ φ p.2)⟫ = (combinedWeightedGradient F c p).eval β θ := by
      intro p
      rw [eval_combinedWeightedGradient, hA, _root_.sum_apply, inner_sum, Finset.mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [_root_.smul_apply, real_inner_smul_right,
        ← (F k).inner_frame_fderiv_weighted (hFs k) hβ hθ φ p.1 p.2, hF k]
      ring
    simp only [hAv]
    calc Real.sin β ^ 2 / Real.cos β ^ 4 * ∑ i : Fin 3, ‖A (EuclideanSpace.single i 1)‖ ^ 2
        = Real.sin β ^ 2 / Real.cos β ^ 4 *
            ∑ p : Fin 3 × Fin 3, ⟪frame θ φ p.1, A (frame θ φ p.2)⟫ ^ 2 := by
          rw [hnorm, Fintype.sum_prod_type]
      _ = ∑ p : Fin 3 × Fin 3, (combinedWeightedGradient F c p).eval β θ ^ 2 := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun p _ ↦ ?_
          rw [← hentry p]
          ring
  · -- symmetry about the equator
    intro β θ
    refine sum_congr rfl fun p _ ↦ ?_
    have h := combinedWeightedGradient_parityAtθ_pi_div_two F c p β θ
    rw [show 2 * (Real.pi / 2) - θ = Real.pi - θ by ring] at h
    rw [h, mul_pow]
    have h1 : (cond (evenGradientParityθπ p.1 p.2) (1 : ℝ) (-1)) ^ 2 = 1 := by
      cases evenGradientParityθπ p.1 p.2 <;> norm_num
    rw [h1, one_mul]

end NavierStokes.Nonuniqueness.FiniteRank
