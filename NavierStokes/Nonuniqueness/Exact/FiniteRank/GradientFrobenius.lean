/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradNorms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientMesh
public import Upstream.PDEAtlas.Analysis.Approximation.FrequencyClosureNorm
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Parity

/-!
# The Frobenius norm of the gradient of a decaying field from the nodes of a grid

T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, display (4.86), p. 43, with the
bound (7.2), p. 67.

## Motivation

Display (4.86) bounds `(∑ⱼ ‖∇φⱼ‖²_{L∞})^{1/2}` for the 18 even inverse fields, with the Frobenius
norm of the matrix `∇φⱼ` (Section 1.7, p. 9). How do finitely many values of the gradient of one
field bound its Frobenius norm at every point?

## The idea

In the spherical frame the nine entries of the gradient of a decaying field at `x ≠ 0` are the
values of nine trigonometric tables `G_{pq}` at `β = arctan (|x| / s)` and the polar angle `θ`
of `x`. The frame is orthonormal, so the squared Frobenius norm is `∑_{p,q} G_{pq}(β, θ)²`.
The tables have degree `(2M + 5, 2L + 1)`. Each is even in `β` about `0` and odd about `π/2`,
and even or odd in `θ` about `0` and about `π/2`. So the sum of the nine squares is invariant
under the four reflections, and the quarter period `[0, π/2]²` carries every value of it.

Let the sum of the nine squares be at most `S²` at the nodes `(a π/(2N), b π/(2P))` of a grid on
the quarter period. The bound (7.2) for the Euclidean norm of finitely many trigonometric sums
then gives `(∑ G_{pq}²)^{1/2} ≤ S / (1 - ρ)` at every point, with
`ρ = (((2M + 5) π/(2N))² + ((2L + 1) π/(2P))²) / 8`.

The authors bound each of the nine entries by (7.2) and add the squares of the nine suprema.
Here the form of (7.2) for the Euclidean norm of several trigonometric polynomials is applied
to the nine entries together. This is the smaller quantity, since the
nine suprema are in general taken at different points. The argument is the same: interpolation
on a cell and Bernstein's inequality, for a trigonometric polynomial with values in `ℝ⁹`.

## Main results

All statements are for every decaying field `B` and every size `M`, `L`; the statements about
the derivative need a positive scale.

* `gradientTrig_parityAtβ_zero`, `gradientTrig_parityAtβ_pi_div_two` (all nine tables): each
  gradient table is even in `β` about `0` and odd about `π/2`.
* `sum_sq_eval_gradientTrig_le_of_nodes` (all grids with `ρ < 1`): the sum of the squares of
  the nine tables is at most `(S / (1 - ρ))²` at every `(β, θ)`.
* `sum_sq_fderiv_cartesianVelocity_eq` (all `x ≠ 0`): the squared Frobenius norm of the
  derivative is the sum of the squares of the nine tables at `(arctan (|x| / s), θ(x))`.
* `sqrt_sum_sq_fderiv_cartesianVelocity_le_of_nodes` (all `x ≠ 0`): the Frobenius norm of the
  derivative is at most `S / (1 - ρ)`, in the shape of `Exact.November.GradAggregateLe`.
  `sqrt_sum_sq_fderiv_neg_cartesianVelocity_le_of_nodes` is the same for the field with the
  opposite sign, which is the field `φⱼ = -Φⱼ` of the paper.

## Relations

The statements are about `FiniteRank.DecayingCoefficients` of level 8 and belong next to
`Profile/FiniteRank/GradientOperatorNorm.lean`, which this library does not edit. They use
`gradientTrig_parityAtθ_zero` and `gradientTrig_parityAtθ_pi_div_two` for the parities in `θ`,
`radialTrig_isOddAtβ_zero` and its companions for the parities of the velocity tables in `β`,
the tactic `trig_parity`, `frame_fderiv_cartesianVelocity` for the entries of the derivative and
`sum_sq_apply_single_eq_sum_sq_inner_frame` for the change of basis. The bound on the plane is
`PDE.Analysis.TrigPoly2.sum_sq_eval_le_of_quadrant_grid`. The supports of the quotient tables
are restated here because `gradient_supports` of `GradientMesh.lean` is private.

The node hypothesis is what `sum_sq_gradientTrig_le_of_gradientTraceNodesCheck` proves for one
field, with the nodes written `a π / (2N)`; `ExactCert/Gradient/Sound.lean` changes that form
into the one used here, for its strides. The operator norm of the same derivative from
quadratic forms is `norm_fderiv_cartesianVelocity_le_of_quadForm_le`.

## What stays open

No node value is bounded here, and no field of the November data appears. The aggregate over
the 18 fields and the comparison with `0.37` are in the certificate of (4.86). The origin is
excluded, as in `Exact.November.GradAggregateLe`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open SpectralProfile.CompactifiedTrig
open scoped RealInnerProductSpace

variable {M L : ℕ}

namespace DecayingCoefficients

variable (B : DecayingCoefficients M L)

/-! ### Parities of the gradient tables in `β` -/

/-- The velocity tables have no cosine modes in `β`, and the polar and azimuthal tables divided
by `sin β` have no cosine modes in `θ`. These are the supports that the quotients by `sin β` and
`sin θ` in the gradient tables need. -/
private theorem gradientTrig_supports :
    (∀ j k l, B.radialTrig.coeff 0 j k l = 0) ∧ (∀ j k l, B.polarTrig.coeff 0 j k l = 0) ∧
    (∀ j k l, B.swirlTrig.coeff 0 j k l = 0) ∧
    (∀ i k l, (divSinβ B.polarTrig).coeff i 0 k l = 0) ∧
    (∀ i k l, (divSinβ B.swirlTrig).coeff i 0 k l = 0) :=
  ⟨B.radialTrig_coeff_cos_β, B.polarTrig_coeff_cos_β, B.swirlTrig_coeff_cos_β,
    coeff_divSinβ_of_coeff_one fun k l ↦ B.polarTrig_coeff_cos_θ 1 k l,
    coeff_divSinβ_of_coeff_one fun k l ↦ B.swirlTrig_coeff_cos_θ 1 k l⟩

/-- The nine gradient tables are even in `β` about `0`, entry by entry. -/
private theorem gradientTrig_parityAtβ_zero_entries :
    (B.gradientTrig 0 0).ParityAtβ 0 true ∧ (B.gradientTrig 0 1).ParityAtβ 0 true ∧
    (B.gradientTrig 0 2).ParityAtβ 0 true ∧ (B.gradientTrig 1 0).ParityAtβ 0 true ∧
    (B.gradientTrig 1 1).ParityAtβ 0 true ∧ (B.gradientTrig 1 2).ParityAtβ 0 true ∧
    (B.gradientTrig 2 0).ParityAtβ 0 true ∧ (B.gradientTrig 2 1).ParityAtβ 0 true ∧
    (B.gradientTrig 2 2).ParityAtβ 0 true := by
  obtain ⟨-, -, -, u1, u2⟩ := gradientTrig_supports B
  have h0 := parityAtβ_false_iff.mpr B.radialTrig_isOddAtβ_zero
  have h1 := parityAtβ_false_iff.mpr B.polarTrig_isOddAtβ_zero
  have h2 := parityAtβ_false_iff.mpr B.swirlTrig_isOddAtβ_zero
  simp only [gradientTrig, SpectralProfile.CompactifiedTrig.gradient, swirlDivSinβθ,
    polarDivSinβθ, velocityTrig, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> trig_parity

/-- The nine gradient tables are odd in `β` about `π/2`, entry by entry. -/
private theorem gradientTrig_parityAtβ_pi_div_two_entries :
    (B.gradientTrig 0 0).ParityAtβ (Real.pi / 2) false ∧
    (B.gradientTrig 0 1).ParityAtβ (Real.pi / 2) false ∧
    (B.gradientTrig 0 2).ParityAtβ (Real.pi / 2) false ∧
    (B.gradientTrig 1 0).ParityAtβ (Real.pi / 2) false ∧
    (B.gradientTrig 1 1).ParityAtβ (Real.pi / 2) false ∧
    (B.gradientTrig 1 2).ParityAtβ (Real.pi / 2) false ∧
    (B.gradientTrig 2 0).ParityAtβ (Real.pi / 2) false ∧
    (B.gradientTrig 2 1).ParityAtβ (Real.pi / 2) false ∧
    (B.gradientTrig 2 2).ParityAtβ (Real.pi / 2) false := by
  obtain ⟨s0, s1, s2, u1, u2⟩ := gradientTrig_supports B
  have h0 := parityAtβ_false_iff.mpr B.radialTrig_isOddAtβ_pi_div_two
  have h1 := parityAtβ_false_iff.mpr B.polarTrig_isOddAtβ_pi_div_two
  have h2 := parityAtβ_false_iff.mpr B.swirlTrig_isOddAtβ_pi_div_two
  simp only [gradientTrig, SpectralProfile.CompactifiedTrig.gradient, swirlDivSinβθ,
    polarDivSinβθ, velocityTrig, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> trig_parity

/-- **Every gradient table is even in `β` about `0`.** The velocity tables are sums of
`sin ((2m + 2) β)`, which are odd about `0`. Each entry of the frame matrix of the derivative is
`cos² β` times a combination of `cos β ∂_β U - sin β U` and of quotients `U / sin β`, and each of
these is even about `0`. -/
theorem gradientTrig_parityAtβ_zero (i k : Fin 3) : (B.gradientTrig i k).ParityAtβ 0 true := by
  obtain ⟨z00, z01, z02, z10, z11, z12, z20, z21, z22⟩ := gradientTrig_parityAtβ_zero_entries B
  fin_cases i <;> fin_cases k
  exacts [z00, z01, z02, z10, z11, z12, z20, z21, z22]

/-- **Every gradient table is odd in `β` about `π/2`.** The velocity tables are sums of
`sin ((2m + 2) β)`, which are odd about `π/2`, and `cos β` is odd about `π/2`. So
`cos β ∂_β U - sin β U` and `U / sin β` are odd about `π/2`, and the factor `cos² β` is even. -/
theorem gradientTrig_parityAtβ_pi_div_two (i k : Fin 3) :
    (B.gradientTrig i k).ParityAtβ (Real.pi / 2) false := by
  obtain ⟨z00, z01, z02, z10, z11, z12, z20, z21, z22⟩ :=
    gradientTrig_parityAtβ_pi_div_two_entries B
  fin_cases i <;> fin_cases k
  exacts [z00, z01, z02, z10, z11, z12, z20, z21, z22]

/-- Every gradient table has a parity in `θ` about `0`. The signs are those of
`gradientTrig_parityAtθ_zero`. -/
private theorem exists_parityAtθ_zero_gradientTrig (i k : Fin 3) :
    ∃ e, (B.gradientTrig i k).ParityAtθ 0 e := by
  obtain ⟨z00, z01, z02, z10, z11, z12, z20, z21, z22⟩ := B.gradientTrig_parityAtθ_zero
  fin_cases i <;> fin_cases k
  exacts [⟨_, z00⟩, ⟨_, z01⟩, ⟨_, z02⟩, ⟨_, z10⟩, ⟨_, z11⟩, ⟨_, z12⟩, ⟨_, z20⟩, ⟨_, z21⟩,
    ⟨_, z22⟩]

/-- Every gradient table has a parity in `θ` about `π/2`. The signs are those of
`gradientTrig_parityAtθ_pi_div_two`. -/
private theorem exists_parityAtθ_pi_div_two_gradientTrig (i k : Fin 3) :
    ∃ e, (B.gradientTrig i k).ParityAtθ (Real.pi / 2) e := by
  obtain ⟨z00, z01, z02, z10, z11, z12, z20, z21, z22⟩ := B.gradientTrig_parityAtθ_pi_div_two
  fin_cases i <;> fin_cases k
  exacts [⟨_, z00⟩, ⟨_, z01⟩, ⟨_, z02⟩, ⟨_, z10⟩, ⟨_, z11⟩, ⟨_, z12⟩, ⟨_, z20⟩, ⟨_, z21⟩,
    ⟨_, z22⟩]

/-! ### The sum of the nine squares from the nodes -/

/-- **The sum of the squares of the nine gradient tables from the nodes of the quarter
period.** Let `∑_{p,q} G_{pq}² ≤ S²` at the nodes `(a π/(2N), b π/(2P))`, `a ≤ N`, `b ≤ P`, with
`S ≥ 0`, and let `ρ = (((2M + 5) π/(2N))² + ((2L + 1) π/(2P))²) / 8 < 1`. Then
`∑_{p,q} G_{pq}(β, θ)² ≤ (S / (1 - ρ))²` at every `(β, θ)`.

This is the bound (7.2) of arXiv:2509.25116v3 (p. 67) for the Euclidean norm of the nine tables,
`PDE.Analysis.TrigPoly2.sum_sq_eval_le_of_quadrant_grid`. The tables have degree
`(2M + 5, 2L + 1)` and a parity about `0` and about `π/2` in each variable. The authors apply
(7.2) to each entry and add the squares of the nine suprema. Here the sum of the squares is
bounded at the nodes and the form of (7.2) for the Euclidean norm is applied once. -/
theorem sum_sq_eval_gradientTrig_le_of_nodes {N P : ℕ} (hN : 0 < N) (hP : 0 < P) {S : ℝ}
    (hS0 : 0 ≤ S)
    (hS : ∀ a ≤ N, ∀ b ≤ P, ∑ p, ∑ q,
      (B.gradientTrig p q).eval (a * (Real.pi / 2 / N)) (b * (Real.pi / 2 / P)) ^ 2 ≤ S ^ 2)
    (hden : ((((2 * M + 5 : ℕ) : ℝ) * (Real.pi / 2 / N)) ^ 2 +
      (((2 * L + 1 : ℕ) : ℝ) * (Real.pi / 2 / P)) ^ 2) / 8 < 1) (β θ : ℝ) :
    ∑ p, ∑ q, (B.gradientTrig p q).eval β θ ^ 2 ≤
      (S / (1 - ((((2 * M + 5 : ℕ) : ℝ) * (Real.pi / 2 / N)) ^ 2 +
        (((2 * L + 1 : ℕ) : ℝ) * (Real.pi / 2 / P)) ^ 2) / 8)) ^ 2 := by
  have key := sum_sq_eval_le_of_quadrant_grid
    (fun ik : Fin 3 × Fin 3 ↦ B.gradientTrig ik.1 ik.2)
    (fun ik ↦ ⟨true, B.gradientTrig_parityAtβ_zero ik.1 ik.2⟩)
    (fun ik ↦ ⟨false, B.gradientTrig_parityAtβ_pi_div_two ik.1 ik.2⟩)
    (fun ik ↦ exists_parityAtθ_zero_gradientTrig B ik.1 ik.2)
    (fun ik ↦ exists_parityAtθ_pi_div_two_gradientTrig B ik.1 ik.2) hN hP hS0
    (fun a ha b hb ↦ by simpa only [Fintype.sum_prod_type] using hS a ha b hb) hden β θ
  simpa only [Fintype.sum_prod_type] using key

/-! ### The Frobenius norm of the derivative -/

/-- **The squared Frobenius norm of the derivative is the sum of the squares of the nine
gradient tables.** For `x ≠ 0` the sum of the squared norms of the three columns
`Dφ(x) e_i` of the derivative of the Cartesian velocity is
`∑_{p,q} G_{pq}(arctan (|x| / s), θ(x))²`.

The spherical frame at `x` is orthonormal, so the sum of the squared entries of the matrix is
the same in the standard basis and in the frame (`sum_sq_apply_single_eq_sum_sq_inner_frame`),
and the entries in the frame are the values of the tables (`frame_fderiv_cartesianVelocity`). -/
theorem sum_sq_fderiv_cartesianVelocity_eq (hs : 0 < B.scale) {x : ℝ^3} (hx : x ≠ 0) :
    ∑ i : Fin 3, ‖fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single i 1)‖ ^ 2 =
      ∑ p, ∑ q, (B.gradientTrig p q).eval (Real.arctan (‖x‖ / B.scale)) (polarAngle x) ^ 2 := by
  have hT := sum_sq_apply_single_eq_sum_sq_inner_frame (fderiv ℝ B.cartesianVelocity x)
    (polarAngle x) (azimuthalAngle x)
  simp only [B.frame_fderiv_cartesianVelocity hs hx] at hT
  rw [← hT, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ EuclideanSpace.real_norm_sq_eq _

/-- The sum of the squared norms of the columns of the derivative is the same for the field
`-φ` and for `φ`. The fields of the paper are `φⱼ = -Φⱼ` for the stored fields `Φⱼ`
(arXiv:2509.25116v3, Section 6.4, p. 64). -/
theorem sum_sq_fderiv_neg_cartesianVelocity (x : ℝ^3) :
    ∑ i : Fin 3,
        ‖fderiv ℝ (fun y ↦ -B.cartesianVelocity y) x (EuclideanSpace.single i 1)‖ ^ 2 =
      ∑ i : Fin 3, ‖fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single i 1)‖ ^ 2 := by
  rw [fderiv_fun_neg]
  simp only [_root_.neg_apply, norm_neg]

/-- **The Frobenius norm of the gradient of a decaying field from the nodes of the quarter
period**, in the shape of one field of (4.86) of arXiv:2509.25116v3 (p. 43). Let the scale of
`B` be positive, let `∑_{p,q} G_{pq}² ≤ S²` at the nodes `(a π/(2N), b π/(2P))`, `a ≤ N`,
`b ≤ P`, with `S ≥ 0`, and let `ρ = (((2M + 5) π/(2N))² + ((2L + 1) π/(2P))²) / 8 < 1`. Then at
every `x ≠ 0` the Frobenius norm of the derivative of the Cartesian velocity is at most
`S / (1 - ρ)`.

The authors bound each of the nine entries of the gradient by (7.2) (p. 67) and add the squares
of the nine suprema. Here the form of (7.2) for the Euclidean norm of the nine entries is
applied once, which gives a smaller
bound from the same nodes, with the same interpolation and Bernstein argument. The proof is
`sum_sq_fderiv_cartesianVelocity_eq` and `sum_sq_eval_gradientTrig_le_of_nodes`. -/
theorem sqrt_sum_sq_fderiv_cartesianVelocity_le_of_nodes (hs : 0 < B.scale) {N P : ℕ}
    (hN : 0 < N) (hP : 0 < P) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ a ≤ N, ∀ b ≤ P, ∑ p, ∑ q,
      (B.gradientTrig p q).eval (a * (Real.pi / 2 / N)) (b * (Real.pi / 2 / P)) ^ 2 ≤ S ^ 2)
    (hden : ((((2 * M + 5 : ℕ) : ℝ) * (Real.pi / 2 / N)) ^ 2 +
      (((2 * L + 1 : ℕ) : ℝ) * (Real.pi / 2 / P)) ^ 2) / 8 < 1) {x : ℝ^3} (hx : x ≠ 0) :
    √(∑ i : Fin 3, ‖fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single i 1)‖ ^ 2) ≤
      S / (1 - ((((2 * M + 5 : ℕ) : ℝ) * (Real.pi / 2 / N)) ^ 2 +
        (((2 * L + 1 : ℕ) : ℝ) * (Real.pi / 2 / P)) ^ 2) / 8) := by
  rw [B.sum_sq_fderiv_cartesianVelocity_eq hs hx]
  exact (Real.sqrt_le_left (div_nonneg hS0 (sub_pos.mpr hden).le)).mpr
    (B.sum_sq_eval_gradientTrig_le_of_nodes hN hP hS0 hS hden _ _)

/-- **The same bound for the field with the opposite sign.** Under the hypotheses of
`sqrt_sum_sq_fderiv_cartesianVelocity_le_of_nodes`, the Frobenius norm of the derivative of
`-φ` at `x ≠ 0` is at most `S / (1 - ρ)`. This is the form for `Exact.November.phiEven`, whose
value at `x` is minus the Cartesian velocity of the stored field. -/
theorem sqrt_sum_sq_fderiv_neg_cartesianVelocity_le_of_nodes (hs : 0 < B.scale) {N P : ℕ}
    (hN : 0 < N) (hP : 0 < P) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ a ≤ N, ∀ b ≤ P, ∑ p, ∑ q,
      (B.gradientTrig p q).eval (a * (Real.pi / 2 / N)) (b * (Real.pi / 2 / P)) ^ 2 ≤ S ^ 2)
    (hden : ((((2 * M + 5 : ℕ) : ℝ) * (Real.pi / 2 / N)) ^ 2 +
      (((2 * L + 1 : ℕ) : ℝ) * (Real.pi / 2 / P)) ^ 2) / 8 < 1) {x : ℝ^3} (hx : x ≠ 0) :
    √(∑ i : Fin 3,
        ‖fderiv ℝ (fun y ↦ -B.cartesianVelocity y) x (EuclideanSpace.single i 1)‖ ^ 2) ≤
      S / (1 - ((((2 * M + 5 : ℕ) : ℝ) * (Real.pi / 2 / N)) ^ 2 +
        (((2 * L + 1 : ℕ) : ℝ) * (Real.pi / 2 / P)) ^ 2) / 8) := by
  rw [B.sum_sq_fderiv_neg_cartesianVelocity x]
  exact B.sqrt_sum_sq_fderiv_cartesianVelocity_le_of_nodes hs hN hP hS0 hS hden hx

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
