/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.BlockPhiNeg
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.BlockResNeg
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddResidual
public import Upstream.SymLean.Numerics.UpperLDL

/-!
# `Θ_s^v ≤ 33.6` and (4.78) for the November data, from enclosures of Gram matrices

## Motivation

The bound `Θ_s^v ≤ 33.6` of the symmetric part of `G^v` (arXiv:2509.25116v3, pp. 40 and 46) and
(4.78), `Θ_r^v ≤ 0.027` (p. 43), are two-sided bounds of quadratic forms. How accurately do the
integrals of the stored fields have to be known for them?

## The idea

Both are the test of Remark 8 with the block `K = ½ [[0, 1], [1, 0]]` on a Gram matrix of 50
fields: `W_φ = [[GQ, -X⊥], [-X⊥ᵀ, H⊥]]` for the fields `q_j^v` and `φ_j^v`, and
`W_r = [[GQ, G_BR], [G_BRᵀ, GR]]` for the fields `q_j^v` and the raw residual columns `E_j`. The
claim is `|(W α)ᵀ K (W α)| ≤ θ αᵀ W α` for all `α`, with `θ = 32.6` and `θ = 0.026`.

Let every entry of each block be within a radius of its centre. The Schur test with the
weight `1` on the first block and a weight `q` on the second puts `W` below the centre plus a
shift on the diagonal of each block: `2^-11` and `1/2` for `W_φ` with `q = 1/32`, and `2^-11`
and `2^-14` for `W_r`, where the weight `q` and the radii `r₁₂` of `G_BR` and `r₂₂` of `GR` are
free as long as `25 (2⁻¹² / 25 + r₁₂ q) ≤ 2⁻¹¹` and `25 (r₁₂ + r₂₂ q) ≤ q · 2⁻¹⁴` (for example
`q = 1` and both radii `10⁻⁶`). For these upper matrices `U` the kernel has checked that
`U` is positive definite and that `θ U - U K U` and `θ U + U K U` are positive semidefinite.

The projected blocks `X⊥ = X - t bᵀ` and `H⊥ = H - b bᵀ` differ from the raw ones by at most
`|t_i| |b_j|` and `|b_i| |b_j|`. The numbers `t_i = ⟨q_i, v̄⟩` need no enclosure: by the
Cauchy-Schwarz inequality `|t_i| ≤ ‖q_i‖ ‖v̄‖ = √(GQ_ii) ≤ 9/4`, since `‖v̄‖ = 1` and every entry
of `GQ` is at most `5`. With `|b_j| ≤ 1.9·10⁻⁵` the radii of the raw blocks leave this room.
For (4.78) the projection term `ε_v √(bᵀ GQ b)` is at most
`ε_v / 100`, from `|b_j| ≤ 1.9·10⁻⁵` and `|GQ_{ij}| ≤ 5`, and `0.026 + ε_v / 100 ≤ 0.027`.

The float extremes of `U^{1/2} K U^{1/2}` are `-18.4395` and `32.5352` for `W_φ`, and
`-0.023672` and `0.024351` for `W_r`. The float values of the planner are
`max |b_j| = 1.7·10⁻¹⁴` and `max |t_j| = 0.5059`, and the largest entry of the centre of `GQ` is
`4.81`; the authors' Step 6 encloses each `b_j` in an interval around zero of radius at most
`1.64·10⁻⁵`.

## Main results

All for one example, the November data.

* `abs_gramQOdd_le`, `abs_massQVbar_le`: `|GQ_ij| ≤ 5` and `|t_j| ≤ 9/4` from the enclosure of
  `GQ`.
* `thetaSBound_of_enclosures`: `ThetaSBound` from enclosures of the entries of `GQ`, `X` and
  `H` and the bound of `b`.
* `residual_le_of_enclosures`: `OddResidualLe` from the bound of the raw residual of the eigenpair,
  (4.81), enclosures of the entries of `GQ` and of `G_BR` and `GR` at the stored eigenvalue, and
  the bound of `b`, for all radii of `G_BR` and `GR` and every weight that the two shifts of the
  checked upper matrix allow.

## Relations

The kernel checks are `upperPhi_check`, `testPhiPos_check`, `testPhiNeg_check` and
`upperRes_check`, `testResPos_check`, `testResNeg_check`. They enter through
`CAS.Numerics.abs_dotProduct_swap_mulVec_le_of_ldltCheck`, and the upper matrices come from the
enclosures by `CAS.Numerics.dotProduct_fromBlocks_mulVec_le_submatrix_dyadicMatrix_add` (both
staged, `Upstream/SymLean/Numerics/UpperLDL.lean`). The reductions are
`November.thetaSBound_of_gram` (`Candidates/OddGram.lean`) and `November.odd_residual_le_of_gram`
(`Candidates/OddResidual.lean`). The authors' code tests `32.52` and `0.02690 - ε_v s` on
interval matrices with an interval factorization (`verify_gram_spectrum`); here the tests are
at `32.6` and `0.026`, on exact upper matrices, with the factor as a witness only.

## What stays open

The enclosures are hypotheses of this module. Four of them are theorems: the entries of `GQ`
(`November.gramQOdd_enclosure`, `../OddQGram/Bound.lean`), the entries of `X`
(`November.crossQPhi_enclosure`, `../OddCross/Bound.lean`), the entries of `H`
(`gramPhiRawOdd_enclosure`, `MassEnclosure.lean`) and the 25 numbers `b_j`
(`OddFields.abs_massPhiVbar_le`, `../OddFields/CrossFinal.lean`). So every hypothesis of
`thetaSBound_of_enclosures` is a theorem, and `Enclosures.lean` has `Θ_s^v ≤ 33.6` with no
hypothesis (`thetaSBound`). The others are enclosures of integrals over `ℝ³` that involve the
matrix `Q` and the ball modes: 625 entries of `G_BR` and 325 of `GR` for
`residual_le_of_enclosures`, which also takes the bound of the raw residual of the eigenpair and
(4.81). `residual_le_of_ballEnclosures` (`BallEnclosures.lean`) gets them from the ball integrals of
the columns and the squared norms of their table parts off the ball. Two node families enclose
these, the radii are `2·10⁻⁶` and `1.93·10⁻⁶`, and (4.78) is `residual_le`
(`OddFamilyBounds.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddMatrix

open Finset Matrix CAS.Numerics CAS.Analysis.Matrix NavierStokes.Nonuniqueness.Exact.November
open scoped RealInnerProductSpace

/-- The shift of the first block of `W_φ` is `2^-11`, in units of `2^-30`. -/
private theorem shiftPhi_castAdd (i : Fin 25) : shiftPhi (Fin.castAdd 25 i) = 2 ^ 19 := by
  have h : ((Fin.castAdd 25 i : Fin (25 + 25)) : ℕ) < 25 := i.isLt
  simp only [shiftPhi, h, ↓reduceIte, shiftQB]
  norm_num

/-- The shift of the second block of `W_φ` is `1/2`, in units of `2^-30`. -/
private theorem shiftPhi_natAdd (i : Fin 25) : shiftPhi (Fin.natAdd 25 i) = 2 ^ 29 := by
  have h : ¬((Fin.natAdd 25 i : Fin (25 + 25)) : ℕ) < 25 := by
    rw [Fin.val_natAdd]
    omega
  simp only [shiftPhi, h, ↓reduceIte, shiftPB]
  norm_num

/-- The shift of the first block of `W_r` is `2^-11`, in units of `2^-30`. -/
private theorem shiftRes_castAdd (i : Fin 25) : shiftRes (Fin.castAdd 25 i) = 2 ^ 19 := by
  have h : ((Fin.castAdd 25 i : Fin (25 + 25)) : ℕ) < 25 := i.isLt
  simp only [shiftRes, h, ↓reduceIte, shiftQB]
  norm_num

/-- The shift of the second block of `W_r` is `2^-14`, in units of `2^-30`. -/
private theorem shiftRes_natAdd (i : Fin 25) : shiftRes (Fin.natAdd 25 i) = 2 ^ 16 := by
  have h : ¬((Fin.natAdd 25 i : Fin (25 + 25)) : ℕ) < 25 := by
    rw [Fin.val_natAdd]
    omega
  simp only [shiftRes, h, ↓reduceIte, shiftRB]
  norm_num

/-- Every entry of `GQ` is at most `5` in absolute value, if every entry is within `2^-12 / 25`
of its centre: the centres are below `5 - 2^-16` (`centerQ_mem`). -/
theorem abs_gramQOdd_le
    (hQ : ∀ i j, |gramQOdd i j - (centerQ i j : ℝ) / 2 ^ 30| ≤ 1 / 102400) (i j : Fin 25) :
    |gramQOdd i j| ≤ 5 := by
  have h1 := abs_le.mp (hQ i j)
  have h2 : (-(5 * 2 ^ 30 - 2 ^ 14) : ℝ) ≤ (centerQ i j : ℝ) := by
    exact_mod_cast (centerQ_mem i j).1
  have h3 : (centerQ i j : ℝ) ≤ 5 * 2 ^ 30 - 2 ^ 14 := by
    exact_mod_cast (centerQ_mem i j).2
  have h4 : (-(5 * 2 ^ 30 - 2 ^ 14) : ℝ) / 2 ^ 30 ≤ (centerQ i j : ℝ) / 2 ^ 30 :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have h5 : (centerQ i j : ℝ) / 2 ^ 30 ≤ (5 * 2 ^ 30 - 2 ^ 14) / 2 ^ 30 :=
    div_le_div_of_nonneg_right h3 (by positivity)
  have e1 : (-(5 * 2 ^ 30 - 2 ^ 14) : ℝ) / 2 ^ 30 = -5 + 1 / 65536 := by norm_num
  have e2 : ((5 * 2 ^ 30 - 2 ^ 14 : ℝ)) / 2 ^ 30 = 5 - 1 / 65536 := by norm_num
  rw [e1] at h4
  rw [e2] at h5
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

/-- **The pairings `t_j = ⟨q_j^v, v̄⟩` are at most `9/4` in absolute value**, if every entry of
`GQ` is within `2^-12 / 25` of its centre. By the Cauchy-Schwarz inequality
`|t_j| ≤ ‖q_j‖ ‖v̄‖`, with `‖v̄‖ = 1` and `‖q_j‖² = GQ_jj ≤ 5`. So the numbers `t_j` need no
enclosure of their own. -/
theorem abs_massQVbar_le
    (hQ : ∀ i j, |gramQOdd i j - (centerQ i j : ℝ) / 2 ^ 30| ≤ 1 / 102400) (i : Fin 25) :
    |massQVbar i| ≤ 9 / 4 := by
  have hG : gramQOdd i i ≤ 5 := (le_abs_self _).trans (abs_gramQOdd_le hQ i i)
  have hv : ‖Selfsimilar.massField vbar memLp_vbar‖ = 1 := by
    rw [Selfsimilar.norm_massField, eLpNorm_vbar, ENNReal.toReal_one]
  have hq : ‖qOddL2 i‖ ^ 2 = gramQOdd i i := by
    rw [← real_inner_self_eq_norm_sq]
    exact Selfsimilar.inner_massField_massField (memLp_two_qOdd i) (memLp_two_qOdd i)
  have ht : massQVbar i = ⟪qOddL2 i, Selfsimilar.massField vbar memLp_vbar⟫ :=
    (Selfsimilar.inner_massField_massField (memLp_two_qOdd i) memLp_vbar).symm
  have h1 := abs_real_inner_le_norm (qOddL2 i) (Selfsimilar.massField vbar memLp_vbar)
  rw [hv, mul_one] at h1
  have h2 : ‖qOddL2 i‖ ≤ 9 / 4 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hq]
    exact hG.trans (by norm_num)
  rw [ht]
  exact h1.trans h2

/-- **`Θ_s^v ≤ 33.6` from enclosures of three Gram matrices**, pp. 40 and 46: the symmetric
part of `G^v` has norm at most `32.6` for the November data, if every entry of `GQ` is within
`2^-12 / 25` of `centerQ / 2^30`, every entry of the cross matrix `X` within `2.6·10⁻⁴` of
`centerX / 2^30`, every entry of `H` within `0.0099` of `centerH / 2^30`, and
`|b_j| ≤ 1.9·10⁻⁵`. The enclosures put `W_φ` below the upper matrix of the three kernel checks
of `K` and `-K` at `32.6`; the numbers `t_j` are bounded by `abs_massQVbar_le`. -/
theorem thetaSBound_of_enclosures
    (hQ : ∀ i j, |gramQOdd i j - (centerQ i j : ℝ) / 2 ^ 30| ≤ 1 / 102400)
    (hX : ∀ i j, |crossQPhiRawOdd i j - (centerX i j : ℝ) / 2 ^ 30| ≤ 26 / 10 ^ 5)
    (hH : ∀ i j, |gramPhiRawOdd i j - (centerH i j : ℝ) / 2 ^ 30| ≤ 99 / 10 ^ 4)
    (hb : ∀ i, |massPhiVbar i| ≤ 19 / 10 ^ 6) : ThetaSBound := by
  have hw := Selfsimilar.memLp_two_sumElim memLp_two_qOdd memLp_two_phiOdd
  refine thetaSBound_of_gram fun α ↦ ?_
  have h := abs_dotProduct_swap_mulVec_le_of_ldltCheck (m := 25) (s := 30) (tn := 163) (td := 5)
    (by norm_num) upperPhi_check (by norm_num) testPhiPos_check (by norm_num)
    testPhiNeg_check (by norm_num) (by norm_num)
    (Selfsimilar.isSymm_of_integral_inner _ gramQPhiOdd_apply)
    (Selfsimilar.dotProduct_mulVec_nonneg_of_integral_inner _ hw gramQPhiOdd_apply)
    (fun x ↦ ?_) α
  · have e : ((163 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 326 / 10 := by norm_num
    rw [e] at h
    exact h
  · refine dotProduct_fromBlocks_mulVec_le_submatrix_dyadicMatrix_add (M := blockPhi)
      (w := shiftPhi) (r₁₁ := 1 / 102400) (r₁₂ := 1 / 3200) (r₂₂ := 1 / 100) (q := 1 / 32)
      (by norm_num) (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i ↦ ?_)
      (fun i ↦ ?_) x
    · rw [(blockPhi_blocks i j).1]
      exact hQ i j
    · -- `-X⊥ = -(X - t bᵀ)` against the centre `-centerX`
      have h1 := abs_le.mp (hX i j)
      have h2 : |massQVbar i * massPhiVbar j| ≤ 9 / 4 * (19 / 10 ^ 6) := by
        rw [abs_mul]
        exact mul_le_mul (abs_massQVbar_le hQ i) (hb j) (abs_nonneg _) (by norm_num)
      have h3 := abs_le.mp h2
      rw [(blockPhi_blocks i j).2.1]
      simp only [crossQPhiOdd, Matrix.of_apply]
      push_cast
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
    · rw [(blockPhi_blocks i j).2.2.1, (blockPhi_blocks j i).2.1]
    · -- `H⊥ = H - b bᵀ` against the centre `centerH`
      have h1 := abs_le.mp (hH i j)
      have h2 : |massPhiVbar i * massPhiVbar j| ≤ 19 / 10 ^ 6 * (19 / 10 ^ 6) := by
        rw [abs_mul]
        exact mul_le_mul (hb i) (hb j) (abs_nonneg _) (by norm_num)
      have h3 := abs_le.mp h2
      rw [(blockPhi_blocks i j).2.2.2]
      simp only [gramPhiOdd, Matrix.of_apply]
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
    · rw [shiftPhi_castAdd]
      norm_num
    · rw [shiftPhi_natAdd]
      norm_num

/-- The form of `GQ` at `b` is small: if every entry of `GQ` is within `2^-12 / 25` of its
centre and `|b_j| ≤ 1.9·10⁻⁵`, then `bᵀ GQ b ≤ (1/100)²`. Every entry of `GQ` is at most `5`
in absolute value, so the form is at most `625 · 5 · (1.9·10⁻⁵)²`. -/
theorem dotProduct_gramQOdd_mulVec_massPhiVbar_le
    (hQ : ∀ i j, |gramQOdd i j - (centerQ i j : ℝ) / 2 ^ 30| ≤ 1 / 102400)
    (hb : ∀ i, |massPhiVbar i| ≤ 19 / 10 ^ 6) :
    massPhiVbar ⬝ᵥ gramQOdd *ᵥ massPhiVbar ≤ (1 / 100) ^ 2 := by
  have hG (i j : Fin 25) : |gramQOdd i j| ≤ 5 := abs_gramQOdd_le hQ i j
  rw [← sum_sum_mul_mul_eq_dotProduct_mulVec]
  calc ∑ i, ∑ j, gramQOdd i j * massPhiVbar i * massPhiVbar j
      ≤ ∑ _i : Fin 25, ∑ _j : Fin 25, (5 * (19 / 10 ^ 6) * (19 / 10 ^ 6) : ℝ) := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
        calc gramQOdd i j * massPhiVbar i * massPhiVbar j
            ≤ |gramQOdd i j * massPhiVbar i * massPhiVbar j| := le_abs_self _
          _ = |gramQOdd i j| * |massPhiVbar i| * |massPhiVbar j| := by rw [abs_mul, abs_mul]
          _ ≤ 5 * (19 / 10 ^ 6) * (19 / 10 ^ 6) :=
              mul_le_mul (mul_le_mul (hG i j) (hb i) (abs_nonneg _) (by norm_num)) (hb j)
                (abs_nonneg _) (by norm_num)
    _ ≤ (1 / 100) ^ 2 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

/-- **(4.78) from enclosures of three Gram matrices at the stored eigenvalue**, p. 43:
`Θ_r^v ≤ 0.027` for the November data, under the bound `‖E_raw‖ ≤ ε_v` of the raw residual of
the eigenpair and (4.81), if every entry of `GQ` is within `2^-12 / 25` of `centerQ / 2^30`,
every entry of `G_BR` within `r₁₂` of `centerBR / 2^30`, every entry of `GR` within `r₂₂` of
`centerR / 2^30`, and `|b_j| ≤ 1.9·10⁻⁵`, for all radii `r₁₂`, `r₂₂` and every weight `q > 0`
with `25 (2⁻¹² / 25 + r₁₂ q) ≤ 2⁻¹¹` and `25 (r₁₂ + r₂₂ q) ≤ q · 2⁻¹⁴`. Here `G_BR` and `GR` are
the matrices of the raw residual columns at `rawEigenvalue`, the stored dyadic number, not at
`λ̄`. The enclosures put `W_r` at that number below the upper matrix of the three kernel checks
of `K` and `-K` at `0.026`, whose shifts are `2⁻¹¹` on the block of `GQ` and `2⁻¹⁴` on the block
of `GR`; the stored eigenvalue in the place of `λ̄` costs `ε_v · 52.1`
(`November.abs_rawEigenvalue_sub_mul_sum_coordOdd_le`), and the projection term is at most
`ε_v / 100`: `0.026 + 52.11 ε_v ≤ 0.027`. The radii `10⁻⁶`, `10⁻⁶` with `q = 1` are one case;
`2·10⁻⁶`, `1.9·10⁻⁶` with `q = 4` are another. -/
theorem residual_le_of_enclosures (hraw : RawResidualBound) (h481 : OddAmplificationLe)
    (hQ : ∀ i j, |gramQOdd i j - (centerQ i j : ℝ) / 2 ^ 30| ≤ 1 / 102400)
    {r₁₂ r₂₂ q : ℝ} (hq : 0 < q)
    (hBR : ∀ i j, |crossQResidualOddAt rawEigenvalue i j - (centerBR i j : ℝ) / 2 ^ 30| ≤ r₁₂)
    (hR : ∀ i j, |gramResidualOddAt rawEigenvalue i j - (centerR i j : ℝ) / 2 ^ 30| ≤ r₂₂)
    (h₁ : 25 * (1 / 102400 + r₁₂ * q) ≤ 1 / 2 ^ 11)
    (h₂ : 25 * (r₁₂ + r₂₂ * q) ≤ q * (1 / 2 ^ 14))
    (hb : ∀ i, |massPhiVbar i| ≤ 19 / 10 ^ 6) : OddResidualLe := by
  refine odd_residual_le_of_gram (eigenpair_residual_le_of_raw hraw) (lam := rawEigenvalue)
    (θ := 13 / 500) (s := 1 / 100) (e := epsV * (521 / 10)) (by norm_num) (fun α ↦ ?_) (by norm_num)
    (dotProduct_gramQOdd_mulVec_massPhiVbar_le hQ hb)
    (fun f hf hfv ↦ abs_rawEigenvalue_sub_mul_sum_coordOdd_le hraw h481 hf hfv) (by norm_num [epsV])
  have h := abs_dotProduct_swap_mulVec_le_of_ldltCheck (m := 25) (s := 30) (tn := 13)
    (td := 500) (by norm_num) upperRes_check (by norm_num) testResPos_check
    (by norm_num) testResNeg_check (by norm_num) (by norm_num)
    (residualGramOddAt_isSymm rawEigenvalue)
    (dotProduct_residualGramOddAt_mulVec_nonneg rawEigenvalue) (fun x ↦ ?_) α
  · have e : ((13 : ℕ) : ℝ) / ((500 : ℕ) : ℝ) = 13 / 500 := by norm_num
    rw [e] at h
    exact h
  · refine dotProduct_fromBlocks_mulVec_le_submatrix_dyadicMatrix_add (M := blockRes)
      (w := shiftRes) (r₁₁ := 1 / 102400) (r₁₂ := r₁₂) (r₂₂ := r₂₂) (q := q)
      hq (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i ↦ ?_)
      (fun i ↦ ?_) x
    · rw [(blockRes_blocks i j).1]
      exact hQ i j
    · rw [(blockRes_blocks i j).2.1]
      exact hBR i j
    · rw [(blockRes_blocks i j).2.2.1, (blockRes_blocks j i).2.1]
    · rw [(blockRes_blocks i j).2.2.2]
      exact hR i j
    · rw [shiftRes_castAdd]
      calc ((25 : ℕ) : ℝ) * (1 / 102400 + r₁₂ * q) = 25 * (1 / 102400 + r₁₂ * q) := by norm_num
        _ ≤ 1 / 2 ^ 11 := h₁
        _ = ((2 ^ 19 : ℕ) : ℝ) / 2 ^ 30 := by norm_num
    · rw [shiftRes_natAdd]
      calc ((25 : ℕ) : ℝ) * (r₁₂ + r₂₂ * q) = 25 * (r₁₂ + r₂₂ * q) := by norm_num
        _ ≤ q * (1 / 2 ^ 14) := h₂
        _ = q * (((2 ^ 16 : ℕ) : ℝ) / 2 ^ 30) := by norm_num

end NavierStokes.Nonuniqueness.Exact.OddMatrix
