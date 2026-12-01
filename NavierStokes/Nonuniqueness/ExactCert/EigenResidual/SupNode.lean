/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NodeVars

/-!
# What a passing node test says about the stored eigenfunction

## Motivation

The node test of `EigenResidual.SupProgram` compares an integer, formed from the variables of
the row program, with a threshold. What does a passing test say about the exact field at the
nodes of the row?

## The idea

At every `(β, θ)` the squared size `cos² β ∑_k U_k(β, θ)²` of a stored odd field is the sum of
the squares of the mass formula at the exact node variables read through `supIndex`: the
values of the later tables are the variables `14`, `22`, `29`, the first column is `f cos θ`,
`g sin θ`, `0` with the variables `40`, `43`, and `cos β` is the variable `1`
(`cos_sq_mul_sum_sq_velocityTables`). The integer of the test is the same sum of squares at
the program variables, at the scale `2^612` (`cast_supSq`). The program variables are within
stated errors of the exact ones, so each of the three components moves by at most the
perturbation bound of the mass formula at the re-indexed sizes and errors, and the triangle
inequality in `ℝ³` gives `E ≤ (1 + κ) P + (1 + 1/κ) 3 η²` for the exact sum `E` and the sum `P`
of the program (`cos_sq_mul_sum_sq_le_of_supSq_le`). For the November eigenfunction the sizes
and errors are the decimal tables `eigenNodeBound`, `eigenNodeErr`, and `η = 10⁻¹⁸`.

## Main results

* `cast_supSq` (all pair maps), `cos_sq_mul_sum_sq_velocityTables` (all stored odd fields, all
  `(β, θ)`): the integer and the exact squared size as squares of the mass formula.
* `cos_sq_mul_sum_sq_le_of_supSq_le` (all stored odd fields, all pair maps with sizes and
  errors, all thresholds): the exact squared size from the integer.
* `supNodeBound`, `cos_sq_mul_sum_sq_le_of_supRowCheckAt` (one example, the November
  eigenfunction): if the test of the row `j` passes, then `cos² β_j ∑_k U_k(β_j, θ_n)²` is at
  most `supNodeBound`, about `9.00000001 · 10⁻⁴`, at every node `n ≤ 1410`.

## Relations

`massSquares`, `cast_massSq` are those of `EigenResidual.RowCheck`; `massFormula`, `massErr`,
`abs_massFormula_sub_le`, `massSquares_eq_sum`, `le_of_sqrt_le_add` those of
`EigenResidual.Chain`; `eval_firstVelocityTrig_zero` to `_two` and `eigenExactVars` those of
`EigenResidual.ExactVars`; `abs_eigenExact_sub_eigenVars_le` that of `EigenResidual.NodeVars`.
The triangle inequality is level 8's `NavierStokes.Nonuniqueness.sqrt_sum_mul_sq_le`. The mass
rule of the (4.66) certificate uses the same lemmas without the index map
(`le_integral_inner_cartesianVelocity_of_rows`). `EigenResidual.SupBound` joins the statement
with the cover of the quadrant.

## What stays open

Nothing here. The threshold `9 / 10^4` and the error `10⁻¹⁸` are not sharp: the largest node
value is about `8.1002 · 10⁻⁴` (float survey `Computation/Exact/check-eigen-sup.py`, not a
proof) and the perturbation bound is about `2.3 · 10⁻¹⁹` (the same sum of products of decimals,
evaluated exactly).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics CAS.Analysis Finset
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Exact.Residual
open NavierStokes.Nonuniqueness.FiniteRank (cosMode)

/-! ### The index map -/

/-- `supIndex` keeps the indices below `53` below `53`. -/
theorem supIndex_lt : ∀ v < 53, supIndex v < 53 := by cega

/-- The test of a row on the words, the factor rows and the numbers of column 0 of the program
is the test on `eigenProgramVars`, for all tables, sizes, rows and thresholds. -/
theorem supRowCheck_eigenProgramVars {Lp L P : ℕ} (T : ThetaTables Lp P) (O : OddTables L)
    (N Mp M lit : ℕ) (pRad pPol pSw pPr radRow polRow swRow prRow a0Row b0Row : ℕ → ℕ)
    (j G : ℕ) :
    supRowCheck P
        (eigenNodeVars (betaWord N lit 1 1 j) (betaWord N lit 0 1 j) (betaWord P T.lit 1 1)
          (betaWord P T.lit 0 1)
          (eigenFactorRows T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow prRow j)
          (firstScalar N M lit a0Row b0Row j)) G =
      supRowCheck P
        (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow prRow a0Row
          b0Row j) G :=
  rfl

/-- The test of the row `j` is the test of a row on the program variables `eigenVars j`. -/
theorem supRowCheckAt_eq (j : ℕ) :
    supRowCheckAt j = supRowCheck 1410 (eigenVars j) supThreshold :=
  supRowCheck_eigenProgramVars tables oddTables 2008 700 300 trigTableLiteral2008 profileRad
    profilePol profileSw profilePr eigenRad eigenPol eigenSw eigenPr eigenA0 eigenB0 j
    supThreshold

/-! ### The integer and the exact squared size -/

-- The unit of the squares is a power of two with an exponent above 256, the default limit up
-- to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- The integer squared size at a node is `(2 ^ 306) ^ 2` times the squares of the mass formula
at the scaled variables read through `supIndex`, for all pairs: the index map keeps the scale
of every variable that the formula reads. -/
theorem cast_supSq (x : ℕ → ℕ × ℕ) :
    (supSq x : ℝ) = (2 ^ 306) ^ 2 * massSquares false fun v ↦ scaledVars x (supIndex v) := by
  rw [supSq, cast_massSq]
  rfl

variable {M L N K : ℕ} (B : Eigenpair.CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-- **The squared size of a stored odd field as squares of the mass formula.** For every
stored odd field `B`, every profile `A` (it enters only through variables that are not read)
and every `(β, θ)`: `cos² β ∑_k U_k(β, θ)²`, with `U_k` the velocity table of the first column
plus that of the later columns, is the sum of the squares of the mass formula at the exact
node variables read through `supIndex`. -/
theorem cos_sq_mul_sum_sq_velocityTables (β θ : ℝ) :
    Real.cos β ^ 2 * ∑ k : Fin 3,
        (B.firstColumn.velocityTrig k + B.laterVelocityTrig k).eval β θ ^ 2 =
      massSquares false fun v ↦ eigenExactVars B A β θ (supIndex v) := by
  rw [Fin.sum_univ_three, eval_add, eval_add, eval_add, eval_firstVelocityTrig_zero,
    eval_firstVelocityTrig_one, eval_firstVelocityTrig_two]
  simp only [massSquares, Bool.cond_false, one_mul]
  change _ = (Real.cos β * (firstColumnSum B.radial cosMode β * Real.cos θ +
      (B.laterVelocityTrig 0).eval β θ)) ^ 2 +
    (Real.cos β * (firstColumnSum B.overwrittenPolar cosMode β * Real.sin θ +
      (B.laterVelocityTrig 1).eval β θ)) ^ 2 +
    (Real.cos β * (B.laterVelocityTrig 2).eval β θ) ^ 2
  ring

/-- **The exact squared size from the integer of the node test.** Let `B` be a stored odd
field, `A` a profile, `(β, θ)` a point and `x` a pair map whose scaled values are at most `X`
and within `e` of the exact node variables. If the perturbation bound of the mass formula at
the re-indexed `X`, `e` is at most `η` in each component and the integer `supSq x` is at most
`G ≤ t · 2^612`, then `cos² β ∑_k U_k(β, θ)² ≤ (1 + κ) t + (1 + 1/κ) 3 η²` for every `κ > 0`. -/
theorem cos_sq_mul_sum_sq_le_of_supSq_le {β θ : ℝ} {x : ℕ → ℕ × ℕ} {X e : ℕ → ℝ} {G : ℕ}
    {t η κ : ℝ} (hX : ∀ v < 53, |scaledVars x v| ≤ X v)
    (he : ∀ v < 53, |eigenExactVars B A β θ v - scaledVars x v| ≤ e v)
    (hη : ∀ c, massErr (fun v ↦ X (supIndex v)) (fun v ↦ e (supIndex v)) c ≤ η)
    (hG : supSq x ≤ G) (ht : (G : ℝ) ≤ t * (2 ^ 306) ^ 2) (hκ : 0 < κ) :
    Real.cos β ^ 2 * ∑ k : Fin 3,
        (B.firstColumn.velocityTrig k + B.laterVelocityTrig k).eval β θ ^ 2 ≤
      (1 + κ) * t + (1 + 1 / κ) * (3 * η ^ 2) := by
  rw [cos_sq_mul_sum_sq_velocityTables B A, massSquares_eq_sum]
  -- each component of the mass formula moves by at most `η`
  have hd : ∀ c, |massFormula false (fun v ↦ eigenExactVars B A β θ (supIndex v)) c -
      massFormula false (fun v ↦ scaledVars x (supIndex v)) c| ≤ η := fun c ↦
    (abs_massFormula_sub_le false _ _ (fun v ↦ X (supIndex v)) (fun v ↦ e (supIndex v))
      (fun v hv ↦ hX _ (supIndex_lt v hv)) (fun v hv ↦ he _ (supIndex_lt v hv)) c).trans (hη c)
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hd 0)
  -- the program's sum of squares is at most `t`
  have hP : ∑ c, massFormula false (fun v ↦ scaledVars x (supIndex v)) c ^ 2 ≤ t := by
    rw [← massSquares_eq_sum]
    have h1 : (supSq x : ℝ) ≤ G := Nat.cast_le.mpr hG
    rw [cast_supSq, mul_comm] at h1
    exact le_of_mul_le_mul_right (h1.trans ht) (by positivity)
  -- the triangle inequality in `ℝ³`, then squares
  have key := NavierStokes.Nonuniqueness.sqrt_sum_mul_sq_le (Finset.univ : Finset (Fin 3))
    (fun _ ↦ (1 : ℝ)) (massFormula false fun v ↦ eigenExactVars B A β θ (supIndex v))
    (massFormula false fun v ↦ scaledVars x (supIndex v)) (fun _ _ ↦ zero_le_one) hη0
    fun c _ ↦ hd c
  simp only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_ofNat] at key
  have hS := le_of_sqrt_le_add (sum_nonneg fun c _ ↦ sq_nonneg _)
    (sum_nonneg fun c _ ↦ sq_nonneg _) hκ key
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_comm (η ^ 2) 3] at hS
  exact hS.trans (add_le_add (mul_le_mul_of_nonneg_left hP (by linarith)) le_rfl)

/-! ### The November eigenfunction -/

/-- The bound of the exact squared size at a node whose test passes:
`(1 + κ) · 9/10^4 + (1 + 1/κ) · 3 η²` with `κ = 10⁻⁹` and `η = 10⁻¹⁸`, about
`9.00000001 · 10⁻⁴`. -/
noncomputable def supNodeBound : ℝ :=
  (1 + 1 / 10 ^ 9) * (9 / 10 ^ 4) + (1 + 1 / (1 / 10 ^ 9)) * (3 * (1 / 10 ^ 18) ^ 2)

/-- With the sizes `eigenNodeBound` and the errors `eigenNodeErr` read through `supIndex`, each
component of `cos β` times the velocity moves by at most `10⁻¹⁸`. -/
theorem massErr_supIndex_le (c : Fin 3) :
    massErr (fun v ↦ (eigenNodeBound (supIndex v) : ℝ))
      (fun v ↦ (eigenNodeErr (supIndex v) : ℝ)) c ≤ 1 / 10 ^ 18 := by
  have s : supIndex 0 = 1 ∧ supIndex 2 = 2 ∧ supIndex 3 = 3 ∧ supIndex 37 = 14 ∧
      supIndex 38 = 22 ∧ supIndex 39 = 29 ∧ supIndex 48 = 40 ∧ supIndex 49 = 43 := by decide
  obtain ⟨s0, s2, s3, s37, s38, s39, s48, s49⟩ := s
  fin_cases c
  · norm_num [massErr, eigenNodeBound, eigenNodeErr, s0, s3, s37, s48]
  · norm_num [massErr, eigenNodeBound, eigenNodeErr, s0, s2, s38, s49]
  · norm_num [massErr, eigenNodeBound, eigenNodeErr, s0, s39]

-- The threshold is a quotient of `9 · 2^612`, an exponent above 256, the default limit up to
-- which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- The threshold of the node test is at most `9 / 10^4` at the scale `2^612`. -/
theorem cast_supThreshold_le : (supThreshold : ℝ) ≤ 9 / 10 ^ 4 * (2 ^ 306) ^ 2 := by
  have h1 : supThreshold * 10 ^ 4 ≤ 9 * 2 ^ 612 := Nat.div_mul_le_self _ _
  have h2 : (supThreshold : ℝ) * 10 ^ 4 ≤ 9 * 2 ^ 612 := by exact_mod_cast h1
  rw [← pow_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact h2

/-- **A passing node test bounds the stored eigenfunction at the nodes of the row.** If the
test of the row `j` passes, then at every node `n ≤ 1410` the squared size
`cos² β_j ∑_k U_k(β_j, θ_n)²` of the stored November eigenfunction, with
`β_j = j π / 4016` and `θ_n = n π / 2820`, is at most `supNodeBound`. -/
theorem cos_sq_mul_sum_sq_le_of_supRowCheckAt {j : ℕ} (h : supRowCheckAt j = true) {n : ℕ}
    (hn : n ≤ 1410) :
    Real.cos (j * (Real.pi / (2 * (2008 : ℕ)))) ^ 2 * ∑ k : Fin 3,
        (November.rawEigenfunction.firstColumn.velocityTrig k +
          November.rawEigenfunction.laterVelocityTrig k).eval
            (j * (Real.pi / (2 * (2008 : ℕ)))) (n * (Real.pi / (2 * (1410 : ℕ)))) ^ 2 ≤
      supNodeBound := by
  rw [supRowCheckAt_eq] at h
  have hG : supSq (eigenVars j n) ≤ supThreshold :=
    Nat.le_of_ble_eq_true (natAll_spec h (Nat.lt_succ_of_le hn))
  have hβ : (j : ℝ) * (Real.pi / (2 * ((2008 : ℕ) : ℝ))) =
      (j : ℝ) * Real.pi / (2 * ((2008 : ℕ) : ℝ)) := (mul_div_assoc _ _ _).symm
  have hθ : (n : ℝ) * (Real.pi / (2 * ((1410 : ℕ) : ℝ))) =
      (n : ℝ) * Real.pi / (2 * ((1410 : ℕ) : ℝ)) := (mul_div_assoc _ _ _).symm
  rw [hβ, hθ]
  exact cos_sq_mul_sum_sq_le_of_supSq_le November.rawEigenfunction November.profile
    (fun v hv ↦ (abs_eigenExact_sub_eigenVars_le j (Nat.lt_succ_of_le hn) hv).2)
    (fun v hv ↦ (abs_eigenExact_sub_eigenVars_le j (Nat.lt_succ_of_le hn) hv).1)
    massErr_supIndex_le hG cast_supThreshold_le (by norm_num)

end NavierStokes.Nonuniqueness.Exact.EigenResidual
