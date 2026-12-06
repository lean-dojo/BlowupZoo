/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradFormula
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NodeVars
public import NavierStokes.Nonuniqueness.Exact.Odd.GradientParity
public import NavierStokes.Nonuniqueness.Exact.Candidates.Normalization

/-!
# What a passing node test says about the gradient of the stored eigenfunction

## Motivation

The node test of `EigenResidual.GradProgram` compares two integers, formed from the variables
of the row program, with a threshold. What does a passing test say about the nine gradient
tables of the exact field, and about the nine reflected tables, at the nodes of the row?

## The idea

At every `(β, θ)` the nine gradient tables of a stored odd field of scale `s` are `1/s` times
`F + V`, where `F` and `V` are matrices of polynomials in the exact node variables: the part of
column 0 and the part of the later columns. The reflected tables are `1/s` times `F - V`, and
`F - V` and `-F + V` have the same squares. So the sum of the squares of the nine values is
`gradSquares false` at the exact variables over `s²`, and for the reflected tables it is
`gradSquares true` over `s²` (`sum_sq_gradientTrig_eq`, `sum_sq_reflectedGradientTrig_eq`).
The integer of the test is the same sum of squares at the program variables, at the scale
`2^860` (`cast_gradSq`). The program variables are within stated errors of the exact ones, so
each of the nine entries moves by at most the perturbation bound of its two lists of monomials
(`abs_gradFormula_sub_le`), and the triangle inequality in `ℝ⁹` gives
`E ≤ (1 + κ) P + (1 + 1/κ) 9 η²` for the exact sum `E` and the sum `P` of the program
(`gradSquares_le_of_gradSq_le`). For the November eigenfunction the scale is `22`, the sizes
and errors are the decimal tables `eigenNodeBound`, `eigenNodeErr`, and `η = 10⁻¹⁴`.

## Main results

* `gradSquares`, `cast_gradSq` (all pair maps, both signs): the integer of the test is
  `(2^430)²` times the sum of the squares of the nine entries of `±F + V` at the scaled
  variables.
* `firstGradMonomials`, `laterGradMonomials`, `gradErr`, `abs_gradFormula_sub_le` (all real
  values of the variables with sizes and errors, both signs): the perturbation of one entry.
* `gradSquares_le_of_gradSq_le` (all real values of the variables, all pair maps with sizes and
  errors, all thresholds, both signs): the sum of the squares at the values from the integer.
* `gradRowCheck_eigenProgramVars`, `gradSq_le_of_gradRowCheck` (all node variables, numbers of
  nodes, strides and thresholds): the test on the variables of the program, and the two integer
  bounds that a passing test gives at each tested node.
* `sum_sq_eq_gradSquares_div` (all real numbers, both signs): nine numbers whose squares are
  those of the entries of `±F + V` over `s²` have the sum of squares `gradSquares / s²`.
* `sum_sq_gradientTrig_eq`, `sum_sq_reflectedGradientTrig_eq`,
  `sum_sq_gradientTrig_le_of_gradSq_le` (all stored odd fields and profiles, all `(β, θ)`; no
  sign of the scale is assumed): the sums of the squares of the nine tables and of the nine
  reflected tables, as `gradSquares` over `s²` and from the two integers.
* `gradNodeBound`, `gradErr_le`, `cast_gradThreshold_le`, `gradRowCheckAt_eq`,
  `sum_sq_gradientTrig_le_of_gradRowCheckAt` (one example, the November eigenfunction): if the
  test of the row `j` passes, then at every node `θ = m π / 1410`, `m ≤ 705`, of the row the
  sum of the squares of the nine gradient tables, and that of the nine reflected tables, is at
  most `gradNodeBound`, about `0.039²`.

## Relations

`gradSq`, `gradRowCheck`, `gradThreshold`, `gradRowCheckAt` are those of
`EigenResidual.GradProgram`; `firstGradFormula`, `laterGradFormula`,
`eval_gradientTrig_eq_formula`, `eval_sub_eq_formula` those of `EigenResidual.GradFormula`;
`Eigenpair.CandidateCoefficients.reflectedGradientTrig` that of
`Exact/Odd/GradientParity.lean`; `scaledVars`, `signedPair`, `pairValue_signedPair` those of
`EigenResidual.RowCheck`; `eigenScale` that of `EigenResidual.NodeFormula`;
`le_of_sqrt_le_add` that of `EigenResidual.Chain`; `eigenVars`, `eigenNodeBound`,
`eigenNodeErr`, `abs_eigenExact_sub_eigenVars_le` those of `EigenResidual.NodeVars`;
`November.rawEigenfunction_scale` that of `Exact/Candidates/Normalization.lean`. SymLean
has the values of the pair operations (`pairValue_pairAdd`, `pairValue_pairMul`,
`pairValue_pairSub`, `pairValue_pairSmul`), the perturbation bound `pairPolyErr` with
`abs_pairPolyValue_sub_le_of_lt`, and `natAll_spec`. Level 8 has `cast_pairSq` and the triangle
inequality `NavierStokes.Nonuniqueness.sqrt_sum_mul_sq_le`. The module is the twin of
`EigenResidual.SupNode` for (4.68), with nine entries in place of three and with the
perturbation bound from lists of monomials, as `abs_comboFormula_sub_le` has it for (4.66).
`gradRows_check` (`EigenResidual.GradRows`) is the hypothesis of
`sum_sq_gradientTrig_le_of_gradRowCheckAt` for every row, and `EigenResidual.GradBound` joins
the two with the grid bound.

## What stays open

The statements are at the nodes of the rows only. That the node bounds give (4.69) at every
point needs the grid bound for the nine tables and for the nine reflected tables, which is not
in this module. The threshold and the error `10⁻¹⁴` are not sharp: the largest perturbation
bound of an entry is about `3.14 · 10⁻¹⁵`, at the entry `(1, 1)` (the same sums of products of
decimals, evaluated exactly), and the largest node values of a floating-point survey of the rows
are about `0.03832` for the tables and `0.03740` for the reflected tables, against `0.039` (not
a proof). The step from a sign in front of the first part to the two differences is written out
in `abs_gradFormula_sub_le`; `EigenResidual.Chain` has it as a private lemma.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics CAS.Analysis Finset
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Exact.Residual

/-! ### The sum of the squares of the nine entries -/

/-- The sum over the nine entries `(i, k)` of the squares of `±F + V` at the values `y` of the
node variables: `F = firstGradFormula y` is the part of column 0, `V = laterGradFormula y` the
part of the later columns, and `F` has the sign `-` if `neg`. -/
def gradSquares (neg : Bool) (y : ℕ → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ k : Fin 3,
    ((cond neg (-1) 1 : ℝ) * firstGradFormula y i k + laterGradFormula y i k) ^ 2

/-! ### The integer of the test -/

-- The unit of the squares is a power of two with an exponent above 256, the default limit up
-- to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- **The integer of the node test as a sum of squares.** For both signs and all pair maps `x`,
the integer `gradSq neg x` is `(2 ^ 430) ^ 2` times the sum of the squares of the nine entries
of `±F + V` at the scaled variables of `x`. Every entry of the test is `cos² β`, at the scale
`2^124`, times a polynomial at the scale `2^306`: a word times a factor row, or two words times
a number of column 0, and the factor `2^62` where a factor row has no word next to it or the
origin quotient of column 0 has one. Two entries of the test, `(0, 2)` and `(1, 2)`, drop a
sign that the formulas have; their squares are the same. -/
theorem cast_gradSq (neg : Bool) (x : ℕ → ℕ × ℕ) :
    (gradSq neg x : ℝ) = (2 ^ 430) ^ 2 * gradSquares neg (scaledVars x) := by
  have e0 : eigenScale 0 = 62 := by decide
  have e1 : eigenScale 1 = 62 := by decide
  have e2 : eigenScale 2 = 62 := by decide
  have e3 : eigenScale 3 = 62 := by decide
  have e14 : eigenScale 14 = 244 := by decide
  have e15 : eigenScale 15 = 244 := by decide
  have e18 : eigenScale 18 = 244 := by decide
  have e19 : eigenScale 19 = 244 := by decide
  have e22 : eigenScale 22 = 244 := by decide
  have e23 : eigenScale 23 = 244 := by decide
  have e26 : eigenScale 26 = 244 := by decide
  have e27 : eigenScale 27 = 244 := by decide
  have e29 : eigenScale 29 = 244 := by decide
  have e30 : eigenScale 30 = 244 := by decide
  have e34 : eigenScale 34 = 244 := by decide
  have e35 : eigenScale 35 = 244 := by decide
  have e40 : eigenScale 40 = 182 := by decide
  have e41 : eigenScale 41 = 182 := by decide
  have e43 : eigenScale 43 = 182 := by decide
  have e44 : eigenScale 44 = 182 := by decide
  have e46 : eigenScale 46 = 182 := by decide
  have e47 : eigenScale 47 = 182 := by decide
  -- the integer in the values of the 22 pairs that the test reads
  simp only [gradSq, gradOriginPair, Nat.mul_eq, Nat.add_eq, Nat.pow_eq, Nat.cast_mul,
    Nat.cast_add, cast_pairSq, pairValue_pairAdd, pairValue_pairSub, pairValue_pairMul,
    pairValue_pairSmul, pairValue_signedPair, Int.cast_add, Int.cast_sub, Int.cast_mul]
  -- the nine entries of the two matrices at the scaled variables
  simp only [gradSquares, Fin.sum_univ_three, firstGradFormula, laterGradFormula,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, scaledVars, e0, e1, e2, e3, e14, e15, e18, e19, e22, e23, e26, e27, e29,
    e30, e34, e35, e40, e41, e43, e44, e46, e47]
  -- both signs: an identity of polynomials in the values of the 22 pairs
  cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring

/-! ### The perturbation of one entry -/

/-- The part of column 0 of entry `(i, k)` as a list of monomials with the coefficients `±1` in
the node variables: the list evaluates to `firstGradFormula y i k`
(`pairPolyValue_firstGradMonomials`). The four entries with the swirl have the empty list. -/
def firstGradMonomials : Fin 3 → Fin 3 → List PairMonomial :=
  ![![[⟨false, 1, [1, 1, 1, 41, 3]⟩, ⟨true, 1, [1, 1, 0, 40, 3]⟩],
      [⟨true, 1, [1, 1, 46, 2]⟩, ⟨true, 1, [1, 1, 47, 2]⟩],
      []],
    ![[⟨false, 1, [1, 1, 1, 44, 2]⟩, ⟨true, 1, [1, 1, 0, 43, 2]⟩],
      [⟨false, 1, [1, 1, 46, 3]⟩, ⟨false, 1, [1, 1, 47, 3]⟩],
      []],
    ![[],
      [],
      [⟨false, 1, [1, 1, 46, 3]⟩, ⟨false, 1, [1, 1, 47, 3]⟩]]]

/-- The part of the later columns of entry `(i, k)` as a list of monomials with the
coefficients `±1` in the node variables: the list evaluates to `laterGradFormula y i k`
(`pairPolyValue_laterGradMonomials`). -/
def laterGradMonomials : Fin 3 → Fin 3 → List PairMonomial :=
  ![![[⟨false, 1, [1, 1, 1, 15]⟩, ⟨true, 1, [1, 1, 0, 14]⟩],
      [⟨false, 1, [1, 1, 19]⟩, ⟨true, 1, [1, 1, 26, 2]⟩],
      [⟨true, 1, [1, 1, 34, 2]⟩]],
    ![[⟨false, 1, [1, 1, 1, 23]⟩, ⟨true, 1, [1, 1, 0, 22]⟩],
      [⟨false, 1, [1, 1, 27, 2]⟩, ⟨false, 1, [1, 1, 26, 3]⟩, ⟨false, 1, [1, 1, 18]⟩],
      [⟨true, 1, [1, 1, 3, 34]⟩]],
    ![[⟨false, 1, [1, 1, 1, 30]⟩, ⟨true, 1, [1, 1, 0, 29]⟩],
      [⟨false, 1, [1, 1, 35, 2]⟩, ⟨false, 1, [1, 1, 34, 3]⟩],
      [⟨false, 1, [1, 1, 18]⟩, ⟨false, 1, [1, 1, 3, 26]⟩]]]

/-- The monomials of the part of column 0 evaluate to `firstGradFormula`, at every entry and for
all values of the variables. -/
theorem pairPolyValue_firstGradMonomials (y : ℕ → ℝ) (i k : Fin 3) :
    pairPolyValue (firstGradMonomials i k) y = firstGradFormula y i k := by
  fin_cases i <;> fin_cases k <;>
    simp only [firstGradMonomials, firstGradFormula, pairPolyValue, PairMonomial.sign, List.map,
      List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.cond_false,
      Bool.cond_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    push_cast <;>
    ring

/-- The monomials of the part of the later columns evaluate to `laterGradFormula`, at every
entry and for all values of the variables. -/
theorem pairPolyValue_laterGradMonomials (y : ℕ → ℝ) (i k : Fin 3) :
    pairPolyValue (laterGradMonomials i k) y = laterGradFormula y i k := by
  fin_cases i <;> fin_cases k <;>
    simp only [laterGradMonomials, laterGradFormula, pairPolyValue, PairMonomial.sign, List.map,
      List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.cond_false,
      Bool.cond_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    push_cast <;>
    ring

/-- Every variable of the monomials of the part of column 0 is one of the 53 node variables, at
every entry. -/
theorem firstGradMonomials_vars_lt :
    ∀ i k : Fin 3, ∀ μ ∈ firstGradMonomials i k, ∀ v ∈ μ.vars, v < 53 := by
  decide

/-- Every variable of the monomials of the part of the later columns is one of the 53 node
variables, at every entry. -/
theorem laterGradMonomials_vars_lt :
    ∀ i k : Fin 3, ∀ μ ∈ laterGradMonomials i k, ∀ v ∈ μ.vars, v < 53 := by
  decide

/-- The perturbation bound of entry `(i, k)` of `±F + V`, from bounds `X` of the values and `e`
of the errors of the node variables: the sum of SymLean's bounds `pairPolyErr` of the two lists
of monomials of the entry. The sign does not enter. -/
def gradErr (X e : ℕ → ℝ) (i k : Fin 3) : ℝ :=
  pairPolyErr (firstGradMonomials i k) X e + pairPolyErr (laterGradMonomials i k) X e

/-- **The error of one entry.** If the values `y'` of the 53 node variables are bounded by `X`
and within `e` of the values `y`, then entry `(i, k)` of `±F + V` changes by at most
`gradErr X e i k` from `y'` to `y`, for both signs and all nine entries. -/
theorem abs_gradFormula_sub_le (neg : Bool) (y y' X e : ℕ → ℝ)
    (hX : ∀ v < 53, |y' v| ≤ X v) (he : ∀ v < 53, |y v - y' v| ≤ e v) (i k : Fin 3) :
    |(cond neg (-1) 1 * firstGradFormula y i k + laterGradFormula y i k) -
        (cond neg (-1) 1 * firstGradFormula y' i k + laterGradFormula y' i k)| ≤
      gradErr X e i k := by
  have hF : |firstGradFormula y i k - firstGradFormula y' i k| ≤
      pairPolyErr (firstGradMonomials i k) X e := by
    have h := abs_pairPolyValue_sub_le_of_lt (firstGradMonomials i k) y y' X e
      (firstGradMonomials_vars_lt i k) hX he
    rwa [pairPolyValue_firstGradMonomials, pairPolyValue_firstGradMonomials] at h
  have hV : |laterGradFormula y i k - laterGradFormula y' i k| ≤
      pairPolyErr (laterGradMonomials i k) X e := by
    have h := abs_pairPolyValue_sub_le_of_lt (laterGradMonomials i k) y y' X e
      (laterGradMonomials_vars_lt i k) hX he
    rwa [pairPolyValue_laterGradMonomials, pairPolyValue_laterGradMonomials] at h
  -- a sign in front of the first part does not change the size of its difference
  have hs : |(cond neg (-1) 1 : ℝ)| = 1 := by cases neg <;> simp
  have hsplit : cond neg (-1) 1 * firstGradFormula y i k + laterGradFormula y i k -
      (cond neg (-1) 1 * firstGradFormula y' i k + laterGradFormula y' i k) =
      cond neg (-1) 1 * (firstGradFormula y i k - firstGradFormula y' i k) +
        (laterGradFormula y i k - laterGradFormula y' i k) := by ring
  rw [hsplit, gradErr]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, hs, one_mul]
  exact add_le_add hF hV

/-! ### From the integer to the sum of the squares at the exact values -/

/-- **The sum of the squares at the exact values from the integer of the node test.** Let `y`
be values of the 53 node variables and `x` a pair map whose scaled values are at most `X` in
absolute value and within `e` of `y`. If the perturbation bound `gradErr X e` of each of the
nine entries is at most `η` and the integer `gradSq neg x` is at most `G ≤ t · 2^860`, then
`gradSquares neg y ≤ (1 + κ) t + (1 + 1/κ) 9 η²` for every `κ > 0`, for both signs. With the
exact node variables `y = eigenExactVars B A β θ` of a stored odd field this bounds its nine
gradient tables at `(β, θ)` (`sum_sq_gradientTrig_le_of_gradSq_le`). -/
theorem gradSquares_le_of_gradSq_le (neg : Bool) {y : ℕ → ℝ} {x : ℕ → ℕ × ℕ} {X e : ℕ → ℝ}
    {G : ℕ} {t η κ : ℝ} (hX : ∀ v < 53, |scaledVars x v| ≤ X v)
    (he : ∀ v < 53, |y v - scaledVars x v| ≤ e v) (hη : ∀ i k, gradErr X e i k ≤ η)
    (hG : gradSq neg x ≤ G) (ht : (G : ℝ) ≤ t * (2 ^ 430) ^ 2) (hκ : 0 < κ) :
    gradSquares neg y ≤ (1 + κ) * t + (1 + 1 / κ) * (9 * η ^ 2) := by
  -- each of the nine entries moves by at most `η`
  have hd : ∀ i k, |(cond neg (-1) 1 * firstGradFormula y i k + laterGradFormula y i k) -
      (cond neg (-1) 1 * firstGradFormula (scaledVars x) i k +
        laterGradFormula (scaledVars x) i k)| ≤ η := fun i k ↦
    (abs_gradFormula_sub_le neg y (scaledVars x) X e hX he i k).trans (hη i k)
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hd 0 0)
  -- the program's sum of squares is at most `t`
  have hP : gradSquares neg (scaledVars x) ≤ t := by
    have h1 : (gradSq neg x : ℝ) ≤ G := Nat.cast_le.mpr hG
    rw [cast_gradSq, mul_comm] at h1
    exact le_of_mul_le_mul_right (h1.trans ht) (by positivity)
  -- the double sum as a sum over the nine pairs of indices
  have hsum : ∀ z : ℕ → ℝ, gradSquares neg z = ∑ p : Fin 3 × Fin 3,
      (cond neg (-1) 1 * firstGradFormula z p.1 p.2 + laterGradFormula z p.1 p.2) ^ 2 :=
    fun z ↦ (Fintype.sum_prod_type' fun (i k : Fin 3) ↦
      (cond neg (-1) 1 * firstGradFormula z i k + laterGradFormula z i k) ^ 2).symm
  have hcard : ∑ _p : Fin 3 × Fin 3, (1 : ℝ) = 9 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    norm_num
  -- the triangle inequality in `ℝ⁹`, then squares
  have key := NavierStokes.Nonuniqueness.sqrt_sum_mul_sq_le
    (Finset.univ : Finset (Fin 3 × Fin 3)) (fun _ ↦ (1 : ℝ))
    (fun p ↦ cond neg (-1) 1 * firstGradFormula y p.1 p.2 + laterGradFormula y p.1 p.2)
    (fun p ↦ cond neg (-1) 1 * firstGradFormula (scaledVars x) p.1 p.2 +
      laterGradFormula (scaledVars x) p.1 p.2)
    (fun _ _ ↦ zero_le_one) hη0 fun p _ ↦ hd p.1 p.2
  simp only [one_mul] at key
  rw [hcard] at key
  have hS := le_of_sqrt_le_add (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hκ key
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9), mul_comm (η ^ 2) 9] at hS
  exact (hsum y).le.trans (hS.trans (add_le_add
    (mul_le_mul_of_nonneg_left ((hsum (scaledVars x)).symm.le.trans hP) (by linarith)) le_rfl))

/-! ### The test of a row -/

/-- The test of a row on the words, the factor rows and the numbers of column 0 of the program
is the test on `eigenProgramVars`, for all tables, sizes, rows, numbers of nodes, strides and
thresholds. -/
theorem gradRowCheck_eigenProgramVars {Lp L P : ℕ} (T : ThetaTables Lp P) (O : OddTables L)
    (N Mp M lit : ℕ) (pRad pPol pSw pPr radRow polRow swRow prRow a0Row b0Row : ℕ → ℕ)
    (j Q d G : ℕ) :
    gradRowCheck Q d
        (eigenNodeVars (betaWord N lit 1 1 j) (betaWord N lit 0 1 j) (betaWord P T.lit 1 1)
          (betaWord P T.lit 0 1)
          (eigenFactorRows T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow prRow j)
          (firstScalar N M lit a0Row b0Row j)) G =
      gradRowCheck Q d
        (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow prRow a0Row
          b0Row j) G :=
  rfl

/-- **A passing row test bounds both integers at each tested node.** If the test of a row with
the stride `d` passes for the node variables `x`, the nodes `d · m`, `m ≤ P`, and the threshold
`G`, then at each of these nodes the integers `gradSq false` and `gradSq true` are at most `G`.
For all node variables, numbers of nodes, strides and thresholds. -/
theorem gradSq_le_of_gradRowCheck {P d : ℕ} {x : ℕ → ℕ → ℕ × ℕ} {G : ℕ}
    (h : gradRowCheck P d x G = true) {m : ℕ} (hm : m ≤ P) :
    gradSq false (x (d * m)) ≤ G ∧ gradSq true (x (d * m)) ≤ G := by
  obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp (natAll_spec h (Nat.lt_succ_of_le hm))
  exact ⟨Nat.le_of_ble_eq_true h0, Nat.le_of_ble_eq_true h1⟩

/-! ### The nine tables of a stored odd field -/

/-- If the squares of nine numbers `g i k` are the squares of the entries of `±F + V` at the
values `y` over `s²`, then the sum of their squares is `gradSquares neg y / s²`. For all real
`g`, `y`, `s` and both signs. -/
theorem sum_sq_eq_gradSquares_div {neg : Bool} {y : ℕ → ℝ} {s : ℝ} {g : Fin 3 → Fin 3 → ℝ}
    (h : ∀ i k, g i k ^ 2 =
      (cond neg (-1) 1 * firstGradFormula y i k + laterGradFormula y i k) ^ 2 / s ^ 2) :
    ∑ i : Fin 3, ∑ k : Fin 3, g i k ^ 2 = gradSquares neg y / s ^ 2 := by
  unfold gradSquares
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ h i k

section Tables

variable {M L N K : ℕ} (B : Eigenpair.CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-- **The squares of the nine gradient tables as squares of the formulas.** For every stored
odd field `B` of scale `s`, every profile `A` (it enters only through variables that are not
read) and every `(β, θ)`: the sum of the squares of the nine values `G_ik(β, θ)` of
`gradientTrig` is `gradSquares false` at the exact node variables, over `s²`. No sign of the
scale is assumed. -/
theorem sum_sq_gradientTrig_eq (β θ : ℝ) :
    ∑ i : Fin 3, ∑ k : Fin 3, (B.gradientTrig i k).eval β θ ^ 2 =
      gradSquares false (eigenExactVars B A β θ) / B.scale ^ 2 :=
  sum_sq_eq_gradSquares_div (g := fun i k ↦ (B.gradientTrig i k).eval β θ) fun i k ↦ by
    simp only [eval_gradientTrig_eq_formula B A, Bool.cond_false]
    ring

/-- **The squares of the nine reflected tables as squares of the formulas.** For every stored
odd field `B` of scale `s`, every profile `A` and every `(β, θ)`: the sum of the squares of the
nine values of `reflectedGradientTrig`, the part of column 0 minus the part of the later
columns, is `gradSquares true` at the exact node variables, over `s²`: the squares of `F - V`
are those of `-F + V`. No sign of the scale is assumed. -/
theorem sum_sq_reflectedGradientTrig_eq (β θ : ℝ) :
    ∑ i : Fin 3, ∑ k : Fin 3, (B.reflectedGradientTrig i k).eval β θ ^ 2 =
      gradSquares true (eigenExactVars B A β θ) / B.scale ^ 2 :=
  sum_sq_eq_gradSquares_div (g := fun i k ↦ (B.reflectedGradientTrig i k).eval β θ)
    fun i k ↦ by
      simp only [Eigenpair.CandidateCoefficients.reflectedGradientTrig,
        eval_sub_eq_formula B A, Bool.cond_true]
      ring

/-- **The gradient tables at a point from the two integers of the node test.** Let `B` be a
stored odd field of scale `s`, `A` a profile, `(β, θ)` a point and `x` a pair map whose scaled
values are at most `X` in absolute value and within `e` of the exact node variables at
`(β, θ)`. If the perturbation bound `gradErr X e` of each of the nine entries is at most `η`
and the integers `gradSq false x` and `gradSq true x` are at most `G ≤ t · 2^860`, then for
every `κ > 0` the sum of the squares of the nine values of `gradientTrig` at `(β, θ)`, and that
of the nine values of `reflectedGradientTrig`, is at most
`((1 + κ) t + (1 + 1/κ) 9 η²) / s²`. No sign of the scale is assumed. -/
theorem sum_sq_gradientTrig_le_of_gradSq_le {β θ : ℝ} {x : ℕ → ℕ × ℕ} {X e : ℕ → ℝ} {G : ℕ}
    {s t η κ : ℝ} (hs : B.scale = s) (hX : ∀ v < 53, |scaledVars x v| ≤ X v)
    (he : ∀ v < 53, |eigenExactVars B A β θ v - scaledVars x v| ≤ e v)
    (hη : ∀ i k, gradErr X e i k ≤ η) (hG : gradSq false x ≤ G ∧ gradSq true x ≤ G)
    (ht : (G : ℝ) ≤ t * (2 ^ 430) ^ 2) (hκ : 0 < κ) :
    ∑ i : Fin 3, ∑ k : Fin 3, (B.gradientTrig i k).eval β θ ^ 2 ≤
        ((1 + κ) * t + (1 + 1 / κ) * (9 * η ^ 2)) / s ^ 2 ∧
      ∑ i : Fin 3, ∑ k : Fin 3, (B.reflectedGradientTrig i k).eval β θ ^ 2 ≤
        ((1 + κ) * t + (1 + 1 / κ) * (9 * η ^ 2)) / s ^ 2 := by
  subst hs
  exact ⟨(sum_sq_gradientTrig_eq B A β θ).le.trans (div_le_div_of_nonneg_right
      (gradSquares_le_of_gradSq_le false hX he hη hG.1 ht hκ) (sq_nonneg _)),
    (sum_sq_reflectedGradientTrig_eq B A β θ).le.trans (div_le_div_of_nonneg_right
      (gradSquares_le_of_gradSq_le true hX he hη hG.2 ht hκ) (sq_nonneg _))⟩

end Tables

/-! ### The November eigenfunction -/

/-- The bound of the sum of the squares of the nine gradient tables at a node whose test
passes: `((1 + κ) · 0.736164 + (1 + 1/κ) · 9 η²) / 22²` with `κ = 10⁻⁹` and `η = 10⁻¹⁴`, about
`1.521000002 · 10⁻³`, the square of about `0.03900000002`. -/
def gradNodeBound : ℝ :=
  ((1 + 1 / 10 ^ 9) * (736164 / 10 ^ 6) + (1 + 1 / (1 / 10 ^ 9)) * (9 * (1 / 10 ^ 14) ^ 2)) /
    22 ^ 2

/-- With the sizes `eigenNodeBound` and the errors `eigenNodeErr`, each of the nine entries of
`±F + V` moves by at most `10⁻¹⁴`. Each bound is a sum of at most five products of decimals. -/
theorem gradErr_le (i k : Fin 3) :
    gradErr (fun v ↦ (eigenNodeBound v : ℝ)) (fun v ↦ (eigenNodeErr v : ℝ)) i k ≤
      1 / 10 ^ 14 := by
  fin_cases i <;> fin_cases k <;>
    norm_num [gradErr, firstGradMonomials, laterGradMonomials, pairPolyErr, prodErr,
      eigenNodeBound, eigenNodeErr]

-- The threshold is a quotient of `736164 · 2^860`, an exponent above 256, the default limit up
-- to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- The threshold of the node test of the gradient is at most `736164 / 10^6` at the scale
`2^860`. -/
theorem cast_gradThreshold_le : (gradThreshold : ℝ) ≤ 736164 / 10 ^ 6 * (2 ^ 430) ^ 2 := by
  have h1 : gradThreshold * 10 ^ 6 ≤ 736164 * 2 ^ 860 := Nat.div_mul_le_self _ _
  have h2 : (gradThreshold : ℝ) * 10 ^ 6 ≤ 736164 * 2 ^ 860 := by exact_mod_cast h1
  rw [← pow_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact h2

/-- The test of the row `j` is the test of a row on the program variables `eigenVars j`, at the
706 nodes with the stride two. -/
theorem gradRowCheckAt_eq (j : ℕ) :
    gradRowCheckAt j = gradRowCheck 705 2 (eigenVars j) gradThreshold :=
  gradRowCheck_eigenProgramVars tables oddTables 2008 700 300 trigTableLiteral2008 profileRad
    profilePol profileSw profilePr eigenRad eigenPol eigenSw eigenPr eigenA0 eigenB0 j 705 2
    gradThreshold

/-- **A passing node test bounds the gradient tables of the stored eigenfunction at the nodes
of the row.** If the test of the row `j` passes, then at every node `m ≤ 705` the sum of the
squares of the nine gradient tables of the stored November eigenfunction at `(β_j, θ_m)`, with
`β_j = j π / 4016` and `θ_m = m π / 1410`, is at most `gradNodeBound`, and so is the sum of the
squares of the nine reflected tables, whose values are, up to the sign of the matrix, those of
the gradient tables at `(-β_j, θ_m)`. The test reads the node `2 m` of the 1411 nodes of the
row. -/
theorem sum_sq_gradientTrig_le_of_gradRowCheckAt {j : ℕ} (h : gradRowCheckAt j = true) {m : ℕ}
    (hm : m ≤ 705) :
    ∑ i : Fin 3, ∑ k : Fin 3, (November.rawEigenfunction.gradientTrig i k).eval
          (j * (Real.pi / (2 * (2008 : ℕ)))) (m * (Real.pi / (2 * (705 : ℕ)))) ^ 2 ≤
        gradNodeBound ∧
      ∑ i : Fin 3, ∑ k : Fin 3, (November.rawEigenfunction.reflectedGradientTrig i k).eval
          (j * (Real.pi / (2 * (2008 : ℕ)))) (m * (Real.pi / (2 * (705 : ℕ)))) ^ 2 ≤
        gradNodeBound := by
  rw [gradRowCheckAt_eq] at h
  have hn : 2 * m < 1410 + 1 := by omega
  have hβ : (j : ℝ) * (Real.pi / (2 * ((2008 : ℕ) : ℝ))) =
      (j : ℝ) * Real.pi / (2 * ((2008 : ℕ) : ℝ)) := (mul_div_assoc _ _ _).symm
  -- the node `m` of the test is the node `2 m` of the row
  have hθ : (m : ℝ) * (Real.pi / (2 * ((705 : ℕ) : ℝ))) =
      ((2 * m : ℕ) : ℝ) * Real.pi / (2 * ((1410 : ℕ) : ℝ)) := by
    push_cast
    ring
  rw [hβ, hθ]
  exact sum_sq_gradientTrig_le_of_gradSq_le November.rawEigenfunction November.profile
    November.rawEigenfunction_scale
    (fun v hv ↦ (abs_eigenExact_sub_eigenVars_le j hn hv).2)
    (fun v hv ↦ (abs_eigenExact_sub_eigenVars_le j hn hv).1)
    gradErr_le (gradSq_le_of_gradRowCheck h hm) cast_gradThreshold_le (by norm_num)

end NavierStokes.Nonuniqueness.Exact.EigenResidual
