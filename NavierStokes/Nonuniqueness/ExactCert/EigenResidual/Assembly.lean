/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.ExactVars

/-!
# The energy and the mass of a stored odd eigenpair from passing row checks

## Motivation

`EigenResidual.Chain` bounds the energy of the residual and the mass of a stored odd field from
enclosures of row sums of program values. `EigenResidual.RowCheck` gives such enclosures from a
passing test of a row, and `EigenResidual.ExactVars` says which exact numbers the program
values approximate. What is left to assume when the three are put together?

## The idea

The program values at the row `j`, the place `q` of the orbit and the node `n` are the
components of `comboFormula` at the scaled program variables, and those of the mass are the
components of `massFormula`. Their squares are the squares of the row check
(`comboSquares_eq_sum`, `massSquares_eq_sum`), so a passing check of the row `j` encloses the
row sums: above by `(stored + tol) / U`, below by `(1 - ρ) (stored - tol) / U`, with `ρ` the
relative accuracy of the stored sine weights. The exact combinations are the same formulas at
the exact node variables (`comboFormula_eigenExactVars`, `massFormula_eigenExactVars`), and a
formula changes by at most its perturbation bound when its variables change
(`abs_comboFormula_sub_le`, `abs_massFormula_sub_le`). So the hypotheses on the nodes are
bounds `X` of the program variables and `e` of their distance to the exact variables, and the
two theorems of the chain apply.

## Main results

Both for all stored odd fields `B` of scale `22`, all profiles `A` of the same scale, every
rule with `4 NB` nodes in `β` and `P` panels in `θ` that is exact for the tables, and all
program variables `x j n` with passing row checks (scope: all).

* `massIndex`: the stored sum of the mass that the place `q` of an orbit uses.
* `integral_inner_rawResidual_le_of_rowChecks`: `∫ |E|² ≤ 4π 22³ Q` for the raw residual `E`
  at the stored eigenvalue, where `Q` bounds the sum over the nodes of the upper products of
  the weight bounds and the row enclosures.
* `le_integral_inner_cartesianVelocity_of_rowChecks`: `4π 22³ Q ≤ ∫ |v|²`, where `Q` is below
  the sum of the lower products.

## Relations

The two theorems are `integral_inner_rawResidual_le_of_rows` and
`le_integral_inner_cartesianVelocity_of_rows` (`EigenResidual.Chain`) with the program values of
`comboFormula` and `massFormula`, the enclosures of `comboSum_le_of_eigenRowCheck`,
`le_comboSum_of_eigenRowCheck`, `massSum_le_of_eigenRowCheck`, `le_massSum_of_eigenRowCheck`
(`EigenResidual.RowCheck`) and the exact side of `EigenResidual.ExactVars`.
`November.rawResidualBound_of_integrals`
(`Exact/Candidates/RawScaling.lean`) takes the two conclusions.

## What stays open

Five hypotheses are not discharged here, for any data: the sizes `X` and the errors `e` of the
53 program variables, the passing row checks, the two-sided bounds of the stored sine weights,
the bounds of the weights of the period rule, and the comparison of the two sums `Q`. For the
November eigenpair `EigenResidual.Final` discharges four of them (with `EigenResidual.NodeVars`,
`SinWeights`, `PeriodWeightBounds`, `FinalSums` and `FinalBounds`) and keeps the row checks as
its hypothesis.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics CAS.Analysis Finset PDE.Analysis PDE.Analysis.TrigPoly2 MeasureTheory
open NavierStokes.SpectralProfile
open scoped RealInnerProductSpace

variable {M L N K Nβ Nθ : ℕ} (B : Eigenpair.CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-- The stored sum of the mass that the place `q` of an orbit uses: `0`, the sum of
`w v₀ + w v₁`, where column 0 has the sign `+`, and `1`, the sum of `-w v₀ + w v₁`, where it
has the sign `-`. -/
def massIndex (q : ℕ) : ℕ := cond (comboNegA q) 1 0

/-- The index of the mass sum of a place is `0` or `1`. -/
theorem massIndex_lt (q : ℕ) : massIndex q < 2 := by
  unfold massIndex
  cases comboNegA q <;> decide

/-- The sign of the mass sum `massIndex q` is the sign of column 0 at the place `q`. -/
theorem beq_massIndex (q : ℕ) : Nat.beq (massIndex q) 1 = comboNegA q := by
  unfold massIndex
  cases comboNegA q <;> rfl

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- **The energy of the residual from passing row checks.** Let `B` be a stored odd field of
scale `22` and `A` a profile of the same scale, with a rule of `4 NB` nodes in `β` and `P`
panels in `θ` that is exact for the residual table at the stored eigenvalue. Let `weight` be
stored sine weights with `(1 - ρ) weight n / (P 2^100) ≤ ω_n ≤ weight n / (P 2^100)`, and let
the row check pass at every row `j ≤ NB` for program variables `x j n`. If, at every row and
node, the 53 scaled program variables (with the row constants of the node `0`) are bounded by
`X` and within `e` of the exact node variables, the perturbation bounds `comboErr X e` of the
node formulas are at most `968 · 2^55 δ`, and `whi i` bounds the weight of the node `i`, then

`∫ |E|² ≤ 4π 22³ Q`,

for every `Q` that bounds the sum over the `4 NB` nodes of the upper products of `whi i` with
the enclosure of the row sum of its row and place, widened by `κ > 0` and `δ`. -/
theorem integral_inner_rawResidual_le_of_rowChecks (hs : B.scale = 22)
    (hA : A.scale = B.scale) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) {NB P : ℕ} (hNB : 0 < NB) (hN : Nβ + Nβ < 2 * NB)
    (hP : 0 < P) (hNP : (Nθ + Nθ) / 2 ≤ P) {weight : ℕ → ℕ} {ρ : ℝ} (hρ : ρ ≤ 1)
    (hw : ∀ n < P + 1, quarterSinWeight P n ≤ (weight n : ℝ) / (P * 2 ^ 100))
    (hwl : ∀ n < P + 1, (1 - ρ) * ((weight n : ℝ) / (P * 2 ^ 100)) ≤ quarterSinWeight P n)
    {x : ℕ → ℕ → ℕ → ℕ × ℕ} {stored tol : ℕ → ℕ → ℕ}
    (hrows : ∀ j ≤ NB, eigenRowCheck P weight (x j) (stored j) (tol j) = true)
    {δ : ℝ} {κ : ℕ → ℝ} (hδ : 0 ≤ δ) (hκ : ∀ q, 0 < κ q) {X e : ℕ → ℝ}
    (hX : ∀ j ≤ NB, ∀ n < P + 1, ∀ v < 53, |scaledVars (eigenPick (x j 0) (x j n)) v| ≤ X v)
    (he : ∀ j ≤ NB, ∀ n < P + 1, ∀ v < 53,
      |eigenExactVars B A ((j : ℕ) * Real.pi / ((2 * NB : ℕ) : ℝ)) (n * Real.pi / (2 * P)) v -
        scaledVars (eigenPick (x j 0) (x j n)) v| ≤ e v)
    (hXe : ∀ c, comboErr X e c ≤ 968 * 2 ^ 55 * δ)
    {whi : ℕ → ℝ} (hW : ∀ i < 2 * (2 * NB), quarterPeriodWeight (2 * NB) i ≤ whi i) {Q : ℝ}
    (hQ : ∑ i ∈ range (2 * (2 * NB)), upperProd (whi i)
        (((1 - ρ) * (((stored (nodeRow NB i) (nodePattern NB i) : ℝ) -
              tol (nodeRow NB i) (nodePattern NB i)) /
            (P * 2 ^ 100 * (968 * 2 ^ 55 * 2 ^ 674) ^ 2)) -
            (1 + 1 / κ (nodePattern NB i)) * (3 * δ ^ 2)) / (1 + κ (nodePattern NB i)))
        ((1 + κ (nodePattern NB i)) *
            (((stored (nodeRow NB i) (nodePattern NB i) : ℝ) +
              tol (nodeRow NB i) (nodePattern NB i)) /
              (P * 2 ^ 100 * (968 * 2 ^ 55 * 2 ^ 674) ^ 2)) +
          (1 + 1 / κ (nodePattern NB i)) * (3 * δ ^ 2)) ≤ Q) :
    ∫ y, ⟪B.rawResidual A (-4077108353970909 / 2 ^ 55) y,
        B.rawResidual A (-4077108353970909 / 2 ^ 55) y⟫ ≤
      4 * Real.pi * B.scale ^ 3 * Q := by
  refine integral_inner_rawResidual_le_of_rows B A (by rw [hs]; norm_num) hA _ h₁ h₂ hNB hN hP
    hNP (fun j q m c ↦ comboFormula (comboNegA q) (comboNegP q)
      (scaledVars (eigenPick (x j 0) (x j m))) c) hδ hκ ?_
    (sLo := fun j q ↦ (1 - ρ) * (((stored j q : ℝ) - tol j q) /
      (P * 2 ^ 100 * (968 * 2 ^ 55 * 2 ^ 674) ^ 2)))
    (sHi := fun j q ↦ ((stored j q : ℝ) + tol j q) /
      (P * 2 ^ 100 * (968 * 2 ^ 55 * 2 ^ 674) ^ 2)) ?_ hW hQ
  · intro j hj q hq m hm c
    rw [comboFormula_eigenExactVars B A hs h₁ h₂]
    exact abs_comboFormula_sub_le _ _ _ _ X e (hX j hj m hm) (he j hj m hm) hXe c
  · intro j hj q hq
    simp only [← comboSquares_eq_sum]
    exact ⟨le_comboSum_of_eigenRowCheck hP hρ hwl (hrows j hj) hq,
      comboSum_le_of_eigenRowCheck hP hw (hrows j hj) hq⟩

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- **The mass from passing row checks.** Let `B` be a stored odd field of scale `22`, with a
rule of `4 NB` nodes in `β` and `P` panels in `θ` that is exact for its weighted velocity, and
let the row check pass at every row `j ≤ NB` for program variables `x j n`, with stored sine
weights as in `integral_inner_rawResidual_le_of_rowChecks`. If, at every row and node, the
scaled program variables are bounded by `X` and within `e` of the exact node variables, the
perturbation bounds `massErr X e` are at most `δ`, and `wlo i` is below the weight of the node
`i`, then

`4π 22³ Q ≤ ∫ |v|²`,

for every `Q` below the sum over the nodes of the lower products of `wlo i` with the enclosure
of the mass sum `massIndex q` of its row. The profile `A` enters only through the node
variables that the mass does not use. -/
theorem le_integral_inner_cartesianVelocity_of_rowChecks (hs : B.scale = 22) {NB P : ℕ}
    (hNB : 0 < NB) (hN : 2 * M + 3 + (2 * M + 3) < 2 * NB) (hP : 0 < P)
    (hLP : (2 * L + 2 * L) / 2 ≤ P) {weight : ℕ → ℕ} {ρ : ℝ} (hρ : ρ ≤ 1)
    (hw : ∀ n < P + 1, quarterSinWeight P n ≤ (weight n : ℝ) / (P * 2 ^ 100))
    (hwl : ∀ n < P + 1, (1 - ρ) * ((weight n : ℝ) / (P * 2 ^ 100)) ≤ quarterSinWeight P n)
    {x : ℕ → ℕ → ℕ → ℕ × ℕ} {stored tol : ℕ → ℕ → ℕ}
    (hrows : ∀ j ≤ NB, eigenRowCheck P weight (x j) (stored j) (tol j) = true)
    {δ : ℝ} {κ : ℕ → ℝ} (hδ : 0 ≤ δ) (hκ : ∀ q, 0 < κ q) {X e : ℕ → ℝ}
    (hX : ∀ j ≤ NB, ∀ n < P + 1, ∀ v < 53, |scaledVars (x j n) v| ≤ X v)
    (he : ∀ j ≤ NB, ∀ n < P + 1, ∀ v < 53,
      |eigenExactVars B A ((j : ℕ) * Real.pi / ((2 * NB : ℕ) : ℝ)) (n * Real.pi / (2 * P)) v -
        scaledVars (x j n) v| ≤ e v)
    (hXe : ∀ c, massErr X e c ≤ δ)
    {wlo : ℕ → ℝ} (hW : ∀ i < 2 * (2 * NB), wlo i ≤ quarterPeriodWeight (2 * NB) i) {Q : ℝ}
    (hQ : Q ≤ ∑ i ∈ range (2 * (2 * NB)), lowerProd (wlo i)
        (((1 - ρ) * (((stored (nodeRow NB i) (4 + massIndex (nodePattern NB i)) : ℝ) -
              tol (nodeRow NB i) (4 + massIndex (nodePattern NB i))) /
            (P * 2 ^ 100 * (2 ^ 306) ^ 2)) -
            (1 + 1 / κ (nodePattern NB i)) * (3 * δ ^ 2)) / (1 + κ (nodePattern NB i)))
        ((1 + κ (nodePattern NB i)) *
            (((stored (nodeRow NB i) (4 + massIndex (nodePattern NB i)) : ℝ) +
              tol (nodeRow NB i) (4 + massIndex (nodePattern NB i))) /
              (P * 2 ^ 100 * (2 ^ 306) ^ 2)) +
          (1 + 1 / κ (nodePattern NB i)) * (3 * δ ^ 2))) :
    4 * Real.pi * B.scale ^ 3 * Q ≤
      ∫ y, ⟪B.cartesianVelocity y, B.cartesianVelocity y⟫ := by
  refine le_integral_inner_cartesianVelocity_of_rows B (by rw [hs]; norm_num) hNB hN hP hLP
    (fun j q m c ↦ massFormula (comboNegA q) (scaledVars (x j m)) c) hδ hκ ?_
    (sLo := fun j q ↦ (1 - ρ) * (((stored j (4 + massIndex q) : ℝ) -
      tol j (4 + massIndex q)) / (P * 2 ^ 100 * (2 ^ 306) ^ 2)))
    (sHi := fun j q ↦ ((stored j (4 + massIndex q) : ℝ) + tol j (4 + massIndex q)) /
      (P * 2 ^ 100 * (2 ^ 306) ^ 2)) ?_ hW hQ
  · intro j hj q hq m hm c
    rw [massFormula_eigenExactVars B A]
    exact (abs_massFormula_sub_le _ _ _ X e (hX j hj m hm) (he j hj m hm) c).trans (hXe c)
  · intro j hj q _
    simp only [← massSquares_eq_sum, ← beq_massIndex q]
    exact ⟨le_massSum_of_eigenRowCheck hP hρ hwl (hrows j hj) (massIndex_lt q),
      massSum_le_of_eigenRowCheck hP hw (hrows j hj) (massIndex_lt q)⟩

end NavierStokes.Nonuniqueness.Exact.EigenResidual
