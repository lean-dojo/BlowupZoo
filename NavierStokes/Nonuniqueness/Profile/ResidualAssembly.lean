/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualRowCheck
public import NavierStokes.Nonuniqueness.Profile.ResidualNodes
public import NavierStokes.Nonuniqueness.Profile.ResidualFactors

/-!
# The residual energy from node bounds

The three residual components at a node are the node formulas (`residualFormula`) of the exact
node variables of the candidate (`exactNodeVars`: the sines and cosines of the node and the 26
factor values; `eval_residualTrig_eq_residualFormula`). Node variables that are within `e` of the
exact ones and bounded by `X` change the formulas by at most `pairPolyErr / 968`, and sine-weighted
row sums of their squares bounded row by row bound the node sum of the approximations. Together
with the node-sum reduction this bounds the compactified residual energy
(`compactifiedResidualEnergy_le_of_nodeBounds`), for every candidate at scale `22` and every
`β` node count with `4M + 10 < 2N`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset CompactifiedTrig
open CAS.Analysis

/-- The node formula of component `c`. -/
noncomputable def residualFormula (c : Fin 3) : ℝ → ℝ → (ℕ → ℝ) → ℝ :=
  ![residualFormula0, residualFormula1, residualFormula2] c

/-- The monomials of component `c`. -/
def residualMonomials (c : Fin 3) : List PairMonomial :=
  ![residualMonomials0, residualMonomials1, residualMonomials2] c

/-- The integer-coefficient monomial list evaluates to 968 times the residual formula at inverse
scale `1/22` and inverse squared scale `1/484`. -/
theorem pairPolyValue_residualMonomials (c : Fin 3) (y : ℕ → ℝ) :
    pairPolyValue (residualMonomials c) y = 968 * residualFormula c (1 / 22) (1 / 484) y := by
  fin_cases c
  · exact pairPolyValue_residualMonomials0 y
  · exact pairPolyValue_residualMonomials1 y
  · exact pairPolyValue_residualMonomials2 y

/-- The residual-node square program equals the sum of the three squared residual formulas evaluated
on the scaled node variables. -/
theorem residualNodeSquares_eq (x : ℕ → ℕ × ℕ) :
    residualNodeSquares x = ∑ c, residualFormula c (1 / 22) (1 / 484) (scaledNodeVars x) ^ 2 := by
  simp [residualNodeSquares, residualFormula, Fin.sum_univ_three]

variable {M L : ℕ}

/-- The exact node variables of a candidate: `sin β, cos β, sin θ, cos θ` and the 26 factor
values in the order of the node formula. -/
noncomputable def exactNodeVars (B : CandidateCoefficients M L) (β θ : ℝ) : ℕ → ℝ :=
  fun v ↦ [Real.sin β, Real.cos β, Real.sin θ, Real.cos θ,
    (B.velocityTrig 0).eval β θ, (B.velocityTrig 0).dβ.eval β θ,
    (B.velocityTrig 0).dβ.dβ.eval β θ, (B.velocityTrig 0).dθ.eval β θ,
    (divSinβ (B.velocityTrig 0)).eval β θ, (divSinβ (B.velocityTrig 0)).dθ.eval β θ,
    (radialDθDivSinβθ B.velocityTrig).eval β θ, (radialDθDivSinβθ B.velocityTrig).dθ.eval β θ,
    (B.velocityTrig 1).eval β θ, (B.velocityTrig 1).dβ.eval β θ,
    (B.velocityTrig 1).dβ.dβ.eval β θ, (B.velocityTrig 1).dθ.eval β θ,
    (polarDivSinβθ B.velocityTrig).eval β θ, (polarDivSinβθ B.velocityTrig).dθ.eval β θ,
    (polarDivSinβθ B.velocityTrig).dθ.dθ.eval β θ,
    (B.velocityTrig 2).eval β θ, (B.velocityTrig 2).dβ.eval β θ,
    (B.velocityTrig 2).dβ.dβ.eval β θ, (B.velocityTrig 2).dθ.eval β θ,
    (swirlDivSinθ B.velocityTrig).eval β θ,
    (swirlDivSinβθ B.velocityTrig).eval β θ, (swirlDivSinβθ B.velocityTrig).dθ.eval β θ,
    (swirlDivSinβθ B.velocityTrig).dθ.dθ.eval β θ,
    B.pressureTrig.eval β θ, B.pressureTrig.dβ.eval β θ, B.pressureTrig.dθ.eval β θ].getD v 0

/-- At spatial scale 22, the exact residual table evaluates to the residual formula on its exact 30
node variables. -/
theorem eval_residualTrig_eq_residualFormula (B : CandidateCoefficients M L) (hs : B.scale = 22)
    (c : Fin 3) (β θ : ℝ) :
    (B.residualTrig c).eval β θ =
      residualFormula c (1 / 22) (1 / 484) (exactNodeVars B β θ) := by
  fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [B.eval_residualTrig_zero, hs]
    change _ = residualFormula0 (1 / 22) (1 / 484) (exactNodeVars B β θ)
    unfold residualFormula0 exactNodeVars
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring
  · rw [B.eval_residualTrig_one, hs]
    change _ = residualFormula1 (1 / 22) (1 / 484) (exactNodeVars B β θ)
    unfold residualFormula1 exactNodeVars
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring
  · rw [B.eval_residualTrig_two, hs]
    change _ = residualFormula2 (1 / 22) (1 / 484) (exactNodeVars B β θ)
    unfold residualFormula2 exactNodeVars
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring


/-- Every variable occurring in any residual component monomial has index below 30. -/
theorem residualMonomials_vars_lt (c : Fin 3) :
    ∀ μ ∈ residualMonomials c, ∀ v ∈ μ.vars, v < 30 := by
  fin_cases c <;> decide

variable {M L : ℕ}

/-- **The residual energy from node bounds.** Node variables `x j n` whose scaled values are
bounded by `X` and within `e` of the exact node variables, a polynomial perturbation bound
`968 δ`, sine-weighted row sums at most `bound j`, and the final inequality give the bound `E`
on the compactified residual energy. -/
theorem compactifiedResidualEnergy_le_of_nodeBounds (B : CandidateCoefficients M L)
    (hs : B.scale = 22) {N : ℕ} (hN : 4 * M + 10 < 2 * N) (hL : 4 * L + 10 ≤ 612)
    (x : ℕ → ℕ → ℕ → ℕ × ℕ) (X e : ℕ → ℝ)
    (hX : ∀ j : ℕ, j ≤ N → ∀ n : ℕ, n ≤ 612 → ∀ v < 30, |scaledNodeVars (x j n) v| ≤ X v)
    (he : ∀ j : ℕ, j ≤ N → ∀ n : ℕ, n ≤ 612 → ∀ v < 30, |exactNodeVars B ((j : ℝ) * Real.pi /
      (2 * N)) ((n : ℝ) * Real.pi / (2 * 612)) v - scaledNodeVars (x j n) v| ≤ e v)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ c, pairPolyErr (residualMonomials c) X e ≤ 968 * δ)
    (bound : ℕ → ℝ) (hrow : ∀ j ≤ N, ∑ n : Fin (612 + 1), quarterSinWeight 612 n *
      residualNodeSquares (x j n) ≤ bound j)
    {Q E : ℝ} (hQ : ∑ j : Fin (N + 1), quarterTrapezoidWeight N j * bound j ≤ Q)
    (hfinal : 4 * Real.pi * (√Q + δ * √(3 * (Real.pi / 2))) ^ 2 ≤ E) :
    B.compactifiedResidualEnergy ≤ ENNReal.ofReal E := by
  have hN0 : 0 < N := by omega
  refine B.compactifiedResidualEnergy_le_of_approx (by rw [hs]; norm_num) hN (by norm_num) hL
    (fun c j n ↦ residualFormula c (1 / 22) (1 / 484) (scaledNodeVars (x j n))) hδ0 ?_ ?_ hfinal
  · intro c j n
    rw [eval_residualTrig_eq_residualFormula B hs]
    have h := abs_pairPolyValue_sub_le_of_lt (residualMonomials c)
      (exactNodeVars B (((j : ℕ) : ℝ) * Real.pi / (2 * N)) (((n : ℕ) : ℝ) * Real.pi / (2 * 612)))
      (scaledNodeVars (x j n)) X e (residualMonomials_vars_lt c)
      (hX j (Nat.lt_succ_iff.mp j.isLt) n (Nat.lt_succ_iff.mp n.isLt))
      (he j (Nat.lt_succ_iff.mp j.isLt) n (Nat.lt_succ_iff.mp n.isLt))
    rw [pairPolyValue_residualMonomials, pairPolyValue_residualMonomials, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 968)] at h
    have := (hδ c)
    push_cast at h ⊢
    nlinarith [abs_nonneg (residualFormula c (1 / 22) (1 / 484)
      (exactNodeVars B (((j : ℕ) : ℝ) * Real.pi / (2 * N)) (((n : ℕ) : ℝ) * Real.pi / (2 * 612))) -
        residualFormula c (1 / 22) (1 / 484) (scaledNodeVars (x j n)))]
  · refine le_trans ?_ hQ
    refine sum_le_sum fun j _ ↦ ?_
    calc ∑ n : Fin (612 + 1), quarterTrapezoidWeight N j * quarterSinWeight 612 n *
          ∑ c, residualFormula c (1 / 22) (1 / 484) (scaledNodeVars (x j n)) ^ 2
        = quarterTrapezoidWeight N j * ∑ n : Fin (612 + 1), quarterSinWeight 612 n *
            residualNodeSquares (x j n) := by
          rw [mul_sum]
          exact sum_congr rfl fun n _ ↦ by rw [residualNodeSquares_eq]; ring
      _ ≤ quarterTrapezoidWeight N j * bound j :=
          mul_le_mul_of_nonneg_left (hrow j (Nat.lt_succ_iff.mp j.isLt))
            (quarterTrapezoidWeight_pos hN0 _).le

end NavierStokes.SpectralProfile
