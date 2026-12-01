/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.ZeroTable

/-!
# The pairing of a field `Q ψ_a` with a table field at a node

## Motivation

The bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 43-44) is
tested on the cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩` of the fields `q_i = Q ψ̄_i / λ̄_i` and the stored
odd inverse fields `Φ_j`, and (4.87) uses the numbers `∫ ⟨Q ψ̄_j, v̄⟩`. In both, a field `Q ψ` of
ball modes is paired with a stored field that is not a combination of ball modes. The kernel of
the forcing rows pairs fields of the form `Q ψ_a` minus a table. What is the value of its two
slots for a pair in which the first field has modes and no table and the second a table and no
modes, and how far is it from the angular integral of `⟨Q ψ_a, t_b⟩` at the node?

## The idea

The node theorem `nodeOut_cs` takes, for each of the two fields of a pair, an exact field `f` and
an exact table `t`, with the distances of the rows of the kernel to them. Nothing but these
distances ties the two functions to the integers of the kernel. So the cross pair is a choice of
arguments: the exact table of the first field is zero and the exact field of the second is zero.
The two hypotheses that change then say that the trigonometric sums of the table rows of the
first field are at most `εt` in absolute value, and those of the field rows of the second at
most `εψ`. They hold for the zero table and for a field whose integer rows are zero, and no
statement about the integers `psiModel` is needed.

The targets of the two fields are `2 cψ ∑_j E_ij f_j` and `-√(2π) t_i`. Each is a constant times
a function, and a constant comes out of an interval integral whether the function is integrable
or not. So the pairing of the two targets against `sin θ` is
`-2 cψ √(2π) ∫₀^π ∑_i (∑_j E_ij f_j) t_i sin θ dθ`, with no hypothesis of continuity. For
`cψ = 1 / √(2 / π)`, the constant of the kernel of a row sector, the factor `2 cψ √(2π)` is `2π`.

## Main results

* `sinForm_of_eq_const_mul` (scope: all rows `u`, `v`, `U`, `V` and all constants `c`, `d`): if
  `u_i = c U_i` and `v_i = d V_i` at every angle, then
  `sinForm u v = c d ∫₀^π ∑_i U_i V_i sin θ dθ`.
* `tableTarget_zero_left` (scope: all entries, constants, tables, components and angles): the
  target of a table without a field is `-√(2π) t_i`.
* `sinForm_tableTarget_cross` (scope: all entries, constants, fields and tables): the pairing of
  the target of a field against the zero table with the target of a table without a field.
* `nodeOut_cs_cross` (scope: all type assignments `isSin`, all sector data with `NodeInputs`,
  all tables and all caps): at a node with flag `1`, for two fields `a ≤ b` such that the table
  rows of `a` are within `εt` of zero and the field rows of `b` within `εψ` of zero, the value
  of the pair is within `rE + √6 ρ (√(K_aa + rE) + √(K_bb + rE)) + 6 ρ²` of
  `-2 cψ √(2π) ∫₀^π ∑_i (∑_j E_ij f^a_j) t^b_i sin θ dθ`, with `ρ = tableRowErr εQ εψ εt α γ τ`
  and `rE = tableRoundErr ω ω (1 + 3 Dp γ + 642 Dt)`, and `K_aa + rE` is nonnegative.
* An `example`: `sinForm_tableTarget_zero`, the pairing of two fields against zero tables, is
  the case `c = d = 2 cψ` of `sinForm_of_eq_const_mul`.

## Relations

Uses `nodeOut_cs` (`Forcing/RowError.lean`), `tableTarget_zero` (`Forcing/ZeroTable.lean`) and
level 8's `sinForm` (`NavierStokes/Nonuniqueness/Ball/QGram/TableCS.lean`), `tableTarget`,
`tableRowErr`, `tableTrig` (`TableFieldError.lean`), `tableRoundErr` (`TableRounding.lean`),
`tabPairValue` (`TableNodeCS.lean`), `fieldTrig` (`NodeIntegral.lean`), `psiModel`
(`NodeSound.lean`). The twin for two fields with modes and zero tables is `nodeOut_cs_zeroTable`
(`Forcing/ZeroTable.lean`). Level 8 pairs its fields `Q ψ̄_a` with stored velocities by a kernel
of its own, `crossNodeOut` (`Ball/QGram/CrossKernel.lean`), whose node statement
`velCrossNode_sub_le` (`Ball/QGram/VelCrossChain.lean`) has the error by the coefficient sums of
the rows; here the kernel is `forcingNodeOut` and the error has the Cauchy-Schwarz form. The two
hypotheses on rows near zero hold with any nonnegative `εt`, `εψ` for rows that are zero, by
level 8's `tableTrig_zero` and `fieldTrig_zero` (`Ball/QGram/CrossChain.lean`).

## What stays open

* The instance for the November data is `November.oddCross_node_cs`
  (`Exact/OddFields/BallCrossNode.lean`): sector data of `30` fields, five of them without
  modes, with the rows of the stored odd fields at the nodes of the ball as tables. The sum
  over the nodes is taken there with the constants of the radial rule
  (`November.cross_rule_constants_of_rows`, `Exact/Forcing/CrossRadialConstants.lean`). The general
  form for a valid row sector with table fields is not written.
* The kernel has the pairs `a ≤ b`, so the field with the table comes after the field with the
  modes. The statement with the two roles exchanged is not written.
* `nodeOut_cs` has one bound `ρ` for the rows of both fields, and so has the statement here: the
  error of the table rows also multiplies the square root of the diagonal value of the table
  field.
* `sinForm_of_eq_const_mul` is about level 8's `sinForm` and belongs next to it in
  `Ball/QGram/TableCS.lean`; `sinForm_tableTarget_zero` (`Forcing/ZeroTable.lean`) keeps its own
  proof, since that file is not changed here.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Forcing

variable {isSin : Fin 6 → Bool}

/-! ### The pairing of two targets -/

/-- **The pairing against `sin θ` is homogeneous in each row.** If the rows `u`, `v` are at every
angle the multiples `u_i = c U_i` and `v_i = d V_i` of rows `U`, `V`, then
`sinForm u v = c d ∫₀^π ∑_i U_i V_i sin θ dθ`. No continuity is asked: a constant comes out of an
interval integral whether the integrand is integrable or not. -/
theorem sinForm_of_eq_const_mul {u v U V : Fin 3 → ℝ → ℝ} {c d : ℝ}
    (hu : ∀ i θ, u i θ = c * U i θ) (hv : ∀ i θ, v i θ = d * V i θ) :
    sinForm u v = c * d * ∫ θ in (0 : ℝ)..π, (∑ i, U i θ * V i θ) * sin θ := by
  unfold sinForm
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [hu, hv, Fin.sum_univ_three]
  ring

/-- The target of a table without a field is `-√(2π) t_i`: the twin of `tableTarget_zero`, the
target of a field against the zero table. -/
theorem tableTarget_zero_left (E : Fin 6 → ℝ → ℝ) (cψ : ℝ) (t : Fin 3 → ℝ → ℝ) (i : Fin 3)
    (θ : ℝ) : tableTarget E cψ (fun _ _ ↦ 0) t i θ = -√(2 * π) * t i θ := by
  simp only [tableTarget, mul_zero, sum_const_zero, zero_sub, neg_mul]

/-- **The pairing of the target of a field with the target of a table.** The pairing against
`sin θ` of the target of a field `fa` against the zero table with the target of a table `tb`
without a field is `-2 cψ √(2π)` times `∫₀^π ∑_i (∑_j E_ij f^a_j) t^b_i sin θ dθ`, the angular
integral of the inner product of the field `E f^a` with the table field. It holds for all
entries, fields and tables: no continuity is asked. -/
theorem sinForm_tableTarget_cross (E : Fin 6 → ℝ → ℝ) (cψ : ℝ) (fa : ℝ → Fin 3 → ℝ)
    (tb : Fin 3 → ℝ → ℝ) :
    sinForm (tableTarget E cψ fa fun _ _ ↦ 0) (tableTarget E cψ (fun _ _ ↦ 0) tb) =
      -(2 * cψ * √(2 * π)) * ∫ θ in (0 : ℝ)..π,
        (∑ i, (∑ j, E (compensationSlot i j) θ * fa θ j) * tb i θ) * sin θ := by
  rw [sinForm_of_eq_const_mul (fun i θ ↦ tableTarget_zero E cψ fa i θ)
    (fun i θ ↦ tableTarget_zero_left E cψ tb i θ)]
  ring

/-- `sinForm_tableTarget_zero` (`Forcing/ZeroTable.lean`), the pairing of the targets of two
fields against zero tables, is the case `c = d = 2 cψ` of `sinForm_of_eq_const_mul`. -/
example : type_of% @sinForm_tableTarget_zero := fun E cψ fa fb ↦ by
  rw [sinForm_of_eq_const_mul (fun i θ ↦ tableTarget_zero E cψ fa i θ)
    (fun i θ ↦ tableTarget_zero E cψ fb i θ)]
  ring

/-! ### The node -/

/-- **The kernel at a node for a field with modes and a field with a table, by Cauchy-Schwarz.**
Let the inputs of the node satisfy `NodeInputs`, let the flag of the output be `1`, let the
moment row be within half a unit of the exact moments and the entry rows two-sided of the types
`isSin`. Let `a ≤ b` be two fields of the sector data. Let on `[0, π]` the entry rows be within
`εQ` of twice the exact entries `E`, the rows of the field `a` within `εψ` of `cψ` times the
exact field `fa` and its table rows within `εt` of zero, the rows of the field `b` within `εψ`
of zero and its table rows within `εt` of the exact table `tb`, which is at most `τ` in absolute
value. Let the field rows and the table rows of both fields be within `Dp` and `Dt` units of
their reflections. Then the value of the pair `(a, b)` is within
`rE + √6 ρ (√(K_aa + rE) + √(K_bb + rE)) + 6 ρ²` of
`-2 cψ √(2π) ∫₀^π ∑_i (∑_j E_ij f^a_j) t^b_i sin θ dθ`, with `K_aa`, `K_bb` the diagonal values
of the same output, `ρ = tableRowErr εQ εψ εt α γ τ` and
`rE = tableRoundErr ω ω (1 + 3 Dp γ + 642 Dt)`; and `K_aa + rE` is nonnegative. It is
`nodeOut_cs` with the zero table as the exact table of `a` and the zero field as the exact field
of `b`, so nothing is asked of the integers of the rows of `b` or of the table of `a` beyond the
two distances to zero. -/
theorem nodeOut_cs_cross {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
    {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
    {tab : ℕ → TableRows} {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {ac gc wc : ℕ}
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ))
    (htab : ∀ a i τ, (tab a).get i τ = zPack 128 601 (tcOf a i τ))
    (htfit : ∀ a i τ, ZFits 128 601 (tcOf a i τ))
    (htsupp : ∀ a i τ x, 601 ≤ x → tcOf a i τ x = 0)
    (hflag : slot 128 (D.nFields * (D.nFields + 1))
      (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) = 1)
    {α γ ω : ℝ} (hac : (ac : ℝ) ≤ α * 2 ^ 56) (hgc : (gc : ℝ) ≤ γ * 2 ^ 52)
    (hwc : (wc : ℝ) ≤ ω * 2 ^ 56) {a b : ℕ} (hab : a ≤ b) (hb : b < D.nFields)
    {E : Fin 6 → ℝ → ℝ} {fa : ℝ → Fin 3 → ℝ} {tb : Fin 3 → ℝ → ℝ}
    {cψ εQ εψ εt τ Dp Dt : ℝ}
    (hEc : ∀ s, Continuous (E s)) (hfac : ∀ I, Continuous fun θ ↦ fa θ I)
    (htbc : ∀ i, Continuous (tb i))
    (hE : ∀ s, ∀ θ ∈ Set.Icc 0 π, |entrySum isSin Qc s θ - 2 * E s θ| ≤ εQ)
    (hfa : ∀ I, ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel D row0 row1 cwOf A0Of A1Of a) I θ - cψ * fa θ I| ≤ εψ)
    (hfb : ∀ I, ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel D row0 row1 cwOf A0Of A1Of b) I θ| ≤ εψ)
    (hta : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig (tcOf a) i θ| ≤ εt)
    (htb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig (tcOf b) i θ - tb i θ| ≤ εt)
    (hτb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tb i θ| ≤ τ)
    (hpa : ∀ I, ∀ x < 199, |(psiModel D row0 row1 cwOf A0Of A1Of a I x : ℝ) -
      (if compIsSin I then -(psiModel D row0 row1 cwOf A0Of A1Of a I (198 - x) : ℝ)
        else (psiModel D row0 row1 cwOf A0Of A1Of a I (198 - x) : ℝ))| ≤ Dp)
    (hpb : ∀ I, ∀ x < 199, |(psiModel D row0 row1 cwOf A0Of A1Of b I x : ℝ) -
      (if compIsSin I then -(psiModel D row0 row1 cwOf A0Of A1Of b I (198 - x) : ℝ)
        else (psiModel D row0 row1 cwOf A0Of A1Of b I (198 - x) : ℝ))| ≤ Dp)
    (htca : ∀ i τ', ∀ x < 601, |(tcOf a i τ' x : ℝ) -
      (if τ' then -(tcOf a i τ' (600 - x) : ℝ) else (tcOf a i τ' (600 - x) : ℝ))| ≤ Dt)
    (htcb : ∀ i τ', ∀ x < 601, |(tcOf b i τ' x : ℝ) -
      (if τ' then -(tcOf b i τ' (600 - x) : ℝ) else (tcOf b i τ' (600 - x) : ℝ))| ≤ Dt) :
    |tabPairValue D.nFields (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) a b +
        2 * cψ * √(2 * π) * ∫ θ in (0 : ℝ)..π,
          (∑ i, (∑ j, E (compensationSlot i j) θ * fa θ j) * tb i θ) * sin θ| ≤
      tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * Dt) +
        √6 * (tableRowErr εQ εψ εt α γ τ *
            √(tabPairValue D.nFields (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) a a +
                tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * Dt)) +
          tableRowErr εQ εψ εt α γ τ *
            √(tabPairValue D.nFields (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) b b +
                tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * Dt))) +
        6 * tableRowErr εQ εψ εt α γ τ * tableRowErr εQ εψ εt α γ τ ∧
      0 ≤ tabPairValue D.nFields (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) a a +
        tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * Dt) := by
  -- `τ` bounds an absolute value, so it is not negative
  have h0 : (0 : ℝ) ∈ Set.Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (hτb 0 0 h0)
  have h := nodeOut_cs (fb := fun _ _ ↦ 0) (ta := fun _ _ ↦ 0) hin hμ hQ htab htfit htsupp
    hflag hac hgc hwc hab hb hEc hfac (fun _ ↦ continuous_const) (fun _ ↦ continuous_const)
    htbc hE hfa (fun I θ hθ ↦ by rw [mul_zero, sub_zero]; exact hfb I θ hθ)
    (fun i θ hθ ↦ by rw [sub_zero]; exact hta i θ hθ) htb
    (fun _ _ _ ↦ by rw [abs_zero]; exact hτ) hτb hpa hpb htca htcb
  -- the statement of `nodeOut_cs` has three `let`; `simp only` removes them, writes the pairing
  -- of the two targets as the integral and turns `K - -(c * I)` into `K + c * I`
  simp only [sinForm_tableTarget_cross, neg_mul, sub_neg_eq_add] at h
  exact h

end NavierStokes.Nonuniqueness.Exact.Forcing
