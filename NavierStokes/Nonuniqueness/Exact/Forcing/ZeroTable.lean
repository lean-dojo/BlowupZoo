/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.RowError
public import NavierStokes.Nonuniqueness.Ball.QGram.CrossChain

/-!
# The Gram matrix of the fields `Q ψ_a` at a node: the kernel with zero tables

## Motivation

With zero tables the kernel of the forcing rows pairs the fields `Q ψ_a` themselves. How far is
the value of its two slots for a pair of fields from the angular integral of `⟨Q ψ_a, Q ψ_b⟩` at
the node, in the form that a radial rule sums?

## The idea

Against a zero table the target of a field is `2 cψ` times row `i` of the exact matrix applied to
the exact field. So the pairing of two targets against `sin θ` is `4 cψ²` times
`∫₀^π ∑_i (∑_j E_ij f^a_j) (∑_k E_ik f^b_k) sin θ dθ`, which is the angular factor of the radial
integrand of `⟨Q u, Q v⟩` on the ball. A zero table has error `0`, size `0` and is equal to its
reflection. So the statement is the Cauchy-Schwarz form of the kernel with `εt = 0`, `τ = 0` and
`Dt = 0`: the error is the rounding of the pairings plus the pointwise error of the rows times
the square roots of the two diagonal values of the same output.

## Main results

* `tableTarget_zero`, `sinForm_tableTarget_zero` (scope: all entries, fields and constants): the
  target against the zero table, and the pairing of two such targets.
* `nodeOut_cs_zeroTable` (scope: all type assignments `isSin`, all sector data with
  `NodeInputs`, all caps): at a node with flag `1` the value of the pair `a ≤ b` of the output
  with zero tables is within `rE + √6 ρ (√(K_aa + rE) + √(K_bb + rE)) + 6 ρ²` of
  `4 cψ² ∫₀^π ∑_i (∑_j E_ij f^a_j) (∑_k E_ik f^b_k) sin θ dθ`, with
  `ρ = tableRowErr εQ εψ 0 α γ 0` and `rE = tableRoundErr ω ω (1 + 3 Dp γ)`, and `K_aa + rE` is
  nonnegative.

## Relations

Uses `nodeOut_cs` (`Forcing/RowError.lean`) and level 8's `zeroTable`
(`NavierStokes/Nonuniqueness/Ball/QGram/CrossKernel.lean`), `zeroTable_get`
(`CrossNodeSound.lean`), `tableTrig_zero` (`CrossChain.lean`), `sinForm` (`TableCS.lean`). The
integral has the form of the angular factor of level 8's `gramRadialFunction`
(`GramIntegrand.lean`) and of the target of its `evenNode_sub_le` (`NodeChain.lean`), with the
entries `E` in the place of the entries of the March `Q`. `Forcing/EvenQNode.lean` applies the
theorem to the November data. The bound of the same value by the coefficient sums of the rows,
without square roots, is `abs_pairValue_sub_le` with zero tables; it is not stated here.

## What stays open

The premises on the entry rows and on the field rows, as in `Forcing/RowError.lean`.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Forcing

variable {isSin : Fin 6 → Bool}

/-- Against the zero table the target of a field is `2 cψ ∑_j E_ij f_j`. -/
theorem tableTarget_zero (E : Fin 6 → ℝ → ℝ) (cψ : ℝ) (f : ℝ → Fin 3 → ℝ) (i : Fin 3) (θ : ℝ) :
    tableTarget E cψ f (fun _ _ ↦ 0) i θ = 2 * cψ * ∑ j, E (compensationSlot i j) θ * f θ j := by
  simp only [tableTarget, mul_zero, sub_zero]

/-- **The pairing of two targets against zero tables.** The pairing against `sin θ` of the
targets of two fields against zero tables is `4 cψ²` times
`∫₀^π ∑_i (∑_j E_ij f^a_j) (∑_k E_ik f^b_k) sin θ dθ`, the angular factor of the radial integrand
of `⟨Q u, Q v⟩` on the ball. -/
theorem sinForm_tableTarget_zero (E : Fin 6 → ℝ → ℝ) (cψ : ℝ) (fa fb : ℝ → Fin 3 → ℝ) :
    sinForm (tableTarget E cψ fa fun _ _ ↦ 0) (tableTarget E cψ fb fun _ _ ↦ 0) =
      4 * cψ ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∑ i, (∑ j, E (compensationSlot i j) θ * fa θ j) *
          (∑ k, E (compensationSlot i k) θ * fb θ k)) * sin θ := by
  unfold sinForm
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [tableTarget_zero, Fin.sum_univ_three]
  ring

/-- **The kernel with zero tables at a node, by Cauchy-Schwarz.** Let the inputs of the node
satisfy `NodeInputs`, let the flag of the output with zero tables be `1`, let the moment row be
within half a unit of the exact moments and the entry rows two-sided of the types `isSin`. Let on
`[0, π]` the entry rows be within `εQ` of twice the exact entries `E` and the rows of the fields
`a ≤ b` within `εψ` of `cψ` times the exact fields `fa`, `fb`, and let the field rows of both
fields be within `Dp` units of their reflections. Then the value of the pair is within
`rE + √6 ρ (√(K_aa + rE) + √(K_bb + rE)) + 6 ρ²` of
`4 cψ² ∫₀^π ∑_i (∑_j E_ij f^a_j) (∑_k E_ik f^b_k) sin θ dθ`, with `K_aa`, `K_bb` the diagonal
values of the same output, `ρ = tableRowErr εQ εψ 0 α γ 0` and
`rE = tableRoundErr ω ω (1 + 3 Dp γ)`; and `K_aa + rE` is nonnegative. -/
theorem nodeOut_cs_zeroTable {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
    {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ} {ac gc wc : ℕ}
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ))
    (hflag : slot 128 (D.nFields * (D.nFields + 1))
      (forcingNodeOut isSin D q μ row0 row1 (fun _ ↦ zeroTable) ac gc wc) = 1)
    {α γ ω : ℝ} (hac : (ac : ℝ) ≤ α * 2 ^ 56) (hgc : (gc : ℝ) ≤ γ * 2 ^ 52)
    (hwc : (wc : ℝ) ≤ ω * 2 ^ 56) {a b : ℕ} (hab : a ≤ b) (hb : b < D.nFields)
    {E : Fin 6 → ℝ → ℝ} {fa fb : ℝ → Fin 3 → ℝ} {cψ εQ εψ Dp : ℝ}
    (hEc : ∀ s, Continuous (E s)) (hfac : ∀ I, Continuous fun θ ↦ fa θ I)
    (hfbc : ∀ I, Continuous fun θ ↦ fb θ I)
    (hE : ∀ s, ∀ θ ∈ Set.Icc 0 π, |entrySum isSin Qc s θ - 2 * E s θ| ≤ εQ)
    (hfa : ∀ I, ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel D row0 row1 cwOf A0Of A1Of a) I θ - cψ * fa θ I| ≤ εψ)
    (hfb : ∀ I, ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel D row0 row1 cwOf A0Of A1Of b) I θ - cψ * fb θ I| ≤ εψ)
    (hpa : ∀ I, ∀ x < 199, |(psiModel D row0 row1 cwOf A0Of A1Of a I x : ℝ) -
      (if compIsSin I then -(psiModel D row0 row1 cwOf A0Of A1Of a I (198 - x) : ℝ)
        else (psiModel D row0 row1 cwOf A0Of A1Of a I (198 - x) : ℝ))| ≤ Dp)
    (hpb : ∀ I, ∀ x < 199, |(psiModel D row0 row1 cwOf A0Of A1Of b I x : ℝ) -
      (if compIsSin I then -(psiModel D row0 row1 cwOf A0Of A1Of b I (198 - x) : ℝ)
        else (psiModel D row0 row1 cwOf A0Of A1Of b I (198 - x) : ℝ))| ≤ Dp) :
    |tabPairValue D.nFields
          (forcingNodeOut isSin D q μ row0 row1 (fun _ ↦ zeroTable) ac gc wc) a b -
        4 * cψ ^ 2 * ∫ θ in (0 : ℝ)..π,
          (∑ i, (∑ j, E (compensationSlot i j) θ * fa θ j) *
            (∑ k, E (compensationSlot i k) θ * fb θ k)) * sin θ| ≤
      tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * 0) +
        √6 * (tableRowErr εQ εψ 0 α γ 0 *
            √(tabPairValue D.nFields
              (forcingNodeOut isSin D q μ row0 row1 (fun _ ↦ zeroTable) ac gc wc) a a +
                tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * 0)) +
          tableRowErr εQ εψ 0 α γ 0 *
            √(tabPairValue D.nFields
              (forcingNodeOut isSin D q μ row0 row1 (fun _ ↦ zeroTable) ac gc wc) b b +
                tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * 0))) +
        6 * tableRowErr εQ εψ 0 α γ 0 * tableRowErr εQ εψ 0 α γ 0 ∧
      0 ≤ tabPairValue D.nFields
          (forcingNodeOut isSin D q μ row0 row1 (fun _ ↦ zeroTable) ac gc wc) a a +
        tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * 0) := by
  have h := nodeOut_cs (tab := fun _ ↦ zeroTable) (tcOf := fun _ _ _ _ ↦ 0)
    (ta := fun _ _ ↦ 0) (tb := fun _ _ ↦ 0) (εt := 0) (τ := 0) (Dt := 0) hin hμ hQ
    (fun _ i τ ↦ zeroTable_get i τ)
    (fun _ _ _ ↦ zFits_of_abs_le (g := 0) (by norm_num) fun _ _ ↦ by simp)
    (fun _ _ _ _ _ ↦ rfl) hflag hac hgc hwc hab hb hEc hfac hfbc
    (fun _ ↦ continuous_const) (fun _ ↦ continuous_const) hE hfa hfb
    (fun _ _ _ ↦ by simp [tableTrig_zero]) (fun _ _ _ ↦ by simp [tableTrig_zero])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) hpa hpb (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp)
  rw [← sinForm_tableTarget_zero]
  exact h

end NavierStokes.Nonuniqueness.Exact.Forcing
