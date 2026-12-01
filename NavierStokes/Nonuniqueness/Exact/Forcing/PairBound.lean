/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.RowError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The value of a pair of the node kernel is small when its rows are small

## Motivation

The radial rule of the ball adds the values of a pair at the nodes with integer weights, and the
rounding of the weights costs `1280 T / 2 ^ 65` for a bound `T` of the values. Without a bound
of the rows a value is only known to be below `2 ^ 24`, which is far too much for the residuals
of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43), where the rows are differences of
two fields that nearly cancel. How small is a value when the cap of the node is small?

## The idea

At a node whose flag is `1` the six rows `w` of every field have a sum of absolute values of at
most the cap `wc`, so the field of the rows is at most `ω = wc / 2 ^ 56` at every angle, and the
pairing of two such fields against `sin θ` over `[0, π]` is at most `6 ω²` by Cauchy-Schwarz.
The value of the pair is within the rounding `tableRoundErr ω ω D` of that pairing.

## Main results

* `abs_pairValue_le_of_flag` (all kernels of the forcing rows, all tables, all caps): at a node
  whose flag is `1`, `|K_ab| ≤ 6 ω² + tableRoundErr ω ω (1 + 3 Dp γ + 642 Dt)`.

## Relations

`abs_pairValue_sub_sinForm_le` (`Forcing/RowError.lean`), `nodeOut_bounds`
(`Forcing/NodeSound.lean`), `sum_abs_rows_real`, level 8's `sum_abs_wTrig_le`
(`Ball/QGram/TableFieldError.lean`), `abs_sinForm_le`, `sinForm_self_le`
(`Ball/QGram/TableCS.lean`). The bound is the hypothesis on the values at the nodes of
`abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound` (`Forcing/BallPairRule.lean`), since
`slotValue out (2 * pairIdx n a b)` is `tabPairValue n out a b`.

## What stays open

Nothing in this statement.
-/

@[expose] public section

open Real Finset CAS.Numerics
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Forcing

variable {isSin : Fin 6 → Bool} {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
  {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
  {tab : ℕ → TableRows} {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {ac gc wc : ℕ}

/-- **The value of a pair from the cap of the rows.** At a node whose flag is `1`, under the
hypotheses of `abs_pairValue_sub_sinForm_le`, the value `R / 2 ^ 104 + (π / 2) P / 2 ^ 112` of
the pair `a ≤ b` is at most `6 ω² + tableRoundErr ω ω (1 + 3 Dp γ + 642 Dt)` in absolute value,
for every `ω` with `wc ≤ ω 2 ^ 56`: the rows of both fields have fields of at most `ω`. -/
theorem abs_pairValue_le_of_flag
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ))
    (htab : ∀ a i τ, (tab a).get i τ = zPack 128 601 (tcOf a i τ))
    (htfit : ∀ a i τ, ZFits 128 601 (tcOf a i τ))
    (htsupp : ∀ a i τ x, 601 ≤ x → tcOf a i τ x = 0)
    (hflag : slot 128 (D.nFields * (D.nFields + 1))
      (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) = 1)
    {γ ω Dp Dt : ℝ} (hgc : (gc : ℝ) ≤ γ * 2 ^ 52) (hwc : (wc : ℝ) ≤ ω * 2 ^ 56)
    {a b : ℕ} (hab : a ≤ b) (hb : b < D.nFields)
    (hpb : ∀ I, ∀ x < 199, |(psiModel D row0 row1 cwOf A0Of A1Of b I x : ℝ) -
      (if compIsSin I then -(psiModel D row0 row1 cwOf A0Of A1Of b I (198 - x) : ℝ)
        else (psiModel D row0 row1 cwOf A0Of A1Of b I (198 - x) : ℝ))| ≤ Dp)
    (htb : ∀ i τ, ∀ x < 601, |(tcOf b i τ x : ℝ) -
      (if τ then -(tcOf b i τ (600 - x) : ℝ) else (tcOf b i τ (600 - x) : ℝ))| ≤ Dt) :
    |tabPairValue D.nFields (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) a b| ≤
      6 * ω ^ 2 + tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * Dt) := by
  have ha : a < D.nFields := lt_of_le_of_lt hab hb
  have h := abs_pairValue_sub_sinForm_le hin hμ hQ htab htfit htsupp hflag hgc hwc hab hb
    hpb htb
  obtain ⟨-, -, -, -, hwZ⟩ := nodeOut_bounds hin htab htfit htsupp hflag
  have hW : ∀ c < D.nFields, ∀ i, ∀ θ ∈ Set.Icc 0 π,
      |wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of c) (tcOf c)) i θ| ≤ ω :=
    fun c hc i θ _ ↦
      (Finset.single_le_sum (f := fun j ↦
        |wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of c) (tcOf c)) j θ|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
        (sum_abs_wTrig_le (sum_abs_rows_real (hwZ c hc) hwc) θ)
  have hS : |sinForm (wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a)))
      (wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of b) (tcOf b)))| ≤
      6 * ω ^ 2 := by
    have ha2 := sinForm_self_le (fun i ↦ continuous_wTrig
      (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a)) i) (hW a ha)
    have hb2 := sinForm_self_le (fun i ↦ continuous_wTrig
      (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of b) (tcOf b)) i) (hW b hb)
    calc _ ≤ √(sinForm (wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a)
            (tcOf a))) (wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a)
            (tcOf a)))) *
          √(sinForm (wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of b)
            (tcOf b))) (wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of b)
            (tcOf b)))) :=
          abs_sinForm_le (fun i ↦ continuous_wTrig _ i) (fun i ↦ continuous_wTrig _ i)
      _ ≤ √(6 * ω ^ 2) * √(6 * ω ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt ha2) (Real.sqrt_le_sqrt hb2) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = 6 * ω ^ 2 := Real.mul_self_sqrt (by positivity)
  have htri := abs_sub_abs_le_abs_sub
    (tabPairValue D.nFields (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) a b)
    (sinForm (wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a)))
      (wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of b) (tcOf b))))
  linarith

end NavierStokes.Nonuniqueness.Exact.Forcing
