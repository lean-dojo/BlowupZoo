/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddBall.NodeSound
public import NavierStokes.Nonuniqueness.Exact.Forcing.BallPairRule
import Mathlib.Tactic.Ring

/-!
# The value of a pair of the kernel for a list of fields is small when its rows are small

## Motivation

The radial rule of the ball adds the values of a pair at the nodes with integer weights, and the
rounding of the weights costs `1280 T / 2 ^ 65` for a bound `T` of the values at the nodes
(`Forcing.abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound`). The raw residual columns of
the odd family of Hou, Wang and Yang (arXiv:2509.25116v3, (4.78), p. 43) are small, so their
rows `w` have a small cap. How small is a value of `wideNodeOut` when the cap of the node is
small?

## The idea

At a node whose flag is `1` the six rows `w` of every entry of the list have a sum of absolute
values of at most the cap `wc`, so each component of the field of the rows is at most
`ω = wc / 2 ^ 56` at every angle. The value of a pair is within the rounding
`tableRoundErr ω ω D` of the pairing of the two fields against `sin θ` over `[0, π]`
(`abs_widePairValue_sub_sinForm_le`), and a number within `rE` of the pairing of two triples of
functions bounded by `ω` is at most `6 ω² + rE` (`Forcing.abs_le_of_abs_sub_sinForm_le`).

## Main results

* `abs_wTrig_le_of_sum` (scope: all rows `w`): a component of the field of six rows with
  `∑ |w| ≤ ω 2 ^ 56` is at most `ω` at every angle.
* `abs_widePairValue_le_of_flag` (scope: all type assignments `isSin`, all sector data with
  `NodeInputs`, all lists of fields of the sector, all tables of `799` slots, all caps): at a
  node whose flag is `1`, `|K_ab| ≤ 6 ω² + tableRoundErr ω ω (1 + 3 Dp γ + 642 Dt)`.

## Relations

`abs_widePairValue_sub_sinForm_le` (`OddBall/NodeSound.lean`), `wideNodeOut_bounds`
(`OddBall/NodeModel.lean`), `Forcing.abs_le_of_abs_sub_sinForm_le`
(`Exact/Forcing/BallPairRule.lean`), `Forcing.sum_abs_rows_real` (`Exact/Forcing/RowError.lean`),
level 8's `sum_abs_wTrig_le` (`Ball/QGram/TableFieldError.lean`) and `continuous_wTrig`
(`TableRounding.lean`). The statement is `Forcing.abs_pairValue_le_of_flag`
(`Exact/Forcing/PairBound.lean`) for the kernel `wideNodeOut`. The bound is the hypothesis on
the values at the nodes of `Forcing.abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound`,
since `slotValue out (2 * pairIdx n a b)` is `tabPairValue n out a b`.

## What stays open

Nothing in this statement. `abs_wTrig_le_of_sum` is about level 8's `wTrig` and belongs next to
`sum_abs_wTrig_le`; its step also stands inside the proof of `Forcing.abs_pairValue_le_of_flag`,
which does not use `Forcing.abs_le_of_abs_sub_sinForm_le`.
-/

@[expose] public section

open Real Finset CAS.Numerics
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-- A component of the field of six rows `w` with `∑ |w| ≤ ω 2 ^ 56` is at most `ω` in absolute
value at every angle. Level 8's `sum_abs_wTrig_le` bounds the sum of the three components. -/
theorem abs_wTrig_le_of_sum {w : Fin 3 → Bool → ℕ → ℤ} {ω : ℝ}
    (h : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(w i τ x : ℝ)| ≤ ω * 2 ^ 56) (i : Fin 3)
    (θ : ℝ) : |wTrig w i θ| ≤ ω :=
  (Finset.single_le_sum (f := fun j ↦ |wTrig w j θ|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i)).trans (sum_abs_wTrig_le h θ)

variable {isSin : Fin 6 → Bool} {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
  {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
  {fs : List (ℕ × TableRows)} {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {ac gc wc : ℕ}

/-- **The value of a pair from the cap of the rows.** At a node whose flag is `1`, under the
hypotheses of `abs_widePairValue_sub_sinForm_le`, the value `R / 2 ^ 104 + (π / 2) P / 2 ^ 112`
of the pair `a ≤ b` of the list is at most `6 ω² + tableRoundErr ω ω (1 + 3 Dp γ + 642 Dt)` in
absolute value, for every `ω` with `wc ≤ ω 2 ^ 56`: the rows of both entries have fields of at
most `ω`. -/
theorem abs_widePairValue_le_of_flag
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ))
    (hfs : ∀ f ∈ fs, f.1 < D.nFields)
    (htab : ∀ k (hk : k < fs.length) i τ, (fs[k]'hk).2.get i τ = zPack 128 799 (tcOf k i τ))
    (htfit : ∀ k i τ, ZFits 128 799 (tcOf k i τ))
    (htsupp : ∀ k i τ x, 799 ≤ x → tcOf k i τ x = 0)
    (hflag : slot 128 (fs.length * (fs.length + 1))
      (wideNodeOut isSin D q μ row0 row1 fs ac gc wc) = 1)
    {γ ω Dp Dt : ℝ} (hgc : (gc : ℝ) ≤ γ * 2 ^ 52) (hwc : (wc : ℝ) ≤ ω * 2 ^ 56)
    {a b : ℕ} (hab : a ≤ b) (hb : b < fs.length)
    (hpb : ∀ I, ∀ x < 199, |(psiModel D row0 row1 cwOf A0Of A1Of (fs[b]'hb).1 I x : ℝ) -
      (if compIsSin I then -(psiModel D row0 row1 cwOf A0Of A1Of (fs[b]'hb).1 I (198 - x) : ℝ)
        else (psiModel D row0 row1 cwOf A0Of A1Of (fs[b]'hb).1 I (198 - x) : ℝ))| ≤ Dp)
    (htb : ∀ i τ, ∀ x < 799, |(tcOf b i τ x : ℝ) -
      (if τ then -(tcOf b i τ (798 - x) : ℝ) else (tcOf b i τ (798 - x) : ℝ))| ≤ Dt) :
    |tabPairValue fs.length (wideNodeOut isSin D q μ row0 row1 fs ac gc wc) a b| ≤
      6 * ω ^ 2 + tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * Dt) := by
  have h := abs_widePairValue_sub_sinForm_le hin hμ hQ hfs htab htfit htsupp hflag hgc hwc
    (hab.trans_lt hb) hb hab hpb htb
  obtain ⟨-, -, -, -, hwZ⟩ := wideNodeOut_bounds hin hfs htab htfit htsupp hflag
  have hW : ∀ k (hk : k < fs.length), ∀ i, ∀ θ ∈ Set.Icc 0 π,
      |wTrig (wideCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of (fs[k]'hk).1) (tcOf k))
        i θ| ≤ ω := fun k hk i θ _ ↦
    abs_wTrig_le_of_sum (sum_abs_rows_real (hwZ k hk) hwc) i θ
  have hK := abs_le_of_abs_sub_sinForm_le (continuous_wTrig _) (continuous_wTrig _)
    (hW a (hab.trans_lt hb)) (hW b hb) h
  calc _ ≤ 6 * ω * ω + tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * Dt) := hK
    _ = 6 * ω ^ 2 + tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * Dt) := by ring

end NavierStokes.Nonuniqueness.Exact.OddBall
