/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallClosing
public import Upstream.SymLean.Numerics.SignedSlotBias
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The residual of the solve from a total of the ball family and three tests of it

## Motivation

The residual of the solve of the trial of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
pp. 39 and 43) follows from the checks of the `2048` nodes of the ball family and three facts
about the values `V a b = panelGramValue solvePanelScale 64 30 solveBallOut a b` of pairs of
entries of the block of the solve (`BallClosing.lean`): two bounds of diagonal values and one
lower bound of a sum of `25` differences. The values are sums over all nodes, and the family
stores one natural number, its total, whose slots are these sums. Which tests of that number
give the three facts, and can they be stated before the number exists?

## The idea

Let `T` be any natural number whose signed slots `k < 930` are the weighted sums
`panelSlotSum solvePanelScale 64 solveBallOut k`; the module of the totals of the family proves
this for its literal. The value of a pair `(a, b)` is `R / 2 ^ 168 + (π / 2) S / 2 ^ 176` for
the slots `R`, `S` of `T` at the places `2 q` and `2 q + 1`, `q = pairIdx 30 a b`. The first
test says that `S` is `0` for the `75` pairs that are read: `(k, k)`, `(0, k)`, `(k, 25)` for
`k ≤ 25`. Then every value that is read is the rational number `R / 2 ^ 168`.

The second test compares the slots `R` of the `26` diagonal pairs with caps: this gives the
two bounds of diagonal values. The headline takes the caps `4096` for the entry `0` and `96`
for the entries `1` to `25`. The second is close to the largest value: the entry `25` is the
field `Q ψ̄_0`, and `⟨Q ψ̄_0, Q ψ̄_0⟩` is `95.3867` in the total of the Gram family of the odd
sector (`November.oddQTotalLit`, a rule with `40` panels); the other `24` values are at most
`37.92` there, and the value of the entry `0` is below `148.4`. The third test forms the
rational number
`∑_j c⁰_j (2^54 / oddK6Lam j) (R_{0 e_j} - R_{e_j 25}) / 2 ^ 168` and compares it with a
rational bound: its cast to the real numbers is the sum of the differences of the values.
The three tests are programs of `T` that the kernel evaluates, so for a literal each is one
`cega`, and nothing here needs the literal.

## Main results

All for one example, the block of the solve of the November data on the rule with `64` panels;
every natural number `T` whose slots are the weighted sums, all caps and all rational bounds.

* `solveTotalPiOk T`, `solveTotalDiagOk D₀ D₁ T`, `solveTotalSumOk c T` (definitions that the
  kernel evaluates), with `solveTotalPiSlotOk`, `solveTotalCapOk`, `solveTotalPairingSum`: the
  three tests of a total.
* `solveTotalPiOk_spec`: the slots that multiply `π / 2` of the pairs `(k, k)`, `(0, k)`,
  `(k, 25)`, `k ≤ 25`, vanish.
* `panelGramValue_solve_diag_le`: `V 0 0 ≤ D₀` and `V k k ≤ D₁` for `1 ≤ k ≤ 25`.
* `cast_solveTotalPairingSum`, `le_sum_centerC_of_solveTotalSumOk`: the rational sum is the
  sum of the differences of the values, and `c` is a lower bound of it.
* `integral_norm_sq_auxiliaryResidual_sub_smul_le_of_total`: the residual of the solve,
  `‖Z - η w̄‖² ≤ 46 / 10⁴` at `η = 23187 / 100000`, from the checks of the nodes, the slots of
  `T` and the three tests at the caps `4096`, `96` and the bound `148.3638 + 10⁻⁴`.

## Relations

`BallRule.panelGramValue_eq_totalSlot_div`, `panelSlotSum`, `panelGramValue`
(`Exact/BallRule/PanelRule.lean`); the two statements about a slot of any number,
`CAS.Numerics.signedSlot_eq_zero_iff` and `signedSlot_div_two_pow_le_of_slot_le`
(`Upstream/SymLean/Numerics/SignedSlotBias.lean`), of which
`signedSlot_eq_zero_of_solveTotalPiSlotOk` and `signedSlot_div_le_of_solveTotalCapOk` are the
uses for the two tests of a slot; `SolveBallNodeChecks`, `solvePanelScale`
(`BallNodeFacts.lean`), `solveBallOut` (`BallNodeCheck.lean`), `solveEntry`, `solveEntry_le`
(`BallBlockPairs.lean`); `OddMatrix.centerC` (`ExactCert/OddMatrix/AuxiliaryData.lean`),
`November.oddK6Lam` (`ExactCert/Capture/Odd/Vectors.lean`); `Ball.pairIdx` is level 8's;
`CAS.Numerics.natAll`, `natAll_spec`, `slot`, `slotBias`, `signedSlot` are SymLean's. The
headline applies `integral_norm_sq_auxiliaryResidual_sub_smul_le_of_ballTotals`
(`BallClosing.lean`). The module `BallTotals.lean` of the family proves the hypothesis on the
slots for its literal `solveBallTotal` (`solveBallTotalSlot`) and the checks of the nodes
(`solveBallNodeChecks_of_lt`). The rational sum is formed as `centerGramBound`
(`GramCheck.lean`) is, a sum over `Fin 25` of rational numbers.

## What stays open

No total is tested here: the three tests are hypotheses. They are kernel checks of the literal
`solveBallTotal` of the module `BallTotals.lean` of the family, and the module
`SolveResidual.lean` runs them.
-/

@[expose] public noncomputable section

open MeasureTheory Real Finset CAS.Numerics
open NavierStokes.Nonuniqueness.Ball (pairIdx)
open NavierStokes.Nonuniqueness.Exact.BallRule (panelSlotSum panelGramValue
  panelGramValue_eq_totalSlot_div)
open NavierStokes.Nonuniqueness.Exact.OddMatrix (centerC)
open NavierStokes.Nonuniqueness.Exact.November (auxiliaryResidual rawAuxiliary oddK6Lam)

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

/-! ### The slots that multiply `π / 2` -/

/-- The test that the slot of the pair `(a, b)` of the total `T` that multiplies `π / 2`
vanishes: the slot `2 q + 1`, `q = pairIdx 30 a b`, holds the bias of a slot of `256` bits. -/
def solveTotalPiSlotOk (T a b : ℕ) : Bool :=
  Nat.beq (slot 256 (2 * pairIdx 30 a b + 1) T) (slotBias 256)

/-- **The test of the slots that multiply `π / 2`**: for `k ≤ 25` these slots of the pairs
`(k, k)`, `(0, k)` and `(k, 25)` vanish in `T`. These are the `75` pairs whose values the
closing of the residual of the solve reads. -/
def solveTotalPiOk (T : ℕ) : Bool :=
  CAS.Numerics.natAll 26 fun k ↦
    solveTotalPiSlotOk T k k && solveTotalPiSlotOk T 0 k && solveTotalPiSlotOk T k 25

/-- A passed test of one slot gives that the signed slot is `0`: the slot holds the bias
(`CAS.Numerics.signedSlot_eq_zero_iff`). -/
theorem signedSlot_eq_zero_of_solveTotalPiSlotOk {T a b : ℕ}
    (h : solveTotalPiSlotOk T a b = true) :
    signedSlot 256 (2 * pairIdx 30 a b + 1) T = 0 := by
  unfold solveTotalPiSlotOk at h
  exact signedSlot_eq_zero_iff.mpr (Nat.eq_of_beq_eq_true h)

/-- **The parts of a passed test of the slots that multiply `π / 2`**: for every total `T` and
`k ≤ 25`, these slots of the pairs `(k, k)`, `(0, k)` and `(k, 25)` are `0`. -/
theorem solveTotalPiOk_spec {T : ℕ} (h : solveTotalPiOk T = true) {k : ℕ} (hk : k ≤ 25) :
    signedSlot 256 (2 * pairIdx 30 k k + 1) T = 0 ∧
      signedSlot 256 (2 * pairIdx 30 0 k + 1) T = 0 ∧
      signedSlot 256 (2 * pairIdx 30 k 25 + 1) T = 0 := by
  unfold solveTotalPiOk at h
  have h3 := CAS.Numerics.natAll_spec h (j := k) (by omega)
  obtain ⟨h12, hc⟩ := Bool.and_eq_true_iff.mp h3
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h12
  exact ⟨signedSlot_eq_zero_of_solveTotalPiSlotOk ha,
    signedSlot_eq_zero_of_solveTotalPiSlotOk hb, signedSlot_eq_zero_of_solveTotalPiSlotOk hc⟩

/-! ### The diagonal values -/

/-- The test that the signed slot `q` of the total `T` is at most `D · 2 ^ 168`: the slot is at
most the bias plus that number. -/
def solveTotalCapOk (T q D : ℕ) : Bool :=
  Nat.ble (slot 256 q T) (Nat.add (slotBias 256) (Nat.mul D (Nat.pow 2 168)))

/-- **The test of the diagonal values**: the rational slot of the pair `(0, 0)` of `T` is at
most `D₀ · 2 ^ 168`, and that of the pair `(k, k)` is at most `D₁ · 2 ^ 168` for
`1 ≤ k ≤ 25`. -/
def solveTotalDiagOk (D₀ D₁ T : ℕ) : Bool :=
  solveTotalCapOk T (2 * pairIdx 30 0 0) D₀ &&
    CAS.Numerics.natAll 26 fun k ↦ Nat.beq k 0 || solveTotalCapOk T (2 * pairIdx 30 k k) D₁

/-- A passed test of a cap bounds the signed slot over `2 ^ 168` by the cap, for every total,
slot and cap: the slot is at most the bias plus `D · 2 ^ 168`
(`CAS.Numerics.signedSlot_div_two_pow_le_of_slot_le`). -/
theorem signedSlot_div_le_of_solveTotalCapOk {T q D : ℕ} (h : solveTotalCapOk T q D = true) :
    (signedSlot 256 q T : ℝ) / 2 ^ 168 ≤ D := by
  unfold solveTotalCapOk at h
  have h1 : slot 256 q T ≤ slotBias 256 + D * 2 ^ 168 := Nat.le_of_ble_eq_true h
  exact signedSlot_div_two_pow_le_of_slot_le h1

/-- **The diagonal values of the block of the solve from a total.** Let the signed slots
`k < 930` of `T` be the weighted sums of the pair slots over the nodes, and let `T` pass the
test of the slots that multiply `π / 2` and the test of the diagonal values with the caps
`D₀`, `D₁`. Then the value of the pair `(0, 0)` is at most `D₀`, and the value of the pair
`(k, k)` is at most `D₁` for `1 ≤ k ≤ 25`. -/
theorem panelGramValue_solve_diag_le {T D₀ D₁ : ℕ}
    (hslot : ∀ k < 930, signedSlot 256 k T = panelSlotSum solvePanelScale 64 solveBallOut k)
    (hpi : solveTotalPiOk T = true) (hdiag : solveTotalDiagOk D₀ D₁ T = true) :
    panelGramValue solvePanelScale 64 30 solveBallOut 0 0 ≤ D₀ ∧
      ∀ k : ℕ, 0 < k → k ≤ 25 →
        panelGramValue solvePanelScale 64 30 solveBallOut k k ≤ D₁ := by
  unfold solveTotalDiagOk at hdiag
  obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp hdiag
  refine ⟨?_, fun k hk0 hk ↦ ?_⟩
  · rw [panelGramValue_eq_totalSlot_div (m := 30) (n := 930) (by norm_num) hslot le_rfl
      (by norm_num) (solveTotalPiOk_spec hpi (k := 0) (by norm_num)).1]
    exact signedSlot_div_le_of_solveTotalCapOk h0
  · have hc := CAS.Numerics.natAll_spec h1 (j := k) (by omega)
    rcases Bool.or_eq_true_iff.mp hc with hz | hcap
    · have hk00 := Nat.eq_of_beq_eq_true hz
      omega
    · rw [panelGramValue_eq_totalSlot_div (m := 30) (n := 930) (by norm_num) hslot le_rfl
        (by omega) (solveTotalPiOk_spec hpi hk).1]
      exact signedSlot_div_le_of_solveTotalCapOk hcap

/-! ### The pairing sum -/

/-- **The rational pairing sum read from a total `T`**:
`∑_j c⁰_j (2^54 / oddK6Lam j) (R_{0 e_j} - R_{e_j 25}) / 2 ^ 168`, with the stored centres
`c⁰_j`, the stored numerators `oddK6Lam j` of the eigenvalues on the grid `2^-54`, the entry
`e_j = solveEntry j`, and `R_{a b}` the signed slot `2 pairIdx 30 a b` of `T`. -/
def solveTotalPairingSum (T : ℕ) : ℚ :=
  ∑ j : Fin 25, centerC j * (2 ^ 54 / (oddK6Lam j : ℚ) *
    (((signedSlot 256 (2 * pairIdx 30 0 (solveEntry j)) T : ℚ) -
      (signedSlot 256 (2 * pairIdx 30 (solveEntry j) 25) T : ℚ)) / 2 ^ 168))

/-- **The test of the pairing sum**: the rational pairing sum read from `T` is at least `c`. -/
def solveTotalSumOk (c : ℚ) (T : ℕ) : Bool := decide (c ≤ solveTotalPairingSum T)

/-- **The rational pairing sum is the sum of the differences of the values.** Let the signed
slots `k < 930` of `T` be the weighted sums of the pair slots over the nodes, and let `T` pass
the test of the slots that multiply `π / 2`. Then the cast of `solveTotalPairingSum T` to the
real numbers is `∑_j c⁰_j (2^54 / oddK6Lam j) (V 0 e_j - V e_j 25)` for the values `V` of the
pairs of the block of the solve. -/
theorem cast_solveTotalPairingSum {T : ℕ}
    (hslot : ∀ k < 930, signedSlot 256 k T = panelSlotSum solvePanelScale 64 solveBallOut k)
    (hpi : solveTotalPiOk T = true) :
    ((solveTotalPairingSum T : ℚ) : ℝ) = ∑ j, ((centerC j : ℚ) : ℝ) *
      (2 ^ 54 / (oddK6Lam j : ℝ) *
        (panelGramValue solvePanelScale 64 30 solveBallOut 0 (solveEntry j) -
          panelGramValue solvePanelScale 64 30 solveBallOut (solveEntry j) 25)) := by
  have h0 : ∀ j : Fin 25, panelGramValue solvePanelScale 64 30 solveBallOut 0 (solveEntry j) =
      (signedSlot 256 (2 * pairIdx 30 0 (solveEntry j)) T : ℝ) / 2 ^ 168 := fun j ↦
    panelGramValue_eq_totalSlot_div (m := 30) (n := 930) (by norm_num) hslot (Nat.zero_le _)
      ((solveEntry_le j).trans_lt (by norm_num)) (solveTotalPiOk_spec hpi (solveEntry_le j)).2.1
  have h1 : ∀ j : Fin 25, panelGramValue solvePanelScale 64 30 solveBallOut (solveEntry j) 25 =
      (signedSlot 256 (2 * pairIdx 30 (solveEntry j) 25) T : ℝ) / 2 ^ 168 := fun j ↦
    panelGramValue_eq_totalSlot_div (m := 30) (n := 930) (by norm_num) hslot (solveEntry_le j)
      (by norm_num) (solveTotalPiOk_spec hpi (solveEntry_le j)).2.2
  unfold solveTotalPairingSum
  push_cast
  refine sum_congr rfl fun j _ ↦ ?_
  rw [h0 j, h1 j]
  ring

/-- **A passed test of the pairing sum bounds the sum of the differences of the values from
below.** Under the hypotheses of `cast_solveTotalPairingSum`, if `T` passes the test of the
pairing sum with the rational number `c`, then
`c ≤ ∑_j c⁰_j (2^54 / oddK6Lam j) (V 0 e_j - V e_j 25)`. -/
theorem le_sum_centerC_of_solveTotalSumOk {T : ℕ} {c : ℚ}
    (hslot : ∀ k < 930, signedSlot 256 k T = panelSlotSum solvePanelScale 64 solveBallOut k)
    (hpi : solveTotalPiOk T = true) (hsum : solveTotalSumOk c T = true) :
    ((c : ℚ) : ℝ) ≤ ∑ j, ((centerC j : ℚ) : ℝ) *
      (2 ^ 54 / (oddK6Lam j : ℝ) *
        (panelGramValue solvePanelScale 64 30 solveBallOut 0 (solveEntry j) -
          panelGramValue solvePanelScale 64 30 solveBallOut (solveEntry j) 25)) := by
  unfold solveTotalSumOk at hsum
  have h : ((c : ℚ) : ℝ) ≤ ((solveTotalPairingSum T : ℚ) : ℝ) :=
    Rat.cast_le.mpr (of_decide_eq_true hsum)
  rw [cast_solveTotalPairingSum hslot hpi] at h
  exact h

/-! ### The residual of the solve -/

/-- **The residual of the solve of the trial from a total of the ball family.** Let every node
of the rule with `64` panels have its checks, let `T` be a natural number whose signed slots
`k < 930` are the weighted sums `panelSlotSum solvePanelScale 64 solveBallOut k` of the pair
slots over the `2048` nodes, and let `T` pass three tests: the slots that multiply `π / 2`
vanish for the `75` pairs that are read, the diagonal values are at most `4096` for the entry
`0` and `96` for the entries `1` to `25`, and the rational pairing sum is at least
`148.3638 + 10⁻⁴`. Then `‖Z - η w̄‖² ≤ 46 / 10⁴` at `η = 23187 / 100000`: the field
`solveResidual` of `OddMatrix.AuxiliaryEnclosures`. The three tests give the three hypotheses
of `integral_norm_sq_auxiliaryResidual_sub_smul_le_of_ballTotals` about the values of the
pairs. For the literal of the family each test is one kernel check. -/
theorem integral_norm_sq_auxiliaryResidual_sub_smul_le_of_total {T : ℕ}
    (hnodes : ∀ p < 64, ∀ i < 32, ∃ out, SolveBallNodeChecks p i out)
    (hslot : ∀ k < 930, signedSlot 256 k T = panelSlotSum solvePanelScale 64 solveBallOut k)
    (hpi : solveTotalPiOk T = true) (hdiag : solveTotalDiagOk 4096 96 T = true)
    (hsum : solveTotalSumOk (1483638 / 10 ^ 4 + 1 / 10 ^ 4) T = true) :
    ∫ x, ‖auxiliaryResidual (fun j ↦ ((centerC j : ℚ) : ℝ)) x -
      (23187 / 100000 : ℝ) • rawAuxiliary.cartesianVelocity x‖ ^ 2 ≤ 46 / 10 ^ 4 := by
  obtain ⟨hV₀, hV₁⟩ := panelGramValue_solve_diag_le hslot hpi hdiag
  have hP := le_sum_centerC_of_solveTotalSumOk hslot hpi hsum
  have hc : ((1483638 / 10 ^ 4 + 1 / 10 ^ 4 : ℚ) : ℝ) = 1483638 / 10 ^ 4 + 1 / 10 ^ 4 := by
    norm_num
  exact integral_norm_sq_auxiliaryResidual_sub_smul_le_of_ballTotals hnodes
    (hV₀.trans (by norm_num)) (fun k hk0 hk ↦ (hV₁ k hk0 hk).trans (by norm_num))
    ((le_of_eq hc.symm).trans hP)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
