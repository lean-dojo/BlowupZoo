/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.NodeSound
public import NavierStokes.Nonuniqueness.Ball.QGram.TableNodeCS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The kernel of the forcing rows at a node against the exact fields and tables

## Motivation

When the flag of `forcingNodeOut isSin …` is `1`, two slots of the output hold integers that stand
for the pairing of two fields `Q ψ_a - t_a` and `Q ψ_b - t_b` against `sin θ` at the node. How far
is the number they stand for from the integral of the exact fields, when the rows of the kernel
are only close to the exact entries of `Q`, to the exact fields `ψ` and to the exact tables `t`?

## The idea

The rows of the kernel are trigonometric sums in `θ`. For entry rows that are two-sided of their
types (symmetric for cosines, antisymmetric for sines) the cosine sum of the cosine part plus the
sine sum of the sine part of a component is the product `∑_I P_iI ψ_I` itself
(`trigSum_forcingReal_add`), whatever the types are. From there the argument is level 8's, with
the types as the argument `isSin`:

* the rounded row `w` is within `799 / 2 ^ 56 + |T_i| / 2 ^ 60` of `∑_I P_iI ψ_I - √(2π) T_i`
  (`abs_wTrig_sub_forcingSum_le`), and so within `tableRowErr` of the exact
  `X_i = 2 cψ ∑_j E_ij f_j - √(2π) t_i` when the entry, field and table rows are within `εQ`, `εψ`,
  `εt` of `2 E`, `cψ f`, `t` (`abs_wTrig_sub_target_le`);
* the rows `w` are within `1 + 3 Dp γ + 642 Dt` units of their reflections
  (`abs_rowCoeff_reflect_le`), which is what the rounding bound of the pairing needs;
* the value `R / 2 ^ 104 + (π / 2) P / 2 ^ 112` of the two slots is within `tableNodeErr` of
  `∫₀^π ∑_i X^a_i X^b_i sin θ dθ` (`abs_pair_sub_le_of_reflect`).

The last section joins this with the soundness of the program (`nodeOut_pair`, `nodeOut_bounds`):
the hypotheses on the sizes of the rows become consequences of the flag.

## Main results

All for every type assignment `isSin`, two-sided entry rows of these types, every sector data `D`
with `NodeInputs`, every moment row
within half a unit of the exact moments, all tables and all caps (scope: all).

* `twoSided_entryReal`: a two-sided integer row stays two-sided on the grid `2 ^ (-52)`.
* `entrySum_mul_fieldTrig`, `trigSum_forcingReal_add`: the product rule of an entry sum and a
  field sum, and the parts of the rows of a field.
* `abs_rowCoeff_sub_le`, `abs_wTrig_sub_forcingSum_le`, `abs_wTrig_sub_target_le`: the rows `w`
  against the field and the table.
* `abs_rowCoeff_reflect_le`: the reflections of the rows `w`.
* `abs_pair_sub_le`, `abs_pair_sub_le_of_reflect`: the pairing of the coefficient model against
  the integral of the targets.
* `sum_abs_rows_real`, `sum_abs_field_real`, `sum_abs_entry_real`: integer caps of sums of
  absolute values as real bounds.
* `abs_pairValue_sub_sinForm_le`, `abs_wTrig_sub_target_le_of_flag`: at a node with flag `1`, the
  value of a pair against the pairing of the rows of the kernel, and the rows of a field against
  their target.
* `abs_pairValue_sub_le`: at a node with flag `1`, the value `tabPairValue` of the pair `a ≤ b` is
  within `tableNodeErr εQ εψ εt α α γ τa τb ω ω (1 + 3 Dp γ + 642 Dt)` of
  `∫₀^π ∑_i X^a_i X^b_i sin θ dθ`.
* `nodeOut_cs`: the same value within `rE + √6 ρ (√(K_aa + rE) + √(K_bb + rE)) + 6 ρ²` of the
  integral, with the diagonal values `K_cc` of the same output.
* The `example`s at the end: every theorem of level 8 that is proved again here is the theorem
  here at `isSin = entryIsSin`, with level 8's moment row for the two pairing theorems, or follows
  from the general lemma in one line (`isTwoSided_entryReal`, `sum_abs_wCoeff_real`,
  `psi_l1_real`, `entry_l1_real`; these four `example`s have the type of level 8's theorem,
  `type_of% @a`, so Lean reads the statement from level 8).

## Relations

Uses, as they are, level 8's `trigSum` calculus (`TrigVectors.lean`, `NodeIntegral.lean`),
`abs_sum_mul_sub_sum_le` (`NodeFieldError.lean`), everything of `TableRounding.lean`
(`wReal`, `wTrig`, `tableRoundErr`, `abs_tablePair_sub_integral_le`), the statements of
`TableFieldError.lean` that do not mention the types (`trigConv_fieldReal_entryReal`,
`tableTrig`, `trigSum_tableShift`, `abs_sqrtTwoPiFixed_sub_le`, `abs_trigConv_le`,
`abs_antiPart_fieldReal_le'`, `sum_abs_entryReal_le`, `reflect_sum_sub`,
`abs_tableShift_reflect_le`, `sum_abs_wTrig_le`, `abs_integral_sum_mul_sub_le_of_sup`,
`tableTarget`, `tableRowErr`, `tableNodeErr`), `sum_abs_uCoeff`, `sum_abs_fieldTrig_le`
(`NodeChain.lean`), `sinForm` (`TableCS.lean`), `tabPairValue`, `abs_sub_sinForm_le_of_approx`
(`TableNodeCS.lean`), all in `NavierStokes/Nonuniqueness/Ball/QGram/`. The values of the pairs
are summed over the nodes by level 8's `TableRule.lean`, which takes any outputs; for the
November family `Forcing/GramTableRule.lean` does it with level 8's `tab_value_sub_le` and
`tab_errSum_le`. Used by `nodeOut_cs_zeroTable` (`Forcing/ZeroTable.lean`) and by the two
`example`s of `Forcing/MarchInstance.lean`.

## What stays open

The hypotheses on the rows are not discharged here: that the entry rows are two-sided and within
`εQ` of twice the exact entries, that the field rows are within `εψ` of the exact fields and
within `Dp` units of their reflections, and the same for the tables. For level 8's data they are
`isTwoSided_qHat`, `abs_trigSum_qHat_sub_le`, `abs_trigSum_evenPsi_sub_le`, `psiModel_reflect_le`.
For the data of November 2026 they are `November.entryRowsAt_compensation`
(`ExactCert/Forcing/EntryRows.lean`), `November.abs_fieldTrig_evenPsi_sub_le` with its odd twin
(`Forcing/NovemberFieldRows.lean`) and `psiModel_reflect_le` again; `November.evenQ_node_cs`
(`Forcing/EvenQNode.lean`) uses them. Level 8 keeps its own copies of the statements proved
again here, so that the released proof stays as published.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Forcing

variable {isSin : Fin 6 → Bool}

/-! ### The rows on the line -/

/-- The doubled entry row `s` (`601` slots on the grid `2 ^ (-52)`) as a trigonometric sum of the
type `isSin s`. -/
def entrySum (isSin : Fin 6 → Bool) (Qc : Fin 6 → ℕ → ℤ) (s : Fin 6) (θ : ℝ) : ℝ :=
  trigSum 300 (entryReal Qc s) (isSin s) θ

/-- Row `i` of the doubled entry rows applied to the frame components of a field at a node:
`∑_I P_iI ψ_I`. -/
def forcingSum (isSin : Fin 6 → Bool) (Qc : Fin 6 → ℕ → ℤ) (p : Fin 3 → ℕ → ℤ) (i : Fin 3)
    (θ : ℝ) : ℝ :=
  ∑ I : Fin 3, entrySum isSin Qc (compensationSlot i I) θ * fieldTrig p I θ

/-- The part of type `τ` of component `i` of `∑_I P_iI ψ_I` (`799` slots, grid `2 ^ (-108)`) on
the line. -/
def forcingReal (isSin : Fin 6 → Bool) (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ) (i : Fin 3)
    (τ : Bool) (x : ℕ) : ℝ :=
  (forcingCoeff isSin Qc pc i τ x : ℝ) / 2 ^ 108

/-- A two-sided integer row of type `b` (symmetric for a cosine row, antisymmetric for a sine
row) stays two-sided after the division by `2 ^ 52`. -/
theorem twoSided_entryReal {Qc : Fin 6 → ℕ → ℤ} {s : Fin 6} {b : Bool}
    (h : IsTwoSided 300 b fun x ↦ (Qc s x : ℝ)) : IsTwoSided 300 b (entryReal Qc s) := by
  intro q hq
  have h' := h q hq
  dsimp only at h'
  unfold entryReal
  rw [h']
  split_ifs <;> ring

/-! ### The parts of the rows of a field -/

/-- The product of an entry row and a field row as a sum of `799` slots, with the convolution of
the entry row with the field row. Its type is the exclusive or of the two types, and the sign is
`-1` for two sines. -/
theorem entrySum_mul_fieldTrig {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ)) (pc : Fin 3 → ℕ → ℤ)
    (s : Fin 6) (I : Fin 3) (θ : ℝ) :
    entrySum isSin Qc s θ * fieldTrig pc I θ = trigSum 399 (fun x ↦
      ((zSign (isSin s) (compIsSin I) * zConv 601 199 (Qc s) (pc I) x : ℤ) : ℝ) / 2 ^ 108)
        (isSin s != compIsSin I) θ := by
  rw [mul_comm]
  unfold fieldTrig entrySum
  rw [trigSum_mul_trigSum (twoSided_entryReal (hQ s)), const_mul_trigSum,
    show (99 + 300 : ℕ) = 399 from rfl, bne_comm]
  refine trigSum_congr (fun x _ ↦ ?_) _ θ
  rw [trigConv_fieldReal_entryReal, trigSign_comm_zSign]
  push_cast
  ring

/-- **The parts of the rows of a field.** For two-sided entry rows of the types `isSin`, the
cosine sum of the cosine part of component `i` of `∑_I P_iI ψ_I` plus the sine sum of its sine
part is row `i` of the entry rows applied to the frame components of the field. -/
theorem trigSum_forcingReal_add {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ)) (pc : Fin 3 → ℕ → ℤ)
    (i : Fin 3) (θ : ℝ) :
    trigSum 399 (forcingReal isSin Qc pc i false) false θ +
        trigSum 399 (forcingReal isSin Qc pc i true) true θ =
      forcingSum isSin Qc pc i θ := by
  have h : ∀ I : Fin 3, entrySum isSin Qc (compensationSlot i I) θ * fieldTrig pc I θ =
      ∑ τ : Bool, trigSum 399 (fun x ↦ if (isSin (compensationSlot i I) != compIsSin I) = τ
        then ((zSign (isSin (compensationSlot i I)) (compIsSin I) *
          zConv 601 199 (Qc (compensationSlot i I)) (pc I) x : ℤ) : ℝ) / 2 ^ 108 else 0) τ θ :=
    fun I ↦ by rw [entrySum_mul_fieldTrig hQ, trigSum_eq_sum_bool]
  have hq : ∀ τ : Bool, ∑ I : Fin 3, trigSum 399 (fun x ↦
      if (isSin (compensationSlot i I) != compIsSin I) = τ
        then ((zSign (isSin (compensationSlot i I)) (compIsSin I) *
          zConv 601 199 (Qc (compensationSlot i I)) (pc I) x : ℤ) : ℝ) / 2 ^ 108 else 0) τ θ =
      trigSum 399 (forcingReal isSin Qc pc i τ) τ θ := fun τ ↦ by
    rw [← trigSum_sum]
    congr 1
    funext x
    unfold forcingReal forcingCoeff
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun I _ ↦ ?_
    split_ifs
    · rfl
    · rw [zero_div]
  unfold forcingSum
  rw [sum_congr rfl fun I _ ↦ h I, sum_comm, sum_congr rfl fun τ _ ↦ hq τ, Fintype.sum_bool,
    add_comm]

/-! ### The rows `w` -/

/-- Rounding the rows `w` from `2 ^ (-108)` to `2 ^ (-56)` moves a slot by at most
`2 ^ (-57)`. -/
theorem abs_rowCoeff_sub_le (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ)
    (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (τ : Bool) {x : ℕ} (hx : x < 799) :
    |wReal (rowCoeff isSin Qc pc tc) i τ x - (forcingReal isSin Qc pc i τ x -
      (sqrtTwoPiFixed : ℝ) / 2 ^ 60 * ((tableShift tc i τ x : ℝ) / 2 ^ 48))| ≤ 1 / 2 ^ 57 := by
  have h := abs_zShift_scaled_sub_le 52 56 108 57 (by norm_num) rfl rfl
    (forcingCoeff isSin Qc pc i τ x - sqrtTwoPiFixed * tableShift tc i τ x)
  have e : forcingReal isSin Qc pc i τ x -
      (sqrtTwoPiFixed : ℝ) / 2 ^ 60 * ((tableShift tc i τ x : ℝ) / 2 ^ 48) =
      ((forcingCoeff isSin Qc pc i τ x - sqrtTwoPiFixed * tableShift tc i τ x : ℤ) : ℝ) /
        2 ^ 108 := by
    unfold forcingReal
    push_cast
    ring
  rw [e]
  unfold wReal rowCoeff
  rw [ite_eq_left hx]
  exact h

/-- **The rows `w` against the field and the table.** Component `i` of the field of the rows
`w` is within `799 / 2 ^ 56 + |T_i| / 2 ^ 60` of `∑_I P_iI ψ_I - √(2π) T_i`, `T` the table. -/
theorem abs_wTrig_sub_forcingSum_le {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ)) (pc : Fin 3 → ℕ → ℤ)
    (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (θ : ℝ) :
    |wTrig (rowCoeff isSin Qc pc tc) i θ -
        (forcingSum isSin Qc pc i θ - √(2 * π) * tableTrig tc i θ)| ≤
      799 / 2 ^ 56 + |tableTrig tc i θ| / 2 ^ 60 := by
  set d : Bool → ℕ → ℝ := fun τ x ↦ wReal (rowCoeff isSin Qc pc tc) i τ x -
    (forcingReal isSin Qc pc i τ x -
      (sqrtTwoPiFixed : ℝ) / 2 ^ 60 * ((tableShift tc i τ x : ℝ) / 2 ^ 48)) with hd
  have hw : ∀ τ, trigSum 399 (wReal (rowCoeff isSin Qc pc tc) i τ) τ θ =
      trigSum 399 (d τ) τ θ +
        (trigSum 399 (forcingReal isSin Qc pc i τ) τ θ - (sqrtTwoPiFixed : ℝ) / 2 ^ 60 *
          trigSum 300 (fun q ↦ (tc i τ q : ℝ) / 2 ^ 48) τ θ) := fun τ ↦ by
    rw [hd, trigSum_sub_sub_mul, trigSum_tableShift]
    ring
  have hdτ : ∀ τ, |trigSum 399 (d τ) τ θ| ≤ 799 / 2 ^ 57 := fun τ ↦ by
    refine (abs_trigSum_le_sum_abs _ _ _ _).trans ?_
    calc _ ≤ ∑ _x ∈ range (2 * 399 + 1), (1 / 2 ^ 57 : ℝ) := sum_le_sum fun x hx ↦
          abs_rowCoeff_sub_le (isSin := isSin) Qc pc tc i τ (by simpa using hx)
      _ = 799 / 2 ^ 57 := by
          rw [sum_const, card_range, nsmul_eq_mul]
          norm_num
  have hT := mul_le_mul_of_nonneg_right abs_sqrtTwoPiFixed_sub_le (abs_nonneg (tableTrig tc i θ))
  rw [← abs_mul] at hT
  have e : wTrig (rowCoeff isSin Qc pc tc) i θ -
        (forcingSum isSin Qc pc i θ - √(2 * π) * tableTrig tc i θ) =
      trigSum 399 (d false) false θ + trigSum 399 (d true) true θ -
        ((sqrtTwoPiFixed : ℝ) / 2 ^ 60 - √(2 * π)) * tableTrig tc i θ := by
    rw [← trigSum_forcingReal_add hQ, wTrig, hw, hw, tableTrig]
    ring
  rw [e]
  have h0 := hdτ false
  have h1 := hdτ true
  rw [abs_le] at h0 h1 hT ⊢
  constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2, hT.1, hT.2]

/-! ### The reflections of the rows `w` -/

/-- The convolution of a two-sided entry row with a field row within `Dp` units of its
reflection is within `Dp γ / 2 ^ 56` of its reflection. -/
theorem abs_trigConv_entry_reflect_le {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ)) {pc : Fin 3 → ℕ → ℤ}
    {γ Dp : ℝ} (hγ : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52)
    (hp : ∀ I, ∀ q < 199, |(pc I q : ℝ) -
      (if compIsSin I then -(pc I (198 - q) : ℝ) else (pc I (198 - q) : ℝ))| ≤ Dp)
    (I : Fin 3) (s : Fin 6) {x : ℕ} (hx : x < 799) :
    |trigConv 99 300 (fieldReal pc I) (entryReal Qc s) x -
      (if compIsSin I != isSin s then -trigConv 99 300 (fieldReal pc I) (entryReal Qc s)
        (798 - x) else trigConv 99 300 (fieldReal pc I) (entryReal Qc s) (798 - x))| ≤
      Dp * γ / 2 ^ 56 := by
  set a := antiPart 99 (compIsSin I) (fieldReal pc I) with ha_def
  have hsplit := trigConv_add_left 99 300 (u₁ := symPart 99 (compIsSin I) (fieldReal pc I))
    (u₂ := a) (entryReal Qc s) fun j ↦ (symPart_add_antiPart 99 (compIsSin I) _ j).symm
  have hsym := isTwoSided_trigConv (isTwoSided_symPart 99 (compIsSin I) (fieldReal pc I))
    (twoSided_entryReal (hQ s)) x (by omega)
  rw [show 2 * (99 + 300) - x = 798 - x by omega] at hsym
  have ha : ∀ y, |trigConv 99 300 a (entryReal Qc s) y| ≤ Dp / 2 ^ 57 * γ := fun y ↦
    (abs_trigConv_le 99 300 (entryReal Qc s) (fun j hj ↦ abs_antiPart_fieldReal_le' hp I
      (by omega)) y).trans (mul_le_mul_of_nonneg_left (sum_abs_entryReal_le hγ s)
        ((abs_nonneg _).trans (abs_antiPart_fieldReal_le' hp I (q := 0) (by norm_num))))
  rw [hsplit x, hsplit (798 - x), hsym]
  set C := trigConv 99 300 (symPart 99 (compIsSin I) (fieldReal pc I)) (entryReal Qc s) x
  set A := trigConv 99 300 a (entryReal Qc s) x
  set B := trigConv 99 300 a (entryReal Qc s) (798 - x)
  have h1 : |A| ≤ Dp / 2 ^ 57 * γ := ha x
  have h2 : |B| ≤ Dp / 2 ^ 57 * γ := ha (798 - x)
  have e : Dp * γ / 2 ^ 56 = Dp / 2 ^ 57 * γ + Dp / 2 ^ 57 * γ := by ring
  rw [e]
  split_ifs
  · rw [show C + A - -(-C + B) = A + B by ring]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · rw [show C + A - (C + B) = A - B by ring]
    exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- The part of type `τ` of component `i` of `∑_I P_iI ψ_I` is the sum of the signed
convolutions of a field row with an entry row whose product has type `τ`. -/
theorem forcingReal_eq_sum (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ) (i : Fin 3) (τ : Bool)
    (y : ℕ) :
    forcingReal isSin Qc pc i τ y = ∑ I : Fin 3,
      if (isSin (compensationSlot i I) != compIsSin I) = τ then
        (zSign (isSin (compensationSlot i I)) (compIsSin I) : ℝ) *
          trigConv 99 300 (fieldReal pc I) (entryReal Qc (compensationSlot i I)) y
      else 0 := by
  unfold forcingReal forcingCoeff
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun I _ ↦ ?_
  split_ifs
  · rw [trigConv_fieldReal_entryReal]
    ring
  · rw [zero_div]

/-- The parts of `∑_I P_iI ψ_I` are within `3 Dp γ / 2 ^ 56` of their reflections, for two-sided
entry rows with `∑_x |P_s(x)| ≤ γ 2 ^ 52` and field rows within `Dp` units of theirs. -/
theorem abs_forcingReal_reflect_le {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ)) {pc : Fin 3 → ℕ → ℤ}
    {γ Dp : ℝ} (hγ : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52)
    (hp : ∀ I, ∀ q < 199, |(pc I q : ℝ) -
      (if compIsSin I then -(pc I (198 - q) : ℝ) else (pc I (198 - q) : ℝ))| ≤ Dp)
    (i : Fin 3) (τ : Bool) {x : ℕ} (hx : x < 799) :
    |forcingReal isSin Qc pc i τ x -
      (if τ then -forcingReal isSin Qc pc i τ (798 - x)
        else forcingReal isSin Qc pc i τ (798 - x))| ≤ 3 * (Dp * γ / 2 ^ 56) := by
  rw [forcingReal_eq_sum, forcingReal_eq_sum, reflect_sum_sub]
  have hD : 0 ≤ Dp * γ / 2 ^ 56 := (abs_nonneg _).trans
    (abs_trigConv_entry_reflect_le hQ hγ hp 0 0 (x := 0) (by norm_num))
  calc _ ≤ ∑ _I : Fin 3, Dp * γ / 2 ^ 56 := (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun I _ ↦ ?_)
    _ = 3 * (Dp * γ / 2 ^ 56) := by simp
  by_cases h : (isSin (compensationSlot i I) != compIsSin I) = τ
  · rw [ite_eq_left h, ite_eq_left h]
    have hT : (compIsSin I != isSin (compensationSlot i I)) = τ := by rw [bne_comm]; exact h
    have hc := abs_trigConv_entry_reflect_le hQ hγ hp I (compensationSlot i I) hx
    rw [hT] at hc
    have hz := abs_zSign (isSin (compensationSlot i I)) (compIsSin I)
    have hz' : |(zSign (isSin (compensationSlot i I)) (compIsSin I) : ℝ)| = 1 := by
      rw [← Int.cast_abs, hz, Int.cast_one]
    have e : ∀ (z c c' : ℝ), z * c - (if τ then -(z * c') else z * c') =
        z * (c - if τ then -c' else c') := fun z c c' ↦ by split_ifs <;> ring
    rw [e, abs_mul, hz', one_mul]
    exact hc
  · rw [ite_eq_right h, ite_eq_right h]
    simp only [neg_zero, ite_self, sub_zero, abs_zero]
    exact hD

/-- **The reflections of the rows `w`.** For two-sided entry rows with `∑ |P_s| ≤ γ 2 ^ 52`,
field rows within `Dp` units of their reflections and table rows within `Dt` units of theirs,
the rows `w` are within `1 + 3 Dp γ + 642 Dt` units of their reflections. -/
theorem abs_rowCoeff_reflect_le {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ)) {pc : Fin 3 → ℕ → ℤ}
    {tc : Fin 3 → Bool → ℕ → ℤ} {γ Dp Dt : ℝ}
    (hγ : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52)
    (hp : ∀ I, ∀ q < 199, |(pc I q : ℝ) -
      (if compIsSin I then -(pc I (198 - q) : ℝ) else (pc I (198 - q) : ℝ))| ≤ Dp)
    (ht : ∀ i τ, ∀ q < 601, |(tc i τ q : ℝ) -
      (if τ then -(tc i τ (600 - q) : ℝ) else (tc i τ (600 - q) : ℝ))| ≤ Dt)
    (i : Fin 3) (τ : Bool) {x : ℕ} (hx : x < 799) :
    |(rowCoeff isSin Qc pc tc i τ x : ℝ) -
      (if τ then -(rowCoeff isSin Qc pc tc i τ (798 - x) : ℝ)
        else (rowCoeff isSin Qc pc tc i τ (798 - x) : ℝ))| ≤ 1 + 3 * Dp * γ + 642 * Dt := by
  have hD : 0 ≤ Dt := (abs_nonneg _).trans (ht 0 false 0 (by norm_num))
  have hq := abs_forcingReal_reflect_le hQ hγ hp i τ hx
  have hs := abs_tableShift_reflect_le ht i τ hx
  have h1 := abs_rowCoeff_sub_le (isSin := isSin) Qc pc tc i τ hx
  have h2 := abs_rowCoeff_sub_le (isSin := isSin) Qc pc tc i τ (by omega : 798 - x < 799)
  have hS : (0 : ℝ) ≤ (sqrtTwoPiFixed : ℝ) / 2 ^ 60 := by unfold sqrtTwoPiFixed; norm_num
  have hs' := mul_le_mul_of_nonneg_left hs hS
  rw [← abs_of_nonneg hS, ← abs_mul, abs_of_nonneg hS] at hs'
  have hSD : (sqrtTwoPiFixed : ℝ) / 2 ^ 60 * Dt / 2 ^ 48 ≤ 642 / 2 ^ 56 * Dt := by
    have := mul_le_mul_of_nonneg_right sqrtTwoPiFixed_div_le hD
    calc _ = (sqrtTwoPiFixed : ℝ) / 2 ^ 60 / 2 ^ 48 * Dt := by ring
      _ ≤ _ := this
  have key : |wReal (rowCoeff isSin Qc pc tc) i τ x -
      (if τ then -wReal (rowCoeff isSin Qc pc tc) i τ (798 - x)
        else wReal (rowCoeff isSin Qc pc tc) i τ (798 - x))| ≤
      (1 + 3 * Dp * γ + 642 * Dt) / 2 ^ 56 := by
    unfold forcingReal at hq h1 h2
    cases τ
    · simp only [Bool.false_eq_true, ↓reduceIte] at hq hs' ⊢
      rw [abs_le] at hq hs' h1 h2 ⊢
      constructor <;> nlinarith [hq.1, hq.2, hs'.1, hs'.2, h1.1, h1.2, h2.1, h2.2, hSD]
    · simp only [↓reduceIte] at hq hs' ⊢
      rw [abs_le] at hq hs' h1 h2 ⊢
      constructor <;> nlinarith [hq.1, hq.2, hs'.1, hs'.2, h1.1, h1.2, h2.1, h2.2, hSD]
  have e : (rowCoeff isSin Qc pc tc i τ x : ℝ) -
      (if τ then -(rowCoeff isSin Qc pc tc i τ (798 - x) : ℝ)
        else (rowCoeff isSin Qc pc tc i τ (798 - x) : ℝ)) =
      2 ^ 56 * (wReal (rowCoeff isSin Qc pc tc) i τ x -
        (if τ then -wReal (rowCoeff isSin Qc pc tc) i τ (798 - x)
          else wReal (rowCoeff isSin Qc pc tc) i τ (798 - x))) := by
    unfold wReal
    split_ifs <;> field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 56)]
  calc _ ≤ 2 ^ 56 * ((1 + 3 * Dp * γ + 642 * Dt) / 2 ^ 56) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp

/-! ### The pairing of the coefficient model -/

/-- **The rows `w` against the exact field and table.** If at the angle `θ` the entry rows are
within `εQ` of twice the exact entries `E`, the field rows within `εψ` of `cψ` times the exact
field `f`, the table rows within `εt` of the exact table `t`, and `α` bounds `∑_I |ψ_I|`, `γ`
bounds `|P_s|`, `τ` bounds `|t_i|`, then component `i` of the field of the rows `w` is within
`tableRowErr εQ εψ εt α γ τ` of `X_i = 2 cψ ∑_j E_ij f_j - √(2π) t_i`. -/
theorem abs_wTrig_sub_target_le {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ)) {pc : Fin 3 → ℕ → ℤ}
    {tc : Fin 3 → Bool → ℕ → ℤ} {E : Fin 6 → ℝ → ℝ} {f : ℝ → Fin 3 → ℝ}
    {t : Fin 3 → ℝ → ℝ} {cψ εQ εψ εt α γ τ : ℝ} {θ : ℝ}
    (hE : ∀ s, |entrySum isSin Qc s θ - 2 * E s θ| ≤ εQ)
    (hf : ∀ I, |fieldTrig pc I θ - cψ * f θ I| ≤ εψ)
    (hα : ∑ I, |fieldTrig pc I θ| ≤ α) (hγ : ∀ s, |entrySum isSin Qc s θ| ≤ γ)
    (ht : ∀ i, |tableTrig tc i θ - t i θ| ≤ εt) (hτ : ∀ i, |t i θ| ≤ τ) (i : Fin 3) :
    |wTrig (rowCoeff isSin Qc pc tc) i θ - tableTarget E cψ f t i θ| ≤
      tableRowErr εQ εψ εt α γ τ := by
  have h1 := abs_wTrig_sub_forcingSum_le hQ pc tc i θ
  have hT : |tableTrig tc i θ| ≤ τ + εt := by
    have := abs_sub_abs_le_abs_sub (tableTrig tc i θ) (t i θ)
    linarith [ht i, hτ i]
  have h1' : |tableTrig tc i θ| / 2 ^ 60 ≤ (τ + εt) / 2 ^ 60 :=
    div_le_div_of_nonneg_right hT (by positivity)
  have h2 := abs_sum_mul_sub_sum_le (P := fun I ↦ entrySum isSin Qc (compensationSlot i I) θ)
    (E := fun I ↦ E (compensationSlot i I) θ) (X := fun I ↦ fieldTrig pc I θ)
    (f := fun I ↦ f θ I) (fun I ↦ hE _) hf hα (fun I ↦ hγ _)
  have e2 : ∑ I : Fin 3, 2 * E (compensationSlot i I) θ * (cψ * f θ I) =
      2 * cψ * ∑ j, E (compensationSlot i j) θ * f θ j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [e2] at h2
  have h3 : |√(2 * π) * tableTrig tc i θ - √(2 * π) * t i θ| ≤ √(2 * π) * εt := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (ht i) (Real.sqrt_nonneg _)
  have e : wTrig (rowCoeff isSin Qc pc tc) i θ - tableTarget E cψ f t i θ =
      (wTrig (rowCoeff isSin Qc pc tc) i θ -
          (forcingSum isSin Qc pc i θ - √(2 * π) * tableTrig tc i θ)) +
        (∑ I, entrySum isSin Qc (compensationSlot i I) θ * fieldTrig pc I θ -
          2 * cψ * ∑ j, E (compensationSlot i j) θ * f θ j) -
        (√(2 * π) * tableTrig tc i θ - √(2 * π) * t i θ) := by
    unfold tableTarget forcingSum
    ring
  rw [e]
  unfold tableRowErr
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The row `w` vanishes at its first excluded slot `799`. This is the boundary term of the
difference rows against the sine moments. -/
theorem rowCoeff_799 (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ) (tc : Fin 3 → Bool → ℕ → ℤ)
    (i : Fin 3) (τ : Bool) : rowCoeff isSin Qc pc tc i τ 799 = 0 := by
  unfold rowCoeff
  rw [ite_eq_right (by norm_num)]

/-- **The pairing of two fields against the exact fields and tables.** For a moment row within
half a unit of `2 ^ 48` times the cosine moments, two-sided entry rows of the types `isSin`
within `εQ` of twice the exact entries `E`, field rows within `εψ` of `cψ` times the exact
fields, table rows within `εt` of the exact tables `t`, with `∑_I |ψ^a_I| ≤ α`,
`∑_I |ψ^b_I| ≤ β`, `|P_s| ≤ γ` and `|t^a| ≤ τa`, `|t^b| ≤ τb` on `[0, π]`, sums
`∑ |w^a| ≤ ωa 2 ^ 56`, `∑ |w^b| ≤ ωb 2 ^ 56`, and rows `w^b` within `Dw` units of their
reflections, the value `R / 2 ^ 104 + (π / 2) P / 2 ^ 112` of the coefficient model is within
`tableNodeErr εQ εψ εt α β γ τa τb ωa ωb Dw` of `∫₀^π ∑_i X^a_i X^b_i sin θ dθ`,
`X_i = 2 cψ ∑_j E_ij f_j - √(2π) t_i`. -/
theorem abs_pair_sub_le {μc : ℕ → ℤ}
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    {Qc : Fin 6 → ℕ → ℤ} {pa pb : Fin 3 → ℕ → ℤ}
    {tca tcb : Fin 3 → Bool → ℕ → ℤ} {E : Fin 6 → ℝ → ℝ} {fa fb : ℝ → Fin 3 → ℝ}
    {ta tb : Fin 3 → ℝ → ℝ} {cψ εQ εψ εt α β γ τa τb ωa ωb Dw : ℝ}
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ))
    (hEc : ∀ s, Continuous (E s)) (hfac : ∀ I, Continuous fun θ ↦ fa θ I)
    (hfbc : ∀ I, Continuous fun θ ↦ fb θ I) (htac : ∀ i, Continuous (ta i))
    (htbc : ∀ i, Continuous (tb i))
    (hE : ∀ s, ∀ θ ∈ Set.Icc 0 π, |entrySum isSin Qc s θ - 2 * E s θ| ≤ εQ)
    (hfa : ∀ I, ∀ θ ∈ Set.Icc 0 π, |fieldTrig pa I θ - cψ * fa θ I| ≤ εψ)
    (hfb : ∀ I, ∀ θ ∈ Set.Icc 0 π, |fieldTrig pb I θ - cψ * fb θ I| ≤ εψ)
    (hα : ∀ θ ∈ Set.Icc 0 π, ∑ I, |fieldTrig pa I θ| ≤ α)
    (hβ : ∀ θ ∈ Set.Icc 0 π, ∑ I, |fieldTrig pb I θ| ≤ β)
    (hγ : ∀ s, ∀ θ ∈ Set.Icc 0 π, |entrySum isSin Qc s θ| ≤ γ)
    (hta : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig tca i θ - ta i θ| ≤ εt)
    (htb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig tcb i θ - tb i θ| ≤ εt)
    (hτa : ∀ i, ∀ θ ∈ Set.Icc 0 π, |ta i θ| ≤ τa) (hτb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tb i θ| ≤ τb)
    (hωa : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(rowCoeff isSin Qc pa tca i τ x : ℝ)| ≤
      ωa * 2 ^ 56)
    (hωb : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(rowCoeff isSin Qc pb tcb i τ x : ℝ)| ≤
      ωb * 2 ^ 56)
    (hDw : ∀ i τ, ∀ x < 799, |(rowCoeff isSin Qc pb tcb i τ x : ℝ) -
      (if τ then -(rowCoeff isSin Qc pb tcb i τ (798 - x) : ℝ)
        else (rowCoeff isSin Qc pb tcb i τ (798 - x) : ℝ))| ≤ Dw) :
    |(tablePairRat (rowCoeff isSin Qc pa tca) (rowCoeff isSin Qc pb tcb) μc : ℝ) / 2 ^ 104 +
        π / 2 * (tablePairPi (rowCoeff isSin Qc pa tca) (rowCoeff isSin Qc pb tcb) : ℝ) /
          2 ^ 112 -
      ∫ θ in (0 : ℝ)..π, (∑ i, tableTarget E cψ fa ta i θ * tableTarget E cψ fb tb i θ) *
        sin θ| ≤ tableNodeErr εQ εψ εt α β γ τa τb ωa ωb Dw := by
  have hround := abs_tablePair_sub_integral_le hμ
    (rowCoeff_799 (isSin := isSin) Qc pb tcb) hωa hωb hDw
  have hint := abs_integral_sum_mul_sub_le_of_sup
    (continuous_wTrig (rowCoeff isSin Qc pa tca))
    (continuous_wTrig (rowCoeff isSin Qc pb tcb)) (continuous_tableTarget hEc hfac htac cψ)
    (continuous_tableTarget hEc hfbc htbc cψ)
    (fun i θ hθ ↦ abs_wTrig_sub_target_le hQ (fun s ↦ hE s θ hθ) (fun I ↦ hfa I θ hθ)
      (hα θ hθ) (fun s ↦ hγ s θ hθ) (fun i ↦ hta i θ hθ) (fun i ↦ hτa i θ hθ) i)
    (fun i θ hθ ↦ abs_wTrig_sub_target_le hQ (fun s ↦ hE s θ hθ) (fun I ↦ hfb I θ hθ)
      (hβ θ hθ) (fun s ↦ hγ s θ hθ) (fun i ↦ htb i θ hθ) (fun i ↦ hτb i θ hθ) i)
    (fun θ _ ↦ sum_abs_wTrig_le hωa θ) (fun θ _ ↦ sum_abs_wTrig_le hωb θ)
  unfold tableNodeErr
  calc _ ≤ _ := abs_sub_le _ (∫ θ in (0 : ℝ)..π,
        (∑ i, wTrig (rowCoeff isSin Qc pa tca) i θ * wTrig (rowCoeff isSin Qc pb tcb) i θ) *
          sin θ) _
    _ ≤ _ := add_le_add hround hint

/-- A bound `γ 2 ^ 52` of the sums of absolute values of the entry rows bounds every entry sum
by `γ` at every angle. -/
theorem abs_entrySum_le_of_sum {Qc : Fin 6 → ℕ → ℤ} {γ : ℝ}
    (hγ : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52) (s : Fin 6) (θ : ℝ) :
    |entrySum isSin Qc s θ| ≤ γ :=
  (abs_trigSum_le_sum_abs _ _ _ _).trans (sum_abs_entryReal_le hγ s)

/-- **The pairing of two fields, from the reflections of the rows.** As `abs_pair_sub_le`, with
`∑_x |P_s(x)| ≤ γ 2 ^ 52` for the entry rows, the field rows of the second field within `Dp`
units of their reflections and its table rows within `Dt` units of theirs, so that the rows
`w^b` are within `1 + 3 Dp γ + 642 Dt` units of their reflections. -/
theorem abs_pair_sub_le_of_reflect {μc : ℕ → ℤ}
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    {Qc : Fin 6 → ℕ → ℤ} {pa pb : Fin 3 → ℕ → ℤ}
    {tca tcb : Fin 3 → Bool → ℕ → ℤ} {E : Fin 6 → ℝ → ℝ} {fa fb : ℝ → Fin 3 → ℝ}
    {ta tb : Fin 3 → ℝ → ℝ} {cψ εQ εψ εt α β γ τa τb ωa ωb Dp Dt : ℝ}
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ))
    (hEc : ∀ s, Continuous (E s)) (hfac : ∀ I, Continuous fun θ ↦ fa θ I)
    (hfbc : ∀ I, Continuous fun θ ↦ fb θ I) (htac : ∀ i, Continuous (ta i))
    (htbc : ∀ i, Continuous (tb i))
    (hE : ∀ s, ∀ θ ∈ Set.Icc 0 π, |entrySum isSin Qc s θ - 2 * E s θ| ≤ εQ)
    (hfa : ∀ I, ∀ θ ∈ Set.Icc 0 π, |fieldTrig pa I θ - cψ * fa θ I| ≤ εψ)
    (hfb : ∀ I, ∀ θ ∈ Set.Icc 0 π, |fieldTrig pb I θ - cψ * fb θ I| ≤ εψ)
    (hα : ∀ θ ∈ Set.Icc 0 π, ∑ I, |fieldTrig pa I θ| ≤ α)
    (hβ : ∀ θ ∈ Set.Icc 0 π, ∑ I, |fieldTrig pb I θ| ≤ β)
    (hγ : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52)
    (hta : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig tca i θ - ta i θ| ≤ εt)
    (htb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig tcb i θ - tb i θ| ≤ εt)
    (hτa : ∀ i, ∀ θ ∈ Set.Icc 0 π, |ta i θ| ≤ τa) (hτb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tb i θ| ≤ τb)
    (hωa : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(rowCoeff isSin Qc pa tca i τ x : ℝ)| ≤
      ωa * 2 ^ 56)
    (hωb : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(rowCoeff isSin Qc pb tcb i τ x : ℝ)| ≤
      ωb * 2 ^ 56)
    (hpb : ∀ I, ∀ q < 199, |(pb I q : ℝ) -
      (if compIsSin I then -(pb I (198 - q) : ℝ) else (pb I (198 - q) : ℝ))| ≤ Dp)
    (htcb : ∀ i τ, ∀ q < 601, |(tcb i τ q : ℝ) -
      (if τ then -(tcb i τ (600 - q) : ℝ) else (tcb i τ (600 - q) : ℝ))| ≤ Dt) :
    |(tablePairRat (rowCoeff isSin Qc pa tca) (rowCoeff isSin Qc pb tcb) μc : ℝ) / 2 ^ 104 +
        π / 2 * (tablePairPi (rowCoeff isSin Qc pa tca) (rowCoeff isSin Qc pb tcb) : ℝ) /
          2 ^ 112 -
      ∫ θ in (0 : ℝ)..π, (∑ i, tableTarget E cψ fa ta i θ * tableTarget E cψ fb tb i θ) *
        sin θ| ≤ tableNodeErr εQ εψ εt α β γ τa τb ωa ωb (1 + 3 * Dp * γ + 642 * Dt) :=
  abs_pair_sub_le hμ hQ hEc hfac hfbc htac htbc hE hfa hfb hα hβ
    (fun s θ _ ↦ abs_entrySum_le_of_sum hγ s θ) hta htb hτa hτb hωa hωb
    fun i τ _ hx ↦ abs_rowCoeff_reflect_le hQ hγ hpb htcb i τ hx

/-! ### Integer caps as real bounds -/

/-- An integer cap `wc` of the sum of absolute values of six integer rows of `799` slots is a
real bound `ω 2 ^ 56` of the same sum on the line, for every `ω` with `wc ≤ ω 2 ^ 56`. -/
theorem sum_abs_rows_real {w : Fin 3 → Bool → ℕ → ℤ} {wc : ℕ} {ω : ℝ}
    (h : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |w i τ x| ≤ (wc : ℤ))
    (hω : (wc : ℝ) ≤ ω * 2 ^ 56) :
    ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(w i τ x : ℝ)| ≤ ω * 2 ^ 56 := by
  have h' := (Int.cast_le (R := ℝ)).mpr h
  push_cast at h'
  exact h'.trans hω

/-- An integer cap `ac` of the sum of absolute values of the pairing row `[ψ_0 | ψ_1 | ψ_2]` of
a field is a real bound `α 2 ^ 56` of the sums of its three frame components, for every `α` with
`ac ≤ α 2 ^ 56`. -/
theorem sum_abs_field_real {f : Fin 3 → ℕ → ℤ} {ac : ℕ} {α : ℝ}
    (h : ∑ x ∈ range 597, |uCoeff f x| ≤ (ac : ℤ)) (hα : (ac : ℝ) ≤ α * 2 ^ 56) :
    ∑ I : Fin 3, ∑ q ∈ range 199, |(f I q : ℝ)| ≤ α * 2 ^ 56 := by
  rw [sum_abs_uCoeff] at h
  have h' := (Int.cast_le (R := ℝ)).mpr h
  push_cast at h'
  exact h'.trans hα

/-- An integer cap `gc` of the sum of absolute values of an entry row is a real bound `γ 2 ^ 52`
of the same sum on the line, for every `γ` with `gc ≤ γ 2 ^ 52`. -/
theorem sum_abs_entry_real {g : ℕ → ℤ} {gc : ℕ} {γ : ℝ}
    (h : ∑ x ∈ range 601, |g x| ≤ (gc : ℤ)) (hγ : (gc : ℝ) ≤ γ * 2 ^ 52) :
    ∑ x ∈ range 601, |(g x : ℝ)| ≤ γ * 2 ^ 52 := by
  have h' := (Int.cast_le (R := ℝ)).mpr h
  push_cast at h'
  exact h'.trans hγ

/-! ### The node -/

section Node

variable {D : GramData} {N : ℕ} {q : Six} {μ : ℤ} {row0 row1 : ℕ}
  {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
  {tab : ℕ → TableRows} {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {ac gc wc : ℕ}

/-- **The value of a pair against the pairing of the rows of the kernel.** At a node whose flag
is `1`, for a moment row within half a unit of the exact moments and two-sided entry rows of the
types `isSin`, the value `R / 2 ^ 104 + (π / 2) P / 2 ^ 112` of the slots of the pair `a ≤ b` is
within `tableRoundErr ω ω (1 + 3 Dp γ + 642 Dt)` of `∫₀^π ∑_i W^a_i W^b_i sin θ dθ`, where `W^c`
is the field of the rows `w` of the field `c`. Here `γ` and `ω` are any reals with
`gc ≤ γ 2 ^ 52` and `wc ≤ ω 2 ^ 56`, and `Dp`, `Dt` bound the distances of the field rows and of
the table rows of `b` to their reflections. -/
theorem abs_pairValue_sub_sinForm_le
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
    |tabPairValue D.nFields (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) a b -
        sinForm (wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a)))
          (wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of b) (tcOf b)))| ≤
      tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * Dt) := by
  obtain ⟨hR, hP⟩ := nodeOut_pair hin htab htfit htsupp hflag hab hb
  obtain ⟨-, -, hγZ, -, hwZ⟩ := nodeOut_bounds hin htab htfit htsupp hflag
  have ha : a < D.nFields := lt_of_le_of_lt hab hb
  have hγR : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52 := fun s ↦
    sum_abs_entry_real (hγZ s) hgc
  unfold tabPairValue sinForm
  rw [hR, hP]
  exact abs_tablePair_sub_integral_le hμ (rowCoeff_799 (isSin := isSin) Qc _ _)
    (sum_abs_rows_real (hwZ a ha) hwc) (sum_abs_rows_real (hwZ b hb) hwc)
    fun i τ x hx ↦ abs_rowCoeff_reflect_le hQ hγR hpb htb i τ hx

/-- **The rows of a field at a node against their target.** At a node whose flag is `1`, if at
the angle `θ` the entry rows are within `εQ` of twice the exact entries `E`, the rows of the
field `a` within `εψ` of `cψ` times the exact field `f`, and its table rows within `εt` of the
exact table `t`, bounded by `τ`, then component `i` of the field of its rows `w` is within
`tableRowErr εQ εψ εt α γ τ` of `X_i = 2 cψ ∑_j E_ij f_j - √(2π) t_i`. Here `α` and `γ` are any
reals with `ac ≤ α 2 ^ 56` and `gc ≤ γ 2 ^ 52`. -/
theorem abs_wTrig_sub_target_le_of_flag
    (hin : NodeInputs D N q μ row0 row1 cwOf A0Of A1Of Qc μc)
    (hQ : ∀ s, IsTwoSided 300 (isSin s) fun x ↦ (Qc s x : ℝ))
    (htab : ∀ a i τ, (tab a).get i τ = zPack 128 601 (tcOf a i τ))
    (htfit : ∀ a i τ, ZFits 128 601 (tcOf a i τ))
    (htsupp : ∀ a i τ x, 601 ≤ x → tcOf a i τ x = 0)
    (hflag : slot 128 (D.nFields * (D.nFields + 1))
      (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) = 1)
    {α γ : ℝ} (hac : (ac : ℝ) ≤ α * 2 ^ 56) (hgc : (gc : ℝ) ≤ γ * 2 ^ 52)
    {a : ℕ} (ha : a < D.nFields) {E : Fin 6 → ℝ → ℝ} {f : ℝ → Fin 3 → ℝ}
    {t : Fin 3 → ℝ → ℝ} {cψ εQ εψ εt τ θ : ℝ}
    (hE : ∀ s, |entrySum isSin Qc s θ - 2 * E s θ| ≤ εQ)
    (hf : ∀ I, |fieldTrig (psiModel D row0 row1 cwOf A0Of A1Of a) I θ - cψ * f θ I| ≤ εψ)
    (ht : ∀ i, |tableTrig (tcOf a) i θ - t i θ| ≤ εt) (hτ : ∀ i, |t i θ| ≤ τ) (i : Fin 3) :
    |wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a)) i θ -
        tableTarget E cψ f t i θ| ≤ tableRowErr εQ εψ εt α γ τ := by
  obtain ⟨-, -, hγZ, hαZ, -⟩ := nodeOut_bounds hin htab htfit htsupp hflag
  exact abs_wTrig_sub_target_le hQ hE hf
    (sum_abs_fieldTrig_le (sum_abs_field_real (hαZ a ha) hac) θ)
    (fun s ↦ abs_entrySum_le_of_sum (fun s ↦ sum_abs_entry_real (hγZ s) hgc) s θ) ht hτ i

/-- **The kernel at a node against the exact fields and tables.** Let the inputs of the node
satisfy `NodeInputs`, let its flag be `1`, let the moment row be within half a unit of the exact
moments and the entry rows two-sided of the types `isSin`. Let on `[0, π]` the entry rows be
within `εQ` of twice the exact entries `E`, the rows of the fields `a ≤ b` within `εψ` of `cψ`
times the exact fields `fa`, `fb`, and their table rows within `εt` of the exact tables `ta`,
`tb`, bounded by `τa`, `τb`. Let the field rows and the table rows of `b` be within `Dp` and `Dt`
units of their reflections. Then the value `R / 2 ^ 104 + (π / 2) P / 2 ^ 112` of the two slots
of the pair `(a, b)` is within `tableNodeErr εQ εψ εt α α γ τa τb ω ω (1 + 3 Dp γ + 642 Dt)` of
`∫₀^π ∑_i X^a_i X^b_i sin θ dθ`, `X_i = 2 cψ ∑_j E_ij f_j - √(2π) t_i`, for any reals `α`, `γ`,
`ω` with `ac ≤ α 2 ^ 56`, `gc ≤ γ 2 ^ 52`, `wc ≤ ω 2 ^ 56`. -/
theorem abs_pairValue_sub_le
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
    {E : Fin 6 → ℝ → ℝ} {fa fb : ℝ → Fin 3 → ℝ} {ta tb : Fin 3 → ℝ → ℝ}
    {cψ εQ εψ εt τa τb Dp Dt : ℝ}
    (hEc : ∀ s, Continuous (E s)) (hfac : ∀ I, Continuous fun θ ↦ fa θ I)
    (hfbc : ∀ I, Continuous fun θ ↦ fb θ I) (htac : ∀ i, Continuous (ta i))
    (htbc : ∀ i, Continuous (tb i))
    (hE : ∀ s, ∀ θ ∈ Set.Icc 0 π, |entrySum isSin Qc s θ - 2 * E s θ| ≤ εQ)
    (hfa : ∀ I, ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel D row0 row1 cwOf A0Of A1Of a) I θ - cψ * fa θ I| ≤ εψ)
    (hfb : ∀ I, ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel D row0 row1 cwOf A0Of A1Of b) I θ - cψ * fb θ I| ≤ εψ)
    (hta : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig (tcOf a) i θ - ta i θ| ≤ εt)
    (htb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig (tcOf b) i θ - tb i θ| ≤ εt)
    (hτa : ∀ i, ∀ θ ∈ Set.Icc 0 π, |ta i θ| ≤ τa) (hτb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tb i θ| ≤ τb)
    (hpb : ∀ I, ∀ x < 199, |(psiModel D row0 row1 cwOf A0Of A1Of b I x : ℝ) -
      (if compIsSin I then -(psiModel D row0 row1 cwOf A0Of A1Of b I (198 - x) : ℝ)
        else (psiModel D row0 row1 cwOf A0Of A1Of b I (198 - x) : ℝ))| ≤ Dp)
    (htcb : ∀ i τ, ∀ x < 601, |(tcOf b i τ x : ℝ) -
      (if τ then -(tcOf b i τ (600 - x) : ℝ) else (tcOf b i τ (600 - x) : ℝ))| ≤ Dt) :
    |tabPairValue D.nFields (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) a b -
        ∫ θ in (0 : ℝ)..π, (∑ i, tableTarget E cψ fa ta i θ * tableTarget E cψ fb tb i θ) *
          sin θ| ≤
      tableNodeErr εQ εψ εt α α γ τa τb ω ω (1 + 3 * Dp * γ + 642 * Dt) := by
  obtain ⟨hR, hP⟩ := nodeOut_pair hin htab htfit htsupp hflag hab hb
  obtain ⟨-, -, hγZ, hαZ, hwZ⟩ := nodeOut_bounds hin htab htfit htsupp hflag
  have ha : a < D.nFields := lt_of_le_of_lt hab hb
  have hγR : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52 := fun s ↦
    sum_abs_entry_real (hγZ s) hgc
  unfold tabPairValue
  rw [hR, hP]
  exact abs_pair_sub_le_of_reflect hμ hQ hEc hfac hfbc htac htbc hE hfa hfb
    (fun θ _ ↦ sum_abs_fieldTrig_le (sum_abs_field_real (hαZ a ha) hac) θ)
    (fun θ _ ↦ sum_abs_fieldTrig_le (sum_abs_field_real (hαZ b hb) hac) θ)
    hγR hta htb hτa hτb (sum_abs_rows_real (hwZ a ha) hwc) (sum_abs_rows_real (hwZ b hb) hwc)
    hpb htcb

/-- **The kernel at a node, by Cauchy-Schwarz.** Under the hypotheses of `abs_pairValue_sub_le`
for the two fields `a ≤ b`, with one bound `τ` for both tables and with the field rows and the
table rows of both fields within `Dp` and `Dt` units of their reflections, the value of the pair
is within `rE + √6 ρ (√(K_aa + rE) + √(K_bb + rE)) + 6 ρ²` of `∫₀^π ∑_i X^a_i X^b_i sin θ dθ`,
and `0 ≤ K_aa + rE`, with `K_aa`, `K_bb` the diagonal values of the same output,
`ρ = tableRowErr εQ εψ εt α γ τ` the pointwise error of the rows and
`rE = tableRoundErr ω ω (1 + 3 Dp γ + 642 Dt)` the rounding of the pairings. Against tables close
to the fields the targets `X` are small, and so is this error, unlike the bound of
`abs_pairValue_sub_le` by the coefficient sums of the rows. -/
theorem nodeOut_cs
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
    {E : Fin 6 → ℝ → ℝ} {fa fb : ℝ → Fin 3 → ℝ} {ta tb : Fin 3 → ℝ → ℝ}
    {cψ εQ εψ εt τ Dp Dt : ℝ}
    (hEc : ∀ s, Continuous (E s)) (hfac : ∀ I, Continuous fun θ ↦ fa θ I)
    (hfbc : ∀ I, Continuous fun θ ↦ fb θ I) (htac : ∀ i, Continuous (ta i))
    (htbc : ∀ i, Continuous (tb i))
    (hE : ∀ s, ∀ θ ∈ Set.Icc 0 π, |entrySum isSin Qc s θ - 2 * E s θ| ≤ εQ)
    (hfa : ∀ I, ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel D row0 row1 cwOf A0Of A1Of a) I θ - cψ * fa θ I| ≤ εψ)
    (hfb : ∀ I, ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel D row0 row1 cwOf A0Of A1Of b) I θ - cψ * fb θ I| ≤ εψ)
    (hta : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig (tcOf a) i θ - ta i θ| ≤ εt)
    (htb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig (tcOf b) i θ - tb i θ| ≤ εt)
    (hτa : ∀ i, ∀ θ ∈ Set.Icc 0 π, |ta i θ| ≤ τ) (hτb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tb i θ| ≤ τ)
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
    let out := forcingNodeOut isSin D q μ row0 row1 tab ac gc wc
    let rE := tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * Dt)
    let ρ := tableRowErr εQ εψ εt α γ τ
    |tabPairValue D.nFields out a b -
        sinForm (tableTarget E cψ fa ta) (tableTarget E cψ fb tb)| ≤
      rE + √6 * (ρ * √(tabPairValue D.nFields out a a + rE) +
        ρ * √(tabPairValue D.nFields out b b + rE)) + 6 * ρ * ρ ∧
      0 ≤ tabPairValue D.nFields out a a + rE := by
  intro out rE ρ
  have ha : a < D.nFields := lt_of_le_of_lt hab hb
  have hab' := abs_pairValue_sub_sinForm_le hin hμ hQ htab htfit htsupp hflag hgc hwc hab hb
    hpb htcb
  have haa := abs_pairValue_sub_sinForm_le hin hμ hQ htab htfit htsupp hflag hgc hwc (le_refl a)
    ha hpa htca
  have hbb := abs_pairValue_sub_sinForm_le hin hμ hQ htab htfit htsupp hflag hgc hwc (le_refl b)
    hb hpb htcb
  have hWa : ∀ i, ∀ θ ∈ Set.Icc 0 π,
      |wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a)) i θ -
        tableTarget E cψ fa ta i θ| ≤ tableRowErr εQ εψ εt α γ τ := fun i θ hθ ↦
    abs_wTrig_sub_target_le_of_flag hin hQ htab htfit htsupp hflag hac hgc ha
      (fun s ↦ hE s θ hθ) (fun I ↦ hfa I θ hθ) (fun i ↦ hta i θ hθ) (fun i ↦ hτa i θ hθ) i
  have hWb : ∀ i, ∀ θ ∈ Set.Icc 0 π,
      |wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of b) (tcOf b)) i θ -
        tableTarget E cψ fb tb i θ| ≤ tableRowErr εQ εψ εt α γ τ := fun i θ hθ ↦
    abs_wTrig_sub_target_le_of_flag hin hQ htab htfit htsupp hflag hac hgc hb
      (fun s ↦ hE s θ hθ) (fun I ↦ hfb I θ hθ) (fun i ↦ htb i θ hθ) (fun i ↦ hτb i θ hθ) i
  have h := abs_sub_sinForm_le_of_approx
    (continuous_wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a)))
    (continuous_wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of b) (tcOf b)))
    (continuous_tableTarget hEc hfac htac cψ) (continuous_tableTarget hEc hfbc htbc cψ)
    hab' haa hbb hWa hWb
  have h0 := sinForm_self_nonneg
    (wTrig (rowCoeff isSin Qc (psiModel D row0 row1 cwOf A0Of A1Of a) (tcOf a)))
  have hnn : 0 ≤ tabPairValue D.nFields (forcingNodeOut isSin D q μ row0 row1 tab ac gc wc) a a +
      tableRoundErr ω ω (1 + 3 * Dp * γ + 642 * Dt) := by
    linarith [(abs_le.mp haa).1]
  exact ⟨h, hnn⟩

end Node

/-! ### Level 8 is the case of its own types

The three definitions of level 8 are those here at `isSin = entryIsSin`. Each `example` of the
form `@a = @b entryIsSin` says that a theorem of level 8 and the theorem here at
`isSin = entryIsSin` prove the same statement: the two statements unfold to the same term, and
this is all that `rfl` has to check, since two proofs of one statement are equal. An `example`
of the form `type_of% @a` has the statement of level 8's theorem `a` as its type, and its proof
is the general lemma here. -/

/-- Level 8's `entryTrig` is `entrySum` for the types `entryIsSin` of the March `Q`. -/
theorem entrySum_entryIsSin : entrySum entryIsSin = entryTrig := rfl

/-- Level 8's `nodeRow` is `forcingSum` for the types `entryIsSin`. -/
theorem forcingSum_entryIsSin : forcingSum entryIsSin = nodeRow := rfl

/-- Level 8's `qPartReal` is `forcingReal` for the types `entryIsSin`. -/
theorem forcingReal_entryIsSin : forcingReal entryIsSin = qPartReal := rfl

/-- Level 8's `isTwoSided_entryReal` is `twoSided_entryReal` for each row and its type
`entryIsSin s`. -/
example : type_of% @isTwoSided_entryReal := fun hQ s ↦ twoSided_entryReal (hQ s)

/-- Level 8's `entryTrig_mul_fieldTrig` is `entrySum_mul_fieldTrig` at `isSin = entryIsSin`. -/
example : @entryTrig_mul_fieldTrig = @entrySum_mul_fieldTrig entryIsSin := rfl

/-- Level 8's `trigSum_qPartReal_add` is `trigSum_forcingReal_add` at `isSin = entryIsSin`. -/
example : @trigSum_qPartReal_add = @trigSum_forcingReal_add entryIsSin := rfl

/-- Level 8's `abs_wCoeff_sub_le` is `abs_rowCoeff_sub_le` at `isSin = entryIsSin`. -/
example : @abs_wCoeff_sub_le = @abs_rowCoeff_sub_le entryIsSin := rfl

/-- Level 8's `abs_wTrig_sub_le` is `abs_wTrig_sub_forcingSum_le` at `isSin = entryIsSin`. -/
example : @abs_wTrig_sub_le = @abs_wTrig_sub_forcingSum_le entryIsSin := rfl

/-- Level 8's `abs_trigConv_reflect_le` is `abs_trigConv_entry_reflect_le` at
`isSin = entryIsSin`. -/
example : @abs_trigConv_reflect_le = @abs_trigConv_entry_reflect_le entryIsSin := rfl

/-- Level 8's `qPartReal_eq_sum` is `forcingReal_eq_sum` at `isSin = entryIsSin`. -/
example : @qPartReal_eq_sum = @forcingReal_eq_sum entryIsSin := rfl

/-- Level 8's `abs_qPartReal_reflect_le` is `abs_forcingReal_reflect_le` at
`isSin = entryIsSin`. -/
example : @abs_qPartReal_reflect_le = @abs_forcingReal_reflect_le entryIsSin := rfl

/-- Level 8's `abs_wCoeff_reflect_le` is `abs_rowCoeff_reflect_le` at `isSin = entryIsSin`. -/
example : @abs_wCoeff_reflect_le = @abs_rowCoeff_reflect_le entryIsSin := rfl

/-- Level 8's `abs_wTrig_sub_tableTarget_le` is `abs_wTrig_sub_target_le` at
`isSin = entryIsSin`. -/
example : @abs_wTrig_sub_tableTarget_le = @abs_wTrig_sub_target_le entryIsSin := rfl

/-- Level 8's `wCoeff_799` is `rowCoeff_799` at `isSin = entryIsSin`. -/
example : @wCoeff_799 = @rowCoeff_799 entryIsSin := rfl

/-- Level 8's `abs_entryTrig_le_of_sum` is `abs_entrySum_le_of_sum` at `isSin = entryIsSin`. -/
example : @abs_entryTrig_le_of_sum = @abs_entrySum_le_of_sum entryIsSin := rfl

/-- Level 8's `abs_tablePair_sub_le` is `abs_pair_sub_le` at `isSin = entryIsSin` for its moment
row `momentFixed48`. -/
example : @abs_tablePair_sub_le =
    @abs_pair_sub_le entryIsSin momentFixed48 fun k _ ↦ abs_momentFixed48_sub_le k := rfl

/-- Level 8's `abs_tablePair_sub_le_of_reflect` is `abs_pair_sub_le_of_reflect` at
`isSin = entryIsSin` for its moment row `momentFixed48`. -/
example : @abs_tablePair_sub_le_of_reflect =
    @abs_pair_sub_le_of_reflect entryIsSin momentFixed48
      fun k _ ↦ abs_momentFixed48_sub_le k := rfl

/-- Level 8's `sum_abs_wCoeff_real` is `sum_abs_rows_real` for its rows and `ω = wc / 2 ^ 56`. -/
example : type_of% @sum_abs_wCoeff_real :=
  fun h ↦ sum_abs_rows_real h (by rw [div_mul_cancel₀ _ (by positivity)])

/-- Level 8's `psi_l1_real` is `sum_abs_field_real` for the cap `2 ^ 57` and `α = 2`. -/
example : type_of% @psi_l1_real := fun h ↦ sum_abs_field_real h (by norm_num)

/-- Level 8's `entry_l1_real` is `sum_abs_entry_real` for the cap `12 · 2 ^ 52` and `γ = 12`. -/
example : type_of% @entry_l1_real := fun h ↦ sum_abs_entry_real h (by norm_num)

end NavierStokes.Nonuniqueness.Exact.Forcing
