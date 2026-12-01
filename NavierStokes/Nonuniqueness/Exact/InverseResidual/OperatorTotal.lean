/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowProgram

/-!
# The sum over the mesh rows and its kernel program

## Motivation

`polar_program_row_le` (`OperatorRowProgram.lean`) bounds the term `τ V + P G + 2 M C` of one
mesh row of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) by a combination
`aV V' + aG G' + aC C'` of the three integers of the row program, plus an error of second
order. The stored value of a row holds these integers divided by a power of two and rounded up.
Which one integer, computed from the stored rows and from integer bounds of the three
coefficients, bounds the energy of the operator part over the whole mesh?

## The idea

The coefficients `aV`, `aG` are not negative, so `aV V'` is at most an upper bound of `aV` times
the stored slot, cut at `0`. The coefficient `aC` is not negative either, but the form `C'` has
either sign: for a negative stored slot the lower bound of `aC` is the one to use. With natural
numerators over one denominator for each coefficient and one for each stored form, the sum over
the rows is `TV / D₁ + TG / D₂ + TC / D₃` for three integer sums, that is one integer `opTotal`
over `D₁ D₂ D₃`. The factor `π` of the energy is replaced by a rational upper bound at the end;
if the bound is negative there is nothing to prove.

## Main results

* `opMixTerm`, `opUpperSum`, `opMixSum`, `opTotal`: the kernel program, with `Nat` and `Int`
  primitives, over a function `S : ℕ → ℕ` of stored rows (signed slots `3j`, `3j + 1`, `3j + 2`
  of width `256`) and integer weights.
* `opUpperSum_eq`, `opMixSum_eq`, `opTotal_cast`, `opMixTerm_of_nonneg`, `opMixTerm_of_neg`
  (scope: all arguments): what the program computes.
* `mul_le_toNat_div`, `mul_le_opMixTerm_div` (scope: all real numbers and integers): one term.
* `sum_coef_rows_le_opTotal` (scope: all meshes, all stored rows, all coefficients and forms
  with the enclosures): `∑_i (aV_i V_i + aG_i G_i + aC_i C_i) ≤ opTotal / (D₁ D₂ D₃)`.
* `four_pi_mul_le_sq`, `four_pi_mul_sum_rows_le_sq` (scope: the same, all `σ ≥ 0`): from the
  bounds of the rows, `opTotal ≤ bound` and one inequality between numbers,
  `4 π σ³ ∑_i Q_i ≤ x²`.
* `integral_sq_fieldOperator_sub_le_sq_of_opTotal` (scope: all profiles, all even fields of one
  positive scale, all tables of the class; conditional on the bounds of the rows): the energy
  of the operator less the table field is at most `x²`.

## Relations

`polar_program_row_le`, `polarErr` (`OperatorRowProgram.lean`) give the hypothesis `hrow`;
`integral_sq_fieldOperator_sub_eq_sum_rows` (`OperatorRowForms.lean`) the energy as a sum over
the rows, and `November.integral_sq_fieldOperator_operatorEven_sub_inverseTable_eq`
(`OperatorRowsNovember.lean`) the same for the November fields, to be used with
`four_pi_mul_sum_rows_le_sq`; `OperatorKernel.opRowCheck_stored` (`OperatorCheckSpec.lean`) the
stored slots; SymLean's `natSum`, `zSum`, `signedSlot`. The pattern of the program is that of
`weightedSlotSum` (`Exact/Transport/ForcingUpper.lean`).

## What stays open

The hypotheses of `four_pi_mul_sum_rows_le_sq` are not proved here: the integer enclosures of
the three coefficients (from enclosures of the three weights), the stored slots as upper bounds
of the three forms of the program, the bound of the sum of the errors of the rows, and the
kernel check `opTotal … ≤ bound`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 Finset CAS.Analysis
open CAS.Numerics (natSum zSum signedSlot natSum_eq_sum zSum_eq)
open NavierStokes.SpectralProfile (CandidateCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients tableField VelocityParity)
open NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients (fieldOperator)
open NavierStokes.Nonuniqueness.Determinant (betaNode splitTau splitPress splitMix)
open NavierStokes.Nonuniqueness.EvenResidual

/-! ### The kernel program -/

/-- The upper value of a weight times a form: `wh c` for `c ≥ 0`, `wl c` for `c < 0`, for an
upper bound `wh` and a lower bound `wl` of the weight. -/
def opMixTerm (wh wl c : ℤ) : ℤ := cond (decide (0 ≤ c)) (Int.mul wh c) (Int.mul wl c)

/-- The sum over the rows `a ≤ N` of the weight `T a` times the signed slot `k` of width `256`
of the stored row `S a`, cut at `0`. -/
def opUpperSum (N k : ℕ) (T S : ℕ → ℕ) : ℕ :=
  natSum (Nat.add N 1) fun a ↦ Nat.mul (T a) (Int.toNat (signedSlot 256 k (S a)))

/-- The sum over the rows `a ≤ N` of the upper value of a weight between `Wl a` and `Wh a`
times the signed slot `k` of width `256` of the stored row `S a`. -/
def opMixSum (N k : ℕ) (Wh Wl S : ℕ → ℕ) : ℤ :=
  zSum (Nat.add N 1) fun a ↦
    opMixTerm (Int.ofNat (Wh a)) (Int.ofNat (Wl a)) (signedSlot 256 k (S a))

/-- **The integer total of the field `j`**: with the denominators `D1`, `D2`, `D3` of the three
kinds of terms, `D2 D3` times the sum of the velocity terms plus `D1 D3` times the sum of the
pressure terms plus `D1 D2` times the sum of the mixed terms. The stored row `S a` holds the
three forms of the field `j` at the signed slots `3j`, `3j + 1`, `3j + 2` of width `256`; `AV`,
`AG` are upper bounds of the first two coefficients and `ACh`, `ACl` an upper and a lower bound
of the third. -/
def opTotal (N j D1 D2 D3 : ℕ) (AV AG ACh ACl S : ℕ → ℕ) : ℤ :=
  Int.add
    (Int.add
      (Int.mul (Int.ofNat (Nat.mul D2 D3)) (Int.ofNat (opUpperSum N (Nat.mul 3 j) AV S)))
      (Int.mul (Int.ofNat (Nat.mul D1 D3))
        (Int.ofNat (opUpperSum N (Nat.add (Nat.mul 3 j) 1) AG S))))
    (Int.mul (Int.ofNat (Nat.mul D1 D2)) (opMixSum N (Nat.add (Nat.mul 3 j) 2) ACh ACl S))

/-! ### What the program computes -/

/-- For a form that is not negative the upper value uses the upper weight. -/
theorem opMixTerm_of_nonneg {wh wl c : ℤ} (h : 0 ≤ c) : opMixTerm wh wl c = wh * c := by
  have e : decide (0 ≤ c) = true := decide_eq_true h
  exact congrArg (fun b ↦ cond b (Int.mul wh c) (Int.mul wl c)) e

/-- For a negative form the upper value uses the lower weight. -/
theorem opMixTerm_of_neg {wh wl c : ℤ} (h : c < 0) : opMixTerm wh wl c = wl * c := by
  have e : decide (0 ≤ c) = false := decide_eq_false (not_le.mpr h)
  exact congrArg (fun b ↦ cond b (Int.mul wh c) (Int.mul wl c)) e

/-- `opUpperSum` is the sum over `a ≤ N` of `T a` times the slot cut at `0`. -/
theorem opUpperSum_eq (N k : ℕ) (T S : ℕ → ℕ) :
    opUpperSum N k T S = ∑ a ∈ range (N + 1), T a * (signedSlot 256 k (S a)).toNat := by
  unfold opUpperSum
  exact natSum_eq_sum _ _

/-- `opMixSum` is the sum over `a ≤ N` of the upper values. -/
theorem opMixSum_eq (N k : ℕ) (Wh Wl S : ℕ → ℕ) :
    opMixSum N k Wh Wl S =
      ∑ a ∈ range (N + 1), opMixTerm (Wh a) (Wl a) (signedSlot 256 k (S a)) := by
  unfold opMixSum
  exact zSum_eq _ _

/-- The integer total as a real number: the three sums with the three cofactors. -/
theorem opTotal_cast (N j D1 D2 D3 : ℕ) (AV AG ACh ACl S : ℕ → ℕ) :
    (opTotal N j D1 D2 D3 AV AG ACh ACl S : ℝ) =
      (D2 : ℝ) * D3 * (opUpperSum N (3 * j) AV S : ℝ) +
        (D1 : ℝ) * D3 * (opUpperSum N (3 * j + 1) AG S : ℝ) +
        (D1 : ℝ) * D2 * (opMixSum N (3 * j + 2) ACh ACl S : ℝ) := by
  have h : opTotal N j D1 D2 D3 AV AG ACh ACl S =
      ((D2 * D3 : ℕ) : ℤ) * ((opUpperSum N (3 * j) AV S : ℕ) : ℤ) +
        ((D1 * D3 : ℕ) : ℤ) * ((opUpperSum N (3 * j + 1) AG S : ℕ) : ℤ) +
        ((D1 * D2 : ℕ) : ℤ) * opMixSum N (3 * j + 2) ACh ACl S := rfl
  rw [h]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]

/-! ### One term -/

/-- **A coefficient times a form against a weight times a stored slot.** For `0 ≤ τ ≤ T / Dτ`
and `V ≤ v / D` with a positive `D`: `τ V` is at most `T` times `v` cut at `0`, over `Dτ D`. -/
theorem mul_le_toNat_div {τ V Dτ D : ℝ} {T : ℕ} {v : ℤ} (hD : 0 < D) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ (T : ℝ) / Dτ) (hV : V ≤ (v : ℝ) / D) :
    τ * V ≤ ((T * v.toNat : ℕ) : ℝ) / (Dτ * D) := by
  have hv : (v : ℝ) ≤ ((v.toNat : ℕ) : ℝ) := by exact_mod_cast Int.self_le_toNat v
  have h0 : (0 : ℝ) ≤ ((v.toNat : ℕ) : ℝ) / D := div_nonneg (Nat.cast_nonneg _) hD.le
  have h1 : V ≤ ((v.toNat : ℕ) : ℝ) / D := hV.trans (div_le_div_of_nonneg_right hv hD.le)
  have h2 : τ * V ≤ τ * (((v.toNat : ℕ) : ℝ) / D) := mul_le_mul_of_nonneg_left h1 hτ0
  have h3 : τ * (((v.toNat : ℕ) : ℝ) / D) ≤ (T : ℝ) / Dτ * (((v.toNat : ℕ) : ℝ) / D) :=
    mul_le_mul_of_nonneg_right hτ h0
  rw [Nat.cast_mul, ← div_mul_div_comm]
  exact h2.trans h3

/-- **A coefficient between two weights times a form of either sign.** For
`0 ≤ m`, `wl / Dw ≤ m ≤ wh / Dw` and `C ≤ c / D` with a positive `D`: `m C` is at most the
upper value `opMixTerm wh wl c` over `Dw D`. -/
theorem mul_le_opMixTerm_div {m C Dw D : ℝ} {wh wl c : ℤ} (hD : 0 < D) (hm0 : 0 ≤ m)
    (hml : (wl : ℝ) / Dw ≤ m) (hmh : m ≤ (wh : ℝ) / Dw) (hC : C ≤ (c : ℝ) / D) :
    m * C ≤ (opMixTerm wh wl c : ℝ) / (Dw * D) := by
  have h1 : m * C ≤ m * ((c : ℝ) / D) := mul_le_mul_of_nonneg_left hC hm0
  rcases lt_or_ge c 0 with h | h
  · have h2 : (c : ℝ) / D ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr h.le) hD.le
    have h3 : m * ((c : ℝ) / D) ≤ (wl : ℝ) / Dw * ((c : ℝ) / D) :=
      mul_le_mul_of_nonpos_right hml h2
    rw [opMixTerm_of_neg h, Int.cast_mul, ← div_mul_div_comm]
    exact h1.trans h3
  · have h2 : (0 : ℝ) ≤ (c : ℝ) / D := div_nonneg (Int.cast_nonneg h) hD.le
    have h3 : m * ((c : ℝ) / D) ≤ (wh : ℝ) / Dw * ((c : ℝ) / D) :=
      mul_le_mul_of_nonneg_right hmh h2
    rw [opMixTerm_of_nonneg h, Int.cast_mul, ← div_mul_div_comm]
    exact h1.trans h3

/-! ### The sum over the rows -/

/-- Three fractions over one denominator. -/
private theorem three_fractions (x y z : ℝ) {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) :
    x / a + y / b + z / c = (b * c * x + a * c * y + a * b * z) / (a * b * c) := by
  rw [div_add_div _ _ ha hb, div_add_div _ _ (mul_ne_zero ha hb) hc]
  ring

/-- **The sum over the rows against the integer total.** Let the coefficients `aV i`, `aG i`,
`aC i` of the rows `i ≤ N` be not negative, with `aV i ≤ AV i / Dv`, `aG i ≤ AG i / Dg` and
`ACl i / Dc ≤ aC i ≤ ACh i / Dc`, and let the three forms `V i`, `G i`, `C i` be at most the
signed slots `3j`, `3j + 1`, `3j + 2` of the stored row `S i` over `EV`, `EG`, `EC`. Then
`∑_i (aV_i V_i + aG_i G_i + aC_i C_i)` is at most `opTotal` over the product of the three
denominators `Dv EV`, `Dg EG`, `Dc EC`. -/
theorem sum_coef_rows_le_opTotal {N j Dv Dg Dc EV EG EC : ℕ} {AV AG ACh ACl S : ℕ → ℕ}
    {aV aG aC V G C : Fin (N + 1) → ℝ} (hDv : 0 < Dv) (hDg : 0 < Dg) (hDc : 0 < Dc)
    (hEV : 0 < EV) (hEG : 0 < EG) (hEC : 0 < EC) (haV0 : ∀ i : Fin (N + 1), 0 ≤ aV i)
    (haV : ∀ i : Fin (N + 1), aV i ≤ (AV i : ℝ) / Dv) (haG0 : ∀ i : Fin (N + 1), 0 ≤ aG i)
    (haG : ∀ i : Fin (N + 1), aG i ≤ (AG i : ℝ) / Dg) (haC0 : ∀ i : Fin (N + 1), 0 ≤ aC i)
    (haCl : ∀ i : Fin (N + 1), (ACl i : ℝ) / Dc ≤ aC i)
    (haCh : ∀ i : Fin (N + 1), aC i ≤ (ACh i : ℝ) / Dc)
    (hV : ∀ i : Fin (N + 1), V i ≤ (signedSlot 256 (3 * j) (S i) : ℝ) / EV)
    (hG : ∀ i : Fin (N + 1), G i ≤ (signedSlot 256 (3 * j + 1) (S i) : ℝ) / EG)
    (hC : ∀ i : Fin (N + 1), C i ≤ (signedSlot 256 (3 * j + 2) (S i) : ℝ) / EC) :
    ∑ i : Fin (N + 1), (aV i * V i + aG i * G i + aC i * C i) ≤
      (opTotal N j (Dv * EV) (Dg * EG) (Dc * EC) AV AG ACh ACl S : ℝ) /
        (((Dv * EV : ℕ) : ℝ) * ((Dg * EG : ℕ) : ℝ) * ((Dc * EC : ℕ) : ℝ)) := by
  -- the three sums over `Fin (N + 1)` are the three sums of the program
  have e1 : ∑ i : Fin (N + 1), ((AV i * (signedSlot 256 (3 * j) (S i)).toNat : ℕ) : ℝ) =
      ((opUpperSum N (3 * j) AV S : ℕ) : ℝ) := by
    rw [opUpperSum_eq, Nat.cast_sum]
    exact Fin.sum_univ_eq_sum_range
      (fun a ↦ ((AV a * (signedSlot 256 (3 * j) (S a)).toNat : ℕ) : ℝ)) (N + 1)
  have e2 : ∑ i : Fin (N + 1), ((AG i * (signedSlot 256 (3 * j + 1) (S i)).toNat : ℕ) : ℝ) =
      ((opUpperSum N (3 * j + 1) AG S : ℕ) : ℝ) := by
    rw [opUpperSum_eq, Nat.cast_sum]
    exact Fin.sum_univ_eq_sum_range
      (fun a ↦ ((AG a * (signedSlot 256 (3 * j + 1) (S a)).toNat : ℕ) : ℝ)) (N + 1)
  have e3 : ∑ i : Fin (N + 1),
        ((opMixTerm (ACh i) (ACl i) (signedSlot 256 (3 * j + 2) (S i)) : ℤ) : ℝ) =
      ((opMixSum N (3 * j + 2) ACh ACl S : ℤ) : ℝ) := by
    rw [opMixSum_eq, Int.cast_sum]
    exact Fin.sum_univ_eq_sum_range
      (fun a ↦ ((opMixTerm (ACh a) (ACl a) (signedSlot 256 (3 * j + 2) (S a)) : ℤ) : ℝ))
      (N + 1)
  have haCl' : ∀ i : Fin (N + 1), (((ACl i : ℕ) : ℤ) : ℝ) / (Dc : ℝ) ≤ aC i := fun i ↦ by
    rw [Int.cast_natCast]
    exact haCl i
  have haCh' : ∀ i : Fin (N + 1), aC i ≤ (((ACh i : ℕ) : ℤ) : ℝ) / (Dc : ℝ) := fun i ↦ by
    rw [Int.cast_natCast]
    exact haCh i
  -- the three sums, term by term
  have s1 : ∑ i : Fin (N + 1), aV i * V i ≤
      ((opUpperSum N (3 * j) AV S : ℕ) : ℝ) / ((Dv * EV : ℕ) : ℝ) := by
    rw [← e1, Nat.cast_mul Dv EV, sum_div]
    exact sum_le_sum fun i _ ↦
      mul_le_toNat_div (Nat.cast_pos.mpr hEV) (haV0 i) (haV i) (hV i)
  have s2 : ∑ i : Fin (N + 1), aG i * G i ≤
      ((opUpperSum N (3 * j + 1) AG S : ℕ) : ℝ) / ((Dg * EG : ℕ) : ℝ) := by
    rw [← e2, Nat.cast_mul Dg EG, sum_div]
    exact sum_le_sum fun i _ ↦
      mul_le_toNat_div (Nat.cast_pos.mpr hEG) (haG0 i) (haG i) (hG i)
  have s3 : ∑ i : Fin (N + 1), aC i * C i ≤
      ((opMixSum N (3 * j + 2) ACh ACl S : ℤ) : ℝ) / ((Dc * EC : ℕ) : ℝ) := by
    rw [← e3, Nat.cast_mul Dc EC, sum_div]
    exact sum_le_sum fun i _ ↦
      mul_le_opMixTerm_div (Nat.cast_pos.mpr hEC) (haC0 i) (haCl' i) (haCh' i) (hC i)
  have e : ∑ i : Fin (N + 1), (aV i * V i + aG i * G i + aC i * C i) =
      ∑ i : Fin (N + 1), aV i * V i + ∑ i : Fin (N + 1), aG i * G i +
        ∑ i : Fin (N + 1), aC i * C i := by
    rw [sum_add_distrib, sum_add_distrib]
  have ha : ((Dv * EV : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.mul_pos hDv hEV)).ne'
  have hb : ((Dg * EG : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.mul_pos hDg hEG)).ne'
  have hc : ((Dc * EC : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.mul_pos hDc hEC)).ne'
  rw [e, opTotal_cast]
  exact (add_le_add (add_le_add s1 s2) s3).trans_eq (three_fractions _ _ _ ha hb hc)

/-! ### The factor `π` and the energy -/

/-- **From a bound with `π` to a bound with a rational number.** If `X ≤ Y ≤ Yb`, `σ ≥ 0`,
`π ≤ πh` and `πh (4 σ³ Yb) ≤ x²`, then `4 π σ³ X ≤ x²`: for a negative `Y` the left side is
not positive. -/
theorem four_pi_mul_le_sq {X Y Yb σ πh x : ℝ} (hσ : 0 ≤ σ) (hπ : Real.pi ≤ πh) (hX : X ≤ Y)
    (hY : Y ≤ Yb) (hb : πh * (4 * σ ^ 3 * Yb) ≤ x ^ 2) : 4 * Real.pi * σ ^ 3 * X ≤ x ^ 2 := by
  have hc : (0 : ℝ) ≤ 4 * σ ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hσ 3)
  have e : 4 * Real.pi * σ ^ 3 * X = Real.pi * (4 * σ ^ 3 * X) := by ring
  have h1 : Real.pi * (4 * σ ^ 3 * X) ≤ Real.pi * (4 * σ ^ 3 * Y) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hc) Real.pi_pos.le
  rw [e]
  rcases lt_or_ge Y 0 with h | h
  · have h2 : Real.pi * (4 * σ ^ 3 * Y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (mul_nonpos_of_nonneg_of_nonpos hc h.le)
    exact h1.trans (h2.trans (sq_nonneg x))
  · have h2 : Real.pi * (4 * σ ^ 3 * Y) ≤ πh * (4 * σ ^ 3 * Y) :=
      mul_le_mul_of_nonneg_right hπ (mul_nonneg hc h)
    have h3 : πh * (4 * σ ^ 3 * Y) ≤ πh * (4 * σ ^ 3 * Yb) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hc) (Real.pi_pos.le.trans hπ)
    exact h1.trans (h2.trans (h3.trans hb))

/-- **The energy of the rows from the integer total.** Let every row term `Q i`, `i ≤ Nn`, be
at most `aV i V' i + aG i G' i + aC i C' i + err i`, with the coefficients and the forms as in
`sum_coef_rows_le_opTotal`, and let the errors have the sum at most `Etot`. If
`opTotal … ≤ bound`, `π ≤ πh` and `πh (4 σ³ (bound / (D₁ D₂ D₃) + Etot)) ≤ x²`, then
`4 π σ³ ∑_i Q_i ≤ x²`. -/
theorem four_pi_mul_sum_rows_le_sq {Nn j Dv Dg Dc EV EG EC : ℕ} {AV AG ACh ACl S : ℕ → ℕ}
    {Q aV aG aC V' G' C' err : Fin (Nn + 1) → ℝ} {σ Etot πh x : ℝ} {bound : ℤ} (hσ : 0 ≤ σ)
    (hrow : ∀ i : Fin (Nn + 1), Q i ≤ aV i * V' i + aG i * G' i + aC i * C' i + err i)
    (hDv : 0 < Dv) (hDg : 0 < Dg) (hDc : 0 < Dc) (hEV : 0 < EV) (hEG : 0 < EG) (hEC : 0 < EC)
    (haV0 : ∀ i : Fin (Nn + 1), 0 ≤ aV i) (haV : ∀ i : Fin (Nn + 1), aV i ≤ (AV i : ℝ) / Dv)
    (haG0 : ∀ i : Fin (Nn + 1), 0 ≤ aG i) (haG : ∀ i : Fin (Nn + 1), aG i ≤ (AG i : ℝ) / Dg)
    (haC0 : ∀ i : Fin (Nn + 1), 0 ≤ aC i)
    (haCl : ∀ i : Fin (Nn + 1), (ACl i : ℝ) / Dc ≤ aC i)
    (haCh : ∀ i : Fin (Nn + 1), aC i ≤ (ACh i : ℝ) / Dc)
    (hV : ∀ i : Fin (Nn + 1), V' i ≤ (signedSlot 256 (3 * j) (S i) : ℝ) / EV)
    (hG : ∀ i : Fin (Nn + 1), G' i ≤ (signedSlot 256 (3 * j + 1) (S i) : ℝ) / EG)
    (hC : ∀ i : Fin (Nn + 1), C' i ≤ (signedSlot 256 (3 * j + 2) (S i) : ℝ) / EC)
    (herr : ∑ i : Fin (Nn + 1), err i ≤ Etot) (hπ : Real.pi ≤ πh)
    (hT : opTotal Nn j (Dv * EV) (Dg * EG) (Dc * EC) AV AG ACh ACl S ≤ bound)
    (hb : πh * (4 * σ ^ 3 * ((bound : ℝ) /
      (((Dv * EV : ℕ) : ℝ) * ((Dg * EG : ℕ) : ℝ) * ((Dc * EC : ℕ) : ℝ)) + Etot)) ≤ x ^ 2) :
    4 * Real.pi * σ ^ 3 * ∑ i : Fin (Nn + 1), Q i ≤ x ^ 2 := by
  have hD : (0 : ℝ) < ((Dv * EV : ℕ) : ℝ) * ((Dg * EG : ℕ) : ℝ) * ((Dc * EC : ℕ) : ℝ) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hDv hEV))
      (Nat.cast_pos.mpr (Nat.mul_pos hDg hEG))) (Nat.cast_pos.mpr (Nat.mul_pos hDc hEC))
  have h1 : ∑ i : Fin (Nn + 1), Q i ≤
      ∑ i : Fin (Nn + 1), (aV i * V' i + aG i * G' i + aC i * C' i + err i) :=
    sum_le_sum fun i _ ↦ hrow i
  have h2 : ∑ i : Fin (Nn + 1), (aV i * V' i + aG i * G' i + aC i * C' i + err i) =
      ∑ i : Fin (Nn + 1), (aV i * V' i + aG i * G' i + aC i * C' i) +
        ∑ i : Fin (Nn + 1), err i := by
    rw [sum_add_distrib]
  have h3 := sum_coef_rows_le_opTotal hDv hDg hDc hEV hEG hEC haV0 haV haG0 haG haC0 haCl haCh
    hV hG hC
  have hT' : (opTotal Nn j (Dv * EV) (Dg * EG) (Dc * EC) AV AG ACh ACl S : ℝ) ≤
      (bound : ℝ) := Int.cast_le.mpr hT
  have h4 := div_le_div_of_nonneg_right hT' hD.le
  exact four_pi_mul_le_sq hσ hπ ((h1.trans_eq h2).trans (add_le_add h3 herr))
    (add_le_add h4 le_rfl) hb

section Energy

variable {M L N K : ℕ} (B : DecayingCoefficients M L) (A : CandidateCoefficients N K)
  {p : Fin 3 → TrigPoly2 (2 * N + 2 * M + 6) (2 * K + 2 * L + 1) ℝ}
  {pr : Fin 3 → ℝ → ℕ → ℝ}

/-- **The energy of the operator less a table field from the integer total** (conditional on
the bounds of the rows). For a profile `A` and an even field `B` of one positive scale, a table
`p` with the parities of the velocity tables and the rows `pr`, `Nn ≥ N + 2M + 4` and
`P ≥ 2K + 2L + 1`: if the term of every mesh row is at most
`aV i V' i + aG i G' i + aC i C' i + err i` (the conclusion of `polar_program_row_le`), with the
coefficients and the forms enclosed as in `sum_coef_rows_le_opTotal`, the errors of sum at most
`Etot`, `opTotal … ≤ bound`, `π ≤ πh` and
`πh (4 s³ (bound / (D₁ D₂ D₃) + Etot)) ≤ x²`, then
`∫ ‖L_A φ + ∇π - tableField s p‖² ≤ x²`. -/
theorem integral_sq_fieldOperator_sub_le_sq_of_opTotal (hs : 0 < B.scale)
    (hA : A.scale = B.scale) (hpar : VelocityParity p) (hp : TableRows p pr) {Nn P : ℕ}
    (hN : N + 2 * M + 4 ≤ Nn) (hLP : 2 * K + 2 * L + 1 ≤ P) {j Dv Dg Dc EV EG EC : ℕ}
    {AV AG ACh ACl S : ℕ → ℕ} {aV aG aC V' G' C' err : Fin (Nn + 1) → ℝ} {Etot πh x : ℝ}
    {bound : ℤ}
    (hrow : ∀ i : Fin (Nn + 1), splitTau Nn i * velRowForm B A pr (betaNode Nn i) +
        splitPress 1 Nn i * pressRowForm B (betaNode Nn i) +
        2 * splitMix 1 Nn i * mixRowForm B A pr (betaNode Nn i) ≤
      aV i * V' i + aG i * G' i + aC i * C' i + err i)
    (hDv : 0 < Dv) (hDg : 0 < Dg) (hDc : 0 < Dc) (hEV : 0 < EV) (hEG : 0 < EG) (hEC : 0 < EC)
    (haV0 : ∀ i : Fin (Nn + 1), 0 ≤ aV i) (haV : ∀ i : Fin (Nn + 1), aV i ≤ (AV i : ℝ) / Dv)
    (haG0 : ∀ i : Fin (Nn + 1), 0 ≤ aG i) (haG : ∀ i : Fin (Nn + 1), aG i ≤ (AG i : ℝ) / Dg)
    (haC0 : ∀ i : Fin (Nn + 1), 0 ≤ aC i)
    (haCl : ∀ i : Fin (Nn + 1), (ACl i : ℝ) / Dc ≤ aC i)
    (haCh : ∀ i : Fin (Nn + 1), aC i ≤ (ACh i : ℝ) / Dc)
    (hV : ∀ i : Fin (Nn + 1), V' i ≤ (signedSlot 256 (3 * j) (S i) : ℝ) / EV)
    (hG : ∀ i : Fin (Nn + 1), G' i ≤ (signedSlot 256 (3 * j + 1) (S i) : ℝ) / EG)
    (hC : ∀ i : Fin (Nn + 1), C' i ≤ (signedSlot 256 (3 * j + 2) (S i) : ℝ) / EC)
    (herr : ∑ i : Fin (Nn + 1), err i ≤ Etot) (hπ : Real.pi ≤ πh)
    (hT : opTotal Nn j (Dv * EV) (Dg * EG) (Dc * EC) AV AG ACh ACl S ≤ bound)
    (hb : πh * (4 * B.scale ^ 3 * ((bound : ℝ) /
      (((Dv * EV : ℕ) : ℝ) * ((Dg * EG : ℕ) : ℝ) * ((Dc * EC : ℕ) : ℝ)) + Etot)) ≤ x ^ 2) :
    ∫ y, ‖fieldOperator A B y - tableField B.scale p y‖ ^ 2 ≤ x ^ 2 := by
  rw [integral_sq_fieldOperator_sub_eq_sum_rows B A hs hA hpar hp hN hLP]
  exact four_pi_mul_sum_rows_le_sq hs.le hrow hDv hDg hDc hEV hEG hEC haV0 haV haG0 haG haC0
    haCl haCh hV hG hC herr hπ hT hb

end Energy

end NavierStokes.Nonuniqueness.Exact.InverseResidual
