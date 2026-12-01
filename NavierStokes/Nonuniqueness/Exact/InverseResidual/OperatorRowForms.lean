/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRows

/-!
# The split form of the operator of an even field less a table as a sum over the rows

## Motivation

Level 8 writes the energy of the operator part of a residual less a table field as `4π s³` times
a split form of node values on the grid `β_i = iπ/(2 Nn)`, `θ_n = nπ/(2P)`. For the certificate
of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43): which finite sum of the coefficient
rows at the nodes `β_i` is this split form, with no value at a node `θ_n`?

## The idea

At a node `β_i` the node values are the values at `θ_n` of trigonometric series with known
coefficient rows (`OperatorRows.lean`): the velocity rows `x_k` on the window `2L + 2K + 1` and
the pressure rows `y_0`, `y_1` on the window `2L`. The sum over the nodes `θ_n` with the weights
of the sine rule is exact on products of two such series, because the frequencies of the two
factors have one parity and their sum is at most `2P`. So the sum over `n` of a product of two
series is the moment form of their rows, `∑_{i,j} φ_i ψ_j ν_{i+j-2T}` with the rational moments
`ν_u = 1 / (1 - u²)` of the even frequencies `u` (level 8's `laurentGram`), with the sign `-1`
for two sine series. A pressure row is paired with a velocity row after it is moved to the
window of the velocity rows. The split form is a sum over `n`, `i` and the components of
`τ_i x x + C_i y y + 2 M_i x y`; exchanging the sums gives, for each `β_i`, three moment forms:
`V_i` of the velocity rows, `G_i` of the pressure rows and `C_i` of both.

## Main results

* `splitForm_self_eq_sum_rows` (scope: all weights, all node values, all finite index types):
  the split form of a family with itself is `∑_i (τ_i ∑ w x x + C_i ∑ w y y + 2 M_i ∑ w x y)`.
  The factor of the mixed term is `2`.
* `laurentEval_laurentShift`, `sum_quarterSinWeight_mul_laurentEval_laurentShift` (scope: all
  rows of one parity, all windows `T`, `T + d ≤ P`): the node sum of a series on the window
  `T + d` times a series on the window `T` is the moment form with the second row moved to the
  window `T + d`.
* `velRowForm`, `pressRowForm`, `mixRowForm`, `velRowForm_eq`: the three moment forms of the rows
  at `β`.
* `sum_theta_evVelNodeVal_sq`, `sum_theta_evPressNodeVal_sq`,
  `sum_theta_evVelNodeVal_mul_evPressNodeVal` (scope: all profiles, all even fields with a
  nonzero scale, all tables with rows, all `P ≥ 2K + 2L + 1`): the three sums over the nodes
  `θ_n` are these forms.
* `evSplitForm_eq_sum_rows` (same scope, all `Nn`): the split form of the node values is
  `∑_i (τ_i V_i + press_i G_i + 2 mix_i C_i)`.
* `integral_sq_fieldOperator_sub_eq_sum_rows`,
  `integral_sq_fieldOperator_sub_intermediate_eq_sum_rows` (scope: all profiles and even fields
  of one positive scale, all tables with the velocity parities and rows, all `Nn ≥ N + 2M + 4`,
  `P ≥ 2K + 2L + 1`; the second for the tables with the values of a table of the intermediate
  class): the energy over `ℝ³` of the operator less the table field is `4π s³` times this sum.

## Relations

Uses `FiniteRank.laurentGram`, `sum_quarterSinWeight_mul_laurentEval`
(`Profile/FiniteRank/Odd/EnergyRows.lean`); `EvenResidual.evVelRow`, `evVelRow_shape`
(`EvenResidual/NodeSums.lean`); `evPressRow0_shape`, `evPressRow1_shape`
(`EvenResidual/Shapes.lean`); `Determinant.widenRow`, `laurentCos_widenRow`,
`laurentSin_widenRow` (`Determinant/ResidualLaurent.lean`), `isLaurentSymm_widenRow`,
`isLaurentAnti_widenRow`, `hasLaurentParity_widenRow` (`Determinant/ResidualShapes.lean`);
`Determinant.splitForm` (`Determinant/ResidualSplitBound.lean`), `splitTau`, `splitPress`,
`splitMix` (`Determinant/ResidualSplitNodes.lean`);
`EvenResidual.integral_sq_fieldOperator_sub_eq_evSplitForm` (`EvenResidual/SplitNodes.lean`);
the node values of `OperatorRows.lean`. Level 8 does not state this identity: its kernel pairs
decoded rows with rounded moments and compares node values (`EvenResidual/NodeTheta.lean`,
`GramRows.lean`).

## What stays open

The rows and the weights `splitTau`, `splitPress`, `splitMix` are real numbers. That a kernel
program encloses the three forms and the weights is not here. The moment form is not stated as
an integral over `[0, π/2]`; the certificate does not need it.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 Finset CAS.Analysis
open NavierStokes.SpectralProfile (CandidateCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients tableField VelocityParity
  intermediateTable laurentGram LaurentShape sum_quarterSinWeight_mul_laurentEval)
open NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients (fieldOperator)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)
open NavierStokes.Nonuniqueness.Determinant (betaNode thetaNode splitForm splitTau splitPress
  splitMix widenRow laurentCos_widenRow laurentSin_widenRow isLaurentSymm_widenRow
  isLaurentAnti_widenRow hasLaurentParity_widenRow)
open NavierStokes.Nonuniqueness.EvenResidual

/-! ### The parity of the slots of the three velocity rows -/

/-- The radial velocity row has entries at the odd slots of the window `2L + 2K + 1`. -/
theorem evParity_zero : evParity 0 = 1 := rfl

/-- The polar velocity row has entries at the odd slots of the window `2L + 2K + 1`. -/
theorem evParity_one : evParity 1 = 1 := rfl

/-- The azimuthal velocity row has entries at the even slots of the window `2L + 2K + 1`. -/
theorem evParity_two : evParity 2 = 0 := rfl

/-! ### The split form of a family with itself, row by row -/

section SplitForm

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

/-- **The split form of a family with itself as a sum over the rows.** For all weights and all
node values, `Φ(x, y; x, y) = ∑_i (τ_i ∑_k ∑_n w_n x² + C_i ∑_k ∑_n w_n y² +
2 M_i ∑_k ∑_n w_n x y)`: the sums over the nodes `n` are taken first. The factor of the mixed
term is `2`. -/
theorem splitForm_self_eq_sum_rows (w : ν → ℝ) (τ C M : ι → ℝ) (x y : ν → ι → κ → ℝ) :
    splitForm w τ C M x y x y =
      ∑ i, (τ i * ∑ k, ∑ n, w n * (x n i k * x n i k) +
        C i * ∑ k, ∑ n, w n * (y n i k * y n i k) +
        2 * M i * ∑ k, ∑ n, w n * (x n i k * y n i k)) := by
  have h : ∀ n, w n * ∑ i, ∑ k, (τ i * (x n i k * x n i k) + C i * (y n i k * y n i k) +
        M i * (x n i k * y n i k + x n i k * y n i k)) =
      ∑ i, ∑ k, (τ i * (w n * (x n i k * x n i k)) + C i * (w n * (y n i k * y n i k)) +
        2 * M i * (w n * (x n i k * y n i k))) := fun n ↦ by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  unfold splitForm
  rw [sum_congr rfl fun n _ ↦ h n, sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]

end SplitForm

/-! ### The node sum of two series on two windows -/

/-- A series on the window `T` is the series on the window `T + d` of its row moved up by `d`
slots, for cosine and for sine series. -/
theorem laurentEval_laurentShift (isCos : Bool) (T d : ℕ) (ψ : ℕ → ℝ) (θ : ℝ) :
    laurentEval isCos (T + d) (laurentShift T d ψ) θ = laurentEval isCos T ψ θ := by
  cases isCos
  · exact (laurentSin_widen T d ψ θ).symm
  · exact (laurentCos_widen T d ψ θ).symm

/-- **The sine rule pairs a row on the window `T + d` with a row on the window `T`.** Let `φ`
have entries at the slots of parity `r` only and `ψ` at the slots of parity `s` only, with
`s + d` of the parity `r`, and let `ψ` be symmetric (for cosine series) or antisymmetric (for
sine series) on the window `T`. If `T + d ≤ P`, the sum over the nodes `θ_n = nπ/(2P)` with the
weights of the sine rule of the product of the two series is the moment form of `φ` and of `ψ`
moved to the window `T + d`. Level 8's `sum_quarterSinWeight_mul_laurentEval` is the case
`d = 0`. -/
theorem sum_quarterSinWeight_mul_laurentEval_laurentShift {P T d r s : ℕ} (hP : 0 < P)
    (hT : T + d ≤ P) (isCos : Bool) {φ ψ : ℕ → ℝ} (hφ : HasLaurentParity r φ)
    (hψ : HasLaurentParity s ψ) (hrs : (s + d) % 2 = r) (hshape : LaurentShape isCos T ψ) :
    ∑ n : Fin (P + 1), quarterSinWeight P n *
        (laurentEval isCos (T + d) φ (thetaNode P n) * laurentEval isCos T ψ (thetaNode P n)) =
      laurentGram isCos (T + d) φ (laurentShift T d ψ) := by
  subst hrs
  have hsh : LaurentShape isCos (T + d) (laurentShift T d ψ) := by
    cases isCos
    · exact (show IsLaurentAnti T ψ from hshape).shift d
    · exact (show IsLaurentSymm T ψ from hshape).shift d
  rw [← sum_quarterSinWeight_mul_laurentEval hP hT isCos hφ (hψ.shift d) hsh]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [laurentEval_laurentShift]
  rfl

/-! ### The three moment forms of the rows at a node `β` -/

section Forms

variable {M L N K : ℕ} (B : DecayingCoefficients M L) (A : CandidateCoefficients N K)

/-- The moment form `V` of the velocity rows at `β`: the sum over the three components of the
moment form of the row `evVelRow B A pr k β` with itself on the window `2L + 2K + 1`. At a node
`β_i` it is the sum over the nodes `θ_n` of the sine rule of the squares of the velocity node
values (`sum_theta_evVelNodeVal_sq`). -/
def velRowForm (pr : Fin 3 → ℝ → ℕ → ℝ) (β : ℝ) : ℝ :=
  ∑ k : Fin 3, laurentGram (evIsCos k) (2 * L + 2 * K + 1) (evVelRow B A pr k β)
    (evVelRow B A pr k β)

/-- The moment form `G` of the pressure rows at `β`: the moment forms of `evPressRow0` (cosine)
and of `evPressRow1` (sine) with themselves on the window `2L`. -/
def pressRowForm (β : ℝ) : ℝ :=
  laurentGram true (2 * L) (evPressRow0 B β) (evPressRow0 B β) +
    laurentGram false (2 * L) (evPressRow1 B β) (evPressRow1 B β)

/-- The mixed moment form `C` at `β`: the moment forms of the radial and the polar velocity row
with the pressure rows `evPressRow0`, `evPressRow1` moved to the window `2L + 2K + 1`. The
azimuthal component has no pressure part. -/
def mixRowForm (pr : Fin 3 → ℝ → ℕ → ℝ) (β : ℝ) : ℝ :=
  laurentGram true (2 * L + 2 * K + 1) (evVelRow B A pr 0 β) (widenRow L K (evPressRow0 B β)) +
    laurentGram false (2 * L + 2 * K + 1) (evVelRow B A pr 1 β)
      (widenRow L K (evPressRow1 B β))

/-- The form `V` written out: one cosine form and two sine forms. -/
theorem velRowForm_eq (pr : Fin 3 → ℝ → ℕ → ℝ) (β : ℝ) :
    velRowForm B A pr β =
      laurentGram true (2 * L + 2 * K + 1) (evVelRow B A pr 0 β) (evVelRow B A pr 0 β) +
        laurentGram false (2 * L + 2 * K + 1) (evVelRow B A pr 1 β) (evVelRow B A pr 1 β) +
        laurentGram false (2 * L + 2 * K + 1) (evVelRow B A pr 2 β) (evVelRow B A pr 2 β) := by
  rw [velRowForm, Fin.sum_univ_three, evIsCos_zero, evIsCos_one, evIsCos_two]

/-! ### The sums over the nodes `θ_n` -/

variable {p : Fin 3 → TrigPoly2 (2 * N + 2 * M + 6) (2 * K + 2 * L + 1) ℝ}
  {pr : Fin 3 → ℝ → ℕ → ℝ}

/-- **The `θ` sum of the squares of the velocity node values is the form `V`.** For a field with
a nonzero scale, a table `p` with the rows `pr` and `P ≥ 2K + 2L + 1`, at every node `β_i`. -/
theorem sum_theta_evVelNodeVal_sq (hs : B.scale ≠ 0) (hp : TableRows p pr) {P : ℕ}
    (hLP : 2 * K + 2 * L + 1 ≤ P) (Nn : ℕ) (i : Fin (Nn + 1)) :
    ∑ k : Fin 3, ∑ n : Fin (P + 1), quarterSinWeight P n *
        (evVelNodeVal B A p Nn P n i k * evVelNodeVal B A p Nn P n i k) =
      velRowForm B A pr (betaNode Nn i) := by
  have hP0 : 0 < P := by omega
  have hT : 2 * L + 2 * K + 1 ≤ P := by omega
  unfold velRowForm
  refine sum_congr rfl fun k _ ↦ ?_
  have h := evVelRow_shape B A hp k (betaNode Nn i)
  have hsum := sum_quarterSinWeight_mul_laurentEval hP0 hT (evIsCos k) h.2 h.2 h.1
  rw [← hsum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [evVelNodeVal_eq_laurentEval B A hs hp Nn P n i k]
  rfl

/-- **The `θ` sum of the squares of the pressure node values is the form `G`.** For `P ≥ 2L`,
at every node `β_i`. -/
theorem sum_theta_evPressNodeVal_sq {P : ℕ} (hP : 0 < P) (hLP : 2 * L ≤ P) (Nn : ℕ)
    (i : Fin (Nn + 1)) :
    ∑ k : Fin 3, ∑ n : Fin (P + 1), quarterSinWeight P n *
        (evPressNodeVal B Nn P n i k * evPressNodeVal B Nn P n i k) =
      pressRowForm B (betaNode Nn i) := by
  have h0 := evPressRow0_shape B (betaNode Nn i)
  have h1 := evPressRow1_shape B (betaNode Nn i)
  have e0 := sum_quarterSinWeight_mul_laurentEval hP hLP true h0.2 h0.2
    (show LaurentShape true (2 * L) (evPressRow0 B (betaNode Nn i)) from h0.1)
  have e1 := sum_quarterSinWeight_mul_laurentEval hP hLP false h1.2 h1.2
    (show LaurentShape false (2 * L) (evPressRow1 B (betaNode Nn i)) from h1.1)
  simp only [laurentEval, Bool.cond_true] at e0
  simp only [laurentEval, Bool.cond_false] at e1
  rw [Fin.sum_univ_three, pressRowForm, ← e0, ← e1]
  simp only [evPressNodeVal_zero_eq, evPressNodeVal_one_eq, evPressNodeVal_two_eq, mul_zero,
    sum_const_zero, add_zero]
  rfl

/-- **The `θ` sum of the products of the velocity and the pressure node values is the form
`C`.** For a field with a nonzero scale, a table `p` with the rows `pr` and `P ≥ 2K + 2L + 1`,
at every node `β_i`. -/
theorem sum_theta_evVelNodeVal_mul_evPressNodeVal (hs : B.scale ≠ 0) (hp : TableRows p pr)
    {P : ℕ} (hLP : 2 * K + 2 * L + 1 ≤ P) (Nn : ℕ) (i : Fin (Nn + 1)) :
    ∑ k : Fin 3, ∑ n : Fin (P + 1), quarterSinWeight P n *
        (evVelNodeVal B A p Nn P n i k * evPressNodeVal B Nn P n i k) =
      mixRowForm B A pr (betaNode Nn i) := by
  have hP0 : 0 < P := by omega
  have hT : 2 * L + 2 * K + 1 ≤ P := by omega
  have hx0 : HasLaurentParity 1 (evVelRow B A pr 0 (betaNode Nn i)) := by
    have h := (evVelRow_shape B A hp 0 (betaNode Nn i)).2
    rwa [evParity_zero] at h
  have hx1 : HasLaurentParity 1 (evVelRow B A pr 1 (betaNode Nn i)) := by
    have h := (evVelRow_shape B A hp 1 (betaNode Nn i)).2
    rwa [evParity_one] at h
  have hy0 := evPressRow0_shape B (betaNode Nn i)
  have hy1 := evPressRow1_shape B (betaNode Nn i)
  have hw0 : HasLaurentParity 1 (widenRow L K (evPressRow0 B (betaNode Nn i))) :=
    hasLaurentParity_widenRow hy0.2 (by omega)
  have hw1 : HasLaurentParity 1 (widenRow L K (evPressRow1 B (betaNode Nn i))) :=
    hasLaurentParity_widenRow hy1.2 (by omega)
  have hs0 : LaurentShape true (2 * L + 2 * K + 1)
      (widenRow L K (evPressRow0 B (betaNode Nn i))) :=
    show IsLaurentSymm (2 * L + 2 * K + 1) (widenRow L K (evPressRow0 B (betaNode Nn i))) from
      isLaurentSymm_widenRow hy0.1
  have hs1 : LaurentShape false (2 * L + 2 * K + 1)
      (widenRow L K (evPressRow1 B (betaNode Nn i))) :=
    show IsLaurentAnti (2 * L + 2 * K + 1) (widenRow L K (evPressRow1 B (betaNode Nn i))) from
      isLaurentAnti_widenRow hy1.1
  have e0 := sum_quarterSinWeight_mul_laurentEval hP0 hT true hx0 hw0 hs0
  have e1 := sum_quarterSinWeight_mul_laurentEval hP0 hT false hx1 hw1 hs1
  simp only [laurentEval, Bool.cond_true, laurentCos_widenRow] at e0
  simp only [laurentEval, Bool.cond_false, laurentSin_widenRow] at e1
  rw [Fin.sum_univ_three, mixRowForm, ← e0, ← e1]
  simp only [evVelNodeVal_zero_eq B A hs hp, evVelNodeVal_one_eq B A hs hp,
    evPressNodeVal_zero_eq, evPressNodeVal_one_eq, evPressNodeVal_two_eq, mul_zero,
    sum_const_zero, add_zero]
  rfl

/-! ### The split form and the energy -/

/-- **The split form of the node values as a sum over the rows.** For a field with a nonzero
scale, a table `p` with the rows `pr`, `P ≥ 2K + 2L + 1` and every `Nn`, the split form of the
node values of the velocity tables less `p` and of the quotient pressure tables is
`∑_i (τ_i V_i + press_i G_i + 2 mix_i C_i)`, with the three moment forms of the rows at
`β_i = iπ/(2 Nn)`. No value at a node `θ_n` is left. -/
theorem evSplitForm_eq_sum_rows (hs : B.scale ≠ 0) (hp : TableRows p pr) {P : ℕ}
    (hLP : 2 * K + 2 * L + 1 ≤ P) (Nn : ℕ) :
    splitForm (fun n : Fin (P + 1) ↦ quarterSinWeight P n) (splitTau Nn) (splitPress 1 Nn)
        (splitMix 1 Nn) (evVelNodeVal B A p Nn P) (evPressNodeVal B Nn P)
        (evVelNodeVal B A p Nn P) (evPressNodeVal B Nn P) =
      ∑ i : Fin (Nn + 1), (splitTau Nn i * velRowForm B A pr (betaNode Nn i) +
        splitPress 1 Nn i * pressRowForm B (betaNode Nn i) +
        2 * splitMix 1 Nn i * mixRowForm B A pr (betaNode Nn i)) := by
  have hP0 : 0 < P := by omega
  have hL : 2 * L ≤ P := by omega
  rw [splitForm_self_eq_sum_rows]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_theta_evVelNodeVal_sq B A hs hp hLP Nn i, sum_theta_evPressNodeVal_sq B hP0 hL Nn i,
    sum_theta_evVelNodeVal_mul_evPressNodeVal B A hs hp hLP Nn i]

/-- **The energy of the operator less a table field as a sum over the rows.** For a profile `A`
and an even field `B` of one positive scale `s`, a table `p` with the parities of the velocity
tables and the rows `pr`, `Nn ≥ N + 2M + 4` and `P ≥ 2K + 2L + 1`:
`∫ ‖L_A φ + ∇π - tableField s p‖² = 4π s³ ∑_i (τ_i V_i + press_i G_i + 2 mix_i C_i)`, with the
three moment forms of the coefficient rows at `β_i = iπ/(2 Nn)`. -/
theorem integral_sq_fieldOperator_sub_eq_sum_rows (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hpar : VelocityParity p) (hp : TableRows p pr) {Nn P : ℕ} (hN : N + 2 * M + 4 ≤ Nn)
    (hLP : 2 * K + 2 * L + 1 ≤ P) :
    ∫ x, ‖fieldOperator A B x - tableField B.scale p x‖ ^ 2 =
      4 * Real.pi * B.scale ^ 3 *
        ∑ i : Fin (Nn + 1), (splitTau Nn i * velRowForm B A pr (betaNode Nn i) +
          splitPress 1 Nn i * pressRowForm B (betaNode Nn i) +
          2 * splitMix 1 Nn i * mixRowForm B A pr (betaNode Nn i)) := by
  rw [integral_sq_fieldOperator_sub_eq_evSplitForm hs hA hpar hN hLP,
    evSplitForm_eq_sum_rows B A hs.ne' hp hLP Nn]

/-- **The energy of the operator less a table of the intermediate class as a sum over the
rows.** The same statement for a table `p` with the parities of the velocity tables and, at
every point, the values of `intermediateTable c`, where the angular length of `c` is the angular
length `L` of the field: the rows of the table are `tableLaurentRow c`. -/
theorem integral_sq_fieldOperator_sub_intermediate_eq_sum_rows {Kt : ℕ}
    (c : Fin 3 → Fin (Kt + 1) → Fin L → ℝ) (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hpar : VelocityParity p)
    (hp : ∀ k β θ, (p k).eval β θ = (intermediateTable c k).eval β θ) {Nn P : ℕ}
    (hN : N + 2 * M + 4 ≤ Nn) (hLP : 2 * K + 2 * L + 1 ≤ P) :
    ∫ x, ‖fieldOperator A B x - tableField B.scale p x‖ ^ 2 =
      4 * Real.pi * B.scale ^ 3 *
        ∑ i : Fin (Nn + 1),
          (splitTau Nn i * velRowForm B A (tableLaurentRow c) (betaNode Nn i) +
            splitPress 1 Nn i * pressRowForm B (betaNode Nn i) +
            2 * splitMix 1 Nn i * mixRowForm B A (tableLaurentRow c) (betaNode Nn i)) :=
  integral_sq_fieldOperator_sub_eq_sum_rows B A hs hA hpar
    (tableRows_of_eval_intermediateTable c hp) hN hLP

end Forms

end NavierStokes.Nonuniqueness.Exact.InverseResidual
