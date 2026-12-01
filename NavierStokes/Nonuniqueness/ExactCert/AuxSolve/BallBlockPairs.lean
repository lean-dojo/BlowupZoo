/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.NodeEnclosure
public import NavierStokes.Nonuniqueness.Exact.AuxSolve.BallPairing
public import NavierStokes.Nonuniqueness.Exact.OddBall.Columns
public import NavierStokes.Nonuniqueness.Determinant.OddBallRowsSpec
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.TableFieldMeridian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The block of the solve on the ball: the pairs that give the pairing of a field with `Q ψ̄_j`

## Motivation

The residual of the solve of the trial of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
pp. 39 and 43) needs the 25 numbers `⟨T⁰, q_j⟩`, and `∫ ⟨g, q_j⟩ = (λ̄_j)⁻¹ ∫_Ω ⟨Q ψ̄_j, g⟩` on the
ball `Ω` of radius `32` (`Exact/AuxSolve/BallPairing.lean`). The node kernel of the ball family
of the odd residual columns pairs, in its block `0`, the columns `T_a + Q ψ̄_a`, `a < 25`, and
the fields `Q ψ̄_0`, …, `Q ψ̄_4`, for any table fields `T_a` (`OddBall.blockOut_rescaled_cs`).
Which pairs of that kernel give the pairing of one field `G` with `Q ψ̄_j`, and what does the
node theorem of the block say when only one column has a table?

## The idea

Put `G` at the column `0` and nothing at the others: `T_0 = G`, `T_a = 0` for `a ≥ 1`. The
entries of the block are then `X_0 = G + Q ψ̄_0`, `X_k = Q ψ̄_k` for `1 ≤ k ≤ 24`, and
`X_25 = Q ψ̄_0`. So the field `Q ψ̄_j` is the entry `e_j = j` for `j ≥ 1` and the entry
`e_0 = 25`, and for every `j < 25`, at every point,

`⟨X_0, X_{e_j}⟩ - ⟨X_{e_j}, X_25⟩ = ⟨G + Q ψ̄_0, Q ψ̄_j⟩ - ⟨Q ψ̄_j, Q ψ̄_0⟩ = ⟨Q ψ̄_j, G⟩`.

The two pairs are `(0, j)` and `(j, 25)` for `j ≥ 1`, and `(0, 25)` and `(25, 25)` for `j = 0`.
On the ball both pairings are integrable for `G` in `L²`, so the integral of `⟨Q ψ̄_j, G⟩` is
the difference of the integrals of two pairs of entries of the block.

At a node the kernel gives every pair of entries within a Cauchy-Schwarz bound. The statement
about a node of a block takes the coefficients, the exact tables, the errors and the bounds of
the 25 columns as families over the columns; here every family is one object at the column
`0` and zero elsewhere, and the zero rows are a table with the exact table `0`.

## Main results

* `columnZero x` (definition; all types with a zero): the family over the columns that is `x`
  at the column `0` and zero elsewhere, with `columnZero_eq_single`: it is Mathlib's
  `Pi.single 0 x`. `solveColumns G`, `solveEntry j` (definitions).
* `blockField_solveColumns_zero`, `blockField_solveColumns_entry`,
  `blockField_solveColumns_last` (all fields `G`, all points): the entries `0`, `e_j` and `25`.
* `inner_blockField_sub_inner_blockField` (all `G`, `j < 25`, all points): the identity above.
* `setIntegral_inner_Q_oddPsiFun_eq_sub` (all `G` in `L²`, all `j < 25`): the integral over the
  ball of `⟨Q ψ̄_j, G⟩` is the difference of the integrals of the two pairs of entries.
* `solveBlockOut_rescaled_cs` (one example, the November `Q` and modes; all nodes `0 < u ≤ v`
  with a passed guard of the entry rows, all scales `s ≤ 126`, stored rows `tabs`, fields `G`,
  tables of the column `0` and bounds; the facts about the stored rows and the flag are
  hypotheses): the statement of `OddBall.blockOut_rescaled_cs` for the block `0` with one
  table, in the units of the fields, for all pairs of entries.
* `blockRho_columnZero_zero`, `blockRho_columnZero_of_pos` (all errors and bounds): the
  pointwise error of the rows of the column `0` and of every other entry.
* `neg_weight_mul_eval_ballBeta_eq` (all fields known through tables at the scale `22`, all
  nodes `u, v > 0`, all `σ`): minus `σ cos² β / sin β` times the tables is the exact table of
  the column `0` that the node theorem asks for.

## Relations

`OddBall.blockOut_rescaled_cs`, `entryRowErr` (`ExactCert/OddBall/NodeEnclosure.lean`);
`blockField`, `blockField_of_lt`, `blockField_add`, `blockRho`, `blockRho_of_lt`,
`blockRho_of_le` (`ExactCert/OddBall/ColumnNode.lean`); `IsWideTable`, `WideTableNear`,
`isWideTable_zero`, `wideTableNear_zero` (`Exact/OddBall/FieldNode.lean`); `storedTable`,
`blockOut` (`ExactCert/OddBall/Programs.lean`); `Expansion.memLp_two_operator_apply`,
`November.continuous_oddPsiFun` (`Exact/Forcing/CrossTarget.lean`); level 8's `tableRowErr`,
`ballBeta`; PDEAtlas's `MeasureTheory.integrable_inner_of_memLp_two`, the staged `IsTableField`
and `IsTableField.inner_frame_point`
(`Upstream/PDEAtlas/CoordinateSystems/Spherical/TableFieldMeridian.lean`), with
`OddBall.arctan_node_div_eq_ballBeta` (`Exact/OddBall/Columns.lean`) for the compactified
radius of a node. The statements are general in the stored rows and the table;
`ExactCert/AuxSolve/BallBlock.lean` gives the stored rows and the table of `T⁰` from the two
checks of a node, and `ExactCert/AuxSolve/BallPairingRule.lean` turns the integral of
`setIntegral_inner_Q_oddPsiFun_eq_sub` into the pairing with `q_j`, by
`November.integral_inner_qOdd_eq_setIntegral` (`Exact/AuxSolve/BallPairing.lean`).
`OddBall.inner_frame_columnTableField_point` (`Exact/OddBall/Columns.lean`) is the twin of
`neg_weight_mul_eval_ballBeta_eq` for the table part of a residual column, with the weight
`cos² β / sin β` and no sign.

## What stays open

The facts about the table of the column `0` and the stored rows (`hget`, `IsWideTable`,
`WideTableNear`), the guard of the entry rows and the flag are hypotheses here. No node is
checked and no sum over the nodes is taken. The difference of the two pairs of a mode at one
node, as one statement about the angular integral of `⟨Q ψ̄_j, G⟩`, is not stated: the two
pairs are subtracted on the ball.
-/

@[expose] public noncomputable section

open Real CAS.Numerics MeasureTheory Metric
open PDE.Analysis (TrigPoly2)
open PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.OddBall
open NavierStokes.Nonuniqueness.Determinant (ballBeta)
open NavierStokes.Nonuniqueness.Exact.November (oddRowError oddPsiFun compensation Q
  radialDirichlet_compensation continuous_oddPsiFun)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

/-! ### A family over the columns that lives at the column `0` -/

/-- **The family over the columns that is `x` at the column `0` and zero at the others.** The
node theorem of a block takes the coefficients, the exact tables, the errors and the bounds of
the 25 columns as families; the block of the solve has one table. -/
def columnZero {α : Type*} [Zero α] (x : α) : ℕ → α
  | 0 => x
  | _ + 1 => 0

/-- At the column `0` the family is `x`. -/
theorem columnZero_zero {α : Type*} [Zero α] (x : α) : columnZero x 0 = x :=
  rfl

/-- At a column other than `0` the family is zero. -/
theorem columnZero_of_ne {α : Type*} [Zero α] (x : α) {a : ℕ} (ha : a ≠ 0) :
    columnZero x a = 0 := by
  cases a with
  | zero => exact absurd rfl ha
  | succ _ => rfl

/-- **The family is Mathlib's `Pi.single 0 x`.** It is written by cases on the column here, so
that its values at `0` and at `n + 1` hold by definition, which the proofs of this folder
use. -/
theorem columnZero_eq_single {α : Type*} [Zero α] (x : α) :
    columnZero x = Pi.single (0 : ℕ) x := by
  funext a
  cases a <;> simp [columnZero]

/-- The rows of a table at the column `0` and zero rows at the others are tables on the window
`399`, at every column. -/
theorem isWideTable_columnZero {tc₀ : Fin 3 → Bool → ℕ → ℤ} (h : IsWideTable tc₀) (a : ℕ) :
    IsWideTable (columnZero tc₀ a) := by
  cases a with
  | zero => exact h
  | succ _ => exact isWideTable_zero

/-- The rows of a table near an exact table at the column `0`, and the zero rows with the exact
table `0`, the error `0` and the bound `0` at the others. -/
theorem wideTableNear_columnZero {tc₀ : Fin 3 → Bool → ℕ → ℤ} {ta₀ : Fin 3 → ℝ → ℝ}
    {εt₀ τ₀ : ℝ} (h : WideTableNear tc₀ ta₀ εt₀ τ₀) (a : ℕ) :
    WideTableNear (columnZero tc₀ a) (columnZero ta₀ a) (columnZero εt₀ a) (columnZero τ₀ a) := by
  cases a with
  | zero => exact h
  | succ _ => exact wideTableNear_zero

/-! ### The fields of the block of the solve -/

/-- **The table fields of the 25 columns of the block of the solve**, for a field `G`: `G` at
the column `0` and the zero field at the others. -/
def solveColumns (G : ℝ^3 → ℝ^3) (a : Fin 25) : ℝ^3 → ℝ^3 := columnZero G a

/-- The table field of the column `0` is `G`. -/
theorem solveColumns_zero (G : ℝ^3 → ℝ^3) : solveColumns G 0 = G :=
  rfl

/-- The table field of a column other than `0` is zero. -/
theorem solveColumns_of_ne (G : ℝ^3 → ℝ^3) {a : Fin 25} (ha : (a : ℕ) ≠ 0) :
    solveColumns G a = 0 :=
  columnZero_of_ne G ha

/-- **The exact tables of the 25 columns against their table fields.** If the exact table of the
column `0` is minus `σ` times the frame components of `G` on the meridian of the node
`r = 32 u / v`, then the family `columnZero ta₀` is minus `σ` times the frame components of the
fields `solveColumns G`: the hypothesis `hfield` of the node theorem of a block
(`OddBall.blockOut_cs`, and `OddBall.blockOut_rescaled_cs` at `σ = (2^s)⁻¹`). -/
theorem columnZero_table_eq {u v : ℕ} {σ : ℝ} {G : ℝ^3 → ℝ^3} {ta₀ : Fin 3 → ℝ → ℝ}
    (hfield : ∀ i : Fin 3, ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      ta₀ i θ = -σ * ⟪frame θ 0 i, G (point (32 * u / v) θ 0)⟫)
    (a : Fin 25) (i : Fin 3) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) π) :
    columnZero ta₀ a i θ = -σ * ⟪frame θ 0 i, solveColumns G a (point (32 * u / v) θ 0)⟫ := by
  obtain ⟨n, hn⟩ := a
  cases n with
  | zero => exact hfield i θ hθ
  | succ _ =>
    have h0 : (0 : ℝ) = -σ * ⟪frame θ 0 i, (0 : ℝ^3)⟫ := by rw [inner_zero_right, mul_zero]
    exact h0

/-- **The entry of the list of the block `0` whose field is `Q ψ̄_j`**: the column `j` for
`j ≥ 1`, which has the zero table, and the entry `25` for `j = 0`, because the column `0`
carries the table. -/
def solveEntry (j : Fin 25) : ℕ := if (j : ℕ) = 0 then 25 else j

/-- The entry of the mode `0` is `25`. -/
theorem solveEntry_zero : solveEntry 0 = 25 :=
  rfl

/-- The entry of a mode is not the column `0`. -/
theorem solveEntry_pos (j : Fin 25) : 0 < solveEntry j := by
  by_cases h : (j : ℕ) = 0
  · exact lt_of_lt_of_eq (by norm_num) (ite_eq_left h).symm
  · exact lt_of_lt_of_eq (Nat.pos_of_ne_zero h) (ite_eq_right h).symm

/-- The entry of a mode is at most `25`. -/
theorem solveEntry_le (j : Fin 25) : solveEntry j ≤ 25 := by
  by_cases h : (j : ℕ) = 0
  · exact le_of_eq (ite_eq_left h)
  · exact le_of_eq_of_le (ite_eq_right h) j.isLt.le

/-- **The entry `0` of the block of the solve is `G + Q ψ̄_0`**, at every point. -/
theorem blockField_solveColumns_zero (G : ℝ^3 → ℝ^3) (y : ℝ^3) :
    blockField (solveColumns G) 0 0 y = G y + Q y (oddPsiFun 0 y) := by
  have hlt : (0 : ℕ) < 25 := by norm_num
  have h := blockField_of_lt (solveColumns G) 0 hlt y
  have h0 : (⟨0, hlt⟩ : Fin 25) = 0 := rfl
  rw [h0, solveColumns_zero] at h
  exact h

/-- **The entry `solveEntry j` of the block of the solve is `Q ψ̄_j`**, for every `j < 25` and
at every point: for `j ≥ 1` it is the column `j`, whose table field is zero, and for `j = 0`
the entry `25`, the first of the five fields without tables. -/
theorem blockField_solveColumns_entry (G : ℝ^3 → ℝ^3) (j : Fin 25) (y : ℝ^3) :
    blockField (solveColumns G) 0 (solveEntry j) y = Q y (oddPsiFun j y) := by
  by_cases hj : (j : ℕ) = 0
  · have hlt : 5 * 0 + 0 < 25 := by norm_num
    have hj0 : j = ⟨5 * 0 + 0, hlt⟩ := Fin.ext hj
    have h := blockField_add (solveColumns G) hlt y
    rw [solveEntry, ite_eq_left hj, hj0]
    exact h
  · have h := blockField_of_lt (solveColumns G) 0 j.isLt y
    rw [Fin.eta, solveColumns_of_ne G hj, Pi.zero_apply, zero_add] at h
    rw [solveEntry, ite_eq_right hj]
    exact h

/-- **The entry `25` of the block of the solve is `Q ψ̄_0`**, at every point. -/
theorem blockField_solveColumns_last (G : ℝ^3 → ℝ^3) (y : ℝ^3) :
    blockField (solveColumns G) 0 25 y = Q y (oddPsiFun 0 y) := by
  have h := blockField_solveColumns_entry G 0 y
  rw [solveEntry_zero] at h
  exact h

/-- **The pairing of `Q ψ̄_j` with `G` from two pairs of entries of the block.** For every field
`G`, every `j < 25` and every point `y`, with the entries `X_k = blockField (solveColumns G) 0 k`
and `e = solveEntry j`:

`⟨X_0, X_e⟩ - ⟨X_e, X_25⟩ = ⟨Q ψ̄_j, G⟩`.

The first pair is `⟨G + Q ψ̄_0, Q ψ̄_j⟩` and the second `⟨Q ψ̄_j, Q ψ̄_0⟩`. The pairs are
`(0, j)`, `(j, 25)` for `j ≥ 1` and `(0, 25)`, `(25, 25)` for `j = 0`. -/
theorem inner_blockField_sub_inner_blockField (G : ℝ^3 → ℝ^3) (j : Fin 25) (y : ℝ^3) :
    ⟪blockField (solveColumns G) 0 0 y, blockField (solveColumns G) 0 (solveEntry j) y⟫ -
        ⟪blockField (solveColumns G) 0 (solveEntry j) y, blockField (solveColumns G) 0 25 y⟫ =
      ⟪Q y (oddPsiFun j y), G y⟫ := by
  have h1 := real_inner_comm (Q y (oddPsiFun 0 y)) (Q y (oddPsiFun j y))
  have h2 := real_inner_comm (G y) (Q y (oddPsiFun j y))
  rw [blockField_solveColumns_zero, blockField_solveColumns_entry,
    blockField_solveColumns_last, inner_add_left]
  linarith [h1, h2]

/-! ### The integral over the ball -/

/-- **The integral over the ball of `⟨Q ψ̄_j, G⟩` is the difference of the integrals of two
pairs of entries of the block**, for every square integrable field `G` and every `j < 25`:

`∫_Ω ⟨Q ψ̄_j, G⟩ = ∫_Ω ⟨X_0, X_e⟩ - ∫_Ω ⟨X_e, X_25⟩`, `Ω = B(0, 32)`, `e = solveEntry j`.

Both pairings are integrable on the ball: `G` is square integrable, and `Q ψ̄_k` is bounded and
measurable there. -/
theorem setIntegral_inner_Q_oddPsiFun_eq_sub (j : Fin 25) {G : ℝ^3 → ℝ^3}
    (hG : MemLp G 2 volume) :
    ∫ y in ball (0 : ℝ^3) 32, ⟪Q y (oddPsiFun j y), G y⟫ =
      (∫ y in ball (0 : ℝ^3) 32,
          ⟪blockField (solveColumns G) 0 0 y, blockField (solveColumns G) 0 (solveEntry j) y⟫) -
        ∫ y in ball (0 : ℝ^3) 32,
          ⟪blockField (solveColumns G) 0 (solveEntry j) y, blockField (solveColumns G) 0 25 y⟫ := by
  have hQ : ∀ a : Fin 25, MemLp (fun y ↦ Q y (oddPsiFun a y)) 2
      (volume.restrict (ball (0 : ℝ^3) 32)) := fun a ↦
    compensation.memLp_two_operator_apply radialDirichlet_compensation (R₀ := 32) (by norm_num)
      (continuous_oddPsiFun a) 32
  have m0 : MemLp (blockField (solveColumns G) 0 0) 2 (volume.restrict (ball (0 : ℝ^3) 32)) := by
    have e : blockField (solveColumns G) 0 0 = fun y ↦ G y + Q y (oddPsiFun 0 y) :=
      funext fun y ↦ blockField_solveColumns_zero G y
    rw [e]
    exact (hG.restrict _).add (hQ 0)
  have me : MemLp (blockField (solveColumns G) 0 (solveEntry j)) 2
      (volume.restrict (ball (0 : ℝ^3) 32)) := by
    have e : blockField (solveColumns G) 0 (solveEntry j) = fun y ↦ Q y (oddPsiFun j y) :=
      funext fun y ↦ blockField_solveColumns_entry G j y
    rw [e]
    exact hQ j
  have m25 : MemLp (blockField (solveColumns G) 0 25) 2
      (volume.restrict (ball (0 : ℝ^3) 32)) := by
    have e : blockField (solveColumns G) 0 25 = fun y ↦ Q y (oddPsiFun 0 y) :=
      funext fun y ↦ blockField_solveColumns_last G y
    rw [e]
    exact hQ 0
  have hint1 : Integrable (fun y ↦ ⟪blockField (solveColumns G) 0 0 y,
      blockField (solveColumns G) 0 (solveEntry j) y⟫) (volume.restrict (ball (0 : ℝ^3) 32)) :=
    integrable_inner_of_memLp_two m0 me
  have hint2 : Integrable (fun y ↦ ⟪blockField (solveColumns G) 0 (solveEntry j) y,
      blockField (solveColumns G) 0 25 y⟫) (volume.restrict (ball (0 : ℝ^3) 32)) :=
    integrable_inner_of_memLp_two me m25
  rw [← integral_sub hint1 hint2]
  exact setIntegral_congr_fun measurableSet_ball fun y _ ↦
    (inner_blockField_sub_inner_blockField G j y).symm

/-! ### The node of the block -/

/-- **The kernel of the block of the solve at a node, at every scale, in the units of the
fields.** Let `r = 32 u / v` with `0 < u ≤ v`, let `s ≤ 126` be a scale, and let the guard
`entryRowsOk u v` of the unscaled entry rows pass. Let the stored rows `tabs` hold, at the
column `0`, the packed rows of a table `tc₀` on the window `399` whose field is within `εt₀`
of a continuous exact table `ta₀` bounded by `τ₀`, and zero rows at the columns `1` to `24`;
and let `ta₀` be minus `2^(-s)` times the frame components of a field `G` on the meridian of
the node. If the flag of `blockOut u v s tabs 0` is `1`, then for two entries `a ≤ b < 30` the
value `K_ab` of the pair, times `4^s`, is within
`4^s RE + √6 (2^s ρ_b √(4^s K_aa + 4^s RE) + 2^s ρ_a √(4^s K_bb + 4^s RE)) + 6 (2^s ρ_a) (2^s ρ_b)`
of `2π ∫₀^π ⟨X_a, X_b⟩(point r θ 0) sin θ dθ`; `4^s K_aa + 4^s RE` and `4^s K_bb + 4^s RE` are
nonnegative; and `4^s |K_ab| ≤ 4^s (6 · 4² + RE)`. Here `X_k = blockField (solveColumns G) 0 k`,
`RE = sectorQRE 4` and `ρ_k = blockRho (entryRowErr s) (columnZero εt₀) (columnZero τ₀) k`. It
is `OddBall.blockOut_rescaled_cs` for the block `0` and the families that live at the column
`0`. -/
theorem solveBlockOut_rescaled_cs {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) {s : ℕ} (hs : s ≤ 126)
    (hok : entryRowsOk u v = true) {tabs : ℕ → ℕ} {G : ℝ^3 → ℝ^3}
    {tc₀ : Fin 3 → Bool → ℕ → ℤ} {ta₀ : Fin 3 → ℝ → ℝ} {εt₀ τ₀ : ℝ}
    (hget : ∀ a < 25, ∀ i τ',
      (storedTable (tabs (a / 5)) (a % 5)).get i τ' = zPack 128 799 (columnZero tc₀ a i τ'))
    (hwide : IsWideTable tc₀) (hnear : WideTableNear tc₀ ta₀ εt₀ τ₀)
    (hfield : ∀ i : Fin 3, ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      ta₀ i θ = -(2 ^ s)⁻¹ * ⟪frame θ 0 i, G (point (32 * u / v) θ 0)⟫)
    (hflag : slot 128 930 (blockOut u v s tabs 0) = 1) {a b : ℕ} (hab : a ≤ b) (hb : b < 30) :
    |(4 : ℝ) ^ s * tabPairValue 30 (blockOut u v s tabs 0) a b -
        2 * π * ∫ θ in (0 : ℝ)..π,
          ⟪blockField (solveColumns G) 0 a (point (32 * u / v) θ 0),
            blockField (solveColumns G) 0 b (point (32 * u / v) θ 0)⟫ * sin θ| ≤
      4 ^ s * sectorQRE 4 + √6 *
          (2 ^ s * blockRho (entryRowErr s) (columnZero εt₀) (columnZero τ₀) b *
            √(4 ^ s * tabPairValue 30 (blockOut u v s tabs 0) a a + 4 ^ s * sectorQRE 4) +
          2 ^ s * blockRho (entryRowErr s) (columnZero εt₀) (columnZero τ₀) a *
            √(4 ^ s * tabPairValue 30 (blockOut u v s tabs 0) b b + 4 ^ s * sectorQRE 4)) +
        6 * (2 ^ s * blockRho (entryRowErr s) (columnZero εt₀) (columnZero τ₀) a) *
          (2 ^ s * blockRho (entryRowErr s) (columnZero εt₀) (columnZero τ₀) b) ∧
    0 ≤ 4 ^ s * tabPairValue 30 (blockOut u v s tabs 0) a a + 4 ^ s * sectorQRE 4 ∧
    0 ≤ 4 ^ s * tabPairValue 30 (blockOut u v s tabs 0) b b + 4 ^ s * sectorQRE 4 ∧
    |4 ^ s * tabPairValue 30 (blockOut u v s tabs 0) a b| ≤
      4 ^ s * (6 * 4 ^ 2 + sectorQRE 4) :=
  blockOut_rescaled_cs hu huv hs hok (g := 0) (by norm_num) (T := solveColumns G) hget
    (fun a _ ↦ isWideTable_columnZero hwide a) (fun a _ ↦ wideTableNear_columnZero hnear a)
    (columnZero_table_eq hfield) hflag hab hb

/-- The pointwise error of the rows of the column `0` of the block of the solve: that of a
column with the error `εt₀` and the bound `τ₀` of its table. -/
theorem blockRho_columnZero_zero (εQ εt₀ τ₀ : ℝ) :
    blockRho εQ (columnZero εt₀) (columnZero τ₀) 0 = tableRowErr εQ oddRowError εt₀ 2 12 τ₀ :=
  blockRho_of_lt εQ (columnZero εt₀) (columnZero τ₀) (by norm_num)

/-- The pointwise error of the rows of every other entry of the block of the solve: that of a
field without a table, for the zero columns `1` to `24` as for the entries from `25` on. -/
theorem blockRho_columnZero_of_pos (εQ εt₀ τ₀ : ℝ) {k : ℕ} (hk : 0 < k) :
    blockRho εQ (columnZero εt₀) (columnZero τ₀) k = tableRowErr εQ oddRowError 0 2 12 0 := by
  by_cases h : k < 25
  · rw [blockRho_of_lt εQ (columnZero εt₀) (columnZero τ₀) h, columnZero_of_ne εt₀ hk.ne',
      columnZero_of_ne τ₀ hk.ne']
  · exact blockRho_of_le εQ (columnZero εt₀) (columnZero τ₀) (Nat.le_of_not_lt h)

/-! ### The exact table of the column `0` for a field known through tables -/

/-- **The exact table of a field known through tables, at a node of the ball.** Let `F` be
known through the tables `p` at the scale `22`, and let `β = ballBeta u v` be the compactified
radius of the node `r = 32 u / v`, `u, v > 0`. Then for every `σ`, every weight
`w = σ cos² β / sin β`, every component `i` and every `0 < θ < π`,

`-(w · p_i(β, θ)) = -σ ⟨e_i, F(point r θ 0)⟩`.

So the function on the left is an exact table of the column `0` for `G = F` in the sense of
`solveBlockOut_rescaled_cs`: minus the weight times the tables. The weight is a variable with an
equation, so that the form `cos² β / sin β / 2^s` of the weight of the table program and the
form `(2^s)⁻¹ · (cos² β / sin β)` are both covered. The frame component of `F` at the radius
`r` is `cos² β / sin β` times the table at `β = arctan (r / 22)`
(`IsTableField.inner_frame_point`), and that angle is `ballBeta u v`. -/
theorem neg_weight_mul_eval_ballBeta_eq {e₀ eπ : Fin 3 → Bool} {F : ℝ^3 → ℝ^3} {Nβ Nθ : ℕ}
    {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ} (hF : IsTableField 22 e₀ eπ F p) {u v : ℕ} (hu : 0 < u)
    (hv : 0 < v) {w σ : ℝ} (hw : w = σ * (cos (ballBeta u v) ^ 2 / sin (ballBeta u v)))
    (i : Fin 3) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) π) :
    -(w * (p i).eval (ballBeta u v) θ) =
      -σ * ⟪frame θ 0 i, F (point (32 * u / v) θ 0)⟫ := by
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hr : (0 : ℝ) < 32 * u / v := by positivity
  have h := hF.inner_frame_point (by norm_num) hr hθ 0 i
  rw [arctan_node_div_eq_ballBeta u v] at h
  rw [hw, h]
  ring

end NavierStokes.Nonuniqueness.Exact.AuxSolve
