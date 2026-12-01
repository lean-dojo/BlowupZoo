/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.PeriodSums
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.ColumnRows
import FloatLib.Tactic.Interval

/-!
# The norms off the ball of the odd residual columns, below sums over the nodes

## Motivation

(4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs an upper bound of the 25
numbers `∫_{|x| ≥ 32} |T_i|²` of the table parts of the raw residual columns. The node tests
of `NodeCheck.lean` compare, at every node of the mesh `2008`, the form `⟨T_i, T_i⟩` of the
rows of `T_i^raw = R_i - μ_i v_raw` (the stored eigenfunction, not normalized) with a stored
number. What do passed tests at all 8032 nodes say about `∫_{|x| ≥ 32} |T_i^raw|²`?

## The idea

The rule in `β` on the complement of the ball of radius `22 tan β₀` is exact for these tables
(`4016 > 2007 + 2007`), with the weights `intervalPeriodWeight 4016 β₀ (π/2)`. The radius `32`
is `22 tan (arctan (32/22))`, and `arctan (32/22)` is not a node of the mesh. The node
`β₁ = 1238 π / 4016` lies just below it: `tan β₁ ≤ 16 / 11`, so the ball of radius `22 tan β₁`
is inside the ball of radius `32`. The integrand `|T|²` is not negative, so the integral off
the ball of radius `32` is at most the integral off the smaller ball, and that one is `4π · 22³`
times the sum over the nodes with the weights of `[β₁, π/2]`, an interval between two nodes.
In floating point `22 tan β₁ = 31.9959`, and the shell between the two radii adds `6 · 10⁻¹¹`
to the largest of the 25 numbers, `4.6449 · 10⁻⁷`.

The rest is as for the pairings (`PeriodSums.lean`). The rows of the columns are near the rows
of their tables, with the stored cap of the node. The form of the node lies between the two
integer ends of its stored number. So the sum is over the weight of the node times a number
`I_a` within the radius of the node of an integer over the scale of the forms between the two
stored ends. The radius is charged node by node, with the stored cap of the node: the weights
do not vanish below `β₁`, where the rows are large, and one radius for all nodes would be too
large.

## Main results

One example, the November data at the mesh `2008`; all stored values `S a` that pass.

* `pairForm_columnRows_mem_of_fieldsCheck`: the form `⟨T_j, T_j⟩` of a node between
  `columnLow` and `columnHigh`.
* `columnRadius ε cap`: the radius of a node, `3 (2 ε s + 2 ε² + η s²)` with
  `s = cap / (22² · 2^222)` and `η = 2^-81`.
* `tan_exteriorNode_le` (one number): `tan (1238 π / 4016) ≤ 16 / 11`.
* `exists_setIntegral_compl_ball_norm_sq_le_sum` (scope: all fields known through tables of
  the degrees `(2007, 1001)` at the scale `22` with the parities of a velocity, all rows near
  the rows of the tables at the 8032 nodes, all caps of the nodes, all `ε`):
  `∫_{|x| ≥ 32} |T|² ≤ 4π · 22³ ∑_a V_a I_a` with every `I_a` within `columnRadius ε (cap a)`
  of the form of the node over `(22² · 2^222)² · 2^80`.
* `exists_setIntegral_compl_ball_norm_sq_column_le_sum`: for the fields `j₀, …, j₀ + n - 1`
  whose tests pass at all nodes, the same for `T_i^raw`, `i = j₀ + j`, with an integer between
  `columnLow` and `columnHigh` in the place of the form and the stored caps `storedCapT`.

## Relations

`RowPairing.exists_sum_nodeIntegral_near_pairForm` (`Exact/RowPairing/PeriodPairing.lean`) with
the weights of the interval; `IsTableField.setIntegral_compl_ball_inner_eq_sum_integral`
(staged, `TableFieldExterior.lean`); `MeasureTheory.setIntegral_mono_set` (Mathlib);
`of_pairFormsCheck` (`Exact/RowPairing/NodeSound.lean`); `columnLow`, `columnHigh`
(`StoredEnds.lean`); `columnRowsNear_of_fieldsCheck`, the columns `residualTableOddOf` and
their tables (`ColumnRows.lean`); `betaNode_eq_mul_pi_div`, `opKernel_momentSpec` as in
`PeriodSums.lean`, whose `exists_integral_inner_rawResidual_eq_sum` is the relative on the
whole space with the weights `quarterPeriodWeight 4016`. `ExteriorEnclosure.lean` encloses the
sum over the nodes from above with integer ends of the weights.

## What stays open

No node is tested here: every statement takes the passed tests as a hypothesis. The ends of
the weights `intervalPeriodWeight 4016 (1238 π / 4016) (π/2)` are not in this module, and the
sums over the stored values of the nodes are not evaluated. The integral over the shell
between the radii `22 tan (1238 π / 4016)` and `32` is given away; no lower bound is stated.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems.Spherical Finset MeasureTheory
open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.InverseResidual NavierStokes.Nonuniqueness.Exact.OddPrograms
open NavierStokes.Nonuniqueness.Exact.RowPairing NavierStokes.Nonuniqueness.Exact.November
open NavierStokes.Nonuniqueness.FiniteRank (velocityParityθ₀ velocityParityθπ)
open NavierStokes.Nonuniqueness.Determinant (betaNode)
open scoped RealInnerProductSpace

/-! ### One node -/

/-- **The form `⟨T_{j₀+j}, T_{j₀+j}⟩` of a node between its stored ends.** If the test of the
fields `j₀, …, j₀ + n - 1` passes at the node `a` with the stored value `L`, the pairing form
of the rows of the column `j₀ + j` with themselves lies between `columnLow L (j₀ + j)` and
`columnHigh L (j₀ + j)`. -/
theorem pairForm_columnRows_mem_of_fieldsCheck {j₀ n a L : ℕ}
    (h : fieldsCheck j₀ n a L = true) {j : ℕ} (hj : j < n) :
    columnLow L (j₀ + j) ≤
        pairForm opKernel 1001 1001 (columnRows j₀ n a j) (columnRows j₀ n a j) ∧
      pairForm opKernel 1001 1001 (columnRows j₀ n a j) (columnRows j₀ n a j) ≤
        columnHigh L (j₀ + j) := by
  rw [fieldsCheck, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  exact (of_pairFormsCheck h.2 hj).2.2

/-- The radius of a node of the norms off the ball: `3 (ε S + S ε + 2 ε² + η S²)` with
`S = cap / (22² · 2^222)` the cap of the rows of the column over their scale, `ε` the distance
of the rows from the rows of the tables, and `η = 2^-81`. -/
def columnRadius (ε : ℝ) (cap : ℕ) : ℝ :=
  3 * (ε * (cap / (22 ^ 2 * 2 ^ 222)) + cap / (22 ^ 2 * 2 ^ 222) * ε + 2 * (ε * ε) +
    1 / 2 ^ 81 * (cap / (22 ^ 2 * 2 ^ 222) * (cap / (22 ^ 2 * 2 ^ 222))))

/-! ### The node below the radius `32` -/

/-- **The ball of the rule is inside the ball of radius `32`**: `tan (1238 π / 4016) ≤ 16 / 11`,
so `22 tan (1238 π / 4016) ≤ 32`. In floating point the tangent is `1.454359` and
`16 / 11 = 1.454545`. -/
theorem tan_exteriorNode_le : Real.tan (1238 * Real.pi / 4016) ≤ 16 / 11 := by
  interval

/-! ### All nodes -/

/-- **The norm off the ball of radius `32` of a field known through tables, below a sum over
the nodes of the mesh `2008`.** Let `T` be known through the tables `t` of the degrees
`(2007, 1001)` at the scale `22`, with the parities of a velocity. At every node `a < 8032` let
`X a` be a triple of packed rows of width `640` near the rows of `t` on the window `1001` at
`β = a π / 4016`, at the scale `22² · 2^222`, within `ε`, with the slot parities of a residual
and the cap `cap a`, `cap a² · 2^80 < 2^639`. Then there are numbers `I a` with

`∫_{|x| ≥ 32} |T|² ≤ 4π · 22³ ∑_{a < 8032} V a · I a`,
`V = intervalPeriodWeight 4016 (1238 π / 4016) (π/2)`,

each within `columnRadius ε (cap a)` of `pairForm opKernel 1001 1001 (X a) (X a)` over
`(22² · 2^222)² · 2^80`. The right side is the integral of `|T|²` off the ball of radius
`22 tan (1238 π / 4016)`: the rule in `β` is exact there because `4016 > 2007 + 2007`. That
ball is inside the ball of radius `32` (`tan_exteriorNode_le`) and `|T|²` is not negative,
which gives the inequality. -/
theorem exists_setIntegral_compl_ball_norm_sq_le_sum {Tf : ℝ^3 → ℝ^3}
    {t : Fin 3 → TrigPoly2 2007 1001 ℝ}
    (hT : IsTableField 22 velocityParityθ₀ velocityParityθπ Tf t) {X : ℕ → ℕ → ℤ}
    {cap : ℕ → ℕ} {ε : ℝ}
    (hX : ∀ a < 2 * 4016, VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) residualSlotParity
      (cap a) (fun k ↦ X a k) t (betaNode 2008 a) ε)
    (hfit : ∀ a < 2 * 4016, (cap a : ℤ) * cap a * 2 ^ 80 < 2 ^ 639) :
    ∃ I : ℕ → ℝ,
      ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖Tf x‖ ^ 2 ≤
        4 * Real.pi * 22 ^ 3 * ∑ a ∈ range (2 * 4016),
          intervalPeriodWeight 4016 (1238 * Real.pi / 4016) (Real.pi / 2) a * I a ∧
      ∀ a < 2 * 4016,
        |I a - (pairForm opKernel 1001 1001 (X a) (X a) : ℝ) /
            (22 ^ 2 * 2 ^ 222 * (22 ^ 2 * 2 ^ 222) * 2 ^ 80)| ≤ columnRadius ε (cap a) := by
  have hX' : ∀ a < 2 * 4016, VelocityRowsNear opKernel.W 1001 (22 ^ 2 * 2 ^ 222)
      residualSlotParity (cap a) (fun k ↦ X a k) t (a * Real.pi / ((4016 : ℕ) : ℝ)) ε :=
    fun a ha ↦ by
      rw [← betaNode_eq_mul_pi_div]
      exact hX a ha
  obtain ⟨I, hI, hd⟩ := exists_sum_nodeIntegral_near_pairForm opKernel (r₀ := 80)
    (η := 1 / 2 ^ 81) (by rw [show opKernel.W = 640 from rfl]; norm_num) opKernel_momentSpec
    hT.parityθ₀ hT.parityθ₀ (fun k ↦ ⟨velocityParityθπ k, hT.parityθπ k, hT.parityθπ k⟩)
    (T := 1001) (S := 1001) le_rfl le_rfl
    (by norm_num [show opKernel.Tm = 2002 from rfl])
    (n := 2 * 4016) (b := fun a ↦ a * Real.pi / ((4016 : ℕ) : ℝ)) (X := X) (Y := X)
    (σx := 22 ^ 2 * 2 ^ 222) (σy := 22 ^ 2 * 2 ^ 222) (εx := ε) (εy := ε) (by positivity)
    (by positivity) (rx := residualSlotParity) (ry := residualSlotParity) (capx := cap)
    (capy := cap) hX' hX' (fun k ↦ by omega)
    (fun a ha ↦ by rw [show opKernel.W - 1 = 639 from rfl]; exact hfit a ha)
    (intervalPeriodWeight 4016 (1238 * Real.pi / 4016) (Real.pi / 2))
  -- the exact rule in `β` off the ball of radius `22 tan (1238 π / 4016)`
  have hβ : (1238 * Real.pi / 4016 : ℝ) ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hrule := hT.setIntegral_compl_ball_inner_eq_sum_integral hT (by norm_num) hβ
    (N := 4016) (by norm_num)
  have hsq : ∀ x, ‖Tf x‖ ^ 2 = ⟪Tf x, Tf x⟫ := fun x ↦ (real_inner_self_eq_norm_sq _).symm
  have heq : ∫ x in (Metric.ball (0 : ℝ^3) (22 * Real.tan (1238 * Real.pi / 4016)))ᶜ,
        ‖Tf x‖ ^ 2 =
      4 * Real.pi * 22 ^ 3 * ∑ a ∈ range (2 * 4016),
        intervalPeriodWeight 4016 (1238 * Real.pi / 4016) (Real.pi / 2) a * I a := by
    simp only [hsq]
    exact hrule.trans (congrArg (fun s ↦ 4 * Real.pi * 22 ^ 3 * s) hI)
  -- the ball of the rule is inside the ball of radius `32`; the integrand is not negative
  have hint : Integrable (fun x ↦ ‖Tf x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hT.memLp.aestronglyMeasurable).mp hT.memLp
  have hsub : (Metric.ball (0 : ℝ^3) 32)ᶜ ⊆
      (Metric.ball (0 : ℝ^3) (22 * Real.tan (1238 * Real.pi / 4016)))ᶜ :=
    Set.compl_subset_compl_of_subset
      (Metric.ball_subset_ball (by linarith [tan_exteriorNode_le]))
  refine ⟨I, le_trans ?_ heq.le, hd⟩
  exact setIntegral_mono_set hint.integrableOn
    (Filter.Eventually.of_forall fun x ↦ sq_nonneg ‖Tf x‖) hsub.eventuallySubset

/-- **The norm off the ball of a column with the stored eigenfunction, below a sum over the
nodes.** Let the tests of the fields `j₀, …, j₀ + n - 1` pass at every node `a < 8032` with the
stored value `S a`, and let the stored caps of the rows of the columns satisfy
`storedCapT (S a)² · 2^80 < 2^639`. Then for `j < n`, the field `i = j₀ + j` and every
`ε ≥ 14 / 10^13 + |μ_i| / 2^51` there are numbers `I a` with

`∫_{|x| ≥ 32} |R_i - μ_i v_raw|² ≤ 4π · 22³ ∑_{a < 8032} V a · I a`,
`V = intervalPeriodWeight 4016 (1238 π / 4016) (π/2)`,

each within `columnRadius ε (storedCapT (S a))` of `F / ((22² · 2^222)² · 2^80)` for an integer
`F` between `columnLow (S a) i` and `columnHigh (S a) i`. Here `R_i = (𝓛^U - λ_raw) Φ_i - ∇p_i`
is the residual of the stored odd inverse field `i` at the stored eigenvalue and `v_raw` the
stored eigenfunction, not normalized (`residualTableOddOf rawEigenvalue μ_i i`). The distance
`14 / 10^13 + |μ_i| / 2^51` is the one of the rows of the column from the rows of its tables
(`columnRowsNear_of_fieldsCheck`); a larger `ε` lets one number serve all 25 fields. The field
is an index `i : Fin 25` with `i = j₀ + j`, so that the statement holds no proof of
`j₀ + j < 25`. -/
theorem exists_setIntegral_compl_ball_norm_sq_column_le_sum {S : ℕ → ℕ} {j₀ n : ℕ}
    (hF : j₀ + n ≤ 25) (hc : ∀ a < 2 * 4016, fieldsCheck j₀ n a (S a) = true)
    (hfit : ∀ a < 2 * 4016, (storedCapT (S a) : ℤ) * storedCapT (S a) * 2 ^ 80 < 2 ^ 639)
    {j : ℕ} (hj : j < n) {i : Fin 25} (hij : (i : ℕ) = j₀ + j) {ε : ℝ}
    (hε : 14 / 10 ^ 13 + |multiplier i| / 2 ^ 51 ≤ ε) :
    ∃ I : ℕ → ℝ,
      ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ,
          ‖residualTableOddOf rawEigenvalue (multiplier i) i x‖ ^ 2 ≤
        4 * Real.pi * 22 ^ 3 * ∑ a ∈ range (2 * 4016),
          intervalPeriodWeight 4016 (1238 * Real.pi / 4016) (Real.pi / 2) a * I a ∧
      ∀ a < 2 * 4016, ∃ F : ℤ, columnLow (S a) i ≤ F ∧ F ≤ columnHigh (S a) i ∧
        |I a - F / (22 ^ 2 * 2 ^ 222 * (22 ^ 2 * 2 ^ 222) * 2 ^ 80)| ≤
          columnRadius ε (storedCapT (S a)) := by
  obtain ⟨I, hI, hd⟩ := exists_setIntegral_compl_ball_norm_sq_le_sum
    (isTableField_residualTableOddOf rawEigenvalue (multiplier i) i)
    (X := fun a ↦ columnRows j₀ n a j) (cap := fun a ↦ storedCapT (S a))
    (fun a ha ↦ (columnRowsNear_of_fieldsCheck hF (hc a ha) hj hij).mono le_rfl hε) hfit
  refine ⟨I, hI, fun a ha ↦ ⟨pairForm opKernel 1001 1001 (columnRows j₀ n a j)
    (columnRows j₀ n a j), ?_, ?_, hd a ha⟩⟩
  · rw [hij]
    exact (pairForm_columnRows_mem_of_fieldsCheck (hc a ha) hj).1
  · rw [hij]
    exact (pairForm_columnRows_mem_of_fieldsCheck (hc a ha) hj).2

end NavierStokes.Nonuniqueness.Exact.OddPairing
