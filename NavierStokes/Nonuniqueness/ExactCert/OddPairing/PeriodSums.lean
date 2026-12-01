/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.StoredEnds
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.InverseRows
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.EigenVelocityRows
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.InstanceData
public import NavierStokes.Nonuniqueness.Exact.RowPairing.NodeSound
public import NavierStokes.Nonuniqueness.Exact.RowPairing.PeriodPairing
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddResidualTable

/-!
# The pairings of the odd residuals with the eigenfunction, and its norm, as sums over the nodes

## Motivation

The node tests of `NodeCheck.lean` compare the forms of the rows of a node of the mesh `2008`
with stored numbers. For (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) the 25
pairings `∫ ⟨R_j, v_raw⟩` of the residuals `R_j = (𝓛^U - λ_raw) Φ_j - ∇p_j` of the stored odd
inverse fields with the stored eigenfunction are needed, and for (4.78) the norm of `v_raw`.
What do passed tests at all 8032 nodes say about these integrals?

## The idea

A passed test of a node gives three things. The rows of the program are near the rows of the
tables there (the theorems of `ExactCert/OddPrograms/` for the mesh `2008`, with the kernel
check of the node as their only hypothesis). Their sums of absolute values are at most the
stored caps (`VelocityRowsNear.of_zAbsSum_le`), far below the caps of the program. And the form
of the node lies between the two integer ends of its stored number (`of_pairFormsCheck`). The
rule on the period is exact for these tables (`4016 > 2007 + 603`), so the integral is
`4π · 22³` times the sum over the nodes of the weight times a number `I_a`, and `I_a` is within
a small radius of an integer over the scale of the forms that lies between the two stored ends
(`exists_nodeIntegral_near_pairForm`). The sum itself is then enclosed by
`sum_mul_mem_of_intervals` with the stored ends of the weights; that step needs the stored
values of all nodes and is not in this module.

## Main results

One example, the November data at the mesh `2008`; all stored values `S a` that pass.

* `velocityRowsNear_of_fieldsCheck`, `residualRowsNear_of_fieldsCheck`: the rows of a node near
  the rows of the tables, with the stored caps.
* `pairForm_mem_of_fieldsCheck`, `pairForm_mem_of_normCheck`: the forms between their stored
  ends.
* `exists_fieldsCheck_of_nodeChecks`: every field `i : Fin 25` is the field `j₀ + j` of one of
  the two declarations of a node, whose test passes at all nodes.
* `exists_integral_inner_rawResidual_eq_sum`: for the fields `j₀, …, j₀ + n - 1` whose tests
  pass at all nodes, `∫ ⟨R_{j₀+j}, v_raw⟩ = 4π · 22³ ∑_a W_a I_a` with every `I_a` within
  `pairingRadius` of an integer over `484 · 2^382` between `pairingLow` and `pairingHigh`.
* `exists_integral_inner_cartesianVelocity_eq_sum`: `∫ |v_raw|² = 4π · 22³ ∑_a W_a I_a` with
  every `I_a` within `normRadius` of an integer over `2^240` between `normLow` and `normHigh`.

## Relations

`OddPrograms.inverseRowKernel_trigTableLiteral2008_residualRowsNear`,
`eigenRowKernel_trigTableLiteral2008_weightedVelocityRowsNear`
(`ExactCert/OddPrograms/InverseRows.lean`, `EigenVelocityRows.lean`);
`RowPairing.exists_nodeIntegral_near_pairForm`, `of_pairFormsCheck`,
`OddPrograms.VelocityRowsNear.of_zAbsSum_le` (`Exact/RowPairing/`);
`November.isTableField_rawResidual_rawInverseOdd`, `November.isTableField_rawEigenfunction`
(`Exact/Candidates/OddResidualTable.lean`);
`November.opKernel_momentSpec` (the moment row of the even family, which the node tests use).

## What stays open

No node is tested here: every statement takes the passed tests as a hypothesis. The sums over
the nodes with the stored ends, the 25 numbers of `AuxiliaryEnclosures.pairings` and the bound
of the norm are in `PairingEnclosure.lean`, as criteria on kernel sums over the stored values.
The forms `⟨T_j, T_j⟩` (the norms off the ball, for (4.78)) are tested by the nodes and not
used here: `ColumnRows.lean`, `ExteriorSums.lean` and `ExteriorEnclosure.lean` use them, with
the rows of a difference of two tables and the weights of the interval from the node `1238` to
`π/2`.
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

-- `norm_num` compares with `2 ^ 640`, above the default threshold of evaluated powers
set_option exponentiation.threshold 700 in
/-- **The velocity rows of a node near the rows of the weighted velocity table, with the
stored cap.** If the test of some fields passes at the node `a` with the stored value `L`, the
three rows `velocityRows a` are near the Laurent rows on the window `300` of
`rawEigenfunction.weightedVelocityTrig` at `β = a π / 4016`, at the scale `2^80`, within
`2^-51`, with sums of absolute values at most `storedCapY L`. -/
theorem velocityRowsNear_of_fieldsCheck {j₀ n a L : ℕ} (hn : 0 < n)
    (h : fieldsCheck j₀ n a L = true) :
    VelocityRowsNear 640 300 (2 ^ 80) velocitySlotParity (storedCapY L)
      (fun k ↦ velocityRows a k) (fun k ↦ rawEigenfunction.weightedVelocityTrig k)
      (betaNode 2008 a) (1 / 2 ^ 51) := by
  rw [fieldsCheck, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hv⟩, hp⟩, -⟩ := h
  have h1 : VelocityRowsNear 640 300 (2 ^ 80) velocitySlotParity (2 ^ 92)
      (fun k ↦ velocityRows a k) (fun k ↦ rawEigenfunction.weightedVelocityTrig k)
      (betaNode 2008 a) (1 / 2 ^ 51) :=
    eigenRowKernel_trigTableLiteral2008_weightedVelocityRowsNear hv
  have h2 := (of_pairFormsCheck hp hn).2.1
  exact h1.of_zAbsSum_le (g := 92) (by norm_num) le_rfl (by norm_num) fun k ↦ h2 k k.isLt

-- `norm_num` compares with `2 ^ 640`, above the default threshold of evaluated powers
set_option exponentiation.threshold 700 in
/-- **The residual rows of a field at a node near the rows of its residual table, with the
stored cap.** If the test of the fields `j₀, …, j₀ + n - 1` passes at the node `a` with the
stored value `L`, the three rows of the field `j₀ + j` are near the Laurent rows on the window
`1001` of the residual table of `Φ_{j₀+j}` at the stored eigenvalue, at `β = a π / 4016`, at
the scale `22² · 2^222`, within `14 / 10^13`, with sums of absolute values at most
`storedCapX L`. -/
theorem residualRowsNear_of_fieldsCheck {j₀ n a L : ℕ} (hF : j₀ + n ≤ 25)
    (h : fieldsCheck j₀ n a L = true) {j : ℕ} (hj : j < n) :
    VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) residualSlotParity (storedCapX L)
      (fun k ↦ residualRows j₀ n a j k)
      (fun k ↦ ((rawInverseOdd ⟨j₀ + j, by omega⟩).rawResidualTrig profile rawEigenvalue k :
        TrigPoly2 2007 1001 ℝ))
      (betaNode 2008 a) (14 / 10 ^ 13) := by
  rw [fieldsCheck, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hr, -⟩, hp⟩, -⟩ := h
  have h1 : VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) residualSlotParity (2 ^ 245)
      (fun k ↦ residualRows j₀ n a j k)
      (fun k ↦ ((rawInverseOdd ⟨j₀ + j, by omega⟩).rawResidualTrig profile rawEigenvalue k :
        TrigPoly2 2007 1001 ℝ))
      (betaNode 2008 a) (14 / 10 ^ 13) :=
    inverseRowKernel_trigTableLiteral2008_residualRowsNear le_rfl le_rfl hF hj hr
  have h2 := (of_pairFormsCheck hp hj).1
  exact h1.of_zAbsSum_le (g := 245) (by norm_num) le_rfl (by norm_num) fun k ↦ h2 k k.isLt

/-- **The form `⟨R_{j₀+j}, V⟩` of a node between its stored ends.** If the test of the fields
`j₀, …, j₀ + n - 1` passes at the node `a` with the stored value `L`, the pairing form of the
rows of the field `j₀ + j` and of the velocity rows lies between `pairingLow L (j₀ + j)` and
`pairingHigh L (j₀ + j)`. -/
theorem pairForm_mem_of_fieldsCheck {j₀ n a L : ℕ} (h : fieldsCheck j₀ n a L = true) {j : ℕ}
    (hj : j < n) :
    pairingLow L (j₀ + j) ≤
        pairForm opKernel 1001 300 (residualRows j₀ n a j) (fun k ↦ velocityRows a k) ∧
      pairForm opKernel 1001 300 (residualRows j₀ n a j) (fun k ↦ velocityRows a k) ≤
        pairingHigh L (j₀ + j) := by
  rw [fieldsCheck, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  exact (of_pairFormsCheck h.1.2 hj).2.2

/-- **The form `⟨V, V⟩` of a node between its stored ends.** If `normCheck` passes at the node
`a` with the stored value `L`, the pairing form of the velocity rows with themselves lies
between `normLow L` and `normHigh L`. -/
theorem pairForm_mem_of_normCheck {a L : ℕ} (h : normCheck a L = true) :
    normLow L ≤ pairForm opKernel 300 300 (fun k ↦ velocityRows a k) (fun k ↦ velocityRows a k) ∧
      pairForm opKernel 300 300 (fun k ↦ velocityRows a k) (fun k ↦ velocityRows a k) ≤
        normHigh L :=
  (of_pairFormsCheck h zero_lt_one).2.2

/-! ### All nodes -/

/-- **Every field belongs to one of the two declarations of a node.** If both declarations of
every node `a < 8032` pass with the stored value `S a` (`NodeChecks`), then for every field
`i : Fin 25` there are `j₀`, `n`, `j` with `i = j₀ + j`, `j < n`, `j₀ + n ≤ 25`, and the test
of the fields `j₀, …, j₀ + n - 1` passes at every node: the fields `0` to `12` are those of the
first declaration, `13` to `24` those of the second. -/
theorem exists_fieldsCheck_of_nodeChecks {S : ℕ → ℕ}
    (hc : ∀ a < 2 * 4016, NodeChecks a (S a)) (i : Fin 25) :
    ∃ j₀ n j, j₀ + n ≤ 25 ∧ (∀ a < 2 * 4016, fieldsCheck j₀ n a (S a) = true) ∧ j < n ∧
      (i : ℕ) = j₀ + j := by
  have h25 := i.isLt
  by_cases h13 : (i : ℕ) < 13
  · refine ⟨0, 13, i, by norm_num, fun a ha ↦ ?_, h13, (zero_add _).symm⟩
    have h := (hc a ha).1
    rw [firstCheck, Bool.and_eq_true] at h
    exact h.1
  · exact ⟨13, 12, i - 13, by norm_num, fun a ha ↦ (hc a ha).2, by omega, by omega⟩

/-- The node `a` of the mesh `2008` is the node `a π / 4016` of the rule with `N = 4016`. -/
theorem betaNode_eq_mul_pi_div (a : ℕ) :
    betaNode 2008 a = (a : ℝ) * Real.pi / ((4016 : ℕ) : ℝ) := by
  rw [betaNode]
  push_cast
  norm_num

/-- The radius of a node of the pairings: `3 (ε_x S_y + S_x ε_y + 2 ε_x ε_y + η S_x S_y)` with
`ε_x = 14 / 10^13`, `ε_y = 2^-51`, `η = 2^-81` and the caps `capX`, `capY` of the residual rows
and of the velocity rows over their scales. -/
def pairingRadius (capX capY : ℕ) : ℝ :=
  3 * (14 / 10 ^ 13 * (capY / 2 ^ 80) + capX / (22 ^ 2 * 2 ^ 222) * (1 / 2 ^ 51) +
    2 * (14 / 10 ^ 13 * (1 / 2 ^ 51)) +
    1 / 2 ^ 81 * (capX / (22 ^ 2 * 2 ^ 222) * (capY / 2 ^ 80)))

/-- The radius of a node of the norm of the eigenfunction: the same with the velocity rows on
both sides. -/
def normRadius (capY : ℕ) : ℝ :=
  3 * (1 / 2 ^ 51 * (capY / 2 ^ 80) + capY / 2 ^ 80 * (1 / 2 ^ 51) +
    2 * (1 / 2 ^ 51 * (1 / 2 ^ 51)) + 1 / 2 ^ 81 * (capY / 2 ^ 80 * (capY / 2 ^ 80)))

/-- **The pairing of a residual with the eigenfunction as a sum over the nodes.** Let the
tests of the fields `j₀, …, j₀ + n - 1` pass at every node `a < 8032` with the stored value
`S a`, and let `capX`, `capY` bound the stored caps of all nodes, with
`capX · capY · 2^80 < 2^639`. Then for `j < n` there are numbers `I a` with

`∫ ⟨R_{j₀+j}, v_raw⟩ = 4π · 22³ ∑_{a < 8032} quarterPeriodWeight 4016 a · I a`,

each within `pairingRadius capX capY` of `F / (22² · 2^222 · 2^80 · 2^80)` for an integer `F`
between `pairingLow (S a) (j₀ + j)` and `pairingHigh (S a) (j₀ + j)`. Here
`R_i = (𝓛^U - λ_raw) Φ_i - ∇p_i` is the residual of the stored odd inverse field `i` at the
stored eigenvalue. The rule in `β` is exact because `4016 > 2007 + 603`. -/
theorem exists_integral_inner_rawResidual_eq_sum {S : ℕ → ℕ} {j₀ n : ℕ} (hF : j₀ + n ≤ 25)
    (hc : ∀ a < 2 * 4016, fieldsCheck j₀ n a (S a) = true) {capX capY : ℕ}
    (hX : ∀ a < 2 * 4016, storedCapX (S a) ≤ capX)
    (hY : ∀ a < 2 * 4016, storedCapY (S a) ≤ capY)
    (hfit : (capX : ℤ) * capY * 2 ^ 80 < 2 ^ 639) {j : ℕ} (hj : j < n) :
    ∃ I : ℕ → ℝ,
      ∫ x, ⟪(rawInverseOdd ⟨j₀ + j, by omega⟩).rawResidual profile rawEigenvalue x,
          rawEigenfunction.cartesianVelocity x⟫ =
        4 * Real.pi * 22 ^ 3 * ∑ a ∈ range (2 * 4016), quarterPeriodWeight 4016 a * I a ∧
      ∀ a < 2 * 4016, ∃ F : ℤ, pairingLow (S a) (j₀ + j) ≤ F ∧ F ≤ pairingHigh (S a) (j₀ + j) ∧
        |I a - F / (22 ^ 2 * 2 ^ 222 * 2 ^ 80 * 2 ^ 80)| ≤ pairingRadius capX capY := by
  obtain ⟨I, hI, hd⟩ := exists_nodeIntegral_near_pairForm opKernel (r₀ := 80) (η := 1 / 2 ^ 81)
    (by rw [show opKernel.W = 640 from rfl]; norm_num) opKernel_momentSpec
    (isTableField_rawResidual_rawInverseOdd rawEigenvalue ⟨j₀ + j, by omega⟩)
    isTableField_rawEigenfunction (by norm_num) (N := 4016) (by norm_num) (T := 1001)
    (S := 300) le_rfl (by norm_num) (by rw [show opKernel.Tm = 2002 from rfl]; norm_num)
    (X := fun a k ↦ residualRows j₀ n a j k) (Y := fun a k ↦ velocityRows a k)
    (σx := 22 ^ 2 * 2 ^ 222) (σy := 2 ^ 80) (εx := 14 / 10 ^ 13) (εy := 1 / 2 ^ 51)
    (by positivity) (by positivity) (rx := residualSlotParity) (ry := velocitySlotParity)
    (capx := capX) (capy := capY)
    (fun a ha ↦ by
      rw [← betaNode_eq_mul_pi_div]
      exact (residualRowsNear_of_fieldsCheck hF (hc a ha) hj).mono (hX a ha) le_rfl)
    (fun a ha ↦ by
      rw [← betaNode_eq_mul_pi_div]
      exact (velocityRowsNear_of_fieldsCheck (by omega) (hc a ha)).mono (hY a ha) le_rfl)
    (fun k ↦ by
      have h : residualSlotParity k + velocitySlotParity k = 1 := by fin_cases k <;> rfl
      omega)
    (by rw [show opKernel.W - 1 = 639 from rfl]; exact hfit)
  refine ⟨I, ?_, fun a ha ↦ ⟨pairForm opKernel 1001 300 (residualRows j₀ n a j)
    (fun k ↦ velocityRows a k), (pairForm_mem_of_fieldsCheck (hc a ha) hj).1,
    (pairForm_mem_of_fieldsCheck (hc a ha) hj).2, ?_⟩⟩
  · convert hI using 1
  · exact hd a ha

/-- **The norm of the stored eigenfunction as a sum over the nodes.** Let the tests of the
first declaration (`firstCheck`: the fields `0` to `12` and the form `⟨V, V⟩`) pass at every
node `a < 8032` with the stored value `S a`, and let `capY` bound the stored caps of the
velocity rows, with `capY² · 2^80 < 2^639`. Then there are numbers `I a` with

`∫ |v_raw|² = 4π · 22³ ∑_{a < 8032} quarterPeriodWeight 4016 a · I a`,

each within `normRadius capY` of `F / (2^80 · 2^80 · 2^80)` for an integer `F` between
`normLow (S a)` and `normHigh (S a)`. The rule in `β` is exact because `4016 > 603 + 603`. -/
theorem exists_integral_inner_cartesianVelocity_eq_sum {S : ℕ → ℕ}
    (hc : ∀ a < 2 * 4016, firstCheck a (S a) = true) {capY : ℕ}
    (hY : ∀ a < 2 * 4016, storedCapY (S a) ≤ capY)
    (hfit : (capY : ℤ) * capY * 2 ^ 80 < 2 ^ 639) :
    ∃ I : ℕ → ℝ,
      ∫ x, ⟪rawEigenfunction.cartesianVelocity x, rawEigenfunction.cartesianVelocity x⟫ =
        4 * Real.pi * 22 ^ 3 * ∑ a ∈ range (2 * 4016), quarterPeriodWeight 4016 a * I a ∧
      ∀ a < 2 * 4016, ∃ F : ℤ, normLow (S a) ≤ F ∧ F ≤ normHigh (S a) ∧
        |I a - F / (2 ^ 80 * 2 ^ 80 * 2 ^ 80)| ≤ normRadius capY := by
  have hc' : ∀ a < 2 * 4016, fieldsCheck 0 13 a (S a) = true ∧ normCheck a (S a) = true :=
    fun a ha ↦ by
      have h := hc a ha
      rwa [firstCheck, Bool.and_eq_true] at h
  have hV : ∀ a < 2 * 4016, VelocityRowsNear opKernel.W 300 (2 ^ 80) velocitySlotParity capY
      (fun k ↦ velocityRows a k) (fun k ↦ rawEigenfunction.weightedVelocityTrig k)
      (a * Real.pi / ((4016 : ℕ) : ℝ)) (1 / 2 ^ 51) := fun a ha ↦ by
    rw [← betaNode_eq_mul_pi_div]
    exact (velocityRowsNear_of_fieldsCheck (by norm_num) (hc' a ha).1).mono (hY a ha) le_rfl
  obtain ⟨I, hI, hd⟩ := exists_nodeIntegral_near_pairForm opKernel (r₀ := 80) (η := 1 / 2 ^ 81)
    (by rw [show opKernel.W = 640 from rfl]; norm_num) opKernel_momentSpec
    isTableField_rawEigenfunction isTableField_rawEigenfunction (by norm_num) (N := 4016)
    (by norm_num) (T := 300) (S := 300) (by norm_num) (by norm_num)
    (by rw [show opKernel.Tm = 2002 from rfl]; norm_num)
    (X := fun a k ↦ velocityRows a k) (Y := fun a k ↦ velocityRows a k)
    (σx := 2 ^ 80) (σy := 2 ^ 80) (εx := 1 / 2 ^ 51) (εy := 1 / 2 ^ 51)
    (by positivity) (by positivity) (rx := velocitySlotParity) (ry := velocitySlotParity)
    (capx := capY) (capy := capY) hV hV (fun k ↦ by omega)
    (by rw [show opKernel.W - 1 = 639 from rfl]; exact hfit)
  refine ⟨I, ?_, fun a ha ↦ ⟨pairForm opKernel 300 300 (fun k ↦ velocityRows a k)
    (fun k ↦ velocityRows a k), (pairForm_mem_of_normCheck (hc' a ha).2).1,
    (pairForm_mem_of_normCheck (hc' a ha).2).2, ?_⟩⟩
  · exact hI
  · exact hd a ha

end NavierStokes.Nonuniqueness.Exact.OddPairing
