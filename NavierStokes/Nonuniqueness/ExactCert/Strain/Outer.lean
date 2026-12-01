/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Energy
public import NavierStokes.Nonuniqueness.Exact.Compensation.GradientChecks
public import NavierStokes.Nonuniqueness.Exact.Compensation.GradientNodes
public import NavierStokes.Nonuniqueness.Exact.Candidates.Profile
public import NavierStokes.Nonuniqueness.Exact.Compensation.SymmetricTables
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Differences
import FloatLib.Tactic.Interval

/-!
# The bound (4.71) outside the ball from the tests of the rows

## Motivation

Outside the ball of radius `32` the matrix `Q` vanishes, and (4.71) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 42) says that the symmetric part of `∇Ū` is at least `-η₁ = -0.1909`.
The tests of `Strain/Nodes.lean` are statements about natural numbers that a program forms
at the nodes of a mesh. Do passing tests prove the bound at every point outside the ball?

## The idea

Yes, by the estimate of Section 7.4 with the bounds of Section 7.3. Four steps.

1. At a node of the mesh the 30 node variables of the residual certificate are within
   `profileNodeErr` of those of the profile, at most `2.5 · 10⁻¹³` for the 16 that the six
   entries use, with the bounds of that certificate. The six entries of the symmetric part are
   polynomials of degree at most four in them, so the slots of a stored row are within
   `10⁻¹¹ / 44` of the entries.
2. The tests of the second differences then bound the centred second differences of every
   entry at every node of the quarter period, in `β` and in `θ`. At the nodes of the two ends
   the neighbour is the reflected node, by the parities of the entry.
3. The entries are trigonometric tables of degree `1404` in `β` and `704` in `θ`. With the
   steps `π / 2820` the closure of Section 7.3 gives the second derivatives on the whole plane:
   the second differences divided by `0.413` in `β` and by `0.566` in `θ`.
4. On the rows `j ≥ 869`, where `22 tan β_j ≥ 31.97`, Sylvester's criterion bounds the form at
   the nodes by `-0.173`. The interpolation estimate of Section 7.4 on the rectangle
   `[869 π / 2820, π/2] × [0, π/2]` costs at most `0.0048`.

## Main results

* `nodeVars` (one example, the November profile): the node variables of the program against
  those of the profile at the nodes of the mesh.
* `abs_eval_sub_slotValue_le` (one example): the six entries at the nodes against the slots of
  the stored rows.
* `abs_centralDiff_beta_le`, `abs_centralDiff_theta_le` (one example): the centred second
  differences of the six entries at every node of the quarter period.
* `abs_dβ_dβ_le`, `abs_dθ_dθ_le` (one example): the second derivatives of the six entries on
  the plane, from the tests of all rows; `secondBeta_div_le`, `secondTheta_div_le`: they are at
  most `dBeta` and `dTheta`.
* `node_lower` (one example): the form at the nodes of the rows `869 ≤ j ≤ 1410`.
* `outer_of_rowTests` (one example): if `rowTest j` passes for every `j ≤ 1410`, then
  `-0.178 |w|² ≤ ∑ wᵢ wⱼ Gᵢⱼ(β, θ)` for `β ∈ [869 π / 2820, π/2]`, `θ ∈ [0, π/2]` and every `w`.

## Relations

Step 1 is `ThetaTables.Sound.abs_exactNodeVars_sub_chainNodeVars_le` of the residual
certificate with its norm checks, `CandidateCoefficients.eval_symGradientTrig`,
`pairValue_gradientPair`, `signedSlot_packRow` and SymLean's `abs_pairPolyValue_sub_le_of_lt`.
Steps 2 and 3 are `rowSecondBeta_spec`, `rowSecondTheta_spec`, the parities
`symGradientTrig_parityAtβ_zero` and its companions, and
`TrigPoly2.abs_eval_dβ_dβ_le_div_of_quadrant_differences`,
`abs_eval_dθ_dθ_le_div_of_quadrant_differences` (staged for PDEAtlas). Step 4 is
`rowLower_spec` with `neg_le_sum_symmetricSixWeight_of_abs_sub_le` and
`le_sum_symmetricSixWeight_of_grid` (`Compensation/SymmetricTables.lean`), the estimate
`TrigMatrix.le_dotProduct_mulVec_of_grid` for six tables. `Final.lean` applies the theorem to
the tests that the kernel has run.

## What stays open

The bound inside the ball, where `Q` enters, is not proved here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Exact.Residual CAS.Numerics
open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.Analysis.Approximation Finset Set

/-- The step `π / 2820` of the mesh in both variables. -/
def meshStep : ℝ := Real.pi / 2 / (1410 : ℕ)

/-- The step of the mesh is positive. -/
theorem meshStep_pos : 0 < meshStep := by
  unfold meshStep
  positivity

/-- The node `1410` of the mesh is `π/2`. -/
theorem meshStep_mul : (1410 : ℝ) * meshStep = Real.pi / 2 := by
  unfold meshStep
  push_cast
  ring

/-! ### The node variables and the entries at a node -/

/-- **The node variables of the program against those of the profile.** At the node
`(j π / 2820, n π / 2820)`, `n ≤ 1410`, each of the 30 scaled node variables of the residual
program is within `profileNodeErr` of the node variable of the November profile and bounded by
`profileNodeBound`. -/
theorem nodeVars (j : ℕ) {n : ℕ} (hn : n ≤ 1410) {v : ℕ} (hv : v < 30) :
    |exactNodeVars profile (j * meshStep) (n * meshStep) v - scaledNodeVars (rowVars j n) v| ≤
        (profileNodeErr v : ℝ) ∧
      |scaledNodeVars (rowVars j n) v| ≤ (profileNodeBound v : ℝ) := by
  have hν : ∀ t < 26, (factorTable (dataArray 350 700 profileRad)
      (dataArray 350 (700 + 1) profilePol) (dataArray 350 700 profileSw)
      (dataArray 350 700 profilePr) t).2.2.l1Norm ≤ profileν t := fun t ht ↦
    (l1Norm_factorTable_le profileRadNum_spec profilePolNum_spec ht).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast normBounds_check ⟨t, ht⟩) (by positivity))
  have hΔ : ∀ t < 26, ∀ (ΔR ΔS ΔA : Fin 700 → Fin 350 → ℚ)
      (ΔP : Fin (700 + 1) → Fin 350 → ℚ),
      (∀ m l, |(ΔR m l : ℝ)| ≤ 1 / 2 ^ 120) →
      (∀ m l, |(ΔP m l : ℝ)| ≤ ((700 : ℕ) + 3) / 2 ^ 120) →
      (∀ m l, |(ΔS m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔA m l : ℝ)| ≤ 1 / 2 ^ 120) →
      (factorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm ≤ profileνΔ t := by
    intro t ht ΔR ΔS ΔA ΔP hR hP hS hA
    refine (l1Norm_factorTable_delta_le profileRadNum_spec profilePolNum_spec hR
      (by simpa using hP) hS hA ht).trans ?_
    have hη : 0 ≤ residualNormEta (1 / 2 ^ 120) ((700 + 3) / 2 ^ 120) (1 / 2 ^ 120)
        (1 / 2 ^ 120) t := by
      unfold residualNormEta
      split_ifs <;> positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast deltaBounds_check ⟨t, ht⟩) hη) (by positivity)
  have key := tables_sound.abs_exactNodeVars_sub_chainNodeVars_le profile (N := 1410)
    (lit := trigTableLiteral1410) (by norm_num) (words := trigTableWords1410) rfl
    trigTableWords1410_eq (by norm_num) (by norm_num) packedData_profileRad
    packedData_profilePol packedData_profileSw packedData_profilePr
    (aR := fun m l ↦ Data.value Data.Profile.u1 m l)
    (aS := fun m l ↦ Data.value Data.Profile.u3 m l)
    (aP := fun m l ↦ Data.value Data.Profile.p m l) rfl rfl rfl
    abs_u1_sub_profileRad_le abs_u3_sub_profileSw_le abs_p_sub_profilePr_le profilePol_stencil
    tables_rowErr_le profileν profileνΔ hν hΔ j (Nat.lt_succ_of_le hn) hv
  have e1 : (j : ℝ) * Real.pi / (2 * ((1410 : ℕ) : ℝ)) = j * meshStep := by
    unfold meshStep
    ring
  have e2 : (n : ℝ) * Real.pi / (2 * ((1410 : ℕ) : ℝ)) = n * meshStep := by
    unfold meshStep
    ring
  rw [e1, e2] at key
  exact ⟨key.1.trans (profileChainErr_le hv), key.2.trans (profileChainBound_le hv)⟩

/-- The perturbation bound of each of the six polynomials, at the bounds and errors of the
node variables of the profile, is at most `10⁻¹¹`. -/
theorem polyErr_le (e : Fin 6) :
    pairPolyErr (gradientMonomials e) (fun v ↦ (profileNodeBound v : ℝ))
      (fun v ↦ (profileNodeErr v : ℝ)) ≤ 1 / 10 ^ 11 := by
  fin_cases e <;>
    norm_num [pairPolyErr, prodErr, gradientMonomials, profileNodeBound, profileNodeErr]

/-! ### The tests of a row -/

/-- The guard and the tests of the second differences of a row, from the test of the row. -/
theorem innerTest_of_rowTest {j : ℕ} (h : rowTest j = true) :
    innerTest (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j)) = true := by
  have e : rowTest j = cond (Nat.ble 869 j)
      (outerTest (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j)))
      (innerTest (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j))) := rfl
  have e2 : outerTest (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j)) =
      (innerTest (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j)) &&
        rowLower 1410 lowerShift (packRow 1410 (rowPack j))) := rfl
  rw [e] at h
  rcases Bool.eq_false_or_eq_true (Nat.ble 869 j) with hb | hb
  · rw [hb, Bool.cond_true, e2] at h
    exact (Bool.and_eq_true_iff.mp h).1
  · rw [hb, Bool.cond_false] at h
    exact h

/-- The lower tests of a row `j ≥ 869`, from the test of the row. -/
theorem rowLower_of_rowTest {j : ℕ} (hj : 869 ≤ j) (h : rowTest j = true) :
    rowLower 1410 lowerShift (packRow 1410 (rowPack j)) = true := by
  have e : rowTest j = cond (Nat.ble 869 j)
      (outerTest (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j)))
      (innerTest (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j))) := rfl
  have e2 : outerTest (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j)) =
      (innerTest (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j)) &&
        rowLower 1410 lowerShift (packRow 1410 (rowPack j))) := rfl
  rw [e, Nat.ble_eq_true_of_le hj, Bool.cond_true, e2] at h
  exact (Bool.and_eq_true_iff.mp h).2

/-- The three parts of `innerTest`: the guard and the two tests of the second differences. -/
theorem innerTest_parts {A J C : ℕ} (h : innerTest A J C = true) :
    rowGuard 1410 (packRow 1410 J) = true ∧
      rowSecondBeta 1410 secondBetaBound (packRow 1410 A) (packRow 1410 J) (packRow 1410 C) =
        true ∧
      rowSecondTheta 1410 secondThetaBound evenAtAxis evenAtEquator (packRow 1410 J) = true := by
  have e : innerTest A J C = (rowGuard 1410 (packRow 1410 J) &&
      rowSecondBeta 1410 secondBetaBound (packRow 1410 A) (packRow 1410 J) (packRow 1410 C) &&
      rowSecondTheta 1410 secondThetaBound evenAtAxis evenAtEquator (packRow 1410 J)) := rfl
  rw [e] at h
  obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h1
  exact ⟨h1, h2, h3⟩

/-! ### The slots of the stored rows against the entries -/

/-- The table of the entry `e` of the symmetric part of the frame matrix of `∇Ū`. -/
abbrev entryTable (e : Fin 6) : TrigPoly2 (2 * 700 + 4) (2 * 350 + 4) ℝ :=
  profile.symGradientTrig e

/-- The value that the slot `n` of the stored row of the entry `e` of the row `j` stands for:
the signed slot over `44 · 2^430`. -/
def slotValue (j n : ℕ) (e : Fin 6) : ℝ :=
  ((signedSlot 512 n (packRow 1410 (rowPack j) e) : ℤ) : ℝ) / (44 * 2 ^ 430)

/-- **The entries at the nodes.** If the tests of all rows pass, the entry `e` at the node
`(j π / 2820, n π / 2820)`, `j, n ≤ 1410`, is within `10⁻¹¹ / 44` of the value of its slot. -/
theorem abs_eval_sub_slotValue_le (h : ∀ j ≤ 1410, rowTest j = true) {j n : ℕ} (hj : j ≤ 1410)
    (hn : n ≤ 1410) (e : Fin 6) :
    |(entryTable e).eval (j * meshStep) (n * meshStep) - slotValue j n e| ≤
      1 / (44 * 10 ^ 11) := by
  have hg := (innerTest_parts (innerTest_of_rowTest (h j hj))).1
  have hs := signedSlot_packRow (P := 1410) (x := rowVars j) hg hn e
  have hv := pairValue_gradientPair (rowVars j n) e
  have hp := (abs_pairPolyValue_sub_le_of_lt (gradientMonomials e)
    (exactNodeVars profile (j * meshStep) (n * meshStep)) (scaledNodeVars (rowVars j n))
    (fun v ↦ (profileNodeBound v : ℝ)) (fun v ↦ (profileNodeErr v : ℝ))
    (gradientMonomials_vars_lt e) (fun v hv ↦ (nodeVars j hn hv).2)
    (fun v hv ↦ (nodeVars j hn hv).1)).trans (polyErr_le e)
  have e1 : (entryTable e).eval (j * meshStep) (n * meshStep) =
      pairPolyValue (gradientMonomials e) (exactNodeVars profile (j * meshStep) (n * meshStep)) /
        44 := by
    rw [entryTable, profile.eval_symGradientTrig, profile_scale]
    ring
  have e2 : slotValue j n e =
      pairPolyValue (gradientMonomials e) (scaledNodeVars (rowVars j n)) / 44 := by
    have hpow : (2 : ℝ) ^ 430 ≠ 0 := by positivity
    unfold slotValue
    rw [show rowPack j = entryPack 1410 (rowVars j) from rfl, hs, hv]
    field_simp
  rw [e1, e2, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 44)]
  exact (div_le_div_of_nonneg_right hp (by norm_num)).trans_eq (by ring)

/-! ### The neighbours of a node -/

/-- The neighbour below the row `0` is the row `1`. -/
theorem prevRow_zero : prevRow 0 = 1 := rfl

/-- The neighbour below the row `i + 1` is the row `i`. -/
theorem prevRow_succ (i : ℕ) : prevRow (i + 1) = i := rfl

/-- The neighbour above the last row is the row `1409`. -/
theorem nextRow_last : nextRow 1410 = 1409 := by decide

/-- The neighbour above a row `i ≠ 1410` is the row `i + 1`. -/
theorem nextRow_of_ne {i : ℕ} (hi : i ≠ 1410) : nextRow i = i + 1 := by
  have hb : Nat.beq i 1410 = false :=
    Bool.eq_false_iff.mpr fun h ↦ hi (Nat.eq_of_beq_eq_true h)
  unfold nextRow
  rw [hb]
  rfl

/-- The neighbour below a row of the mesh is a row of the mesh. -/
theorem prevRow_le {i : ℕ} (hi : i ≤ 1410) : prevRow i ≤ 1410 := by
  cases i with
  | zero => rw [prevRow_zero]; norm_num
  | succ k => rw [prevRow_succ]; omega

/-- The neighbour above a row of the mesh is a row of the mesh. -/
theorem nextRow_le {i : ℕ} (hi : i ≤ 1410) : nextRow i ≤ 1410 := by
  by_cases h : i = 1410
  · rw [h, nextRow_last]
    norm_num
  · rw [nextRow_of_ne h]
    omega

/-- One step below the node `i` in `β` the entry has its value at the neighbour `prevRow i`:
for `i = 0` by the parity about `β = 0`. -/
theorem eval_sub_step (e : Fin 6) (i : ℕ) (θ : ℝ) :
    (entryTable e).eval (i * meshStep - meshStep) θ =
      (entryTable e).eval ((prevRow i : ℕ) * meshStep) θ := by
  cases i with
  | zero =>
    have hp := profile.symGradientTrig_parityAtβ_zero e θ meshStep
    rw [show (2 : ℝ) * 0 - meshStep = -meshStep by ring, Bool.cond_true, one_mul] at hp
    rw [prevRow_zero, Nat.cast_zero, zero_mul, zero_sub, Nat.cast_one, one_mul]
    exact hp
  | succ k =>
    rw [prevRow_succ]
    congr 1
    push_cast
    ring

/-- One step above the node `i` in `β` the entry has its value at the neighbour `nextRow i`:
for `i = 1410` by the parity about `β = π/2`. -/
theorem eval_add_step (e : Fin 6) (i : ℕ) (θ : ℝ) :
    (entryTable e).eval (i * meshStep + meshStep) θ =
      (entryTable e).eval ((nextRow i : ℕ) * meshStep) θ := by
  by_cases h : i = 1410
  · have hp := profile.symGradientTrig_parityAtβ_pi_div_two e θ (((1409 : ℕ) : ℝ) * meshStep)
    have e1 : 2 * (Real.pi / 2) - ((1409 : ℕ) : ℝ) * meshStep =
        ((1410 : ℕ) : ℝ) * meshStep + meshStep := by
      have := meshStep_mul
      push_cast
      linarith
    rw [e1, Bool.cond_true, one_mul] at hp
    rw [h, nextRow_last]
    exact hp
  · rw [nextRow_of_ne h]
    congr 1
    push_cast
    ring

/-- One step below the node `n` in `θ` the entry has its value at the node `n - 1`, and for
`n = 0` the value at the node `1` with the sign of its parity about the axis. -/
theorem eval_theta_sub_step (e : Fin 6) (β : ℝ) (n : ℕ) :
    (entryTable e).eval β (n * meshStep - meshStep) =
      if n = 0 then cond (evenAtAxis e) 1 (-1) * (entryTable e).eval β ((1 : ℕ) * meshStep)
      else (entryTable e).eval β (((n - 1 : ℕ) : ℝ) * meshStep) := by
  cases n with
  | zero =>
    have hp := profile.symGradientTrig_parityAtθ_zero e β meshStep
    rw [show (2 : ℝ) * 0 - meshStep = -meshStep by ring] at hp
    rw [ite_eq_left rfl, Nat.cast_zero, zero_mul, zero_sub, Nat.cast_one, one_mul]
    exact hp
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    congr 1
    have : (k + 1 - 1 : ℕ) = k := by omega
    rw [this]
    push_cast
    ring

/-- One step above the node `n` in `θ` the entry has its value at the node `n + 1`, and for
`n = 1410` the value at the node `1409` with the sign of its parity about the equator. -/
theorem eval_theta_add_step (e : Fin 6) (β : ℝ) (n : ℕ) :
    (entryTable e).eval β (n * meshStep + meshStep) =
      if n = 1410 then
        cond (evenAtEquator e) 1 (-1) * (entryTable e).eval β (((1410 - 1 : ℕ) : ℝ) * meshStep)
      else (entryTable e).eval β (((n + 1 : ℕ) : ℝ) * meshStep) := by
  by_cases h : n = 1410
  · have hp := profile.symGradientTrig_parityAtθ_pi_div_two e β (((1409 : ℕ) : ℝ) * meshStep)
    have e1 : 2 * (Real.pi / 2) - ((1409 : ℕ) : ℝ) * meshStep =
        ((1410 : ℕ) : ℝ) * meshStep + meshStep := by
      have := meshStep_mul
      push_cast
      linarith
    rw [e1] at hp
    rw [ite_eq_left h, h]
    exact hp
  · rw [ite_eq_right h]
    congr 1
    push_cast
    ring

/-! ### The second differences at the nodes -/

/-- The bound of the centred second differences in `β` of the entry `e` at the nodes. -/
def secondBeta (e : Fin 6) : ℝ :=
  ((secondBetaBound e : ℝ) / 2 ^ 430 + 4 / 10 ^ 11) / (44 * meshStep ^ 2)

/-- The bound of the centred second differences in `θ` of the entry `e` at the nodes. -/
def secondTheta (e : Fin 6) : ℝ :=
  ((secondThetaBound e : ℝ) / 2 ^ 430 + 4 / 10 ^ 11) / (44 * meshStep ^ 2)

/-- **The second differences in `β` at the nodes.** If the tests of all rows pass, the centred
second difference in `β` of the entry `e` at the node `(i π / 2820, n π / 2820)`, `i, n ≤ 1410`,
is at most `secondBeta e` in absolute value. -/
theorem abs_centralDiff_beta_le (h : ∀ j ≤ 1410, rowTest j = true) (e : Fin 6) {i n : ℕ}
    (hi : i ≤ 1410) (hn : n ≤ 1410) :
    |centralDiff meshStep 2 (fun z ↦ (entryTable e).eval z (n * meshStep)) (i * meshStep)| ≤
      secondBeta e := by
  have h0 := abs_le.mp (abs_eval_sub_slotValue_le h (prevRow_le hi) hn e)
  have h1 := abs_le.mp (abs_eval_sub_slotValue_le h hi hn e)
  have h2 := abs_le.mp (abs_eval_sub_slotValue_le h (nextRow_le hi) hn e)
  have hb := rowSecondBeta_spec (innerTest_parts (innerTest_of_rowTest (h i hi))).2.1 hn e
  have hK : (0 : ℝ) < 44 * 2 ^ 430 := by positivity
  have hb' : |slotValue (nextRow i) n e + slotValue (prevRow i) n e - 2 * slotValue i n e| ≤
      (secondBetaBound e : ℝ) / (44 * 2 ^ 430) := by
    unfold slotValue
    rw [← add_div, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hK]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hb) hK.le
  have hb'' := abs_le.mp hb'
  have hsplit : (secondBetaBound e : ℝ) / (44 * 2 ^ 430) =
      (secondBetaBound e : ℝ) / 2 ^ 430 / 44 := by
    rw [div_div, mul_comm]
  rw [hsplit] at hb''
  have hh := pow_pos meshStep_pos 2
  rw [centralDiff_two, eval_sub_step, eval_add_step, abs_div, abs_of_pos hh, secondBeta]
  refine (div_le_div_of_nonneg_right ?_ hh.le).trans_eq (div_div _ _ _)
  generalize (secondBetaBound e : ℝ) / 2 ^ 430 = H at hb'' ⊢
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, hb''.1, hb''.2]

/-- A bound of a value against an integer over `K` passes to both with the same sign. -/
theorem abs_signed_sub_le {b : Bool} {x : ℝ} {z : ℤ} {K δ : ℝ} (h : |x - (z : ℝ) / K| ≤ δ) :
    |cond b 1 (-1) * x - ((cond b 1 (-1) * z : ℤ) : ℝ) / K| ≤ δ := by
  cases b
  · have e : (cond false 1 (-1) : ℝ) * x - ((cond false 1 (-1) * z : ℤ) : ℝ) / K =
        -(x - (z : ℝ) / K) := by
      simp only [Bool.cond_false]
      push_cast
      ring
    rw [e, abs_neg]
    exact h
  · have e : (cond true 1 (-1) : ℝ) * x - ((cond true 1 (-1) * z : ℤ) : ℝ) / K =
        x - (z : ℝ) / K := by
      simp only [Bool.cond_true]
      push_cast
      ring
    rw [e]
    exact h

/-- The value of the neighbour below a node in `θ` against the entry one step below. -/
theorem abs_eval_theta_sub_step_le (h : ∀ j ≤ 1410, rowTest j = true) (e : Fin 6) {i n : ℕ}
    (hi : i ≤ 1410) (hn : n ≤ 1410) :
    |(entryTable e).eval (i * meshStep) (n * meshStep - meshStep) -
      (thetaPrevValue evenAtAxis (packRow 1410 (rowPack i)) n e : ℝ) / (44 * 2 ^ 430)| ≤
      1 / (44 * 10 ^ 11) := by
  rw [eval_theta_sub_step]
  unfold thetaPrevValue
  by_cases h0 : n = 0
  · have key := abs_eval_sub_slotValue_le h hi (show 1 ≤ 1410 by norm_num) e
    unfold slotValue at key
    rw [ite_eq_left h0, ite_eq_left h0]
    exact abs_signed_sub_le key
  · have key := abs_eval_sub_slotValue_le h hi (show n - 1 ≤ 1410 by omega) e
    unfold slotValue at key
    rw [ite_eq_right h0, ite_eq_right h0]
    exact key

/-- The value of the neighbour above a node in `θ` against the entry one step above. -/
theorem abs_eval_theta_add_step_le (h : ∀ j ≤ 1410, rowTest j = true) (e : Fin 6) {i n : ℕ}
    (hi : i ≤ 1410) (hn : n ≤ 1410) :
    |(entryTable e).eval (i * meshStep) (n * meshStep + meshStep) -
      (thetaNextValue 1410 evenAtEquator (packRow 1410 (rowPack i)) n e : ℝ) /
        (44 * 2 ^ 430)| ≤ 1 / (44 * 10 ^ 11) := by
  rw [eval_theta_add_step]
  unfold thetaNextValue
  by_cases h0 : n = 1410
  · have key := abs_eval_sub_slotValue_le h hi (show 1410 - 1 ≤ 1410 by norm_num) e
    unfold slotValue at key
    rw [ite_eq_left h0, ite_eq_left h0]
    exact abs_signed_sub_le key
  · have key := abs_eval_sub_slotValue_le h hi (show n + 1 ≤ 1410 by omega) e
    unfold slotValue at key
    rw [ite_eq_right h0, ite_eq_right h0]
    exact key

/-- **The second differences in `θ` at the nodes.** If the tests of all rows pass, the centred
second difference in `θ` of the entry `e` at the node `(i π / 2820, n π / 2820)`, `i, n ≤ 1410`,
is at most `secondTheta e` in absolute value. -/
theorem abs_centralDiff_theta_le (h : ∀ j ≤ 1410, rowTest j = true) (e : Fin 6) {i n : ℕ}
    (hi : i ≤ 1410) (hn : n ≤ 1410) :
    |centralDiff meshStep 2 ((entryTable e).eval (i * meshStep)) (n * meshStep)| ≤
      secondTheta e := by
  have h0 := abs_le.mp (abs_eval_theta_sub_step_le h e hi hn)
  have h1 := abs_le.mp (abs_eval_sub_slotValue_le h hi hn e)
  have h2 := abs_le.mp (abs_eval_theta_add_step_le h e hi hn)
  have hb := rowSecondTheta_spec (innerTest_parts (innerTest_of_rowTest (h i hi))).2.2 hn e
  have hK : (0 : ℝ) < 44 * 2 ^ 430 := by positivity
  have hb' : |(thetaNextValue 1410 evenAtEquator (packRow 1410 (rowPack i)) n e : ℝ) /
        (44 * 2 ^ 430) +
      (thetaPrevValue evenAtAxis (packRow 1410 (rowPack i)) n e : ℝ) / (44 * 2 ^ 430) -
        2 * slotValue i n e| ≤ (secondThetaBound e : ℝ) / (44 * 2 ^ 430) := by
    unfold slotValue
    rw [← add_div, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hK]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hb) hK.le
  have hb'' := abs_le.mp hb'
  have hsplit : (secondThetaBound e : ℝ) / (44 * 2 ^ 430) =
      (secondThetaBound e : ℝ) / 2 ^ 430 / 44 := by
    rw [div_div, mul_comm]
  rw [hsplit] at hb''
  have hh := pow_pos meshStep_pos 2
  rw [centralDiff_two, abs_div, abs_of_pos hh, secondTheta]
  refine (div_le_div_of_nonneg_right ?_ hh.le).trans_eq (div_div _ _ _)
  generalize (secondThetaBound e : ℝ) / 2 ^ 430 = H at hb'' ⊢
  generalize (thetaNextValue 1410 evenAtEquator (packRow 1410 (rowPack i)) n e : ℝ) /
    (44 * 2 ^ 430) = N at h2 hb'' ⊢
  generalize (thetaPrevValue evenAtAxis (packRow 1410 (rowPack i)) n e : ℝ) /
    (44 * 2 ^ 430) = P at h0 hb'' ⊢
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, hb''.1, hb''.2]

/-! ### The second derivatives on the plane -/

/-- The factor of the closure of Section 7.3 for the second derivative in `β`:
`(5/24) (1404 h)² + (704 h)² / 8` with `h = π / 2820`, about `0.587`. -/
def closureBeta : ℝ :=
  5 / 24 * (((2 * 700 + 4 : ℕ) : ℝ) * (Real.pi / 2 / (1410 : ℕ))) ^ 2 +
    (((2 * 350 + 4 : ℕ) : ℝ) * (Real.pi / 2 / (1410 : ℕ))) ^ 2 / 8

/-- The factor of the closure of Section 7.3 for the second derivative in `θ`:
`(5/24) (704 h)² + (1404 h)² / 8` with `h = π / 2820`, about `0.434`. -/
def closureTheta : ℝ :=
  5 / 24 * (((2 * 350 + 4 : ℕ) : ℝ) * (Real.pi / 2 / (1410 : ℕ))) ^ 2 +
    (((2 * 700 + 4 : ℕ) : ℝ) * (Real.pi / 2 / (1410 : ℕ))) ^ 2 / 8

/-- The factor of the closure in `β` is at most `0.5867`. -/
theorem closureBeta_le : closureBeta ≤ 5867 / 10000 := by
  unfold closureBeta
  push_cast
  interval

/-- The factor of the closure in `θ` is at most `0.4341`. -/
theorem closureTheta_le : closureTheta ≤ 4341 / 10000 := by
  unfold closureTheta
  push_cast
  interval

/-- **The second derivative in `β` of every entry on the plane** (Section 7.3). If the tests of
all rows pass, `|∂ββ Sₑ| ≤ secondBeta e / (1 - closureBeta)` at every point. -/
theorem abs_dβ_dβ_le (h : ∀ j ≤ 1410, rowTest j = true) (e : Fin 6) (β θ : ℝ) :
    |(dβ (dβ (entryTable e))).eval β θ| ≤ secondBeta e / (1 - closureBeta) :=
  abs_eval_dβ_dβ_le_div_of_quadrant_differences (entryTable e)
    (profile.symGradientTrig_parityAtβ_zero e) (profile.symGradientTrig_parityAtβ_pi_div_two e)
    (profile.symGradientTrig_parityAtθ_zero e) (profile.symGradientTrig_parityAtθ_pi_div_two e)
    (Nβ := 1410) (Nθ := 1410) (by norm_num) (by norm_num)
    (fun _ hi _ hj ↦ abs_centralDiff_beta_le h e hi hj)
    (lt_of_le_of_lt closureBeta_le (by norm_num)) β θ

/-- **The second derivative in `θ` of every entry on the plane** (Section 7.3). If the tests of
all rows pass, `|∂θθ Sₑ| ≤ secondTheta e / (1 - closureTheta)` at every point. -/
theorem abs_dθ_dθ_le (h : ∀ j ≤ 1410, rowTest j = true) (e : Fin 6) (β θ : ℝ) :
    |(dθ (dθ (entryTable e))).eval β θ| ≤ secondTheta e / (1 - closureTheta) :=
  abs_eval_dθ_dθ_le_div_of_quadrant_differences (entryTable e)
    (profile.symGradientTrig_parityAtβ_zero e) (profile.symGradientTrig_parityAtβ_pi_div_two e)
    (profile.symGradientTrig_parityAtθ_zero e) (profile.symGradientTrig_parityAtθ_pi_div_two e)
    (Nβ := 1410) (Nθ := 1410) (by norm_num) (by norm_num)
    (fun _ hi _ hj ↦ abs_centralDiff_theta_le h e hi hj)
    (lt_of_le_of_lt closureTheta_le (by norm_num)) β θ

/-! ### The numbers of the bounds -/

/-- Upper bounds of the hints of the second differences in `β` over `2^430`, in units of
`10⁻⁶`. -/
def betaHint : Fin 6 → ℕ := ![337488, 143464, 11406, 339761, 11429, 17891]

/-- Upper bounds of the hints of the second differences in `θ` over `2^430`, in units of
`10⁻⁶`. -/
def thetaHint : Fin 6 → ℕ := ![91691, 131265, 6879, 85583, 50371, 12441]

/-- The hints of the second differences in `β` are at most `betaHint · 10⁻⁶ · 2^430`. -/
theorem secondBetaBound_le (e : Fin 6) : secondBetaBound e * 10 ^ 6 ≤ betaHint e * 2 ^ 430 := by
  fin_cases e <;> cega

/-- The hints of the second differences in `θ` are at most `thetaHint · 10⁻⁶ · 2^430`. -/
theorem secondThetaBound_le (e : Fin 6) :
    secondThetaBound e * 10 ^ 6 ≤ thetaHint e * 2 ^ 430 := by
  fin_cases e <;> cega

/-- Bounds of the second derivatives in `β` of the six entries. -/
def dBeta : Fin 6 → ℝ := ![15000, 6400, 510, 15100, 510, 800]

/-- Bounds of the second derivatives in `θ` of the six entries. -/
def dTheta : Fin 6 → ℝ := ![2980, 4260, 225, 2780, 1640, 405]

/-- The decimal bounds of the hints give `dBeta`: `(betaHint e · 10⁻⁶ + 4 · 10⁻¹¹) / (44 h²)`
over `1 - 0.5867` is at most `dBeta e`. -/
theorem betaHint_div_le (e : Fin 6) :
    ((betaHint e : ℝ) / 10 ^ 6 + 4 / 10 ^ 11) / (44 * meshStep ^ 2) / (4133 / 10000) ≤
      dBeta e := by
  unfold meshStep
  fin_cases e <;>
    simp only [betaHint, dBeta, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val, Nat.cast_ofNat] <;>
    interval

/-- The decimal bounds of the hints give `dTheta`: `(thetaHint e · 10⁻⁶ + 4 · 10⁻¹¹) / (44 h²)`
over `1 - 0.4341` is at most `dTheta e`. -/
theorem thetaHint_div_le (e : Fin 6) :
    ((thetaHint e : ℝ) / 10 ^ 6 + 4 / 10 ^ 11) / (44 * meshStep ^ 2) / (5659 / 10000) ≤
      dTheta e := by
  unfold meshStep
  fin_cases e <;>
    simp only [thetaHint, dTheta, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val, Nat.cast_ofNat] <;>
    interval

/-- The bound of the second derivative in `β` of the entry `e` is at most `dBeta e`. -/
theorem secondBeta_div_le (e : Fin 6) : secondBeta e / (1 - closureBeta) ≤ dBeta e := by
  have hpos : 0 < 44 * meshStep ^ 2 := by
    have := meshStep_pos
    positivity
  have hc : (secondBetaBound e : ℝ) / 2 ^ 430 ≤ (betaHint e : ℝ) / 10 ^ 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast secondBetaBound_le e
  have h1 : secondBeta e ≤ ((betaHint e : ℝ) / 10 ^ 6 + 4 / 10 ^ 11) / (44 * meshStep ^ 2) :=
    div_le_div_of_nonneg_right (add_le_add_left hc _) hpos.le
  have h2 : (4133 / 10000 : ℝ) ≤ 1 - closureBeta := by linarith [closureBeta_le]
  have h4 : 0 ≤ ((betaHint e : ℝ) / 10 ^ 6 + 4 / 10 ^ 11) / (44 * meshStep ^ 2) := by positivity
  exact ((div_le_div_of_nonneg_right h1 (by linarith)).trans
    (div_le_div_of_nonneg_left h4 (by norm_num) h2)).trans (betaHint_div_le e)

/-- The bound of the second derivative in `θ` of the entry `e` is at most `dTheta e`. -/
theorem secondTheta_div_le (e : Fin 6) : secondTheta e / (1 - closureTheta) ≤ dTheta e := by
  have hpos : 0 < 44 * meshStep ^ 2 := by
    have := meshStep_pos
    positivity
  have hc : (secondThetaBound e : ℝ) / 2 ^ 430 ≤ (thetaHint e : ℝ) / 10 ^ 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast secondThetaBound_le e
  have h1 : secondTheta e ≤
      ((thetaHint e : ℝ) / 10 ^ 6 + 4 / 10 ^ 11) / (44 * meshStep ^ 2) :=
    div_le_div_of_nonneg_right (add_le_add_left hc _) hpos.le
  have h2 : (5659 / 10000 : ℝ) ≤ 1 - closureTheta := by linarith [closureTheta_le]
  have h4 : 0 ≤ ((thetaHint e : ℝ) / 10 ^ 6 + 4 / 10 ^ 11) / (44 * meshStep ^ 2) := by
    positivity
  exact ((div_le_div_of_nonneg_right h1 (by linarith)).trans
    (div_le_div_of_nonneg_left h4 (by norm_num) h2)).trans (thetaHint_div_le e)

/-! ### The form outside the ball -/

/-- The shift of the lower tests is at most `7.612 · 2^430`. -/
theorem lowerShift_le : (lowerShift : ℝ) ≤ 7612 / 1000 * 2 ^ 430 := by
  have h : lowerShift * 1000 ≤ 7612 * 2 ^ 430 := by cega
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  generalize (2 : ℝ) ^ 430 = X at h' ⊢
  linarith

/-- **The form at the nodes outside the ball.** If the tests of all rows pass, then at every
node `(j π / 2820, n π / 2820)` with `869 ≤ j ≤ 1410` and `n ≤ 1410` the form of the six
entries is at least `-(7.612 + 3 · 10⁻¹¹) / 44 · |w|²`, for every `w`. -/
theorem node_lower (h : ∀ j ≤ 1410, rowTest j = true) {j n : ℕ} (hj₀ : 869 ≤ j) (hj : j ≤ 1410)
    (hn : n ≤ 1410) (w : Fin 3 → ℝ) :
    -((7612 / 1000 + 3 / 10 ^ 11) / 44) * ∑ i, w i ^ 2 ≤
      ∑ e, symmetricSixWeight w e * (entryTable e).eval (j * meshStep) (n * meshStep) := by
  have hl := rowLower_spec (rowLower_of_rowTest hj₀ (h j hj)) hn w
  have hS : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  have hT := lowerShift_le
  have hX : (0 : ℝ) < 2 ^ 430 := by positivity
  have hV : -(7612 / 1000 / 44) * ∑ i, w i ^ 2 ≤
      ∑ e, symmetricSixWeight w e * slotValue j n e := by
    have hsum : ∑ e, symmetricSixWeight w e * slotValue j n e =
        (∑ e, symmetricSixWeight w e *
          ((signedSlot 512 n (packRow 1410 (rowPack j) e) : ℤ) : ℝ)) / (44 * 2 ^ 430) := by
      rw [sum_div]
      exact sum_congr rfl fun e _ ↦ by
        unfold slotValue
        rw [mul_div_assoc]
    rw [hsum]
    generalize (2 : ℝ) ^ 430 = X at hT hX ⊢
    rw [le_div_iff₀ (by positivity)]
    calc -(7612 / 1000 / 44) * (∑ i, w i ^ 2) * (44 * X) =
          -(7612 / 1000 * X) * ∑ i, w i ^ 2 := by ring
      _ ≤ -(lowerShift : ℝ) * ∑ i, w i ^ 2 := mul_le_mul_of_nonneg_right (neg_le_neg hT) hS
      _ ≤ _ := hl
  have key := neg_le_sum_symmetricSixWeight_of_abs_sub_le (T := 7612 / 1000 / 44)
    (δ := 1 / (44 * 10 ^ 11)) (fun e ↦ abs_eval_sub_slotValue_le h hj hn e) hV
  refine le_trans (le_of_eq ?_) key
  ring

/-- **The bound outside the ball from the tests of the rows.** If `rowTest j` passes for every
`j ≤ 1410`, then for `β ∈ [869 π / 2820, π/2]`, `θ ∈ [0, π/2]` and every `w` the form of the
frame matrix of the velocity derivative of the November profile is at least `-0.178 |w|²`:
the bound `-0.173` at the nodes and the cost `(23200 + 7700) (π / 2820)² / 8 < 0.0048` of the
estimate of Section 7.4. -/
theorem outer_of_rowTests (h : ∀ j ≤ 1410, rowTest j = true) :
    ∀ β ∈ Icc (869 * meshStep) (Real.pi / 2), ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ w : Fin 3 → ℝ,
      -(178 / 1000) * ∑ i, w i ^ 2 ≤
        ∑ i, ∑ j, w i * w j * (profile.gradientTrig i j).eval β θ := by
  intro β hβ θ hθ w
  have e₀ : 869 * meshStep + ((541 : ℕ) : ℝ) * meshStep = Real.pi / 2 := by
    rw [← meshStep_mul]
    push_cast
    ring
  have e₁ : (0 : ℝ) + ((1410 : ℕ) : ℝ) * meshStep = Real.pi / 2 := by
    rw [← meshStep_mul]
    push_cast
    ring
  have key := le_sum_symmetricSixWeight_of_grid entryTable (a := 869 * meshStep) (c := 0)
    (k₀ := meshStep) (k₁ := meshStep) (D₀ := 23200) (D₁ := 7700)
    (m := -((7612 / 1000 + 3 / 10 ^ 11) / 44)) (n₀ := 541) (n₁ := 1410) (by norm_num)
    (by norm_num) meshStep_pos meshStep_pos (by norm_num) (by norm_num) (d₀ := dBeta)
    (d₁ := dTheta)
    (fun e β _ θ _ ↦ (abs_dβ_dβ_le h e β θ).trans (secondBeta_div_le e))
    (fun e β _ θ _ ↦ (abs_dθ_dθ_le h e β θ).trans (secondTheta_div_le e))
    (by norm_num [dBeta]) (by norm_num [dTheta]) w
    (fun i hi j hj ↦ by
      have hnode := node_lower h (j := 869 + i) (n := j) (by omega) (by omega) hj w
      rwa [show ((869 + i : ℕ) : ℝ) * meshStep = 869 * meshStep + i * meshStep by
        push_cast
        ring, show (j : ℝ) * meshStep = 0 + j * meshStep by ring] at hnode)
    (β := β) (θ := θ) (by rw [e₀]; exact hβ) (by rw [e₁]; exact hθ)
  rw [profile.sum_mul_gradientTrig_eq_sym]
  have hS : 0 ≤ ∑ k, w k ^ 2 := sum_nonneg fun k _ ↦ sq_nonneg _
  have hm : -(178 / 1000 : ℝ) ≤ -((7612 / 1000 + 3 / 10 ^ 11) / 44) -
      (23200 * meshStep ^ 2 + 7700 * meshStep ^ 2) / 8 := by
    unfold meshStep
    push_cast
    interval
  exact (mul_le_mul_of_nonneg_right hm hS).trans key

end NavierStokes.Nonuniqueness.Exact.November.Strain
