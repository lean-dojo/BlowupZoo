/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.OrbitWeightPrograms
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.PeriodOrbitForm

/-!
# What the test of the weights of a row proves

## Motivation

The bound of the Gram form of the fields `F_j^U` from its rows
(`integral_norm_sq_sum_smul_forcingEven_le_of_rows`, `Exact/Transport/ForcingEven.lean`) takes
numbers `a_j ≥ w⁺_j + 2 max(w⁻_j, 0)` and `b_j ≥ 8 max(w⁻_j, 0)` for the two weights of the
orbit of each row. Does the kernel test `orbitWeightCheck` give them?

## The idea

The enclosures of the two weights of the minus orbit (`quarterPeriodWeight_mem_enclosure`) add
up to `L ≤ w⁻ ≤ U`. The four weights of the orbit add up to `π / N`
(`orbitPlusWeight_add_orbitMinusWeight`), so `w⁺ + 2 max(w⁻, 0)` is `π / N + w⁻` or
`π / N - w⁻`, at most `π⁺/N + U` and `π⁺/N - L`, and `8 max(w⁻, 0) ≤ 8 max(U, 0)`. The test
states these three bounds for `A / E` and `B / E` on natural numbers, cleared of denominators.

## Main results

* `orbitMinusWeight_mem` (scope: all meshes with a table that holds `trigTable (H + 1) 62`, all
  guard bits, all rows): `L ≤ w⁻ ≤ U` with the ends of the programs.
* `orbitWeights_le_of_check` (the same scope, all `E > 0`): if the test passes for `A`, `B`,
  then `w⁺ + 2 max(w⁻, 0) ≤ A / E` and `8 max(w⁻, 0) ≤ B / E`.

## Relations

`orbitPlusWeight`, `orbitMinusWeight`, `orbitPlusWeight_add_orbitMinusWeight`
(`Upstream/PDEAtlas/.../PeriodOrbitForm.lean`); `quarterPeriodWeight_mem_enclosure`
(`ExactCert/EigenResidual/PeriodWeights.lean`); the programs of
`Exact/Transport/OrbitWeightPrograms.lean`. The instance for the rows of (4.83) is
`ExactCert/ForcingGram/WeightSums.lean`.

## What stays open

Nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Transport

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.Nonuniqueness.Exact.EigenResidual

variable {H lit g : ℕ}

/-- **The enclosure of the weight of the minus orbit of a row.** For a table of the mesh
`H + 1` that holds `trigTable (H + 1) 62` and every row `j`, with `N = 2 (H + 1)`,
`D = N 2^(63 + g)`: `(lP - lN)/D + 2 π⁻/(4N) ≤ w⁻_j ≤ (uP - uN)/D + 2 π⁺/(4N)` for the parts of
the programs `orbitLowPos`, `orbitLowNeg`, `orbitUpPos`, `orbitUpNeg`. -/
theorem orbitMinusWeight_mem {words : Binary64WordTree (2 * (4 * (H + 1) + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * (H + 1) + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable (H + 1) 62 k) (j : ℕ) :
    ((orbitLowPos (H + 1) lit g j : ℝ) - orbitLowNeg (H + 1) lit g j) /
          (((2 * (H + 1) : ℕ) : ℝ) * 2 ^ (63 + g)) +
        2 * (3.14159265358979323846 / (4 * ((2 * (H + 1) : ℕ) : ℝ))) ≤ orbitMinusWeight H j ∧
      orbitMinusWeight H j ≤ ((orbitUpPos (H + 1) lit g j : ℝ) - orbitUpNeg (H + 1) lit g j) /
          (((2 * (H + 1) : ℕ) : ℝ) * 2 ^ (63 + g)) +
        2 * (3.14159265358979323847 / (4 * ((2 * (H + 1) : ℕ) : ℝ))) := by
  have h1 := quarterPeriodWeight_mem_enclosure (NB := H + 1) (Nat.succ_pos H) hlit hwords g
    (orbitNodeOne (H + 1) j)
  have h2 := quarterPeriodWeight_mem_enclosure (NB := H + 1) (Nat.succ_pos H) hlit hwords g
    (orbitNodeTwo (H + 1) j)
  have e1 : orbitNodeOne (H + 1) j = 2 * (H + 1) + (j + 1) := rfl
  have e2 : orbitNodeTwo (H + 1) j = 4 * (H + 1) - (j + 1) := rfl
  rw [e1] at h1
  rw [e2] at h2
  have hD : (0 : ℝ) < ((2 * (H + 1) : ℕ) : ℝ) * 2 ^ (63 + g) := by positivity
  unfold orbitMinusWeight orbitLowPos orbitLowNeg orbitUpPos orbitUpNeg
  rw [e1, e2]
  simp only [pairValue, Nat.add_eq] at h1 h2 ⊢
  push_cast at h1 h2 ⊢
  constructor
  · have := add_le_add h1.1 h2.1
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring
  · have := add_le_add h1.2 h2.2
    refine le_trans this (le_of_eq ?_)
    field_simp
    ring

/-- **The weights of a row from the test.** For a table of the mesh `H + 1` that holds
`trigTable (H + 1) 62`, every row `j < H` and `E > 0`: if `orbitWeightCheck (H + 1) lit g E j A B`
passes, then `w⁺_j + 2 max(w⁻_j, 0) ≤ A / E` and `8 max(w⁻_j, 0) ≤ B / E`, the hypotheses on
`a j`, `b j` of the bound of the Gram form from the rows. -/
theorem orbitWeights_le_of_check {words : Binary64WordTree (2 * (4 * (H + 1) + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * (H + 1) + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable (H + 1) 62 k) {j : ℕ} (hj : j < H)
    {E A B : ℕ} (hE : 0 < E) (h : orbitWeightCheck (H + 1) lit g E j A B = true) :
    orbitPlusWeight H j + 2 * max (orbitMinusWeight H j) 0 ≤ (A : ℝ) / E ∧
      8 * max (orbitMinusWeight H j) 0 ≤ (B : ℝ) / E := by
  obtain ⟨hL, hU⟩ := orbitMinusWeight_mem (g := g) hlit hwords j
  have hsum := orbitPlusWeight_add_orbitMinusWeight hj
  have hπ1 := Real.pi_gt_d20
  have hπ2 := Real.pi_lt_d20
  -- the three parts of the test as inequalities of real numbers
  unfold orbitWeightCheck at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨c1, c2, c3⟩ := h
  have c1' := (Nat.cast_le (α := ℝ)).mpr c1
  have c2' := (Nat.cast_le (α := ℝ)).mpr c2
  have c3' := (Nat.cast_le (α := ℝ)).mpr c3
  have hDK : orbitDen (H + 1) g = 2 * (H + 1) * 2 ^ (63 + g) := rfl
  have hK : orbitPiDen (H + 1) = 10 ^ 20 * (4 * (2 * (H + 1))) := rfl
  simp only [hDK, hK, piUp20, piLow20] at c1' c2' c3'
  push_cast at c1' c2' c3' hL hU hsum
  -- names for the real quantities
  set N : ℝ := 2 * ((H : ℝ) + 1) with hN
  set D : ℝ := N * 2 ^ (63 + g) with hDdef
  have hN0 : 0 < N := by positivity
  have hD0 : 0 < D := by positivity
  have hE0 : (0 : ℝ) < E := by exact_mod_cast hE
  generalize (orbitUpPos (H + 1) lit g j : ℝ) = uP at c1' c3' hU
  generalize (orbitUpNeg (H + 1) lit g j : ℝ) = uN at c1' c3' hU
  generalize (orbitLowPos (H + 1) lit g j : ℝ) = lP at c2' hL
  generalize (orbitLowNeg (H + 1) lit g j : ℝ) = lN at c2' hL
  generalize orbitMinusWeight H j = wm at hL hU hsum ⊢
  generalize orbitPlusWeight H j = wp at hsum ⊢
  have hwp : wp = Real.pi / N - wm := by linarith
  -- the three bounds over `E`
  have b1 : 3.14159265358979323847 / N + ((uP - uN) / D +
      2 * (3.14159265358979323847 / (4 * N))) ≤ (A : ℝ) / E := by
    rw [le_div_iff₀ hE0]
    have e : (3.14159265358979323847 / N + ((uP - uN) / D +
        2 * (3.14159265358979323847 / (4 * N)))) * E =
        (E * (6 * 314159265358979323847 * D + uP * (10 ^ 20 * (4 * N))) -
          E * (uN * (10 ^ 20 * (4 * N)))) / (D * (10 ^ 20 * (4 * N))) := by
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  have b2 : 3.14159265358979323847 / N - ((lP - lN) / D +
      2 * (3.14159265358979323846 / (4 * N))) ≤ (A : ℝ) / E := by
    rw [le_div_iff₀ hE0]
    have e : (3.14159265358979323847 / N - ((lP - lN) / D +
        2 * (3.14159265358979323846 / (4 * N)))) * E =
        (E * (4 * 314159265358979323847 * D + lN * (10 ^ 20 * (4 * N))) -
          E * (2 * 314159265358979323846 * D + lP * (10 ^ 20 * (4 * N)))) /
            (D * (10 ^ 20 * (4 * N))) := by
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  have b3 : 8 * ((uP - uN) / D + 2 * (3.14159265358979323847 / (4 * N))) ≤ (B : ℝ) / E := by
    rw [le_div_iff₀ hE0]
    have e : 8 * ((uP - uN) / D + 2 * (3.14159265358979323847 / (4 * N))) * E =
        (8 * E * (uP * (10 ^ 20 * (4 * N)) + 2 * 314159265358979323847 * D) -
          8 * E * (uN * (10 ^ 20 * (4 * N)))) / (D * (10 ^ 20 * (4 * N))) := by
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  have hπN : Real.pi / N ≤ 3.14159265358979323847 / N :=
    div_le_div_of_nonneg_right hπ2.le hN0.le
  have hB0 : (0 : ℝ) ≤ (B : ℝ) / E := by positivity
  rw [hwp]
  rcases le_total 0 wm with h0 | h0
  · rw [max_eq_left h0]
    exact ⟨by linarith, by linarith⟩
  · rw [max_eq_right h0]
    exact ⟨by linarith, by linarith⟩

end NavierStokes.Nonuniqueness.Exact.Transport
