/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.RowPairing.NodePrograms
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowsNear
public import Upstream.SymLean.Numerics.PackedRowNearSize

/-!
# What a passed test of a node of a pairing family proves

## Motivation

The kernel tests a node of a pairing family against stored numbers
(`nodeWeightCheck`, `pairFormsCheck` of `NodePrograms.lean`). The rule on the period
(`exists_nodeIntegral_near_pairForm` with `sum_mul_mem_of_intervals`) asks for ends of the
weight, ends of the form of the node, and rows near the rows of the tables with caps of their
sizes. Does a passed test give these?

## The idea

Yes, part by part. The weight of the node lies between the two ends of the weight programs
with the first twenty decimals of `π` (`quarterPeriodWeight_mem_enclosure`), and the test
compares the stored ends with them on integers over a common denominator. The test of the
fields is a conjunction: it is taken apart. A triple of rows near the rows of three tables
with the cap of its program keeps every fact with the stored cap in the place of that cap,
because the test bounds the kernel number `zAbsSum` of each row by the stored cap
(`PackedRowNear.of_zAbsSum_le`).

## Main results

* `quarterPeriodWeight_mem_of_nodeWeightCheck` (scope: all meshes `NB > 0` with a table of
  words that holds `trigTable NB 62`, all guard bits, all denominators `E > 0`, all nodes): a
  passed test gives `wl / E ≤ quarterPeriodWeight (2 NB) a ≤ wu / E`.
* `of_pairFormsCheck` (scope: all records, windows, rows and stored numbers): a passed test
  gives the caps of the rows and the two ends of every form.
* `VelocityRowsNear.of_zAbsSum_le` (scope: all triples of rows near the rows of three
  tables): the triple with a cap that bounds the checked sizes of its three rows.

## Relations

`EigenResidual.quarterPeriodWeight_mem_enclosure`
(`ExactCert/EigenResidual/PeriodWeights.lean`), `orbitDen`, `orbitPiDen`, `piLow20`, `piUp20`
(`Exact/Transport/OrbitWeightPrograms.lean`), `natAll_spec` (SymLean),
`VelocityRowsNear` (`Exact/OddPrograms/RowsNear.lean`), `PackedRowNear.of_zAbsSum_le`
(`Upstream/SymLean/Numerics/PackedRowNearSize.lean`). The sum over the nodes is
`exists_nodeIntegral_near_pairForm` (`PeriodPairing.lean`) with `sum_mul_mem_of_intervals`
(`WeightedSums.lean`).

## What stays open

Nothing here. The family of nodes and its totals are in `ExactCert/OddPairing/`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.RowPairing

open PDE.Analysis CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.InverseResidual NavierStokes.Nonuniqueness.Exact.EigenResidual
open NavierStokes.Nonuniqueness.Exact.Transport NavierStokes.Nonuniqueness.Exact.OddPrograms

/-- **The weight of a node between its two stored ends.** For a table of mesh `NB > 0` that
holds `trigTable NB 62`, a denominator `E > 0` and a node `a`: if the test `nodeWeightCheck`
of the integers `wl`, `wu` passes, then
`wl / E ≤ quarterPeriodWeight (2 NB) a ≤ wu / E`. The weight lies between the two ends of
`quarterPeriodWeight_mem_enclosure`, and the test compares `wl / E` and `wu / E` with these
ends over the denominator `orbitDen NB g * orbitPiDen NB`. -/
theorem quarterPeriodWeight_mem_of_nodeWeightCheck {NB lit : ℕ} (hNB : 0 < NB)
    {words : Binary64WordTree (2 * (4 * NB + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * NB + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable NB 62 k) {g E a : ℕ} (hE : 0 < E)
    {wl wu : ℤ} (h : nodeWeightCheck NB lit g E a wl wu = true) :
    (wl : ℝ) / E ≤ quarterPeriodWeight (2 * NB) a ∧
      quarterPeriodWeight (2 * NB) a ≤ (wu : ℝ) / E := by
  obtain ⟨hl, hu⟩ := quarterPeriodWeight_mem_enclosure hNB hlit hwords g a
  rw [nodeWeightCheck, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  -- the two denominators as real numbers
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((2 * NB : ℕ) : ℝ) := ⟨_, rfl⟩
  have hn0 : 0 < n := by
    rw [hn]
    exact_mod_cast (by omega : 0 < 2 * NB)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = n * 2 ^ (63 + g) := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    positivity
  have eD : ((orbitDen NB g : ℕ) : ℝ) = d := by
    rw [show orbitDen NB g = 2 * NB * 2 ^ (63 + g) from rfl, hd, hn]
    push_cast
    ring
  have eK : ((orbitPiDen NB : ℕ) : ℝ) = 10 ^ 20 * (4 * n) := by
    rw [show orbitPiDen NB = 10 ^ 20 * (4 * (2 * NB)) from rfl, hn]
    push_cast
    ring
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  rw [← hn] at hl hu
  rw [← hd] at hl hu
  constructor
  · -- the lower end
    have c1 : wl * ((orbitDen NB g * orbitPiDen NB : ℕ) : ℤ) ≤
        (E : ℤ) * (pairValue (periodWeightLower NB lit g a) * (orbitPiDen NB : ℕ) +
          ((piLow20 * orbitDen NB g : ℕ) : ℤ)) := h1
    have c2 : (wl : ℝ) * (d * (10 ^ 20 * (4 * n))) ≤
        E * ((pairValue (periodWeightLower NB lit g a) : ℝ) * (10 ^ 20 * (4 * n)) +
          314159265358979323846 * d) := by
      have c3 : ((wl * ((orbitDen NB g * orbitPiDen NB : ℕ) : ℤ) : ℤ) : ℝ) ≤
          (((E : ℤ) * (pairValue (periodWeightLower NB lit g a) * (orbitPiDen NB : ℕ) +
            ((piLow20 * orbitDen NB g : ℕ) : ℤ)) : ℤ) : ℝ) := by exact_mod_cast c1
      push_cast at c3
      rw [eD, eK, show ((piLow20 : ℕ) : ℝ) = 314159265358979323846 by
        rw [piLow20]; norm_num] at c3
      exact c3
    refine le_trans ?_ hl
    rw [div_le_iff₀ hE']
    have c4 : ((pairValue (periodWeightLower NB lit g a) : ℝ) / d +
        3.14159265358979323846 / (4 * n)) * E =
        E * ((pairValue (periodWeightLower NB lit g a) : ℝ) * (10 ^ 20 * (4 * n)) +
          314159265358979323846 * d) / (d * (10 ^ 20 * (4 * n))) := by
      rw [show (3.14159265358979323846 : ℝ) = 314159265358979323846 / 10 ^ 20 by norm_num,
        eq_div_iff (by positivity)]
      field_simp
    rw [c4, le_div_iff₀ (by positivity)]
    exact c2
  · -- the upper end
    have c1 : (E : ℤ) * (pairValue (periodWeightUpper NB lit g a) * (orbitPiDen NB : ℕ) +
          ((piUp20 * orbitDen NB g : ℕ) : ℤ)) ≤
        wu * ((orbitDen NB g * orbitPiDen NB : ℕ) : ℤ) := h2
    have c2 : E * ((pairValue (periodWeightUpper NB lit g a) : ℝ) * (10 ^ 20 * (4 * n)) +
          314159265358979323847 * d) ≤ (wu : ℝ) * (d * (10 ^ 20 * (4 * n))) := by
      have c3 : (((E : ℤ) * (pairValue (periodWeightUpper NB lit g a) * (orbitPiDen NB : ℕ) +
            ((piUp20 * orbitDen NB g : ℕ) : ℤ)) : ℤ) : ℝ) ≤
          ((wu * ((orbitDen NB g * orbitPiDen NB : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast c1
      push_cast at c3
      rw [eD, eK, show ((piUp20 : ℕ) : ℝ) = 314159265358979323847 by
        rw [piUp20]; norm_num] at c3
      exact c3
    refine le_trans hu ?_
    rw [le_div_iff₀ hE']
    have c4 : ((pairValue (periodWeightUpper NB lit g a) : ℝ) / d +
        3.14159265358979323847 / (4 * n)) * E =
        E * ((pairValue (periodWeightUpper NB lit g a) : ℝ) * (10 ^ 20 * (4 * n)) +
          314159265358979323847 * d) / (d * (10 ^ 20 * (4 * n))) := by
      rw [show (3.14159265358979323847 : ℝ) = 314159265358979323847 / 10 ^ 20 by norm_num,
        eq_div_iff (by positivity)]
      field_simp
    rw [c4, div_le_iff₀ (by positivity)]
    exact c2

/-- **What a passed test of the forms of a node gives.** If `pairFormsCheck` passes, then for
every `j < n` the kernel sizes `zAbsSum` of the three rows `X j k` are at most `sx`, those of
the three rows `Y j k` at most `sy`, and the form `pairForm Mo T S (X j) (Y j)` lies between
`formLow` and `formHigh` of the stored number `g j` with its tolerance. -/
theorem of_pairFormsCheck {Mo : OperatorKernel} {T S h rel q fl n : ℕ} {X Y : ℕ → ℕ → ℤ}
    {g : ℕ → ℤ} {sx sy : ℕ} (hc : pairFormsCheck Mo T S h rel q fl n X Y g sx sy = true)
    {j : ℕ} (hj : j < n) :
    (∀ k < 3, zAbsSum Mo.W (2 * T + 1) (X j k) ≤ sx) ∧
      (∀ k < 3, zAbsSum Mo.W (2 * S + 1) (Y j k) ≤ sy) ∧
      formLow h (g j) (formTolerance rel q fl (g j) sx sy) ≤ pairForm Mo T S (X j) (Y j) ∧
      pairForm Mo T S (X j) (Y j) ≤ formHigh h (g j) (formTolerance rel q fl (g j) sx sy) := by
  have h1 := natAll_spec hc hj
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq] at h1
  exact ⟨fun k hk ↦ Nat.le_of_ble_eq_true (natAll_spec h1.1.1.1 hk),
    fun k hk ↦ Nat.le_of_ble_eq_true (natAll_spec h1.1.1.2 hk), h1.1.2, h1.2⟩

variable {Nβ Nθ : ℕ}

/-- **A smaller cap of three rows near the rows of three tables.** If the cap `cap` of the
triple is at most `2^g`, with `g + 1 < W` and `(2T + 1) 2^g < 2^W - 1`, and the kernel sizes
`zAbsSum W (2T + 1)` of the three rows are at most `cap'`, the triple is near the rows of the
tables with the cap `cap'`, at the same scale, parities and distance. -/
theorem _root_.NavierStokes.Nonuniqueness.Exact.OddPrograms.VelocityRowsNear.of_zAbsSum_le
    {W T cap cap' g : ℕ} {σ β ε : ℝ} {π : Fin 3 → ℕ} {X : Fin 3 → ℤ}
    {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ} (h : VelocityRowsNear W T σ π cap X p β ε)
    (hg : g + 1 < W) (hcap : cap ≤ 2 ^ g) (hn : (2 * T + 1) * 2 ^ g < 2 ^ W - 1)
    (hs : ∀ k, zAbsSum W (2 * T + 1) (X k) ≤ cap') : VelocityRowsNear W T σ π cap' X p β ε :=
  fun k ↦ (h k).of_zAbsSum_le hg hcap hn (hs k)

end NavierStokes.Nonuniqueness.Exact.RowPairing
