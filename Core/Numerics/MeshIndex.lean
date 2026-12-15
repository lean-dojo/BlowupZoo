/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Numerics.Certificates.CellPairs.Mesh

/-!
# The cell of a mesh that holds a point

## Motivation

A certificate that is checked cell by cell on a mesh `y₀, y₁, …, yₙ` gives one number for each
cell; to read these numbers as a function of the point, each point of `[y₀, yₙ]` needs the index
of a cell that holds it. Chen and Hou check the stability conditions of their Part I in this way,
on the cells of the mesh of Part II, Appendix C.1 (question `bb-assumed`). PDEAtlas's
`CAS.Numerics.CellPairs.exists_mem_cell` says that a cell exists, but it chooses none, and it
allows the unbounded cell `n`.

## The idea

The index of `t` is the largest `k ≤ n - 1` with `y_k ≤ t` (`Nat.findGreatest`). If `n > 0`
and `y₀ ≤ t ≤ yₙ`, there is such a `k`, so `y_k ≤ t`; and either `k + 1 ≤ n - 1`, and then
`y_{k+1} > t` because `k` is the largest, or `k + 1 = n` and `t ≤ yₙ` by hypothesis. The mesh
need not be monotone.

## Main results

* `Core.meshIndex`: the index of the cell of a point (definition).
* `Core.meshIndex_lt`: for `n > 0` the index is one of the `n` cells `0, …, n - 1`.
* `Core.mem_cell_meshIndex`: for `n > 0` a point of `[y₀, yₙ]` lies in the closed cell
  `[y_k, y_{k+1}]` of its index.

## Relations

The cells are PDEAtlas's `CAS.Numerics.CellPairs.cell`. The proof of
`CAS.Numerics.CellPairs.exists_mem_cell_of_mem_cell_coarsen` takes the same largest index inside
a block, without naming it. `Boussinesq.BoundaryBlowup.CellTables.toTables` reads the tables of
the cells of Part I, Appendix D.1 through this index.

## What stays open

Nothing about the statements. The definition and its two lemmas are general and belong in
PDEAtlas, next to `CAS.Numerics.CellPairs.exists_mem_cell`.
-/

@[expose] public noncomputable section

namespace Core

open CAS.Numerics.CellPairs

/-- The cell of the mesh `y₀, y₁, …, yₙ` to which a point `t` is assigned: the largest `k < n`
with `y_k ≤ t` (and `0` if there is none). For `n > 0` and `y₀ ≤ t ≤ yₙ` the point lies in the
closed cell `[y_k, y_{k+1}]` (`mem_cell_meshIndex`). -/
def meshIndex (y : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℕ :=
  Nat.findGreatest (fun k ↦ y k ≤ t) (n - 1)

variable {y : ℕ → ℝ} {n : ℕ} {t : ℝ}

/-- For `n > 0` the assigned cell is one of the `n` cells `0, …, n - 1`. -/
theorem meshIndex_lt (hn : 0 < n) : meshIndex y n t < n :=
  (Nat.findGreatest_le _).trans_lt (Nat.sub_lt hn one_pos)

/-- For `n > 0` a point of `[y₀, yₙ]` lies in its assigned cell `[y_k, y_{k+1}]`,
`k = meshIndex y n t`. The mesh need not be monotone. -/
theorem mem_cell_meshIndex (hn : 0 < n) (h0 : y 0 ≤ t) (hn' : t ≤ y n) :
    t ∈ cell y n (meshIndex y n t) := by
  refine ⟨Nat.findGreatest_spec (P := fun k ↦ y k ≤ t) (Nat.zero_le _) h0, fun hk ↦ ?_⟩
  by_cases h : meshIndex y n t < n - 1
  · exact (not_le.1 (Nat.findGreatest_is_greatest (P := fun k ↦ y k ≤ t)
      (Nat.lt_succ_self _) (by unfold meshIndex at h; omega))).le
  · have h' : meshIndex y n t + 1 = n := by omega
    rw [h']
    exact hn'

end Core
