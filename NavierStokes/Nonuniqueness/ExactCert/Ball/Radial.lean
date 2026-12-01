/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Sector

/-!
# The radial combinations of the November compensation matrix at the nodes

## Motivation

The node weights of a block of the matrix `A` of (6.6) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 63) are computed from the radial combinations
`∑ₘ qₘₙ cos((2m+1) π x / 64)` of the six entries of `Q` at the `768` quadrature nodes. Is the
stored table a table of these combinations of the November `Q`, with the errors that the node
weights allow?

## The idea

The eighteen shards have the rows of level 8's program for the November coefficient rows, with
all slots below `2 ^ 64`. `radialTable_of_rows` turns this, with the total of the absolute
coefficients, into the two enclosures of `RadialTable`.

## Main results

All for one example, the November `Q`.

* `gNode_eq`, `gNode_high`: the two facts of the shards.
* `radialTable_compensation`: `gNode` is a table of radial combinations of the November `Q`.
* `budgets_compensation`: the facts about the November `Q` that the entries of a sector need,
  for all pairs of modes; `budgets_compensation_rate4`, `_rate6`, `_rate8`, `_rate10`: the same
  with smaller remainder constants for pairs of modes whose rates add up to at most `4`, `6`,
  `8`, `10`.
* `compensation_angular`: the families of the expansion are the constant `angular`.

## Relations

`radialTable_of_rows` (`Exact/Ball/Pairing/Weights.lean`), `rowsOf_compensation`,
`coefficientRows_total` (`Rows.lean`), `gNode` (`Nodes.lean`), `angular` (`Families.lean`). The
collectors of the two sectors use `budgets_compensation`.

## What stays open

Nothing here. Written by `Computation/Exact/generate-ball-pairing.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Pairing

private theorem gNode_of_shard {lit : ℕ} {rows : List ℕ} {h : ℕ}
    (spec : ∀ r : Fin 256, slot (136 * 150) r lit =
      gNodeRowWith rows 0 (8 * h + r / 32) (r % 32)) {k : ℕ} (hh : k / 32 / 8 = h) :
    slot (136 * 150) (32 * (k / 32 % 8) + k % 32) lit =
      gNodeRowWith rows 0 (k / 32) (k % 32) := by
  rw [spec ⟨32 * (k / 32 % 8) + k % 32, by omega⟩]
  congr 1 <;> (dsimp only; omega)

/-- At each of the `768` nodes and for each entry, the stored row is the row of level 8's
program for the November coefficient rows. -/
theorem gNode_eq {k : ℕ} (hk : k < 768) (s : Fin 6) :
    gNode k s = gNodeRowWith (coefficientRows s) 0 (k / 32) (k % 32) := by
  unfold gNode coefficientRows
  rcases (show k / 32 / 8 = 0 ∨ k / 32 / 8 = 1 ∨ k / 32 / 8 = 2 by omega) with hh | hh | hh <;>
    fin_cases s <;> rw [hh] <;>
    first
    | exact gNode_of_shard gRowsS0H0_spec hh
    | exact gNode_of_shard gRowsS0H1_spec hh
    | exact gNode_of_shard gRowsS0H2_spec hh
    | exact gNode_of_shard gRowsS1H0_spec hh
    | exact gNode_of_shard gRowsS1H1_spec hh
    | exact gNode_of_shard gRowsS1H2_spec hh
    | exact gNode_of_shard gRowsS2H0_spec hh
    | exact gNode_of_shard gRowsS2H1_spec hh
    | exact gNode_of_shard gRowsS2H2_spec hh
    | exact gNode_of_shard gRowsS3H0_spec hh
    | exact gNode_of_shard gRowsS3H1_spec hh
    | exact gNode_of_shard gRowsS3H2_spec hh
    | exact gNode_of_shard gRowsS4H0_spec hh
    | exact gNode_of_shard gRowsS4H1_spec hh
    | exact gNode_of_shard gRowsS4H2_spec hh
    | exact gNode_of_shard gRowsS5H0_spec hh
    | exact gNode_of_shard gRowsS5H1_spec hh
    | exact gNode_of_shard gRowsS5H2_spec hh

/-- Every slot of every stored row lies below `2 ^ 64`. -/
theorem gNode_high {k : ℕ} (hk : k < 768) (s : Fin 6) :
    Nat.land (gNode k s) gHighMask = 0 := by
  unfold gNode
  rcases (show k / 32 / 8 = 0 ∨ k / 32 / 8 = 1 ∨ k / 32 / 8 = 2 by omega) with hh | hh | hh <;>
    fin_cases s <;> rw [hh] <;>
    first
    | exact gRowsS0H0_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS0H1_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS0H2_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS1H0_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS1H1_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS1H2_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS2H0_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS2H1_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS2H2_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS3H0_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS3H1_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS3H2_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS4H0_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS4H1_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS4H2_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS5H0_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS5H1_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩
    | exact gRowsS5H2_high ⟨32 * (k / 32 % 8) + k % 32, by omega⟩

/-- **The table of radial combinations of the November `Q`.** -/
theorem radialTable_compensation : RadialTable compensation gNode :=
  radialTable_of_rows rowsOf_compensation (fun _ hk s ↦ gNode_eq hk s)
    (fun _ hk s ↦ gNode_high hk s) coefficientRows_total

/-- **The facts about the November `Q`** that the entries of a sector need, for
all pairs of modes: the Dirichlet radial family, the
table `gNode`, the two budgets `516` and `13 * 10 ^ 98`, and the remainder constant `2 ^ (-43)`. -/
theorem budgets_compensation : Budgets compensation gNode (25 / 2) (13 * 10 ^ 98) (1 / 2 ^ 43) :=
  ⟨radialDirichlet_compensation, radialTable_compensation,
    fun s ρ hρ ↦ compensation_slope s ρ (by linarith),
    compensation_remainder, remainder_constant_le⟩

/-- **The facts about the November `Q`** that the entries of a sector need, for
pairs of modes whose rates add up to at most `4`: the Dirichlet radial family, the
table `gNode`, the two budgets `516` and `5 * 10 ^ 92`, and the remainder constant `2 ^ (-63)`. -/
theorem budgets_compensation_rate4 : Budgets compensation gNode (4) (5 * 10 ^ 92) (1 / 2 ^ 63) :=
  ⟨radialDirichlet_compensation, radialTable_compensation,
    fun s ρ hρ ↦ compensation_slope s ρ (by linarith),
    compensation_remainder_rate4, remainder_constant_rate4_le⟩

/-- **The facts about the November `Q`** that the entries of a sector need, for
pairs of modes whose rates add up to at most `6`: the Dirichlet radial family, the
table `gNode`, the two budgets `516` and `22 * 10 ^ 93`, and the remainder constant `2 ^ (-59)`. -/
theorem budgets_compensation_rate6 : Budgets compensation gNode (6) (22 * 10 ^ 93) (1 / 2 ^ 59) :=
  ⟨radialDirichlet_compensation, radialTable_compensation,
    fun s ρ hρ ↦ compensation_slope s ρ (by linarith),
    compensation_remainder_rate6, remainder_constant_rate6_le⟩

/-- **The facts about the November `Q`** that the entries of a sector need, for
pairs of modes whose rates add up to at most `8`: the Dirichlet radial family, the
table `gNode`, the two budgets `516` and `77 * 10 ^ 94`, and the remainder constant `2 ^ (-54)`. -/
theorem budgets_compensation_rate8 : Budgets compensation gNode (8) (77 * 10 ^ 94) (1 / 2 ^ 54) :=
  ⟨radialDirichlet_compensation, radialTable_compensation,
    fun s ρ hρ ↦ compensation_slope s ρ (by linarith),
    compensation_remainder_rate8, remainder_constant_rate8_le⟩

/-- **The facts about the November `Q`** that the entries of a sector need, for
pairs of modes whose rates add up to at most `10`: the Dirichlet radial family, the
table `gNode`, the two budgets `516` and `23 * 10 ^ 96`, and the remainder constant `2 ^ (-49)`. -/
theorem budgets_compensation_rate10 : Budgets compensation gNode (10) (23 * 10 ^ 96) (1 / 2 ^ 49) :=
  ⟨radialDirichlet_compensation, radialTable_compensation,
    fun s ρ hρ ↦ compensation_slope s ρ (by linarith),
    compensation_remainder_rate10, remainder_constant_rate10_le⟩


/-- The families of the expansion `compensation` are `angular`. -/
theorem compensation_angular : compensation.angular = angular :=
  rfl

end NavierStokes.Nonuniqueness.Exact.November
