/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.MatrixProblem
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Even
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Odd

/-!
# The angular integrals of the matrices of (6.6): what level 8's table gives

## Motivation

An entry of the matrix (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) is, for the
November data, a radial integral whose coefficients are the angular integrals
`∫₀^π aᵢ a'ⱼ g_n sin θ dθ` (`Expansion.angularIntegral`). Level 8 has a table of such integrals
for its own matrix, checked by the kernel. Which of the angular integrals of the November
matrices does that table give?

## The idea

In five of the six entries of `Q` the angular functions `g_n` of the November data are those of
level 8's matrix, and both expansions have `150` angular functions. So for these entries the
integrals are level 8's, and level 8's stored integer `angularModeFixed` is within `7` of `2⁵⁴`
times the integral wherever its row check passes. Level 8 checks the rows of every block that
it stores, and it stores every pair of groups of modes in one of its two orders. The integral
does not change when the two modes and the two frame indices are exchanged, so one order is
enough.

The sixth entry, `Q₂₃`, pairs a `Y` mode with a `Z` mode through the frame indices `(θ, φ)`. Its
angular functions are `cos((2n+1)θ)` in the November data, so its integrals are not in the
table.

## Main results

All for the November data (scope: one example).

* `November.compensationSlot_fp_ne_four`: the frame index pairs of two groups of one kind, and
  the first pair of two groups of different kinds, are not the entry `Q₂₃`.
* `November.abs_angularModeFixed_sub_angularIntegral_le` (all kinds and degrees below `100`, the
  five entries): the stored integer is within `7` of `2⁵⁴` times the November angular integral
  when level 8's check of the row passes.
* `November.abs_angularModeFixed_sub_le_of_blockAngularCheck` (all groups of degree below `100`
  whose block passes the check): the same for the frame index pairs of the block other than
  `Q₂₃`.
* `November.blockAngularCheck_evenGroup`, `blockAngularCheck_oddGroup`: level 8's check passes
  for every stored block of the even and of the odd sector.
* `November.evenHasBlock_or_swap`, `oddHasBlock_or_swap`: every pair of groups has a stored
  block in one of its two orders.
* `November.abs_angularModeFixed_sub_le_or_swap` with `blockAngularCheck_evenGroup_or_swap`,
  `blockAngularCheck_oddGroup_or_swap` (all pairs of groups of each sector, the five entries):
  one of two stored integers, that of the pair of groups or that of the exchanged pair, is
  within `7` of `2⁵⁴` times the angular integral.
* `November.card_evenGroup_mixed`, `card_oddGroup_mixed`: there are `2304` pairs of a `Y` group
  and a `Z` group in the even sector and `2256` in the odd sector. These are the blocks with an
  entry `Q₂₃`.

## Relations

`November.angularIntegral_eq_compensationAngularIntegral` (`MatrixProblem`) identifies the
integrals with level 8's `compensationAngularIntegral`. The table is level 8's:
`angularPairCheck_spec` (`Ball/QMatrix/WeightError.lean`), `evenAngular_all`
(`Ball/QMatrix/Even.lean`) and `oddAngular_all` (`Ball/QMatrix/Odd.lean`), which collect the
kernel checks of the shards `Ball/QMatrix/EvenAngular/` and `OddAngular/`. The groups are
`evenGroup`, `oddGroup` of `Ball/QMatrix/Groups.lean`, and `evenGroupOf_spec`, `oddGroupOf_spec`
give the group of a mode. Their degrees are below `100` by level 8's `evenGroup_degree`,
`oddGroup_degree`. `Expansion.angularIntegral_swap` (`Compensation/EntryIntegral.lean`)
exchanges the two modes.

## What stays open

The angular integrals of the entry `Q₂₃`: `150` integrals for each of the `2304 + 2256` pairs
of a `Y` group and a `Z` group. Their closed form and their fixed-point enclosure are proved
(`Expansion.angularIntegral_eq_collected`, `Expansion.abs_angularIntegral_sub_fixed_le`); a
stored table for them is not built.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): (6.6), p. 63; Section 7.2, p. 66.
-/

@[expose] public noncomputable section

open PDE.Fluid.Stokes.Ball NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.November

/-- The frame index pairs of a block that are not the entry `Q₂₃`: all pairs when the two
groups have the same kind, and the first pair, the entry `Q₁₃`, when one group is of `Y` modes
and the other of `Z` modes. -/
theorem compensationSlot_fp_ne_four {k k' : ModeKind} {j : ℕ} (hj : j < fpCount k k')
    (h : k = k' ∨ j = 0) :
    NavierStokes.Nonuniqueness.Ball.compensationSlot (fpI k k' j) (fpJ k k' j) ≠ 4 := by
  cases k <;> cases k' <;> simp only [fpCount] at hj <;> interval_cases j <;>
    simp_all [fpI, fpJ, NavierStokes.Nonuniqueness.Ball.compensationSlot]

/-- The frame index pairs of the exchanged block: to the pair `j` of the kinds `(k, k')`
corresponds a pair `j'` of the kinds `(k', k)` with the two frame indices exchanged, and the
first pair corresponds to the first pair. -/
theorem exists_fp_swap {k k' : ModeKind} {j : ℕ} (hj : j < fpCount k k') :
    ∃ j', j' < fpCount k' k ∧ fpI k' k j' = fpJ k k' j ∧ fpJ k' k j' = fpI k k' j ∧
      (j = 0 → j' = 0) := by
  cases k <;> cases k' <;> simp only [fpCount] at hj <;> interval_cases j <;>
    first
      | exact ⟨0, by decide⟩
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
      | exact ⟨3, by decide⟩

/-- **Level 8's stored angular values enclose the November angular integrals**, for the five
entries of `Q` other than `Q₂₃`. If the degrees are below `100` and level 8's check of the row
`(k, l, k', l', i, j)` passes, then for each of the `150` angular functions the stored integer
`angularModeFixed` is within `7` of `2⁵⁴` times the angular integral of the November matrices. -/
theorem abs_angularModeFixed_sub_angularIntegral_le {k : ModeKind} {l : ℕ} {k' : ModeKind}
    {l' : ℕ} {i j : Fin 3} (hl : l < 100) (hl' : l' < 100)
    (hc : angularPairCheck k l k' l' i j = true)
    (hs : NavierStokes.Nonuniqueness.Ball.compensationSlot i j ≠ 4) {n : ℕ} (hn : n < 150) :
    |(angularModeFixed k l k' l' i j n : ℝ) -
        2 ^ 54 * compensation.angularIntegral k l k' l' i j n| ≤ 7 := by
  rw [angularIntegral_eq_compensationAngularIntegral k l k' l' hs n]
  exact ((angularPairCheck_spec hl hl' hc).2 n hn).2

/-- **The angular integrals of a block from level 8's table.** For two groups of modes of
degrees below `100` whose block passes level 8's angular check, and a frame index pair of the
block that is not the entry `Q₂₃`, the stored integers are within `7` of `2⁵⁴` times the
November angular integrals. -/
theorem abs_angularModeFixed_sub_le_of_blockAngularCheck {G G' : ModeGroup}
    (hG : G.degree < 100) (hG' : G'.degree < 100) (hb : blockAngularCheck G G' = true) {j : ℕ}
    (hj : j < fpCount G.kind G'.kind) (h : G.kind = G'.kind ∨ j = 0) {n : ℕ} (hn : n < 150) :
    |(angularModeFixed G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
          (fpJ G.kind G'.kind j) n : ℝ) -
        2 ^ 54 * compensation.angularIntegral G.kind G.degree G'.kind G'.degree
          (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) n| ≤ 7 := by
  unfold blockAngularCheck at hb
  exact abs_angularModeFixed_sub_angularIntegral_le hG hG' (natAll_eq_true.mp hb j hj)
    (compensationSlot_fp_ne_four hj h) hn

/-- **The angular integrals of a pair of groups from level 8's table, in either order.** Let
the degrees of `G` and `G'` be below `100`. If the block of `(G, G')` or the block of `(G', G)`
passes level 8's angular check, then for a frame
index pair of `(G, G')` that is not the entry `Q₂₃` a stored integer is within `7` of `2⁵⁴`
times the November angular integral: that of `(G, G')`, or that of `(G', G)` with the two frame
indices exchanged. -/
theorem abs_angularModeFixed_sub_le_or_swap {G G' : ModeGroup} (hG : G.degree < 100)
    (hG' : G'.degree < 100)
    (hb : blockAngularCheck G G' = true ∨ blockAngularCheck G' G = true) {j : ℕ}
    (hj : j < fpCount G.kind G'.kind) (h : G.kind = G'.kind ∨ j = 0) {n : ℕ} (hn : n < 150) :
    |(angularModeFixed G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
          (fpJ G.kind G'.kind j) n : ℝ) -
        2 ^ 54 * compensation.angularIntegral G.kind G.degree G'.kind G'.degree
          (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) n| ≤ 7 ∨
      |(angularModeFixed G'.kind G'.degree G.kind G.degree (fpJ G.kind G'.kind j)
          (fpI G.kind G'.kind j) n : ℝ) -
        2 ^ 54 * compensation.angularIntegral G.kind G.degree G'.kind G'.degree
          (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) n| ≤ 7 := by
  rcases hb with hb | hb
  · exact Or.inl (abs_angularModeFixed_sub_le_of_blockAngularCheck hG hG' hb hj h hn)
  · obtain ⟨j', hj', hI, hJ, h0⟩ := exists_fp_swap hj
    have h' : G'.kind = G.kind ∨ j' = 0 := h.imp Eq.symm h0
    have key := abs_angularModeFixed_sub_le_of_blockAngularCheck hG' hG hb hj' h' hn
    rw [hI, hJ, compensation.angularIntegral_swap G'.kind G'.degree G.kind G.degree] at key
    exact Or.inr key

/-- Level 8's angular check passes for every stored block of two even groups. -/
theorem blockAngularCheck_evenGroup {a b : ℕ} (ha : a < 96) (hb : b < 96)
    (hblock : evenHasBlock (96 * a + b) = true) :
    blockAngularCheck (evenGroup a) (evenGroup b) = true := by
  have h := evenAngular_all (96 * a + b) (by omega)
  unfold evenAngularAt at h
  rw [hblock, show (96 * a + b) / 96 = a by omega, show (96 * a + b) % 96 = b by omega] at h
  simpa using h

/-- Level 8's angular check passes for every stored block of two odd groups. -/
theorem blockAngularCheck_oddGroup {a b : ℕ} (ha : a < 95) (hb : b < 95)
    (hblock : oddHasBlock (95 * a + b) = true) :
    blockAngularCheck (oddGroup a) (oddGroup b) = true := by
  have h := oddAngular_all (95 * a + b) (by omega)
  unfold oddAngularAt at h
  rw [hblock, show (95 * a + b) / 95 = a by omega, show (95 * a + b) % 95 = b by omega] at h
  simpa using h

set_option maxRecDepth 100000 in
/-- Every pair of even groups has a stored block in one of its two orders. -/
theorem evenHasBlock_or_swap : ∀ a : Fin 96, ∀ b : Fin 96,
    (evenHasBlock (96 * a + b) || evenHasBlock (96 * b + a)) = true := by cega

set_option maxRecDepth 100000 in
/-- Every pair of odd groups has a stored block in one of its two orders. -/
theorem oddHasBlock_or_swap : ∀ a : Fin 95, ∀ b : Fin 95,
    (oddHasBlock (95 * a + b) || oddHasBlock (95 * b + a)) = true := by cega

/-- For every pair of even groups, level 8's angular check passes for the block of the pair or
for the block of the exchanged pair. -/
theorem blockAngularCheck_evenGroup_or_swap (a b : Fin 96) :
    blockAngularCheck (evenGroup a) (evenGroup b) = true ∨
      blockAngularCheck (evenGroup b) (evenGroup a) = true := by
  have h := evenHasBlock_or_swap a b
  rw [Bool.or_eq_true] at h
  exact h.imp (blockAngularCheck_evenGroup a.isLt b.isLt)
    (blockAngularCheck_evenGroup b.isLt a.isLt)

/-- For every pair of odd groups, level 8's angular check passes for the block of the pair or
for the block of the exchanged pair. -/
theorem blockAngularCheck_oddGroup_or_swap (a b : Fin 95) :
    blockAngularCheck (oddGroup a) (oddGroup b) = true ∨
      blockAngularCheck (oddGroup b) (oddGroup a) = true := by
  have h := oddHasBlock_or_swap a b
  rw [Bool.or_eq_true] at h
  exact h.imp (blockAngularCheck_oddGroup a.isLt b.isLt)
    (blockAngularCheck_oddGroup b.isLt a.isLt)

set_option maxRecDepth 100000 in
/-- The even sector has `2304 = 48 · 48` pairs of a group of `Y` modes and a group of `Z`
modes: the blocks of the even matrix with an entry `Q₂₃`. -/
theorem card_evenGroup_mixed :
    ((Finset.univ : Finset (Fin 96 × Fin 96)).filter fun p ↦
      (evenGroup p.1).kind = .meridional ∧ (evenGroup p.2).kind = .azimuthal).card = 2304 := by
  cega

set_option maxRecDepth 100000 in
/-- The odd sector has `2256 = 48 · 47` pairs of a group of `Y` modes and a group of `Z`
modes: the blocks of the odd matrix with an entry `Q₂₃`. -/
theorem card_oddGroup_mixed :
    ((Finset.univ : Finset (Fin 95 × Fin 95)).filter fun p ↦
      (oddGroup p.1).kind = .meridional ∧ (oddGroup p.2).kind = .azimuthal).card = 2256 := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
