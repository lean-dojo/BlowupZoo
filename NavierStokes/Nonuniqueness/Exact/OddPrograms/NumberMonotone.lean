/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageNear
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.LeafNear
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The numbers of the row program of a stored odd field are monotone in the caps

## Motivation

The distance of a row of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field of Hou, Wang and
Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43) from the row of the residual table is bounded
by numbers that are formulas in the caps of the weighted sums of the data: the numbers of the
first stages (`stageErr`, `stageSize`), of the vectors of scalars (`vecErr`, `vecSize`) and of
the series (`seriesBound`). Several fields have different caps. Do larger caps give larger
numbers, so that one evaluation at common caps serves all of them?

## The idea

Yes. Every formula is a sum of products of its arguments with numbers that are not negative:
numerals, the distance `δ` and the size `γ` of the node constant of the eigenvalue term, the
sizes of the stored rows. So each formula is monotone in each argument that it reads, and the
proof is the same for every case: one inequality for each argument that occurs.

Which arguments a formula reads is part of the statements. A stage reads the numbers of the
three sources for the five transforms and of the pressure for two. A vector of a field reads
stages of the field only, and a vector of the profile stages of the profile only, so the
numbers of the other side do not enter.

Caps of data on two dyadic grids are compared on the finer one: a cap `a` on the grid `2^-D`
is at most a cap `b` on the grid `2^-D'`, `D ≤ D'`, if `a 2^(D' - D) ≤ b`.

## Main results

All statements are general (scope: all grids, all numbers of columns, all numbers).

* `natCast_div_two_pow_le`: `a / 2^(D + k) ≤ b / 2^(D' + k)` from `a 2^(D' - D) ≤ b`.
* `stageErr_of_le`, `stageSize_of_le`: the numbers of a stage index from `17` on are zero.
* `stageErr_le_stageErr`, `stageSize_le_stageSize`: the numbers of the seventeen stages are
  monotone in the numbers of the sources and of the pressure, for `0 ≤ δ` and `0 ≤ γ`.
* `InverseResidual.vecErr_le_vecErr`, `InverseResidual.vecSize_le_vecSize`: the numbers of a
  vector `v < 23` are monotone in the numbers of the stages on its side of the index `17`.
* `seriesBound_le_seriesBound`: the bound of a series is monotone in the two numbers of its
  vector, for stored rows with `0 ≤ A₁` and `0 ≤ η`.

## Relations

`stageErr`, `stageSize` (`StageNear.lean`); `vecErr`, `vecSize`
(`Exact/InverseResidual/OperatorVecDefs.lean`); `seriesBound`, and `leafErr`, which is made of
`seriesBound`, `vecErr` and `vecSize` (`LeafNear.lean`). Used by
`ExactCert/OddPrograms/RowNumbers.lean`: the numbers of the eigenfunction, of the 25 inverse
fields and of the trial of the November data are below the numbers of common caps, which are
evaluated once.

## What stays open

`leafErr` has no monotone statement of its own here: its user goes through the kinds of the
leaves with `seriesBound_le_seriesBound`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

/-! ### The numbers of a vector are monotone in the numbers of its stages -/

/-- **The summed distance of a vector is monotone in the numbers of the stages that it
reads.** A vector `v < 17` of a field is formed from stages `s < 17`, a vector `17 ≤ v < 23`
of the profile from stages `17 ≤ s`. So if `E s ≤ E' s` and `Ξ s ≤ Ξ' s` for the stages on
the side of `v` (`s < 17 ↔ v < 17`), then `vecErr m L E Ξ v ≤ vecErr m L E' Ξ' v`. For all
grids `m`, all numbers of columns `L` and all vectors `v < 23`; the numbers of the stages on
the other side do not enter. -/
theorem vecErr_le_vecErr {m L : ℕ} {E E' Ξ Ξ' : ℕ → ℝ} {v : ℕ} (hv : v < 23)
    (hE : ∀ s, (s < 17 ↔ v < 17) → E s ≤ E' s) (hΞ : ∀ s, (s < 17 ↔ v < 17) → Ξ s ≤ Ξ' s) :
    vecErr m L E Ξ v ≤ vecErr m L E' Ξ' v := by
  interval_cases v <;> simp only [vecErr] <;>
    first
      | exact hE _ (by decide)
      | (gcongr <;> first | exact hE _ (by decide) | exact hΞ _ (by decide))

/-- **The summed size of a vector is monotone in the sizes of the stages that it reads**: if
`Ξ s ≤ Ξ' s` for the stages on the side of `v` (`s < 17 ↔ v < 17`), then
`vecSize Ξ v ≤ vecSize Ξ' v`. For all vectors `v < 23`. -/
theorem vecSize_le_vecSize {Ξ Ξ' : ℕ → ℝ} {v : ℕ} (hv : v < 23)
    (hΞ : ∀ s, (s < 17 ↔ v < 17) → Ξ s ≤ Ξ' s) : vecSize Ξ v ≤ vecSize Ξ' v := by
  interval_cases v <;> simp only [vecSize] <;>
    first
      | exact hΞ _ (by decide)
      | (gcongr <;> exact hΞ _ (by decide))

end NavierStokes.Nonuniqueness.Exact.InverseResidual

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-! ### Caps on two dyadic grids -/

/-- **A cap on a coarser dyadic grid against a cap on a finer one.** For natural numbers `a`,
`b` and grids `D ≤ D'`: if `a 2^(D' - D) ≤ b`, then `a / 2^(D + k) ≤ b / 2^(D' + k)` for every
`k`. With `k = 0` this compares the two caps in the units of the tables, with `k = 62` their
distances after the words of the modes. For all `a`, `b`, `D`, `D'`, `k`. -/
theorem natCast_div_two_pow_le {D D' a b : ℕ} (hD : D ≤ D') (h : a * 2 ^ (D' - D) ≤ b)
    (k : ℕ) : (a : ℝ) / 2 ^ (D + k) ≤ (b : ℝ) / 2 ^ (D' + k) := by
  have e : (2 : ℝ) ^ (D' + k) = 2 ^ (D + k) * 2 ^ (D' - D) := by
    rw [← pow_add, show D + k + (D' - D) = D' + k by omega]
  have h' : (a : ℝ) * 2 ^ (D' - D) ≤ b := by exact_mod_cast h
  rw [e, ← mul_div_mul_right (a : ℝ) (2 ^ (D + k)) (pow_ne_zero (D' - D) two_ne_zero)]
  exact div_le_div_of_nonneg_right h' (by positivity)

/-! ### The numbers of a stage are monotone in the numbers of the sources -/

section Stages

variable {m L : ℕ} {δ γ : ℝ} {EF EF' ΞF ΞF' : ℕ → ℕ → ℝ} {EP EP' ΞP ΞP' : ℕ → ℝ}

/-- The summed distance of a stage index from `17` on is `0`, the last case of the
definition. For all arguments. -/
theorem stageErr_of_le {s : ℕ} (h : 17 ≤ s) : stageErr m L δ γ EF ΞF EP ΞP s = 0 := by
  rw [← Nat.sub_add_cancel h]
  rfl

/-- The summed size of a stage index from `17` on is `0`, the last case of the definition.
For all arguments. -/
theorem stageSize_of_le {s : ℕ} (h : 17 ≤ s) : stageSize γ ΞF ΞP s = 0 := by
  rw [← Nat.sub_add_cancel h]
  rfl

/-- **The summed distance of a stage is monotone in the numbers of the sources and of the
pressure.** For a distance `0 ≤ δ` and a size `0 ≤ γ` of the node constant of the eigenvalue
term: if `EF c t ≤ EF' c t` and `ΞF c t ≤ ΞF' c t` for the three sources `c < 3` under the five
transforms `t < 5`, and `EP t ≤ EP' t`, `ΞP t ≤ ΞP' t` for the pressure under `t < 2`, then
`stageErr m L δ γ EF ΞF EP ΞP s ≤ stageErr m L δ γ EF' ΞF' EP' ΞP' s` for every stage `s`.
For all grids `m` and numbers of columns `L`. -/
theorem stageErr_le_stageErr (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hEF : ∀ c < 3, ∀ t < 5, EF c t ≤ EF' c t) (hΞF : ∀ c < 3, ∀ t < 5, ΞF c t ≤ ΞF' c t)
    (hEP : ∀ t < 2, EP t ≤ EP' t) (hΞP : ∀ t < 2, ΞP t ≤ ΞP' t) (s : ℕ) :
    stageErr m L δ γ EF ΞF EP ΞP s ≤ stageErr m L δ γ EF' ΞF' EP' ΞP' s := by
  -- the three stages of the eigenvalue term
  have key : ∀ c < 3,
      δ * (ΞF c 4 + EF c 4) + γ * EF c 4 + (L : ℝ) * (1 / 2 ^ (m + 1)) ≤
        δ * (ΞF' c 4 + EF' c 4) + γ * EF' c 4 + (L : ℝ) * (1 / 2 ^ (m + 1)) := fun c hc ↦
    add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left
        (add_le_add (hΞF c hc 4 (by decide)) (hEF c hc 4 (by decide))) hδ)
      (mul_le_mul_of_nonneg_left (hEF c hc 4 (by decide)) hγ)) le_rfl
  rcases Nat.lt_or_ge s 17 with hs | hs
  · rcases Nat.lt_or_ge s 12 with h12 | h12
    · -- the twelve stages of the sources
      interval_cases s <;> simp only [stageErr] <;> exact hEF _ (by decide) _ (by decide)
    · -- the stages of the pressure and of the eigenvalue term
      interval_cases s <;> simp only [stageErr]
      · exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add (hΞP 1 (by decide)) (hEP 1 (by decide)))
            (by positivity))
          (mul_le_mul_of_nonneg_left (hEP 1 (by decide)) (by norm_num))) le_rfl
      · exact mul_le_mul_of_nonneg_left (hEP 0 (by decide)) (by norm_num)
      · exact key 0 (by decide)
      · exact key 1 (by decide)
      · exact key 2 (by decide)
  · exact (le_of_eq (stageErr_of_le hs)).trans (le_of_eq (stageErr_of_le hs).symm)

/-- **The summed size of a stage is monotone in the sizes of the sources and of the
pressure.** For a size `0 ≤ γ` of the node constant of the eigenvalue term: if
`ΞF c t ≤ ΞF' c t` for the three sources `c < 3` under the five transforms `t < 5` and
`ΞP t ≤ ΞP' t` for the pressure under `t < 2`, then
`stageSize γ ΞF ΞP s ≤ stageSize γ ΞF' ΞP' s` for every stage `s`. -/
theorem stageSize_le_stageSize (hγ : 0 ≤ γ) (hΞF : ∀ c < 3, ∀ t < 5, ΞF c t ≤ ΞF' c t)
    (hΞP : ∀ t < 2, ΞP t ≤ ΞP' t) (s : ℕ) :
    stageSize γ ΞF ΞP s ≤ stageSize γ ΞF' ΞP' s := by
  rcases Nat.lt_or_ge s 17 with hs | hs
  · rcases Nat.lt_or_ge s 12 with h12 | h12
    · -- the twelve stages of the sources
      interval_cases s <;> simp only [stageSize] <;> exact hΞF _ (by decide) _ (by decide)
    · -- the stages of the pressure and of the eigenvalue term
      interval_cases s <;> simp only [stageSize]
      · exact mul_le_mul_of_nonneg_left (hΞP 1 (by decide)) (by norm_num)
      · exact mul_le_mul_of_nonneg_left (hΞP 0 (by decide)) (by norm_num)
      · exact mul_le_mul_of_nonneg_left (hΞF 0 (by decide) 4 (by decide)) hγ
      · exact mul_le_mul_of_nonneg_left (hΞF 1 (by decide) 4 (by decide)) hγ
      · exact mul_le_mul_of_nonneg_left (hΞF 2 (by decide) 4 (by decide)) hγ
  · exact (le_of_eq (stageSize_of_le hs)).trans (le_of_eq (stageSize_of_le hs).symm)

end Stages

/-! ### The bound of a series is monotone in the numbers of its vector -/

/-- **The bound of a series is monotone in the two numbers of its vector**: for stored rows
with `0 ≤ A₁` and `0 ≤ η`, a larger summed distance `E` and a larger summed size `Hs` of the
scalars give a larger `seriesBound`. For all numbers. -/
theorem seriesBound_le_seriesBound {E E' Hs Hs' : ℝ} {A₁ : ℤ} {n : ℕ} {η : ℝ} (hA : 0 ≤ A₁)
    (hη : 0 ≤ η) (hE : E ≤ E') (hH : Hs ≤ Hs') :
    seriesBound E Hs A₁ n η ≤ seriesBound E' Hs' A₁ n η := by
  unfold seriesBound
  exact add_le_add (mul_le_mul_of_nonneg_right hE (by exact_mod_cast hA))
    (mul_le_mul_of_nonneg_right hH (mul_nonneg (Nat.cast_nonneg n) hη))

end NavierStokes.Nonuniqueness.Exact.OddPrograms
