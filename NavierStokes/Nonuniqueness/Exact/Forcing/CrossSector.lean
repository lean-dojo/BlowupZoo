/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.NovemberFieldRows
public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossNumerators

/-!
# Sector data with fields that have no modes

## Motivation

The bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and
46) is tested on the cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩` of the fields `q_i = Q ψ̄_i / λ̄_i` and
the stored odd inverse fields `Φ_j`. The node kernel pairs the fields of one list of sector
data, so a list must hold the `25` eigenfunctions and, after them, fields that have a table and
no modes. Such a list is longer than the field stride `25` of the odd sector. Is the odd sector
valid at a larger stride, and what do the rows of the longer list stand for?

## The idea

Two facts, each for every sector. The strides enter the facts about a sector through five
conditions only: `80 S = 256 F`, `0 < F`, `F < 100`, and for every group of modes
`F · size ≤ 1024` and `size < S`. A valid sector has groups of at most `32` modes, so it is
valid at every pair of strides with `80 S' = 256 F'`, `0 < F' ≤ 32` and `32 < S'`. No kernel
check is needed. For the odd sector the pair is `S' = 96`, `F' = 30`.

A field without modes has the coordinate `0` and the numerator `0` on every mode. The theorem
on the rows of the fields (`RowSector.Valid.abs_fieldTrig_sub_le`) asks, for every field, the
distance of the numerators to the coordinates and two weighted sums of the numerators. For a
column of zeros the distance is `0` and both sums are `0`. So the theorem holds for the longer
list with the same error bound, and the frame components of the new fields are `0`: with the
theorem their rows are within the error bound of zero.

## Main results

* `padCoeff n C` (a definition, all `n`, all coordinate tables): the coordinates of the fields
  of `C`, then columns of zeros, for `n` fields.
* `groupFactsOk_of_strides`, `RowSector.Valid.of_strides` (scope: all valid sectors, all strides
  with `80 S' = 256 F'`, `0 < F' ≤ 32`, `32 < S'`): the sector is valid at the new strides.
* `RowSector.frame_padCoeff_of_lt`, `RowSector.frame_padCoeff_of_not_lt` (all sectors, all
  coordinate tables): the frame components of the first fields are those of `C`, the others
  are `0`.
* `abs_rowCw_padNum_le` (all modes, numerators and fields): the bound `2 ^ 163` of the
  coefficients passes to the padded numerators.
* `RowSector.Valid.abs_fieldTrig_padNum_sub_le` (scope: all valid sectors, all sector data that
  hold the sector with padded numerators, all nodes, fields, components and angles): the rows
  are within `psiError` of the frame components, with the three sums of the first `m` fields.
  For a field without modes the frame components are `0`
  (`RowSector.frame_padCoeff_of_not_lt`), which gives the hypothesis `hfb` of
  `nodeOut_cs_cross`.
* `November.crossCoeff`, `November.crossRows_valid`, `November.frame_crossCoeff_of_lt`,
  `November.frame_crossCoeff_of_not_lt` (one example): the odd sector at the strides `96`,
  `30`, with the coordinates of the `25` odd eigenvectors and `5` columns of zeros.

## Relations

Uses `RowSector.Valid.abs_fieldTrig_sub_le`, `RowSector.frame`, `RowSector.Data`,
`oddRows_valid` (`Forcing/FieldRows.lean`), level 8's `groupFactsOk_mem`
(`Ball/QGram/FieldRowsData.lean`), `rowCw` (`Forcing/RowPrograms.lean`), `padNum`
(`Forcing/CrossNumerators.lean`) and `oddCoeff` (`Forcing/NovemberFieldRows.lean`).
The generated sector data `crossPsiData` (`ExactCert/OddCross/PsiData.lean`) hold the odd sector
for `crossPsiNum`; `November.crossPsiData_spec` and `November.abs_fieldTrig_crossPsi_sub_le`
(`Exact/OddFields/BallCrossNode.lean`) are the instances, with
`November.abs_fieldTrig_crossPsi_table_le` for the five fields without modes, and
`November.oddCross_node_cs` there uses them.

## What stays open

`groupFactsOk_of_strides` is about level 8's `groupFactsOk` and belongs next to
`groupFactsOk_mem`. A stride above `32` is not reached this way: the first odd group has `32`
modes and the kernel packs `F · 32` slots in `1024`.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics
open PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-! ### The strides of a valid sector -/

/-- **The size conditions of the groups at other strides.** If a list of groups passes
`groupFactsOk` for some strides, it passes for every field stride `F' ≤ 32` and every spread
stride `S' > 32`: a group has at most `32` modes, so `F' · size ≤ 1024` and `size < S'`. -/
theorem groupFactsOk_of_strides {S N F S' F' : ℕ} {L : List ModeGroup}
    (h : groupFactsOk S N F L = true) (hF : F' ≤ 32) (hS : 32 < S') :
    groupFactsOk S' N F' L = true := by
  unfold groupFactsOk
  refine List.all_eq_true.mpr fun g hg ↦ ?_
  obtain ⟨h1, h2, -, h4, -, h6, h7⟩ := groupFactsOk_mem h hg
  have h3 : F' * g.size ≤ 1024 := (Nat.mul_le_mul hF h2).trans (by norm_num)
  have h5 : g.size < S' := lt_of_le_of_lt h2 hS
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

namespace RowSector.Valid

variable {N S F : ℕ} {𝒮 : RowSector N}

/-- **A valid sector is valid at other strides.** If the sector is valid for some strides, it
is valid for every spread stride `S'` and field stride `F'` with `80 S' = 256 F'`,
`0 < F' ≤ 32` and `32 < S'`. Only the fields `sf`, `f_pos`, `f_lt` and `facts` depend on the
strides, and the groups have at most `32` modes (`groupFactsOk_of_strides`). -/
theorem of_strides (h𝒮 : 𝒮.Valid S F) {S' F' : ℕ} (hsf : 80 * S' = 256 * F') (hF : 0 < F')
    (hF' : F' ≤ 32) (hS : 32 < S') : 𝒮.Valid S' F' where
  sf := hsf
  f_pos := hF
  f_lt := lt_of_le_of_lt hF' (by norm_num)
  tile := h𝒮.tile
  facts := groupFactsOk_of_strides h𝒮.facts hF' hS
  ngroups := h𝒮.ngroups
  group_mode := h𝒮.group_mode
  check := h𝒮.check
  root_near := h𝒮.root_near
  root_zero := h𝒮.root_zero
  one_lt := h𝒮.one_lt
  amp_le := h𝒮.amp_le
  weight_le := h𝒮.weight_le
  node := fun hv huv k hk I ↦ h𝒮.node hv huv k hk I

end RowSector.Valid

/-! ### Fields without modes -/

/-- **The coordinates of the fields of `C` followed by columns of zeros**, for `n` fields: the
coordinate `C p a` for a field `a` of `C` and `0` for every later field. -/
def padCoeff {N m : ℕ} (n : ℕ) (C : Fin N → Fin m → ℝ) (p : Fin N) (a : Fin n) : ℝ :=
  if h : (a : ℕ) < m then C p ⟨a, h⟩ else 0

namespace RowSector

variable {N : ℕ} (𝒮 : RowSector N)

/-- The frame components of a field of `C` in the longer list are those of `C`. Each term of
the sum over the modes has the same coordinate. -/
theorem frame_padCoeff_of_lt {m n : ℕ} (C : Fin N → Fin m → ℝ) (a : Fin n)
    (h : (a : ℕ) < m) (r θ : ℝ) (I : Fin 3) :
    𝒮.frame (padCoeff n C) a r θ I = 𝒮.frame C ⟨a, h⟩ r θ I := by
  unfold RowSector.frame
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [padCoeff, h, ↓reduceDIte]

/-- The frame components of a field without modes are `0`: every coordinate is `0`. -/
theorem frame_padCoeff_of_not_lt {m n : ℕ} (C : Fin N → Fin m → ℝ) (a : Fin n)
    (h : ¬(a : ℕ) < m) (r θ : ℝ) (I : Fin 3) : 𝒮.frame (padCoeff n C) a r θ I = 0 := by
  unfold RowSector.frame
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [padCoeff, h, ↓reduceDIte, zero_mul]

end RowSector

/-- **The bound of the coefficients passes to the padded numerators.** If the coefficients
`rowCw mode num k a` of the mode `k` in the fields `a < m` are at most `2 ^ 163` in absolute
value, so are those of the padded numerators in every field: a later field has the
coefficient `0`. -/
theorem abs_rowCw_padNum_le {mode : ℕ → RadialMode} {num : ℕ → ℕ → ℤ} {m k : ℕ}
    (h : ∀ a < m, |rowCw mode num k a| ≤ 2 ^ 163) (a : ℕ) :
    |rowCw mode (padNum m num) k a| ≤ 2 ^ 163 := by
  by_cases ha : a < m
  · have hp : padNum m num k a = num k a := by simp only [padNum, ha, ↓reduceIte]
    unfold rowCw
    rw [hp]
    exact h a ha
  · have hp : padNum m num k a = 0 := by simp only [padNum, ha, ↓reduceIte]
    unfold rowCw
    rw [hp, zero_mul, abs_zero]
    positivity

namespace RowSector.Valid

variable {N S F : ℕ} {𝒮 : RowSector N}

/-- **The rows of the fields of a sector whose last fields have no modes.** Let `D` be sector
data that hold the valid sector `𝒮` for the numerators `num` of `m` fields followed by columns
of zeros. Let the numerators be within `δ` of the coordinates `C` on the grid `2 ^ (-96)` and
let the three sums of natural numbers of the first `m` fields have the bounds `s1`, `s2`, `s3`.
Then at every node `u / v` of `[0, 1]`, for every field `a` of `D`, every frame component and
every polar angle, the trigonometric sum of the row is within `psiError s1 s2 s3 δ` of
`1 / √(2/π)` times the frame component of the field with the coordinates `padCoeff D.nFields C`.
It is `abs_fieldTrig_sub_le`: for a column of zeros the distance to the coordinate `0` and the
two weighted sums are `0`. -/
theorem abs_fieldTrig_padNum_sub_le (h𝒮 : 𝒮.Valid S F) {m : ℕ} {num : ℕ → ℕ → ℤ}
    {D : GramData} (hD : 𝒮.Data S F (padNum m num) D) {C : Fin N → Fin m → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hnum : ∀ k (hk : k < N) (a : Fin m), |(num k a : ℝ) / 2 ^ 96 - C ⟨k, hk⟩ a| ≤ δ)
    {s1 s2 s3 : ℕ}
    (hs1 : ∀ a : Fin m, 100 * ∑ k ∈ range N,
      (num k a).natAbs * (𝒮.weight k * (𝒮.mode k).degree) ≤ s1 * 2 ^ 160)
    (hs2 : ∀ a : Fin m, ∑ k ∈ range N,
      (num k a).natAbs * (𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1)) ≤ s2 * 2 ^ 180)
    (hs3 : ∑ k ∈ range N, 𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1) ≤ s3 * 2 ^ 84)
    {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin D.nFields) (I : Fin 3) (θ : ℝ) :
    |fieldTrig (psiModel D (𝒮.nodeRow 0 u v % 2 ^ (80 * N)) (𝒮.nodeRow 1 u v % 2 ^ (80 * N))
        (𝒮.cwOf (padNum m num) F D.nFields) angA0Of angA1Of a) I θ -
      1 / √(2 / π) * 𝒮.frame (padCoeff D.nFields C) a (32 * u / v) θ I| ≤
      𝒮.psiError s1 s2 s3 δ := by
  refine h𝒮.abs_fieldTrig_sub_le hD (C := padCoeff D.nFields C) hδ (fun k hk b ↦ ?_)
    (fun b ↦ ?_) (fun b ↦ ?_) hs3 hv huv a I θ
  · -- the numerators against the coordinates
    by_cases hb : (b : ℕ) < m
    · simp only [padNum, padCoeff, hb, ↓reduceIte, ↓reduceDIte]
      exact hnum k hk ⟨b, hb⟩
    · simp only [padNum, padCoeff, hb, ↓reduceIte, ↓reduceDIte, Int.cast_zero, zero_div,
        sub_zero, abs_zero]
      exact hδ
  · -- the first weighted sum
    by_cases hb : (b : ℕ) < m
    · simp only [padNum, hb, ↓reduceIte]
      exact hs1 ⟨b, hb⟩
    · simp only [padNum, hb, ↓reduceIte, Int.natAbs_zero, zero_mul, sum_const_zero, mul_zero]
      exact Nat.zero_le _
  · -- the second weighted sum
    by_cases hb : (b : ℕ) < m
    · simp only [padNum, hb, ↓reduceIte]
      exact hs2 ⟨b, hb⟩
    · simp only [padNum, hb, ↓reduceIte, Int.natAbs_zero, zero_mul, sum_const_zero]
      exact Nat.zero_le _

end RowSector.Valid

end NavierStokes.Nonuniqueness.Exact.Forcing

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Forcing

/-! ### The odd sector with five fields without modes -/

/-- **The coordinates of the `30` fields of a block of the cross family**: the signed
coordinates of the `25` retained odd eigenfunctions, then `5` columns of zeros. -/
def crossCoeff : Fin 1260 → Fin 30 → ℝ := padCoeff 30 oddCoeff

/-- **The odd sector is valid for the strides `S = 96`, `F = 30`**, the strides of a list of
`30` fields: `80 · 96 = 256 · 30`, and the groups of the odd sector have at most `32` modes
(`RowSector.Valid.of_strides`). -/
theorem crossRows_valid : oddRows.Valid 96 30 :=
  oddRows_valid.of_strides (S' := 96) (F' := 30) rfl (by norm_num) (by norm_num) (by norm_num)

/-- The frame components of the field `a < 25` of the list of `30` fields are those of the
retained odd eigenfunction `a`. -/
theorem frame_crossCoeff_of_lt (a : Fin 30) (h : (a : ℕ) < 25) (r θ : ℝ) (I : Fin 3) :
    oddRows.frame crossCoeff a r θ I = oddRows.frame oddCoeff ⟨a, h⟩ r θ I :=
  oddRows.frame_padCoeff_of_lt oddCoeff a h r θ I

/-- The frame components of a field `a ≥ 25` of the list of `30` fields are `0`. -/
theorem frame_crossCoeff_of_not_lt (a : Fin 30) (h : ¬(a : ℕ) < 25) (r θ : ℝ) (I : Fin 3) :
    oddRows.frame crossCoeff a r θ I = 0 :=
  oddRows.frame_padCoeff_of_not_lt oddCoeff a h r θ I

end NavierStokes.Nonuniqueness.Exact.November
