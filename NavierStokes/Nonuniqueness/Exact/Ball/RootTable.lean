/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.SpectralBasis

/-!
# The roots below the cutoff `100`: degrees, counts and the two tables

## Motivation

Hou, Wang and Yang "retain all unscaled Bessel parameters `α < 100`" and use Lemma 5 "to certify
that all roots below the unscaled cutoff `α = 100` have been identified" (arXiv:2509.25116v3,
p. 63). Their data has a table of the roots of (6.4) with 96 rows and a table of the roots of
(6.3) with 95 rows. Which degrees can have a root below `100`, how many roots does each degree
have, and are the two tables complete?

## The idea

The lower bounds of Lemma 5 exclude the degrees `l ≥ 100`: a root of (6.3) exceeds
`√(l (l + 1))`, and a root of (6.4) exceeds `√s_l`, which is above `100` there. For
`1 ≤ l ≤ 99` level 8 has a certificate that encloses every root in `(0, 100)` of each of the two
equations in an interval of width `2⁻⁴⁰` times a small integer, with exactly one root in each
interval, and its list of intervals has the row lengths of level 8's copy of the authors'
tables (`data/bessel_zeros.mat` at commit `615ee6f`). So the roots of a family and degree in
`(0, 100)` are in bijection with the columns of its row.

## Main results

* `rootsBelow`: the roots in `(0, 100)` of the printed equation of a family and degree.
* `degree_lt_hundred_of_isRoot` (scope: all degrees): a root below `100` has degree `l < 100`.
* `rootsBelow_eq`, `ncard_rootsBelow` (scope: all degrees `l ≥ 1`, both families): the roots are
  the exact roots of the stored positions, and their number is the row length; in the first row
  of the table of (6.4) one column is the zero root of `e_z`.
* `sq_ne_of_isRoot_of_lt` (scope: all degrees `l ≥ 1`): no root of (6.4) below `100` has
  `α² = l(l-1)(l+2)`, the case in which the printed eigenfunction of Lemma 4 vanishes.
* `rootCount_meridional_le`, `rootCount_azimuthal_le`, `rootCount_meridional_eq_zero`,
  `rootCount_azimuthal_eq_zero`, `rootCount_meridional_ninety_six_pos`,
  `rootCount_azimuthal_ninety_five_pos`, `exists_rootCount_meridional_eq`,
  `exists_rootCount_azimuthal_eq`: level 8's tables have the shapes `96 × 32` and `95 × 31`.
* `sum_rootCount_meridional`, `sum_rootCount_azimuthal`: `1276` entries of (6.4), the zero root
  included, and `1241` roots of (6.3).
* `card_evenMode_meridional`, `card_evenMode_azimuthal`, `card_oddMode_meridional`,
  `card_oddMode_azimuthal`: `629 + 628 = 1257` and `(646 + 1) + 613 = 1260`.

## Relations

The roots are those of `IsRoot` (`BesselEigenpairs`), that is of (6.3) and (6.4) as printed. The
certificate is level 8's: `exists_position_of_root`, `exactRoot_spec`, `eq_of_exactRoot_eq` and
`degree_lt_hundred_of_root` of `NavierStokes/Nonuniqueness/Ball/RootEnclosures.lean`, with
`rootCount` of `ModeIndex.lean`. `ncard_retained_false` and `ncard_retained_true`
(`SpectralBasis`) are the totals by sector, `N = 1257` and `N = 1260`.
`existsUnique_root_mem_Ioo_succ` gives the position of the roots between the zeros of `J_{l+1/2}`
for every degree.

## What stays open

The completeness below `100` does not use the theorem `existsUnique_root_mem_Ioo_succ`. It is level
8's certificate, which works on the same intervals as the paper's search: the gaps between
consecutive zeros of `j_l` below `100`, with `γ = √(l(l-1)(l+2))` for (6.4). The zeros of `j_l` are
enclosed by induction on `l`, and signs at the ends of the enclosures locate one root in each gap
(`meridional_roots_of_check`, `azimuthal_roots_of_check` of PDEAtlas). To derive `rootsBelow_eq`
from `existsUnique_root_mem_Ioo_succ` stays open. The tables `Y_zeros`, `Z_zeros` at commit
`1e20aa4` are not data in Lean and are not compared with level 8's copy.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): p. 63, the text before and after
  Lemma 5.
* The authors' data at commit `1e20aa4` of
  <https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness>: `Y_zeros`, `Z_zeros`.
-/

@[expose] public noncomputable section

open Set PDE.Fluid.Stokes.Ball NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Ball

/-- The roots in `(0, 100)` of the printed equation of a family and degree: (6.4) for the `Y`
modes and (6.3) for the `Z` modes. -/
def rootsBelow (k : ModeKind) (l : ℕ) : Set ℝ :=
  {α | IsRoot k l α ∧ α < 100}

/-- **The degree cap** (v3, p. 63: "we use the lower bounds of `α^Y_{l,1}` and `α^Z_{l,1}` to
determine the largest index `l` required"): a root below `100` of (6.3) or (6.4) has degree
`l < 100`. -/
theorem degree_lt_hundred_of_isRoot {k : ModeKind} {l : ℕ} {α : ℝ} (h : IsRoot k l α)
    (h100 : α < 100) : l < 100 :=
  degree_lt_hundred_of_root (isRoot_iff.mp h).2 h.1 h100

/-- There is no root below `100` in the degrees `l ≥ 100`. -/
theorem rootsBelow_eq_empty (k : ModeKind) {l : ℕ} (hl : 100 ≤ l) : rootsBelow k l = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun α hα ↦ ?_
  exact absurd (degree_lt_hundred_of_isRoot hα.1 hα.2) (by omega)

/-- **The roots below `100` are the stored positions.** For `l ≥ 1` the roots in `(0, 100)` of
the equation of the family `k` and degree `l` are the exact roots of the columns `j` of the row
`(k, l)` of the tables, other than the column of the zero root of `e_z`. -/
theorem rootsBelow_eq (k : ModeKind) {l : ℕ} (hl : 1 ≤ l) :
    rootsBelow k l = (fun j ↦ exactRoot ⟨k, l, j⟩) ''
      {j | j < rootCount k l ∧ (⟨k, l, j⟩ : ModePosition) ≠ zeroModePosition} := by
  ext α
  constructor
  · rintro ⟨h, h100⟩
    obtain ⟨j, hj, hz, hα⟩ := exists_position_of_root (isRoot_iff.mp h).2 h.1 h100 hl
    exact ⟨j, ⟨hj, hz⟩, hα⟩
  · rintro ⟨j, ⟨hj, hz⟩, rfl⟩
    have hmem := exactRoot_mem_Ioo (p := ⟨k, l, j⟩) hj hz
    exact ⟨isRoot_iff.mpr ⟨hmem.1, (exactRoot_spec (p := ⟨k, l, j⟩) hj hz).2.1⟩, hmem.2⟩

/-- **The number of roots below `100` of a family and degree** is the length of its row in the
tables; in the row of (6.4) of degree `1` one column is the zero root of `e_z`, which is not a
positive root. -/
theorem ncard_rootsBelow (k : ModeKind) {l : ℕ} (hl : 1 ≤ l) :
    (rootsBelow k l).ncard =
      rootCount k l - if k = .meridional ∧ l = 1 then 1 else 0 := by
  rw [rootsBelow_eq k hl]
  have hinj : InjOn (fun j ↦ exactRoot ⟨k, l, j⟩)
      {j | j < rootCount k l ∧ (⟨k, l, j⟩ : ModePosition) ≠ zeroModePosition} := by
    rintro i ⟨hi, hiz⟩ j ⟨hj, hjz⟩ hij
    have h := eq_of_exactRoot_eq (p := ⟨k, l, i⟩) (q := ⟨k, l, j⟩) hi hj hiz hjz rfl rfl hij
    exact (ModePosition.mk.injEq .. ▸ h).2.2
  rw [hinj.ncard_image]
  by_cases hk : k = .meridional ∧ l = 1
  · obtain ⟨rfl, rfl⟩ := hk
    have hset : {j | j < rootCount .meridional 1 ∧
        (⟨.meridional, 1, j⟩ : ModePosition) ≠ zeroModePosition} =
          (Finset.range (rootCount .meridional 1) : Set ℕ) \ {0} := by
      ext j
      simp [zeroModePosition]
    have hpos : 0 < rootCount .meridional 1 := by cega
    rw [hset, ncard_sdiff_singleton_of_mem (by simpa using hpos), ncard_coe_finset,
      Finset.card_range]
    simp
  · have hset : {j | j < rootCount k l ∧ (⟨k, l, j⟩ : ModePosition) ≠ zeroModePosition} =
        (Finset.range (rootCount k l) : Set ℕ) := by
      ext j
      simp only [mem_ofPred_eq, Finset.coe_range, mem_Iio, and_iff_left_iff_imp]
      intro _ h
      simp only [zeroModePosition, ModePosition.mk.injEq] at h
      exact hk ⟨h.1, h.2.1⟩
    rw [hset, ncard_coe_finset, Finset.card_range]
    simp [hk]

/-- **No root of (6.4) below `100` is degenerate**: `α² ≠ l(l-1)(l+2)`. At a root with
`α² = l(l-1)(l+2)` the printed coefficients `A_ml`, `B_ml` of Lemma 4 vanish. The roots below
`100` are the stored positions (`rootsBelow_eq`), and level 8 checks this for every stored
position (`exactRoot_sq_ne`). -/
theorem sq_ne_of_isRoot_of_lt {l : ℕ} (hl : 1 ≤ l) {α : ℝ} (h : IsRoot .meridional l α)
    (h100 : α < 100) : α ^ 2 ≠ l * (l - 1) * (l + 2) := by
  have hmem : α ∈ rootsBelow .meridional l := ⟨h, h100⟩
  rw [rootsBelow_eq .meridional hl] at hmem
  obtain ⟨j, ⟨hj, hz⟩, rfl⟩ := hmem
  exact exactRoot_sq_ne (p := ⟨.meridional, l, j⟩) hj hz rfl

/-! ### The shapes of the two tables -/

/-- A row of the table of (6.4) has at most `32` entries. -/
theorem rootCount_meridional_le (l : ℕ) : rootCount .meridional l ≤ 32 := by
  by_cases h : 1 ≤ l ∧ l ≤ 96
  · have hall : ∀ i : Fin 96, besselRootCountY i ≤ 32 := by cega
    rw [rootCount, dite_eq_left_of_eq_true (eq_true h)]
    exact hall _
  · rw [rootCount, dite_eq_right_of_eq_false (eq_false h)]
    omega

/-- A row of the table of (6.3) has at most `31` entries. -/
theorem rootCount_azimuthal_le (l : ℕ) : rootCount .azimuthal l ≤ 31 := by
  by_cases h : 1 ≤ l ∧ l ≤ 95
  · have hall : ∀ i : Fin 95, besselRootCountZ i ≤ 31 := by cega
    rw [rootCount, dite_eq_left_of_eq_true (eq_true h)]
    exact hall _
  · rw [rootCount, dite_eq_right_of_eq_false (eq_false h)]
    omega

/-- The table of (6.4) has no row beyond the degree `96`: with `ncard_rootsBelow`, (6.4) has no
root below `100` in the degrees `l > 96`. -/
theorem rootCount_meridional_eq_zero {l : ℕ} (hl : 96 < l) : rootCount .meridional l = 0 := by
  rw [rootCount, dite_eq_right_of_eq_false (eq_false (by omega))]

/-- The table of (6.3) has no row beyond the degree `95`: with `ncard_rootsBelow`, (6.3) has no
root below `100` in the degrees `l > 95`. -/
theorem rootCount_azimuthal_eq_zero {l : ℕ} (hl : 95 < l) : rootCount .azimuthal l = 0 := by
  rw [rootCount, dite_eq_right_of_eq_false (eq_false (by omega))]

/-- The last row of the table of (6.4), of degree `96`, is not empty. -/
theorem rootCount_meridional_ninety_six_pos : 0 < rootCount .meridional 96 := by
  cega

/-- The last row of the table of (6.3), of degree `95`, is not empty. -/
theorem rootCount_azimuthal_ninety_five_pos : 0 < rootCount .azimuthal 95 := by
  cega

/-- Some row of the table of (6.4) has `32` entries: the table is `96 × 32`. -/
theorem exists_rootCount_meridional_eq : ∃ l, rootCount .meridional l = 32 :=
  ⟨1, by cega⟩

/-- Some row of the table of (6.3) has `31` entries: the table is `95 × 31`. -/
theorem exists_rootCount_azimuthal_eq : ∃ l, rootCount .azimuthal l = 31 :=
  ⟨1, by cega⟩

/-- **The table of (6.4) has `1276` entries**: `1275` positive roots below `100` and the zero
root of `e_z`. -/
theorem sum_rootCount_meridional : ∑ l ∈ Finset.range 100, rootCount .meridional l = 1276 := by
  cega

/-- **The table of (6.3) has `1241` entries**, the positive roots of (6.3) below `100`. -/
theorem sum_rootCount_azimuthal : ∑ l ∈ Finset.range 100, rootCount .azimuthal l = 1241 := by
  cega

/-! ### The split by family in each sector -/

/-- Of the `1257` even coordinates, `629` are roots of (6.4). -/
theorem card_evenMode_meridional :
    (Finset.univ.filter fun i : Fin 1257 ↦ (evenMode i).kind = .meridional).card = 629 := by
  cega

/-- Of the `1257` even coordinates, `628` are roots of (6.3). -/
theorem card_evenMode_azimuthal :
    (Finset.univ.filter fun i : Fin 1257 ↦ (evenMode i).kind = .azimuthal).card = 628 := by
  cega

/-- Of the `1260` odd coordinates, `647` are entries of the table of (6.4): `646` positive roots
and the zero root of `e_z`. -/
theorem card_oddMode_meridional :
    (Finset.univ.filter fun i : Fin 1260 ↦ (oddMode i).kind = .meridional).card = 647 := by
  cega

/-- Of the `1260` odd coordinates, `613` are roots of (6.3). -/
theorem card_oddMode_azimuthal :
    (Finset.univ.filter fun i : Fin 1260 ↦ (oddMode i).kind = .azimuthal).card = 613 := by
  cega

end NavierStokes.Nonuniqueness.Exact.Ball
