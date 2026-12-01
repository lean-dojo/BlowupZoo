/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.BesselRootData
public import PDE.Fluid.Stokes.Ball.SphericalForm

/-!
# The ball modes behind the eigenvector coordinates

The eigenvectors of `eig.mat` are coordinate vectors over the basis fields of one symmetry
class of the authors' code, listed as there (`eval_Q_eig_function` in `My_Bessel.jl`): first the
meridional modes (their `Y`/`X` pairs) by increasing degree, then the azimuthal modes (`Z`), and
within a degree the stored roots by increasing column of `bessel_zeros.mat`. The even class takes
the meridional modes of even degree and the azimuthal modes of odd degree, the odd class the
others; the root `0` of degree one gives the zero mode `e_z`, the first odd coordinate.

A `ModePosition` records the family, the degree and the column of a root. `blockPosition` lists the
positions of a list of blocks `(family, degree)` in order and `blockIndex` inverts it, so
`evenMode : Fin 1257 → ModePosition` and `oddMode : Fin 1260 → ModePosition` are bijections onto the
positions of `evenBlocks` and `oddBlocks` with a stored root (`evenMode_injective`,
`exists_evenMode_eq` and their odd forms). The modes have equatorial parity `1`, respectively `-1`
(`modeParity_evenMode`, `modeParity_oddMode`), and every degree is at least one.

## References

* T. Y. Hou, Y. Wang and C. Yang, numerical data and original computer-assisted proof,
  [HouGroup2026/3d-navier-stokes-nonuniqueness](https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness/tree/615ee6f3eca3abad7b5814fe9334bcd80bea0328),
  file `data/bessel_zeros.mat`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open PDE.Fluid.Stokes.Ball

/-- The position of a stored root: the mode family, the degree `l` and the column of the root
in the row of degree `l`. -/
structure ModePosition where
  /-- The mode family: meridional (`Y`) or azimuthal (`Z`). -/
  kind : ModeKind
  /-- The degree `l` of the mode. -/
  degree : ℕ
  /-- The column of the root in the row of degree `l`. -/
  column : ℕ
  deriving DecidableEq, Repr

/-- The number of stored roots of a family and degree: the row count of `Y_zeros` or `Z_zeros`,
and zero for the degrees outside the tables, degree zero included. -/
def rootCount : ModeKind → ℕ → ℕ
  | .meridional, l => if h : 1 ≤ l ∧ l ≤ 96 then besselRootCountY ⟨l - 1, by omega⟩ else 0
  | .azimuthal, l => if h : 1 ≤ l ∧ l ≤ 95 then besselRootCountZ ⟨l - 1, by omega⟩ else 0

/-- The stored root at a position, zero outside the tables. -/
def storedRoot (p : ModePosition) : ℚ :=
  match p.kind with
  | .meridional =>
    if h : 1 ≤ p.degree ∧ p.degree ≤ 96 ∧ p.column < 32 then
      besselRootTableY ⟨p.degree - 1, by omega⟩ ⟨p.column, h.2.2⟩
    else 0
  | .azimuthal =>
    if h : 1 ≤ p.degree ∧ p.degree ≤ 95 ∧ p.column < 31 then
      besselRootTableZ ⟨p.degree - 1, by omega⟩ ⟨p.column, h.2.2⟩
    else 0

/-- A position belongs to a list of blocks when its family and degree form one of the blocks
and its column holds a stored root. -/
def ModePosition.InBlocks (blocks : List (ModeKind × ℕ)) (p : ModePosition) : Prop :=
  (p.kind, p.degree) ∈ blocks ∧ p.column < rootCount p.kind p.degree

/-- Membership of a position in a list of blocks is decidable. -/
instance (blocks : List (ModeKind × ℕ)) (p : ModePosition) : Decidable (p.InBlocks blocks) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The number of positions of a list of blocks. -/
def blockTotal (blocks : List (ModeKind × ℕ)) : ℕ :=
  (blocks.map fun b ↦ rootCount b.1 b.2).sum

/-- The position of coordinate `i` when the stored roots of the blocks are listed block by
block; past the last position it is the position of degree zero. -/
def blockPosition : List (ModeKind × ℕ) → ℕ → ModePosition
  | [], _ => ⟨.meridional, 0, 0⟩
  | (k, l) :: blocks, i =>
    if i < rootCount k l then ⟨k, l, i⟩ else blockPosition blocks (i - rootCount k l)

/-- The coordinate of a position in the block listing, the inverse of `blockPosition`. -/
def blockIndex : List (ModeKind × ℕ) → ModePosition → ℕ
  | [], _ => 0
  | (k, l) :: blocks, p =>
    if p.kind = k ∧ p.degree = l then p.column else rootCount k l + blockIndex blocks p

/-- The listed positions of the first `blockTotal` coordinates belong to the blocks. -/
theorem blockPosition_inBlocks {blocks : List (ModeKind × ℕ)} {i : ℕ}
    (hi : i < blockTotal blocks) : (blockPosition blocks i).InBlocks blocks := by
  induction blocks generalizing i with
  | nil => simp [blockTotal] at hi
  | cons b blocks ih =>
    obtain ⟨k, l⟩ := b
    simp only [blockTotal, List.map_cons, List.sum_cons] at hi
    by_cases h : i < rootCount k l
    · simp [blockPosition, h, ModePosition.InBlocks]
    · have hrest := ih (i := i - rootCount k l) (by simp only [blockTotal]; omega)
      simp only [blockPosition, h, ite_false]
      exact ⟨List.mem_cons_of_mem _ hrest.1, hrest.2⟩

/-- The coordinate of a position of the blocks is below the number of positions. -/
theorem blockIndex_lt_blockTotal {blocks : List (ModeKind × ℕ)} {p : ModePosition}
    (hp : p.InBlocks blocks) : blockIndex blocks p < blockTotal blocks := by
  induction blocks with
  | nil => exact absurd hp.1 (by simp)
  | cons b blocks ih =>
    obtain ⟨k, l⟩ := b
    simp only [blockIndex, blockTotal, List.map_cons, List.sum_cons]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      have := hp.2
      omega
    · have hmem : (p.kind, p.degree) ∈ blocks := by
        rcases List.mem_cons.mp hp.1 with he | he
        · exact absurd (Prod.mk.inj he) h
        · exact he
      have := ih ⟨hmem, hp.2⟩
      simp only [blockTotal] at this
      omega

/-- Listing the blocks reaches every position of the blocks. -/
theorem blockPosition_blockIndex {blocks : List (ModeKind × ℕ)} {p : ModePosition}
    (hp : p.InBlocks blocks) : blockPosition blocks (blockIndex blocks p) = p := by
  induction blocks with
  | nil => exact absurd hp.1 (by simp)
  | cons b blocks ih =>
    obtain ⟨k, l⟩ := b
    by_cases h : p.kind = k ∧ p.degree = l
    · obtain ⟨hk, hl⟩ := h
      have hc := hp.2
      rw [hk, hl] at hc
      simp only [blockIndex, hk, hl, and_self, ite_true, blockPosition, hc]
      cases p
      simp_all
    · have hmem : (p.kind, p.degree) ∈ blocks := by
        rcases List.mem_cons.mp hp.1 with he | he
        · exact absurd (Prod.mk.inj he) h
        · exact he
      simp only [blockIndex, h, ite_false, blockPosition]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
      exact ih ⟨hmem, hp.2⟩

/-- Without repeated blocks, `blockIndex` recovers the coordinate of every listed position. -/
theorem blockIndex_blockPosition {blocks : List (ModeKind × ℕ)} (hnodup : blocks.Nodup)
    {i : ℕ} (hi : i < blockTotal blocks) : blockIndex blocks (blockPosition blocks i) = i := by
  induction blocks generalizing i with
  | nil => simp [blockTotal] at hi
  | cons b blocks ih =>
    obtain ⟨k, l⟩ := b
    simp only [blockTotal, List.map_cons, List.sum_cons] at hi
    obtain ⟨hnotin, hnodup⟩ := List.nodup_cons.mp hnodup
    by_cases h : i < rootCount k l
    · simp [blockPosition, h, blockIndex]
    · have hrest : i - rootCount k l < blockTotal blocks := by simp only [blockTotal]; omega
      have hmem := (blockPosition_inBlocks hrest).1
      have hne : ¬((blockPosition blocks (i - rootCount k l)).kind = k ∧
          (blockPosition blocks (i - rootCount k l)).degree = l) := by
        rintro ⟨hk, hl⟩
        rw [hk, hl] at hmem
        exact hnotin hmem
      simp only [blockPosition, h, ite_false, blockIndex, hne, ih hnodup hrest]
      omega

/-! ### The two symmetry classes -/

/-- The blocks of the even coordinates in the authors' order: the meridional modes of degree
`2, 4, …, 96`, then the azimuthal modes of degree `1, 3, …, 95`. -/
def evenBlocks : List (ModeKind × ℕ) :=
  (List.range 48).map (fun m ↦ (.meridional, 2 * m + 2)) ++
    (List.range 48).map (fun m ↦ (.azimuthal, 2 * m + 1))

/-- The blocks of the odd coordinates in the authors' order: the meridional modes of degree
`1, 3, …, 95` (the first with the zero root of `e_z`), then the azimuthal modes of degree
`2, 4, …, 94`. -/
def oddBlocks : List (ModeKind × ℕ) :=
  (List.range 48).map (fun m ↦ (.meridional, 2 * m + 1)) ++
    (List.range 47).map (fun m ↦ (.azimuthal, 2 * m + 2))

/-- The even blocks hold the 1257 stored roots of the even coordinates. -/
theorem blockTotal_evenBlocks : blockTotal evenBlocks = 1257 := by decide +kernel

/-- The odd blocks hold the 1260 stored roots of the odd coordinates, the zero root of `e_z`
included. -/
theorem blockTotal_oddBlocks : blockTotal oddBlocks = 1260 := by decide +kernel

/-- No even block is listed twice. -/
theorem evenBlocks_nodup : evenBlocks.Nodup := by decide +kernel

/-- No odd block is listed twice. -/
theorem oddBlocks_nodup : oddBlocks.Nodup := by decide +kernel

/-- The mode of coordinate `i` of the even eigenvectors. -/
def evenMode (i : Fin 1257) : ModePosition := blockPosition evenBlocks i

/-- The mode of coordinate `i` of the odd eigenvectors. -/
def oddMode (i : Fin 1260) : ModePosition := blockPosition oddBlocks i

/-- Every even coordinate is among the listed positions of the even blocks. -/
theorem val_lt_blockTotal_evenBlocks (i : Fin 1257) : i.val < blockTotal evenBlocks := by
  rw [blockTotal_evenBlocks]
  exact i.isLt

/-- Every odd coordinate is among the listed positions of the odd blocks. -/
theorem val_lt_blockTotal_oddBlocks (i : Fin 1260) : i.val < blockTotal oddBlocks := by
  rw [blockTotal_oddBlocks]
  exact i.isLt

/-- The mode of an even coordinate is a stored root of an even block. -/
theorem evenMode_inBlocks (i : Fin 1257) : (evenMode i).InBlocks evenBlocks :=
  blockPosition_inBlocks (val_lt_blockTotal_evenBlocks i)

/-- The mode of an odd coordinate is a stored root of an odd block. -/
theorem oddMode_inBlocks (i : Fin 1260) : (oddMode i).InBlocks oddBlocks :=
  blockPosition_inBlocks (val_lt_blockTotal_oddBlocks i)

/-- Distinct even coordinates have distinct modes. -/
theorem evenMode_injective : Function.Injective evenMode := by
  intro i j h
  apply Fin.ext
  rw [← blockIndex_blockPosition evenBlocks_nodup (val_lt_blockTotal_evenBlocks i),
    ← blockIndex_blockPosition evenBlocks_nodup (val_lt_blockTotal_evenBlocks j)]
  exact congrArg (blockIndex evenBlocks) h

/-- Distinct odd coordinates have distinct modes. -/
theorem oddMode_injective : Function.Injective oddMode := by
  intro i j h
  apply Fin.ext
  rw [← blockIndex_blockPosition oddBlocks_nodup (val_lt_blockTotal_oddBlocks i),
    ← blockIndex_blockPosition oddBlocks_nodup (val_lt_blockTotal_oddBlocks j)]
  exact congrArg (blockIndex oddBlocks) h

/-- Every stored root of an even block is the mode of one even coordinate. -/
theorem exists_evenMode_eq {p : ModePosition} (hp : p.InBlocks evenBlocks) :
    ∃ i, evenMode i = p :=
  ⟨⟨blockIndex evenBlocks p, by
    have := blockIndex_lt_blockTotal hp
    rwa [blockTotal_evenBlocks] at this⟩, blockPosition_blockIndex hp⟩

/-- Every stored root of an odd block is the mode of one odd coordinate. -/
theorem exists_oddMode_eq {p : ModePosition} (hp : p.InBlocks oddBlocks) :
    ∃ i, oddMode i = p :=
  ⟨⟨blockIndex oddBlocks p, by
    have := blockIndex_lt_blockTotal hp
    rwa [blockTotal_oddBlocks] at this⟩, blockPosition_blockIndex hp⟩

/-- The even blocks are the meridional blocks of even degree `2, …, 96` and the azimuthal
blocks of odd degree `1, …, 95`. -/
theorem mem_evenBlocks {k : ModeKind} {l : ℕ} :
    (k, l) ∈ evenBlocks ↔ (k = .meridional ∧ ∃ m < 48, l = 2 * m + 2) ∨
      (k = .azimuthal ∧ ∃ m < 48, l = 2 * m + 1) := by
  simp only [evenBlocks, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨m, hm, rfl, rfl⟩ | ⟨m, hm, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, m, hm, rfl⟩
    · exact Or.inr ⟨rfl, m, hm, rfl⟩
  · rintro (⟨rfl, m, hm, rfl⟩ | ⟨rfl, m, hm, rfl⟩)
    · exact Or.inl ⟨m, hm, rfl, rfl⟩
    · exact Or.inr ⟨m, hm, rfl, rfl⟩

/-- The odd blocks are the meridional blocks of odd degree `1, …, 95` and the azimuthal
blocks of even degree `2, …, 94`. -/
theorem mem_oddBlocks {k : ModeKind} {l : ℕ} :
    (k, l) ∈ oddBlocks ↔ (k = .meridional ∧ ∃ m < 48, l = 2 * m + 1) ∨
      (k = .azimuthal ∧ ∃ m < 47, l = 2 * m + 2) := by
  simp only [oddBlocks, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨m, hm, rfl, rfl⟩ | ⟨m, hm, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, m, hm, rfl⟩
    · exact Or.inr ⟨rfl, m, hm, rfl⟩
  · rintro (⟨rfl, m, hm, rfl⟩ | ⟨rfl, m, hm, rfl⟩)
    · exact Or.inl ⟨m, hm, rfl, rfl⟩
    · exact Or.inr ⟨m, hm, rfl, rfl⟩

/-- The even coordinates are modes of even equatorial parity. -/
theorem modeParity_evenMode (i : Fin 1257) :
    modeParity (evenMode i).kind (evenMode i).degree = 1 := by
  rcases mem_evenBlocks.mp (evenMode_inBlocks i).1 with ⟨hk, m, -, hl⟩ | ⟨hk, m, -, hl⟩ <;>
    rw [hk, hl, modeParity]
  · rw [pow_add, pow_mul]
    norm_num
  · rw [add_assoc, pow_add, pow_mul]
    norm_num

/-- The odd coordinates are modes of odd equatorial parity. -/
theorem modeParity_oddMode (i : Fin 1260) :
    modeParity (oddMode i).kind (oddMode i).degree = -1 := by
  rcases mem_oddBlocks.mp (oddMode_inBlocks i).1 with ⟨hk, m, -, hl⟩ | ⟨hk, m, -, hl⟩ <;>
    rw [hk, hl, modeParity]
  · rw [pow_add, pow_mul]
    norm_num
  · rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring, pow_add, pow_mul]
    norm_num

/-- Every even coordinate is a mode of admissible degree. -/
theorem admissible_evenMode (i : Fin 1257) : Admissible (evenMode i).kind (evenMode i).degree := by
  rcases mem_evenBlocks.mp (evenMode_inBlocks i).1 with ⟨-, m, -, hl⟩ | ⟨-, m, -, hl⟩ <;>
    (change 1 ≤ _; omega)

/-- Every odd coordinate is a mode of admissible degree. -/
theorem admissible_oddMode (i : Fin 1260) : Admissible (oddMode i).kind (oddMode i).degree := by
  rcases mem_oddBlocks.mp (oddMode_inBlocks i).1 with ⟨-, m, -, hl⟩ | ⟨-, m, -, hl⟩ <;>
    (change 1 ≤ _; omega)

/-- The first odd coordinate is the zero mode `e_z`, the meridional root `0` of degree one. -/
theorem oddMode_zero : oddMode 0 = ⟨.meridional, 1, 0⟩ := by decide +kernel

end NavierStokes.Nonuniqueness.Ball
