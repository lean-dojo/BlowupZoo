/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Entry
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups

/-!
# The matrix (6.6) of a sector of ball modes from its tiles, for any expansion

## Motivation

The matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) has an entry for every
pair of ball modes of a symmetry sector, `1257` or `1260` modes. A certificate stores the blocks
of the matrix in tiles, one tile for a group of modes and a list of other groups. What do the
stored numbers say about every entry of `A`, for any expansion of `Q` and for both sectors at
once?

## The idea

A sector is described by what does not depend on `Q`: the kind, degree and root of each mode,
the table of the radial factors of the modes at the quadrature nodes with its error and its
magnitudes, the groups of modes of one kind and degree, and the layout of the tiles with the
table that locates the block of every pair of groups. `Sector.Valid` lists the facts that level
8 proves about these for its two sectors. A certificate for an expansion is then four statements
about the tile literals: each literal is the tile program on the table of radial combinations,
every block passed its checks, the stored weight sums are bounded, and every angular row is
stored. From these the entry of every pair of modes is `2π κ κ'` times the stored integer over
`2 ^ 35`, up to an error with four terms: the node weights, the remainder of the rule, the node
values, and the rounding of the stored entry.

## Main results

All for every sector, every expansion of size `300` by `150` and every table (scope: all).

* `Sector`, `Sector.Valid`: the data of a sector and the facts about it.
* `Sector.Certificate`, `Sector.Certificate.of_tiles`: the four statements about the tile
  literals, and that the finite test `tileCheck` of every tile, with a bound of the weights
  `tileWeight` of the tiles, gives them.
* `Budgets`: the facts about the expansion, its table and its two budgets for pairs of modes
  whose rates add up to at most `R`.
* `Sector.entry`, `Sector.value`, `Sector.error`, `Sector.errorAt`: the stored integer of an
  entry, its value and its error bound; `errorAt η` has the error `η` of a node weight as an
  argument, and `error` is the case `η = 900 / 2 ^ 48` (`Sector.error_eq_errorAt`).
* `Sector.Certificate.tile_block`, `Sector.Certificate.entry_spec`: a slot of a tile literal is
  the certificate of its block, and the stored integer is the rounded exact sum.
* `Sector.Certificate.mem_of_rate`: `|∫_{B(0,32)} ⟪ψ_a, Q ψ_b⟫ - value a b| ≤ error a b` for two
  modes whose rates add up to at most `R`, with the remainder constant of the budgets at `R`.
* `Sector.Certificate.mem`: the same for all modes `a`, `b` of the sector, with the constant of
  `R = 25 / 2`.
* `Sector.Certificate.mem_of_rate_of_weight`, `Sector.Certificate.mem_of_rate_fine`: the same
  with `errorAt η` for every bound `η` of the error of a node weight (`NodeWeightBound`), and
  for `η = 311 / 2 ^ 48`, which the bound `100` of the angular integrals gives. The tiles and
  the values are the same for every `η`.
* `Sector.rho`, `Sector.value_eq_rho`, `Sector.Valid.error_eq_rho`,
  `Sector.Valid.errorAt_eq_rho`: value and error as products `ρ_a ρ_b (…)` with the frame scales
  `ρ = √(2π) κ`, the form that a bilinear bound of the whole matrix needs.

## Relations

The programs `tileInput`, `tileCheck`, `tileWeight` are defined in `Pairing/Programs.lean`.
`Sector.Certificate.mem` is level 8's `evenQ_mem` and `oddQ_mem`
(`NavierStokes/Nonuniqueness/Ball/QMatrix/Even.lean`, `Odd.lean`) with the sector and the
expansion as arguments: their two proofs are one proof here. `integral_block_entry_le_of_weight`,
`NodeWeightBound`, `tileCert_entry`, `slot_tileCert`, `sum_abs_weightReal_le` are those of this
folder.
`Pairing/Sectors.lean` shows that level 8's two sectors are valid; the certificate of the
November matrix in `ExactCert/Ball/` provides the tile literals.

## What stays open

Level 8's own statements `evenQ_mem`, `oddQ_mem` for the March matrix are not derived from
`Sector.Certificate.mem`: this would need its tile literals restated for the tile program of
`Pairing/Assembly.lean`, which is the same program by `tileCert_gAt`.
-/

@[expose] public section

open Finset Real PDE.Fluid.Stokes.Ball CAS.Numerics
open scoped RealInnerProductSpace
open NavierStokes.Nonuniqueness.Ball (ModeGroup tileCols fpCount fpI fpJ fpRow fpCol fpRow_lt
  fpCol_lt fp_row_facts fp_col_facts nodeRowAt nodeR rowFactor colFactor radialFrameWeight
  radialFrameComponent basisFrameRadial basisRadialAmplitude basisRadialRate radialRule
  BasisParameters blockCert certWeight)

namespace NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- **A sector of ball modes** with its node table and its tile layout, the data of the
certificate that do not depend on the compensation matrix. -/
structure Sector (N : ℕ) where
  /-- The kind of each mode. -/
  kind : Fin N → ModeKind
  /-- The degree of each mode. -/
  degree : Fin N → ℕ
  /-- The position of each mode in its group. -/
  column : Fin N → ℕ
  /-- The root of each mode. -/
  root : Fin N → ℝ
  /-- The rows of the radial factors of all modes: component `c`, panel `p`, node `i`. -/
  nodeRow : ℕ → ℕ → ℕ → ℕ
  /-- A bound of the stored node values of each mode, in units of `2 ^ (-48)`. -/
  nodeMag : ℕ → ℕ
  /-- A bound of the amplitudes of the radial factors of each mode, in units of its frame
  weight. -/
  amp : Fin N → ℚ
  /-- The number of groups. -/
  groups : ℕ
  /-- The groups of modes of one kind and one degree. -/
  group : ℕ → ModeGroup
  /-- The group of each mode. -/
  groupOf : Fin N → ℕ
  /-- The number of tiles. -/
  tiles : ℕ
  /-- The stride of each tile. -/
  tileS : ℕ → ℕ
  /-- The rounding depth of each tile. -/
  tileD : ℕ → ℕ
  /-- The slot width of the blocks of each tile. -/
  tileW : ℕ → ℕ
  /-- The row group of each tile. -/
  tileRow : ℕ → ℕ
  /-- The number of blocks of each tile. -/
  tileL : ℕ → ℕ
  /-- The column groups of each tile, in slots of `7` bits. -/
  tileIdx : ℕ → ℕ
  /-- The tile of the block of two groups. -/
  locTile : ℕ → ℕ → ℕ
  /-- The position of the block of two groups in its tile. -/
  locPos : ℕ → ℕ → ℕ
  /-- Whether the block of two groups is stored with the groups exchanged (`0`: no). -/
  locSwap : ℕ → ℕ → ℕ

/-- The stored weight sum of each block of a tile is at most the weight of the tile. -/
theorem certWeight_le_tileWeight {L W lit j : ℕ} (hj : j < L) :
    certWeight (slot W j lit) ≤ tileWeight L W lit := by
  induction L with
  | zero => omega
  | succ L ih =>
    have e : tileWeight (L + 1) W lit =
        Nat.max (tileWeight L W lit) (certWeight (slot W L lit)) := rfl
    rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact (ih h).trans (Nat.le_max_left _ _)
    · rw [h]
      exact Nat.le_max_right _ _

namespace Sector

variable {N : ℕ} (𝒮 : Sector N)

/-- The frame weight `κ` of a mode. -/
noncomputable def kappa (a : Fin N) : ℝ :=
  radialFrameWeight (𝒮.kind a) (𝒮.root a) (if 𝒮.kind a = .meridional then 0 else 2)

/-- The field of a mode: the Bessel field of its kind, degree and root on the ball of radius
`32`. -/
noncomputable def basis (a : Fin N) : ℝ^3 → ℝ^3 :=
  besselBasis 32 (𝒮.kind a) (𝒮.degree a) (𝒮.root a)

/-- **The facts about a sector** that level 8 proves for its two sectors: the groups hold the
modes, the degrees are below `100`, the location table and the tile shapes are right, the node
table holds the radial factors within `κ / 2 ^ 48` with the stored magnitudes, and the modes
have the stated amplitudes and rates. -/
structure Valid : Prop where
  /-- Each mode sits in its group at its column. -/
  groupOf_spec : ∀ a, 𝒮.groupOf a < 𝒮.groups ∧
    (𝒮.group (𝒮.groupOf a)).kind = 𝒮.kind a ∧ (𝒮.group (𝒮.groupOf a)).degree = 𝒮.degree a ∧
    (𝒮.group (𝒮.groupOf a)).start + 𝒮.column a = a ∧
    𝒮.column a < (𝒮.group (𝒮.groupOf a)).size
  /-- Every group has degree below `100`. -/
  group_degree : ∀ g < 𝒮.groups, (𝒮.group g).degree < 100
  /-- The location table points every pair of groups to a block of the right groups. -/
  loc_spec : ∀ gA < 𝒮.groups, ∀ gB < 𝒮.groups, 𝒮.locTile gA gB < 𝒮.tiles ∧
    𝒮.locPos gA gB < 𝒮.tileL (𝒮.locTile gA gB) ∧
    (𝒮.locSwap gA gB = 0 → 𝒮.tileRow (𝒮.locTile gA gB) = gA ∧
      slot 7 (𝒮.locPos gA gB) (𝒮.tileIdx (𝒮.locTile gA gB)) = gB) ∧
    (𝒮.locSwap gA gB ≠ 0 → 𝒮.tileRow (𝒮.locTile gA gB) = gB ∧
      slot 7 (𝒮.locPos gA gB) (𝒮.tileIdx (𝒮.locTile gA gB)) = gA)
  /-- The strides and slot widths of the tiles fit their blocks. -/
  tile_shape : ∀ n < 𝒮.tiles, 𝒮.tileS n = (𝒮.group (𝒮.tileRow n)).size + 2 ∧
    ∀ j < 𝒮.tileL n,
      (𝒮.group (slot 7 j (𝒮.tileIdx n))).size ≤ (𝒮.group (𝒮.tileRow n)).size ∧
      64 * (3 + 𝒮.tileS n * (𝒮.group (slot 7 j (𝒮.tileIdx n))).size) ≤ 𝒮.tileW n
  /-- The node table holds the radial factors of each mode within `κ / 2 ^ 48`. -/
  node_le : ∀ (a : Fin N) (I : Fin 3) (p : ℕ), p < 24 → ∀ i : Fin 32,
    |basisFrameRadial 32 (𝒮.kind a) (𝒮.degree a) (𝒮.root a)
        (radialRule.panelNode 0 32 24 p i) I -
      radialFrameWeight (𝒮.kind a) (𝒮.root a) I *
        (((slot 210 a (𝒮.nodeRow (min (radialFrameComponent (𝒮.kind a) I) 1) p i) : ℝ) -
          2 ^ 61) / 2 ^ 48)| ≤
      |radialFrameWeight (𝒮.kind a) (𝒮.root a) I| * (1 / 2 ^ 48)
  /-- The stored node values of each mode are at most its magnitude. -/
  nodeRow_mag : ∀ c p i a, c < 2 → p < 24 → i < 32 → a < N →
    |(slot 210 a (𝒮.nodeRow c p i) : ℤ) - 2 ^ 61| ≤ (𝒮.nodeMag a : ℤ)
  /-- Every slot of the node table is below `2 ^ 62`. -/
  nodeRow_slot_lt : ∀ c p i x, slot 210 x (𝒮.nodeRow c p i) < 2 ^ 62
  /-- The root of each mode is a parameter of a Bessel field of its kind and degree. -/
  basisParameters : ∀ a, BasisParameters (𝒮.kind a) (𝒮.degree a) (𝒮.root a)
  /-- The amplitudes of the radial factors of each mode. -/
  amp_le : ∀ a, ∑ i, basisRadialAmplitude (𝒮.kind a) (𝒮.degree a) (𝒮.root a) i ≤
    |𝒮.kappa a| * (𝒮.amp a : ℝ)
  /-- The rate of the radial factors of each mode. -/
  rate_le : ∀ a, basisRadialRate 32 (𝒮.degree a) (𝒮.root a) ≤ 25 / 4
  /-- The frame weights are not negative. -/
  kappa_nonneg : ∀ a, 0 ≤ 𝒮.kappa a

/-- **A certificate of the tiles of a sector** for the angular families `fam` and the table `g`
of radial combinations: every tile literal is the tile program, every block passed its checks,
the stored weight sums are at most `Γ`, and every angular row of every block is stored. -/
structure Certificate (fam : Fin 6 → TrigFamily) (g : ℕ → Fin 6 → ℕ) (lit : ℕ → ℕ) (Γ : ℕ) :
    Prop where
  /-- The literal of each tile is the tile program. -/
  lit_eq : ∀ n < 𝒮.tiles, lit n = tileCert g (𝒮.tileS n) (𝒮.tileD n) (𝒮.tileW n) 𝒮.nodeRow
    (𝒮.group (𝒮.tileRow n)) (tileInput fam 𝒮.group (𝒮.tileRow n) (𝒮.tileL n) (𝒮.tileIdx n))
  /-- Every block certificate passed its checks. -/
  flag : ∀ n < 𝒮.tiles, ∀ j < 𝒮.tileL n, slot 64 0 (slot (𝒮.tileW n) j (lit n)) = 1
  /-- The stored weight sum of every block is at most `Γ`. -/
  weight : ∀ n < 𝒮.tiles, ∀ j < 𝒮.tileL n, certWeight (slot (𝒮.tileW n) j (lit n)) ≤ Γ
  /-- Every angular row of every block is stored. -/
  angular : ∀ n < 𝒮.tiles, ∀ j < 𝒮.tileL n,
    blockAngularCheck fam (𝒮.group (𝒮.tileRow n)) (𝒮.group (slot 7 j (𝒮.tileIdx n))) = true

/-- **A certificate from its tiles.** If every tile literal is the tile program and passes the
finite test of its blocks, and the weight of every tile is at most `Γ`, the literals are a
certificate of the sector. -/
theorem Certificate.of_tiles {fam : Fin 6 → TrigFamily} {g : ℕ → Fin 6 → ℕ} {lit : ℕ → ℕ} {Γ : ℕ}
    (h : ∀ n < 𝒮.tiles, lit n = tileCert g (𝒮.tileS n) (𝒮.tileD n) (𝒮.tileW n) 𝒮.nodeRow
        (𝒮.group (𝒮.tileRow n))
        (tileInput fam 𝒮.group (𝒮.tileRow n) (𝒮.tileL n) (𝒮.tileIdx n)) ∧
      tileCheck fam (𝒮.tileL n) (𝒮.tileW n) (𝒮.group (𝒮.tileRow n))
        (fun j ↦ 𝒮.group (slot 7 j (𝒮.tileIdx n))) (lit n) = true)
    (hΓ : ∀ n < 𝒮.tiles, tileWeight (𝒮.tileL n) (𝒮.tileW n) (lit n) ≤ Γ) :
    𝒮.Certificate fam g lit Γ := by
  have hj (n : ℕ) (hn : n < 𝒮.tiles) (j : ℕ) (hj : j < 𝒮.tileL n) :
      slot 64 0 (slot (𝒮.tileW n) j (lit n)) = 1 ∧
      blockAngularCheck fam (𝒮.group (𝒮.tileRow n)) (𝒮.group (slot 7 j (𝒮.tileIdx n))) =
        true := by
    have := natAll_spec (h n hn).2 hj
    simpa only [Bool.and_eq_true, Nat.beq_eq] using this
  exact ⟨fun n hn ↦ (h n hn).1, fun n hn j hjl ↦ (hj n hn j hjl).1,
    fun n hn j hjl ↦ (certWeight_le_tileWeight hjl).trans (hΓ n hn),
    fun n hn j hjl ↦ (hj n hn j hjl).2⟩

/-- The certified integer of the entry of the modes `a`, `b`: the rounded integer
`∑ c a b / 2 ^ 109` of their block, on the grid `2 ^ (-35)` of the reduced pairing. -/
def entry (lit : ℕ → ℕ) (a b : Fin N) : ℤ :=
  let gA := 𝒮.groupOf a
  let gB := 𝒮.groupOf b
  let n := 𝒮.locTile gA gB
  let q := if 𝒮.locSwap gA gB = 0 then 𝒮.column a + 𝒮.tileS n * 𝒮.column b
    else 𝒮.column b + 𝒮.tileS n * 𝒮.column a
  (slot 64 (3 + q) (slot (𝒮.tileW n) (𝒮.locPos gA gB) (lit n)) : ℤ) - 2 ^ 63

/-- The exact integer `∑ c a b` behind `entry a b`, from the block in its stored orientation. -/
def exact (fam : Fin 6 → TrigFamily) (g : ℕ → Fin 6 → ℕ) (a b : Fin N) : ℤ :=
  let gA := 𝒮.groupOf a
  let gB := 𝒮.groupOf b
  if 𝒮.locSwap gA gB = 0 then
    blockExact (weightAt g (𝒮.group gA) (𝒮.group gB)
      (blockAngularRows fam (𝒮.group gA) (𝒮.group gB))) 𝒮.nodeRow (𝒮.group gA) (𝒮.group gB)
      (𝒮.column a) (𝒮.column b)
  else
    blockExact (weightAt g (𝒮.group gB) (𝒮.group gA)
      (blockAngularRows fam (𝒮.group gB) (𝒮.group gA))) 𝒮.nodeRow (𝒮.group gB) (𝒮.group gA)
      (𝒮.column b) (𝒮.column a)

/-- The certified value of the entry `(a, b)`: `2π κ_a κ_b entry / 2 ^ 35`. -/
noncomputable def value (lit : ℕ → ℕ) (a b : Fin N) : ℝ :=
  2 * π * 𝒮.kappa a * 𝒮.kappa b * 𝒮.entry lit a b / 2 ^ 35

/-- The magnitude bound of the node factors of a mode. -/
noncomputable def mag (a : Fin N) : ℝ := (𝒮.nodeMag a : ℝ) / 2 ^ 48

/-- The error bound of the entry `(a, b)`, for a bound `Γ` of the stored weight sums and the
remainder constant `c` of the rule:
`2π |κ_a κ_b| (ε_A μ_a μ_b + c ā_a ā_b + ε_N (μ_a + μ_b) + ε_B)` with
`ε_A = 3072 · 900 / 2 ^ 48`, `ε_N = (Γ / 2 ^ 48 + ε_A) / 2 ^ 48` and
`ε_B = ε_N / 2 ^ 48 + 2 ^ (-36)`. -/
noncomputable def error (Γ : ℕ) (c : ℝ) (a b : Fin N) : ℝ :=
  2 * π * |𝒮.kappa a * 𝒮.kappa b| * (3072 * 900 / 2 ^ 48 * 𝒮.mag a * 𝒮.mag b +
    c * 𝒮.amp a * 𝒮.amp b +
    ((Γ : ℝ) / 2 ^ 48 + 3072 * 900 / 2 ^ 48) / 2 ^ 48 * (𝒮.mag a + 𝒮.mag b) +
    (((Γ : ℝ) / 2 ^ 48 + 3072 * 900 / 2 ^ 48) / 2 ^ 48 / 2 ^ 48 + 1 / 2 ^ 36))

/-- The error bound of the entry `(a, b)` for the error `η` of a node weight: the formula of
`error` with `ε_A = 3072 η`. The error `error` is the case `η = 900 / 2 ^ 48`
(`error_eq_errorAt`). -/
noncomputable def errorAt (η : ℝ) (Γ : ℕ) (c : ℝ) (a b : Fin N) : ℝ :=
  2 * π * |𝒮.kappa a * 𝒮.kappa b| * (3072 * η * 𝒮.mag a * 𝒮.mag b +
    c * 𝒮.amp a * 𝒮.amp b +
    ((Γ : ℝ) / 2 ^ 48 + 3072 * η) / 2 ^ 48 * (𝒮.mag a + 𝒮.mag b) +
    (((Γ : ℝ) / 2 ^ 48 + 3072 * η) / 2 ^ 48 / 2 ^ 48 + 1 / 2 ^ 36))

/-- The error bound `error` is `errorAt` for the node weight error `900 / 2 ^ 48`. -/
theorem error_eq_errorAt (Γ : ℕ) (c : ℝ) (a b : Fin N) :
    𝒮.error Γ c a b = 𝒮.errorAt (900 / 2 ^ 48) Γ c a b := by
  unfold error errorAt
  ring

/-- The frame scale `ρ_a = √(2π) κ_a` of a mode. -/
noncomputable def rho (a : Fin N) : ℝ := √(2 * π) * 𝒮.kappa a

/-- The frame scales of a valid sector are nonnegative. -/
theorem Valid.rho_nonneg {𝒮 : Sector N} (h𝒮 : 𝒮.Valid) (a : Fin N) : 0 ≤ 𝒮.rho a :=
  mul_nonneg (Real.sqrt_nonneg _) (h𝒮.kappa_nonneg a)

/-- The value of an entry is `ρ_a ρ_b` times its stored integer on the grid `2 ^ (-35)`. -/
theorem value_eq_rho (lit : ℕ → ℕ) (a b : Fin N) :
    𝒮.value lit a b = 𝒮.rho a * 𝒮.rho b * ((𝒮.entry lit a b : ℝ) / 2 ^ 35) := by
  have h : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
  unfold value rho
  rw [mul_div_assoc]
  generalize √(2 * π) = s at h ⊢
  rw [← h]
  ring

/-- The error bound of an entry of a valid sector is `ρ_a ρ_b` times a bound in the magnitudes
and amplitudes of the two modes. -/
theorem Valid.error_eq_rho {𝒮 : Sector N} (h𝒮 : 𝒮.Valid) (Γ : ℕ) (c : ℝ) (a b : Fin N) :
    𝒮.error Γ c a b = 𝒮.rho a * 𝒮.rho b * (3072 * 900 / 2 ^ 48 * 𝒮.mag a * 𝒮.mag b +
      c * 𝒮.amp a * 𝒮.amp b +
      ((Γ : ℝ) / 2 ^ 48 + 3072 * 900 / 2 ^ 48) / 2 ^ 48 * (𝒮.mag a + 𝒮.mag b) +
      (((Γ : ℝ) / 2 ^ 48 + 3072 * 900 / 2 ^ 48) / 2 ^ 48 / 2 ^ 48 + 1 / 2 ^ 36)) := by
  have h : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
  unfold error rho
  rw [abs_of_nonneg (mul_nonneg (h𝒮.kappa_nonneg a) (h𝒮.kappa_nonneg b))]
  generalize √(2 * π) = s at h ⊢
  rw [← h]
  ring

/-- The error bound `errorAt` of an entry of a valid sector is `ρ_a ρ_b` times a bound in the
magnitudes and amplitudes of the two modes. -/
theorem Valid.errorAt_eq_rho {𝒮 : Sector N} (h𝒮 : 𝒮.Valid) (η : ℝ) (Γ : ℕ) (c : ℝ)
    (a b : Fin N) :
    𝒮.errorAt η Γ c a b = 𝒮.rho a * 𝒮.rho b * (3072 * η * 𝒮.mag a * 𝒮.mag b +
      c * 𝒮.amp a * 𝒮.amp b +
      ((Γ : ℝ) / 2 ^ 48 + 3072 * η) / 2 ^ 48 * (𝒮.mag a + 𝒮.mag b) +
      (((Γ : ℝ) / 2 ^ 48 + 3072 * η) / 2 ^ 48 / 2 ^ 48 + 1 / 2 ^ 36)) := by
  have h : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
  unfold errorAt rho
  rw [abs_of_nonneg (mul_nonneg (h𝒮.kappa_nonneg a) (h𝒮.kappa_nonneg b))]
  generalize √(2 * π) = s at h ⊢
  rw [← h]
  ring

end Sector

/-- **The facts about an expansion** that the entries of a sector need, for pairs of modes whose
rates add up to at most `R`: its radial families vanish at the boundary, `g` is a table of its
radial combinations, its weighted budgets of order `1` and `64` are at most `516` and `B` for
base rates up to `1 / 16 + R`, and `c` bounds the remainder constant of the rule with `24`
panels for these budgets. All modes below the cut `100` have `R = 25 / 2`. -/
structure Budgets (Q : Expansion 300 150) (g : ℕ → Fin 6 → ℕ) (R B c : ℝ) : Prop where
  /-- The radial families vanish at the boundary of the ball. -/
  dirichlet : Q.RadialDirichlet
  /-- `g` is a table of radial combinations of the expansion. -/
  table : RadialTable Q g
  /-- The budget of order `1`. -/
  slope : ∀ s : Fin 6, ∀ ρ : ℝ, ρ ≤ 1 / 16 + R →
    ∑ m : Fin 300, (∑ n : Fin 150, |Q.coefficient s m n|) *
      (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ 1 ≤ 516
  /-- The budget of order `64`. -/
  remainder : ∀ s : Fin 6, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 / 16 + R →
    ∑ m : Fin 300, (∑ n : Fin 150, |Q.coefficient s m n|) *
      (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ (2 * 32) ≤ B
  /-- The remainder constant of the rule. -/
  constant : 24 * ((32 / 24 / 2 : ℝ) ^ 2 * (32 ^ 2 * 513 * 516) * (1 / 10 ^ 29) +
    (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * ((32 ^ 2 * 513 * B) /
      ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ c

namespace Sector.Certificate

variable {N : ℕ} {𝒮 : Sector N} {fam : Fin 6 → TrigFamily} {g : ℕ → Fin 6 → ℕ} {lit : ℕ → ℕ}
  {Γ : ℕ}

/-- **A slot of a tile literal is the certificate of its block.** -/
theorem tile_block (h𝒮 : 𝒮.Valid) (cert : 𝒮.Certificate fam g lit Γ) {n j : ℕ}
    (hn : n < 𝒮.tiles) (hj : j < 𝒮.tileL n) :
    slot (𝒮.tileW n) j (lit n) =
      blockCert (𝒮.tileS n) (𝒮.group (𝒮.tileRow n)).size
        (𝒮.group (slot 7 j (𝒮.tileIdx n))).size (𝒮.tileD n)
        (blockAccOf g (𝒮.tileS n) 𝒮.nodeRow (𝒮.group (𝒮.tileRow n))
          (𝒮.group (slot 7 j (𝒮.tileIdx n)))
          (blockAngularRows fam (𝒮.group (𝒮.tileRow n))
            (𝒮.group (slot 7 j (𝒮.tileIdx n))))) := by
  have hshape := (h𝒮.tile_shape n hn).2
  rw [cert.lit_eq n hn, slot_tileCert]
  · simp [tileInput, tileCols, List.getElem_map, List.getElem_range]
  · intro c hc
    simp only [tileInput, tileCols, List.map_map, List.mem_map, List.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    exact (hshape i hi).2
  · simpa [tileInput, tileCols] using hj

/-- A block certificate with flag `1` is not `0`. -/
theorem slot_ne_zero (cert : 𝒮.Certificate fam g lit Γ) {n j : ℕ} (hn : n < 𝒮.tiles)
    (hj : j < 𝒮.tileL n) : slot (𝒮.tileW n) j (lit n) ≠ 0 := by
  intro h0
  have hf := cert.flag n hn j hj
  rw [h0] at hf
  simp [slot_eq] at hf

/-- **The stored integer is the rounded exact sum**: for all modes `a`, `b` of the sector, the
stored entry differs by at most `1/2` from `exact / 2 ^ 109`. -/
theorem entry_spec (h𝒮 : 𝒮.Valid) (cert : 𝒮.Certificate fam g lit Γ) (a b : Fin N) :
    |(𝒮.entry lit a b : ℝ) - (𝒮.exact fam g a b : ℝ) / 2 ^ 109| ≤ 1 / 2 := by
  obtain ⟨hgA, -, -, -, hxA⟩ := h𝒮.groupOf_spec a
  obtain ⟨hgB, -, -, -, hxB⟩ := h𝒮.groupOf_spec b
  obtain ⟨hn, hj, h0, h1⟩ := h𝒮.loc_spec _ hgA _ hgB
  unfold Sector.entry Sector.exact
  simp only
  generalize 𝒮.groupOf a = gA at *
  generalize 𝒮.groupOf b = gB at *
  generalize hnn : 𝒮.locTile gA gB = n at *
  generalize hjj : 𝒮.locPos gA gB = j at *
  have hS : 𝒮.tileS n = (𝒮.group (𝒮.tileRow n)).size + 2 := (h𝒮.tile_shape n hn).1
  have hsz := (h𝒮.tile_shape n hn).2 j hj
  have hblock := cert.tile_block h𝒮 hn hj
  have hne := cert.slot_ne_zero hn hj
  by_cases hsw : 𝒮.locSwap gA gB = 0
  · obtain ⟨hr, hc⟩ := h0 hsw
    rw [hr] at hS
    rw [hr, hc] at hblock hsz
    simp only [hsw, ↓reduceIte]
    rw [hblock] at hne ⊢
    have hE := tileCert_entry g (by omega) (by omega) h𝒮.nodeRow_slot_lt hne hxA hxB
    push_cast at hE ⊢
    convert hE using 4
    norm_num
  · obtain ⟨hr, hc⟩ := h1 hsw
    rw [hr] at hS
    rw [hr, hc] at hblock hsz
    simp only [hsw, ↓reduceIte]
    rw [hblock] at hne ⊢
    have hE := tileCert_entry g (by omega) (by omega) h𝒮.nodeRow_slot_lt hne hxB hxA
    push_cast at hE ⊢
    convert hE using 4
    norm_num

variable {Q : Expansion 300 150} {R B c : ℝ}

/-- **The pairing from one block.** For the modes `a`, `b` of the row and column groups of
block `j` of tile `n`, with rates adding up to at most `R`, and for a bound `η` of the error of
a node weight, the pairing is `2π κ_a κ_b blockExact / 2 ^ 144` up to the error of
`integral_block_entry_le_of_weight`. -/
theorem block_entry_le (h𝒮 : 𝒮.Valid) (hQ : Budgets Q g R B c) {η : ℝ} (hη : 0 ≤ η)
    (hW : NodeWeightBound Q g η)
    (cert : 𝒮.Certificate Q.angular g lit Γ) {a b : Fin N} {n j : ℕ} (hn : n < 𝒮.tiles)
    (hj : j < 𝒮.tileL n) (hr : 𝒮.tileRow n = 𝒮.groupOf a)
    (hc : slot 7 j (𝒮.tileIdx n) = 𝒮.groupOf b)
    (hR : basisRadialRate 32 (𝒮.degree a) (𝒮.root a) +
      basisRadialRate 32 (𝒮.degree b) (𝒮.root b) ≤ R) :
    |(∫ z in Metric.ball (0 : ℝ^3) 32, ⟪𝒮.basis a z, Q.operator 32 z (𝒮.basis b z)⟫) -
        2 * π * (𝒮.kappa a * 𝒮.kappa b * ((blockExact (weightAt g (𝒮.group (𝒮.groupOf a))
          (𝒮.group (𝒮.groupOf b)) (blockAngularRows Q.angular (𝒮.group (𝒮.groupOf a))
            (𝒮.group (𝒮.groupOf b)))) 𝒮.nodeRow (𝒮.group (𝒮.groupOf a))
              (𝒮.group (𝒮.groupOf b)) (𝒮.column a) (𝒮.column b) : ℝ) / 2 ^ 144))| ≤
      2 * π * (|𝒮.kappa a * 𝒮.kappa b| * ((1 / 2 ^ 48 * (𝒮.mag b + 1 / 2 ^ 48) +
        𝒮.mag a * (1 / 2 ^ 48)) * ((Γ : ℝ) / 2 ^ 48 + 3072 * η) +
        3072 * η * (𝒮.mag a * 𝒮.mag b) + (𝒮.amp a : ℝ) * (𝒮.amp b : ℝ) * c)) := by
  obtain ⟨hgA, hkA, hdA, hsA, hxA⟩ := h𝒮.groupOf_spec a
  obtain ⟨hgB, hkB, hdB, hsB, hxB⟩ := h𝒮.groupOf_spec b
  set G := 𝒮.group (𝒮.groupOf a) with hG
  set G' := 𝒮.group (𝒮.groupOf b) with hG'
  set x := 𝒮.column a
  set y := 𝒮.column b
  have hlA : G.degree < 100 := h𝒮.group_degree _ hgA
  have hlB : G'.degree < 100 := h𝒮.group_degree _ hgB
  have hang : blockAngularCheck Q.angular G G' = true := by
    have h := cert.angular n hn j hj
    rwa [hr, hc] at h
  have hS : 𝒮.tileS n = (𝒮.group (𝒮.tileRow n)).size + 2 := (h𝒮.tile_shape n hn).1
  have hsz := (h𝒮.tile_shape n hn).2 j hj
  have hw := cert.weight n hn j hj
  have hblock := cert.tile_block h𝒮 hn hj
  have hne := cert.slot_ne_zero hn hj
  rw [hr, hc] at hblock hsz
  rw [hr] at hS
  rw [hblock] at hne hw
  have hΓ := sum_abs_weightReal_le g (by omega) (by omega) hne
  have hΓ' : ∑ k ∈ range 768, ∑ j' ∈ range (fpCount G.kind G'.kind),
      |weightReal g G G' (blockAngularRows Q.angular G G') k j'| ≤ (Γ : ℝ) / 2 ^ 48 := by
    refine hΓ.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast hw
  have hA : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |basisFrameRadial 32 G.kind G.degree
      (𝒮.root a) (nodeR k) (fpI G.kind G'.kind j') -
        𝒮.kappa a * rowFactor 𝒮.nodeRow G G' x k j'| ≤ |𝒮.kappa a| * (1 / 2 ^ 48) := by
    intro k hk j' hj'
    have hp : k / 32 < 24 := by omega
    have h := h𝒮.node_le a (fpI G.kind G'.kind j') _ hp ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩
    obtain ⟨hw1, hw2⟩ := fp_row_facts hj' (𝒮.root a)
    rw [← hkA, ← hdA, hw1, hw2] at h
    unfold rowFactor nodeRowAt nodeR Sector.kappa
    rw [← hkA, hsA]
    exact h
  have hB : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |basisFrameRadial 32 G'.kind G'.degree
      (𝒮.root b) (nodeR k) (fpJ G.kind G'.kind j') -
        𝒮.kappa b * colFactor 𝒮.nodeRow G G' y k j'| ≤ |𝒮.kappa b| * (1 / 2 ^ 48) := by
    intro k hk j' hj'
    have hp : k / 32 < 24 := by omega
    have h := h𝒮.node_le b (fpJ G.kind G'.kind j') _ hp ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩
    obtain ⟨hw1, hw2⟩ := fp_col_facts hj' (𝒮.root b)
    rw [← hkB, ← hdB, hw1, hw2] at h
    unfold colFactor nodeRowAt nodeR Sector.kappa
    rw [← hkB, hsB]
    exact h
  have hμ : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |rowFactor 𝒮.nodeRow G G' x k j'| ≤
      𝒮.mag a := by
    intro k hk j' hj'
    have h := h𝒮.nodeRow_mag _ (k / 32) (k % 32) a (fpRow_lt G.kind G'.kind hj') (by omega)
      (Nat.mod_lt k (by norm_num)) a.isLt
    unfold rowFactor nodeRowAt Sector.mag
    rw [hsA, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hμ' : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |colFactor 𝒮.nodeRow G G' y k j'| ≤
      𝒮.mag b := by
    intro k hk j' hj'
    have h := h𝒮.nodeRow_mag _ (k / 32) (k % 32) b (fpCol_lt G.kind G'.kind hj') (by omega)
      (Nat.mod_lt k (by norm_num)) b.isLt
    unfold colFactor nodeRowAt Sector.mag
    rw [hsB, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hP : BasisParameters G.kind G.degree (𝒮.root a) := by
    rw [hkA, hdA]; exact h𝒮.basisParameters a
  have hP' : BasisParameters G'.kind G'.degree (𝒮.root b) := by
    rw [hkB, hdB]; exact h𝒮.basisParameters b
  have hamp : ∑ i, basisRadialAmplitude G.kind G.degree (𝒮.root a) i ≤
      |𝒮.kappa a| * (𝒮.amp a : ℝ) := by rw [hkA, hdA]; exact h𝒮.amp_le a
  have hamp' : ∑ i, basisRadialAmplitude G'.kind G'.degree (𝒮.root b) i ≤
      |𝒮.kappa b| * (𝒮.amp b : ℝ) := by rw [hkB, hdB]; exact h𝒮.amp_le b
  have hrate : basisRadialRate 32 G.degree (𝒮.root a) +
      basisRadialRate 32 G'.degree (𝒮.root b) ≤ R := by
    rw [hdA, hdB]
    exact hR
  have h := integral_block_entry_le_of_weight hQ.dirichlet hQ.slope hQ.remainder hQ.constant hη
    (fun _ hk _ hj ↦ hW hk hj hlA hlB (angularRow_ne_zero_of_check hang hj))
    hP hP' hlA hlB hang hA hB hμ hμ' (by positivity) (by positivity) hΓ' hamp hamp' hrate
  unfold Sector.basis
  rw [← hkA, ← hdA, ← hkB, ← hdB]
  exact h

/-- The pairing of two modes of a sector is symmetric. -/
theorem integral_comm (𝒮 : Sector N) (Q : Expansion 300 150) (a b : Fin N) :
    ∫ z in Metric.ball (0 : ℝ^3) 32, ⟪𝒮.basis a z, Q.operator 32 z (𝒮.basis b z)⟫ =
      ∫ z in Metric.ball (0 : ℝ^3) 32, ⟪𝒮.basis b z, Q.operator 32 z (𝒮.basis a z)⟫ := by
  refine MeasureTheory.setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
  have hs := (Q.isSelfAdjoint_operator 32 z).isSymmetric (𝒮.basis b z) (𝒮.basis a z)
  simp only [ContinuousLinearMap.coe_coe] at hs
  exact (real_inner_comm _ _).trans hs

/-- **The certified entries of the matrix (6.6) of a sector, by the rates of the two modes
and the error of a node weight.** For a valid sector, a certificate of the tiles, a bound `η`
of the error of a node weight and two modes `a`, `b` whose rates add up to at most `R`, the
pairing lies within `errorAt η a b` of `value a b`, where the error has the remainder constant
`c` of the budgets of the expansion at `R`. A pair of modes of low rate has a much smaller
constant than the one that serves all pairs, and the tiles are the same for every `η`. -/
theorem mem_of_rate_of_weight (h𝒮 : 𝒮.Valid) (hQ : Budgets Q g R B c) {η : ℝ} (hη : 0 ≤ η)
    (hW : NodeWeightBound Q g η)
    (cert : 𝒮.Certificate Q.angular g lit Γ) (a b : Fin N)
    (hR : basisRadialRate 32 (𝒮.degree a) (𝒮.root a) +
      basisRadialRate 32 (𝒮.degree b) (𝒮.root b) ≤ R) :
    |(∫ z in Metric.ball (0 : ℝ^3) 32, ⟪𝒮.basis a z, Q.operator 32 z (𝒮.basis b z)⟫) -
      𝒮.value lit a b| ≤ 𝒮.errorAt η Γ c a b := by
  have hspec := cert.entry_spec h𝒮 a b
  obtain ⟨hgA, -, -, -, -⟩ := h𝒮.groupOf_spec a
  obtain ⟨hgB, -, -, -, -⟩ := h𝒮.groupOf_spec b
  obtain ⟨hn, hj, h0, h1⟩ := h𝒮.loc_spec _ hgA _ hgB
  have hk0 := h𝒮.kappa_nonneg a
  have hk1 := h𝒮.kappa_nonneg b
  -- the stored entry against the exact block sum
  have hround : |2 * π * (𝒮.kappa a * 𝒮.kappa b * ((𝒮.exact Q.angular g a b : ℝ) / 2 ^ 144)) -
      𝒮.value lit a b| ≤ 2 * π * (|𝒮.kappa a * 𝒮.kappa b| * (1 / 2 ^ 36)) := by
    unfold Sector.value
    have e : 2 * π * (𝒮.kappa a * 𝒮.kappa b * ((𝒮.exact Q.angular g a b : ℝ) / 2 ^ 144)) -
        2 * π * 𝒮.kappa a * 𝒮.kappa b * 𝒮.entry lit a b / 2 ^ 35 =
        2 * π * (𝒮.kappa a * 𝒮.kappa b) * (((𝒮.exact Q.angular g a b : ℝ) / 2 ^ 109 -
          𝒮.entry lit a b) / 2 ^ 35) := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 35), abs_sub_comm]
    have : |(𝒮.entry lit a b : ℝ) - (𝒮.exact Q.angular g a b : ℝ) / 2 ^ 109| / 2 ^ 35 ≤
        1 / 2 ^ 36 := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ 1 / 2 := hspec
        _ = 1 / 2 ^ 36 * 2 ^ 35 := by norm_num
    calc 2 * π * |𝒮.kappa a * 𝒮.kappa b| * (|(𝒮.entry lit a b : ℝ) -
          (𝒮.exact Q.angular g a b : ℝ) / 2 ^ 109| / 2 ^ 35) ≤
          2 * π * |𝒮.kappa a * 𝒮.kappa b| * (1 / 2 ^ 36) := by gcongr
      _ = _ := by ring
  -- the block bound in the orientation of the block
  have hblk : |(∫ z in Metric.ball (0 : ℝ^3) 32, ⟪𝒮.basis a z,
      Q.operator 32 z (𝒮.basis b z)⟫) -
      2 * π * (𝒮.kappa a * 𝒮.kappa b * ((𝒮.exact Q.angular g a b : ℝ) / 2 ^ 144))| ≤
      2 * π * (|𝒮.kappa a * 𝒮.kappa b| * ((1 / 2 ^ 48 * (𝒮.mag b + 1 / 2 ^ 48) +
        𝒮.mag a * (1 / 2 ^ 48)) * ((Γ : ℝ) / 2 ^ 48 + 3072 * η) +
        3072 * η * (𝒮.mag a * 𝒮.mag b) + (𝒮.amp a : ℝ) * (𝒮.amp b : ℝ) * c)) := by
    by_cases hsw : 𝒮.locSwap (𝒮.groupOf a) (𝒮.groupOf b) = 0
    · obtain ⟨hr, hc⟩ := h0 hsw
      have h := cert.block_entry_le h𝒮 hQ hη hW hn hj hr hc hR
      unfold Sector.exact
      simp only [hsw, ↓reduceIte]
      exact h
    · obtain ⟨hr, hc⟩ := h1 hsw
      have h := cert.block_entry_le h𝒮 hQ hη hW (a := b) (b := a) hn hj hr hc
        (by rw [add_comm]; exact hR)
      unfold Sector.exact
      simp only [hsw, ↓reduceIte]
      rw [integral_comm, mul_comm (𝒮.kappa a) (𝒮.kappa b)]
      refine h.trans (le_of_eq ?_)
      ring
  refine (abs_sub_le _ _ _).trans ((add_le_add hblk hround).trans (le_of_eq ?_))
  unfold Sector.errorAt
  ring

/-- **The certified entries of the matrix (6.6) of a sector, by the rates of the two modes.**
For a valid sector, a certificate of the tiles and two modes `a`, `b` whose rates add up to at
most `R`, the pairing lies within `error a b` of `value a b`, where the error has the remainder
constant `c` of the budgets of the expansion at `R`. This is the case `η = 900 / 2 ^ 48` of
`mem_of_rate_of_weight`, the node weight error from the slots of the angular rows. -/
theorem mem_of_rate (h𝒮 : 𝒮.Valid) (hQ : Budgets Q g R B c)
    (cert : 𝒮.Certificate Q.angular g lit Γ) (a b : Fin N)
    (hR : basisRadialRate 32 (𝒮.degree a) (𝒮.root a) +
      basisRadialRate 32 (𝒮.degree b) (𝒮.root b) ≤ R) :
    |(∫ z in Metric.ball (0 : ℝ^3) 32, ⟪𝒮.basis a z, Q.operator 32 z (𝒮.basis b z)⟫) -
      𝒮.value lit a b| ≤ 𝒮.error Γ c a b := by
  rw [𝒮.error_eq_errorAt]
  exact cert.mem_of_rate_of_weight h𝒮 hQ (by positivity) hQ.table.nodeWeightBound a b hR

/-- **The certified entries of the matrix (6.6) of a sector, with the bound `100` of the
angular integrals.** Under the hypotheses of `mem_of_rate` the pairing lies within
`errorAt (311 / 2 ^ 48) a b` of `value a b`: the term of the node weights is `311 / 900` of
that of `error`. The values and the tiles are the same. -/
theorem mem_of_rate_fine (h𝒮 : 𝒮.Valid) (hQ : Budgets Q g R B c)
    (cert : 𝒮.Certificate Q.angular g lit Γ) (a b : Fin N)
    (hR : basisRadialRate 32 (𝒮.degree a) (𝒮.root a) +
      basisRadialRate 32 (𝒮.degree b) (𝒮.root b) ≤ R) :
    |(∫ z in Metric.ball (0 : ℝ^3) 32, ⟪𝒮.basis a z, Q.operator 32 z (𝒮.basis b z)⟫) -
      𝒮.value lit a b| ≤ 𝒮.errorAt (311 / 2 ^ 48) Γ c a b :=
  cert.mem_of_rate_of_weight h𝒮 hQ (by positivity) hQ.table.nodeWeightBound_fine a b hR

/-- **The certified entries of the matrix (6.6) of a sector.** For a valid sector, an expansion
with its budgets for all pairs of modes (`R = 25 / 2`) and a certificate of the tiles, the
pairing of every two modes `a`, `b` lies within `error a b` of `value a b`. -/
theorem mem (h𝒮 : 𝒮.Valid) (hQ : Budgets Q g (25 / 2) B c)
    (cert : 𝒮.Certificate Q.angular g lit Γ) (a b : Fin N) :
    |(∫ z in Metric.ball (0 : ℝ^3) 32, ⟪𝒮.basis a z, Q.operator 32 z (𝒮.basis b z)⟫) -
      𝒮.value lit a b| ≤ 𝒮.error Γ c a b :=
  cert.mem_of_rate h𝒮 hQ a b (by linarith [h𝒮.rate_le a, h𝒮.rate_le b])

end Sector.Certificate

end NavierStokes.Nonuniqueness.Exact.Ball.Pairing
