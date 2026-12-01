/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerPoints
public import NavierStokes.Nonuniqueness.Exact.Constants.Inputs

/-!
# The bound (4.71) on a row of cells inside the ball, from its tests

## Motivation

Inside the ball the bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) says that
`G + Q` is at least `-η₁ = -0.1909`, where `G` is the symmetric part of the frame matrix of
`∇Ū` and `Q` the compensation matrix at `t = (11 π / 32) tan β`. The tests of a row of cells
are statements about stored integers. Do passing tests prove the bound at every point of the
row?

## The idea

Yes, in three steps, for a point `(β, θ)` of a cell `(j, n)` of the mesh of `G`.

1. The point lies in a rectangle of the mesh of `Q`: between two consecutive lines of the row
   and two consecutive angular nodes of the cell. At its four corners the form of `model + Q`
   is at least minus the shift of the band, up to the errors of the values
   (`le_form_model_add_of_point`).
2. On the rectangle `model + Q` satisfies the estimate of Section 7.4: the model has the
   constant second derivatives `modelBeta`, `modelTheta`, bounded by the tests of the cell, and
   `Q` along `t = (11 π / 32) tan β` has the bounds that the certificate of (4.72) proved on its
   bands. So the form of `model + Q` at the point loses at most
   `((b₀ + DQ₀) k₀² + (b₁ + DQ₁) k₁²) / 8`, where `b₀`, `b₁` bound the curvatures of the model,
   `DQ₀`, `DQ₁` the second derivatives of `Q` along the lines, and `k₀`, `k₁` are the sides of
   the rectangle.
3. `G` is within `(E₀ + E₁) h² / 8` of its model on the cell
   (`le_sum_symmetricSixWeight_add_of_quadModel`): the second derivatives of `G` are within
   `E₀`, `E₁` of the curvatures of the model, by the second differences at the corners and the
   fourth derivatives on the plane.

The numbers of a band (`BandNumbers`) say that the shift plus the three losses is at most `η₁`.
They hold the four bounds times `h²`: `c₀ = b₀ h²`, `c₁ = b₁ h²`, `e₀ = E₀ h²`, `e₁ = E₁ h²`.

## Main results

* `sixSq`, `epsBeta`, `epsTheta`, `compLoss`, `compLossθ` (definitions): the Frobenius sum of
  six entries, the terms of the fourth derivatives, and the bounds of the second derivatives
  of `Q` along the lines of a band.
* `BandNumbers` (definition): what the numbers of a band have to satisfy.
* `cellModel` (definition): the quadratic model of `G` on a cell of its mesh.
* `exists_lines`, `exists_node` (all rows with the facts of their tests; all meshes of `Q`):
  the two lines and the two angular nodes around a point of a cell.
* `le_form_model_add_of_rectangle` (one example, the November data; all cells and all
  rectangles of the mesh of `Q`): the form of `model + Q` on a rectangle.
* `le_form_model_add_of_row`, `le_form_add_of_cellModel` (one example; all rows `j < 869` and
  all cells): the form of `model + Q` on a cell from the tests, and the form of `G + Q` from
  it.
* `cell_lower` (one example; all rows `j < 869`): the bound at every point of a row of cells.
  Conditional: the tests `rowTest`, `fourthTest` of all rows, the facts of the tests of the
  row, the places of its lines, and the numbers of its band are hypotheses.

## Relations

`le_form_model_add_of_point` (`Strain/InnerPoints.lean`), `matrixCellBound_quadModel`,
`MatrixCellBound.add`, `MatrixCellBound.le_dotProduct_mulVec` (staged for PDEAtlas),
`Expansion.matrixCellBound_comp_tan` (`Compensation/RadialBounds.lean`),
`Bands.q_radialSecond_le`, `Bands.q_angularSecond_le`, `Bands.q_radialFirst_le`
(`ExactCert/Compensation/Derivatives.lean`), `le_sum_symmetricSixWeight_add_of_quadModel`
(`Compensation/ModelCell.lean`), `TrigPoly2.abs_eval_dβ_dβ_sub_le_of_cell_differences` and its
twin, `abs_dβ_four_le`, `abs_dθ_four_le`, `abs_dθ_dθ_dβ_dβ_le` (`Strain/Model.lean`),
`InnerRowFacts` (`Compensation/InnerChecks.lean`). `Strain/InnerNumbers.lean` proves
`BandNumbers` from checks on natural numbers (`bandNumbers_of_checks`), and
`Strain/InnerFinal.lean` applies `cell_lower` to the tests that the kernel has run.

## What stays open

Nothing here beyond the hypotheses. `Strain/InnerFinal.lean` discharges them with the tests
that the kernel has run, `Strain/InnerBands.lean` (the numbers of the 28 bands) and
`Strain/InnerLines.lean` (the places of the lines).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Exact.Compensation CAS.Numerics
  PDE.Analysis PDE.Analysis.TrigPoly2 PDE.Analysis.Approximation Set Finset Matrix

/-! ### Frobenius sums of six entries -/

/-- The square of the Frobenius norm of the symmetric matrix of six entries. -/
def sixSq (d : Fin 6 → ℝ) : ℝ :=
  d 0 ^ 2 + d 3 ^ 2 + d 5 ^ 2 + 2 * (d 1 ^ 2 + d 2 ^ 2 + d 4 ^ 2)

/-- The Frobenius sum is monotone in bounds of the absolute values of the entries. -/
theorem sixSq_le_of_abs_le {g d : Fin 6 → ℝ} (h : ∀ e, |g e| ≤ d e) : sixSq g ≤ sixSq d := by
  have hsq : ∀ e, g e ^ 2 ≤ d e ^ 2 := fun e ↦ by
    rw [← sq_abs (g e)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h e) 2
  unfold sixSq
  linarith [hsq 0, hsq 1, hsq 2, hsq 3, hsq 4, hsq 5]

/-- The Frobenius sum of six entries over a common number. -/
theorem sixSq_div (d : Fin 6 → ℝ) (c : ℝ) : sixSq (fun e ↦ d e / c) = sixSq d / c ^ 2 := by
  unfold sixSq
  simp only [div_pow]
  ring

/-! ### The numbers of a band -/

/-- The term of the fourth derivatives in the distance of `∂ββ G` from the curvature of the
model on a cell, times `h²`: `(5/24) h⁴ Γ₄ + h⁴ Γ₂₂ / 8` with the bounds `Γ₄` of `∂β⁴` and `Γ₂₂`
of `∂β² ∂θ²` of the entry `e` on the plane. -/
noncomputable def epsBeta (e : Fin 6) : ℝ :=
  5 / 24 * meshStep ^ 4 * (fourthBeta e / (1 - closureFourthBeta)) +
    meshStep ^ 4 / 8 * (mixed e / (1 - closureMixed))

/-- The term of the fourth derivatives in the distance of `∂θθ G` from the curvature of the
model on a cell, times `h²`: `(5/24) h⁴ Γ₄ + h⁴ Γ₂₂ / 8` with the bounds `Γ₄` of `∂θ⁴` and `Γ₂₂`
of `∂β² ∂θ²` of the entry `e` on the plane. -/
noncomputable def epsTheta (e : Fin 6) : ℝ :=
  5 / 24 * meshStep ^ 4 * (fourthTheta e / (1 - closureFourthTheta)) +
    meshStep ^ 4 / 8 * (mixed e / (1 - closureMixed))

/-- The bound of the second derivative in `β` of `Q` along `t = (11 π / 32) tan β` on the lines
up to `lastLine`: `F₂ (κ (1 + T²))² + F₁ κ (2 T + 2 T³)` with `κ = 11 π / 32`,
`T = lastLine / 5632`, `F₂ = F2n / 2²⁰⁸ + (53/1000) qG0 / 2²⁰⁸` and `F₁ = κ T qG0 / 2²⁰⁸`. -/
noncomputable def compLoss (F2n lastLine : ℕ) : ℝ :=
  ((F2n : ℝ) / 2 ^ 208 + 53 / 1000 * ((Bands.qG0 : ℝ) / 2 ^ 208)) *
      (11 * Real.pi / 32 * (1 + ((lastLine : ℝ) / 5632) ^ 2)) ^ 2 +
    11 * Real.pi / 32 * ((lastLine : ℝ) / 5632) * ((Bands.qG0 : ℝ) / 2 ^ 208) *
      (11 * Real.pi / 32 * (2 * ((lastLine : ℝ) / 5632) + 2 * ((lastLine : ℝ) / 5632) ^ 3))

/-- The bound of the second derivative in `θ` of `Q` on a range of its bands:
`E1n / 2²⁰⁸ + (53/1000) qG1 / 2²⁰⁸`. -/
noncomputable def compLossθ (E1n : ℕ) : ℝ :=
  (E1n : ℝ) / 2 ^ 208 + 53 / 1000 * ((Bands.qG1 : ℝ) / 2 ^ 208)

/-- **What the numbers of a band have to satisfy.** The band has one of the two setups of `Q`.
Its lines lie in the bands `lo, …, hi` of `Q`, where `qD0`, `qD1` are at most `F2n`, `E1n`.
The numbers `c₀`, `c₁` bound the Frobenius norms of the curvatures of the models times `h²`,
and `e₀`, `e₁` those of the distances of the second derivatives of `G` from the curvatures,
times `h²`. The last field says that the shift, the errors at a point, the loss on a rectangle
of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
structure BandNumbers (B : InnerBand) (lo hi F2n E1n : ℕ) (c₀ c₁ e₀ e₁ : ℝ) : Prop where
  /-- The setup of `Q`. -/
  setup : B.setup = Bands.q2049 ∧ B.cells = 2048 ∨ B.setup = Bands.q4097 ∧ B.cells = 4096
  /-- The range of bands of `Q` is not empty. -/
  lo_le : lo ≤ hi
  /-- The range lies in the `32` bands of `Q`. -/
  hi_lt : hi < 32
  /-- The lines of the band start in the band `lo` of `Q`. -/
  first : 256 * lo ≤ B.firstLine
  /-- The lines of the band end in the band `hi` of `Q`. -/
  last : B.lastLine ≤ 256 * (hi + 1)
  /-- The hints of the second derivatives of `Q` on the range. -/
  hints : ∀ b, lo ≤ b → b ≤ hi → Bands.qD0 b ≤ F2n ∧ Bands.qD1 b ≤ E1n
  /-- `c₀` is nonnegative. -/
  c₀_nonneg : 0 ≤ c₀
  /-- `c₁` is nonnegative. -/
  c₁_nonneg : 0 ≤ c₁
  /-- `e₀` is nonnegative. -/
  e₀_nonneg : 0 ≤ e₀
  /-- `e₁` is nonnegative. -/
  e₁_nonneg : 0 ≤ e₁
  /-- The curvatures across the rows, times `h²`. -/
  curvβ : sixSq (fun e ↦ (B.curvBeta e : ℝ) / (4 * (44 * 2 ^ 430))) ≤ c₀ ^ 2
  /-- The curvatures along the rows, times `h²`. -/
  curvθ : sixSq (fun e ↦ (B.curvTheta e : ℝ) / (4 * (44 * 2 ^ 430))) ≤ c₁ ^ 2
  /-- The second derivatives in `β` against the curvatures, times `h²`. -/
  devβ : sixSq (fun e ↦ (B.devBeta e : ℝ) / (4 * (44 * 2 ^ 430)) + 4 * (1 / (44 * 10 ^ 11)) +
    epsBeta e) ≤ e₀ ^ 2
  /-- The second derivatives in `θ` against the curvatures, times `h²`. -/
  devθ : sixSq (fun e ↦ (B.devTheta e : ℝ) / (4 * (44 * 2 ^ 430)) + 4 * (1 / (44 * 10 ^ 11)) +
    epsTheta e) ≤ e₁ ^ 2
  /-- The shift and the three losses against `η₁`. -/
  margin : (B.shift : ℝ) / (44 * 2 ^ 430) + 3 * pointError B.slope +
      ((c₀ + compLoss F2n B.lastLine * meshStep ^ 2) * ((B.width : ℝ) / 2 ^ 64) ^ 2 +
        (c₁ + compLossθ E1n * meshStep ^ 2) * ((1410 : ℝ) / B.cells) ^ 2) / 8 +
      (e₀ + e₁) / 8 ≤ eta1

/-! ### The lines and the angular nodes of a cell -/

/-- Increasing lines are monotone. -/
theorem line_le_of_mono {count : ℕ} {line : ℕ → ℕ}
    (hmono : ∀ q < count - 1, line q < line (q + 1)) {p q : ℕ} (hpq : p ≤ q)
    (hq : q ≤ count - 1) : line p ≤ line q := by
  induction q with
  | zero =>
    rw [Nat.le_zero.mp hpq]
  | succ q ih =>
    rcases Nat.lt_or_ge p (q + 1) with hlt | hge
    · exact (ih (by omega) (by omega)).trans (hmono q (by omega)).le
    · rw [Nat.le_antisymm hpq hge]

/-- The place of a line with the stored coordinate `ρ`: `(ρ - 16) / 2⁶⁴ ≤ arctan(I / 5632) / h`
and `arctan(I / 5632) / h ≤ (ρ + 16) / 2⁶⁴`. -/
theorem place_bounds {I ρ : ℕ}
    (hρ : |Real.arctan ((I : ℝ) / 5632) / meshStep - (ρ : ℝ) / 2 ^ 64| ≤ 16 / 2 ^ 64) :
    ((ρ : ℝ) - 16) / 2 ^ 64 * meshStep ≤ Real.arctan ((I : ℝ) / 5632) ∧
      Real.arctan ((I : ℝ) / 5632) ≤ ((ρ : ℝ) + 16) / 2 ^ 64 * meshStep := by
  have hst := meshStep_pos
  have a := abs_le.mp hρ
  have e : Real.arctan ((I : ℝ) / 5632) = Real.arctan ((I : ℝ) / 5632) / meshStep * meshStep := by
    field_simp
  constructor
  · rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith [a.1]) hst.le
  · rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith [a.2]) hst.le

/-- **The angular nodes around a point of a cell.** A point `θ ∈ [n h, (n + 1) h]`, for any
`n` and any mesh of `c > 0` angular cells, lies between two consecutive nodes `k π / (2 c)`,
`(k + 1) π / (2 c)` of that mesh, both among the nodes
`firstNode c 1410 n, …, lastNode c 1410 n` of the cell `n`. -/
theorem exists_node {c n : ℕ} (hc : 0 < c) {θ : ℝ}
    (hθ : θ ∈ Icc ((n : ℝ) * meshStep) (n * meshStep + meshStep)) :
    ∃ k, firstNode c 1410 n ≤ k ∧ k + 1 ≤ lastNode c 1410 n ∧
      (k : ℝ) * Real.pi / (2 * c) ≤ θ ∧ θ ≤ ((k + 1 : ℕ) : ℝ) * Real.pi / (2 * c) := by
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hc0 : (c : ℝ) ≠ 0 := hcR.ne'
  have h0 : firstNode c 1410 n * 1410 ≤ c * n := Nat.div_mul_le_self _ _
  have h1 : c * (n + 1) ≤ lastNode c 1410 n * 1410 := by
    unfold lastNode
    have := Nat.lt_div_mul_add (a := c * (n + 1) + (1410 - 1)) (b := 1410) (by norm_num)
    omega
  have hlt : firstNode c 1410 n < lastNode c 1410 n := by
    have : c * n < c * (n + 1) := (Nat.mul_lt_mul_left hc).mpr (Nat.lt_succ_self n)
    omega
  have hnode : ∀ k : ℕ, (k : ℝ) * Real.pi / (2 * c) = (k : ℝ) * 1410 / c * meshStep := fun k ↦ by
    unfold meshStep
    push_cast
    field_simp
  have hθ0 : ((firstNode c 1410 n + 0 : ℕ) : ℝ) * Real.pi / (2 * c) ≤ θ := by
    rw [Nat.add_zero, hnode]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ meshStep_pos.le) hθ.1
    rw [div_le_iff₀ hcR]
    have := (Nat.cast_le (α := ℝ)).mpr h0
    push_cast at this
    linarith
  have hθ1 : θ ≤ ((firstNode c 1410 n + (lastNode c 1410 n - firstNode c 1410 n) : ℕ) : ℝ) *
      Real.pi / (2 * c) := by
    rw [Nat.add_sub_cancel' hlt.le, hnode]
    refine le_trans hθ.2 ?_
    have h2 : (n : ℝ) + 1 ≤ (lastNode c 1410 n : ℝ) * 1410 / c := by
      rw [le_div_iff₀ hcR]
      have := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast at this
      linarith
    have := mul_le_mul_of_nonneg_right h2 meshStep_pos.le
    linarith
  obtain ⟨i, hi, ha, hb⟩ := exists_adjacent_bracket
    (fun i : ℕ ↦ ((firstNode c 1410 n + i : ℕ) : ℝ) * Real.pi / (2 * c))
    (N := lastNode c 1410 n - firstNode c 1410 n) (by omega) hθ0 hθ1
  exact ⟨firstNode c 1410 n + i, by omega, by omega, ha, hb⟩

/-! ### The model of a cell -/

/-- The quadratic model of the symmetric part `G` of the frame matrix of `∇Ū` on the cell
`(j, n)` of its mesh: the values of `G` at the four corners and the curvatures `modelBeta j n`,
`modelTheta j n`. -/
noncomputable def cellModel (j n : ℕ) (β θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  quadModel (symmetricMatrixFromSix fun e ↦ (entryTable e).eval (j * meshStep) (n * meshStep))
    (symmetricMatrixFromSix fun e ↦ (entryTable e).eval (j * meshStep + meshStep) (n * meshStep))
    (symmetricMatrixFromSix fun e ↦ (entryTable e).eval (j * meshStep) (n * meshStep + meshStep))
    (symmetricMatrixFromSix fun e ↦
      (entryTable e).eval (j * meshStep + meshStep) (n * meshStep + meshStep))
    (symmetricMatrixFromSix (modelBeta j n)) (symmetricMatrixFromSix (modelTheta j n))
    (j * meshStep) (j * meshStep + meshStep) (n * meshStep) (n * meshStep + meshStep) β θ

/-- A curvature of a model against a bound of its numerator: an integer of absolute value at
most `C`, over `4 · 44 · 2^430 h²`, is at most `C / (4 · 44 · 2^430) / h²` in absolute value. -/
theorem abs_curvature_le {Z : ℤ} {C : ℕ} (h : |Z| ≤ (C : ℤ)) :
    |(Z : ℝ) / (4 * (44 * 2 ^ 430) * meshStep ^ 2)| ≤
      (C : ℝ) / (4 * (44 * 2 ^ 430)) / meshStep ^ 2 := by
  have hst := meshStep_pos
  have h1 : |(Z : ℝ)| ≤ (C : ℝ) := by exact_mod_cast h
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (44 * 2 ^ 430) * meshStep ^ 2), div_div]
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- The curvature across the rows of the model of a cell against the bound of its tests. -/
theorem abs_modelBeta_le {j n : ℕ} (e : Fin 6) {Hβ Hθ Cβ Cθ L : ℕ}
    (hc : CellBounds Hβ Hθ Cβ Cθ L (rowRead 1410 (rowPack (prevRow j)) e)
      (rowRead 1410 (rowPack j) e) (rowRead 1410 (rowPack (j + 1)) e)
      (rowRead 1410 (rowPack (j + 2)) e) n) :
    |modelBeta j n e| ≤ (Cβ : ℝ) / (4 * (44 * 2 ^ 430)) / meshStep ^ 2 :=
  abs_curvature_le (Z := cellBeta j n e) hc.curvβ

/-- The curvature along the rows of the model of a cell against the bound of its tests. -/
theorem abs_modelTheta_le {j n : ℕ} (e : Fin 6) {Hβ Hθ Cβ Cθ L : ℕ}
    (hc : CellBounds Hβ Hθ Cβ Cθ L (rowRead 1410 (rowPack (prevRow j)) e)
      (rowRead 1410 (rowPack j) e) (rowRead 1410 (rowPack (j + 1)) e)
      (rowRead 1410 (rowPack (j + 2)) e) n) :
    |modelTheta j n e| ≤ (Cθ : ℝ) / (4 * (44 * 2 ^ 430)) / meshStep ^ 2 :=
  abs_curvature_le (Z := cellTheta j n e) hc.curvθ

/-- The two forms of the distance of a second derivative from the curvature of the model: the
bound of the second differences over `s²` plus the term of the fourth derivatives. -/
theorem dev_eq {D Γ M s : ℝ} (hs : s ≠ 0) :
    (D + 4 * (1 / (44 * 10 ^ 11))) / s ^ 2 + (5 / 24 * s ^ 2 * Γ + s ^ 2 / 8 * M) =
      (D + 4 * (1 / (44 * 10 ^ 11)) + (5 / 24 * s ^ 4 * Γ + s ^ 4 / 8 * M)) / s ^ 2 := by
  field_simp

/-! ### The model plus `Q` on a rectangle of the mesh of `Q` -/

/-- **The form of `model + Q` on a rectangle of the mesh of `Q`** (Section 7.4 for the sum).
Let the lines `I₀ < I₁` lie in the bands `lo, …, hi` of `Q`, where `qD0 ≤ F2n` and
`qD1 ≤ E1n`, and let `k + 1 ≤ cells`. If the form of `model + Q` is at least `m |w|²` at the
four points of the lines `I₀`, `I₁` and the angular nodes `k`, `k + 1`, then on the rectangle
between them it is at least `(m - L) |w|²` with `8 L` equal to
`(b₀ + compLoss) (arctan(I₁/5632) - arctan(I₀/5632))² + (b₁ + compLossθ) (π / (2 cells))²`,
where `b₀`, `b₁` bound the Frobenius norms of the curvatures of the model. -/
theorem le_form_model_add_of_rectangle {cells lo hi F2n E1n first last : ℕ} (hcells : 0 < cells)
    (hlo : lo ≤ hi) (hhi : hi < 32) (hfirst : 256 * lo ≤ first) (hlast : last ≤ 256 * (hi + 1))
    (hints : ∀ b, lo ≤ b → b ≤ hi → Bands.qD0 b ≤ F2n ∧ Bands.qD1 b ≤ E1n)
    {j n I₀ I₁ k : ℕ} (hI : I₀ < I₁) (hI₀ : first ≤ I₀) (hI₁ : I₁ ≤ last) (hk : k + 1 ≤ cells)
    {b₀ b₁ : ℝ} (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hmβ : sixSq (modelBeta j n) ≤ b₀ ^ 2)
    (hmθ : sixSq (modelTheta j n) ≤ b₁ ^ 2) {m : ℝ} (w : Fin 3 → ℝ)
    (hpt : ∀ I ∈ ({I₀, I₁} : Set ℕ), ∀ k' ∈ ({k, k + 1} : Set ℕ), m * ∑ i, w i ^ 2 ≤
      w ⬝ᵥ (cellModel j n (Real.arctan ((I : ℝ) / 5632)) ((k' : ℝ) * Real.pi / (2 * cells)) +
        compensation.normalizedMatrix
          (11 * Real.pi / 32 * Real.tan (Real.arctan ((I : ℝ) / 5632)))
          ((k' : ℝ) * Real.pi / (2 * cells))) *ᵥ w)
    {β θ : ℝ} (hβ : β ∈ Icc (Real.arctan ((I₀ : ℝ) / 5632)) (Real.arctan ((I₁ : ℝ) / 5632)))
    (hθ : θ ∈ Icc ((k : ℝ) * Real.pi / (2 * cells))
      (((k + 1 : ℕ) : ℝ) * Real.pi / (2 * cells))) :
    (m - ((b₀ + compLoss F2n last) *
          (Real.arctan ((I₁ : ℝ) / 5632) - Real.arctan ((I₀ : ℝ) / 5632)) ^ 2 +
        (b₁ + compLossθ E1n) * (Real.pi / (2 * cells)) ^ 2) / 8) * ∑ i, w i ^ 2 ≤
      w ⬝ᵥ (cellModel j n β θ +
        compensation.normalizedMatrix (11 * Real.pi / 32 * Real.tan β) θ) *ᵥ w := by
  have hc : (0 : ℝ) < cells := Nat.cast_pos.mpr hcells
  have hκ : (0 : ℝ) < 11 * Real.pi / 32 := by positivity
  have htan : ∀ I : ℕ, 11 * Real.pi / 32 * Real.tan (Real.arctan ((I : ℝ) / 5632)) =
      I * (Real.pi / 16384) := fun I ↦ by
    rw [Real.tan_arctan]
    ring
  have hab : Real.arctan ((I₀ : ℝ) / 5632) < Real.arctan ((I₁ : ℝ) / 5632) :=
    Real.arctan_strictMono (div_lt_div_of_pos_right (Nat.cast_lt.mpr hI) (by norm_num))
  have hcd : (k : ℝ) * Real.pi / (2 * cells) < ((k + 1 : ℕ) : ℝ) * Real.pi / (2 * cells) := by
    push_cast
    exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) (by positivity)
  -- the range of `t` on the rectangle
  have ht : ∀ t ∈ Icc (11 * Real.pi / 32 * Real.tan (Real.arctan ((I₀ : ℝ) / 5632)))
      (11 * Real.pi / 32 * Real.tan (Real.arctan ((I₁ : ℝ) / 5632))),
      t ∈ Icc ((lo : ℝ) * (Real.pi / 64)) (((hi : ℝ) + 1) * (Real.pi / 64)) ∧ 0 ≤ t ∧
        t ≤ 11 * Real.pi / 32 * ((last : ℝ) / 5632) := fun t ht ↦ by
    rw [htan, htan] at ht
    have h1 : ((256 * lo : ℕ) : ℝ) ≤ (I₀ : ℝ) := Nat.cast_le.mpr (hfirst.trans hI₀)
    have h2 : (I₁ : ℝ) ≤ ((256 * (hi + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (hI₁.trans hlast)
    have h3 : (I₁ : ℝ) ≤ (last : ℝ) := Nat.cast_le.mpr hI₁
    push_cast at h1 h2
    have hp : (0 : ℝ) ≤ Real.pi / 16384 := by positivity
    have a1 := mul_le_mul_of_nonneg_right h1 hp
    have a2 := mul_le_mul_of_nonneg_right h2 hp
    have a3 := mul_le_mul_of_nonneg_right h3 hp
    have a0 : (0 : ℝ) ≤ (I₀ : ℝ) * (Real.pi / 16384) := by positivity
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩
  -- the range of `θ` on the rectangle
  have hθr : ∀ θ' ∈ Icc ((k : ℝ) * Real.pi / (2 * cells))
      (((k + 1 : ℕ) : ℝ) * Real.pi / (2 * cells)), θ' ∈ Icc 0 (Real.pi / 2) := fun θ' hθ' ↦ by
    have h0 : (0 : ℝ) ≤ (k : ℝ) * Real.pi / (2 * cells) := by positivity
    have h1 : ((k + 1 : ℕ) : ℝ) * Real.pi / (2 * cells) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 : ((k + 1 : ℕ) : ℝ) ≤ cells := Nat.cast_le.mpr hk
      have := mul_le_mul_of_nonneg_right h2 Real.pi_pos.le
      linarith
    exact ⟨h0.trans hθ'.1, hθ'.2.trans h1⟩
  have hM := matrixCellBound_quadModel
    (symmetricMatrixFromSix fun e ↦ (entryTable e).eval (j * meshStep) (n * meshStep))
    (symmetricMatrixFromSix fun e ↦ (entryTable e).eval (j * meshStep + meshStep) (n * meshStep))
    (symmetricMatrixFromSix fun e ↦ (entryTable e).eval (j * meshStep) (n * meshStep + meshStep))
    (symmetricMatrixFromSix fun e ↦
      (entryTable e).eval (j * meshStep + meshStep) (n * meshStep + meshStep))
    (symmetricMatrixFromSix (modelBeta j n)) (symmetricMatrixFromSix (modelTheta j n))
    (j * meshStep) (j * meshStep + meshStep) (n * meshStep) (n * meshStep + meshStep) hb₀ hb₁
    (by rw [sum_sq_symmetricMatrixFromSix]; exact hmβ)
    (by rw [sum_sq_symmetricMatrixFromSix]; exact hmθ)
    (Real.arctan ((I₀ : ℝ) / 5632)) (Real.arctan ((I₁ : ℝ) / 5632))
    ((k : ℝ) * Real.pi / (2 * cells)) (((k + 1 : ℕ) : ℝ) * Real.pi / (2 * cells))
  obtain ⟨Qs, Qss, Qθ, Qθθ, hQ⟩ := compensation.matrixCellBound_comp_tan (fun _ ↦ rfl)
    (κ := 11 * Real.pi / 32) (T := (last : ℝ) / 5632) (a := Real.arctan ((I₀ : ℝ) / 5632))
    (b := Real.arctan ((I₁ : ℝ) / 5632)) (c := (k : ℝ) * Real.pi / (2 * cells))
    (d := ((k + 1 : ℕ) : ℝ) * Real.pi / (2 * cells))
    (F₂ := (F2n : ℝ) / 2 ^ 208 + 53 / 1000 * ((Bands.qG0 : ℝ) / 2 ^ 208))
    (F₁ := 11 * Real.pi / 32 * ((last : ℝ) / 5632) * ((Bands.qG0 : ℝ) / 2 ^ 208))
    (E₁ := compLossθ E1n) hκ (Real.arctan_nonneg.mpr (by positivity)) hab
    (Real.arctan_lt_pi_div_two _)
    (by
      rw [Real.tan_arctan]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hI₁) (by norm_num))
    (fun t ht' θ' hθ' ↦ Bands.q_radialSecond_le hlo hhi (fun b h1 h2 ↦ (hints b h1 h2).1)
      (ht t ht').1 (hθr θ' hθ'))
    (fun t ht' θ' _ ↦ (Bands.q_radialFirst_le (ht t ht').2.1 θ').trans
      (pow_le_pow_left₀ (mul_nonneg (ht t ht').2.1 (by positivity))
        (mul_le_mul_of_nonneg_right (ht t ht').2.2 (by positivity)) 2))
    (fun t ht' θ' hθ' ↦ Bands.q_angularSecond_le hlo hhi (fun b h1 h2 ↦ (hints b h1 h2).2)
      (ht t ht').1 (hθr θ' hθ'))
    (by positivity) (by positivity) (by unfold compLossθ; positivity)
  have key := (hM.add hQ).le_dotProduct_mulVec hab hcd w (m := m)
    (by
      rw [← CAS.Analysis.Matrix.sum_sq_eq_dotProduct]
      exact hpt I₀ (Set.mem_insert _ _) k (Set.mem_insert _ _))
    (by
      rw [← CAS.Analysis.Matrix.sum_sq_eq_dotProduct]
      exact hpt I₀ (Set.mem_insert _ _) (k + 1) (Set.mem_insert_of_mem _ rfl))
    (by
      rw [← CAS.Analysis.Matrix.sum_sq_eq_dotProduct]
      exact hpt I₁ (Set.mem_insert_of_mem _ rfl) k (Set.mem_insert _ _))
    (by
      rw [← CAS.Analysis.Matrix.sum_sq_eq_dotProduct]
      exact hpt I₁ (Set.mem_insert_of_mem _ rfl) (k + 1) (Set.mem_insert_of_mem _ rfl))
    hβ hθ
  have hdc : ((k + 1 : ℕ) : ℝ) * Real.pi / (2 * cells) - (k : ℝ) * Real.pi / (2 * cells) =
      Real.pi / (2 * cells) := by
    push_cast
    ring
  rw [hdc, ← CAS.Analysis.Matrix.sum_sq_eq_dotProduct] at key
  exact key


/-! ### The bound on a row of cells -/

/-- **The lines of a row around a point.** In a row with the facts of its tests, whose lines
are where their stored coordinates say (within `16 / 2⁶⁴` cells), every `β ∈ [j h, (j + 1) h]`
lies between two consecutive lines of the row, and they are at most `width / 2⁶⁴` cells
apart. -/
theorem exists_lines {B : InnerBand} {P j count n₀ cnt A J C D : ℕ} {line hint : ℕ → ℕ}
    (facts : InnerRowFacts B P 64 j count line hint n₀ cnt A J C D)
    (hlines : ∀ q < count,
      |Real.arctan ((line q : ℝ) / 5632) / meshStep - (hint q : ℝ) / 2 ^ 64| ≤ 16 / 2 ^ 64)
    {β : ℝ} (hβ : β ∈ Icc ((j : ℝ) * meshStep) (j * meshStep + meshStep)) :
    ∃ q < count - 1, Real.arctan ((line q : ℝ) / 5632) ≤ β ∧
      β ≤ Real.arctan ((line (q + 1) : ℝ) / 5632) ∧
      Real.arctan ((line (q + 1) : ℝ) / 5632) - Real.arctan ((line q : ℝ) / 5632) ≤
        (B.width : ℝ) / 2 ^ 64 * meshStep := by
  have hst := meshStep_pos
  have hcount : 0 < count - 1 := by
    by_contra hc
    have h0 : count - 1 = 0 := by omega
    have hf := facts.final
    rw [h0] at hf
    rcases facts.first with h1 | ⟨_, _, h1⟩
    · have : j * 2 ^ 64 ≤ (j + 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (Nat.le_succ j)
      omega
    · omega
  have hq0 : 0 < count := by omega
  have hξ0 : Real.arctan ((line 0 : ℝ) / 5632) ≤ β := by
    rcases facts.first with h1 | ⟨h1, h2, _⟩
    · have hp := (place_bounds (hlines 0 hq0)).2
      have h1' : ((hint 0 : ℝ) + 16) / 2 ^ 64 ≤ j := by
        rw [div_le_iff₀ (by positivity)]
        exact_mod_cast h1
      exact (hp.trans (mul_le_mul_of_nonneg_right h1' hst.le)).trans hβ.1
    · rw [h2, Nat.cast_zero, zero_div, Real.arctan_zero]
      have := hβ.1
      rw [h1, Nat.cast_zero, zero_mul] at this
      exact this
  have hξN : β ≤ Real.arctan ((line (count - 1) : ℝ) / 5632) := by
    have hp := (place_bounds (hlines (count - 1) (by omega))).1
    have h1 : (j : ℝ) + 1 ≤ ((hint (count - 1) : ℝ) - 16) / 2 ^ 64 := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : (((j + 1) * 2 ^ 64 + 16 : ℕ) : ℝ) ≤ (hint (count - 1) : ℝ) :=
        Nat.cast_le.mpr facts.final
      push_cast at h2
      linarith
    have h3 := mul_le_mul_of_nonneg_right h1 hst.le
    linarith [hβ.2]
  obtain ⟨q, hq, hβ₀, hβ₁⟩ := exists_adjacent_bracket
    (fun q : ℕ ↦ Real.arctan ((line q : ℝ) / 5632)) hcount hξ0 hξN
  refine ⟨q, hq, hβ₀, hβ₁, ?_⟩
  have p0 := (place_bounds (hlines q (by omega))).1
  have p1 := (place_bounds (hlines (q + 1) (by omega))).2
  have hg' : (hint (q + 1) : ℝ) - hint q + 32 ≤ B.width := by
    have h1 : (hint (q + 1) : ℝ) ≤ ((hint (q + 1) - hint q : ℕ) : ℝ) + hint q := by
      exact_mod_cast le_tsub_add
    have h2 : ((hint (q + 1) - hint q + 32 : ℕ) : ℝ) ≤ (B.width : ℝ) :=
      Nat.cast_le.mpr (facts.gap q hq)
    push_cast at h2
    linarith
  have h3 : ((hint (q + 1) : ℝ) + 16) / 2 ^ 64 * meshStep -
      ((hint q : ℝ) - 16) / 2 ^ 64 * meshStep ≤ (B.width : ℝ) / 2 ^ 64 * meshStep := by
    rw [← sub_mul, ← sub_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) hst.le
  linarith

/-- **The form of `model + Q` on a cell of a row, from its tests.** Under the hypotheses of
`cell_lower` on the row `j < 869`, without the tests `fourthTest`, for a point of the cell
`(j, n)`, `n < 1410`, the form of `model + Q` is at least
`-(shift / (44 · 2^430) + 3 pointError + L) |w|²`, with `L` the loss on a rectangle of the mesh
of `Q` in the numbers of the band. -/
theorem le_form_model_add_of_row (h : ∀ j ≤ 1410, rowTest j = true) {B : InnerBand}
    {lo hi F2n E1n : ℕ} {c₀ c₁ e₀ e₁ : ℝ} (hN : BandNumbers B lo hi F2n E1n c₀ c₁ e₀ e₁)
    {j count : ℕ} {line hint : ℕ → ℕ} (hj : j < 869)
    (facts : InnerRowFacts B 1410 64 j count line hint 0 1410 (rowPack (prevRow j)) (rowPack j)
      (rowPack (j + 1)) (rowPack (j + 2)))
    (hlines : ∀ q < count,
      |Real.arctan ((line q : ℝ) / 5632) / meshStep - (hint q : ℝ) / 2 ^ 64| ≤ 16 / 2 ^ 64)
    {n : ℕ} (hn : n < 1410) {β θ : ℝ}
    (hβ : β ∈ Icc ((j : ℝ) * meshStep) (j * meshStep + meshStep))
    (hθ : θ ∈ Icc ((n : ℝ) * meshStep) (n * meshStep + meshStep)) (w : Fin 3 → ℝ) :
    (-((B.shift : ℝ) / (44 * 2 ^ 430) + 3 * pointError B.slope) -
        ((c₀ + compLoss F2n B.lastLine * meshStep ^ 2) * ((B.width : ℝ) / 2 ^ 64) ^ 2 +
          (c₁ + compLossθ E1n * meshStep ^ 2) * ((1410 : ℝ) / B.cells) ^ 2) / 8) *
        ∑ i, w i ^ 2 ≤
      w ⬝ᵥ (cellModel j n β θ +
        compensation.normalizedMatrix (11 * Real.pi / 32 * Real.tan β) θ) *ᵥ w := by
  have hst := meshStep_pos
  have hst2 : 0 < meshStep ^ 2 := pow_pos hst 2
  have hB := hN.setup
  have hcells : 0 < B.cells := by
    rcases hB with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hcell : ∀ e : Fin 6, CellBounds (B.devBeta e) (B.devTheta e) (B.curvBeta e)
      (B.curvTheta e) B.slope (rowRead 1410 (rowPack (prevRow j)) e)
      (rowRead 1410 (rowPack j) e) (rowRead 1410 (rowPack (j + 1)) e)
      (rowRead 1410 (rowPack (j + 2)) e) n :=
    fun e ↦ facts.cell n (Nat.zero_le n) (by omega) e e.isLt
  obtain ⟨q, hq, hβ₀, hβ₁, hwβ⟩ := exists_lines facts hlines hβ
  have hq0 : 0 < count := by omega
  obtain ⟨k, hk₀, hk₁, hθ₀, hθ₁⟩ := exists_node hcells (n := n) hθ
  have hlast : lastNode B.cells 1410 n ≤ B.cells := by
    unfold lastNode
    have h1 : B.cells * (n + 1) ≤ B.cells * 1410 := Nat.mul_le_mul_left _ (by omega)
    omega
  -- the form of `model + Q` at the tested points
  have corner : ∀ q' < count, ∀ k', firstNode B.cells 1410 n ≤ k' →
      k' ≤ lastNode B.cells 1410 n →
      -((B.shift : ℝ) / (44 * 2 ^ 430) + 3 * pointError B.slope) * ∑ i, w i ^ 2 ≤
        w ⬝ᵥ (cellModel j n (Real.arctan ((line q' : ℝ) / 5632))
            ((k' : ℝ) * Real.pi / (2 * B.cells)) +
          compensation.normalizedMatrix
            (11 * Real.pi / 32 * Real.tan (Real.arctan ((line q' : ℝ) / 5632)))
            ((k' : ℝ) * Real.pi / (2 * B.cells))) *ᵥ w := fun q' hq' k' hk0 hk1 ↦
    le_form_model_add_of_point h hB hj hn (hlines q' hq')
      (facts.coord (by norm_num) q' hq').1 (facts.coord (by norm_num) q' hq').2
      (hk1.trans hlast) (facts.node hq0 n (Nat.zero_le n) (by omega) k' hk0 hk1).1
      (facts.node hq0 n (Nat.zero_le n) (by omega) k' hk0 hk1).2 hcell w
      (facts.point n (Nat.zero_le n) (by omega) q' hq' k' hk0 hk1 w)
  -- the curvatures of the model
  have hb₀ : (0 : ℝ) ≤ c₀ / meshStep ^ 2 := div_nonneg hN.c₀_nonneg hst2.le
  have hb₁ : (0 : ℝ) ≤ c₁ / meshStep ^ 2 := div_nonneg hN.c₁_nonneg hst2.le
  have hmβ : sixSq (modelBeta j n) ≤ (c₀ / meshStep ^ 2) ^ 2 := by
    refine (sixSq_le_of_abs_le fun e ↦ abs_modelBeta_le e (hcell e)).trans ?_
    rw [sixSq_div, div_pow]
    exact div_le_div_of_nonneg_right hN.curvβ (by positivity)
  have hmθ : sixSq (modelTheta j n) ≤ (c₁ / meshStep ^ 2) ^ 2 := by
    refine (sixSq_le_of_abs_le fun e ↦ abs_modelTheta_le e (hcell e)).trans ?_
    rw [sixSq_div, div_pow]
    exact div_le_div_of_nonneg_right hN.curvθ (by positivity)
  -- the rectangle of the mesh of `Q`
  have hrect := le_form_model_add_of_rectangle hcells hN.lo_le hN.hi_lt hN.first hN.last
    hN.hints (facts.mono q hq)
    (facts.lower.trans (line_le_of_mono facts.mono (Nat.zero_le q) (by omega)))
    ((line_le_of_mono facts.mono (p := q + 1) (q := count - 1) (by omega) le_rfl).trans
      facts.upper)
    (by omega : k + 1 ≤ B.cells) hb₀ hb₁ hmβ hmθ w
    (m := -((B.shift : ℝ) / (44 * 2 ^ 430) + 3 * pointError B.slope))
    (by
      intro I hI k' hk'
      rcases hI with hI | hI <;> rcases hk' with hk' | hk'
      · rw [hI, hk']
        exact corner q (by omega) k hk₀ (by omega)
      · rw [hI, hk']
        exact corner q (by omega) (k + 1) (by omega) hk₁
      · rw [hI, hk']
        exact corner (q + 1) (by omega) k hk₀ (by omega)
      · rw [hI, hk']
        exact corner (q + 1) (by omega) (k + 1) (by omega) hk₁)
    (β := β) (θ := θ) ⟨hβ₀, hβ₁⟩ ⟨hθ₀, hθ₁⟩
  -- the loss on the rectangle against the numbers of the band
  have hCL : 0 ≤ compLoss F2n B.lastLine := by
    unfold compLoss
    positivity
  have hΔ0 : 0 ≤ Real.arctan ((line (q + 1) : ℝ) / 5632) -
      Real.arctan ((line q : ℝ) / 5632) := by linarith
  have h1 : (c₀ / meshStep ^ 2 + compLoss F2n B.lastLine) *
      (Real.arctan ((line (q + 1) : ℝ) / 5632) - Real.arctan ((line q : ℝ) / 5632)) ^ 2 ≤
      (c₀ + compLoss F2n B.lastLine * meshStep ^ 2) * ((B.width : ℝ) / 2 ^ 64) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔ0 hwβ 2)
      (add_nonneg hb₀ hCL)).trans (le_of_eq ?_)
    field_simp
  have h2 : (c₁ / meshStep ^ 2 + compLossθ E1n) * (Real.pi / (2 * B.cells)) ^ 2 =
      (c₁ + compLossθ E1n * meshStep ^ 2) * ((1410 : ℝ) / B.cells) ^ 2 := by
    have hπ : Real.pi = 2 * 1410 * meshStep := by
      rw [mul_assoc, meshStep_mul]
      ring
    have hcR : (B.cells : ℝ) ≠ 0 := (Nat.cast_pos.mpr hcells).ne'
    rw [hπ]
    field_simp
  have hS : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hS) hrect
  rw [h2]
  generalize (B.shift : ℝ) / (44 * 2 ^ 430) = sh
  linarith

/-- **The form of `G + Q` from the form of `model + Q` on a cell.** If the tests `rowTest`,
`fourthTest` of all rows pass, the cell `(j, n)` has the bounds of its tests, and `e₀`, `e₁`
bound the Frobenius norms of the distances of the second derivatives from the curvatures
(times `h²`), then a bound `m |w|² ≤ wᵀ (model + Q) w` at a point of the cell, for any matrix
`Q`, gives `(m - (e₀ + e₁) / 8) |w|² ≤ wᵀ (G + Q) w` there. -/
theorem le_form_add_of_cellModel (h : ∀ j ≤ 1410, rowTest j = true)
    (h4 : ∀ j ≤ 1410, fourthTest j = true) {B : InnerBand} {e₀ e₁ : ℝ} (he₀ : 0 ≤ e₀)
    (he₁ : 0 ≤ e₁)
    (hdβ : sixSq (fun e ↦ (B.devBeta e : ℝ) / (4 * (44 * 2 ^ 430)) + 4 * (1 / (44 * 10 ^ 11)) +
      epsBeta e) ≤ e₀ ^ 2)
    (hdθ : sixSq (fun e ↦ (B.devTheta e : ℝ) / (4 * (44 * 2 ^ 430)) +
      4 * (1 / (44 * 10 ^ 11)) + epsTheta e) ≤ e₁ ^ 2)
    {j n : ℕ} (hj : j < 869) (hn : n < 1410)
    (hcell : ∀ e : Fin 6, CellBounds (B.devBeta e) (B.devTheta e) (B.curvBeta e)
      (B.curvTheta e) B.slope (rowRead 1410 (rowPack (prevRow j)) e)
      (rowRead 1410 (rowPack j) e) (rowRead 1410 (rowPack (j + 1)) e)
      (rowRead 1410 (rowPack (j + 2)) e) n)
    {β θ : ℝ} (hβ : β ∈ Icc ((j : ℝ) * meshStep) (j * meshStep + meshStep))
    (hθ : θ ∈ Icc ((n : ℝ) * meshStep) (n * meshStep + meshStep)) (w : Fin 3 → ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) {m : ℝ}
    (hm : m * ∑ i, w i ^ 2 ≤ w ⬝ᵥ (cellModel j n β θ + Q) *ᵥ w) :
    (m - (e₀ + e₁) / 8) * ∑ i, w i ^ 2 ≤
      ∑ e, symmetricSixWeight w e * (entryTable e).eval β θ + w ⬝ᵥ Q *ᵥ w := by
  have hst := meshStep_pos
  have hst2 : 0 < meshStep ^ 2 := pow_pos hst 2
  have hE₀' : sixSq (fun e : Fin 6 ↦
      ((B.devBeta e : ℝ) / (4 * (44 * 2 ^ 430)) + 4 * (1 / (44 * 10 ^ 11))) / meshStep ^ 2 +
        (5 / 24 * meshStep ^ 2 * (fourthBeta e / (1 - closureFourthBeta)) +
          meshStep ^ 2 / 8 * (mixed e / (1 - closureMixed)))) ≤ (e₀ / meshStep ^ 2) ^ 2 := by
    have e1 : (fun e : Fin 6 ↦
        ((B.devBeta e : ℝ) / (4 * (44 * 2 ^ 430)) + 4 * (1 / (44 * 10 ^ 11))) / meshStep ^ 2 +
          (5 / 24 * meshStep ^ 2 * (fourthBeta e / (1 - closureFourthBeta)) +
            meshStep ^ 2 / 8 * (mixed e / (1 - closureMixed)))) = fun e : Fin 6 ↦
        ((B.devBeta e : ℝ) / (4 * (44 * 2 ^ 430)) + 4 * (1 / (44 * 10 ^ 11)) + epsBeta e) /
          meshStep ^ 2 := funext fun e ↦ dev_eq hst.ne'
    rw [e1, sixSq_div, div_pow]
    exact div_le_div_of_nonneg_right hdβ (by positivity)
  have hE₁' : sixSq (fun e : Fin 6 ↦
      ((B.devTheta e : ℝ) / (4 * (44 * 2 ^ 430)) + 4 * (1 / (44 * 10 ^ 11))) / meshStep ^ 2 +
        (5 / 24 * meshStep ^ 2 * (fourthTheta e / (1 - closureFourthTheta)) +
          meshStep ^ 2 / 8 * (mixed e / (1 - closureMixed)))) ≤ (e₁ / meshStep ^ 2) ^ 2 := by
    have e1 : (fun e : Fin 6 ↦
        ((B.devTheta e : ℝ) / (4 * (44 * 2 ^ 430)) + 4 * (1 / (44 * 10 ^ 11))) / meshStep ^ 2 +
          (5 / 24 * meshStep ^ 2 * (fourthTheta e / (1 - closureFourthTheta)) +
            meshStep ^ 2 / 8 * (mixed e / (1 - closureMixed)))) = fun e : Fin 6 ↦
        ((B.devTheta e : ℝ) / (4 * (44 * 2 ^ 430)) + 4 * (1 / (44 * 10 ^ 11)) + epsTheta e) /
          meshStep ^ 2 := funext fun e ↦ dev_eq hst.ne'
    rw [e1, sixSq_div, div_pow]
    exact div_le_div_of_nonneg_right hdθ (by positivity)
  have hmodel := le_sum_symmetricSixWeight_add_of_quadModel entryTable (a := (j : ℝ) * meshStep)
    (c := (n : ℝ) * meshStep) (h₀ := meshStep) (h₁ := meshStep) (D₀ := 23200) (D₁ := 7700)
    (E₀ := e₀ / meshStep ^ 2) (E₁ := e₁ / meshStep ^ 2) hst hst (by norm_num) (by norm_num)
    (div_nonneg he₀ hst2.le) (div_nonneg he₁ hst2.le) (d₀ := dBeta) (d₁ := dTheta)
    (b₀ := modelBeta j n) (b₁ := modelTheta j n)
    (fun e x y ↦ (abs_dβ_dβ_le h e x y).trans (secondBeta_div_le e))
    (fun e x y ↦ (abs_dθ_dθ_le h e x y).trans (secondTheta_div_le e))
    (by norm_num [dBeta]) (by norm_num [dTheta])
    (fun e x hx y hy ↦ abs_eval_dβ_dβ_sub_le_of_cell_differences (entryTable e) hst
      (abs_dβ_four_le h h4 e) (abs_dθ_dθ_dβ_dβ_le h h4 e)
      (abs_centralDiff_beta_corner h hj hn e (hcell e)) hx hy)
    (fun e x hx y hy ↦ abs_eval_dθ_dθ_sub_le_of_cell_differences (entryTable e) hst
      (abs_dθ_four_le h h4 e) (abs_dθ_dθ_dβ_dβ_le h h4 e)
      (abs_centralDiff_theta_corner h hj hn e (hcell e)) hx hy)
    hE₀' hE₁' w hβ hθ Q hm
  have e0 : e₀ / meshStep ^ 2 * meshStep ^ 2 = e₀ := div_mul_cancel₀ _ hst2.ne'
  have e1 : e₁ / meshStep ^ 2 * meshStep ^ 2 = e₁ := div_mul_cancel₀ _ hst2.ne'
  rw [e0, e1] at hmodel
  exact hmodel

/-- **The bound (4.71) on a row of cells from its tests.** Let `j < 869`. If the tests
`rowTest`, `fourthTest` of all rows pass, the row `j` has the facts `InnerRowFacts` of its
tests with the band `B`, the lines of the row are where their stored coordinates say (within
`16 / 2⁶⁴` cells), and the numbers of the band satisfy `BandNumbers`, then for
`β ∈ [j h, (j + 1) h]`, `θ ∈ [0, π/2]` and every `w` the form of `G + Q`, with `Q` at
`t = (11 π / 32) tan β`, is at least `-η₁ |w|²`. -/
theorem cell_lower (h : ∀ j ≤ 1410, rowTest j = true) (h4 : ∀ j ≤ 1410, fourthTest j = true)
    {B : InnerBand} {lo hi F2n E1n : ℕ} {c₀ c₁ e₀ e₁ : ℝ}
    (hN : BandNumbers B lo hi F2n E1n c₀ c₁ e₀ e₁) {j count : ℕ} {line hint : ℕ → ℕ}
    (hj : j < 869)
    (facts : InnerRowFacts B 1410 64 j count line hint 0 1410 (rowPack (prevRow j)) (rowPack j)
      (rowPack (j + 1)) (rowPack (j + 2)))
    (hlines : ∀ q < count,
      |Real.arctan ((line q : ℝ) / 5632) / meshStep - (hint q : ℝ) / 2 ^ 64| ≤ 16 / 2 ^ 64)
    {β θ : ℝ} (hβ : β ∈ Icc ((j : ℝ) * meshStep) (j * meshStep + meshStep))
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) (w : Fin 3 → ℝ) :
    -eta1 * ∑ i, w i ^ 2 ≤ ∑ e, symmetricSixWeight w e * (entryTable e).eval β θ +
      w ⬝ᵥ compensation.normalizedMatrix (11 * Real.pi / 32 * Real.tan β) θ *ᵥ w := by
  have hst := meshStep_pos
  -- the cell of `θ`
  obtain ⟨n, hn, hθn⟩ := exists_uniform_cell (x₀ := 0) (h := meshStep) (N := 1410)
    (by norm_num) hst (x := θ) ⟨hθ.1, by
      rw [zero_add, show ((1410 : ℕ) : ℝ) * meshStep = Real.pi / 2 from by
        push_cast
        exact meshStep_mul]
      exact hθ.2⟩
  have hθn' : θ ∈ Icc ((n : ℝ) * meshStep) (n * meshStep + meshStep) :=
    ⟨by linarith [hθn.1], by linarith [hθn.2]⟩
  have hrow := le_form_model_add_of_row h hN hj facts hlines hn hβ hθn' w
  have key := le_form_add_of_cellModel h h4 hN.e₀_nonneg hN.e₁_nonneg hN.devβ hN.devθ hj hn
    (fun e ↦ facts.cell n (Nat.zero_le n) (by omega) e e.isLt) hβ hθn' w _ hrow
  have hS : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hS) key
  have hmar := hN.margin
  generalize (B.shift : ℝ) / (44 * 2 ^ 430) = sh at hmar ⊢
  linarith

end NavierStokes.Nonuniqueness.Exact.November.Strain
