/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Approximation.FiniteDifferenceMeanValue
public import Upstream.PDEAtlas.Analysis.Approximation.FrequencyClosure
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.Reflection
import FloatLib.Tactic.Interval

/-!
# Section 7.3 of Hou, Wang and Yang: certified `L∞` bounds on trigonometric polynomials

T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, Section 7.3, p. 67.

## Motivation

The proof needs the supremum of trigonometric polynomials of two variables and of their
derivatives. How does a finite table of values on a grid bound a function everywhere?

## The idea

On a cell of the grid, linear interpolation bounds `|f|` by the largest of the four vertex
values plus `(h_β² ‖f_ββ‖ + h_θ² ‖f_θθ‖) / 8`. This is (7.1). For a trigonometric polynomial of
highest wavenumber `M`, Bernstein's inequality gives `‖f''‖∞ ≤ M² ‖f‖∞`. Taking the supremum
over the cells and moving the two terms with `‖f‖∞` to the left gives (7.2):
`‖f‖∞ ≤ max |f_{i,j}| / (1 - ((M_β h_β)² + (M_θ h_θ)²) / 8)`.

Bernstein's inequality is about the supremum over a full period. The grid may cover a smaller
domain if that domain has the same absolute supremum, which the reflection symmetries of the
polynomial give.

For a derivative such as `f_θ` the paper evaluates difference quotients. Each is the value of
`f_θ` at an unknown point of its cell, and neighbouring points are less than `2 h_θ` apart,
so the interpolation argument applies with `2 h_θ` in place of `h_θ`.

## Main results

Each statement is for one function or one grid, as the paper states it, and holds for all
functions that satisfy its hypotheses.

* `abs_le_max_corner_add` (all cells): the cell estimate (7.1).
* `bernstein_second` (all trigonometric sums with frequencies at most `M`):
  `|f''| ≤ M² C` when `|f| ≤ C`.
* `abs_le_of_grid` (all uniform grids on a rectangle that carries every absolute value): the bound
  (7.2). `abs_le_of_grid_quarter` is the case of the quarter period `[0, π / 2]²` with reflection
  symmetries.
* `exists_fθ_eq_difference_quotient` (all cells), `abs_sub_lt_two_mul_of_mem_consecutive`: the
  display for `f_θ` and the distance `2 h_θ` of consecutive points.
  `abs_fθ_le_of_first_differences` is the bound of `f_θ` on a grid line that the printed
  argument gives.
* `GridCondition`, `gridCondition_of_abs_le`, `div_one_sub_le_of_abs_le` (all grids): the
  condition `((M_β h_β)² + (M_θ h_θ)²) / 8 < 1` and the amplification factor.
  `gridCondition_profile` (one example) is the grid of the profile residual in the code.

## Relations

The proofs are in the staged PDEAtlas modules. `abs_le_max_corner_add` is
`PDE.Analysis.Approximation.abs_le_of_abs_corner_le`. `bernstein_second` is
`PDE.Analysis.abs_deriv_deriv_le_of_mem_trigSums`, the case `k = 2` of Bernstein's inequality
`PDE.Analysis.norm_iteratedDeriv_le_of_mem_trigSums`. `abs_le_of_grid` is
`PDE.Analysis.Approximation.abs_le_of_grid_of_mem_trigSums`, and the reduction to the quarter
period is `PDE.Analysis.exists_quadrant_abs_eq`. The display for `f_θ` is the mean value
theorem, and `abs_fθ_le_of_first_differences` is
`PDE.Analysis.Approximation.abs_deriv_le_of_first_differences`.

The sentence "We can use Bernstein's inequality to get a crude estimate of the 12th-order
derivatives before applying (7.1) to get, recursively, a tighter estimate of 10th-order and
8th-order derivatives" has no statement of its own here. Its content is
`PDE.Analysis.Approximation.abs_le_of_padded_grid`, with the two seed bounds from
`PDE.Analysis.norm_iteratedDeriv_le_of_mem_trigSums`.

## Readings of p. 67

1. **The printed frequencies are not the ones the computation uses.** The paper prints "we take
   `M_β = 1400` and `M_θ = 700` for `U`, and `M_β = 600` and `M_θ = 300` for all other
   quantities". The stored coefficient arrays have `700 × 350` modes for the profile (`701`
   rows for the second velocity component) and `300 × 150` for the other fields (`301` rows).
   By the authors' note `docs/technical_notes/symmetry_and_domains.md` (lines 250 to 252) the
   raw velocities already reach the wavenumbers `2 M + 2 = 1402` and `602` in `β`. The
   quantities that are bounded are residuals, gradients and products, with larger wavenumbers.
   Bernstein's inequality with the printed values would be false for them. The code (commit
   `1e20aa4`) sets the following ceilings, where `M0_UP, M1_UP = 700, 350` and the other counts
   are `300, 150`. Cell numbers count the cells of the notebook from zero.
   * `(2810, 1410) = (4 M0_UP + 10, 4 M1_UP + 10)`: `freq_lst` in
     `selfsimilar_profile_verification.ipynb`, cell 5, for the profile residual (cell 5) and
     for the symmetric gradient of the profile (cell 10).
   * `(610, 310) = (2 M0 + 10, 2 M1 + 10)`: `freq_lst` in `eigenpair_error_analysis.ipynb`,
     cell 5, `freq_phi` in `selfsimilar_linear_operator_finite_rank.ipynb`, cell 3, and in
     `eigen_linear_operator_finite_rank.ipynb`, cell 3, `freq_w` and `freq_v` in
     `verify_auxiliary_field_bound.ipynb`, cell 3.
   * `(2010, 1010) = (2 (M0_UP + M0) + 10, 2 (M1_UP + M1) + 10)`: `err_freq_lst` in
     `eigenpair_error_analysis.ipynb`, cell 5, and `freq_mixed` in
     `selfsimilar_linear_operator_finite_rank.ipynb`, cell 3, and in
     `eigen_linear_operator_finite_rank.ipynb`, cell 3, whose saved output prints `2010` and
     `1010`.
   * `(1210, 610) = (2 (M0 + M0_v) + 10, 2 (M1 + M1_v) + 10)`: `freq_forcing` in
     `selfsimilar_linear_operator_finite_rank.ipynb`, cell 3. `freq_pair = (4 M0 + 10,
     4 M1 + 10)` in the same cell has the same value.
   * `(2020, 1020)` and `(2040, 1040)`: `freq_mixed` and `freq_Z` in
     `verify_auxiliary_field_bound.ipynb`, cell 3.
   * `(300 π, 300)` in the variables `s` and `θ` for the matrix `Q`: `Q_freq_lst` in
     `selfsimilar_profile_verification.ipynb`, cell 8. The first value is not an integer,
     which is why Bernstein's inequality is stated for real frequencies.
   The statements below take `M_β` and `M_θ` as parameters. That each assembled quantity is a
   trigonometric sum below its ceiling is a separate statement for each quantity.
2. **The refinement of the code is not the printed one.** The paper bounds `f_θ` through mean
   value points less than `2 h_θ` apart, with the allowance `(2 h)² / 8` at order one and
   `((m + 1) h)² / 8` at order `m`. The code compares the centred difference with the
   derivative at the centre of its stencil, with the allowance `((m + 3) / 24) h²`
   (`docs/technical_notes/matrix_func.md`, lines 288 to 412, `estimate_Wk∞_norm` in
   `src/Matrix_Func.jl`). At order `8` the printed allowance is `243 / 11`, about `22`, times
   the allowance of the code. The numbers of the paper are certified with the bound of the
   code, `PDE.Analysis.Approximation.abs_le_of_centralDiff_grid` and its closures. The printed
   argument is `abs_fθ_le_of_first_differences`.
3. **The ends of the grid in the printed argument.** With nodes `θ_0, ..., θ_{N+1}` the mean
   value points bracket only `[θ_1, θ_N]`. The paper does not say how the two end cells are
   treated. `abs_fθ_le_of_first_differences` states the bound on `[θ_1, θ_N]`.
4. **Norms and suprema.** `‖f_ββ‖_{L∞(I_{i,j})}` in (7.1) is read as any bound of `|f_ββ|` on
   the cell, and `‖f‖∞` in (7.2) as the supremum over the plane: the conclusion of `abs_le_of_grid`
   holds at every point. "A full period or a symmetry-reduced domain with the same absolute
   supremum" is the hypothesis that every value of `|f|` is at most a value on the sampled
   rectangle. The maximum of the `|f_{i,j}|` is read as any bound `S` of them, which is what
   interval evaluation provides.
5. **Boundedness.** `abs_le_of_grid` asks that `f` is bounded on the plane. The paper does not state
   it. For a finite double sum it holds with the sum of the absolute values of the
   coefficients.

## What stays open

No function of the paper is put into these statements here. The frequency ceilings of
reading 1 are not proved for the assembled fields, and no sampled value is enclosed. That a
finite sum of `cos (k x)` and `sin (k x)` with `k ≤ M` lies in `PDE.Analysis.trigSums M ℝ`
follows from the definition of `trigSums` and is not stated here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Numerics

open Set PDE.Analysis PDE.Analysis.Approximation

/-! ### (7.1) and Bernstein's inequality -/

/-- **(7.1), p. 67.** On the square `I_{i,j} = [β_i, β_i + h_β] × [θ_j, θ_j + h_θ]`, for a
function whose sections are continuous on the closed sides and twice differentiable inside,
with `|f_ββ| ≤ D_ββ` and `|f_θθ| ≤ D_θθ` on the square,
`|f(β, θ)| ≤ max {|f_{i,j}|, |f_{i+1,j}|, |f_{i,j+1}|, |f_{i+1,j+1}|}
  + (h_β² D_ββ + h_θ² D_θθ) / 8`.

This is the error bound of linear interpolation, applied in `θ` on the two sides and then in
`β`. It is `PDE.Analysis.Approximation.abs_le_of_abs_corner_le` with the maximum of the four
vertex values as the bound of the vertices. -/
theorem abs_le_max_corner_add {f fβ fββ fθ fθθ : ℝ → ℝ → ℝ} {βi θj hβ hθ Dββ Dθθ β θ : ℝ}
    (hcontβ : ∀ t ∈ Icc θj (θj + hθ), ContinuousOn (fun b ↦ f b t) (Icc βi (βi + hβ)))
    (hfβ : ∀ t ∈ Icc θj (θj + hθ), ∀ b ∈ Ioo βi (βi + hβ),
      HasDerivAt (fun z ↦ f z t) (fβ b t) b)
    (hfββ : ∀ t ∈ Icc θj (θj + hθ), ∀ b ∈ Ioo βi (βi + hβ),
      HasDerivAt (fun z ↦ fβ z t) (fββ b t) b)
    (hDββ : ∀ t ∈ Icc θj (θj + hθ), ∀ b ∈ Ioo βi (βi + hβ), |fββ b t| ≤ Dββ)
    (hcontθ : ∀ b ∈ Icc βi (βi + hβ), ContinuousOn (f b) (Icc θj (θj + hθ)))
    (hfθ : ∀ b ∈ Icc βi (βi + hβ), ∀ t ∈ Ioo θj (θj + hθ), HasDerivAt (f b) (fθ b t) t)
    (hfθθ : ∀ b ∈ Icc βi (βi + hβ), ∀ t ∈ Ioo θj (θj + hθ), HasDerivAt (fθ b) (fθθ b t) t)
    (hDθθ : ∀ b ∈ Icc βi (βi + hβ), ∀ t ∈ Ioo θj (θj + hθ), |fθθ b t| ≤ Dθθ)
    (hβmem : β ∈ Icc βi (βi + hβ)) (hθmem : θ ∈ Icc θj (θj + hθ)) :
    |f β θ| ≤ max (max |f βi θj| |f (βi + hβ) θj|)
        (max |f βi (θj + hθ)| |f (βi + hβ) (θj + hθ)|) +
      (hβ ^ 2 * Dββ + hθ ^ 2 * Dθθ) / 8 := by
  have h := abs_le_of_abs_corner_le (a := βi) (b := βi + hβ) (c := θj) (d := θj + hθ)
    (B := max (max |f βi θj| |f (βi + hβ) θj|)
      (max |f βi (θj + hθ)| |f (βi + hβ) (θj + hθ)|))
    hcontβ hfβ hfββ hDββ hcontθ hfθ hfθθ hDθθ
    (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_left (le_max_right _ _)) (le_max_of_le_right (le_max_right _ _)) hβmem hθmem
  exact h.trans_eq (by ring)

/-- **Bernstein's inequality for the second derivative, p. 67.** "For a 1D trigonometric
polynomial with the highest wavenumber `M` we have the classical bound via Bernstein's
inequality that `‖f''‖∞ ≤ M² ‖f‖∞`."

Here `f` is a real trigonometric sum with real frequencies of absolute value at most `M`, and
`C` is any bound of `|f|` on the line. It is the case `k = 2` of
`PDE.Analysis.norm_iteratedDeriv_le_of_mem_trigSums`. -/
theorem bernstein_second {f : ℝ → ℝ} {M C : ℝ} (hM : 0 ≤ M) (hf : f ∈ trigSums M ℝ)
    (hC : ∀ x, |f x| ≤ C) (x : ℝ) : |deriv (deriv f) x| ≤ M ^ 2 * C :=
  abs_deriv_deriv_le_of_mem_trigSums hM hf hC x

/-! ### The condition on the certification grid -/

/-- **The condition on the certification grid, p. 67**: the grid is "large enough that
`((M_β h_β)² + (M_θ h_θ)²) / 8 < 1`". -/
def GridCondition (Mβ hβ Mθ hθ : ℝ) : Prop :=
  ((Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2) / 8 < 1

/-- "Taking `M_β h_β, M_θ h_θ ≪ 1` ensures a positive denominator" (p. 67): if both products
are at most `ε` in absolute value and `ε² < 4`, the condition on the grid holds. -/
theorem gridCondition_of_abs_le {Mβ hβ Mθ hθ ε : ℝ} (h₁ : |Mβ * hβ| ≤ ε) (h₂ : |Mθ * hθ| ≤ ε)
    (hε : ε ^ 2 < 4) : GridCondition Mβ hβ Mθ hθ := by
  have e₁ : (Mβ * hβ) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have e₂ : (Mθ * hθ) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  unfold GridCondition
  linarith

/-- "... and makes the amplification factor close to `1`" (p. 67): if both products are at most
`ε` in absolute value and `ε² < 4`, the bound of (7.2) is at most `S / (1 - ε² / 4)`, for
`S ≥ 0`. -/
theorem div_one_sub_le_of_abs_le {Mβ hβ Mθ hθ ε S : ℝ} (hS : 0 ≤ S) (h₁ : |Mβ * hβ| ≤ ε)
    (h₂ : |Mθ * hθ| ≤ ε) (hε : ε ^ 2 < 4) :
    S / (1 - ((Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2) / 8) ≤ S / (1 - ε ^ 2 / 4) := by
  have e₁ : (Mβ * hβ) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have e₂ : (Mθ * hθ) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  exact div_le_div_of_nonneg_left hS (by linarith) (by linarith)

/-- The condition on the grid for the profile residual of the code: the ceilings
`(2810, 1410)` and `18000 × 9000` cells on `[0, π / 2]²`, as in
`selfsimilar_profile_verification.ipynb`, cell 5. The left side is about `0.0151`; the proof is
interval arithmetic in the kernel (FloatLib's `interval`). -/
theorem gridCondition_profile :
    GridCondition 2810 (Real.pi / 36000) 1410 (Real.pi / 18000) := by
  unfold GridCondition
  interval

/-! ### (7.2) -/

/-- **(7.2), p. 67.** Let `f` be bounded, with sections in `β` that are trigonometric sums of
frequencies at most `M_β` and sections in `θ` of frequencies at most `M_θ`. Partition
`[β₀, β₀ + N_β h_β]` and `[θ₀, θ₀ + N_θ h_θ]` uniformly and let `f_{i,j}` be the values at the
grid points. If this rectangle is "a full period or a symmetry-reduced domain with the same
absolute supremum", that is, if every `|f(β, θ)|` is at most `|f(β', θ')|` at a point of the
rectangle, and if the condition on the grid holds, then at every point of the plane
`|f(β, θ)| ≤ (max |f_{i,j}|) / (1 - ((M_β h_β)² + (M_θ h_θ)²) / 8)`.

Here `S` is any bound of the `|f_{i,j}|`. The proof is (7.1) on each cell with Bernstein's
inequality for `f_ββ` and `f_θθ`, and the supremum of `|f|` moved to the left. It is
`PDE.Analysis.Approximation.abs_le_of_grid_of_mem_trigSums`. -/
theorem abs_le_of_grid {f : ℝ → ℝ → ℝ} {Mβ Mθ β₀ θ₀ hβ hθ S : ℝ} {Nβ Nθ : ℕ} (hMβ : 0 ≤ Mβ)
    (hMθ : 0 ≤ Mθ) (hhβ : 0 < hβ) (hhθ : 0 < hθ) (hNβ : 0 < Nβ) (hNθ : 0 < Nθ)
    (hfβ : ∀ θ, (fun β ↦ f β θ) ∈ trigSums Mβ ℝ) (hfθ : ∀ β, f β ∈ trigSums Mθ ℝ)
    (hbdd : ∃ C, ∀ β θ, |f β θ| ≤ C)
    (hdom : ∀ β θ, ∃ β' ∈ Icc β₀ (β₀ + Nβ * hβ), ∃ θ' ∈ Icc θ₀ (θ₀ + Nθ * hθ),
      |f β θ| ≤ |f β' θ'|)
    (hS : ∀ i ≤ Nβ, ∀ j ≤ Nθ, |f (β₀ + i * hβ) (θ₀ + j * hθ)| ≤ S)
    (hgrid : GridCondition Mβ hβ Mθ hθ) (β θ : ℝ) :
    |f β θ| ≤ S / (1 - ((Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2) / 8) :=
  abs_le_of_grid_of_mem_trigSums hMβ hMθ hhβ hhθ hNβ hNθ hfβ hfθ hbdd hdom hS hgrid β θ

/-- **(7.2) on the quarter period.** Let `f` be as in `abs_le_of_grid`, and let `|f|` be invariant
under the reflections `β ↦ -β`, `β ↦ π - β`, `θ ↦ -θ` and `θ ↦ π - θ`, as it is for a
polynomial that is even or odd about `0` and about `π / 2` in each variable. Let the grid
`(i h_β, j h_θ)`, `i ≤ N_β`, `j ≤ N_θ`, divide `[0, π / 2]²`. Then (7.2) holds at every point of
the plane.

This is the "symmetry-reduced domain with the same absolute supremum" of the paper: the
quadrant carries every value of `|f|` by `PDE.Analysis.exists_quadrant_abs_eq`. -/
theorem abs_le_of_grid_quarter {f : ℝ → ℝ → ℝ} {Mβ Mθ hβ hθ S : ℝ} {Nβ Nθ : ℕ} (hMβ : 0 ≤ Mβ)
    (hMθ : 0 ≤ Mθ) (hhβ : 0 < hβ) (hhθ : 0 < hθ) (hNβ : 0 < Nβ) (hNθ : 0 < Nθ)
    (hLβ : Nβ * hβ = Real.pi / 2) (hLθ : Nθ * hθ = Real.pi / 2)
    (hfβ : ∀ θ, (fun β ↦ f β θ) ∈ trigSums Mβ ℝ) (hfθ : ∀ β, f β ∈ trigSums Mθ ℝ)
    (hbdd : ∃ C, ∀ β θ, |f β θ| ≤ C)
    (hβ0 : ∀ β θ, |f (-β) θ| = |f β θ|) (hβπ : ∀ β θ, |f (Real.pi - β) θ| = |f β θ|)
    (hθ0 : ∀ β θ, |f β (-θ)| = |f β θ|) (hθπ : ∀ β θ, |f β (Real.pi - θ)| = |f β θ|)
    (hS : ∀ i ≤ Nβ, ∀ j ≤ Nθ, |f (i * hβ) (j * hθ)| ≤ S)
    (hgrid : GridCondition Mβ hβ Mθ hθ) (β θ : ℝ) :
    |f β θ| ≤ S / (1 - ((Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2) / 8) := by
  refine abs_le_of_grid (β₀ := 0) (θ₀ := 0) hMβ hMθ hhβ hhθ hNβ hNθ hfβ hfθ hbdd (fun β θ ↦ ?_)
    (fun i hi j hj ↦ ?_) hgrid β θ
  · obtain ⟨β', hβ', θ', hθ', h⟩ := exists_quadrant_abs_eq hβ0 hβπ hθ0 hθπ β θ
    refine ⟨β', ?_, θ', ?_, h.le⟩
    · rw [zero_add, hLβ]
      exact hβ'
    · rw [zero_add, hLθ]
      exact hθ'
  · rw [zero_add, zero_add]
    exact hS i hi j hj

/-! ### Derivatives through difference quotients -/

/-- **The display for `f_θ`, p. 67.** "For every `i, j`, there exists a
`ξ_{i,j} ∈ [θ_j, θ_{j+1}]` such that `f_θ(β_i, ξ_{i,j}) = (f_{i,j+1} - f_{i,j}) / h_θ`."

Here `θ_{j+1} = θ_j + h_θ`, and the point lies in the open cell. It is the mean value
theorem. -/
theorem exists_fθ_eq_difference_quotient {f fθ : ℝ → ℝ → ℝ} {βi θj hθ : ℝ} (hhθ : 0 < hθ)
    (hf : ∀ t ∈ Icc θj (θj + hθ), HasDerivAt (f βi) (fθ βi t) t) :
    ∃ ξ ∈ Ioo θj (θj + hθ), fθ βi ξ = (f βi (θj + hθ) - f βi θj) / hθ := by
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (f βi) (fθ βi)
    (by linarith : θj < θj + hθ) (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hf t (Ioo_subset_Icc_self ht))
  exact ⟨ξ, hξ, by rw [hξeq, add_sub_cancel_left]⟩

/-- **`|ξ_{i,j+1} - ξ_{i,j}| < 2 h_θ`, p. 67.** Two points of two consecutive open cells of
width `h_θ` are less than `2 h_θ` apart. -/
theorem abs_sub_lt_two_mul_of_mem_consecutive {θj hθ ξ ξ' : ℝ} (hξ : ξ ∈ Ioo θj (θj + hθ))
    (hξ' : ξ' ∈ Ioo (θj + hθ) (θj + 2 * hθ)) : |ξ' - ξ| < 2 * hθ := by
  rw [abs_lt]
  constructor <;> linarith [hξ.1, hξ.2, hξ'.1, hξ'.2]

/-- **The bound of `f_θ` that the printed argument gives, on one grid line.** Let the section
`θ ↦ f(β_i, θ)` be a trigonometric sum, let `B` bound its third derivative on
`[θ₀, θ₀ + (N_θ + 1) h_θ]`, and let `S` bound the difference quotients
`(f_{i,j+1} - f_{i,j}) / h_θ` on the nodes `θ₀, ..., θ₀ + (N_θ + 1) h_θ`. Then on
`[θ₀ + h_θ, θ₀ + N_θ h_θ]`
`|f_θ(β_i, θ)| ≤ S + (2 h_θ)² / 8 · B`.

"Although we do not know the exact value of `ξ_{i,j}`, since `|ξ_{i,j+1} - ξ_{i,j}| < 2 h_θ`, we
can still use the same argument to estimate `‖f_θ‖_{L∞}`" (p. 67). The two end cells are lost,
see reading 3. The code does not use this bound, see reading 2. It is
`PDE.Analysis.Approximation.abs_deriv_le_of_first_differences`. -/
theorem abs_fθ_le_of_first_differences {f : ℝ → ℝ → ℝ} {Mθ βi θ₀ hθ B S θ : ℝ} {Nθ : ℕ}
    (hhθ : 0 < hθ) (hNθ : 0 < Nθ) (hfθ : f βi ∈ trigSums Mθ ℝ)
    (hB : ∀ t ∈ Icc θ₀ (θ₀ + (Nθ + 1) * hθ), |iteratedDeriv 3 (f βi) t| ≤ B)
    (hS : ∀ j ≤ Nθ, |(f βi (θ₀ + (j + 1) * hθ) - f βi (θ₀ + j * hθ)) / hθ| ≤ S)
    (hθmem : θ ∈ Icc (θ₀ + hθ) (θ₀ + Nθ * hθ)) :
    |deriv (f βi) θ| ≤ S + (2 * hθ) ^ 2 / 8 * B := by
  have key := abs_deriv_le_of_first_differences (F := fun k ↦ iteratedDeriv k (f βi)) hhθ hNθ
    (fun k _ t _ ↦ hasDerivAt_iteratedDeriv_of_mem_trigSums hfθ k t) hB
    (by simpa only [iteratedDeriv_zero] using hS) hθmem
  simpa only [iteratedDeriv_one] using key

end NavierStokes.Nonuniqueness.Exact.Numerics
