/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Programs
public import Upstream.PDEAtlas.Analysis.Approximation.MatrixRectangle
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.Reflection

/-!
# The second derivatives of a trigonometric expansion of a symmetric matrix

## Motivation

Section 7.4 of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 67-68) bounds the eigenvalues of the
compensation matrix `Q` between the nodes of a grid by the Frobenius norms of `∂ss Q` and
`∂θθ Q`. For a matrix given by a trigonometric expansion of its six entries, what are these
second derivatives, and how are their norms bounded from samples?

## The idea

Every function of the four families is `cos(ω x)` or `sin(ω x)` with the frequency
`ω = 2n + offset`, and its second derivative is `-ω²` times itself. So the second derivative of
an expansion in the radial or in the angular variable is the expansion with the same families
and the coefficients multiplied by `-ω²`: its values at grid nodes are computed by the same
program as the values of the matrix. The entries are trigonometric sums with frequencies at
most `2M` in the radial variable and `2L` in the angle, and so are the entries of the two
second derivatives. So the matrix is an instance of `PDE.Analysis.Approximation.TrigMatrix`.
Each entry is even or odd under the reflections at `0` and at `π/2` in each variable, so the
Frobenius norm of the matrix takes every value on the quarter square `[0, π/2]²`, and samples
of the norms of the second derivatives on a grid of the quarter square give bounds on the
plane.

## Main results

All for every expansion, with any families and coefficients (scope: all).

* `TrigFamily.frequency`, `TrigFamily.mode_eq_cond`, `TrigFamily.hasDerivAt_mode`,
  `TrigFamily.hasDerivAt_dmode`: the functions of a family as sines and cosines, with their
  first and second derivatives.
* `Expansion.radialSecond`, `Expansion.angularSecond`,
  `Expansion.deriv_deriv_normalizedEntry_radial`, `Expansion.deriv_deriv_normalizedEntry`:
  the second derivatives of the entries are the entries of two expansions.
* `Expansion.normalizedMatrix`, `Expansion.trigMatrix`: the matrix of the six entries in the
  variables `(t, θ)` is a matrix of trigonometric sums with frequencies at most `2M` and `2L`.
* `Expansion.exists_quadrant_frobenius_eq`, `Expansion.frobenius_le_budget`: the quarter square
  carries every value of the Frobenius norm, and the norm is bounded.
* `Expansion.frobenius_le_of_quadrant_grid`: the bound (7.2) for the Frobenius norm, from the
  nodes of a grid on the quarter square; for `radialSecond` and `angularSecond` it bounds the
  norms of `∂tt` and `∂θθ` of the matrix.

## Relations

`TrigFamily.offset` and `TrigFamily.isSin` are those of `Ball/Pairing/Programs.lean`.
`TrigMatrix`, `frobenius_le_of_grid` are staged for PDEAtlas (`Upstream/`); the fold to the
quarter period is `PDE.Analysis.exists_mem_Icc_quarter_eq`. The certificates of
(4.70) and (4.72) (`Compensation/Bands.lean`) use this module for the November `Q` and for its
quotient by `cos t`.

## What stays open

Nothing here is specific to the November data, and no bound is computed.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3), Sections 7.3 and 7.4, pp. 67-68.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact

open NavierStokes.SpectralProfile PDE.Analysis PDE.Analysis.Approximation Finset Set

/-! ### The functions of a family as sines and cosines -/

namespace TrigFamily

/-- The frequency of the `n`-th function of a family: `2n`, `2n + 2`, `2n + 1`, `2n + 1`. -/
def frequency (f : TrigFamily) (n : ℕ) : ℝ := 2 * n + f.offset

/-- The `n`-th function of a family is `sin(ω x)` or `cos(ω x)` with its frequency `ω`. -/
theorem mode_eq_cond (f : TrigFamily) (n : ℕ) :
    f.mode n = fun x ↦ cond f.isSin (Real.sin (f.frequency n * x))
      (Real.cos (f.frequency n * x)) := by
  cases f <;> funext x <;> simp [mode, frequency, offset, isSin]

/-- The frequency of the `n`-th function is between `0` and `2n + 2`. -/
theorem frequency_mem (f : TrigFamily) (n : ℕ) :
    0 ≤ f.frequency n ∧ f.frequency n ≤ 2 * n + 2 := by
  cases f <;> exact ⟨by simp only [frequency, offset]; positivity,
    by simp only [frequency, offset]; norm_num⟩

/-- For `n < M` the frequency of the `n`-th function is at most `2M`. -/
theorem abs_frequency_le (f : TrigFamily) {n M : ℕ} (hn : n < M) :
    |f.frequency n| ≤ 2 * M := by
  rw [abs_of_nonneg (f.frequency_mem n).1]
  have h : (n : ℝ) + 1 ≤ M := by exact_mod_cast hn
  linarith [(f.frequency_mem n).2]

/-- The derivative of the `n`-th function of a family: `ω cos(ω x)` for a sine and
`-ω sin(ω x)` for a cosine. -/
def dmode (f : TrigFamily) (n : ℕ) (x : ℝ) : ℝ :=
  cond f.isSin (f.frequency n * Real.cos (f.frequency n * x))
    (-(f.frequency n * Real.sin (f.frequency n * x)))

private theorem hasDerivAt_cos_mul (ω x : ℝ) :
    HasDerivAt (fun y ↦ Real.cos (ω * y)) (-(ω * Real.sin (ω * x))) x := by
  have h := ((hasDerivAt_id' x).const_mul ω).cos
  convert h using 1
  ring

private theorem hasDerivAt_sin_mul (ω x : ℝ) :
    HasDerivAt (fun y ↦ Real.sin (ω * y)) (ω * Real.cos (ω * x)) x := by
  have h := ((hasDerivAt_id' x).const_mul ω).sin
  convert h using 1
  ring

/-- The derivative of a function of a family is `dmode`. -/
theorem hasDerivAt_mode (f : TrigFamily) (n : ℕ) (x : ℝ) :
    HasDerivAt (f.mode n) (f.dmode n x) x := by
  rw [mode_eq_cond f n]
  unfold dmode
  generalize f.isSin = b
  generalize f.frequency n = ω
  cases b
  · exact hasDerivAt_cos_mul ω x
  · exact hasDerivAt_sin_mul ω x

/-- **The second derivative of a function of a family** is `-ω²` times the function. -/
theorem hasDerivAt_dmode (f : TrigFamily) (n : ℕ) (x : ℝ) :
    HasDerivAt (f.dmode n) (-(f.frequency n ^ 2 * f.mode n x)) x := by
  rw [mode_eq_cond f n]
  have e : f.dmode n = fun x ↦ cond f.isSin (f.frequency n * Real.cos (f.frequency n * x))
      (-(f.frequency n * Real.sin (f.frequency n * x))) := rfl
  rw [e]
  generalize f.isSin = b
  generalize f.frequency n = ω
  cases b
  · change HasDerivAt (fun x ↦ -(ω * Real.sin (ω * x))) (-(ω ^ 2 * Real.cos (ω * x))) x
    have h := ((hasDerivAt_sin_mul ω x).const_mul ω).neg
    convert h using 1
    ring
  · change HasDerivAt (fun x ↦ ω * Real.cos (ω * x)) (-(ω ^ 2 * Real.sin (ω * x))) x
    have h := (hasDerivAt_cos_mul ω x).const_mul ω
    convert h using 1
    ring

/-- A multiple of a function of a family is a trigonometric sum of frequency at most `σ` when
its frequency is at most `σ`. -/
theorem mul_mode_mem_trigSums (f : TrigFamily) (n : ℕ) (c : ℝ) {σ : ℝ}
    (h : |f.frequency n| ≤ σ) : (fun x ↦ c * f.mode n x) ∈ trigSums σ ℝ := by
  rw [mode_eq_cond f n]
  generalize f.isSin = b at *
  cases b
  · have e : (fun x ↦ c * Real.cos (f.frequency n * x)) =
        fun x ↦ Real.cos (f.frequency n * x) • c := funext fun x ↦ by rw [smul_eq_mul, mul_comm]
    exact e ▸ cos_smul_mem_trigSums h c
  · have e : (fun x ↦ c * Real.sin (f.frequency n * x)) =
        fun x ↦ Real.sin (f.frequency n * x) • c := funext fun x ↦ by rw [smul_eq_mul, mul_comm]
    exact e ▸ sin_smul_mem_trigSums h c

/-- The square of the sign of a family at `0` is `1`. -/
theorem signZero_sq (f : TrigFamily) : f.signZero ^ 2 = 1 := by
  cases f <;> simp [signZero]

/-- The square of the sign of a family at `π/2` is `1`. -/
theorem signEnd_sq (f : TrigFamily) : f.signEnd ^ 2 = 1 := by
  cases f <;> simp [signEnd]

end TrigFamily

/-! ### The second derivatives of an expansion -/

namespace Expansion

variable {M L : ℕ} (Q : Expansion M L)

/-- The expansion of `∂tt` of the entries: the same families, and the coefficient of the radial
mode `m` multiplied by `-ω²` with its frequency `ω`. -/
def radialSecond : Expansion M L where
  radial := Q.radial
  angular := Q.angular
  coefficient s m l := -((Q.radial s).frequency m ^ 2) * Q.coefficient s m l

/-- The expansion of `∂θθ` of the entries: the same families, and the coefficient of the
angular mode `l` multiplied by `-ω²` with its frequency `ω`. -/
def angularSecond : Expansion M L where
  radial := Q.radial
  angular := Q.angular
  coefficient s m l := -((Q.angular s).frequency l ^ 2) * Q.coefficient s m l

/-- **The second radial derivative of an entry** is the entry of `radialSecond`. -/
theorem deriv_deriv_normalizedEntry_radial (s : Fin 6) (t θ : ℝ) :
    deriv (deriv fun z ↦ Q.normalizedEntry s z θ) t = Q.radialSecond.normalizedEntry s t θ := by
  have h1 : ∀ z, HasDerivAt (fun z ↦ Q.normalizedEntry s z θ)
      (∑ m : Fin M, ∑ l : Fin L,
        Q.coefficient s m l * (Q.radial s).dmode m z * (Q.angular s).mode l θ) z := fun z ↦
    HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun l _ ↦
      (((Q.radial s).hasDerivAt_mode m z).const_mul _).mul_const _
  have h2 : HasDerivAt (fun z ↦ ∑ m : Fin M, ∑ l : Fin L,
        Q.coefficient s m l * (Q.radial s).dmode m z * (Q.angular s).mode l θ)
      (∑ m : Fin M, ∑ l : Fin L, Q.coefficient s m l *
        (-((Q.radial s).frequency m ^ 2 * (Q.radial s).mode m t)) * (Q.angular s).mode l θ) t :=
    HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun l _ ↦
      (((Q.radial s).hasDerivAt_dmode m t).const_mul _).mul_const _
  rw [show deriv (fun z ↦ Q.normalizedEntry s z θ) = fun z ↦ ∑ m : Fin M, ∑ l : Fin L,
    Q.coefficient s m l * (Q.radial s).dmode m z * (Q.angular s).mode l θ from
    funext fun z ↦ (h1 z).deriv, h2.deriv]
  exact sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ by
    simp only [radialSecond]
    ring

/-- **The second angular derivative of an entry** is the entry of `angularSecond`. -/
theorem deriv_deriv_normalizedEntry (s : Fin 6) (t θ : ℝ) :
    deriv (deriv (Q.normalizedEntry s t)) θ = Q.angularSecond.normalizedEntry s t θ := by
  have h1 : ∀ z, HasDerivAt (Q.normalizedEntry s t)
      (∑ m : Fin M, ∑ l : Fin L,
        Q.coefficient s m l * (Q.radial s).mode m t * (Q.angular s).dmode l z) z := fun z ↦
    HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun l _ ↦
      ((Q.angular s).hasDerivAt_mode l z).const_mul _
  have h2 : HasDerivAt (fun z ↦ ∑ m : Fin M, ∑ l : Fin L,
        Q.coefficient s m l * (Q.radial s).mode m t * (Q.angular s).dmode l z)
      (∑ m : Fin M, ∑ l : Fin L, Q.coefficient s m l * (Q.radial s).mode m t *
        (-((Q.angular s).frequency l ^ 2 * (Q.angular s).mode l θ))) θ :=
    HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun l _ ↦
      ((Q.angular s).hasDerivAt_dmode l θ).const_mul _
  rw [show deriv (Q.normalizedEntry s t) = fun z ↦ ∑ m : Fin M, ∑ l : Fin L,
    Q.coefficient s m l * (Q.radial s).mode m t * (Q.angular s).dmode l z from
    funext fun z ↦ (h1 z).deriv, h2.deriv]
  exact sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ by
    simp only [angularSecond]
    ring

/-- The radial sections of an entry are trigonometric sums with frequencies at most `2M`. -/
theorem normalizedEntry_mem_trigSums_radial (s : Fin 6) (θ : ℝ) :
    (fun t ↦ Q.normalizedEntry s t θ) ∈ trigSums (2 * M : ℝ) ℝ := by
  have e : (fun t ↦ Q.normalizedEntry s t θ) = ∑ m : Fin M, ∑ l : Fin L,
      fun t ↦ (Q.coefficient s m l * (Q.angular s).mode l θ) * (Q.radial s).mode m t := by
    funext t
    rw [Finset.sum_apply]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_apply]
    exact sum_congr rfl fun l _ ↦ by ring
  rw [e]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.sum_mem _ fun l _ ↦
    (Q.radial s).mul_mode_mem_trigSums m _ ((Q.radial s).abs_frequency_le m.isLt)

/-- The angular sections of an entry are trigonometric sums with frequencies at most `2L`. -/
theorem normalizedEntry_mem_trigSums (s : Fin 6) (t : ℝ) :
    Q.normalizedEntry s t ∈ trigSums (2 * L : ℝ) ℝ := by
  have e : Q.normalizedEntry s t = ∑ m : Fin M, ∑ l : Fin L,
      fun θ ↦ (Q.coefficient s m l * (Q.radial s).mode m t) * (Q.angular s).mode l θ := by
    funext θ
    rw [Finset.sum_apply]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.sum_mem _ fun l _ ↦
    (Q.angular s).mul_mode_mem_trigSums l _ ((Q.angular s).abs_frequency_le l.isLt)

/-- **Parity in the radial variable at the outer end**: an entry changes under `t ↦ π - t` by
the sign of its radial family. -/
theorem normalizedEntry_pi_sub_radial (s : Fin 6) (t θ : ℝ) :
    Q.normalizedEntry s (Real.pi - t) θ = (Q.radial s).signEnd * Q.normalizedEntry s t θ := by
  simp only [normalizedEntry, TrigFamily.mode_pi_sub, Finset.mul_sum]
  exact sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ by ring

/-! ### The matrix in the variables `(t, θ)` -/

/-- The symmetric matrix of the six entries as a function of the radial variable `t` and the
polar angle `θ`. On the ball it is `Expansion.matrix` at `t = π ρ / (2 R₀)`. -/
def normalizedMatrix (t θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  symmetricMatrixFromSix fun s ↦ Q.normalizedEntry s t θ

/-- The matrix of the six entries is symmetric. -/
theorem isSymm_normalizedMatrix (t θ : ℝ) : (Q.normalizedMatrix t θ).IsSymm :=
  isSymm_symmetricMatrixFromSix _

/-- Inside the ball the matrix of the field is `normalizedMatrix` at `t = π ρ / (2 R₀)`. -/
theorem matrix_eq_normalizedMatrix {R₀ ρ : ℝ} (hρ : ρ ≤ R₀) (θ : ℝ) :
    Q.matrix R₀ ρ θ = Q.normalizedMatrix (Real.pi * ρ / (2 * R₀)) θ := by
  simp only [matrix, normalizedMatrix, entry, hρ, ↓reduceIte]

/-- The square of the Frobenius norm of the matrix, by its six entries. -/
theorem frobenius_normalizedMatrix (t θ : ℝ) :
    ∑ i, ∑ j, Q.normalizedMatrix t θ i j ^ 2 =
      Q.normalizedEntry 0 t θ ^ 2 + Q.normalizedEntry 3 t θ ^ 2 + Q.normalizedEntry 5 t θ ^ 2 +
        2 * (Q.normalizedEntry 1 t θ ^ 2 + Q.normalizedEntry 2 t θ ^ 2 +
          Q.normalizedEntry 4 t θ ^ 2) :=
  sum_sq_symmetricMatrixFromSix _

/-- **The matrix of an expansion is a matrix of trigonometric sums**: frequencies at most `2M`
in `t` and `2L` in `θ`, with the matrices of `radialSecond` and `angularSecond` as its pure
second derivatives. -/
theorem trigMatrix : TrigMatrix Q.normalizedMatrix Q.radialSecond.normalizedMatrix
    Q.angularSecond.normalizedMatrix (2 * M) (2 * L) where
  nonneg₀ := by positivity
  nonneg₁ := by positivity
  mem₀ i j θ := by
    fin_cases i <;> fin_cases j <;> exact Q.normalizedEntry_mem_trigSums_radial _ θ
  mem₁ i j t := by
    fin_cases i <;> fin_cases j <;> exact Q.normalizedEntry_mem_trigSums _ t
  deriv₀ i j t θ := by
    fin_cases i <;> fin_cases j <;> exact Q.deriv_deriv_normalizedEntry_radial _ t θ
  deriv₁ i j t θ := by
    fin_cases i <;> fin_cases j <;> exact Q.deriv_deriv_normalizedEntry _ t θ
  memT i j t := by
    fin_cases i <;> fin_cases j <;> exact Q.radialSecond.normalizedEntry_mem_trigSums _ t
  memΘ i j θ := by
    fin_cases i <;> fin_cases j <;> exact Q.angularSecond.normalizedEntry_mem_trigSums_radial _ θ

/-- **The quarter square carries every value of the Frobenius norm.** Each entry is even or odd
under the reflections at `0` and `π/2` in each variable, so the Frobenius norm of the matrix at
any point of the plane is its value at a point of `[0, π/2]²`. -/
theorem exists_quadrant_frobenius_eq (t θ : ℝ) :
    ∃ t' ∈ Icc 0 (Real.pi / 2), ∃ θ' ∈ Icc 0 (Real.pi / 2),
      ∑ i, ∑ j, Q.normalizedMatrix t θ i j ^ 2 = ∑ i, ∑ j, Q.normalizedMatrix t' θ' i j ^ 2 := by
  have hsq : ∀ {σ e : ℝ}, σ ^ 2 = 1 → (σ * e) ^ 2 = e ^ 2 := fun {σ e} h ↦ by
    rw [mul_pow, h, one_mul]
  obtain ⟨t', ht', h₁⟩ := exists_mem_Icc_quarter_eq
    (g := fun u ↦ ∑ i, ∑ j, Q.normalizedMatrix u θ i j ^ 2)
    (fun u ↦ by
      simp only [frobenius_normalizedMatrix, normalizedEntry_neg_radial,
        hsq (TrigFamily.signZero_sq _)])
    (fun u ↦ by
      simp only [frobenius_normalizedMatrix, normalizedEntry_pi_sub_radial,
        hsq (TrigFamily.signEnd_sq _)]) t
  obtain ⟨θ', hθ', h₂⟩ := exists_mem_Icc_quarter_eq
    (g := fun v ↦ ∑ i, ∑ j, Q.normalizedMatrix t' v i j ^ 2)
    (fun v ↦ by
      simp only [frobenius_normalizedMatrix, normalizedEntry_neg,
        hsq (TrigFamily.signZero_sq _)])
    (fun v ↦ by
      simp only [frobenius_normalizedMatrix, normalizedEntry_pi_sub,
        hsq (TrigFamily.signEnd_sq _)]) θ
  exact ⟨t', ht', θ', hθ', h₁.trans h₂⟩

/-- The Frobenius norm of the matrix is bounded on the plane, by the budgets of the entries. -/
theorem frobenius_le_budget (t θ : ℝ) :
    ∑ i, ∑ j, Q.normalizedMatrix t θ i j ^ 2 ≤
      Q.entryBudget 0 ^ 2 + Q.entryBudget 3 ^ 2 + Q.entryBudget 5 ^ 2 +
        2 * (Q.entryBudget 1 ^ 2 + Q.entryBudget 2 ^ 2 + Q.entryBudget 4 ^ 2) := by
  rw [frobenius_normalizedMatrix]
  have h : ∀ s, Q.normalizedEntry s t θ ^ 2 ≤ Q.entryBudget s ^ 2 := fun s ↦
    sq_le_sq' (neg_le_of_abs_le (Q.abs_normalizedEntry_le s t θ))
      (le_of_abs_le (Q.abs_normalizedEntry_le s t θ))
  linarith [h 0, h 1, h 2, h 3, h 4, h 5]

/-- **The bound (7.2) for the Frobenius norm of an expansion.** If the Frobenius norm of the
matrix is at most `S` at the nodes `(a h₀, b h₁)`, `a ≤ N₀`, `b ≤ N₁`, of a grid on the
quarter square, with `N₀ h₀ = N₁ h₁ = π/2`, and `κ = ((2M h₀)² + (2L h₁)²) / 8 < 1`, then it
is at most `S / (1 - κ)` at every point. Applied to `radialSecond` and `angularSecond` it bounds
the norms of `∂tt` and `∂θθ` of the matrix. -/
theorem frobenius_le_of_quadrant_grid {h₀ h₁ S : ℝ} {N₀ N₁ : ℕ} (hN₀ : 0 < N₀) (hN₁ : 0 < N₁)
    (hh₀ : N₀ * h₀ = Real.pi / 2) (hh₁ : N₁ * h₁ = Real.pi / 2) (hS : 0 ≤ S)
    (hgrid : ∀ a ≤ N₀, ∀ b ≤ N₁,
      ∑ i, ∑ j, Q.normalizedMatrix (a * h₀) (b * h₁) i j ^ 2 ≤ S ^ 2)
    (hden : ((2 * M * h₀) ^ 2 + (2 * L * h₁) ^ 2) / 8 < 1) (t θ : ℝ) :
    ∑ i, ∑ j, Q.normalizedMatrix t θ i j ^ 2 ≤
      (S / (1 - ((2 * M * h₀) ^ 2 + (2 * L * h₁) ^ 2) / 8)) ^ 2 := by
  have hpos₀ : 0 < h₀ := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) N₀) (not_lt.mp h)
    linarith [Real.pi_pos]
  have hpos₁ : 0 < h₁ := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) N₁) (not_lt.mp h)
    linarith [Real.pi_pos]
  refine PDE.Analysis.Approximation.frobenius_le_of_grid (G := Q.normalizedMatrix) (x₀ := 0)
    (y₀ := 0) (by positivity) (by positivity) hpos₀ hpos₁ hN₀ hN₁ hS Q.trigMatrix.mem₀
    Q.trigMatrix.mem₁ ⟨_, Q.frobenius_le_budget⟩ (fun u v ↦ ?_)
    (fun a ha b hb ↦ by simpa only [zero_add] using hgrid a ha b hb) hden t θ
  obtain ⟨u', hu', v', hv', h⟩ := Q.exists_quadrant_frobenius_eq u v
  exact ⟨u', by rwa [zero_add, hh₀], v', by rwa [zero_add, hh₁], h.le⟩

end Expansion

end NavierStokes.Nonuniqueness.Exact
