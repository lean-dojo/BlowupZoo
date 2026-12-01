/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CartesianCompensation
public import Upstream.PDEAtlas.Analysis.Calculus.Deriv.Reflection

/-!
# Trigonometric expansions of a symmetric matrix field on a ball

## Motivation

Section 6.1 of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 60-61) represents the symmetric
matrix `Q` by a trigonometric expansion of its six entries on the ball of radius `R₀`, extended
by zero, with a radial and an angular basis for each entry that are "guided by the boundary
conditions and symmetry". What is the matrix field on `ℝ³` that such a table defines, and which
conditions do the bases enforce?

## The idea

There are four families on `[0, π/2]`: `cos(2n x)`, `sin((2n+2) x)`, `sin((2n+1) x)` and
`cos((2n+1) x)`. Each is even or odd under `x ↦ -x` and under `x ↦ π - x`. An odd function
vanishes at the centre of the reflection (a Dirichlet condition), and an even one has derivative
zero there (a Neumann condition). So two signs of a family give its four boundary conditions,
and the parities of the entries under `θ ↦ -θ` and `θ ↦ π - θ` give the behaviour of the matrix
at the axis and at the equator.

An expansion assigns a radial and an angular family and a table of coefficients to each of the
six entries. In the radial variable `t = π ρ / (2 R₀)` the entry is the double sum, cut off at
`ρ = R₀`. If every radial family vanishes at `t = π/2`, the entries are continuous across the
sphere, the matrix vanishes outside the ball, and the operator on `ℝ³` whose matrix in the frame
`(e_r, e_θ, e_φ)` this is, is self-adjoint, measurable, bounded by the sum of the absolute values
of the coefficients, and in every `Lᵖ`.

## Main results

All of them hold for every expansion, with any families and coefficients (scope: all);
`entry_eq_zero_of_le`, `continuous_entry`, `operator_eq_zero_of_le`, `measurable_operator` and
`memLp_operator` for expansions whose six radial families vanish at `π/2` (`RadialDirichlet`)
and `R₀ > 0`.

* `TrigFamily`, `TrigFamily.mode`, `TrigFamily.mode_neg`, `TrigFamily.mode_pi_sub`: the families
  and their two parities; `mode_zero_of_signZero`, `mode_pi_div_two_of_signEnd`,
  `deriv_mode_zero_of_signZero`, `deriv_mode_pi_div_two_of_signEnd`: the four conditions.
* `Expansion`, `Expansion.normalizedEntry`, `Expansion.entry`, `Expansion.matrix`,
  `Expansion.operator`: the expansion and the field it defines.
* `Expansion.normalizedEntry_neg`, `normalizedEntry_pi_sub` and the Dirichlet and Neumann
  conditions of the entries that follow.
* `Expansion.entry_eq_zero_of_le`, `continuous_entry`, `isSelfAdjoint_operator`,
  `operator_eq_zero_of_le`, `norm_operator_le`, `measurable_operator`, `memLp_operator`.
* `Expansion.ofMarch`, `ofMarch_normalizedEntry`, `ofMarch_operator`: level 8's compensation is
  the expansion with the bases of the authors' March file.

## Relations

`Expansion` is the general form of `NavierStokes.SpectralProfile.CompensationCoefficients` of
level 8, whose bases are fixed; `ofMarch_operator` proves that its `cartesianOperator` is
`Expansion.operator` at radius `32`, so its theorems are cases of the ones here. The matrix of
six entries and the frame are level 8's `symmetricMatrixFromSix` and PDEAtlas's `matrixInFrame`.
The Neumann conditions use `PDE.Analysis.deriv_eq_zero_of_forall_sub_eq` (staged in
`Upstream/`). The module `November` of this folder is the instance of the November data.

## What stays open

The field is defined through the polar and the azimuthal angle of a point, so on the axis it is
whatever the chart gives; continuity of the Cartesian field across the axis needs relations
between the entries that the bases do not enforce (the paper says so on p. 61) and is not
claimed. Positivity of the matrix is not a property of the expansion and is not here.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3), Section 6.1, pp. 60-61.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact

open NavierStokes.SpectralProfile PDE.CoordinateSystems.Spherical MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

/-! ### The four trigonometric families -/

/-- The four trigonometric families on `[0, π/2]` of Sections 5 and 6.1 of v3, named by their
functions: `cos(2n x)`, `sin((2n+2) x)`, `sin((2n+1) x)` and `cos((2n+1) x)`. A cosine family has
a Neumann condition at `0` and a sine family a Dirichlet condition; at `π/2` the even cosines and
the odd sines have a Neumann condition and the other two a Dirichlet condition. -/
inductive TrigFamily
  | cosEven
  | sinEven
  | sinOdd
  | cosOdd
  deriving DecidableEq, Repr

namespace TrigFamily

/-- The `n`-th function of a family. -/
def mode : TrigFamily → ℕ → ℝ → ℝ
  | cosEven, n, x => Real.cos (2 * (n : ℝ) * x)
  | sinEven, n, x => Real.sin ((2 * (n : ℝ) + 2) * x)
  | sinOdd, n, x => Real.sin ((2 * (n : ℝ) + 1) * x)
  | cosOdd, n, x => Real.cos ((2 * (n : ℝ) + 1) * x)

/-- The sign of a family under `x ↦ -x`: `1` for the cosines, `-1` for the sines. -/
def signZero : TrigFamily → ℝ
  | cosEven | cosOdd => 1
  | sinEven | sinOdd => -1

/-- The sign of a family under `x ↦ π - x`: `1` for `cos(2n x)` and `sin((2n+1) x)`, `-1` for
`sin((2n+2) x)` and `cos((2n+1) x)`. -/
def signEnd : TrigFamily → ℝ
  | cosEven | sinOdd => 1
  | sinEven | cosOdd => -1

/-- Every function of every family is smooth. -/
theorem contDiff_mode (f : TrigFamily) (n : ℕ) : ContDiff ℝ ∞ (f.mode n) := by
  cases f <;> (unfold mode; fun_prop)

/-- Every function of every family has absolute value at most one. -/
theorem abs_mode_le_one (f : TrigFamily) (n : ℕ) (x : ℝ) : |f.mode n x| ≤ 1 := by
  cases f <;> first | exact Real.abs_cos_le_one _ | exact Real.abs_sin_le_one _

/-- **Parity at `0`**: `f_n(-x) = ± f_n(x)`, with the sign `signZero`. -/
theorem mode_neg (f : TrigFamily) (n : ℕ) (x : ℝ) : f.mode n (-x) = f.signZero * f.mode n x := by
  cases f <;> simp [mode, signZero, Real.cos_neg, Real.sin_neg]

/-- **Parity at `π/2`**: `f_n(π - x) = ± f_n(x)`, with the sign `signEnd`. -/
theorem mode_pi_sub (f : TrigFamily) (n : ℕ) (x : ℝ) :
    f.mode n (Real.pi - x) = f.signEnd * f.mode n x := by
  have heven : 2 * (n : ℝ) * (Real.pi - x) = (2 * n : ℕ) * Real.pi - 2 * (n : ℝ) * x := by
    push_cast; ring
  have heven' : (2 * (n : ℝ) + 2) * (Real.pi - x) =
      (2 * (n + 1) : ℕ) * Real.pi - (2 * (n : ℝ) + 2) * x := by push_cast; ring
  have hodd : (2 * (n : ℝ) + 1) * (Real.pi - x) =
      (2 * n + 1 : ℕ) * Real.pi - (2 * (n : ℝ) + 1) * x := by push_cast; ring
  cases f <;> dsimp only [mode, signEnd]
  · rw [heven, Real.cos_nat_mul_pi_sub]; simp [pow_mul]
  · rw [heven', Real.sin_nat_mul_pi_sub]; simp [pow_mul]
  · rw [hodd, Real.sin_nat_mul_pi_sub]; simp [pow_add, pow_mul]
  · rw [hodd, Real.cos_nat_mul_pi_sub]; simp [pow_add, pow_mul]

/-- **Dirichlet condition at `0`** for the sine families. -/
theorem mode_zero_of_signZero {f : TrigFamily} (h : f.signZero = -1) (n : ℕ) :
    f.mode n 0 = 0 := by
  have h0 := mode_neg f n 0
  rw [neg_zero, h] at h0
  linarith

/-- **Dirichlet condition at `π/2`** for `sin((2n+2) x)` and `cos((2n+1) x)`. -/
theorem mode_pi_div_two_of_signEnd {f : TrigFamily} (h : f.signEnd = -1) (n : ℕ) :
    f.mode n (Real.pi / 2) = 0 := by
  have h0 := mode_pi_sub f n (Real.pi / 2)
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, h] at h0
  linarith

/-- **Neumann condition at `0`** for the cosine families. -/
theorem deriv_mode_zero_of_signZero {f : TrigFamily} (h : f.signZero = 1) (n : ℕ) :
    deriv (f.mode n) 0 = 0 :=
  PDE.Analysis.deriv_zero_eq_zero_of_forall_neg_eq fun x ↦ by rw [mode_neg, h, one_mul]

/-- **Neumann condition at `π/2`** for `cos(2n x)` and `sin((2n+1) x)`. -/
theorem deriv_mode_pi_div_two_of_signEnd {f : TrigFamily} (h : f.signEnd = 1) (n : ℕ) :
    deriv (f.mode n) (Real.pi / 2) = 0 :=
  PDE.Analysis.deriv_eq_zero_of_forall_sub_eq fun x ↦ by rw [mode_pi_sub, h, one_mul]

end TrigFamily

/-! ### Expansions of the six entries -/

/-- A finite trigonometric expansion of the six independent entries `11, 12, 13, 22, 23, 33` of
a symmetric matrix field in the spherical frame `(e_r, e_θ, e_φ)`: for each entry a radial and
an angular family and `M` by `L` coefficients, row `m` for the radial mode and column `l` for
the angular mode. -/
structure Expansion (M L : ℕ) where
  /-- The radial family of each entry. -/
  radial : Fin 6 → TrigFamily
  /-- The angular family of each entry. -/
  angular : Fin 6 → TrigFamily
  /-- The coefficients of each entry. -/
  coefficient : Fin 6 → Fin M → Fin L → ℝ

namespace Expansion

variable {M L : ℕ} (Q : Expansion M L)

/-- The entry `slot` as a function of the radial variable `t ∈ [0, π/2]` and the polar angle:
`∑ q_{ml} f_m(t) g_l(θ)` with `f` the radial and `g` the angular family of the entry. -/
def normalizedEntry (slot : Fin 6) (t θ : ℝ) : ℝ :=
  ∑ m : Fin M, ∑ l : Fin L,
    Q.coefficient slot m l * (Q.radial slot).mode m t * (Q.angular slot).mode l θ

/-- Each entry is smooth in both variables. -/
theorem contDiff_normalizedEntry (slot : Fin 6) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Q.normalizedEntry slot p.1 p.2) :=
  ContDiff.sum fun m _ ↦ ContDiff.sum fun l _ ↦
    (contDiff_const.mul (((Q.radial slot).contDiff_mode m).comp contDiff_fst)).mul
      (((Q.angular slot).contDiff_mode l).comp contDiff_snd)

/-- The sum of the absolute values of the coefficients of one entry. -/
def entryBudget (slot : Fin 6) : ℝ :=
  ∑ m : Fin M, ∑ l : Fin L, |Q.coefficient slot m l|

/-- The budget of an entry is nonnegative. -/
theorem entryBudget_nonneg (slot : Fin 6) : 0 ≤ Q.entryBudget slot :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- An entry is bounded by its budget. -/
theorem abs_normalizedEntry_le (slot : Fin 6) (t θ : ℝ) :
    |Q.normalizedEntry slot t θ| ≤ Q.entryBudget slot := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (|Q.coefficient slot m l| * 1) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left ((Q.radial slot).abs_mode_le_one m t)
        (abs_nonneg _)) ((Q.angular slot).abs_mode_le_one l θ) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- **Parity in the polar angle at the axis**: an entry changes under `θ ↦ -θ` by the sign of
its angular family. -/
theorem normalizedEntry_neg (slot : Fin 6) (t θ : ℝ) :
    Q.normalizedEntry slot t (-θ) = (Q.angular slot).signZero * Q.normalizedEntry slot t θ := by
  simp only [normalizedEntry, TrigFamily.mode_neg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Parity in the polar angle at the equator**: an entry changes under `θ ↦ π - θ` by the sign
of its angular family. -/
theorem normalizedEntry_pi_sub (slot : Fin 6) (t θ : ℝ) :
    Q.normalizedEntry slot t (Real.pi - θ) =
      (Q.angular slot).signEnd * Q.normalizedEntry slot t θ := by
  simp only [normalizedEntry, TrigFamily.mode_pi_sub, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Dirichlet condition at `θ = 0`** for an entry with a sine family in the angle. -/
theorem normalizedEntry_zero_of_signZero {slot : Fin 6} (h : (Q.angular slot).signZero = -1)
    (t : ℝ) : Q.normalizedEntry slot t 0 = 0 := by
  simp only [normalizedEntry, TrigFamily.mode_zero_of_signZero h, mul_zero,
    Finset.sum_const_zero]

/-- **Dirichlet condition at `θ = π/2`** for an entry whose angular family is `sin((2l+2) θ)` or
`cos((2l+1) θ)`. -/
theorem normalizedEntry_pi_div_two_of_signEnd {slot : Fin 6}
    (h : (Q.angular slot).signEnd = -1) (t : ℝ) :
    Q.normalizedEntry slot t (Real.pi / 2) = 0 := by
  simp only [normalizedEntry, TrigFamily.mode_pi_div_two_of_signEnd h, mul_zero,
    Finset.sum_const_zero]

/-- **Neumann condition at `θ = 0`** for an entry with a cosine family in the angle. -/
theorem deriv_normalizedEntry_zero_of_signZero {slot : Fin 6}
    (h : (Q.angular slot).signZero = 1) (t : ℝ) :
    deriv (Q.normalizedEntry slot t) 0 = 0 :=
  PDE.Analysis.deriv_zero_eq_zero_of_forall_neg_eq fun θ ↦ by
    rw [normalizedEntry_neg, h, one_mul]

/-- **Neumann condition at `θ = π/2`** for an entry whose angular family is `cos(2l θ)` or
`sin((2l+1) θ)`. -/
theorem deriv_normalizedEntry_pi_div_two_of_signEnd {slot : Fin 6}
    (h : (Q.angular slot).signEnd = 1) (t : ℝ) :
    deriv (Q.normalizedEntry slot t) (Real.pi / 2) = 0 :=
  PDE.Analysis.deriv_eq_zero_of_forall_sub_eq fun θ ↦ by
    rw [normalizedEntry_pi_sub, h, one_mul]

/-- **Parity in the radial variable at the centre**: an entry changes under `t ↦ -t` by the sign
of its radial family. -/
theorem normalizedEntry_neg_radial (slot : Fin 6) (t θ : ℝ) :
    Q.normalizedEntry slot (-t) θ = (Q.radial slot).signZero * Q.normalizedEntry slot t θ := by
  simp only [normalizedEntry, TrigFamily.mode_neg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Neumann condition at the centre `t = 0`** for an entry with a cosine family in the
radius. -/
theorem deriv_normalizedEntry_radial_zero_of_signZero {slot : Fin 6}
    (h : (Q.radial slot).signZero = 1) (θ : ℝ) :
    deriv (fun t ↦ Q.normalizedEntry slot t θ) 0 = 0 :=
  PDE.Analysis.deriv_zero_eq_zero_of_forall_neg_eq fun t ↦ by
    rw [normalizedEntry_neg_radial, h, one_mul]

/-- All six radial families vanish at the outer end `t = π/2`. -/
def RadialDirichlet : Prop :=
  ∀ slot, (Q.radial slot).signEnd = -1

/-- With radial Dirichlet families every entry vanishes at `t = π/2`. -/
theorem normalizedEntry_end (h : Q.RadialDirichlet) (slot : Fin 6) (θ : ℝ) :
    Q.normalizedEntry slot (Real.pi / 2) θ = 0 := by
  simp only [normalizedEntry, TrigFamily.mode_pi_div_two_of_signEnd (h slot), mul_zero,
    zero_mul, Finset.sum_const_zero]

/-- The entry `slot` at the physical radius `ρ` and polar angle `θ`, on the ball of radius
`R₀`: the expansion at `t = π ρ / (2 R₀)` for `ρ ≤ R₀`, and zero outside. -/
def entry (R₀ : ℝ) (slot : Fin 6) (ρ θ : ℝ) : ℝ :=
  if ρ ≤ R₀ then Q.normalizedEntry slot (Real.pi * ρ / (2 * R₀)) θ else 0

/-- With radial Dirichlet families the entries vanish at and beyond the radius `R₀`. -/
theorem entry_eq_zero_of_le (h : Q.RadialDirichlet) {R₀ : ℝ} (hR : 0 < R₀) (slot : Fin 6)
    {ρ : ℝ} (hρ : R₀ ≤ ρ) (θ : ℝ) : Q.entry R₀ slot ρ θ = 0 := by
  rcases hρ.eq_or_lt with rfl | hlt
  · simp only [entry, le_refl, ite_true,
      show Real.pi * R₀ / (2 * R₀) = Real.pi / 2 by field_simp]
    exact Q.normalizedEntry_end h slot θ
  · simp only [entry, not_le.mpr hlt, ite_false]

/-- A physical entry is bounded by its budget. -/
theorem abs_entry_le (R₀ : ℝ) (slot : Fin 6) (ρ θ : ℝ) :
    |Q.entry R₀ slot ρ θ| ≤ Q.entryBudget slot := by
  unfold entry
  split
  · exact Q.abs_normalizedEntry_le slot _ θ
  · simpa only [abs_zero] using Q.entryBudget_nonneg slot

/-- With radial Dirichlet families a physical entry is continuous in the radius and the polar
angle, across the sphere of radius `R₀` too. -/
theorem continuous_entry (h : Q.RadialDirichlet) {R₀ : ℝ} (hR : 0 < R₀) (slot : Fin 6) :
    Continuous (fun p : ℝ × ℝ ↦ Q.entry R₀ slot p.1 p.2) := by
  have hg : Continuous fun p : ℝ × ℝ ↦ (Real.pi * p.1 / (2 * R₀), p.2) :=
    ((continuous_const.mul continuous_fst).div_const _).prodMk continuous_snd
  have hf := (Q.contDiff_normalizedEntry slot).continuous.comp hg
  refine continuous_if (fun p hp ↦ ?_) hf.continuousOn continuous_const.continuousOn
  have hfront : p.1 ∈ frontier (Set.Iic R₀) :=
    continuous_fst.frontier_preimage_subset (Set.Iic R₀) hp
  rw [Set.mem_singleton_iff.mp (frontier_Iic_subset R₀ hfront),
    show Real.pi * R₀ / (2 * R₀) = Real.pi / 2 by field_simp]
  exact Q.normalizedEntry_end h slot p.2

/-- The parity of a physical entry under `θ ↦ -θ`. -/
theorem entry_neg (R₀ : ℝ) (slot : Fin 6) (ρ θ : ℝ) :
    Q.entry R₀ slot ρ (-θ) = (Q.angular slot).signZero * Q.entry R₀ slot ρ θ := by
  unfold entry
  split_ifs
  · exact Q.normalizedEntry_neg slot _ θ
  · rw [mul_zero]

/-- The parity of a physical entry under `θ ↦ π - θ`. -/
theorem entry_pi_sub (R₀ : ℝ) (slot : Fin 6) (ρ θ : ℝ) :
    Q.entry R₀ slot ρ (Real.pi - θ) = (Q.angular slot).signEnd * Q.entry R₀ slot ρ θ := by
  unfold entry
  split_ifs
  · exact Q.normalizedEntry_pi_sub slot _ θ
  · rw [mul_zero]

/-! ### The matrix and the Cartesian operator -/

/-- The symmetric matrix of the six entries in the spherical frame, at radius `ρ` and polar
angle `θ`. -/
def matrix (R₀ ρ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  symmetricMatrixFromSix fun slot ↦ Q.entry R₀ slot ρ θ

/-- The matrix is symmetric. -/
theorem isSymm_matrix (R₀ ρ θ : ℝ) : (Q.matrix R₀ ρ θ).IsSymm :=
  isSymm_symmetricMatrixFromSix _

/-- With radial Dirichlet families the matrix vanishes at and beyond the radius `R₀`. -/
theorem matrix_eq_zero_of_le (h : Q.RadialDirichlet) {R₀ : ℝ} (hR : 0 < R₀) {ρ : ℝ}
    (hρ : R₀ ≤ ρ) (θ : ℝ) : Q.matrix R₀ ρ θ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, symmetricMatrixFromSix, Q.entry_eq_zero_of_le h hR _ hρ]

/-- With radial Dirichlet families the matrix is continuous in the radius and the polar
angle. -/
theorem continuous_matrix (h : Q.RadialDirichlet) {R₀ : ℝ} (hR : 0 < R₀) :
    Continuous (fun p : ℝ × ℝ ↦ Q.matrix R₀ p.1 p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> exact Q.continuous_entry h hR _

/-- **The matrix field on `ℝ³`**: the operator whose matrix in the spherical frame at `x` is
`Q.matrix` at the radius and the polar angle of `x`. -/
def operator (R₀ : ℝ) (x : ℝ^3) : ℝ^3 →L[ℝ] ℝ^3 :=
  matrixInFrame (polarAngle x) (azimuthalAngle x) (Q.matrix R₀ ‖x‖ (polarAngle x))

/-- The operator is self-adjoint at every point. -/
theorem isSelfAdjoint_operator (R₀ : ℝ) (x : ℝ^3) : IsSelfAdjoint (Q.operator R₀ x) :=
  isSelfAdjoint_matrixInFrame _ _ (Q.isSymm_matrix _ _ _)

/-- With radial Dirichlet families the operator vanishes at and beyond the radius `R₀`: the
field is supported in the closed ball. -/
theorem operator_eq_zero_of_le (h : Q.RadialDirichlet) {R₀ : ℝ} (hR : 0 < R₀) {x : ℝ^3}
    (hx : R₀ ≤ ‖x‖) : Q.operator R₀ x = 0 := by
  simp only [operator, Q.matrix_eq_zero_of_le h hR hx, matrixInFrame, map_zero]

/-- The sum of the budgets over the nine entries of the matrix. -/
def operatorBudget : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, symmetricMatrixFromSix Q.entryBudget i j

/-- The operator norm is at most the budget, at every point. -/
theorem norm_operator_le (R₀ : ℝ) (x : ℝ^3) : ‖Q.operator R₀ x‖ ≤ Q.operatorBudget := by
  refine (norm_matrixInFrame_le_sum _ _ _).trans
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
  fin_cases i <;> fin_cases j <;> exact Q.abs_entry_le _ _ _ _

/-- With radial Dirichlet families the operator field is measurable. -/
theorem measurable_operator (h : Q.RadialDirichlet) {R₀ : ℝ} (hR : 0 < R₀) :
    Measurable (Q.operator R₀) := by
  have hangle : Measurable (fun x : ℝ^3 ↦ (polarAngle x, azimuthalAngle x)) :=
    measurable_polarAngle.prodMk measurable_azimuthalAngle
  have hmatrix : Measurable (fun x : ℝ^3 ↦ Q.matrix R₀ ‖x‖ (polarAngle x)) :=
    (Q.continuous_matrix h hR).measurable.comp (measurable_norm.prodMk measurable_polarAngle)
  exact (continuous_matrixInFrame.measurable.comp (hangle.prodMk hmatrix) :
    Measurable ((fun p : (ℝ × ℝ) × Matrix (Fin 3) (Fin 3) ℝ ↦ matrixInFrame p.1.1 p.1.2 p.2) ∘
      fun x : ℝ^3 ↦ ((polarAngle x, azimuthalAngle x), Q.matrix R₀ ‖x‖ (polarAngle x))))

/-- With radial Dirichlet families the operator field is in every `Lᵖ(ℝ³)`: it is bounded and
supported in a ball. -/
theorem memLp_operator (h : Q.RadialDirichlet) {R₀ : ℝ} (hR : 0 < R₀) (p : ℝ≥0∞) :
    MemLp (Q.operator R₀) p volume := by
  have htop : MemLp (Q.operator R₀) ∞ volume :=
    memLp_top_of_bound (Q.measurable_operator h hR).aestronglyMeasurable Q.operatorBudget
      (Filter.Eventually.of_forall (Q.norm_operator_le R₀))
  refine MemLp.mono_exponent_of_measure_support_ne_top (s := Metric.closedBall (0 : ℝ^3) R₀)
    htop (fun x hx ↦ Q.operator_eq_zero_of_le h hR ?_)
    (isCompact_closedBall (0 : ℝ^3) R₀).measure_lt_top.ne le_top
  exact (not_le.mp (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)).le

/-! ### The March expansion of level 8 is an instance -/

/-- The expansion of level 8's `CompensationCoefficients`, whose bases are those of the authors'
March file: odd cosines in the radius for `11, 12, 22` and even sines for `13, 23, 33`; in the
angle `cos(2lθ)` on the diagonal, `sin((2l+2)θ)` for `12` and `23`, `sin((2l+1)θ)` for `13`. -/
def ofMarch (C : CompensationCoefficients M L) : Expansion M L where
  radial := ![.cosOdd, .cosOdd, .sinEven, .cosOdd, .sinEven, .sinEven]
  angular := ![.cosEven, .sinEven, .sinOdd, .cosEven, .sinEven, .cosEven]
  coefficient := C.coefficient

/-- The entries of the March expansion are level 8's `normalizedEntry`. -/
theorem ofMarch_normalizedEntry (C : CompensationCoefficients M L) (slot : Fin 6) (t θ : ℝ) :
    (ofMarch C).normalizedEntry slot t θ = C.normalizedEntry slot t θ := by
  fin_cases slot <;> rfl

/-- The March families all vanish at the outer end. -/
theorem radialDirichlet_ofMarch (C : CompensationCoefficients M L) :
    (ofMarch C).RadialDirichlet := by
  intro slot
  fin_cases slot <;> rfl

/-- **Level 8's compensation operator is the operator of its expansion** on the ball of radius
`32`: `CompensationCoefficients.cartesianOperator` is the case of `Expansion.operator` with the
March bases. -/
theorem ofMarch_operator (C : CompensationCoefficients M L) (x : ℝ^3) :
    (ofMarch C).operator 32 x = C.cartesianOperator x := by
  have hentry (slot : Fin 6) (ρ θ : ℝ) : (ofMarch C).entry 32 slot ρ θ =
      C.sphericalEntry slot ρ θ := by
    rw [entry, CompensationCoefficients.sphericalEntry, ofMarch_normalizedEntry,
      show Real.pi * ρ / (2 * 32) = Real.pi * ρ / 64 by ring]
  simp only [operator, matrix, hentry, CompensationCoefficients.cartesianOperator,
    CompensationCoefficients.sphericalMatrix]

end Expansion

end NavierStokes.Nonuniqueness.Exact
