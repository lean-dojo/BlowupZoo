/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.Expansion
public import NavierStokes.Nonuniqueness.Exact.Data.Compensation
import CAS.Numerics.Tactic

/-!
# The compensation matrix `Q` of the November data

## Motivation

The inequalities (4.70) to (4.72) and (6.1) of Hou, Wang and Yang (arXiv:2509.25116v3) are about
one matrix field `Q` on `ℝ³`, and the matrix (6.6) is built from it. Which field is it, exactly,
for the authors' data of November 2026, and does it have the properties that Section 6.1
(pp. 60-61) says the construction enforces?

## The idea

`approx_Q.mat` has six tables of 300 by 150 binary64 numbers, read by the authors' loader as the
coefficients of `cos((2m+1) π ρ / 64)` times an angular mode that depends on the entry. These
are the bases of the table on p. 61 with `M = 300`, `L = 150` and `R₀ = 32`. So `Q` is the field
of an `Expansion` whose coefficients are the exact values of the stored words. Everything the
paper says the bases enforce is then a statement about the four trigonometric families: the
radial family is even at `ρ = 0` and odd at `ρ = R₀`, and each angular family is even or odd at
`θ = 0` and at `θ = π/2`.

## Main results

All of them are about one example, the November `Q`; `lift_pos_and_zero` holds for all `c > 0`
and `R₀ > 0`.

* `compensation`, `Q`: the expansion and the field.
* `isSelfAdjoint_Q`, `Q_eq_zero_of_le`, `measurable_Q`, `norm_Q_le`, `memLp_Q`: symmetric,
  supported in the ball of radius `32`, measurable, bounded, in every `Lᵖ`.
* `compensation_dirichlet`, `compensation_neumann`, `compensation_radial_neumann`: the angular
  conditions of p. 61 and the radial Neumann condition at the centre.
* `compensation_matrix_neg`, `compensation_matrix_pi_sub`: the reflections `S(-θ) = D₀ S D₀` and
  `S(π - θ) = D₁ S D₁`.
* `lift_pos_and_zero`, `lift_value`: the lift `c cos(π ρ / (2 R₀))` is positive inside and zero
  on the sphere, and the stored size of the lift is `2.2 · 10⁻⁴` up to rounding.

## Relations

`Q` is `Expansion.operator` of the module `Expansion` for the tables of
`Data/Compensation.lean`. The March `Q` of level 8, `publishedCompensation`, is another
expansion (`Expansion.ofMarch`): its radial bases for `Q₁₃`, `Q₂₃`, `Q₃₃` are even sines and its
angular basis for `Q₂₃` is `sin((2l+2)θ)`, so the two tables cannot be read with each other's
bases. The statements (4.70), (4.71), (4.72) of Section 4.5.1 and the matrix (6.6) are about this
`Q`.

## What stays open

* `Q ⪰ 0` ((4.70)) and `‖λ_max(Q)‖_∞ ≤ 4.47` ((4.72)) are not proved here. They are
  `November.compensation_nonneg` and `November.compensation_le`
  (`ExactCert/Compensation/Instance.lean`). `Q_s + η₁ I + Q ⪰ 0` ((4.71), (6.1)) is not proved here
  either: it is `November.strain_compensation` (`ExactCert/Strain/InnerFinal.lean`).
* The iteration that produced `Q` (five rounds of Fejér smoothing with `η₀ = 0.19`, p. 61) is
  not part of the authors' repository at the commit of the data, and nothing here depends on
  it. The stored coefficients are read as containing the lift, as the authors' loader does; it
  is not added again, and no statement checks this reading.
* "These componentwise conditions do not, by themselves, enforce the additional smooth-axis
  relations `Q₂₃(ρ, 0) = 0` and `Q₂₂(ρ, 0) = Q₃₃(ρ, 0)`" (p. 61): so the Cartesian field need not
  be continuous on the axis, and no statement here is about the axis.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3), Section 6.1, pp. 60-61.
* The authors' data, `data/external/approx_Q.mat` at commit `1e20aa4` of
  <https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness>.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.SpectralProfile CAS.Numerics MeasureTheory
open scoped ENNReal

/-- The rows of the six tables of `approx_Q.mat`, in the order `11, 12, 13, 22, 23, 33` of the
entries. -/
def compensationRows : Fin 6 → ℕ → ℕ :=
  ![Data.Compensation.a11, Data.Compensation.a12, Data.Compensation.a13,
    Data.Compensation.a22, Data.Compensation.a23, Data.Compensation.a33]

/-- **The expansion of the November `Q`** (Section 6.1 of v3, pp. 60-61): `M = 300` radial modes
`cos((2m+1) π ρ / 64)` for all six entries, `L = 150` angular modes `cos(2lθ)` for `Q₁₁`, `Q₂₂`,
`Q₃₃`, `sin((2l+2)θ)` for `Q₁₂`, `sin((2l+1)θ)` for `Q₁₃` and `cos((2l+1)θ)` for `Q₂₃`, with
`m`, `l` counted from `0`, and the exact values of the stored binary64 words as coefficients. The
diagonal lift of Section 6.1 is read as already in the stored coefficients, as the authors'
loader does, and is not added again. -/
def compensation : Expansion 300 150 where
  radial _ := .cosOdd
  angular := ![.cosEven, .sinEven, .sinOdd, .cosEven, .cosOdd, .cosEven]
  coefficient slot m l := (Data.value (compensationRows slot) m l : ℚ)

/-- **The November compensation matrix `Q(x)`** as an operator on `ℝ³`: the field of
`compensation` on the ball of radius `R₀ = 32`, zero outside. -/
def Q (x : ℝ^3) : ℝ^3 →L[ℝ] ℝ^3 :=
  compensation.operator 32 x

/-- The radial modes of the November `Q` vanish at `ρ = R₀`: "the Dirichlet condition at
`ρ = R₀`" (p. 61). -/
theorem radialDirichlet_compensation : compensation.RadialDirichlet :=
  fun _ ↦ rfl

/-- `Q` is symmetric: `Q(x)` is self-adjoint at every point. -/
theorem isSelfAdjoint_Q (x : ℝ^3) : IsSelfAdjoint (Q x) :=
  compensation.isSelfAdjoint_operator 32 x

/-- **`Q` is supported in the ball of radius `32`** ("extend it by zero outside this ball",
p. 60): `Q(x) = 0` for `|x| ≥ 32`. -/
theorem Q_eq_zero_of_le {x : ℝ^3} (hx : 32 ≤ ‖x‖) : Q x = 0 :=
  compensation.operator_eq_zero_of_le radialDirichlet_compensation (by norm_num) hx

/-- `Q` is a measurable field. -/
theorem measurable_Q : Measurable Q :=
  compensation.measurable_operator radialDirichlet_compensation (by norm_num)

/-- `Q` is bounded, by the sum of the absolute values of its coefficients. -/
theorem norm_Q_le (x : ℝ^3) : ‖Q x‖ ≤ compensation.operatorBudget :=
  compensation.norm_operator_le 32 x

/-- `Q` is in every `Lᵖ(ℝ³)`. -/
theorem memLp_Q (p : ℝ≥0∞) : MemLp Q p volume :=
  compensation.memLp_operator radialDirichlet_compensation (by norm_num) p

/-- **The angular conditions of p. 61**: "`Q₁₂ = Q₁₃ = 0` at `θ = 0`, while `Q₁₂ = Q₂₃ = 0` at
`θ = π/2`", at every radius. -/
theorem compensation_dirichlet (t : ℝ) :
    compensation.normalizedEntry 1 t 0 = 0 ∧ compensation.normalizedEntry 2 t 0 = 0 ∧
      compensation.normalizedEntry 1 t (Real.pi / 2) = 0 ∧
      compensation.normalizedEntry 4 t (Real.pi / 2) = 0 :=
  ⟨compensation.normalizedEntry_zero_of_signZero rfl t,
    compensation.normalizedEntry_zero_of_signZero rfl t,
    compensation.normalizedEntry_pi_div_two_of_signEnd rfl t,
    compensation.normalizedEntry_pi_div_two_of_signEnd rfl t⟩

/-- **"The remaining components satisfy the corresponding angular Neumann conditions"** (p. 61):
at `θ = 0` the derivative in `θ` of `Q₁₁`, `Q₂₂`, `Q₂₃`, `Q₃₃` vanishes, and at `θ = π/2` that of
`Q₁₁`, `Q₁₃`, `Q₂₂`, `Q₃₃`. -/
theorem compensation_neumann (t : ℝ) :
    (∀ slot ∈ ({0, 3, 4, 5} : Finset (Fin 6)), deriv (compensation.normalizedEntry slot t) 0 = 0) ∧
      ∀ slot ∈ ({0, 2, 3, 5} : Finset (Fin 6)),
        deriv (compensation.normalizedEntry slot t) (Real.pi / 2) = 0 := by
  constructor
  · intro slot hslot
    refine compensation.deriv_normalizedEntry_zero_of_signZero ?_ t
    fin_cases slot <;> first | rfl | simp at hslot
  · intro slot hslot
    refine compensation.deriv_normalizedEntry_pi_div_two_of_signEnd ?_ t
    fin_cases slot <;> first | rfl | simp at hslot

/-- **The radial Neumann condition at `ρ = 0`** (p. 61), for every entry and every angle. -/
theorem compensation_radial_neumann (slot : Fin 6) (θ : ℝ) :
    deriv (fun t ↦ compensation.normalizedEntry slot t θ) 0 = 0 :=
  compensation.deriv_normalizedEntry_radial_zero_of_signZero rfl θ

/-- **The reflection at the axis**: `S(-θ) = D₀ S(θ) D₀` with `D₀ = diag(1, -1, -1)` for the
matrix `S` of the six entries. -/
theorem compensation_matrix_neg (ρ θ : ℝ) (i j : Fin 3) :
    compensation.matrix 32 ρ (-θ) i j =
      (![1, -1, -1] : Fin 3 → ℝ) i * (![1, -1, -1] : Fin 3 → ℝ) j *
        compensation.matrix 32 ρ θ i j := by
  simp only [Expansion.matrix, symmetricMatrixFromSix, compensation.entry_neg]
  fin_cases i <;> fin_cases j <;> simp [compensation, TrigFamily.signZero]

/-- **The reflection at the equator**: `S(π - θ) = D₁ S(θ) D₁` with `D₁ = diag(1, -1, 1)`. -/
theorem compensation_matrix_pi_sub (ρ θ : ℝ) (i j : Fin 3) :
    compensation.matrix 32 ρ (Real.pi - θ) i j =
      (![1, -1, 1] : Fin 3 → ℝ) i * (![1, -1, 1] : Fin 3 → ℝ) j *
        compensation.matrix 32 ρ θ i j := by
  simp only [Expansion.matrix, symmetricMatrixFromSix, compensation.entry_pi_sub]
  fin_cases i <;> fin_cases j <;> simp [compensation, TrigFamily.signEnd]

/-- **The diagonal lift of Section 6.1** (p. 61), `c cos(π ρ / (2 R₀))` with `c > 0`: "This
correction is positive in the interior and vanishes at `ρ = R₀`". -/
theorem lift_pos_and_zero {c R₀ : ℝ} (hc : 0 < c) (hR : 0 < R₀) :
    (∀ ρ, 0 ≤ ρ → ρ < R₀ → 0 < c * Real.cos (Real.pi * ρ / (2 * R₀))) ∧
      c * Real.cos (Real.pi * R₀ / (2 * R₀)) = 0 := by
  refine ⟨fun ρ hρ hlt ↦ mul_pos hc (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩), ?_⟩
  · have : 0 ≤ Real.pi * ρ / (2 * R₀) := by positivity
    linarith [Real.pi_pos]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  · rw [show Real.pi * R₀ / (2 * R₀) = Real.pi / 2 by field_simp, Real.cos_pi_div_two, mul_zero]

/-- The size of the lift stored in `approx_Q.mat` is within `10⁻¹⁹` of `2.2 · 10⁻⁴`, that is
of `22 / 100000`. -/
theorem lift_value :
    |(binary64DyadicValue Data.Compensation.lift : ℚ) - 22 / 100000| < 1 / 10 ^ 19 := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
