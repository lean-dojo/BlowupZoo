/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Setting
public import NavierStokes.Nonuniqueness.Exact.Compensation.November
public import NavierStokes.Nonuniqueness.Exact.Candidates.Profile
public import NavierStokes.Nonuniqueness.Exact.Data.BallEigenpairs
public import NavierStokes.Nonuniqueness.Exact.Data.Samples

/-!
# The finite-rank setting of the November data: (4.70) to (4.76) as statements

## Motivation

Section 4.5.1 of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 42-43) lists seven bounds about the
matrix `Q` and the finite-rank approximation: (4.70) to (4.76). What do they say, exactly, about
the authors' data of November 2026, and which of them are proved?

## The idea

(4.70), (4.71) and (4.72) are pointwise inequalities for the field `Q` and the gradient of the
profile. Given (4.70) and (4.72), the spectral basis of each sector, the eigenvectors of
`eig.mat` and `Q` form a `FiniteRank.Setting`, and (4.73) to (4.76) are statements about this
setting: an approximation rate, a bound `K₆` on the complement of the retained modes, and the
two defects `ε₃`, `ε₄`. The rate is proved from the tail bound of the spectral basis. The other
three need the matrices of (6.6); they are stated here and proved in
`ExactCert/Capture/Final.lean`.

The coordinates of `eig.mat` refer to the raw modes of the authors' code in its packing: in each
sector the poloidal modes first, then the toroidal ones, by degree and then by root, with `e_z`
first in the odd sector. This is the order of level 8's `evenMode` and `oddMode`. The toroidal
raw modes are minus the paper's, which the table records as a sign.

## Main results

All of them are about one example, the November data.

* `CompensationNonneg`, `StrainCompensation`, `CompensationLe`: the statements (4.70), (4.71) =
  (6.1) and (4.72).
* `QBall`, `evenEigenTable`, `oddEigenTable`: `Q` on the ball, and the retained eigenpairs.
* `evenSetting`, `oddSetting`: the settings of Section 4.2.1 for `U` and `v`, given (4.70) and
  (4.72).
* `evenSetting_isApproximationRate`, `oddSetting_isApproximationRate`: `K₅ ≤ 4.47 · 0.1024` in
  these settings, from the hypotheses (4.70) and (4.72). The part without a hypothesis is
  `EigenTable.setting_isApproximationRate`. Both hypotheses are theorems of
  `ExactCert/Compensation/Instance.lean`, which states the two rates without them
  (`November.evenSetting_rate`, `November.oddSetting_rate`).
* `EvenCaptureLe`, `OddCaptureLe`, `GramErrorsLe`: the statements (4.74), (4.75) and (4.76).

## Relations

The settings are `EigenTable.setting` of the module `Setting` for `evenSpectralData`,
`oddSpectralData`, the tables of `Data/BallEigenpairs.lean` and `November.Q` of
`Compensation/November.lean`. `Lemmas.lean` of `Exact/FiniteRank/` proves Lemmas 1 to 3 for every
setting, so with (4.70), (4.72), (4.74) to (4.76) they hold for the November data. The profile
in (4.71) is `November.profile` of `Candidates/Profile.lean`.

## What stays open

* (4.70), (4.71), (4.72), (4.74), (4.75) and (4.76) are statements here, not theorems. (4.70)
  and (4.72) are proved in `ExactCert/Compensation/Instance.lean`, by the estimate of Section 7.4
  on 32 radial bands. (4.71) is proved in `ExactCert/Strain/InnerFinal.lean`
  (`November.strain_compensation`); `Compensation/Fluid.lean` reduces it to two bounds. (4.74),
  (4.75) and (4.76) are proved, given (4.70) and (4.72), in `ExactCert/Capture/Final.lean`: the
  first two from enclosures of the 1257 by 1257 and 1260 by 1260 matrices of (6.6) and an `LDLᵀ`
  test (p. 33), the third from the Gram test and the residual test of the stored eigenvectors on the
  same matrices, with the remainder constants of the rate classes and a narrower table of the
  energies.
* The packing order, the normalization and the sign of the toroidal rows of `eig.mat` were
  checked in floating point, outside Lean (`Computation/Exact/check-eig-conventions.py`,
  `check-q-matrix.py`): `Vᵀ B V` is the identity to `1.5·10⁻¹⁴`, and with the matrix `A` of the
  November `Q` the stored pairs solve `A v = λ̄ B v` to `10⁻¹²`. If the order or a sign were
  different, (4.74) to (4.76) would be false statements, not wrong theorems. The reductions of
  the three statements to finite matrix inequalities are in the module `MatrixProblem`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): (4.70) to (4.76), pp. 42-43;
  Section 6.3, pp. 63-64.
* The authors' data and notes at commit `1e20aa4` of
  <https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness>: `data/external/eig.mat`,
  `docs/technical_notes/bessel_basis.md`, `docs/technical_notes/finite_rank_assembly.md`.
-/

@[expose] public noncomputable section

open MeasureTheory PDE.Fluid.Stokes.Ball NavierStokes.Nonuniqueness.Ball
open scoped ENNReal RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

/-! ### The three inequalities about `Q` -/

/-- **The statement (4.70)**, p. 42: `Q ⪰ 0`, at every point. -/
def CompensationNonneg : Prop :=
  ∀ x v : ℝ^3, 0 ≤ ⟪Q x v, v⟫

/-- **The statement (4.71)**, p. 42, which is (6.1), p. 60: `(∇Ū + ∇ᵀŪ)/2 + η₁ I + Q ⪰ 0` with
`η₁ = 0.1909`, at every point `x ≠ 0`. The quadratic form of the symmetric part of `∇Ū` is that
of `∇Ū`. -/
def StrainCompensation : Prop :=
  ∀ x : ℝ^3, x ≠ 0 → ∀ v : ℝ^3,
    -(eta1 * ‖v‖ ^ 2) ≤ ⟪fderiv ℝ profile.cartesianVelocity x v + Q x v, v⟫

/-- **The statement (4.72)**, p. 42: `‖λ_max(Q)‖_{L^∞} ≤ 4.47`, that is
`⟪Q(x) v, v⟫ ≤ 4.47 |v|²` at every point. -/
def CompensationLe : Prop :=
  ∀ x v : ℝ^3, ⟪Q x v, v⟫ ≤ 447 / 100 * ‖v‖ ^ 2

/-- The November `Q` on the ball `Ω = B(0, 32)` as an element of `L∞(Ω)`. -/
def QBall : Lp (ℝ^3 →L[ℝ] ℝ^3) ∞ (volume.restrict (Metric.ball (0 : ℝ^3) 32)) :=
  ((memLp_Q ∞).restrict (Metric.ball (0 : ℝ^3) 32)).toLp Q

/-- The class `QBall` is `Q` almost everywhere on the ball. -/
theorem QBall_ae :
    (QBall : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] Q :=
  MemLp.coeFn_toLp _

/-- `QBall` is self-adjoint almost everywhere. -/
theorem QBall_symm : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v w : ℝ^3,
    ⟪QBall x v, w⟫ = ⟪v, QBall x w⟫ := by
  filter_upwards [QBall_ae] with x hx v w
  rw [hx]
  simpa only [ContinuousLinearMap.coe_coe] using (isSelfAdjoint_Q x).isSymmetric v w

/-! ### The retained eigenpairs of `eig.mat` -/

/-- **The retained even eigenpairs** of `eig.mat`: 18 eigenvalues and the coordinates of the
eigenfunctions on the 1257 raw modes of the authors' code. A raw mode is the basis function,
except that the authors' toroidal modes are minus the paper's (their note on the Bessel basis,
Section 6.2). -/
def evenEigenTable : Ball.EigenTable Ball.evenSpectralData 18 where
  sign p := if (evenMode p).kind = .azimuthal then -1 else 1
  sign_ne_zero p := by split_ifs <;> norm_num
  coeff p j := (Data.value Data.BallEigenpairs.evenVectors p j : ℚ)
  eigenvalue j := (Data.value Data.BallEigenpairs.evenValues 0 j : ℚ)
  eigenvalue_ne_zero j := by
    have h : (0 : ℚ) < Data.value Data.BallEigenpairs.evenValues 0 j :=
      lt_of_lt_of_le (by norm_num) (Data.Samples.evenValues_ge j)
    exact_mod_cast h.ne'

/-- **The retained odd eigenpairs** of `eig.mat`: 25 eigenvalues and the coordinates of the
eigenfunctions on the 1260 raw modes, `e_z` first. -/
def oddEigenTable : Ball.EigenTable Ball.oddSpectralData 25 where
  sign p := if (oddMode p).kind = .azimuthal then -1 else 1
  sign_ne_zero p := by split_ifs <;> norm_num
  coeff p j := (Data.value Data.BallEigenpairs.oddVectors p j : ℚ)
  eigenvalue j := (Data.value Data.BallEigenpairs.oddValues 0 j : ℚ)
  eigenvalue_ne_zero j := by
    have h : (0 : ℚ) < Data.value Data.BallEigenpairs.oddValues 0 j :=
      lt_of_lt_of_le (by norm_num) (Data.Samples.oddValues_ge j)
    exact_mod_cast h.ne'

/-! ### The two settings -/

/-- **The setting of Section 4.2.1 for `U`** (the even sector), given (4.70) and (4.72): the
1257 raw modes on `Ω = B(0, 32)`, the 18 retained eigenpairs of `eig.mat`, the November `Q`, the
weight `η₂ = 0.005` and `‖λ_max(Q)‖_∞ ≤ 4.47`. -/
def evenSetting (h70 : CompensationNonneg) (h72 : CompensationLe) :
    FiniteRank.Setting (sectorSubmodule 32 false) 1257 18 :=
  evenEigenTable.setting QBall QBall_symm
    (QBall_ae.mono fun x hx v ↦ by rw [hx]; exact h70 x v) (Λ := 447 / 100) (by norm_num)
    (QBall_ae.mono fun x hx v ↦ by rw [hx]; exact h72 x v) (η := eta2) (by norm_num [eta2])

/-- **The setting of Section 4.2.1 for `v`** (the odd sector), given (4.70) and (4.72): the 1260
raw modes, the 25 retained eigenpairs of `eig.mat`, the November `Q`, `η₂ = 0.005` and
`‖λ_max(Q)‖_∞ ≤ 4.47`. -/
def oddSetting (h70 : CompensationNonneg) (h72 : CompensationLe) :
    FiniteRank.Setting (sectorSubmodule 32 true) 1260 25 :=
  oddEigenTable.setting QBall QBall_symm
    (QBall_ae.mono fun x hx v ↦ by rw [hx]; exact h70 x v) (Λ := 447 / 100) (by norm_num)
    (QBall_ae.mono fun x hx v ↦ by rw [hx]; exact h72 x v) (η := eta2) (by norm_num [eta2])

/-- **`K₅^U ≤ 4.47 · 0.1024`, given (4.70) and (4.72)** (p. 63, with (4.73)): in the even setting,
`4.47 · 0.1024` is an upper bound of the approximation rate (4.17). -/
theorem evenSetting_isApproximationRate (h70 : CompensationNonneg) (h72 : CompensationLe) :
    (evenSetting h70 h72).IsApproximationRate (447 / 100 * (1024 / 10000)) := by
  intro u hu
  refine (evenEigenTable.setting_isApproximationRate QBall QBall_symm _ _ _ _ u hu).trans
    (mul_le_mul_of_nonneg_right ?_ ((evenSetting h70 h72).energy_nonneg u))
  norm_num [eta2]

/-- **`K₅^v ≤ 4.47 · 0.1024`, given (4.70) and (4.72)** (p. 63, with (4.73)): in the odd setting,
`4.47 · 0.1024` is an upper bound of the approximation rate (4.17). -/
theorem oddSetting_isApproximationRate (h70 : CompensationNonneg) (h72 : CompensationLe) :
    (oddSetting h70 h72).IsApproximationRate (447 / 100 * (1024 / 10000)) := by
  intro u hu
  refine (oddEigenTable.setting_isApproximationRate QBall QBall_symm _ _ _ _ u hu).trans
    (mul_le_mul_of_nonneg_right ?_ ((oddSetting h70 h72).energy_nonneg u))
  norm_num [eta2]

/-! ### The statements (4.74) to (4.76) -/

/-- **The statement (4.74)**, p. 43: `K₆^U ≤ 0.449`, that is, `0.449` is an upper bound of the
Rayleigh quotient (4.19) of `Q` on the `Q`-orthogonal complement of the 18 retained even modes
in `V_N`. -/
def EvenCaptureLe (h70 : CompensationNonneg) (h72 : CompensationLe) : Prop :=
  (evenSetting h70 h72).IsK6 (449 / 1000)

/-- **The statement (4.75)**, p. 43: `K₆^v ≤ 0.445`, for the 25 retained odd modes. -/
def OddCaptureLe (h70 : CompensationNonneg) (h72 : CompensationLe) : Prop :=
  (oddSetting h70 h72).IsK6 (445 / 1000)

/-- **The statement (4.76)**, p. 43: `ε₃^U, ε₄^U, ε₃^v, ε₄^v ≤ 2.8·10⁻⁷`, with `ε₃` of (4.16)
and `ε₄` of Lemma 2, and with `‖I - G_E‖_F < 1`, which the definition of `ε₄` assumes. -/
def GramErrorsLe (h70 : CompensationNonneg) (h72 : CompensationLe) : Prop :=
  ((evenSetting h70 h72).ε₃ ≤ 28 / 10 ^ 8 ∧ (evenSetting h70 h72).gramDefect < 1 ∧
      (evenSetting h70 h72).ε₄ ≤ 28 / 10 ^ 8) ∧
    (oddSetting h70 h72).ε₃ ≤ 28 / 10 ^ 8 ∧ (oddSetting h70 h72).gramDefect < 1 ∧
      (oddSetting h70 h72).ε₄ ≤ 28 / 10 ^ 8

end NavierStokes.Nonuniqueness.Exact.November
