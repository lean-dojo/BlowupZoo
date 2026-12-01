/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Common.Euclidean
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Spectral reconstruction of the published compensation matrix

The six stored entries are ordered `A11, A12, A13, A22, A23, A33` in the
spherical frame. Each entry has the two trigonometric boundary descriptors
used by `load_grad_U` in the pinned numerical source. The physical radial
argument is `π r / 64`, with the matrix set to zero outside radius `32`.
All radial modes vanish at the cutoff radius. The stored bound table is not
used as proof evidence for the compensation inequality.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3). Section 6.1: the construction of `Q`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open scoped BigOperators ContDiff

/-- The source's radial basis for the six symmetric matrix entries.
Rows `0,1,3` use odd cosines; rows `2,4,5` use positive even sines. -/
def compensationRadialMode (slot : Fin 6) (m : ℕ) (t : ℝ) : ℝ :=
  ![Real.cos ((2 * (m : ℝ) + 1) * t), Real.cos ((2 * (m : ℝ) + 1) * t),
    Real.sin ((2 * (m : ℝ) + 2) * t), Real.cos ((2 * (m : ℝ) + 1) * t),
    Real.sin ((2 * (m : ℝ) + 2) * t), Real.sin ((2 * (m : ℝ) + 2) * t)] slot

/-- The source's angular basis for the six symmetric matrix entries.
Diagonal entries use even cosines, `A12,A23` even sines, and `A13` odd sines. -/
def compensationAngularMode (slot : Fin 6) (l : ℕ) (θ : ℝ) : ℝ :=
  ![Real.cos (2 * (l : ℝ) * θ), Real.sin ((2 * (l : ℝ) + 2) * θ),
    Real.sin ((2 * (l : ℝ) + 1) * θ), Real.cos (2 * (l : ℝ) * θ),
    Real.sin ((2 * (l : ℝ) + 2) * θ), Real.cos (2 * (l : ℝ) * θ)] slot

/-- All source radial basis functions are smooth on the real line. -/
theorem contDiff_compensationRadialMode (slot : Fin 6) (m : ℕ) :
    ContDiff ℝ ∞ (compensationRadialMode slot m) := by
  change ContDiff ℝ ∞ (fun t ↦ compensationRadialMode slot m t)
  fin_cases slot <;> dsimp [compensationRadialMode] <;> fun_prop

/-- All source angular basis functions are smooth on the real line. -/
theorem contDiff_compensationAngularMode (slot : Fin 6) (l : ℕ) :
    ContDiff ℝ ∞ (compensationAngularMode slot l) := by
  change ContDiff ℝ ∞ (fun θ ↦ compensationAngularMode slot l θ)
  fin_cases slot <;> dsimp [compensationAngularMode] <;> fun_prop

/-- Each radial basis function has absolute value at most one. -/
theorem abs_compensationRadialMode_le_one (slot : Fin 6) (m : ℕ) (t : ℝ) :
    |compensationRadialMode slot m t| ≤ 1 := by
  fin_cases slot <;> dsimp [compensationRadialMode]
  all_goals first | exact Real.abs_cos_le_one _ | exact Real.abs_sin_le_one _

/-- Each angular basis function has absolute value at most one. -/
theorem abs_compensationAngularMode_le_one (slot : Fin 6) (l : ℕ) (θ : ℝ) :
    |compensationAngularMode slot l θ| ≤ 1 := by
  fin_cases slot <;> dsimp [compensationAngularMode]
  all_goals first | exact Real.abs_cos_le_one _ | exact Real.abs_sin_le_one _

/-- Every radial basis function vanishes at the source's outer spectral endpoint. -/
theorem compensationRadialMode_pi_div_two (slot : Fin 6) (m : ℕ) :
    compensationRadialMode slot m (Real.pi / 2) = 0 := by
  have hodd : (2 * (m : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 + m * Real.pi := by ring
  have heven : (2 * (m : ℝ) + 2) * (Real.pi / 2) = (m + 1 : ℕ) * Real.pi := by
    push_cast
    ring
  fin_cases slot <;> dsimp [compensationRadialMode] <;>
    simp only [hodd, heven, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two,
      mul_zero, Real.sin_nat_mul_pi]

/-- Finite exact frequency coefficients for all six independent compensation entries. -/
structure CompensationCoefficients (M L : ℕ) where
  /-- Radial row, angular column, and entry order agree with the source arrays. -/
  coefficient : Fin 6 → Fin M → Fin L → ℝ

/-- The exact two-variable finite trigonometric expansion of one stored entry. -/
def CompensationCoefficients.normalizedEntry {M L : ℕ} (Q : CompensationCoefficients M L)
    (slot : Fin 6) (t θ : ℝ) : ℝ :=
  ∑ m : Fin M, ∑ l : Fin L, Q.coefficient slot m l *
    compensationRadialMode slot m t * compensationAngularMode slot l θ

/-- Each represented entry is smooth in both spectral variables. -/
theorem CompensationCoefficients.contDiff_normalizedEntry {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Q.normalizedEntry slot p.1 p.2) := by
  apply ContDiff.sum
  intro m _
  apply ContDiff.sum
  intro l _
  exact (contDiff_const.mul
    ((contDiff_compensationRadialMode slot m).comp contDiff_fst)).mul
      ((contDiff_compensationAngularMode slot l).comp contDiff_snd)

/-- The finite absolute coefficient sum for one matrix entry. -/
def CompensationCoefficients.entryBudget {M L : ℕ} (Q : CompensationCoefficients M L)
    (slot : Fin 6) : ℝ := ∑ m : Fin M, ∑ l : Fin L, |Q.coefficient slot m l|

/-- An entry budget is nonnegative for all finite matrix shapes. -/
theorem CompensationCoefficients.entryBudget_nonneg {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) : 0 ≤ Q.entryBudget slot := by
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Absolute coefficient summation bounds the entire continuum expansion. -/
theorem CompensationCoefficients.abs_normalizedEntry_le {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (t θ : ℝ) :
    |Q.normalizedEntry slot t θ| ≤ Q.entryBudget slot := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (|Q.coefficient slot m l| * 1) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (abs_compensationRadialMode_le_one slot m t)
        (abs_nonneg _)) (abs_compensationAngularMode_le_one slot l θ)
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The represented entries vanish at the outer spectral endpoint for every angle. -/
theorem CompensationCoefficients.normalizedEntry_pi_div_two {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (θ : ℝ) :
    Q.normalizedEntry slot (Real.pi / 2) θ = 0 := by
  simp only [normalizedEntry, compensationRadialMode_pi_div_two, mul_zero, zero_mul,
    Finset.sum_const_zero]

/-- The physical entry uses the verified source radial coordinate and radius-32 cutoff. -/
def CompensationCoefficients.sphericalEntry {M L : ℕ} (Q : CompensationCoefficients M L)
    (slot : Fin 6) (r θ : ℝ) : ℝ :=
  if r ≤ 32 then Q.normalizedEntry slot (Real.pi * r / 64) θ else 0

/-- The physical compensation is exactly zero at and beyond radius 32. -/
theorem CompensationCoefficients.sphericalEntry_eq_zero_of_le {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) {r : ℝ} (hr : 32 ≤ r) (θ : ℝ) :
    Q.sphericalEntry slot r θ = 0 := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simpa only [sphericalEntry, le_refl, ite_true,
      show Real.pi * 32 / 64 = Real.pi / 2 by ring] using
      Q.normalizedEntry_pi_div_two slot θ
  · simp only [sphericalEntry, not_le.mpr h, ite_false]

/-- The cutoff preserves the whole-space coefficient bound. -/
theorem CompensationCoefficients.abs_sphericalEntry_le {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (r θ : ℝ) :
    |Q.sphericalEntry slot r θ| ≤ Q.entryBudget slot := by
  unfold sphericalEntry
  split
  · exact Q.abs_normalizedEntry_le slot _ θ
  · simpa only [abs_zero] using Q.entryBudget_nonneg slot

/-- Assemble the six independent entries into the source's symmetric matrix. -/
def symmetricMatrixFromSix (e : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![e 0, e 1, e 2; e 1, e 3, e 4; e 2, e 4, e 5]

/-- The source assembly is symmetric for arbitrary entry values. -/
theorem isSymm_symmetricMatrixFromSix (e : Fin 6 → ℝ) :
    (symmetricMatrixFromSix e).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The weights of the six entries in the quadratic form of `symmetricMatrixFromSix`: the
diagonal squares and twice the off-diagonal products. -/
def symmetricSixWeight (v : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![v 0 ^ 2, 2 * v 0 * v 1, 2 * v 0 * v 2, v 1 ^ 2, 2 * v 1 * v 2, v 2 ^ 2]

/-- The quadratic form of the assembled matrix is linear in the six entries. -/
theorem quadForm_symmetricMatrixFromSix_eq_sum (e : Fin 6 → ℝ) (v : Fin 3 → ℝ) :
    ∑ a, ∑ b, symmetricMatrixFromSix e a b * v a * v b = ∑ s, symmetricSixWeight v s * e s := by
  simp [symmetricMatrixFromSix, symmetricSixWeight, Fin.sum_univ_succ]
  ring

/-- The squared Frobenius norm of the assembled matrix counts the off-diagonal entries twice. -/
theorem sum_sq_symmetricMatrixFromSix (e : Fin 6 → ℝ) :
    ∑ a, ∑ b, symmetricMatrixFromSix e a b ^ 2 =
      e 0 ^ 2 + e 3 ^ 2 + e 5 ^ 2 + 2 * (e 1 ^ 2 + e 2 ^ 2 + e 4 ^ 2) := by
  simp [symmetricMatrixFromSix, Fin.sum_univ_succ]
  ring

/-- The compensation matrix in the spherical orthonormal frame. -/
def CompensationCoefficients.sphericalMatrix {M L : ℕ} (Q : CompensationCoefficients M L)
    (r θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  symmetricMatrixFromSix (fun slot ↦ Q.sphericalEntry slot r θ)

/-- The continuum reconstructed compensation matrix is exactly symmetric. -/
theorem CompensationCoefficients.isSymm_sphericalMatrix {M L : ℕ}
    (Q : CompensationCoefficients M L) (r θ : ℝ) : (Q.sphericalMatrix r θ).IsSymm :=
  isSymm_symmetricMatrixFromSix _

/-- The continuum matrix is exactly zero outside the published cutoff radius. -/
theorem CompensationCoefficients.sphericalMatrix_eq_zero_of_le {M L : ℕ}
    (Q : CompensationCoefficients M L) {r : ℝ} (hr : 32 ≤ r) (θ : ℝ) :
    Q.sphericalMatrix r θ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sphericalMatrix, symmetricMatrixFromSix, Q.sphericalEntry_eq_zero_of_le _ hr θ]

end NavierStokes.SpectralProfile
