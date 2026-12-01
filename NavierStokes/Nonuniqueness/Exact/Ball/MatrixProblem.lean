/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.NovemberSetting
public import NavierStokes.Nonuniqueness.Exact.FiniteRank.MatrixTests
public import Upstream.PDEAtlas.Analysis.Operator.FiniteRankCapture.MatrixProblem
public import NavierStokes.Nonuniqueness.Exact.Compensation.EntryQuadrature
public import NavierStokes.Nonuniqueness.Ball.RootBasisParameters
public import NavierStokes.Nonuniqueness.Ball.BasisNorms

/-!
# The matrix problem of Section 6.3, and (4.74) to (4.76) as finite matrix inequalities

## Motivation

Section 6.3 of arXiv:2509.25116v3 (pp. 63-64) normalizes the spectral basis in `H¹(Ω), η₂`,
forms the matrix `(A_Q)_{k,j} = ⟨ψ̃_k, Q ψ̃_j⟩_Ω` of (6.6) and solves `A_Q ψ = λ ψ` numerically.
The certified constants `K₆`, `ε₃`, `ε₄` of (4.74) to (4.76) are computed from this matrix and
the stored eigenvectors. Is the matrix problem the eigenvalue problem on `V_N` that the paper
writes, and which inequalities between the matrices prove the three displays as printed?

## The idea

The raw modes `b_k` are orthogonal in the energy, so `ψ̃_k = b_k / ‖b_k‖_{H¹,η}` is an
orthonormal family, the matrix of the energy on it is the identity, and testing the eigenvalue
problem with the `ψ̃_k` gives `A_Q c = λ c` for the coordinates `c`.

For the constants we keep the raw modes, as the authors' code does: `A = (⟨b_k, Q b_j⟩)`,
`B = diag(‖b_k‖²_{H¹,η})`, `C` the stored eigenvectors and `Λ̄` the stored eigenvalues. Then
`G_Q = Cᵀ A C`, `G_E = Cᵀ B C`, the residues have the coordinates `B⁻¹ (A C - B C Λ̄)`, and
the three constants are bounded by the finite expressions of `FiniteRank/MatrixTests.lean`.
The entries of `A` are integrals over the ball of `⟪Q ψ, ψ'⟫` for two Bessel fields, and the
entries of `B` are `(α_k / 32)² + η` times the squared `L²` norm of a Bessel field.

## Main results

For every spectral basis, table of eigenpairs and bounded matrix field (scope: all):

* `EigenTable.energyDiag`, `EigenTable.matrixQ`: the matrices `B` and `A` on the raw modes.
* `EigenTable.normalizedBasis`, `EigenTable.matrix66`: the basis `ψ̃_k` and the matrix of (6.6).
* `EigenTable.energy_normalizedBasis`: the `ψ̃_k` are orthonormal in `H¹(Ω), η`.
* `EigenTable.eigen_iff_matrix66`: the eigenvalue problem of Section 6.3 on `V_N` is
  `A_Q c = λ c`.
* `EigenTable.setting_isK6_of_center`, `setting_ε₃_le_of_frobenius`,
  `setting_gramDefect_le_of_frobenius`, `setting_ε₄_le_of_frobenius`: the constants of the
  setting from `A`, `B`, `C`, `Λ̄`.

For the November data (one example):

* `November.evenEnergyDiag_eq`, `oddEnergyDiag_eq`, `evenEnergyDiag_norm_mem`,
  `oddEnergyDiag_norm_mem`, `oddEnergyDiag_zero`: the diagonal of `B`, with the squared norms of
  the basis functions in level 8's intervals for every rational interval around the root.
  `Ball/EnergyTable.lean` gives explicit numbers from level 8's tables.
* `November.evenMatrixQ_apply`, `November.oddMatrixQ_apply`: the entries of `A` as integrals of
  the November `Q` against two Bessel fields.
* `November.evenMatrixQ_apply_radial`, `November.oddMatrixQ_apply_radial`: the entries as
  `2π ∫₀³²` of a radial function, with the angular integrals taken first.
* `November.angularIntegral_eq_compensationAngularIntegral`: for five of the six entries of `Q`
  the angular integrals are those of level 8's March matrix. `Ball/AngularTable.lean` reads
  them from level 8's table.
* `November.angularIntegral_azimuthal_one`: one angular integral, `4/3`, by the closed form.
* `November.abs_evenMatrixQ_sub_composite_le`, `November.abs_oddMatrixQ_sub_composite_le`: an
  entry is within `2π (3/2800) · 32 · h⁸ C` of the composite seven-point rule of Section 7.2,
  for a bound `C` of the eighth derivative of its radial function.
* `November.abs_evenMatrixQ_sub_composite_le_bound`, `abs_oddMatrixQ_sub_composite_le_bound`:
  the same with `C` in closed form, with no hypothesis.
* `November.even_capture_le_of_center`, `November.odd_capture_le_of_center`: (4.74) and (4.75) from
  the test of p. 33.
* `November.gram_errors_le_of_frobenius`: (4.76) from six finite sums.

## Relations

`eigen_iff_matrix66` is `PDE.Analysis.Operator.forall_form_eq_iff_formMatrix_mulVec_eq`. The
certificate lemmas are `FiniteRank.Setting.isK6_of_center`, `ε₃_le_of_frobenius`,
`gramDefect_le_of_frobenius`, `energy_residue_eq` and `ε₄_le` for `EigenTable.setting`, whose
basis is orthogonal in the energy (`EigenTable.energy_basis_of_ne`) and whose residues lie in
`V_N` (`EigenTable.setting_residue_mem`). The matrix inequalities themselves are the business of
`Numerics/Matrix.lean` (`k6_test_of_ldltRowCheck` for the centre). The basis functions are level
8's, so the squared norms in `B` are enclosed by level 8's `basisNormEnclosure`
(`integral_ball_norm_sq_besselBasis_mem`) with its root enclosures (`evenRoot_spec`).

## What stays open

* (4.70) and (4.72), which the three statements take as arguments, are theorems of
  `ExactCert/Compensation/Instance.lean` (`November.compensation_nonneg`,
  `November.compensation_le`). Given them, (4.74) and (4.75) are proved in
  `ExactCert/Capture/Final.lean` (`even_capture_le`, `odd_capture_le`): the hypotheses of
  `even_capture_le_of_center` and `odd_capture_le_of_center` hold with the deflated matrix as its
  own centre, from the enclosures of the entries of `A` in `Ball/PairingTable.lean`. The six sums of
  `gram_errors_le_of_frobenius` are proved too, so (4.76) holds given (4.70) and (4.72)
  (`gram_errors_le` in `ExactCert/Capture/Final.lean`): the two Gram defects
  (`evenGramDefect_sq_le`, `oddGramDefect_sq_le`) and the four sums behind `ε₃` and `ε₄`
  (`evenGramSum_le`, `evenResidueSum_le`, `oddGramSum_le`, `oddResidueSum_le` in
  `ExactCert/Capture/Even/Sums.lean`, `Odd/Sums.lean`), from the entries of `A` with the remainder
  constants of the rate classes and the diagonal of `B` to ten digits (`ExactCert/BallNorms/`).
* The seven-point rule of Section 7.2 is in Lean with its remainder in closed form
  (`abs_evenMatrixQ_sub_composite_le_bound`), but the values of the remainder bounds and the
  values at the radial nodes are not computed: the certificate of `A` uses level 8's rule on
  `768` nodes.
* "all eigenvalues `λ ≥ 0.45`", `λ^U_19 ≈ 0.449` and `λ^v_26 ≈ 0.444` (p. 64) are not stated
  here: they describe the numerical solution and are not used by the proof. In max-min form
  they are proved in `ExactCert/Capture/Final.lean` (`exists_even_rayleigh_ge`,
  `exists_even_rayleigh_le`, `exists_even_next_rayleigh_ge` and the odd twins), the next
  eigenvalues as the enclosures `[0.4485, 0.449]` and `[0.4435, 0.445]`. The second contains
  numbers that round to `0.445`: a bound below `0.4445` from above is not proved.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Section 6.3 and (6.6), pp. 63-64;
  the display before Lemma 3, p. 33; (4.74) to (4.76), p. 43.
-/

@[expose] public noncomputable section

open MeasureTheory PDE.Fluid.Stokes.Ball PDE.Analysis.Operator PDE.Analysis.Matrix
open scoped ENNReal RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Exact.Ball

namespace EigenTable

variable {odd : Bool} {D : SpectralData odd} {m : ℕ} (T : EigenTable D m)

/-! ### The matrices on the raw modes -/

/-- The diagonal of the energy matrix `B`: the squared norm `‖b_k‖²_{H¹(Ω),η}` of a raw
mode. -/
def energyDiag (η : ℝ) (k : Fin D.N) : ℝ :=
  sectorEnergyForm 32 η odd (T.basis k) (T.basis k)

/-- The energy of a raw mode is positive, for a positive weight. -/
theorem energyDiag_pos {η : ℝ} (hη : 0 < η) (k : Fin D.N) : 0 < T.energyDiag η k :=
  lt_of_le_of_ne (sectorEnergyForm_self_nonneg hη.le _) (T.energy_basis_self_ne_zero hη k).symm

/-- The energy of a raw mode is `(λ_k + η) ‖b_k‖²_{L²(Ω)}`. -/
theorem energyDiag_eq (η : ℝ) (k : Fin D.N) :
    T.energyDiag η k = (D.eigenvalue k + η) * ‖sectorValue 32 odd (T.basis k)‖ ^ 2 := by
  rw [energyDiag, energy_basis, sectorMassForm_apply, real_inner_self_eq_norm_sq]

/-- **The energy matrix of the raw modes is diagonal** ("`ψ^{s,i}_k` are orthogonal in `L²(Ω)`
and `H¹(Ω)`", p. 63). -/
theorem formMatrix_energy (η : ℝ) :
    formMatrix (sectorEnergyForm 32 η odd) T.basis T.basis = Matrix.diagonal (T.energyDiag η) := by
  ext i k
  rw [formMatrix_apply, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h, energyDiag]
  · exact T.energy_basis_of_ne η h

variable (K : Lp (ℝ^3 →L[ℝ] ℝ^3) ∞ (volume.restrict (Metric.ball (0 : ℝ^3) 32)))

/-- The matrix `A = (⟨b_k, K b_j⟩_Ω)` of a matrix field `K` on the raw modes. -/
def matrixQ : Matrix (Fin D.N) (Fin D.N) ℝ :=
  formMatrix (sectorOperatorForm 32 odd K) T.basis T.basis

/-! ### The matrix (6.6) and the eigenvalue problem of Section 6.3 -/

/-- The basis function normalized in `H¹(Ω), η`: `ψ̃_k = b_k / ‖b_k‖_{H¹(Ω),η}` ("We normalize
them in `H¹(Ω), η₂` to obtain an orthonormal basis", p. 63). -/
def normalizedBasis (η : ℝ) (k : Fin D.N) : sectorSubmodule 32 odd :=
  (√(T.energyDiag η k))⁻¹ • T.basis k

/-- **The normalized basis is orthonormal in `H¹(Ω), η`.** -/
theorem energy_normalizedBasis {η : ℝ} (hη : 0 < η) (i k : Fin D.N) :
    sectorEnergyForm 32 η odd (T.normalizedBasis η i) (T.normalizedBasis η k) =
      if i = k then 1 else 0 := by
  rw [normalizedBasis, normalizedBasis, map_smul, map_smul, smul_apply,
    smul_eq_mul, smul_eq_mul]
  split_ifs with h
  · subst h
    change (√(T.energyDiag η i))⁻¹ * ((√(T.energyDiag η i))⁻¹ * T.energyDiag η i) = 1
    have hpos := T.energyDiag_pos hη i
    have hs : √(T.energyDiag η i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    nth_rewrite 3 [← Real.mul_self_sqrt hpos.le]
    field_simp
  · rw [T.energy_basis_of_ne η h, mul_zero, mul_zero]

/-- **The matrix of (6.6)**, p. 63: `(A_Q)_{k,j} = ⟨ψ̃_k, K ψ̃_j⟩_Ω` on the basis normalized in
`H¹(Ω), η`. -/
def matrix66 (η : ℝ) : Matrix (Fin D.N) (Fin D.N) ℝ :=
  formMatrix (sectorOperatorForm 32 odd K) (T.normalizedBasis η) (T.normalizedBasis η)

/-- The matrix of (6.6) is the matrix on the raw modes, scaled:
`(A_Q)_{k,j} = A_{k,j} / (‖b_k‖_{H¹,η} ‖b_j‖_{H¹,η})`. -/
theorem matrix66_apply (η : ℝ) (k j : Fin D.N) :
    T.matrix66 K η k j = T.matrixQ K k j / (√(T.energyDiag η k) * √(T.energyDiag η j)) := by
  rw [matrix66, matrixQ, formMatrix_apply, formMatrix_apply, normalizedBasis, normalizedBasis,
    map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, div_eq_mul_inv,
    mul_inv]
  ring

/-- **The eigenvalue problem of Section 6.3 is the matrix problem** (pp. 63-64). For
coordinates `c` in the normalized basis and a number `lam`, the field `ψ^Q = ∑ₖ cₖ ψ̃ₖ` satisfies

`⟨ψ, K ψ^Q⟩_Ω = lam ⟨ψ, ψ^Q⟩_{H¹(Ω),η}` for every `ψ ∈ V_N`

if and only if `A_Q c = lam c` for the matrix `A_Q` of (6.6). -/
theorem eigen_iff_matrix66 {η : ℝ} (hη : 0 < η) (c : Fin D.N → ℝ) (lam : ℝ) :
    (∀ ψ ∈ Submodule.span ℝ (Set.range (T.normalizedBasis η)),
        sectorOperatorForm 32 odd K ψ (∑ k, c k • T.normalizedBasis η k) =
          lam * sectorEnergyForm 32 η odd ψ (∑ k, c k • T.normalizedBasis η k)) ↔
      T.matrix66 K η *ᵥ c = lam • c :=
  forall_form_eq_iff_formMatrix_mulVec_eq (sectorEnergyForm 32 η odd)
    (sectorOperatorForm 32 odd K) (T.normalizedBasis η) (T.energy_normalizedBasis hη) c lam

/-- The normalized basis spans `V_N`. -/
theorem span_normalizedBasis {η : ℝ} (hη : 0 < η) :
    Submodule.span ℝ (Set.range (T.normalizedBasis η)) = Submodule.span ℝ (Set.range T.basis) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rintro _ ⟨k, rfl⟩
    have hs : √(T.energyDiag η k) ≠ 0 := (Real.sqrt_pos.mpr (T.energyDiag_pos hη k)).ne'
    have h : T.basis k = √(T.energyDiag η k) • T.normalizedBasis η k := by
      rw [normalizedBasis, smul_smul, mul_inv_cancel₀ hs, one_smul]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-! ### The constants of the setting from the matrices -/

section Certificates

variable (hsymm : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v w : ℝ^3,
    ⟪K x v, w⟫ = ⟪v, K x w⟫)
  (hnonneg : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3, 0 ≤ ⟪K x v, v⟫)
  {Λ : ℝ} (hΛ : 0 ≤ Λ)
  (hle : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3,
    ⟪K x v, v⟫ ≤ Λ * ‖v‖ ^ 2)
  {η : ℝ} (hη : 0 < η)

/-- **`K₆` of the setting from the test of p. 33**, with the matrices on the raw modes: a centre
`S₀` with `margin |x|² ≤ xᵀ S₀ x` and a residue of `K₆ B - A + (A C) Λ̄⁻¹ (A C)ᵀ - S₀` at most
`margin` give (4.19) with `K₆`. -/
theorem setting_isK6_of_center {K₆ : ℝ} {S₀ : Matrix (Fin D.N) (Fin D.N) ℝ}
    {margin residue : ℝ} (hcenter : ∀ x : Fin D.N → ℝ, margin * (x ⬝ᵥ x) ≤ x ⬝ᵥ S₀ *ᵥ x)
    (hresidue : ∀ x : Fin D.N → ℝ,
      |x ⬝ᵥ deflatedMatrix (T.matrixQ K) (Matrix.diagonal (T.energyDiag η)) (Matrix.of T.coeff)
          T.eigenvalue K₆ *ᵥ x - x ⬝ᵥ S₀ *ᵥ x| ≤ residue * (x ⬝ᵥ x))
    (hsmall : residue ≤ margin) : (T.setting K hsymm hnonneg hΛ hle hη).IsK6 K₆ := by
  rw [← T.formMatrix_energy η] at hresidue
  exact FiniteRank.Setting.isK6_of_center _ hcenter hresidue hsmall

/-- `G_Q = Cᵀ A C` for the setting. -/
theorem setting_GQ_apply (i j : Fin m) :
    (T.setting K hsymm hnonneg hΛ hle hη).GQ i j =
      (fun k ↦ T.coeff k i) ⬝ᵥ T.matrixQ K *ᵥ fun k ↦ T.coeff k j :=
  FiniteRank.Setting.GQ_apply _ i j

/-- `G_E = Cᵀ B C` for the setting, with the diagonal `B`. -/
theorem setting_GE_apply (i j : Fin m) :
    (T.setting K hsymm hnonneg hΛ hle hη).GE i j =
      ∑ k, T.energyDiag η k * T.coeff k i * T.coeff k j := by
  rw [FiniteRank.Setting.GE_apply]
  change (fun k ↦ T.coeff k i) ⬝ᵥ
    formMatrix (sectorEnergyForm 32 η odd) T.basis T.basis *ᵥ (fun k ↦ T.coeff k j) = _
  rw [T.formMatrix_energy η, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.mulVec_diagonal]
    ring

/-- **`ε₃` of the setting from a Frobenius sum** over `G_Q = Cᵀ A C`. -/
theorem setting_ε₃_le_of_frobenius (hev : ∀ j, 0 < T.eigenvalue j) {e : ℝ} (he : 0 ≤ e)
    (he1 : e < 1)
    (hF : ∑ i, ∑ j, (((fun k ↦ T.coeff k i) ⬝ᵥ T.matrixQ K *ᵥ fun k ↦ T.coeff k j) -
      if i = j then T.eigenvalue i else 0) ^ 2 / (T.eigenvalue i * T.eigenvalue j) ≤ e ^ 2) :
    (T.setting K hsymm hnonneg hΛ hle hη).ε₃ ≤ e := by
  refine FiniteRank.Setting.ε₃_le_of_frobenius _ hev he he1 (le_of_eq_of_le ?_ hF)
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [T.setting_GQ_apply K hsymm hnonneg hΛ hle hη i j]
    rfl

/-- **`‖I - G_E‖_F` of the setting from a finite sum** over `G_E = Cᵀ B C`. -/
theorem setting_gramDefect_le_of_frobenius {γ : ℝ} (hγ : 0 ≤ γ)
    (hF : ∑ i, ∑ j, ((∑ k, T.energyDiag η k * T.coeff k i * T.coeff k j) -
      if i = j then 1 else 0) ^ 2 ≤ γ ^ 2) :
    (T.setting K hsymm hnonneg hΛ hle hη).gramDefect ≤ γ := by
  refine FiniteRank.Setting.gramDefect_le_of_frobenius _ hγ (le_of_eq_of_le ?_ hF)
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [T.setting_GE_apply K hsymm hnonneg hΛ hle hη i j]

/-- **`ε₄` of the setting from a Frobenius sum.** With `P = A C - B C Λ̄`, that is
`P k j = (cⱼ A)ₖ - λ̄ⱼ B k k C k j`, the bound `∑ⱼₖ (P k j)² / B k k / λ̄ⱼ² ≤ ρ²` and
`‖I - G_E‖_F ≤ γ < 1` give `ε₄ ≤ ρ / √(1 - γ)`. -/
theorem setting_ε₄_le_of_frobenius {γ ρ : ℝ}
    (hγ : (T.setting K hsymm hnonneg hΛ hle hη).gramDefect ≤ γ) (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ)
    (hρ : ∑ j, (∑ k, (((fun p ↦ T.coeff p j) ᵥ* T.matrixQ K) k -
      T.eigenvalue j * (T.energyDiag η k * T.coeff k j)) ^ 2 / T.energyDiag η k) /
        T.eigenvalue j ^ 2 ≤ ρ ^ 2) :
    (T.setting K hsymm hnonneg hΛ hle hη).ε₄ ≤ ρ / √(1 - γ) := by
  refine FiniteRank.Setting.ε₄_le _ hγ hγ1 hρ0 (le_of_eq_of_le ?_ hρ)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [FiniteRank.Setting.energy_residue_eq _ (fun i k h ↦ T.energy_basis_of_ne η h)
    (T.energyDiag_pos hη) j (T.setting_residue_mem K hsymm hnonneg hΛ hle hη j)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  -- the pairings of a retained mode with a raw mode
  have hQ : sectorOperatorForm 32 odd K (capturedMode T.basis T.coeff j) (T.basis k) =
      ((fun p ↦ T.coeff p j) ᵥ* T.matrixQ K) k := by
    rw [capturedMode, form_sum_smul_left, Matrix.vecMul, dotProduct]
    rfl
  have hE : sectorEnergyForm 32 η odd (capturedMode T.basis T.coeff j) (T.basis k) =
      T.energyDiag η k * T.coeff k j := by
    rw [capturedMode, form_sum_smul_left, Finset.sum_eq_single k
      (fun i _ hi ↦ by rw [T.energy_basis_of_ne η hi, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ k) h), mul_comm]
    rfl
  change (sectorOperatorForm 32 odd K (capturedMode T.basis T.coeff j) (T.basis k) -
    T.eigenvalue j * sectorEnergyForm 32 η odd (capturedMode T.basis T.coeff j) (T.basis k)) ^ 2 /
      T.energyDiag η k = _
  rw [hQ, hE]

end Certificates

end EigenTable

end NavierStokes.Nonuniqueness.Exact.Ball

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball

/-! ### The matrices of the November data -/

/-- **The entries of the even matrix `A`** for the November `Q`: with the signs `σ_p` of the raw
modes, `A p q = σ_p σ_q ∫_{B(0,32)} ⟪Q(x) ψ_p(x), ψ_q(x)⟫ dx`, where `ψ_p` is the Bessel field of
the even coordinate `p` at its root. These are the integrals that a certificate of (4.74) and
(4.76) has to enclose. -/
theorem evenMatrixQ_apply (p q : Fin 1257) :
    evenEigenTable.matrixQ QBall p q = evenEigenTable.sign p * evenEigenTable.sign q *
      ∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪Q x (evenBasisFunction p (evenRoot p) x), evenBasisFunction q (evenRoot q) x⟫ := by
  have h : sectorOperatorForm 32 false QBall (evenBasisField p) (evenBasisField q) =
      ∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪Q x (evenBasisFunction p (evenRoot p) x), evenBasisFunction q (evenRoot q) x⟫ := by
    unfold evenBasisField
    rw [sectorOperatorForm_smoothSectorField]
    refine integral_congr_ae ?_
    filter_upwards [QBall_ae] with x hx
    rw [hx]
    rfl
  change sectorOperatorForm 32 false QBall (evenEigenTable.sign p • evenBasisField p)
    (evenEigenTable.sign q • evenBasisField q) = _
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, h]
  ring

/-- **The entries of the odd matrix `A`** for the November `Q`:
`A p q = σ_p σ_q ∫_{B(0,32)} ⟪Q(x) ψ_p(x), ψ_q(x)⟫ dx` with the Bessel fields of the odd
coordinates, `e_z` first. -/
theorem oddMatrixQ_apply (p q : Fin 1260) :
    oddEigenTable.matrixQ QBall p q = oddEigenTable.sign p * oddEigenTable.sign q *
      ∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪Q x (oddBasisFunction p (oddRoot p) x), oddBasisFunction q (oddRoot q) x⟫ := by
  have h : sectorOperatorForm 32 true QBall (oddBasisField p) (oddBasisField q) =
      ∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪Q x (oddBasisFunction p (oddRoot p) x), oddBasisFunction q (oddRoot q) x⟫ := by
    unfold oddBasisField
    rw [sectorOperatorForm_smoothSectorField]
    refine integral_congr_ae ?_
    filter_upwards [QBall_ae] with x hx
    rw [hx]
    rfl
  change sectorOperatorForm 32 true QBall (oddEigenTable.sign p • oddBasisField p)
    (oddEigenTable.sign q • oddBasisField q) = _
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, h]
  ring

/-- **The entries of the even matrix `A` as radial integrals.** With the signs `σ` of the raw
modes,

`A p q = σ_p σ_q · 2π ∫₀³² r² ∑ᵢⱼ Rᵢ(r) R'ⱼ(r) ∑ₘₙ q_{mn} cos((2m+1) π r / 64) I_{ij,n} dr`,

where `Rᵢ`, `R'ⱼ` are the radial factors of the Bessel fields of `q` and `p`, `q_{mn}` the
stored coefficients of the entry `(i, j)` of the November `Q` and `I_{ij,n}` the angular
integrals `Expansion.angularIntegral`. This is the integral that the authors' code computes with
the seven-point rule in the radius. -/
theorem evenMatrixQ_apply_radial (p q : Fin 1257) :
    evenEigenTable.matrixQ QBall p q = evenEigenTable.sign p * evenEigenTable.sign q *
      (2 * Real.pi * ∫ r in (0 : ℝ)..32,
        compensation.radialFunction 32 (evenMode q).kind (evenMode q).degree (evenRoot q)
          (evenMode p).kind (evenMode p).degree (evenRoot p) r) := by
  rw [evenMatrixQ_apply, ← compensation.integral_ball_inner_besselBasis_operator_eq_radial
    radialDirichlet_compensation (by norm_num) (basisParameters_evenRoot q)
    (basisParameters_evenRoot p)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact real_inner_comm _ _

/-- **The entries of the odd matrix `A` as radial integrals**, with the Bessel fields of the odd
coordinates; for the coordinate `0` the field is `e_z`, with radial factors `(1, 1, 0)`. -/
theorem oddMatrixQ_apply_radial (p q : Fin 1260) :
    oddEigenTable.matrixQ QBall p q = oddEigenTable.sign p * oddEigenTable.sign q *
      (2 * Real.pi * ∫ r in (0 : ℝ)..32,
        compensation.radialFunction 32 (oddMode q).kind (oddMode q).degree (oddRoot q)
          (oddMode p).kind (oddMode p).degree (oddRoot p) r) := by
  rw [oddMatrixQ_apply, ← compensation.integral_ball_inner_besselBasis_operator_eq_radial
    radialDirichlet_compensation (by norm_num) (basisParameters_oddRoot q)
    (basisParameters_oddRoot p)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact real_inner_comm _ _

/-! ### The energy matrix `B` of the November data -/

/-- The signs of the raw even modes are `±1`. -/
theorem abs_evenEigenTable_sign (p : Fin 1257) : |evenEigenTable.sign p| = 1 := by
  change |if (evenMode p).kind = .azimuthal then (-1 : ℝ) else 1| = 1
  split_ifs <;> norm_num

/-- The signs of the raw odd modes are `±1`. -/
theorem abs_oddEigenTable_sign (p : Fin 1260) : |oddEigenTable.sign p| = 1 := by
  change |if (oddMode p).kind = .azimuthal then (-1 : ℝ) else 1| = 1
  split_ifs <;> norm_num

/-- **The diagonal of the even matrix `B`**: the energy of the raw mode `p` is
`((α_p / 32)² + η₂) ∫_{B(0,32)} |ψ_p|²`, with `ψ_p` the Bessel field of the coordinate at its
root. -/
theorem evenEnergyDiag_eq (p : Fin 1257) :
    evenEigenTable.energyDiag eta2 p = ((evenRoot p / 32) ^ 2 + eta2) *
      ∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪evenBasisFunction p (evenRoot p) x, evenBasisFunction p (evenRoot p) x⟫ := by
  have hs : evenEigenTable.sign p * evenEigenTable.sign p = 1 := by
    rw [← abs_mul_abs_self, abs_evenEigenTable_sign, one_mul]
  have hweak : sectorEnergyForm 32 eta2 false (evenEigenTable.sign p • evenBasisField p)
      (evenBasisField p) = ((evenRoot p / 32) ^ 2 + eta2) *
        ⟪sectorValue 32 false (evenEigenTable.sign p • evenBasisField p),
          sectorValue 32 false (evenBasisField p)⟫ :=
    evenSpectralData.weak eta2 p _
  change sectorEnergyForm 32 eta2 false (evenEigenTable.sign p • evenBasisField p)
    (evenEigenTable.sign p • evenBasisField p) = _
  rw [map_smul, smul_eq_mul, hweak, map_smul, inner_smul_left, inner_evenBasisField,
    RCLike.conj_to_real]
  linear_combination ((evenRoot p / 32) ^ 2 + eta2) *
    (∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪evenBasisFunction p (evenRoot p) x, evenBasisFunction p (evenRoot p) x⟫) * hs

/-- **The diagonal of the odd matrix `B`**: the energy of the raw mode `p` is
`((α_p / 32)² + η₂) ∫_{B(0,32)} |ψ_p|²`; for `p = 0` the root is `0` and `ψ_0 = e_z`. -/
theorem oddEnergyDiag_eq (p : Fin 1260) :
    oddEigenTable.energyDiag eta2 p = ((oddRoot p / 32) ^ 2 + eta2) *
      ∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪oddBasisFunction p (oddRoot p) x, oddBasisFunction p (oddRoot p) x⟫ := by
  have hs : oddEigenTable.sign p * oddEigenTable.sign p = 1 := by
    rw [← abs_mul_abs_self, abs_oddEigenTable_sign, one_mul]
  have hweak : sectorEnergyForm 32 eta2 true (oddEigenTable.sign p • oddBasisField p)
      (oddBasisField p) = ((oddRoot p / 32) ^ 2 + eta2) *
        ⟪sectorValue 32 true (oddEigenTable.sign p • oddBasisField p),
          sectorValue 32 true (oddBasisField p)⟫ :=
    oddSpectralData.weak eta2 p _
  change sectorEnergyForm 32 eta2 true (oddEigenTable.sign p • oddBasisField p)
    (oddEigenTable.sign p • oddBasisField p) = _
  rw [map_smul, smul_eq_mul, hweak, map_smul, inner_smul_left, inner_oddBasisField,
    RCLike.conj_to_real]
  linear_combination ((oddRoot p / 32) ^ 2 + eta2) *
    (∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪oddBasisFunction p (oddRoot p) x, oddBasisFunction p (oddRoot p) x⟫) * hs

/-- **The squared norms in `B` lie in level 8's intervals.** For a rational interval
`[αlo, αhi]`, `αlo > 0`, that contains the root of the even coordinate `p`, the squared norm in
`evenEnergyDiag_eq` lies in level 8's computable interval `basisNormEnclosure`. The same
statement holds for the odd coordinates `p ≠ 0` (`oddEnergyDiag_norm_mem`), and the first odd
entry is `oddEnergyDiag_zero`. -/
theorem evenEnergyDiag_norm_mem (p : Fin 1257) {αlo αhi : ℚ} (hlo : 0 < αlo)
    (hα : evenRoot p ∈ Set.Icc (αlo : ℝ) αhi) :
    (basisNormEnclosure (evenMode p).kind (evenMode p).degree αlo αhi).MemReal
      (∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪evenBasisFunction p (evenRoot p) x, evenBasisFunction p (evenRoot p) x⟫) :=
  integral_ball_norm_sq_besselBasis_mem (admissible_evenMode p) hlo hα (evenRoot_spec p).2

/-- The squared norm of an odd basis function other than `e_z` lies in level 8's interval
`basisNormEnclosure` for every rational interval of positive numbers that contains its root. -/
theorem oddEnergyDiag_norm_mem {p : Fin 1260} (hp : p ≠ 0) {αlo αhi : ℚ} (hlo : 0 < αlo)
    (hα : oddRoot p ∈ Set.Icc (αlo : ℝ) αhi) :
    (basisNormEnclosure (oddMode p).kind (oddMode p).degree αlo αhi).MemReal
      (∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪oddBasisFunction p (oddRoot p) x, oddBasisFunction p (oddRoot p) x⟫) :=
  integral_ball_norm_sq_besselBasis_mem (admissible_oddMode p) hlo hα (oddRoot_spec hp).2

/-- The first entry of the odd matrix `B`: the energy of `e_z` is `η₂ · 4π · 32³ / 3`. -/
theorem oddEnergyDiag_zero :
    oddEigenTable.energyDiag eta2 (0 : Fin 1260) = eta2 * (4 * Real.pi * 32 ^ 3 / 3) := by
  rw [oddEnergyDiag_eq, oddRoot_zero, integral_ball_norm_sq_oddBasisFunction_zero]
  ring

/-- **An entry of the even matrix `A` by the seven-point rule** (Sections 6.3 and 7.2). Let `C`
bound the eighth derivative of the radial function of the entry `(p, q)` on `[0, 32]`. Then the
entry differs from `σ_p σ_q · 2π` times the composite seven-point rule on `N` panels by at most
`2π (3/2800) · 32 · h⁸ C` with `h = 32 / (6N)`. The authors' grid of `18,001` radial nodes is
`N = 3000`. -/
theorem abs_evenMatrixQ_sub_composite_le (p q : Fin 1257) {N : ℕ} (hN : 0 < N) {C : ℝ}
    (hC : ∀ r ∈ Set.Icc (0 : ℝ) 32, |iteratedDeriv 8 (compensation.radialFunction 32
      (evenMode q).kind (evenMode q).degree (evenRoot q)
      (evenMode p).kind (evenMode p).degree (evenRoot p)) r| ≤ C) :
    |evenEigenTable.matrixQ QBall p q - evenEigenTable.sign p * evenEigenTable.sign q *
        (2 * Real.pi * CAS.Continuum.uniformCompositeValue CAS.Continuum.newtonCotesSevenRule
          (compensation.radialFunction 32 (evenMode q).kind (evenMode q).degree (evenRoot q)
            (evenMode p).kind (evenMode p).degree (evenRoot p)) N 0 32)| ≤
      2 * Real.pi * (3 / 2800 * 32 * (32 / (6 * N)) ^ 8 * C) := by
  have h := compensation.abs_integral_ball_sub_composite_le radialDirichlet_compensation
    (by norm_num : (0 : ℝ) < 32) (basisParameters_evenRoot q) (basisParameters_evenRoot p) hN hC
  rw [compensation.integral_ball_inner_besselBasis_operator_eq_radial
    radialDirichlet_compensation (by norm_num) (basisParameters_evenRoot q)
    (basisParameters_evenRoot p)] at h
  rw [evenMatrixQ_apply_radial, ← mul_sub, abs_mul, abs_mul, abs_evenEigenTable_sign,
    abs_evenEigenTable_sign, one_mul, one_mul]
  exact h

/-- **An entry of the odd matrix `A` by the seven-point rule**, as for the even matrix. -/
theorem abs_oddMatrixQ_sub_composite_le (p q : Fin 1260) {N : ℕ} (hN : 0 < N) {C : ℝ}
    (hC : ∀ r ∈ Set.Icc (0 : ℝ) 32, |iteratedDeriv 8 (compensation.radialFunction 32
      (oddMode q).kind (oddMode q).degree (oddRoot q)
      (oddMode p).kind (oddMode p).degree (oddRoot p)) r| ≤ C) :
    |oddEigenTable.matrixQ QBall p q - oddEigenTable.sign p * oddEigenTable.sign q *
        (2 * Real.pi * CAS.Continuum.uniformCompositeValue CAS.Continuum.newtonCotesSevenRule
          (compensation.radialFunction 32 (oddMode q).kind (oddMode q).degree (oddRoot q)
            (oddMode p).kind (oddMode p).degree (oddRoot p)) N 0 32)| ≤
      2 * Real.pi * (3 / 2800 * 32 * (32 / (6 * N)) ^ 8 * C) := by
  have h := compensation.abs_integral_ball_sub_composite_le radialDirichlet_compensation
    (by norm_num : (0 : ℝ) < 32) (basisParameters_oddRoot q) (basisParameters_oddRoot p) hN hC
  rw [compensation.integral_ball_inner_besselBasis_operator_eq_radial
    radialDirichlet_compensation (by norm_num) (basisParameters_oddRoot q)
    (basisParameters_oddRoot p)] at h
  rw [oddMatrixQ_apply_radial, ← mul_sub, abs_mul, abs_mul, abs_oddEigenTable_sign,
    abs_oddEigenTable_sign, one_mul, one_mul]
  exact h

/-- **An entry of the even matrix `A` by the seven-point rule, with its remainder in closed
form.** With `N` panels and `h = 32 / (6N)`, the entry `(p, q)` differs from `σ_p σ_q · 2π`
times the composite seven-point rule of its radial function by at most
`2π (3/2800) · 32 · h⁸ C_{pq}`, where `C_{pq}` is the finite sum
`Expansion.radialFunctionDerivBound` at the order `8`: the bounds of Section 7.5 for the Bessel
factors, the frequencies of the radial modes of `Q` and Leibniz's rule. No hypothesis is left;
what a certificate still has to do is to evaluate the rule and `C_{pq}`. -/
theorem abs_evenMatrixQ_sub_composite_le_bound (p q : Fin 1257) {N : ℕ} (hN : 0 < N) :
    |evenEigenTable.matrixQ QBall p q - evenEigenTable.sign p * evenEigenTable.sign q *
        (2 * Real.pi * CAS.Continuum.uniformCompositeValue CAS.Continuum.newtonCotesSevenRule
          (compensation.radialFunction 32 (evenMode q).kind (evenMode q).degree (evenRoot q)
            (evenMode p).kind (evenMode p).degree (evenRoot p)) N 0 32)| ≤
      2 * Real.pi * (3 / 2800 * 32 * (32 / (6 * N)) ^ 8 *
        compensation.radialFunctionDerivBound 32 (evenMode q).kind (evenMode q).degree
          (evenRoot q) (evenMode p).kind (evenMode p).degree (evenRoot p) 8) :=
  abs_evenMatrixQ_sub_composite_le p q hN fun r hr ↦
    compensation.abs_iteratedDeriv_radialFunction_le_bound (by norm_num) _ _ _ _ _ _ 8
      (abs_le.mpr ⟨by linarith [hr.1], hr.2⟩)

/-- **An entry of the odd matrix `A` by the seven-point rule, with its remainder in closed
form**, as for the even matrix. -/
theorem abs_oddMatrixQ_sub_composite_le_bound (p q : Fin 1260) {N : ℕ} (hN : 0 < N) :
    |oddEigenTable.matrixQ QBall p q - oddEigenTable.sign p * oddEigenTable.sign q *
        (2 * Real.pi * CAS.Continuum.uniformCompositeValue CAS.Continuum.newtonCotesSevenRule
          (compensation.radialFunction 32 (oddMode q).kind (oddMode q).degree (oddRoot q)
            (oddMode p).kind (oddMode p).degree (oddRoot p)) N 0 32)| ≤
      2 * Real.pi * (3 / 2800 * 32 * (32 / (6 * N)) ^ 8 *
        compensation.radialFunctionDerivBound 32 (oddMode q).kind (oddMode q).degree
          (oddRoot q) (oddMode p).kind (oddMode p).degree (oddRoot p) 8) :=
  abs_oddMatrixQ_sub_composite_le p q hN fun r hr ↦
    compensation.abs_iteratedDeriv_radialFunction_le_bound (by norm_num) _ _ _ _ _ _ 8
      (abs_le.mpr ⟨by linarith [hr.1], hr.2⟩)

/-- **Five of the six angular families are those of the March matrix.** For the entries
`(i, j)` of `Q` other than `(θ, φ)` and `(φ, θ)`, the angular functions of the November `Q` are
those of level 8's matrix, so the angular integrals are level 8's
`compensationAngularIntegral`, for which level 8 has its table. Only the entry `Q₂₃`, with
`cos((2l+1)θ)` in place of `sin((2l+2)θ)`, needs new angular integrals. -/
theorem angularIntegral_eq_compensationAngularIntegral (k : ModeKind) (l : ℕ) (k' : ModeKind)
    (l' : ℕ) {i j : Fin 3} (h : NavierStokes.Nonuniqueness.Ball.compensationSlot i j ≠ 4)
    (n : ℕ) :
    compensation.angularIntegral k l k' l' i j n = compensationAngularIntegral k l k' l' i j n := by
  rw [Expansion.angularIntegral, compensationAngularIntegral]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmode : (compensation.angular (NavierStokes.Nonuniqueness.Ball.compensationSlot i j)).mode
      n θ = NavierStokes.SpectralProfile.compensationAngularMode
        (NavierStokes.Nonuniqueness.Ball.compensationSlot i j) n θ := by
    generalize NavierStokes.Nonuniqueness.Ball.compensationSlot i j = slot at h
    fin_cases slot <;>
      first
      | exact absurd rfl h
      | simp [compensation, TrigFamily.mode, NavierStokes.SpectralProfile.compensationAngularMode]
  rw [hmode]

/-- **One angular integral of the November matrices**, evaluated by the closed form of
`Expansion.angularIntegral_eq_collected`: for two `Z` modes of degree `1` and the entry
`(φ, φ)` of `Q`, whose first angular function is `1`, the integral is
`∫₀^π sin²θ sin θ dθ = 4/3`. The two finite sums are checked by the kernel. -/
theorem angularIntegral_azimuthal_one :
    compensation.angularIntegral .azimuthal 1 .azimuthal 1 2 2 0 = 4 / 3 := by
  rw [compensation.angularIntegral_eq_collected .azimuthal (by norm_num) .azimuthal
    (by norm_num)]
  have h1 : ((PDE.Analysis.trigTermsMul (collectedAngularTerms .azimuthal 1 .azimuthal 1 2 2)
      [(compensation.angular (NavierStokes.Nonuniqueness.Ball.compensationSlot 2 2)).term 0]).map
        PDE.Analysis.TrigTerm.ratMoment).sum = 4 / 3 := by cega
  have h2 : ((PDE.Analysis.trigTermsMul (collectedAngularTerms .azimuthal 1 .azimuthal 1 2 2)
      [(compensation.angular (NavierStokes.Nonuniqueness.Ball.compensationSlot 2 2)).term 0]).map
        PDE.Analysis.TrigTerm.piMoment).sum = 0 := by cega
  rw [h1, h2]
  norm_num

/-! ### (4.74) to (4.76) from the matrices -/

/-- **(4.74) from the test of p. 33, given (4.70) and (4.72).** The statement (4.74) is about
the even setting, which exists once (4.70) and (4.72) hold; both are arguments. Let `A`, `B`,
`C`, `Λ̄` be the even matrices of the November data. If a centre `S₀` satisfies
`margin |x|² ≤ xᵀ S₀ x` and the form of `0.449 B - A + (A C) Λ̄⁻¹ (A C)ᵀ - S₀` is at most
`residue |x|²` with `residue ≤ margin`, then `K₆^U ≤ 0.449`. -/
theorem even_capture_le_of_center (h70 : CompensationNonneg) (h72 : CompensationLe)
    {S₀ : Matrix (Fin 1257) (Fin 1257) ℝ} {margin residue : ℝ}
    (hcenter : ∀ x : Fin 1257 → ℝ, margin * (x ⬝ᵥ x) ≤ x ⬝ᵥ S₀ *ᵥ x)
    (hresidue : ∀ x : Fin 1257 → ℝ,
      |x ⬝ᵥ deflatedMatrix (evenEigenTable.matrixQ QBall)
          (Matrix.diagonal (evenEigenTable.energyDiag eta2)) (Matrix.of evenEigenTable.coeff)
          evenEigenTable.eigenvalue (449 / 1000) *ᵥ x - x ⬝ᵥ S₀ *ᵥ x| ≤ residue * (x ⬝ᵥ x))
    (hsmall : residue ≤ margin) : EvenCaptureLe h70 h72 :=
  evenEigenTable.setting_isK6_of_center QBall _ _ _ _ _ hcenter hresidue hsmall

/-- **(4.75) from the test of p. 33, given (4.70) and (4.72)**, for the odd matrices of the
November data and `K₆^v ≤ 0.445`. -/
theorem odd_capture_le_of_center (h70 : CompensationNonneg) (h72 : CompensationLe)
    {S₀ : Matrix (Fin 1260) (Fin 1260) ℝ} {margin residue : ℝ}
    (hcenter : ∀ x : Fin 1260 → ℝ, margin * (x ⬝ᵥ x) ≤ x ⬝ᵥ S₀ *ᵥ x)
    (hresidue : ∀ x : Fin 1260 → ℝ,
      |x ⬝ᵥ deflatedMatrix (oddEigenTable.matrixQ QBall)
          (Matrix.diagonal (oddEigenTable.energyDiag eta2)) (Matrix.of oddEigenTable.coeff)
          oddEigenTable.eigenvalue (445 / 1000) *ᵥ x - x ⬝ᵥ S₀ *ᵥ x| ≤ residue * (x ⬝ᵥ x))
    (hsmall : residue ≤ margin) : OddCaptureLe h70 h72 :=
  oddEigenTable.setting_isK6_of_center QBall _ _ _ _ _ hcenter hresidue hsmall

/-- The stored even eigenvalues are positive. -/
theorem evenEigenTable_eigenvalue_pos (j : Fin 18) : 0 < evenEigenTable.eigenvalue j := by
  have h : (0 : ℚ) < Data.value Data.BallEigenpairs.evenValues 0 j :=
    lt_of_lt_of_le (by norm_num) (Data.Samples.evenValues_ge j)
  change (0 : ℝ) < ((Data.value Data.BallEigenpairs.evenValues 0 j : ℚ) : ℝ)
  exact_mod_cast h

/-- The stored odd eigenvalues are positive. -/
theorem oddEigenTable_eigenvalue_pos (j : Fin 25) : 0 < oddEigenTable.eigenvalue j := by
  have h : (0 : ℚ) < Data.value Data.BallEigenpairs.oddValues 0 j :=
    lt_of_lt_of_le (by norm_num) (Data.Samples.oddValues_ge j)
  change (0 : ℝ) < ((Data.value Data.BallEigenpairs.oddValues 0 j : ℚ) : ℝ)
  exact_mod_cast h

/-- **(4.76) from six finite sums, given (4.70) and (4.72).** For each sector let `A`, `B`,
`C`, `Λ̄` be the matrices of the November data, `G_Q = Cᵀ A C`, `G_E = Cᵀ B C` and
`P = A C - B C Λ̄`. If

* `∑ᵢⱼ (G_Q i j - δᵢⱼ λ̄ᵢ)² / (λ̄ᵢ λ̄ⱼ) ≤ (2.8·10⁻⁷)²`,
* `∑ᵢⱼ (G_E i j - δᵢⱼ)² ≤ γ²` with `0 ≤ γ < 1`,
* `∑ⱼₖ (P k j)² / B k k / λ̄ⱼ² ≤ ρ²` with `0 ≤ ρ` and `ρ / √(1 - γ) ≤ 2.8·10⁻⁷`,

in both sectors, then (4.76) holds: `ε₃^U, ε₄^U, ε₃^v, ε₄^v ≤ 2.8·10⁻⁷`. The statement has the
row vectors `Cⱼᵀ A`, which are the columns of `A C` because `A` is symmetric. -/
theorem gram_errors_le_of_frobenius (h70 : CompensationNonneg) (h72 : CompensationLe)
    {γU ρU γv ρv : ℝ} (hγU0 : 0 ≤ γU) (hγU1 : γU < 1) (hρU0 : 0 ≤ ρU)
    (hρUle : ρU / √(1 - γU) ≤ 28 / 10 ^ 8) (hγv0 : 0 ≤ γv) (hγv1 : γv < 1) (hρv0 : 0 ≤ ρv)
    (hρvle : ρv / √(1 - γv) ≤ 28 / 10 ^ 8)
    (hQU : ∑ i, ∑ j, (((fun k ↦ evenEigenTable.coeff k i) ⬝ᵥ evenEigenTable.matrixQ QBall *ᵥ
        fun k ↦ evenEigenTable.coeff k j) - if i = j then evenEigenTable.eigenvalue i else 0) ^ 2 /
      (evenEigenTable.eigenvalue i * evenEigenTable.eigenvalue j) ≤ (28 / 10 ^ 8 : ℝ) ^ 2)
    (hEU : ∑ i, ∑ j, ((∑ k, evenEigenTable.energyDiag eta2 k * evenEigenTable.coeff k i *
        evenEigenTable.coeff k j) - if i = j then 1 else 0) ^ 2 ≤ γU ^ 2)
    (hPU : ∑ j, (∑ k, (((fun p ↦ evenEigenTable.coeff p j) ᵥ* evenEigenTable.matrixQ QBall) k -
        evenEigenTable.eigenvalue j * (evenEigenTable.energyDiag eta2 k *
          evenEigenTable.coeff k j)) ^ 2 / evenEigenTable.energyDiag eta2 k) /
      evenEigenTable.eigenvalue j ^ 2 ≤ ρU ^ 2)
    (hQv : ∑ i, ∑ j, (((fun k ↦ oddEigenTable.coeff k i) ⬝ᵥ oddEigenTable.matrixQ QBall *ᵥ
        fun k ↦ oddEigenTable.coeff k j) - if i = j then oddEigenTable.eigenvalue i else 0) ^ 2 /
      (oddEigenTable.eigenvalue i * oddEigenTable.eigenvalue j) ≤ (28 / 10 ^ 8 : ℝ) ^ 2)
    (hEv : ∑ i, ∑ j, ((∑ k, oddEigenTable.energyDiag eta2 k * oddEigenTable.coeff k i *
        oddEigenTable.coeff k j) - if i = j then 1 else 0) ^ 2 ≤ γv ^ 2)
    (hPv : ∑ j, (∑ k, (((fun p ↦ oddEigenTable.coeff p j) ᵥ* oddEigenTable.matrixQ QBall) k -
        oddEigenTable.eigenvalue j * (oddEigenTable.energyDiag eta2 k *
          oddEigenTable.coeff k j)) ^ 2 / oddEigenTable.energyDiag eta2 k) /
      oddEigenTable.eigenvalue j ^ 2 ≤ ρv ^ 2) :
    GramErrorsLe h70 h72 := by
  have hGU : (evenSetting h70 h72).gramDefect ≤ γU :=
    evenEigenTable.setting_gramDefect_le_of_frobenius QBall _ _ _ _ _ hγU0 hEU
  have hGv : (oddSetting h70 h72).gramDefect ≤ γv :=
    oddEigenTable.setting_gramDefect_le_of_frobenius QBall _ _ _ _ _ hγv0 hEv
  refine ⟨⟨?_, lt_of_le_of_lt hGU hγU1, ?_⟩, ?_, lt_of_le_of_lt hGv hγv1, ?_⟩
  · exact evenEigenTable.setting_ε₃_le_of_frobenius QBall _ _ _ _ _
      evenEigenTable_eigenvalue_pos (by norm_num) (by norm_num) hQU
  · exact (evenEigenTable.setting_ε₄_le_of_frobenius QBall _ _ _ _ _ hGU hγU1 hρU0 hPU).trans
      hρUle
  · exact oddEigenTable.setting_ε₃_le_of_frobenius QBall _ _ _ _ _
      oddEigenTable_eigenvalue_pos (by norm_num) (by norm_num) hQv
  · exact (oddEigenTable.setting_ε₄_le_of_frobenius QBall _ _ _ _ _ hGv hγv1 hρv0 hPv).trans
      hρvle

end NavierStokes.Nonuniqueness.Exact.November
