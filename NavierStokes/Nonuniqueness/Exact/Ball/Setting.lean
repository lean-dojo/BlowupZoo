/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.SpectralBasis
public import NavierStokes.Nonuniqueness.Exact.FiniteRank.Lemmas
public import Upstream.PDEAtlas.Fluid.Stokes.Ball.SectorForms

/-!
# The setting of Section 4.2.1 on the ball, from a spectral basis and a table of eigenpairs

## Motivation

Lemmas 1 to 3 of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.2) are proved for an abstract
`FiniteRank.Setting`: three forms, a trial space `V_N`, retained approximate eigenpairs and their
residues. Section 6 says what these are: the spectral basis of the ball, the matrix `Q`, and the
eigenvectors of the matrix problem (6.6). Do these objects form a setting, and what does it
take?

## The idea

Take a spectral basis of a sector (`SpectralData`), a table of coordinates and eigenvalues
(`EigenTable`) and a bounded symmetric matrix field `K` with `0 ≤ ⟪K v, v⟫ ≤ Λ |v|²`. The forms
are the energy, the mass and `⟨K u, v⟩` on the sector space. The basis functions are orthogonal
in `L²` and eigenfunctions of the energy, so they are orthogonal in the energy too, which is the
paper's "the `L²`-projection onto `V_N` is also an `H¹`-projection". On the span of an orthogonal
family every functional has a Riesz representative, written down with the family; this gives the
residues of Lemma 2 without solving anything. So the setting exists as soon as `K` has its two
bounds, and the approximation rate (4.17) is `Λ / (η + (100/32)²)` by the tail bound of the
spectral basis.

## Main results

Both hold for every spectral basis, table and field with the stated properties (scope: all).

* `EigenTable`, `EigenTable.basis`, `EigenTable.mode`: the table, the raw modes and the retained
  modes `ψ̄_j = ∑_p V[p, j] b_p`.
* `EigenTable.energy_basis_of_ne`, `EigenTable.exists_residue`: orthogonality in the energy, and
  the residues.
* `EigenTable.setting`: the setting of Section 4.2.1.
* `EigenTable.setting_isApproximationRate`: `K₅ = Λ / (η + (100/32)²)` in (4.17).

## Relations

`FiniteRank.Setting`, `IsApproximationRate`, `IsK6`, `ε₃`, `ε₄` and Lemmas 1 to 3 are in
`Exact/FiniteRank/Lemmas.lean`. The forms are `sectorEnergyForm` of PDEAtlas and
`sectorMassForm`, `sectorOperatorForm` (staged in `Upstream/`); the residues come from
`PDE.Analysis.Variational.exists_forall_apply_eq_of_orthogonal`; the rate comes from
`SpectralData.norm_sq_le_of_inner_eq_zero`. The module `NovemberSetting` gives the two instances
of the November data.

## What stays open

The matrix problem (6.6) is not solved here: the table is an input, and how good its pairs are
is measured by `IsK6`, `ε₃` and `ε₄` of the setting, which a certificate has to bound.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Section 4.2.1, pp. 30-31; Lemma 2
  and (4.17), p. 32; Section 6.3, pp. 63-64.
-/

@[expose] public noncomputable section

open MeasureTheory PDE.Fluid.Stokes.Ball PDE.Analysis.Variational PDE.Analysis.Operator
open scoped ENNReal RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.Ball

/-- A table of `m` retained approximate eigenpairs of a matrix field over a spectral basis, as
the computation stores it (Section 6.3 of v3): a sign for each basis function (the raw modes of
a code may differ from the basis functions by a sign), the coordinates of the retained
eigenfunctions on the raw modes, and the approximate eigenvalues, none of them zero. -/
structure EigenTable {odd : Bool} (D : SpectralData odd) (m : ℕ) where
  /-- The sign of the raw mode `b_p` relative to the basis function `ψ_p`. -/
  sign : Fin D.N → ℝ
  sign_ne_zero : ∀ p, sign p ≠ 0
  /-- The coordinates `V[p, j]` of the retained eigenfunction `ψ̄_j` on the raw mode `b_p`. -/
  coeff : Fin D.N → Fin m → ℝ
  /-- The approximate eigenvalues `λ̄_j`. -/
  eigenvalue : Fin m → ℝ
  eigenvalue_ne_zero : ∀ j, eigenvalue j ≠ 0

namespace EigenTable

variable {odd : Bool} {D : SpectralData odd} {m : ℕ} (T : EigenTable D m)

/-- The raw mode `b_p`: the basis function of the spectral basis times its sign. -/
def basis (p : Fin D.N) : sectorSubmodule 32 odd :=
  T.sign p • D.field p

/-- The retained approximate eigenfunction `ψ̄_j = ∑_p V[p, j] b_p` (Section 6.3). -/
def mode (j : Fin m) : sectorSubmodule 32 odd :=
  capturedMode T.basis T.coeff j

/-- The energy against a raw mode is `(λ_p + η)` times the mass against it. -/
theorem energy_basis (η : ℝ) (u : sectorSubmodule 32 odd) (p : Fin D.N) :
    sectorEnergyForm 32 η odd u (T.basis p) =
      (D.eigenvalue p + η) * sectorMassForm 32 odd u (T.basis p) := by
  rw [basis, map_smul, map_smul, smul_eq_mul, smul_eq_mul, D.weak, sectorMassForm_apply]
  ring

/-- **The raw modes are orthogonal in the energy** ("`ψ^{s,i}_k` are orthogonal in `L²(Ω)` and
`H¹(Ω)`", p. 63). -/
theorem energy_basis_of_ne (η : ℝ) {i k : Fin D.N} (h : i ≠ k) :
    sectorEnergyForm 32 η odd (T.basis i) (T.basis k) = 0 := by
  rw [energy_basis, sectorMassForm_apply, basis, basis, map_smul, map_smul, inner_smul_left,
    inner_smul_right, D.orth i k h, mul_zero, mul_zero, mul_zero]

/-- The energy of a raw mode is not zero, for a positive weight. -/
theorem energy_basis_self_ne_zero {η : ℝ} (hη : 0 < η) (k : Fin D.N) :
    sectorEnergyForm 32 η odd (T.basis k) (T.basis k) ≠ 0 := by
  rw [energy_basis, sectorMassForm_apply, real_inner_self_eq_norm_sq]
  refine mul_ne_zero (add_pos_of_nonneg_of_pos (D.eigenvalue_nonneg k) hη).ne'
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_))
  rw [basis, map_smul]
  exact smul_ne_zero (T.sign_ne_zero k) (D.ne_zero k)

variable (K : Lp (ℝ^3 →L[ℝ] ℝ^3) ∞ (volume.restrict (Metric.ball (0 : ℝ^3) 32)))

/-- **The residues of the approximate eigenvector problem exist** (Lemma 2, p. 32): for each
retained mode there is `r ∈ V_N` with
`⟨ψ̄_j, K v⟩ = λ̄_j ⟨ψ̄_j, v⟩_{H¹,η} + ⟨r, v⟩_{H¹,η}` for all `v ∈ V_N`. It is the Riesz
representative in `V_N`, which the orthogonal raw modes give explicitly. -/
theorem exists_residue {η : ℝ} (hη : 0 < η) (j : Fin m) :
    ∃ r : sectorSubmodule 32 odd, r ∈ Submodule.span ℝ (Set.range T.basis) ∧
      ∀ v ∈ Submodule.span ℝ (Set.range T.basis),
        sectorOperatorForm 32 odd K (capturedMode T.basis T.coeff j) v =
          T.eigenvalue j * sectorEnergyForm 32 η odd (capturedMode T.basis T.coeff j) v +
            sectorEnergyForm 32 η odd r v := by
  obtain ⟨r, hmem, hr⟩ := exists_forall_apply_eq_of_orthogonal
    (B := sectorEnergyForm 32 η odd) (w := T.basis) (fun i k h ↦ T.energy_basis_of_ne η h)
    (T.energy_basis_self_ne_zero hη)
    (sectorOperatorForm 32 odd K (capturedMode T.basis T.coeff j) -
      T.eigenvalue j • sectorEnergyForm 32 η odd (capturedMode T.basis T.coeff j))
  refine ⟨r, hmem, fun v hv ↦ ?_⟩
  rw [hr v hv, sub_apply, smul_apply, smul_eq_mul]
  ring

/-- **The setting of Section 4.2.1** (v3, pp. 30-31) for a spectral basis of a sector of
`Ω = B(0, 32)`, a table of retained eigenpairs and a matrix field `K` that is symmetric and
satisfies `0 ≤ ⟪K v, v⟫ ≤ Λ |v|²` almost everywhere on the ball: the fields are those of the
sector space, the energy is `⟨∇u, ∇v⟩ + η ⟨u, v⟩`, and the residues are the Riesz representatives
of `exists_residue`. -/
def setting
    (hsymm : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v w : ℝ^3,
      ⟪K x v, w⟫ = ⟪v, K x w⟫)
    (hnonneg : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3, 0 ≤ ⟪K x v, v⟫)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hle : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3,
      ⟪K x v, v⟫ ≤ Λ * ‖v‖ ^ 2)
    {η : ℝ} (hη : 0 < η) : FiniteRank.Setting (sectorSubmodule 32 odd) D.N m where
  energy := sectorEnergyForm 32 η odd
  mass := sectorMassForm 32 odd
  dirichlet := sectorEnergyForm 32 0 odd
  Q := sectorOperatorForm 32 odd K
  η₂ := η
  lamQ := Λ
  lamQ_nonneg := hΛ
  basis := T.basis
  coeff := T.coeff
  eigenvalue := T.eigenvalue
  residue j := (T.exists_residue K hη j).choose
  energy_eq u := sectorEnergyForm_eq_add_mass η u u
  energy_symm := sectorEnergyForm_symm
  energy_nonneg := sectorEnergyForm_self_nonneg hη.le
  mass_nonneg u := by
    rw [sectorMassForm_apply, real_inner_self_eq_norm_sq]
    positivity
  Q_symm := sectorOperatorForm_symm hsymm
  Q_nonneg u := by
    have h := le_sectorOperatorForm_self (c := 0) (odd := odd)
      (hnonneg.mono fun x hx v ↦ by rw [zero_mul]; exact hx v) u
    rwa [zero_mul] at h
  Q_le := sectorOperatorForm_self_le hle
  orthogonal u h k := by
    have hk := h k
    rw [T.energy_basis] at hk
    exact (mul_eq_zero.mp hk).resolve_left
      (add_pos_of_nonneg_of_pos (D.eigenvalue_nonneg k) hη).ne'
  eigenvalue_ne_zero := T.eigenvalue_ne_zero
  residue_eq j := (T.exists_residue K hη j).choose_spec.2

/-- The residues of the setting lie in the trial space `V_N`. -/
theorem setting_residue_mem
    (hsymm : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v w : ℝ^3,
      ⟪K x v, w⟫ = ⟪v, K x w⟫)
    (hnonneg : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3, 0 ≤ ⟪K x v, v⟫)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hle : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3,
      ⟪K x v, v⟫ ≤ Λ * ‖v‖ ^ 2)
    {η : ℝ} (hη : 0 < η) (j : Fin m) :
    (T.setting K hsymm hnonneg hΛ hle hη).residue j ∈ (T.setting K hsymm hnonneg hΛ hle hη).VN :=
  (T.exists_residue K hη j).choose_spec.1

/-- **(4.17) for the setting of a spectral basis**: `K₅ = Λ / (η + (100/32)²)` is an upper bound
of the approximation rate, because every field that is `L²`-orthogonal to `V_N` only sees the
eigenvalues above `(100/32)²`. With `Λ = 4.47` and `η = 0.005` this is the
`K₅ ≤ 4.47 / (0.005 + (100/32)²)` of p. 63. -/
theorem setting_isApproximationRate
    (hsymm : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v w : ℝ^3,
      ⟪K x v, w⟫ = ⟪v, K x w⟫)
    (hnonneg : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3, 0 ≤ ⟪K x v, v⟫)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hle : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3,
      ⟪K x v, v⟫ ≤ Λ * ‖v‖ ^ 2)
    {η : ℝ} (hη : 0 < η) :
    (T.setting K hsymm hnonneg hΛ hle hη).IsApproximationRate (Λ * (η + (100 / 32) ^ 2)⁻¹) := by
  intro u hu
  have horth : ∀ k, ⟪sectorValue 32 odd u, sectorValue 32 odd (D.field k)⟫ = 0 := fun k ↦ by
    have hk : sectorMassForm 32 odd u (T.basis k) = 0 := hu k
    rw [sectorMassForm_apply, basis, map_smul, inner_smul_right] at hk
    exact (mul_eq_zero.mp hk).resolve_left (T.sign_ne_zero k)
  have h := D.norm_sq_le_of_inner_eq_zero hη u horth
  change Λ * sectorMassForm 32 odd u u ≤ Λ * (η + (100 / 32) ^ 2)⁻¹ * sectorEnergyForm 32 η odd u u
  rw [sectorMassForm_apply, real_inner_self_eq_norm_sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hΛ

end EigenTable

end NavierStokes.Nonuniqueness.Exact.Ball
