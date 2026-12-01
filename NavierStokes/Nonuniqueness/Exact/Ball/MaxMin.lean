/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.BesselEigenpairs
public import Upstream.PDEAtlas.Fluid.Stokes.Ball.SectorSpectrum
public import PDE.Fluid.Stokes.Ball.EigenSobolev
public import Upstream.PDEAtlas.Fluid.Stokes.Ball.ZeroEnergy

/-!
# Equation (6.2): the eigenvalues of the ball as a max-min, and their values

## Motivation

Section 6.2 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 61) starts from the eigenvalue problem
`λ^s_n = sup_{dim V_n = n} inf_{u ≠ 0, u ∈ V, u ⟂ V_n} ‖∇u‖² / ‖u‖²` on the divergence-free
axisymmetric fields of the ball, equation (6.2), and Lemma 4 then lists its solutions. Does
this problem have the solutions that Lemma 4 lists, and no others?

## The idea

In each symmetry sector the sup-inf is attained, the values form a sequence that tends to
infinity, and each value comes with an eigenfunction in `H¹`; this is general theory for a
coercive form with a compact embedding. An eigenfunction with nonzero eigenvalue lies in the
closed span of the modes of that eigenvalue, by the expansion in vector spherical harmonics.
Since it is not zero, there is such a mode, and its root gives the eigenvalue. An eigenfunction
with eigenvalue `0` has zero gradient, so it is a constant vector on the ball, and the symmetry
leaves only multiples of `e_z`, which is odd.

Conversely, the eigenfunctions `ψ_n` are complete, so an eigenfunction of the sector is not
orthogonal to all of them, and its eigenvalue is that of a `ψ_n` to which it is not orthogonal.
The Bessel field of a root of the parity of the sector is such an eigenfunction, and so is
`e_z` in the odd sector. So their eigenvalues occur in the sequence.

## Main results

All of them hold for every radius `R > 0` and both sectors (scope: all).

* `exists_isRoot_of_sector_eigen`: a nonzero eigenvalue of an eigenfunction in the sector
  subspace of `H¹(B(0, R))³` is `(α / R)²` for a root `α` of (6.3) or (6.4).
* `ae_eq_smul_zeroMode_of_sector_eigen_zero`: an eigenfunction of eigenvalue `0` is a multiple
  of `e_z`, and it is `0` in the even sector (Appendix E, Step 4).
* `exists_eq_of_sector_eigen`: the eigenvalue of an eigenfunction of the sector is a term of
  every complete sequence of eigenvalues.
* `exists_eq_sq_of_isRoot`, `exists_eq_zero_of_odd`: `(α / R)²` is a term for every root `α` of
  the parity of the sector with `α² ≠ l(l-1)(l+2)` in the case of (6.4), and `0` is a term in
  the odd sector.
* `exists_maxmin_eigenpairs`: the max-min values of (6.2), their eigenfunctions, completeness, and
  the values: the nonzero ones are `(α / R)²` at roots, every such root occurs, and `λ_0 = 0` in the
  odd sector, with the eigenfunction `e_z`.

## Relations

`exists_maxmin_eigenpairs` is `PDE.Fluid.Stokes.Ball.exists_sector_spectrum` (staged in
`Upstream/PDEAtlas/Fluid/Stokes/Ball/SectorSpectrum.lean`) with
`exists_isRoot_of_sector_eigen`, which is `exists_isRoot_of_mem_closure_span_ballModes` of the
module `BesselEigenpairs` applied to LeanPDE's `eigen_mem_closure_modes_H1`. The converse uses that
the Bessel field of a root is an eigenvector of the form of the sector
(`PDE.Fluid.Stokes.Ball.sectorEnergyForm_smoothSectorField_besselBasis`, staged) and is not
zero (`integral_norm_sq_besselBasis_pos`, staged); `isWeakEigen_meridional` and
`isWeakEigen_azimuthal` state the same eigenvalue equation for the printed formulas. The eigenvalue
`0` is `PDE.Fluid.Stokes.Ball.sectorValue_ae_eq_smul_zeroMode_of_energy_eq_zero` (staged), and its
converse uses LeanPDE's `zeroModeSectorField`; `isWeakEigen_zeroMode` is the printed form.

## What stays open

The paper takes the sup-inf over all divergence-free axisymmetric fields; here it is taken in
each symmetry sector, which is how Remark 11 uses it. The eigenvalues are not matched one by
one with the roots in increasing order, and their multiplicities are not computed. A root of
(6.4) with `α² = l(l-1)(l+2)`, if there is one, is not shown to give a term of the sequence: the
printed eigenfunction vanishes there.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): (6.2), p. 61; Lemma 4 and
  Remark 11, p. 62.
-/

@[expose] public noncomputable section

open MeasureTheory Filter PDE.Fluid.Stokes.Ball PDE.CoordinateSystems SobolevSpace.GraphSpace
open scoped RealInnerProductSpace Sobolev

namespace NavierStokes.Nonuniqueness.Exact.Ball

/-- A weak eigenfunction of the gradient form in a sector, with eigenvalue `μ ≠ 0` and nonzero
`L²` value, has `μ = (α / R)²` for a positive root `α` of (6.3) or (6.4) of some degree `l ≥ 1`
whose mode has the parity of the sector. This is `exists_isRoot_of_eigen` for elements of the sector
subspace of `H¹(B(0, R))³`. -/
theorem exists_isRoot_of_sector_eigen {R μ : ℝ} (hR : 0 < R) (hμ : μ ≠ 0) {odd : Bool}
    (ψ : sectorSubmodule R odd) (hne : sectorValue R odd ψ ≠ 0)
    (hweak : ∀ v, sectorEnergyForm R 0 odd ψ v =
      μ * ⟪sectorValue R odd ψ, sectorValue R odd v⟫) :
    ∃ k l α, 1 ≤ l ∧ IsRoot k l α ∧ modeParity k l = sectorSign odd ∧ μ = (α / R) ^ 2 := by
  obtain ⟨hdiv, hsec⟩ := mem_sectorSubmodule_iff.mp ψ.2
  refine exists_isRoot_of_mem_closure_span_ballModes hμ
    (eigen_mem_closure_modes_H1 hR odd (ballFieldsCLM R ψ) hdiv hsec fun v hdivv hsecv ↦ ?_) hne
  have hv := hweak ⟨toBallH1Field v, mem_sectorSubmodule_iff.mpr ⟨hdivv, hsecv⟩⟩
  rw [sectorEnergyForm_apply, sectorValue_apply, sectorValue_apply] at hv
  simp only [ballGradientCLM_apply, ballValueCLM_apply, ballFieldsCLM_toBallH1Field, zero_mul,
    add_zero] at hv
  rw [← inner_vectorWkpGradientCLM, ← L2.inner_def]
  exact hv

/-- **Appendix E, Step 4** (v3, p. 76): a weak eigenfunction of the gradient form in a sector
with eigenvalue `0` is `c e_z` almost everywhere on the ball, and `c = 0` in the even sector.
"Testing the variational eigenproblem with `u` at `λ = 0` gives `‖∇u‖² = 0`. Hence `u` is a
Cartesian constant, and axisymmetry leaves only multiples of `e_z`." -/
theorem ae_eq_smul_zeroMode_of_sector_eigen_zero {R : ℝ} (hR : 0 < R) {odd : Bool}
    (ψ : sectorSubmodule R odd) (hweak : ∀ v, sectorEnergyForm R 0 odd ψ v = 0) :
    ∃ c : ℝ, (odd = false → c = 0) ∧
      (sectorValue R odd ψ : ℝ^3 → ℝ^3) =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) R)]
        fun x ↦ c • zeroMode x :=
  sectorValue_ae_eq_smul_zeroMode_of_energy_eq_zero hR ψ (hweak ψ)

/-- **Every eigenvalue of the sector is a term of the sequence.** Let `ψ_n` be eigenfunctions
of the gradient form in a sector with eigenvalues `λ_n`, complete in the sense that only `0` is
`L²`-orthogonal to all of them. Then the eigenvalue `μ` of any eigenfunction `u ≠ 0` of the
sector is one of the `λ_n`: the form is symmetric, so `(λ_n - μ) ⟨ψ_n, u⟩ = 0` for all `n`. -/
theorem exists_eq_of_sector_eigen {R : ℝ} {odd : Bool} {lam : ℕ → ℝ}
    {ψ : ℕ → sectorSubmodule R odd}
    (heig : ∀ n v, sectorEnergyForm R 0 odd (ψ n) v =
      lam n * ⟪sectorValue R odd (ψ n), sectorValue R odd v⟫)
    (hcomplete : ∀ v, (∀ n, ⟪sectorValue R odd (ψ n), sectorValue R odd v⟫ = 0) →
      sectorValue R odd v = 0)
    {μ : ℝ} (u : sectorSubmodule R odd) (hne : sectorValue R odd u ≠ 0)
    (hweak : ∀ v, sectorEnergyForm R 0 odd u v =
      μ * ⟪sectorValue R odd u, sectorValue R odd v⟫) :
    ∃ n, lam n = μ := by
  by_contra hno
  push Not at hno
  refine hne (hcomplete u fun n ↦ ?_)
  have h1 := heig n u
  have h2 := hweak (ψ n)
  rw [sectorEnergyForm_symm, h1, real_inner_comm (sectorValue R odd (ψ n))] at h2
  have h3 : (lam n - μ) * ⟪sectorValue R odd (ψ n), sectorValue R odd u⟫ = 0 := by
    linear_combination h2
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (hno n))

/-- **Every root gives an eigenvalue of its sector** (Lemma 4, v3, p. 62). Let `α` be a positive
root of (6.3), or of (6.4) with `α² ≠ l(l-1)(l+2)`, of degree `l ≥ 1`, whose mode has the parity
of the sector. Then `(α / R)²` is a term of every complete sequence of eigenvalues of the
sector: the Bessel field of the root is a nonzero eigenfunction of the sector. -/
theorem exists_eq_sq_of_isRoot {R : ℝ} (hR : 0 < R) {odd : Bool} {k : ModeKind} {l : ℕ} {α : ℝ}
    (hl : 1 ≤ l) (h : IsRoot k l α) (hpar : modeParity k l = sectorSign odd)
    (hγ : k = .meridional → α ^ 2 ≠ l * (l - 1) * (l + 2)) {lam : ℕ → ℝ}
    {ψ : ℕ → sectorSubmodule R odd}
    (heig : ∀ n v, sectorEnergyForm R 0 odd (ψ n) v =
      lam n * ⟪sectorValue R odd (ψ n), sectorValue R odd v⟫)
    (hcomplete : ∀ v, (∀ n, ⟪sectorValue R odd (ψ n), sectorValue R odd v⟫ = 0) →
      sectorValue R odd v = 0) :
    ∃ n, lam n = (α / R) ^ 2 := by
  obtain ⟨hα, hb⟩ := isRoot_iff.mp h
  have hparity : ∀ x, besselBasis R k l α (equatorialReflection x) =
      sectorSign odd • equatorialReflection (besselBasis R k l α x) := fun x ↦ by
    rw [← hpar]
    exact besselBasis_equatorialReflection R k l (Or.inr hα.ne') x
  refine exists_eq_of_sector_eigen heig hcomplete
    (smoothSectorField R odd (besselBasis_contDiff R k l α)
      (besselBasis_divergence_eq_zero R k l α)
      (besselBasis_isEquivariantUnderAxisRotation R k l α) hparity) ?_ fun v ↦ ?_
  · intro h0
    have hself : ⟪sectorValue R odd (smoothSectorField R odd (besselBasis_contDiff R k l α)
          (besselBasis_divergence_eq_zero R k l α)
          (besselBasis_isEquivariantUnderAxisRotation R k l α) hparity),
        sectorValue R odd (smoothSectorField R odd (besselBasis_contDiff R k l α)
          (besselBasis_divergence_eq_zero R k l α)
          (besselBasis_isEquivariantUnderAxisRotation R k l α) hparity)⟫ =
        ∫ x in Metric.ball (0 : ℝ^3) R, ⟪besselBasis R k l α x, besselBasis R k l α x⟫ := by
      rw [sectorValue_apply]
      exact inner_ballValueCLM_smoothSectorField_smoothSectorField _ _ _ _ _ _ _ _
    have hpos := integral_norm_sq_besselBasis_pos hR hl hα hγ
    rw [h0, inner_zero_left] at hself
    simp only [real_inner_self_eq_norm_sq] at hself
    exact hpos.ne hself
  · rw [sectorEnergyForm_symm, sectorEnergyForm_smoothSectorField_besselBasis hR hb hparity v,
      add_zero, sectorValue_apply, sectorValue_apply, real_inner_comm]

/-- **The eigenvalue `0` occurs in the odd sector** (Lemma 4, the first eigenpair): `e_z` is a
nonzero eigenfunction of the odd sector with eigenvalue `0`, so `0` is a term of every complete
sequence of eigenvalues of the odd sector. -/
theorem exists_eq_zero_of_odd {R : ℝ} (hR : 0 < R) {lam : ℕ → ℝ}
    {ψ : ℕ → sectorSubmodule R true}
    (heig : ∀ n v, sectorEnergyForm R 0 true (ψ n) v =
      lam n * ⟪sectorValue R true (ψ n), sectorValue R true v⟫)
    (hcomplete : ∀ v, (∀ n, ⟪sectorValue R true (ψ n), sectorValue R true v⟫ = 0) →
      sectorValue R true v = 0) :
    ∃ n, lam n = 0 := by
  refine exists_eq_of_sector_eigen heig hcomplete (zeroModeSectorField R) ?_ fun v ↦ ?_
  · intro h0
    have hself : ⟪sectorValue R true (zeroModeSectorField R),
        sectorValue R true (zeroModeSectorField R)⟫ =
        ∫ x in Metric.ball (0 : ℝ^3) R, ⟪zeroMode x, zeroMode x⟫ := by
      rw [sectorValue_apply]
      unfold zeroModeSectorField
      exact inner_ballValueCLM_smoothSectorField_smoothSectorField _ _ _ _ _ _ _ _
    rw [h0, inner_zero_left] at hself
    have hone : ∀ x : ℝ^3, ⟪zeroMode x, zeroMode x⟫ = (1 : ℝ) := fun x ↦ by
      simp [zeroMode]
    simp only [hone] at hself
    rw [setIntegral_const, smul_eq_mul, mul_one] at hself
    have hpos : 0 < (volume.real (Metric.ball (0 : ℝ^3) R)) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne
    exact hpos.ne hself
  · rw [sectorEnergyForm_symm, sectorEnergyForm_zeroModeSectorField, energyPairing_zeroMode,
      zero_mul, zero_mul]

/-- **Equation (6.2) and Lemma 4** (v3, pp. 61-62), in each symmetry sector of the ball
`B(0, R)`. Let `V` be the divergence-free axisymmetric fields of `H¹(B(0, R))³` of one parity.
There are numbers `0 ≤ λ_0 ≤ λ_1 ≤ ⋯ → ∞` and fields `ψ_n ∈ V` with `‖ψ_n‖_{L²} = 1` such that

1. `λ_n = sup_{dim V_n = n} inf_{u ∈ V, u ⟂ V_n} ‖∇u‖² / ‖u‖²` (6.2): `λ_n` is the largest `r`
   for which some `n`-dimensional `V_n ⊆ V` has `r ‖u‖² ≤ ‖∇u‖²` for all `u ∈ V` that are
   `L²`-orthogonal to `V_n`;
2. `ψ_n` is an eigenfunction, `⟨∇ψ_n, ∇v⟩ = λ_n ⟨ψ_n, v⟩` on `V`, and the `ψ_n` are complete;
3. every `λ_n ≠ 0` is `(α / R)²` for a positive root `α` of (6.3) or of (6.4), of some degree
   `l ≥ 1`, whose mode has the parity of the sector;
4. if `λ_n = 0`, the sector is the odd one and `ψ_n` is a multiple of `e_z` almost everywhere
   on the ball: "a zero eigenmode `(λ_0, ψ_0) = (0, (cos θ, -sin θ, 0))`";
5. the eigenvalue of every eigenfunction in `V` is one of the `λ_n`;
6. for every positive root `α` of (6.3), or of (6.4) with `α² ≠ l(l-1)(l+2)`, of degree `l ≥ 1`,
   whose mode has the parity of the sector, `(α / R)²` is one of the `λ_n`;
7. in the odd sector `λ_0 = 0`.

Clauses 1 and 2 are `exists_sector_spectrum`; clause 3 is `exists_isRoot_of_sector_eigen`,
clause 4 is `ae_eq_smul_zeroMode_of_sector_eigen_zero`, and clauses 5 to 7 are
`exists_eq_of_sector_eigen`, `exists_eq_sq_of_isRoot` and `exists_eq_zero_of_odd`. -/
theorem exists_maxmin_eigenpairs {R : ℝ} (hR : 0 < R) (odd : Bool) :
    ∃ (lam : ℕ → ℝ) (ψ : ℕ → sectorSubmodule R odd),
      Monotone lam ∧ Tendsto lam atTop atTop ∧
      (∀ n, 0 ≤ lam n ∧ ‖sectorValue R odd (ψ n)‖ = 1 ∧ ∀ v, sectorEnergyForm R 0 odd (ψ n) v =
        lam n * ⟪sectorValue R odd (ψ n), sectorValue R odd v⟫) ∧
      (∀ v, (∀ n, ⟪sectorValue R odd (ψ n), sectorValue R odd v⟫ = 0) →
        sectorValue R odd v = 0) ∧
      (∀ n, IsGreatest {r : ℝ | ∃ W : Submodule ℝ (sectorSubmodule R odd),
        FiniteDimensional ℝ W ∧ Module.finrank ℝ W = n ∧
          ∀ v, (∀ w ∈ W, ⟪sectorValue R odd w, sectorValue R odd v⟫ = 0) →
            r * ‖sectorValue R odd v‖ ^ 2 ≤ sectorEnergyForm R 0 odd v v} (lam n)) ∧
      (∀ n, lam n ≠ 0 → ∃ k l α, 1 ≤ l ∧ IsRoot k l α ∧ modeParity k l = sectorSign odd ∧
        lam n = (α / R) ^ 2) ∧
      (∀ n, lam n = 0 → odd = true ∧ ∃ c : ℝ, (sectorValue R odd (ψ n) : ℝ^3 → ℝ^3)
        =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) R)] fun x ↦ c • zeroMode x) ∧
      (∀ (μ : ℝ) (u : sectorSubmodule R odd), sectorValue R odd u ≠ 0 →
        (∀ v, sectorEnergyForm R 0 odd u v =
          μ * ⟪sectorValue R odd u, sectorValue R odd v⟫) → ∃ n, lam n = μ) ∧
      (∀ (k : ModeKind) (l : ℕ) (α : ℝ), 1 ≤ l → IsRoot k l α →
        modeParity k l = sectorSign odd →
          (k = .meridional → α ^ 2 ≠ l * (l - 1) * (l + 2)) → ∃ n, lam n = (α / R) ^ 2) ∧
      (odd = true → lam 0 = 0) := by
  obtain ⟨lam, ψ, hmono, htend, hprop, hcomplete, hmaxmin⟩ := exists_sector_spectrum hR odd
  have hne (n : ℕ) : sectorValue R odd (ψ n) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [(hprop n).2.1]; exact one_ne_zero)
  have heig (n : ℕ) (v : sectorSubmodule R odd) : sectorEnergyForm R 0 odd (ψ n) v =
      lam n * ⟪sectorValue R odd (ψ n), sectorValue R odd v⟫ := (hprop n).2.2 v
  refine ⟨lam, ψ, hmono, htend, hprop, hcomplete, hmaxmin, fun n hn ↦
    exists_isRoot_of_sector_eigen hR hn (ψ n) (hne n) (hprop n).2.2, fun n hn ↦ ?_,
    fun μ u hu hweak ↦ exists_eq_of_sector_eigen heig hcomplete u hu hweak,
    fun k l α hl h hpar hγ ↦ exists_eq_sq_of_isRoot hR hl h hpar hγ heig hcomplete,
    fun hodd ↦ ?_⟩
  · have hzero : ∀ v, sectorEnergyForm R 0 odd (ψ n) v = 0 := fun v ↦ by
      rw [(hprop n).2.2 v, hn, zero_mul]
    obtain ⟨c, hc, hae⟩ := ae_eq_smul_zeroMode_of_sector_eigen_zero hR (ψ n) hzero
    refine ⟨?_, c, hae⟩
    cases odd with
    | true => rfl
    | false =>
      exact absurd (sectorValue_eq_zero_of_energy_eq_zero hR (ψ n) (hzero (ψ n))) (hne n)
  · subst hodd
    obtain ⟨n, hn⟩ := exists_eq_zero_of_odd hR heig hcomplete
    exact le_antisymm ((hmono (Nat.zero_le n)).trans_eq hn) (hprop 0).1

end NavierStokes.Nonuniqueness.Exact.Ball
