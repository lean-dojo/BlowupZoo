/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.Eigenpair
public import NavierStokes.Nonuniqueness.Exact.Candidates.EigenpairRegularity
public import PDE.Fluid.Incompressible.DistributionalDivergence
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Scaling
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.Normalize
import CAS.Numerics.Tactic

/-!
# The normalized eigenfunction of the November data has norm one

## Motivation

Assumption 1 of arXiv:2509.25116v3 (pp. 5-6) asks that `v̄` is normalized, `‖v̄‖_{L²} = 1`, smooth
away from the origin and divergence free, and that the residual `E^v` is in `L²`. The November
`v̄` is the raw field of `up_eig.mat` divided by its `L²` norm. Does the division make sense,
and which clauses of Assumption 1 on `v̄` follow from the way the field is built?

## The idea

The division makes sense when the norm of the raw field is neither zero nor infinite. It is
finite because a field of this basis decays like `|x|⁻²`. It is not zero because the field is
continuous and does not vanish at the origin: there it is `a e_z`, where `a` is the sum of the
300 radial coefficients of the first column, and the kernel adds these 300 binary64 numbers
exactly: `a = 3695641941737726404134484099 / 2¹⁰⁴`, about `1.82·10⁻⁴`.

The other clauses pass from the raw field to its constant multiple `v̄`: square integrable,
smooth away from the origin, divergence free in the sense of distributions, with the bounds
that put `ξ·∇v̄`, `Δv̄` and the linearized residual in `L²`. The pressure `q̄` has a square
integrable gradient. So the residual of the eigenpair equation is in `L²` for every number in
the place of the eigenvalue.

## Main results

All for one example, the November data.

* `rawEigenfunction_scale`: the radius is `22 tan β`.
* `sum_radial_first_column`, `rawEigenfunction_zero`: the value at the origin, exactly.
* `rawNorm_pos`: the `L²` norm of the raw field is positive.
* `memLp_vbar`, `eLpNorm_vbar`: `v̄ ∈ L²` and `‖v̄‖_{L²} = 1`.
* `contDiffOn_vbar`, `divergenceFree_vbar`, `decayingFieldBounds_vbar`, `exists_bound_vbar`,
  `exists_bound_fderiv_vbar`: the clauses on `v̄`, and `v̄`, `∇v̄` are bounded.
* `memLp_gradient_qbar`, `memLp_eigenResidual`: `∇q̄ ∈ L²`, and `E_λ ∈ L²` for every `λ`.

## Relations

The regularity is that of every coefficient array of this basis,
`Eigenpair.CandidateCoefficients.memLp_two_cartesianVelocity`, `contDiffAt_cartesianVelocity`,
`distributionallyDivergenceFree_cartesianVelocity`, `decayingFieldBounds` and
`cartesianVelocity_zero` (`Candidates/EigenpairRegularity.lean`), with
`DecayingFieldBounds.const_smul`. The residual is level 8's
`memLp_two_linearizedVelocityResidual` at the November profile, whose bounds are
`CandidateCoefficients.baseFieldBounds`, and the pressure is
`FiniteRank.OddCoefficients.memLp_two_gradient_cartesianPressure`. The normalization is
`PDE.Analysis.eLpNorm_toReal_inv_smul` (staged in `Upstream/`), and the gradient of the
pressure scales by level 8's `NavierStokes.gradient_const_smul_field`.
`Candidates/Correction.lean` uses these facts for the orthogonality `⟨E^v, v̄⟩ = 0`.

## What stays open

`H²_loc` for `v̄` in the Sobolev classes of PDEAtlas is not proved here: the classical second
derivatives are square integrable, but the element of `W^{2,2}` on bounded sets is not built.
The four numbers (4.66) to (4.69) are not proved here: (4.66) and (4.67) are the subject of
`Candidates/Correction.lean` and of the family `ExactCert/EigenResidual`, and (4.68), (4.69)
follow from the row checks of that family (`EigenResidual.norm_vbar_le_of_rows`,
`EigenResidual.norm_grad_vbar_le_of_rows`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory SpectralProfile CAS.Numerics
open scoped ENNReal RealInnerProductSpace ContDiff

/-- The radius of the raw eigenfunction of the November data is `22 tan β`. -/
theorem rawEigenfunction_scale : rawEigenfunction.scale = 22 := by
  have h : binary64DyadicValue Data.Eigenpair.scale = 22 := by cega
  simp [rawEigenfunction, Data.Field.oddCandidate, Data.Eigenpair.field, h]

/-- The scale of the raw eigenfunction is positive. -/
theorem rawEigenfunction_scale_pos : 0 < rawEigenfunction.scale := by
  rw [rawEigenfunction_scale]
  norm_num

/-- **The first column adds up to a nonzero number.** The 300 radial coefficients of the first
column of `up_eig.mat`, added exactly by the kernel: `3695641941737726404134484099 / 2¹⁰⁴`. -/
theorem sum_radial_first_column :
    ∑ m ∈ Finset.range 300, Data.value Data.Eigenpair.u1 m 0 =
      3695641941737726404134484099 / 2 ^ 104 := by
  cega

/-- **The raw eigenfunction at the origin** is `a e_z` with
`a = 3695641941737726404134484099 / 2¹⁰⁴`, about `1.82·10⁻⁴`. -/
theorem rawEigenfunction_zero : rawEigenfunction.cartesianVelocity 0 =
    (3695641941737726404134484099 / 2 ^ 104 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have hcol : rawEigenfunction.originAxialCoefficient =
      ∑ m : Fin 300, ((Data.value Data.Eigenpair.u1 m 0 : ℚ) : ℝ) := by
    rw [Eigenpair.CandidateCoefficients.originAxialCoefficient]
    refine (Finset.sum_eq_single (⟨0, by norm_num⟩ : Fin 150) (fun l _ hl ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    · have hl' : l.val ≠ 0 := fun h ↦ hl (Fin.ext h)
      simp only [hl', ite_false]
    · simp only [ite_true]
      rfl
  rw [rawEigenfunction.cartesianVelocity_zero, hcol,
    Fin.sum_univ_eq_sum_range (fun m ↦ ((Data.value Data.Eigenpair.u1 m 0 : ℚ) : ℝ)) 300,
    ← Rat.cast_sum, sum_radial_first_column]
  norm_num

/-- The raw eigenfunction does not vanish at the origin. -/
theorem rawEigenfunction_zero_ne : rawEigenfunction.cartesianVelocity 0 ≠ 0 := by
  rw [rawEigenfunction_zero]
  refine smul_ne_zero (by positivity) fun h ↦ ?_
  simpa using congrArg (fun v : ℝ^3 ↦ v 2) h

/-- The raw eigenfunction is square integrable on `ℝ³`. -/
theorem memLp_rawEigenfunction : MemLp rawEigenfunction.cartesianVelocity 2 volume :=
  rawEigenfunction.memLp_two_cartesianVelocity rawEigenfunction_scale_pos

/-- The `L²` norm of the raw eigenfunction is not zero: the field is continuous and does not
vanish at the origin. -/
theorem eLpNorm_rawEigenfunction_ne_zero :
    eLpNorm rawEigenfunction.cartesianVelocity 2 volume ≠ 0 :=
  PDE.Analysis.eLpNorm_ne_zero_of_continuous rawEigenfunction.continuous_cartesianVelocity
    rawEigenfunction_zero_ne (by norm_num)

/-- **The norm of the raw eigenfunction is positive**, so the division in `v̄` is by a positive
number. -/
theorem rawNorm_pos : 0 < rawNorm :=
  ENNReal.toReal_pos eLpNorm_rawEigenfunction_ne_zero memLp_rawEigenfunction.eLpNorm_ne_top

/-- **`v̄ ∈ L²(ℝ³)`**, a clause of Assumption 1. -/
theorem memLp_vbar : MemLp vbar 2 volume :=
  memLp_rawEigenfunction.const_smul rawNorm⁻¹

/-- **"`v̄` is normalized (i.e., `‖v̄‖_{L²} = 1`)"**, Assumption 1, p. 6. -/
theorem eLpNorm_vbar : eLpNorm vbar 2 volume = 1 :=
  PDE.Analysis.eLpNorm_toReal_inv_smul eLpNorm_rawEigenfunction_ne_zero
    memLp_rawEigenfunction.eLpNorm_ne_top

/-- **"`v̄ ∈ C^∞(ℝ³ ∖ {0})`"**, Assumption 1, p. 6. -/
theorem contDiffOn_vbar : ContDiffOn ℝ ∞ vbar {0}ᶜ := fun _ hx ↦
  ((rawEigenfunction.contDiffAt_cartesianVelocity hx).const_smul rawNorm⁻¹).contDiffWithinAt

/-- **"`div v̄ = 0`"**, Assumption 1, p. 6, in the sense of distributions on `ℝ³`. -/
theorem divergenceFree_vbar : IncompressibleFlow.DistributionallyDivergenceFree vbar :=
  IncompressibleFlow.DistributionallyDivergenceFree.const_smul rawNorm⁻¹
    rawEigenfunction.distributionallyDivergenceFree_cartesianVelocity

/-- `v̄` is a decaying field in the sense of level 8: continuous, square integrable, with a
derivative bounded by `C (1 + |x|)⁻³` and square integrable second derivatives. -/
theorem decayingFieldBounds_vbar : DecayingFieldBounds vbar :=
  (rawEigenfunction.decayingFieldBounds rawEigenfunction_scale_pos).const_smul rawNorm⁻¹

/-- `v̄` is bounded on `ℝ³`. -/
theorem exists_bound_vbar : ∃ C, ∀ x : ℝ^3, ‖vbar x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ :=
    rawEigenfunction.exists_one_add_norm_sq_bound_cartesianVelocity rawEigenfunction_scale_pos
  refine ⟨rawNorm⁻¹ * C, fun x ↦ ?_⟩
  rw [vbar, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 rawNorm_pos.le)]
  exact mul_le_mul_of_nonneg_left ((h x).trans (div_le_self hC
    (one_le_pow₀ (by linarith [norm_nonneg x])))) (inv_nonneg.2 rawNorm_pos.le)

/-- `∇v̄` is bounded on `ℝ³`. -/
theorem exists_bound_fderiv_vbar : ∃ C, ∀ x : ℝ^3, ‖fderiv ℝ vbar x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := decayingFieldBounds_vbar.fderiv_bound
  exact ⟨C, fun x ↦ (h x).trans (div_le_self hC (one_le_pow₀ (by linarith [norm_nonneg x])))⟩

/-- The gradient of the pressure `q̄` is square integrable on `ℝ³`. -/
theorem memLp_gradient_qbar : MemLp (gradient qbar) 2 volume := by
  have h := FiniteRank.OddCoefficients.memLp_two_gradient_cartesianPressure (M := 300) (L := 150)
    ⟨(binary64DyadicValue Data.Eigenpair.field.scale : ℚ), fun _ _ ↦ 0, fun _ _ ↦ 0,
      fun m l ↦ (Data.value Data.Eigenpair.field.p m l : ℚ)⟩ rawEigenfunction_scale_pos
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at h
  have hq : qbar = (-rawNorm⁻¹) • Data.Eigenpair.field.oddPressure :=
    funext fun y ↦ by rw [qbar, Pi.smul_apply, smul_eq_mul, neg_mul]
  rw [hq, NavierStokes.gradient_const_smul_field]
  exact h.const_smul (-rawNorm⁻¹)

/-- **The residual of the eigenpair equation is in `L²(ℝ³)`**, for every number in the place of
the eigenvalue. For `λ̄` this is the clause `E^v ∈ L²` of Assumption 1. -/
theorem memLp_eigenResidual (lam : ℝ) : MemLp (eigenResidual vbar qbar lam) 2 volume :=
  (memLp_two_linearizedVelocityResidual (profile.baseFieldBounds profile_scale_pos)
    decayingFieldBounds_vbar lam).add memLp_gradient_qbar

end NavierStokes.Nonuniqueness.Exact.November
