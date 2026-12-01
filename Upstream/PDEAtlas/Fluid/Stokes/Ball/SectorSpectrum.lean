/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Fluid.Stokes.Ball.BasisSector
public import Upstream.PDEAtlas.Analysis.Variational.MaxMin
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.SphericalBessel.ZeroSequence
public import PDE.Fluid.Stokes.Ball.AzimuthalRoots
public import PDE.Analysis.InnerProductSpace.FactorThrough

/-!
# The spectrum of the ball in a symmetry sector, with the max-min formula

## Motivation

The Neumann-type Stokes problem on a ball minimizes `‖∇u‖² / ‖u‖²` over divergence-free
axisymmetric fields with no boundary condition. Does it have a discrete spectrum with a complete
family of eigenfunctions in each symmetry sector, and are the eigenvalues given by the max-min
formula (6.2) of Hou, Wang and Yang?

## The idea

On the sector subspace `V` of `H¹(B(0, R))³` the form `⟨∇u, ∇v⟩ + ⟨u, v⟩` is coercive and the
embedding into `L²` is compact (Rellich), so the abstract theory gives ordered eigenvalues, a
complete family of eigenfunctions and the max-min formula, once the `L²` closure of `V` is known
to be infinite-dimensional. It is: the azimuthal modes of the degrees of one parity are nonzero
and pairwise orthogonal, and each degree has one, because the azimuthal boundary function has a
root between `0` and a positive zero of `j_l`. Subtracting `‖u‖²` turns the eigenvalues of the
coercive form into those of the gradient form.

## Main results

All of them hold for every radius `R > 0` and both sectors (scope: all).

* `exists_azimuthal_root`: a positive azimuthal root in every degree `l ≥ 1`.
* `not_finiteDimensional_closure_range_sectorValue`: the sector spaces are infinite-dimensional
  in `L²`.
* `exists_sector_spectrum`: the ordered eigenvalues `0 ≤ λ_0 ≤ λ_1 ≤ ⋯ → ∞` of the gradient
  form on the sector, with normalized, complete eigenfunctions and the max-min formula.

## Relations

`exists_sector_spectrum` is `exists_ordered_weakEigenfunctions_maxmin` for
`sectorEnergyForm R 1 odd` and `sectorValue R odd`, with `isCoercive_sectorEnergyForm` and
`isCompactOperator_ballValueCLM`. `NavierStokes.Nonuniqueness.Exact.Ball.exists_maxmin_eigenpairs`
adds that the nonzero eigenvalues are `(α / R)²` for roots `α` of the paper's equations (6.3) and
(6.4), through `eigen_mem_closure_modes_H1`, and that every such root occurs.

## What stays open

The eigenvalues are not matched one by one with the roots in increasing order, and their
multiplicities are not computed.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3), (6.2), p. 61, and Remark 11, p. 62.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter PDE.CoordinateSystems PDE.Analysis.Variational
open PDE.Analysis.SpecialFunctions
open scoped RealInnerProductSpace

namespace PDE.Fluid.Stokes.Ball

/-- For every degree `l ≥ 1` the azimuthal boundary function has a positive root, between `0`
and a positive zero of `j_l`. -/
theorem exists_azimuthal_root {l : ℕ} (hl : 1 ≤ l) :
    ∃ α, 0 < α ∧ boundaryFunction .azimuthal l α = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  obtain ⟨b, hb, -, hjb⟩ := exists_gt_sphericalBesselJ_eq_zero (m + 1) 0
  obtain ⟨α, hα, hroot⟩ :=
    exists_azimuthal_root_of_consecutive le_rfl hb (sphericalBesselJ_succ_zero m) hjb
  exact ⟨α, hα.1, hroot⟩

/-- The degree of the `m`-th azimuthal mode of a sector: the odd degrees in the even sector and
the even degrees in the odd sector. -/
def sectorDegree (odd : Bool) (m : ℕ) : ℕ :=
  if odd then 2 * m + 2 else 2 * m + 1

/-- The azimuthal modes of the degrees `sectorDegree odd m` have the parity of the sector. -/
theorem modeParity_azimuthal_sectorDegree (odd : Bool) (m : ℕ) :
    modeParity .azimuthal (sectorDegree odd m) = sectorSign odd := by
  cases odd <;> simp [sectorDegree, modeParity, sectorSign, pow_add, pow_mul]

/-- **The sector spaces are infinite-dimensional in `L²`.** The closure in `L²(B(0, R); ℝ³)` of
the values of the sector fields is not finite-dimensional: it contains the azimuthal modes of
infinitely many degrees, which are nonzero and pairwise orthogonal. -/
theorem not_finiteDimensional_closure_range_sectorValue {R : ℝ} (hR : 0 < R) (odd : Bool) :
    ¬FiniteDimensional ℝ (LinearMap.range (sectorValue R odd : sectorSubmodule R odd →ₗ[ℝ]
      Lp (ℝ^3) 2 (volume.restrict (Metric.ball (0 : ℝ^3) R)))).topologicalClosure := by
  intro hfd
  have hl (m : ℕ) : 1 ≤ sectorDegree odd m := by
    unfold sectorDegree
    split_ifs <;> omega
  choose α hα hroot using fun m ↦ exists_azimuthal_root (hl m)
  have hpar (m : ℕ) (x : ℝ^3) :
      mode R .azimuthal (sectorDegree odd m) (α m) (equatorialReflection x) =
        sectorSign odd • equatorialReflection (mode R .azimuthal (sectorDegree odd m) (α m) x) := by
    rw [mode_equatorialReflection, modeParity_azimuthal_sectorDegree]
  let Ψ (m : ℕ) : sectorSubmodule R odd :=
    smoothSectorField R odd (mode_contDiff R .azimuthal (sectorDegree odd m) (α m))
      (mode_divergence_eq_zero R .azimuthal (sectorDegree odd m) (α m))
      (mode_isEquivariantUnderAxisRotation R .azimuthal (sectorDegree odd m) (α m)) (hpar m)
  let w (m : ℕ) : (LinearMap.range (sectorValue R odd : sectorSubmodule R odd →ₗ[ℝ]
      Lp (ℝ^3) 2 (volume.restrict (Metric.ball (0 : ℝ^3) R)))).topologicalClosure :=
    ⟨sectorValue R odd (Ψ m), Submodule.le_topologicalClosure _ ⟨Ψ m, rfl⟩⟩
  have hinner (m n : ℕ) : ⟪w m, w n⟫ = ∫ x in Metric.ball (0 : ℝ^3) R,
      ⟪mode R .azimuthal (sectorDegree odd m) (α m) x,
        mode R .azimuthal (sectorDegree odd n) (α n) x⟫ :=
    inner_ballValueCLM_smoothSectorField_smoothSectorField
      (mode_contDiff R .azimuthal (sectorDegree odd m) (α m))
      (mode_divergence_eq_zero R .azimuthal (sectorDegree odd m) (α m))
      (mode_isEquivariantUnderAxisRotation R .azimuthal (sectorDegree odd m) (α m)) (hpar m)
      (mode_contDiff R .azimuthal (sectorDegree odd n) (α n))
      (mode_divergence_eq_zero R .azimuthal (sectorDegree odd n) (α n))
      (mode_isEquivariantUnderAxisRotation R .azimuthal (sectorDegree odd n) (α n)) (hpar n)
  have hlin : LinearIndependent ℝ w := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun m h ↦ ?_) fun m n hmn ↦ ?_
    · have hself := hinner m m
      rw [h, inner_zero_left] at hself
      simp only [real_inner_self_eq_norm_sq] at hself
      exact (integral_norm_sq_mode_pos hR .azimuthal (hl m) (hα m).ne').ne hself
    · change ⟪w m, w n⟫ = 0
      rw [hinner]
      refine integral_inner_mode_eq_zero_of_ne R _ _ fun h ↦ hmn ?_
      have hd : sectorDegree odd m = sectorDegree odd n := (Prod.mk.injEq .. ▸ h).2
      unfold sectorDegree at hd
      split_ifs at hd <;> omega
  have := hlin.finite_of_isNoetherian
  exact not_finite ℕ

/-- **The spectrum of the ball in a symmetry sector, with the max-min formula.** On the space
`V` of divergence-free fields of `H¹(B(0, R))³` in the sector `odd` there are numbers
`λ_0 ≤ λ_1 ≤ ⋯ → ∞`, all nonnegative, and fields `ψ_n ∈ V` with `‖ψ_n‖_{L²} = 1` such that

* `ψ_n` is a weak eigenfunction: `⟨∇ψ_n, ∇v⟩ = λ_n ⟨ψ_n, v⟩` for every `v ∈ V`;
* the `ψ_n` are complete: a field of `V` that is `L²`-orthogonal to all of them has value `0`;
* `λ_n = max_{dim W = n} min_{v ⟂ W} ‖∇v‖² / ‖v‖²`: `λ_n` is the largest `r` for which some
  subspace `W ⊆ V` of dimension `n` has `r ‖v‖² ≤ ‖∇v‖²` for every `v ∈ V` that is
  `L²`-orthogonal to `W`.

Here `⟨∇u, ∇v⟩` is `sectorEnergyForm R 0 odd u v`. The form `⟨∇u, ∇v⟩ + ⟨u, v⟩` is coercive on
`V` and the embedding into `L²` is compact, so `exists_ordered_weakEigenfunctions_maxmin` gives
its ordered eigenvalues `λ_n + 1` with the max-min formula, and subtracting `‖v‖²` gives the
statement. -/
theorem exists_sector_spectrum {R : ℝ} (hR : 0 < R) (odd : Bool) :
    ∃ (lam : ℕ → ℝ) (ψ : ℕ → sectorSubmodule R odd),
      Monotone lam ∧ Tendsto lam atTop atTop ∧
      (∀ n, 0 ≤ lam n ∧ ‖sectorValue R odd (ψ n)‖ = 1 ∧ ∀ v, sectorEnergyForm R 0 odd (ψ n) v =
        lam n * ⟪sectorValue R odd (ψ n), sectorValue R odd v⟫) ∧
      (∀ v, (∀ n, ⟪sectorValue R odd (ψ n), sectorValue R odd v⟫ = 0) →
        sectorValue R odd v = 0) ∧
      ∀ n, IsGreatest {r : ℝ | ∃ W : Submodule ℝ (sectorSubmodule R odd),
        FiniteDimensional ℝ W ∧ Module.finrank ℝ W = n ∧
          ∀ v, (∀ w ∈ W, ⟪sectorValue R odd w, sectorValue R odd v⟫ = 0) →
            r * ‖sectorValue R odd v‖ ^ 2 ≤ sectorEnergyForm R 0 odd v v} (lam n) := by
  have : CompleteSpace (sectorSubmodule R odd) :=
    (isClosed_sectorSubmodule R odd).completeSpace_coe
  obtain ⟨lambda, u, hmono, htend, hprop, hcomplete, hmaxmin⟩ :=
    exists_ordered_weakEigenfunctions_maxmin (sectorEnergyForm R 1 odd)
      (isCoercive_sectorEnergyForm one_pos odd) sectorEnergyForm_symm (sectorValue R odd)
      ((isCompactOperator_ballValueCLM hR).comp_clm _)
      (not_finiteDimensional_closure_range_sectorValue hR odd)
  have hshift (v w : sectorSubmodule R odd) := sectorEnergyForm_eq_zero_add 1 v w
  have hweak (n : ℕ) (v : sectorSubmodule R odd) : sectorEnergyForm R 0 odd (u n) v =
      (lambda n - 1) * ⟪sectorValue R odd (u n), sectorValue R odd v⟫ := by
    have h := (hprop n).2.2 v
    rw [hshift] at h
    linarith
  refine ⟨fun n ↦ lambda n - 1, u, fun m n h ↦ sub_le_sub_right (hmono h) 1,
    tendsto_atTop_add_const_right _ (-1) htend, fun n ↦ ⟨?_, (hprop n).2.1, hweak n⟩,
    hcomplete, fun n ↦ ⟨?_, ?_⟩⟩
  · -- `λ_n = ‖∇ψ_n‖² ≥ 0`
    have h := hweak n (u n)
    rw [real_inner_self_eq_norm_sq, (hprop n).2.1, one_pow, mul_one, sectorEnergyForm_apply,
      zero_mul, add_zero, real_inner_self_eq_norm_sq] at h
    change 0 ≤ lambda n - 1
    rw [← h]
    positivity
  · obtain ⟨W, hfd, hdim, hW⟩ := (hmaxmin n).1
    refine ⟨W, hfd, hdim, fun v hv ↦ ?_⟩
    have h := hW v hv
    rw [hshift, real_inner_self_eq_norm_sq] at h
    linarith
  · rintro r ⟨W, hfd, hdim, hW⟩
    have hr : r + 1 ∈ {r' : ℝ | ∃ W : Submodule ℝ (sectorSubmodule R odd),
        FiniteDimensional ℝ W ∧ Module.finrank ℝ W = n ∧
          ∀ v, (∀ w ∈ W, ⟪sectorValue R odd w, sectorValue R odd v⟫ = 0) →
            r' * ‖sectorValue R odd v‖ ^ 2 ≤ sectorEnergyForm R 1 odd v v} :=
      ⟨W, hfd, hdim, fun v hv ↦ by
        have h := hW v hv
        rw [hshift, real_inner_self_eq_norm_sq]
        linarith⟩
    have h := (hmaxmin n).2 hr
    change r ≤ lambda n - 1
    linarith

end PDE.Fluid.Stokes.Ball
