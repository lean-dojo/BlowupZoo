/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerBands
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerLines
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerRows
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthRows
public import NavierStokes.Nonuniqueness.Exact.Compensation.FluidRows

/-!
# The inequality (4.71) for the November data

## Motivation

The inequality (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42; it is (6.1), p. 60)
says that `(∇Ū + ∇ᵀŪ)/2 + η₁ I + Q ⪰ 0` with `η₁ = 0.1909` at every point `x ≠ 0`. It is the
pointwise input of the energy estimate of the linearized operator. Does it hold for the
November profile and the stored expansion of `Q`?

## The idea

Yes. `November.strain_compensation_of_inner_rows` reduced the inequality to the frame form of
`G + Q` for `β ∈ (0, 869 π / 2820]`, `θ ∈ [0, π/2]`, with `Q` at `t = (11 π / 32) tan β`. Such a `β`
lies in a row of cells `j < 869` of the mesh `β_j = j π / 2820`. The kernel has run the tests of
every row (`modelTest_all`), the tests of the stored rows and of their fourth differences
(`rowTest_all`, `fourthTest_all`), and the checks of the places of the lines (`lines_ok`). The
numbers of the band of the row satisfy `BandNumbers` (`bandNumbers_all`). So `cell_lower`
gives the bound on the row.

## Main results

* `Strain.inner_lower` (one example, the November data): for `β ∈ (0, 869 π / 2820]`,
  `θ ∈ [0, π/2]` and every `w`, the form of `G + Q` is at least `-η₁ |w|²`. No hypothesis.
* `strain_compensation` (one example, the November data): the inequality (4.71),
  `StrainCompensation`. No hypothesis.

## Relations

`Strain.cell_lower` (`Strain/Inner.lean`), `innerRow_spec` (`Compensation/InnerChecks.lean`),
`Strain.modelTest_all`, `Strain.rowTest_all`, `Strain.fourthTest_all`, `Strain.lines_ok`,
`Strain.rowLines_ok`, `Strain.bandNumbers_all`, `Strain.place_of_lineCheck`,
`strain_compensation_of_inner_rows` (`Compensation/FluidRows.lean`), which holds the bound outside
the rows `j < 869` (`Strain.outer_lower`) and the certificate of (4.70). `StrainCompensation` is a
hypothesis of `November.exists_profilePerturbation_of_remaining`
(`Exact/Candidates/Certified.lean`), `le_profileForm_even` (`Candidates/ProfilePerturbation.lean`)
and `le_finiteRankForm_odd` (`Candidates/EigenpairPerturbation.lean`).
`November.exists_profilePerturbation` (`Exact/Candidates/CertifiedBounds.lean`) applies the first to
`strain_compensation`, and `NumericalBounds.of_remaining` there puts `strain_compensation` into the
record `Printed`, from which the other two take it.

## What stays open

Nothing for (4.71). `StrainCompensation` is the statement of `Exact/Ball/NovemberSetting.lean` about
`November.Q`, the field of the stored expansion. What is not checked about that reading of the
authors' data is listed in `Exact/Compensation/November.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Exact.Compensation CAS.Numerics
  PDE.Analysis.Approximation Set Finset Matrix

namespace Strain

/-- **The bound (4.71) inside the ball, on the rows of cells.** For `β ∈ (0, 869 π / 2820]`,
`θ ∈ [0, π/2]` and every `w`, the form of the symmetric part `G` of the frame matrix of `∇Ū`
plus the frame matrix of `Q` at `t = (11 π / 32) tan β` is at least `-η₁ |w|²`. The point lies
in a row of cells `j < 869`; the tests of the row, of the stored rows and of the lines, which
the kernel has run, and the numbers of the band of the row give the bound by `cell_lower`. -/
theorem inner_lower {β θ : ℝ} (hβ : β ∈ Ioc 0 (869 * meshStep)) (hθ : θ ∈ Icc 0 (Real.pi / 2))
    (w : Fin 3 → ℝ) :
    -eta1 * ∑ i, w i ^ 2 ≤ ∑ e, symmetricSixWeight w e * (entryTable e).eval β θ +
      w ⬝ᵥ compensation.normalizedMatrix (11 * Real.pi / 32 * Real.tan β) θ *ᵥ w := by
  obtain ⟨j, hj, hβj⟩ := exists_uniform_cell (x₀ := 0) (h := meshStep) (N := 869) (by norm_num)
    meshStep_pos (x := β) ⟨hβ.1.le, by
      rw [zero_add]
      push_cast
      exact hβ.2⟩
  have hβ' : β ∈ Icc ((j : ℝ) * meshStep) (j * meshStep + meshStep) :=
    ⟨by linarith [hβj.1], by linarith [hβj.2]⟩
  obtain ⟨lo, hi, F2n, E1n, c₀, c₁, e₀, e₁, hN⟩ := bandNumbers_all (j / 32) (by omega)
  have facts := innerRow_spec (modelTest_all j hj)
  exact cell_lower rowTest_all fourthTest_all hN hj facts
    (fun q hq ↦ place_of_lineCheck (lines_ok (k := j / 32) (i := rowFirst j + q) (by omega) (by
      have := rowLines_ok hj
      omega)))
    hβ' hθ w

end Strain

/-- **The inequality (4.71) for the November data** (Hou, Wang and Yang, arXiv:2509.25116v3,
p. 42, and (6.1), p. 60): `(∇Ū + ∇ᵀŪ)/2 + η₁ I + Q ⪰ 0` with `η₁ = 0.1909` at every point
`x ≠ 0`, for the November profile and the stored expansion of `Q`. It has no hypothesis: the
bound inside the ball on the rows `j < 869` of the mesh is `Strain.inner_lower`, and
`strain_compensation_of_inner_rows` holds the rest (the outer bound and the certificate of (4.70)).
It is the pointwise input of the energy estimate of Section 4.5.1. -/
theorem strain_compensation : StrainCompensation :=
  strain_compensation_of_inner_rows fun β hβ θ hθ w ↦ by
    have key := Strain.inner_lower hβ hθ w
    have esum : ∑ i, ∑ j, w i * w j * ((profile.gradientTrig i j).eval β θ +
        compensation.normalizedMatrix (11 * Real.pi / 32 * Real.tan β) θ i j) =
        ∑ i, ∑ j, w i * w j * (profile.gradientTrig i j).eval β θ +
          w ⬝ᵥ compensation.normalizedMatrix (11 * Real.pi / 32 * Real.tan β) θ *ᵥ w := by
      rw [← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ ↦ by ring
    rw [esum, profile.sum_mul_gradientTrig_eq_sym]
    exact key

end NavierStokes.Nonuniqueness.Exact.November
