/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Amplification
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Determinant
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Residual
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.Amplification
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.Determinant
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.Residual

/-!
# An enclosure of an unstable eigenvalue of the exact profile

There are `μ ∈ (21/200, 3/25)` and a nonzero divergence-free odd axisymmetric `v ∈ H¹(ℝ³)³` with
`WeakEigenEquation exactProfile μ v` (**`exists_unstable_eigen_mem_Ioo`**). In the convention of
Hou, Wang and Yang (1.12) the linearization at the exact profile has the eigenvalue
`λ̃ = -μ ∈ (-0.12, -0.105)`.

The proof is the bracket criterion `exists_unstable_eigen_mem_Ioo_of_fields` at the shifts
`a = 21/200` and `b = 3/25`, for the frozen fields of the two families of 25 odd fields solved at
the shifts (`Shifted.Lower.family`, `Shifted.Upper.family`) with the weights `4 κ_j`:

* the amplification bounds `t_a = 3329` and `t_b = 3431` (`Shifted.Lower.amplification`,
  `Shifted.Upper.amplification`);
* the residual bounds `δ_a = 27/2000` and `δ_b = 169/12500` (`Shifted.Lower.residual_le`,
  `Shifted.Upper.residual_le`);
* the margins `1 - θ - δ - ε t > 0` with `1 - θ = Frozen.oddCapture ≈ 0.0941217`
  (`oddCapture_eq`) and `ε = epsSharp = 2.315 · 10⁻⁵`, about `0.0036` at `a` and `0.0012` at `b`;
* the signs `det (1 + Λ_a) < 0 < det (1 + Λ_b)` (`Shifted.Lower.det_neg`,
  `Shifted.Upper.det_pos`).

The fields and every stored table of the two families come from the programs of
`Computation/Shifted`, run once per endpoint: `shifted-fields.py` solves `(lfs + μ) φ_j = -Q ψ_j`
on the set-four space `299 × 150`, `export-fields.py` pads the fields to `300 × 150` and stores
them at a quarter of their size (so that the doubled polar stencil of the residual data stays
below `2^44` at `2^37`), `shifted-tables.py` writes the subtracted tables
`Q_a = P_a / 4 - μ W(B_a)`, and the other programs of the folder write the data of
`Computation/Shifted/Data/<TAG>/` and the modules of `Eigenvalue/Shifted/<TAG>/`. In float64 the
crude amplifications at the endpoints are `3170.7` and `3278.6`; at the shifts `0.05`, `0.08`,
`0.095`, `0.13`, `0.145` and `0.17` they are 806, 1035, 1588, 1215, 567 and 267, with the
determinant changing sign between `0.095` and `0.13`. The endpoints are where the margin
`1 - θ - δ - ε t` still has room.

## Implementation notes

Section 4.5.3 bounds the eigenvalue as `λ̄ + λ`, with `λ̄ ≤ -0.1131` from equation (4.67) and
`|λ| < 0.00243` from (4.103). Our bracket comes from the sign change of the determinant between the
shifts; it is two-sided, and it needs neither the approximate eigenpair nor the fixed point of
Section 4.4.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Proposition 2 and an enclosure of the eigenvalue `λ̃` of equation (1.12).
-/

@[expose] public noncomputable section

open SobolevSpace
open scoped Sobolev

namespace NavierStokes.Nonuniqueness

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

namespace Eigenvalue

/-- The odd capture constant `1 - θ = 1 - M₁` of the frozen parameters, `≈ 0.0941217`. -/
theorem oddCapture_eq : (Frozen.oddCapture : ℝ) = 5448501589 / 57887826525 := by
  norm_num [Frozen.oddCapture, Frozen.m1Odd, Frozen.k5, Frozen.k6Odd, Frozen.eps4Odd, Frozen.eta2,
    Frozen.lambdaQ, Frozen.deltaQ, Frozen.besselCut, Frozen.ballRadius]

/-- **An unstable eigenvalue of the exact profile lies in `(21/200, 3/25)`**: there are
`μ ∈ (21/200, 3/25)` and a nonzero divergence-free odd axisymmetric `v ∈ H¹(ℝ³)³` solving the
weak eigenvalue equation `L_Ũ v = μ v` at the exact profile (`λ̃ = -μ` in Hou–Wang–Yang (1.12)). -/
theorem exists_unstable_eigen_mem_Ioo :
    ∃ μ ∈ Set.Ioo (21 / 200 : ℝ) (3 / 25), ∃ v : H, v ≠ 0 ∧ Stationary.divergenceCLM v = 0 ∧
      Nonuniqueness.IsOddAxisymmetric (Stationary.representative v) ∧
      Nonuniqueness.WeakEigenEquation exactProfile μ v :=
  exists_unstable_eigen_mem_Ioo_of_fields (by norm_num) (by norm_num)
    Shifted.Lower.family.frozenField Shifted.Lower.family.frozenField_scale_eq
    (fun j ↦ 4 * oddDualWeight j)
    Shifted.Upper.family.frozenField Shifted.Upper.family.frozenField_scale_eq
    (fun j ↦ 4 * oddDualWeight j)
    (by norm_num [Shifted.Lower.resDelta]) (by norm_num [Shifted.Upper.resDelta])
    Shifted.Lower.amplification Shifted.Upper.amplification
    Shifted.Lower.residual_le Shifted.Upper.residual_le
    (by rw [oddCapture_eq]; norm_num [epsSharp, Shifted.Lower.resDelta])
    (by rw [oddCapture_eq]; norm_num [epsSharp, Shifted.Upper.resDelta])
    (mul_neg_of_neg_of_pos Shifted.Lower.det_neg Shifted.Upper.det_pos)

end Eigenvalue

end NavierStokes.Nonuniqueness
