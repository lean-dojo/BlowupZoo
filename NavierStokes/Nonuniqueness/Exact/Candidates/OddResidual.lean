/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGram
public import Upstream.PDEAtlas.Analysis.InnerProductSpace.FiniteRankNorms
public import PDE.Analysis.Operator.FiniteRankNormIdentities
public import NavierStokes.Nonuniqueness.Exact.Candidates.ResidualPressure
public import NavierStokes.Nonuniqueness.Exact.Candidates.Correction
public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.MassFieldGram
public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.MassFieldFiniteRank
public import Upstream.PDEAtlas.Fluid.NavierStokes.Stationary.LinearizationAdd
public import PDE.Analysis.MeasureTheory.Lp.PairingConvergence

/-!
# The residual bound (4.78) of the odd inverse fields, from two matrices of integrals

## Motivation

Display (4.78) of arXiv:2509.25116v3 (p. 43) is `Θ_r^v ≤ 0.027`: the residuals `r_j^v` of the 25
approximate solves of Section 4.4 are small in the sense of Lemma 3. It is a statement about
every divergence-free `f ∈ L²(ℝ³)` orthogonal to `v̄`. Which finitely many integrals of the
authors' November data decide it?

## The idea

The file of the inverse field `j` has a raw velocity `Φ_j`, a pressure `p_j` and a multiplier
`μ_j`. The authors' computation (Step 6) integrates the raw residual column

`E_j = Q ψ̄_j + 𝓛^U Φ_j - λ̄ Φ_j - ∇p_j - μ_j v̄`,

which is small in `L²`. The paper's field is `φ_j = -(Φ_j - b_j v̄)` with `b_j = ⟨Φ_j, v̄⟩`. The
operator `𝓛^U - λ̄` is linear in the field, so away from the origin

`𝓛^U φ_j - λ̄ φ_j - Q ψ̄_j = -E_j - ∇p_j - μ_j v̄ + b_j (E^v - ∇q̄)`,

where `E^v = 𝓛^U v̄ - λ̄ v̄ + ∇q̄` is the residual of the eigenpair. Pair this with a
divergence-free `f ∈ L²` that is orthogonal to `v̄`. The two gradients pair to zero, because
both pressures are in `H¹(ℝ³)`, and `v̄` pairs to zero. So

`⟨r_j, f⟩ = -⟨E_j, f⟩ + b_j ⟨E^v, f⟩`.

With `c_j = ⟨f, q_j⟩` the sum of Lemma 3 is
`∑_j c_j ⟨r_j, f⟩ = -∑_j c_j ⟨E_j, f⟩ + (∑_j b_j c_j) ⟨E^v, f⟩`. The first sum is the quadratic
form of the finite-rank operator of the families `q` and `E`. Remark 8 bounds it by `θ ‖f‖²` when
the Gram matrix `W_r` of the 50 fields satisfies `|(W_r α)ᵀ K (W_r α)| ≤ θ αᵀ W_r α` for all `α`.
In the second term `|∑_j b_j c_j| = |⟨f, ∑_j b_j q_j⟩| ≤ √(bᵀ GQ b) ‖f‖` and
`|⟨E^v, f⟩| ≤ ε_v ‖f‖` by (4.66). So `Θ_r^v ≤ θ + ε_v √(bᵀ GQ b)`. The authors test both signs
at `θ = 0.02690 - ε_v √(bᵀ GQ b)`.

The number `λ̄` is not a stored number: it is the stored eigenvalue `λ_raw` plus the pairing
`⟨E_raw, v̄⟩`, known only through `|λ̄ - λ_raw| ≤ ‖E_raw‖ ≤ ε_v`. A certificate computes the
columns at `λ_raw`, an exact dyadic number. So the columns, their Gram matrices and the
reduction take a number `lam` in the place of `λ̄`. The column moves with the number by a
multiple of the raw field, `E_j(λ̄) = E_j(lam) + (lam - λ̄) Φ_j`, and for `f` orthogonal to `v̄`
the sum `∑_j c_j ⟨Φ_j, f⟩` is `-⟨G^v f, f⟩`, because `φ_j = -Φ_j + b_j v̄`. With (4.81),
`‖G^v f‖ ≤ 52.1 ‖f‖`, the stored eigenvalue costs `ε_v · 52.1 = 2.51·10⁻⁴` in `Θ_r^v`:
`Θ_r^v ≤ θ + 52.1 ε_v + ε_v √(bᵀ GQ b)` with `θ` from the Gram matrix at `λ_raw`.

## Main results

All for one example, the November data.

* `rawResidualOddAt`, `rawResidualOdd`, `memLp_two_rawResidualOddAt`, `rawResidualOddAt_eq_add`:
  the raw residual columns `E_j(lam)` at every number `lam`, with the stored pressures
  `pressureOdd` of `Candidates/ResidualPressure.lean`; the column `E_j` of the paper is the one
  at `λ̄`; `E_j(lam) ∈ L²(ℝ³)`; `E_j(lam) = E_j(lam') + (lam' - lam) Φ_j`.
* `gramResidualOddAt`, `crossQResidualOddAt`, `residualGramOddAt` (every `lam`), `gramResidualOdd`
  (at `λ̄`): the matrices `GR`, `G_BR` and `W_r = [[GQ, G_BR], [G_BRᵀ, GR]]`. Every entry is an
  integral over `ℝ³` of stored fields.
* `residualOdd_eq`, `residualOdd_eq_ae`, `residualOddP_eq`: the identity for
  `𝓛^U φ_j - λ̄ φ_j - Q ψ̄_j` away from the origin, and `residualOddP j = -E_j + b_j E^v` there.
* `integral_inner_residualOdd`: `⟨r_j, f⟩ = -⟨E_j, f⟩ + b_j ⟨E^v, f⟩` for every divergence-free
  `f ∈ L²` orthogonal to `v̄`.
* `gram_qOddL2_rawResidualOddL2`: `W_r` at `lam` is the Gram matrix of the classes of the 50
  fields.
* `abs_sum_coordOdd_mul_integral_rawResidualOddAt_le`, `abs_sum_massPhiVbar_mul_coordOdd_le`,
  `abs_integral_inner_eigenResidual_le`: the three bounds, for every `f ∈ L²(ℝ³)³`: the raw
  residual form at `lam` by Remark 8, the projection term, and the residual of the eigenpair.
* `sum_coordOdd_mul_integral_rawResidualOdd`, `sum_coordOdd_mul_integral_inner_rawInverseOdd`:
  the form of the columns at `λ̄` is the form at `lam` plus `(lam - λ̄) ∑_j c_j ⟨Φ_j, f⟩`, and
  that sum is `-⟨G^v f, f⟩` for `f` orthogonal to `v̄`.
* `abs_rawEigenvalue_sub_lambdaBar_le`, `abs_rawEigenvalue_sub_mul_sum_coordOdd_le`,
  `abs_integral_inner_rawResidualOdd_vbar_le`: under the bound `‖E_raw‖ ≤ ε_v` of the raw
  residual of the eigenpair, `|λ_raw - λ̄| ≤ ε_v`; with (4.81) the stored eigenvalue costs
  `ε_v · 52.1 ‖f‖²` in the form; and `|⟨E_j, v̄⟩| ≤ r + ε_v b` from `|⟨E_j(λ_raw), v̄⟩| ≤ r`,
  `|b_j| ≤ b`.
* `odd_residual_le_of_gram`: (4.78) from (4.66), the two-sided matrix inequality of `W_r` at `lam`
  and `θ`, a number `s ≥ 0` with `bᵀ GQ b ≤ s²`, a bound `e` of the cost of `lam`, and
  `θ + e + ε_v s ≤ 0.027`. At `lam = λ̄` the cost is `0`.
* `odd_residual_le_of_upper_at`, `odd_residual_le_of_upper`: (4.78) from upper matrices, as the
  authors' `verify_gram_spectrum` tests them, at any `lam` and `θ` with `θ + e + ε_v s ≤ 0.027`, and
  at `λ̄` with the authors' `θ = 0.02690 - ε_v s`.

## Relations

Remark 8 is `PDE.Analysis.Operator.abs_inner_finiteRank_le_of_gram` with `swapHalf`, applied to
the classes `Selfsimilar.massField` of the fields, with `Selfsimilar.norm_sq_massField` and
`Selfsimilar.inner_massField_comm` (staged, `MassFieldFiniteRank.lean`). The function form of
the same step, `Selfsimilar.abs_integral_inner_sum_coord_smul_le_of_gram` (staged,
`MassFieldQuadForm.lean`), takes `residualGramOddAt_apply` as its hypothesis on the matrix. The
Gram form of `W_r`, its symmetry and the sign of its form are `Selfsimilar.gram_massField`,
`isSymm_of_integral_inner` and `dotProduct_mulVec_nonneg_of_integral_inner` of the same module.
The upper-matrix form is
`CAS.Numerics.dotProduct_mulVec_mulVec_le_of_upper_posDef`. The linearity of the operator is
`stationaryVelocityLinearization_add` (staged) and level 8's
`stationaryVelocityLinearization_const_smul`. The gradients drop out by
`integral_inner_gradient_pressureOdd_eq_zero` and `integral_inner_gradient_qbar_eq_zero` of
`Candidates/ResidualPressure.lean`, which also has the stored pressures
`pressureOdd` and the field `residualOddP j`. `residualOddP_eq` proves the identity that module
leaves open: `residualOddP j = -E_j + b_j E^v` away from the origin. The statement is
`November.OddResidualLe` of `Candidates/FiniteRank.lean`, and `EigenpairResidualLe` is in
`Candidates/Eigenpair.lean`. The symmetry class of `f` is not used. The bound of the raw
residual of the eigenpair is `RawResidualBound` of `Candidates/Correction.lean`, which gives
(4.66) (`eigenpair_residual_le_of_raw`); (4.81) is `OddAmplificationLe` of
`Candidates/FiniteRank.lean` about `GOdd`.

The numbers `b_j` and the matrix `GQ` are `massPhiVbar` and `gramQOdd` of
`Candidates/OddGram.lean`, which has the bounds (4.81), (4.82) and `Θ_s` of the same fields.
The classes of the `q_j^v` are `qOddL2` of `Candidates/SobolevFields.lean`.

## What stays open

The matrix inequality of `odd_residual_le_of_gram` is proved from entrywise enclosures of `W_r` at
the stored eigenvalue and a bound of `b`, with the two tests checked in the kernel, in
`ExactCert/OddMatrix/BlockBounds.lean` (`OddMatrix.residual_le_of_enclosures`). Of the enclosures
only that of `GQ` has a certificate (`November.gramQOdd_enclosure`,
`ExactCert/OddQGram/Bound.lean`), and the bound of the raw residual of the eigenpair is a
hypothesis. `odd_residual_le_of_upper_at` and `odd_residual_le_of_upper` state the test in the
authors' form, with matrices `U`, `V`, `V'`; they have no user in this library. The authors' columns
at their stored eigenvalue and the columns at `λ̄` of the statement differ by `(λ_raw - λ̄) Φ_j`;
the paper does not print this difference, and the term `52.1 ε_v` pays for it.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness

namespace Exact.November

open NavierStokes.SpectralProfile
open CAS.Numerics (binary64DyadicValue)

/-! ### The stored pressures and the raw residual columns -/

/-- **The raw residual column at the number `lam`** in the place of the eigenvalue, for the odd
inverse field `j`:

`E_j(lam) = Q ψ̄_j + 𝓛^U Φ_j - lam Φ_j - ∇p_j - μ_j v̄`,

with the raw velocity `Φ_j`, the stored pressure `p_j` and the stored multiplier `μ_j`. The
authors' column is `Q ψ_j - A_U(Φ_j, p_j) - λ Φ_j - μ_j v` with
`A_U(Φ, p) = DΦ + ΔΦ + ∇p - (U·∇)Φ - (Φ·∇)U` and `D = (I + x·∇)/2`, so `A_U(Φ, p) = -𝓛^U Φ + ∇p`
and the stored pressure enters with a minus sign. This is the sign of the eigenpair, whose
residual is `E^v = 𝓛^U v̄ - λ̄ v̄ + ∇q̄` with `q̄` minus the stored pressure over the norm. The sign
of the pressure does not change (4.78), because a gradient pairs to zero with the fields of the
statement. The number is a parameter because a certificate computes the column at the stored
eigenvalue `rawEigenvalue`, an exact dyadic number, while `λ̄` is known only within `ε_v` of
it. -/
def rawResidualOddAt (lam : ℝ) (j : Fin 25) (x : ℝ^3) : ℝ^3 :=
  Q x (psiOdd j x) +
    linearizedVelocityResidual Ubar (rawInverseOdd j).cartesianVelocity lam x -
      gradient (pressureOdd j) x - multiplier j • vbar x

/-- **The raw residual column `E_j`** of the authors' Step 6 at the corrected eigenvalue:
`E_j = Q ψ̄_j + 𝓛^U Φ_j - λ̄ Φ_j - ∇p_j - μ_j v̄`, the column `rawResidualOddAt` at `λ̄`. -/
def rawResidualOdd (j : Fin 25) (x : ℝ^3) : ℝ^3 := rawResidualOddAt lambdaBar j x

/-- **The raw residual column at any number is in `L²(ℝ³)`**: the raw field `Φ_j` is a decaying
field, `Q ψ̄_j` and `v̄` are in `L²`, and the stored pressure has a square integrable gradient. -/
theorem memLp_two_rawResidualOddAt (lam : ℝ) (j : Fin 25) :
    MemLp (rawResidualOddAt lam j) 2 volume := by
  have h1 := memLp_two_linearizedVelocityResidual (profile.baseFieldBounds profile_scale_pos)
    ((rawInverseOdd j).decayingFieldBounds (rawInverseOdd_scale_pos j)) lam
  unfold rawResidualOddAt
  exact (((memLp_two_Q_psiOdd j).add h1).sub (memLp_two_gradient_pressureOdd j)).sub
    (memLp_vbar.const_smul (multiplier j))

/-- The raw residual column `E_j` is in `L²(ℝ³)`. -/
theorem memLp_two_rawResidualOdd (j : Fin 25) : MemLp (rawResidualOdd j) 2 volume :=
  memLp_two_rawResidualOddAt lambdaBar j

/-- **The column moves with the number by a multiple of the raw field**:
`E_j(lam) = E_j(lam') + (lam' - lam) Φ_j` at every point, for all numbers `lam`, `lam'`. -/
theorem rawResidualOddAt_eq_add (lam lam' : ℝ) (j : Fin 25) (x : ℝ^3) :
    rawResidualOddAt lam j x =
      rawResidualOddAt lam' j x + (lam' - lam) • (rawInverseOdd j).cartesianVelocity x := by
  unfold rawResidualOddAt linearizedVelocityResidual
  module

/-! ### The residual of the solve and the raw column -/

/-- The paper's odd inverse field is `φ_j^v = -Φ_j + b_j v̄`. -/
theorem phiOdd_eq (j : Fin 25) : phiOdd j = fun x ↦
    (-1 : ℝ) • (rawInverseOdd j).cartesianVelocity x + massPhiVbar j • vbar x := by
  funext x
  rw [phiOdd, massPhiVbar, neg_one_smul, neg_sub, sub_eq_neg_add]

/-- **The residual of the solve in terms of the raw column**, away from the origin:

`𝓛^U φ_j - λ̄ φ_j - Q ψ̄_j = -E_j - ∇p_j - μ_j v̄ + b_j (E^v - ∇q̄)`,

with `E^v = 𝓛^U v̄ - λ̄ v̄ + ∇q̄` the residual of the eigenpair. The operator `𝓛^U - λ̄` is linear
in the field, and `Φ_j` and `v̄` are twice continuously differentiable away from the origin. -/
theorem residualOdd_eq (j : Fin 25) {x : ℝ^3} (hx : x ≠ 0) :
    residualOdd j x = -rawResidualOdd j x - gradient (pressureOdd j) x - multiplier j • vbar x +
      massPhiVbar j • (eigenResidual vbar qbar lambdaBar x - gradient qbar x) := by
  have hΦ := (rawInverseOdd j).decayingFieldBounds (rawInverseOdd_scale_pos j)
  have hc1 : ContDiffAt ℝ 2 (fun y ↦ (-1 : ℝ) • (rawInverseOdd j).cartesianVelocity y) x :=
    (hΦ.contDiffAt hx).const_smul (-1 : ℝ)
  have hc2 : ContDiffAt ℝ 2 (fun y ↦ massPhiVbar j • vbar y) x :=
    (decayingFieldBounds_vbar.contDiffAt hx).const_smul (massPhiVbar j)
  have h1 : stationaryVelocityLinearization Ubar
      (fun y ↦ (-1 : ℝ) • (rawInverseOdd j).cartesianVelocity y) x =
        (-1 : ℝ) • stationaryVelocityLinearization Ubar (rawInverseOdd j).cartesianVelocity x :=
    stationaryVelocityLinearization_const_smul Ubar (rawInverseOdd j).cartesianVelocity (-1) x
  have h2 : stationaryVelocityLinearization Ubar (fun y ↦ massPhiVbar j • vbar y) x =
      massPhiVbar j • stationaryVelocityLinearization Ubar vbar x :=
    stationaryVelocityLinearization_const_smul Ubar vbar (massPhiVbar j) x
  have hL : stationaryVelocityLinearization Ubar (phiOdd j) x =
      (-1 : ℝ) • stationaryVelocityLinearization Ubar (rawInverseOdd j).cartesianVelocity x +
        massPhiVbar j • stationaryVelocityLinearization Ubar vbar x := by
    rw [phiOdd_eq, stationaryVelocityLinearization_add Ubar hc1 hc2, h1, h2]
  have hφ : phiOdd j x =
      (-1 : ℝ) • (rawInverseOdd j).cartesianVelocity x + massPhiVbar j • vbar x :=
    congrFun (phiOdd_eq j) x
  simp only [residualOdd, rawResidualOdd, rawResidualOddAt, eigenResidual,
    linearizedVelocityResidual, hL, hφ]
  module

/-- **The residual with the terms that pair to zero is `-E_j + b_j E^v`** away from the origin:
`residualOddP j = residualOdd j + ∇p_j + μ_j v̄ + b_j ∇q̄` of `Candidates/ResidualPressure.lean`
is minus the raw residual column plus `b_j` times the residual of the eigenpair. That module
states the identity and leaves it open. -/
theorem residualOddP_eq (j : Fin 25) {x : ℝ^3} (hx : x ≠ 0) :
    residualOddP j x =
      -rawResidualOdd j x + massPhiVbar j • eigenResidual vbar qbar lambdaBar x := by
  have e : (∫ y, ⟪(rawInverseOdd j).cartesianVelocity y, vbar y⟫) = massPhiVbar j := rfl
  rw [residualOddP, e, residualOdd_eq j hx]
  module

/-- The identity `residualOdd_eq` holds almost everywhere on `ℝ³`. -/
theorem residualOdd_eq_ae (j : Fin 25) : residualOdd j =ᵐ[volume] fun x ↦
    -rawResidualOdd j x - gradient (pressureOdd j) x - multiplier j • vbar x +
      massPhiVbar j • (eigenResidual vbar qbar lambdaBar x - gradient qbar x) := by
  filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
  exact residualOdd_eq j hx

/-- **The pairing of the residual of the solve with the class of (4.78)**: for every
`f ∈ L²(ℝ³)³` that is divergence free in the sense of distributions and orthogonal to `v̄`,

`⟨𝓛^U φ_j - λ̄ φ_j - Q ψ̄_j, f⟩ = -⟨E_j, f⟩ + b_j ⟨E^v, f⟩`.

The two pressure gradients and `v̄` pair to zero with `f`. -/
theorem integral_inner_residualOdd (j : Fin 25) {f : ℝ^3 → ℝ^3} (hf : MemLp f 2 volume)
    (hdiv : IncompressibleFlow.DistributionallyDivergenceFree f)
    (hfv : ∫ x, ⟪f x, vbar x⟫ = 0) :
    ∫ x, ⟪residualOdd j x, f x⟫ = -(∫ x, ⟪rawResidualOdd j x, f x⟫) +
      massPhiVbar j * ∫ x, ⟪eigenResidual vbar qbar lambdaBar x, f x⟫ := by
  have hE := integrable_inner_of_memLp_two (memLp_two_rawResidualOdd j) hf
  have hp := integrable_inner_of_memLp_two (memLp_two_gradient_pressureOdd j) hf
  have hv := integrable_inner_of_memLp_two memLp_vbar hf
  have hEv := integrable_inner_of_memLp_two (memLp_eigenResidual lambdaBar) hf
  have hq := integrable_inner_of_memLp_two memLp_gradient_qbar hf
  have hp0 := integral_inner_gradient_pressureOdd_eq_zero j hf hdiv
  have hq0 := integral_inner_gradient_qbar_eq_zero hf hdiv
  have hv0 : ∫ x, ⟪vbar x, f x⟫ = 0 := by
    have h : ∫ x, ⟪vbar x, f x⟫ = ∫ x, ⟪f x, vbar x⟫ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
    rw [h, hfv]
  have hpt : (fun x ↦ ⟪residualOdd j x, f x⟫) =ᵐ[volume] fun x ↦
      -⟪rawResidualOdd j x, f x⟫ - ⟪gradient (pressureOdd j) x, f x⟫ -
        multiplier j * ⟪vbar x, f x⟫ +
          massPhiVbar j *
            (⟪eigenResidual vbar qbar lambdaBar x, f x⟫ - ⟪gradient qbar x, f x⟫) := by
    filter_upwards [residualOdd_eq_ae j] with x hx
    rw [hx]
    simp only [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left]
  have h1 : Integrable (fun x ↦ -⟪rawResidualOdd j x, f x⟫) volume := hE.neg
  have h2 : Integrable (fun x ↦ -⟪rawResidualOdd j x, f x⟫ -
      ⟪gradient (pressureOdd j) x, f x⟫) volume := h1.sub hp
  have h3 : Integrable (fun x ↦ multiplier j * ⟪vbar x, f x⟫) volume := hv.const_mul _
  have h4 : Integrable (fun x ↦ -⟪rawResidualOdd j x, f x⟫ -
      ⟪gradient (pressureOdd j) x, f x⟫ - multiplier j * ⟪vbar x, f x⟫) volume := h2.sub h3
  have h5 : Integrable (fun x ↦ ⟪eigenResidual vbar qbar lambdaBar x, f x⟫ -
      ⟪gradient qbar x, f x⟫) volume := hEv.sub hq
  have h6 : Integrable (fun x ↦ massPhiVbar j *
      (⟪eigenResidual vbar qbar lambdaBar x, f x⟫ - ⟪gradient qbar x, f x⟫)) volume :=
    h5.const_mul _
  rw [integral_congr_ae hpt, integral_add h4 h6, integral_sub h2 h3, integral_sub h1 hp,
    integral_neg, integral_const_mul, integral_const_mul, integral_sub hEv hq, hp0, hq0, hv0]
  ring

/-! ### The Gram matrices of the authors' Step 6 -/

/-- The matrix `GR` at the number `lam`: `GR i j = ∫ ⟪E_i(lam), E_j(lam)⟫`, the Gram matrix over
`ℝ³` of the 25 raw residual columns at `lam`. -/
def gramResidualOddAt (lam : ℝ) : Matrix (Fin 25) (Fin 25) ℝ :=
  Matrix.of fun i j ↦ ∫ x, ⟪rawResidualOddAt lam i x, rawResidualOddAt lam j x⟫

/-- The matrix `GR` of the authors' Step 6 at the corrected eigenvalue: `gramResidualOddAt` at
`λ̄`. No theorem uses it: the bounds are stated with the matrix at the stored eigenvalue. -/
def gramResidualOdd : Matrix (Fin 25) (Fin 25) ℝ := gramResidualOddAt lambdaBar

/-- The matrix `G_BR` at the number `lam`: `G_BR i j = ∫ ⟪q_i^v, E_j(lam)⟫`, the pairings of the
fields `q_i^v` with the raw residual columns at `lam`. -/
def crossQResidualOddAt (lam : ℝ) : Matrix (Fin 25) (Fin 25) ℝ :=
  Matrix.of fun i j ↦ ∫ x, ⟪qOdd i x, rawResidualOddAt lam j x⟫

/-- **The matrix `W_r` at the number `lam`**, `[GQ, G_BR; G_BRᵀ, GR]`: the Gram matrix of the 25
fields `q_j^v` followed by the 25 raw residual columns `E_j(lam)`. -/
def residualGramOddAt (lam : ℝ) : Matrix (Fin 25 ⊕ Fin 25) (Fin 25 ⊕ Fin 25) ℝ :=
  Matrix.fromBlocks gramQOdd (crossQResidualOddAt lam) (crossQResidualOddAt lam)ᵀ
    (gramResidualOddAt lam)

/-- Every entry of `W_r` at `lam` is the integral of the inner product of two of the 50
fields. -/
theorem residualGramOddAt_apply (lam : ℝ) (k l : Fin 25 ⊕ Fin 25) : residualGramOddAt lam k l =
    ∫ x, ⟪Sum.elim qOdd (rawResidualOddAt lam) k x, Sum.elim qOdd (rawResidualOddAt lam) l x⟫ := by
  rcases k with i | i <;> rcases l with j | j
  · rfl
  · rfl
  · change ∫ x, ⟪qOdd j x, rawResidualOddAt lam i x⟫ = ∫ x, ⟪rawResidualOddAt lam i x, qOdd j x⟫
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  · rfl

/-- The class of the raw residual column `E_j(lam)` in `L²(ℝ³)³`. -/
def rawResidualOddL2 (lam : ℝ) (j : Fin 25) : PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ) :=
  Selfsimilar.massField (rawResidualOddAt lam j) (memLp_two_rawResidualOddAt lam j)

/-- `GQ` is the Gram matrix of the classes of the fields `q_j^v`. -/
theorem gram_qOddL2 : Matrix.gram ℝ qOddL2 = gramQOdd :=
  Selfsimilar.gram_massField qOdd memLp_two_qOdd fun _ _ ↦ rfl

/-- **`W_r` at `lam` is a Gram matrix**: the Gram matrix in `L²(ℝ³)³` of the classes of the 25
fields `q_j^v` followed by the 25 raw residual columns at `lam`. -/
theorem gram_qOddL2_rawResidualOddL2 (lam : ℝ) :
    Matrix.gram ℝ (Sum.elim qOddL2 (rawResidualOddL2 lam)) = residualGramOddAt lam := by
  have hw := Selfsimilar.memLp_two_sumElim memLp_two_qOdd (memLp_two_rawResidualOddAt lam)
  exact (congrArg (Matrix.gram ℝ) (Selfsimilar.sumElim_massField qOdd (rawResidualOddAt lam)
    memLp_two_qOdd (memLp_two_rawResidualOddAt lam) hw)).trans
      (Selfsimilar.gram_massField _ hw (residualGramOddAt_apply lam))

/-- `W_r` at `lam` is symmetric. -/
theorem residualGramOddAt_isSymm (lam : ℝ) : (residualGramOddAt lam).IsSymm :=
  Selfsimilar.isSymm_of_integral_inner _ (residualGramOddAt_apply lam)

/-- The quadratic form of `W_r` at `lam` is nonnegative: it is the squared norm of a combination
of the 50 fields. -/
theorem dotProduct_residualGramOddAt_mulVec_nonneg (lam : ℝ) (x : Fin 25 ⊕ Fin 25 → ℝ) :
    0 ≤ x ⬝ᵥ residualGramOddAt lam *ᵥ x :=
  Selfsimilar.dotProduct_mulVec_nonneg_of_integral_inner _
    (Selfsimilar.memLp_two_sumElim memLp_two_qOdd (memLp_two_rawResidualOddAt lam))
    (residualGramOddAt_apply lam) x

/-! ### The three bounds -/

/-- The number `c_j(f) = ⟨f, q_j^v⟩` is the pairing of the classes. -/
theorem inner_qOddL2_massField (j : Fin 25) {f : ℝ^3 → ℝ^3} (hf : MemLp f 2 volume) :
    ⟪qOddL2 j, Selfsimilar.massField f hf⟫ = coordOdd f j :=
  Selfsimilar.inner_massField_comm (memLp_two_qOdd j) hf

/-- **The raw residual form at `lam`, by Remark 8** (p. 33): if
`|(W_r α)ᵀ K (W_r α)| ≤ θ αᵀ W_r α` for all `α`, with `W_r` at `lam` and
`K = ½ [[0, 1], [1, 0]]`, then `|∑_j ⟨f, q_j^v⟩ ⟨E_j(lam), f⟩| ≤ θ ‖f‖²` for every
`f ∈ L²(ℝ³)³`. -/
theorem abs_sum_coordOdd_mul_integral_rawResidualOddAt_le {lam θ : ℝ} (hθ : 0 ≤ θ)
    (hcert : ∀ α : Fin 25 ⊕ Fin 25 → ℝ,
      |(residualGramOddAt lam *ᵥ α) ⬝ᵥ PDE.Analysis.Operator.swapHalf (Fin 25) *ᵥ
        (residualGramOddAt lam *ᵥ α)| ≤ θ * (α ⬝ᵥ residualGramOddAt lam *ᵥ α))
    {f : ℝ^3 → ℝ^3} (hf : MemLp f 2 volume) :
    |∑ j, coordOdd f j * ∫ x, ⟪rawResidualOddAt lam j x, f x⟫| ≤ θ * ∫ x, ‖f x‖ ^ 2 := by
  have hE (j : Fin 25) : ⟪rawResidualOddL2 lam j, Selfsimilar.massField f hf⟫ =
      ∫ x, ⟪rawResidualOddAt lam j x, f x⟫ :=
    Selfsimilar.inner_massField_massField (memLp_two_rawResidualOddAt lam j) hf
  have hN : ‖Selfsimilar.massField f hf‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
    Selfsimilar.norm_sq_massField f hf
  have h := PDE.Analysis.Operator.abs_inner_finiteRank_le_of_gram qOddL2 (rawResidualOddL2 lam)
    hθ (by rw [gram_qOddL2_rawResidualOddL2]; exact hcert) (Selfsimilar.massField f hf)
  rw [PDE.Analysis.Operator.inner_finiteRank_apply, hN] at h
  simp only [inner_qOddL2_massField, hE] at h
  exact h

/-- **The raw residual form moves with the number by the form of the raw fields**: for every
`f ∈ L²(ℝ³)³` and every number `lam`,
`∑_j c_j ⟨E_j, f⟩ = ∑_j c_j ⟨E_j(lam), f⟩ + (lam - λ̄) ∑_j c_j ⟨Φ_j, f⟩`, with
`c_j = ⟨f, q_j^v⟩`. -/
theorem sum_coordOdd_mul_integral_rawResidualOdd (lam : ℝ) {f : ℝ^3 → ℝ^3}
    (hf : MemLp f 2 volume) :
    ∑ j, coordOdd f j * ∫ x, ⟪rawResidualOdd j x, f x⟫ =
      (∑ j, coordOdd f j * ∫ x, ⟪rawResidualOddAt lam j x, f x⟫) +
        (lam - lambdaBar) *
          ∑ j, coordOdd f j * ∫ x, ⟪(rawInverseOdd j).cartesianVelocity x, f x⟫ := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hE := integrable_inner_of_memLp_two (memLp_two_rawResidualOddAt lam j) hf
  have hΦ := integrable_inner_of_memLp_two
    ((rawInverseOdd j).memLp_two_cartesianVelocity (rawInverseOdd_scale_pos j)) hf
  have hpt : (fun x ↦ ⟪rawResidualOdd j x, f x⟫) = fun x ↦
      ⟪rawResidualOddAt lam j x, f x⟫ +
        (lam - lambdaBar) * ⟪(rawInverseOdd j).cartesianVelocity x, f x⟫ := by
    funext x
    rw [rawResidualOdd, rawResidualOddAt_eq_add lambdaBar lam, inner_add_left,
      real_inner_smul_left]
  rw [hpt, integral_add hE (hΦ.const_mul _), integral_const_mul]
  ring

/-- **The projection term**: if `bᵀ GQ b ≤ s²` with `s ≥ 0`, then
`|∑_j b_j ⟨f, q_j^v⟩| ≤ s ‖f‖_{L²}` for every `f ∈ L²(ℝ³)³`. The sum is the pairing of `f` with
`∑_j b_j q_j^v`, whose squared norm is `bᵀ GQ b`. -/
theorem abs_sum_massPhiVbar_mul_coordOdd_le {s : ℝ} (hs : 0 ≤ s)
    (hb : massPhiVbar ⬝ᵥ gramQOdd *ᵥ massPhiVbar ≤ s ^ 2) {f : ℝ^3 → ℝ^3}
    (hf : MemLp f 2 volume) :
    |∑ j, massPhiVbar j * coordOdd f j| ≤ s * (eLpNorm f 2 volume).toReal := by
  have hsum : ∑ j, massPhiVbar j * coordOdd f j =
      ⟪∑ j, massPhiVbar j • qOddL2 j, Selfsimilar.massField f hf⟫ := by
    rw [PDE.Analysis.inner_sum_smul_left]
    simp only [inner_qOddL2_massField]
  have hnorm : ‖∑ j, massPhiVbar j • qOddL2 j‖ ≤ s := by
    refine le_of_sq_le_sq ?_ hs
    rw [← PDE.Analysis.dotProduct_gram_mulVec qOddL2 massPhiVbar, gram_qOddL2]
    exact hb
  rw [hsum]
  calc |⟪∑ j, massPhiVbar j • qOddL2 j, Selfsimilar.massField f hf⟫|
      ≤ ‖∑ j, massPhiVbar j • qOddL2 j‖ * ‖Selfsimilar.massField f hf‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ s * (eLpNorm f 2 volume).toReal := by
        rw [Selfsimilar.norm_massField f hf]
        exact mul_le_mul_of_nonneg_right hnorm ENNReal.toReal_nonneg

/-- **The residual of the eigenpair against `f`**: under (4.66),
`|⟨E^v, f⟩| ≤ ε_v ‖f‖_{L²}` for every `f ∈ L²(ℝ³)³`. -/
theorem abs_integral_inner_eigenResidual_le (h466 : EigenpairResidualLe) {f : ℝ^3 → ℝ^3}
    (hf : MemLp f 2 volume) :
    |∫ x, ⟪eigenResidual vbar qbar lambdaBar x, f x⟫| ≤ epsV * (eLpNorm f 2 volume).toReal := by
  have h1 := PDE.Analysis.abs_integral_inner_le_eLpNorm_mul (memLp_eigenResidual lambdaBar) hf
  have h2 : (eLpNorm (eigenResidual vbar qbar lambdaBar) 2 volume).toReal ≤ epsV :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num [epsV]) h466
  exact h1.trans (mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg)

/-! ### The cost of a number in the place of `λ̄` -/

/-- **The form of the raw fields is minus the form of `G^v`** on the functions orthogonal to
`v̄`: for `f ∈ L²(ℝ³)³` with `⟨f, v̄⟩ = 0`, `∑_j c_j ⟨Φ_j, f⟩ = -⟨G^v f, f⟩` with
`c_j = ⟨f, q_j^v⟩`, because `φ_j = -Φ_j + b_j v̄`. -/
theorem sum_coordOdd_mul_integral_inner_rawInverseOdd {f : ℝ^3 → ℝ^3} (hf : MemLp f 2 volume)
    (hfv : ∫ x, ⟪f x, vbar x⟫ = 0) :
    ∑ j, coordOdd f j * ∫ x, ⟪(rawInverseOdd j).cartesianVelocity x, f x⟫ =
      -∫ x, ⟪GOdd f x, f x⟫ := by
  have hv0 : ∫ x, ⟪vbar x, f x⟫ = 0 := by
    rw [← hfv]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have hΦ (j : Fin 25) := integrable_inner_of_memLp_two
    ((rawInverseOdd j).memLp_two_cartesianVelocity (rawInverseOdd_scale_pos j)) hf
  have hv := integrable_inner_of_memLp_two memLp_vbar hf
  have hpt : (fun x ↦ ⟪GOdd f x, f x⟫) = fun x ↦ ∑ j, coordOdd f j *
      (-⟪(rawInverseOdd j).cartesianVelocity x, f x⟫ + massPhiVbar j * ⟪vbar x, f x⟫) := by
    funext x
    rw [GOdd, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, congrFun (phiOdd_eq j) x, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    ring
  have h1 (j : Fin 25) : Integrable (fun x ↦ -⟪(rawInverseOdd j).cartesianVelocity x, f x⟫)
      volume := (hΦ j).neg
  have h2 (j : Fin 25) : Integrable (fun x ↦ massPhiVbar j * ⟪vbar x, f x⟫) volume :=
    hv.const_mul _
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin 25)), Integrable (fun x ↦ coordOdd f j *
      (-⟪(rawInverseOdd j).cartesianVelocity x, f x⟫ + massPhiVbar j * ⟪vbar x, f x⟫)) volume :=
    fun j _ ↦ ((h1 j).add (h2 j)).const_mul _
  rw [hpt, integral_finsetSum _ hint, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_add (h1 j) (h2 j), integral_neg, integral_const_mul, hv0]
  ring

/-- **The correction of the eigenvalue is at most `ε_v`**, under the bound `‖E_raw‖ ≤ ε_v` of
the raw residual of the eigenpair: `λ̄ - λ_raw = ⟨E_raw, v̄⟩` and `‖v̄‖ = 1`. -/
theorem abs_rawEigenvalue_sub_lambdaBar_le (hraw : RawResidualBound) :
    |rawEigenvalue - lambdaBar| ≤ epsV := by
  have h := PDE.Analysis.abs_integral_inner_le_eLpNorm (memLp_eigenResidual rawEigenvalue)
    memLp_vbar eLpNorm_vbar
  have h2 : (eLpNorm rawResidual 2 volume).toReal ≤ epsV :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num [epsV]) hraw
  rw [lambdaBar, sub_add_cancel_left, abs_neg]
  exact h.trans h2

/-- **The pairing of a raw column with `v̄` from the column at the stored eigenvalue.** Under
the bound `‖E_raw‖ ≤ ε_v`, if `|⟨E_j(λ_raw), v̄⟩| ≤ r` and `|b_j| ≤ b` for `b_j = ⟨Φ_j, v̄⟩`, then
`|⟨E_j, v̄⟩| ≤ r + ε_v b`: the two columns differ by `(λ_raw - λ̄) Φ_j`. -/
theorem abs_integral_inner_rawResidualOdd_vbar_le (hraw : RawResidualBound) (j : Fin 25)
    {r b : ℝ} (hb : |massPhiVbar j| ≤ b)
    (h : |∫ x, ⟪rawResidualOddAt rawEigenvalue j x, vbar x⟫| ≤ r) :
    |∫ x, ⟪rawResidualOdd j x, vbar x⟫| ≤ r + epsV * b := by
  have hE := integrable_inner_of_memLp_two (memLp_two_rawResidualOddAt rawEigenvalue j)
    memLp_vbar
  have hΦ := integrable_inner_of_memLp_two
    ((rawInverseOdd j).memLp_two_cartesianVelocity (rawInverseOdd_scale_pos j)) memLp_vbar
  have hpt : (fun x ↦ ⟪rawResidualOdd j x, vbar x⟫) = fun x ↦
      ⟪rawResidualOddAt rawEigenvalue j x, vbar x⟫ +
        (rawEigenvalue - lambdaBar) * ⟪(rawInverseOdd j).cartesianVelocity x, vbar x⟫ := by
    funext x
    rw [rawResidualOdd, rawResidualOddAt_eq_add lambdaBar rawEigenvalue, inner_add_left,
      real_inner_smul_left]
  have hm : |(rawEigenvalue - lambdaBar) * massPhiVbar j| ≤ epsV * b := by
    rw [abs_mul]
    exact mul_le_mul (abs_rawEigenvalue_sub_lambdaBar_le hraw) hb (abs_nonneg _)
      (by norm_num [epsV])
  rw [hpt, integral_add hE (hΦ.const_mul _), integral_const_mul]
  exact (abs_add_le _ _).trans (add_le_add h hm)

/-- **The cost of the stored eigenvalue.** Under the bound `‖E_raw‖ ≤ ε_v` of the raw residual
of the eigenpair and (4.81), for every `f ∈ L²(ℝ³)³` orthogonal to `v̄`,
`|(λ_raw - λ̄) ∑_j c_j ⟨Φ_j, f⟩| ≤ ε_v · 52.1 ‖f‖²`: the number `λ̄ - λ_raw = ⟨E_raw, v̄⟩` is at
most `ε_v` in absolute value, and the sum is `-⟨G^v f, f⟩` with `‖G^v f‖ ≤ 52.1 ‖f‖`. -/
theorem abs_rawEigenvalue_sub_mul_sum_coordOdd_le (hraw : RawResidualBound)
    (h481 : OddAmplificationLe) {f : ℝ^3 → ℝ^3} (hf : MemLp f 2 volume)
    (hfv : ∫ x, ⟪f x, vbar x⟫ = 0) :
    |(rawEigenvalue - lambdaBar) *
        ∑ j, coordOdd f j * ∫ x, ⟪(rawInverseOdd j).cartesianVelocity x, f x⟫| ≤
      epsV * (521 / 10) * ∫ x, ‖f x‖ ^ 2 := by
  have h1 := abs_rawEigenvalue_sub_lambdaBar_le hraw
  -- the form of `G^v` is at most `52.1 ‖f‖²`
  have hG := memLp_two_GOdd f
  have h3 := PDE.Analysis.abs_integral_inner_le_eLpNorm_mul hG hf
  have hNf := PDE.Analysis.integral_norm_sq_eq_eLpNorm_toReal_sq hf
  have hNG := PDE.Analysis.integral_norm_sq_eq_eLpNorm_toReal_sq hG
  have h4 : (eLpNorm (GOdd f) 2 volume).toReal ≤ 521 / 10 * (eLpNorm f 2 volume).toReal := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    rw [mul_pow, ← hNf, ← hNG]
    exact h481 f hf
  have he : (0 : ℝ) ≤ epsV := by norm_num [epsV]
  rw [sum_coordOdd_mul_integral_inner_rawInverseOdd hf hfv, abs_mul, abs_neg]
  calc |rawEigenvalue - lambdaBar| * |∫ x, ⟪GOdd f x, f x⟫|
      ≤ epsV * ((eLpNorm (GOdd f) 2 volume).toReal * (eLpNorm f 2 volume).toReal) :=
        mul_le_mul h1 h3 (abs_nonneg _) he
    _ ≤ epsV * (521 / 10 * (eLpNorm f 2 volume).toReal * (eLpNorm f 2 volume).toReal) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 ENNReal.toReal_nonneg) he
    _ = epsV * (521 / 10) * ∫ x, ‖f x‖ ^ 2 := by
        rw [hNf]
        ring

/-! ### The statement (4.78) -/

/-- **(4.78) from the Gram matrix `W_r` at a number `lam`** (p. 43, with Lemma 3 and Remark 8,
p. 33). Assume (4.66), `‖E^v‖ ≤ ε_v`. Let `θ ≥ 0` with `|(W_r α)ᵀ K (W_r α)| ≤ θ αᵀ W_r α` for
all `α`, where `W_r` is the Gram matrix of the fields `q_j^v` and of the raw columns at `lam`
and `K = ½ [[0, 1], [1, 0]]`; let `s ≥ 0` with `bᵀ GQ b ≤ s²` for `b_j = ⟨Φ_j, v̄⟩`; let `e` bound
the cost of `lam`, `|(lam - λ̄) ∑_j c_j ⟨Φ_j, f⟩| ≤ e ‖f‖²` for every `f ∈ L²` orthogonal to
`v̄`; and let `θ + e + ε_v s ≤ 0.027`. Then `Θ_r^v ≤ 0.027`.

For a divergence-free `f` orthogonal to `v̄`, the sum of Lemma 3 is
`-∑_j c_j ⟨E_j, f⟩ + (∑_j b_j c_j) ⟨E^v, f⟩` with `c_j = ⟨f, q_j^v⟩`, and
`∑_j c_j ⟨E_j, f⟩ = ∑_j c_j ⟨E_j(lam), f⟩ + (lam - λ̄) ∑_j c_j ⟨Φ_j, f⟩`. The first sum is at
most `θ ‖f‖²` by Remark 8, the second `e ‖f‖²`, and the last term `s ‖f‖ · ε_v ‖f‖`. At
`lam = λ̄` the cost is `0`; at the stored eigenvalue it is `ε_v · 52.1`
(`abs_rawEigenvalue_sub_mul_sum_coordOdd_le`). The symmetry class of `f` is not used. -/
theorem odd_residual_le_of_gram (h466 : EigenpairResidualLe) {lam θ s e : ℝ} (hθ : 0 ≤ θ)
    (hcert : ∀ α : Fin 25 ⊕ Fin 25 → ℝ,
      |(residualGramOddAt lam *ᵥ α) ⬝ᵥ PDE.Analysis.Operator.swapHalf (Fin 25) *ᵥ
        (residualGramOddAt lam *ᵥ α)| ≤ θ * (α ⬝ᵥ residualGramOddAt lam *ᵥ α))
    (hs : 0 ≤ s) (hb : massPhiVbar ⬝ᵥ gramQOdd *ᵥ massPhiVbar ≤ s ^ 2)
    (hshift : ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume → ∫ x, ⟪f x, vbar x⟫ = 0 →
      |(lam - lambdaBar) *
          ∑ j, coordOdd f j * ∫ x, ⟪(rawInverseOdd j).cartesianVelocity x, f x⟫| ≤
        e * ∫ x, ‖f x‖ ^ 2)
    (hsum : θ + e + epsV * s ≤ 27 / 1000) : OddResidualLe := by
  intro f hf hdiv _ hfv
  have hA := abs_sum_coordOdd_mul_integral_rawResidualOddAt_le hθ hcert hf
  have hD := hshift f hf hfv
  have hB := abs_sum_massPhiVbar_mul_coordOdd_le hs hb hf
  have hC := abs_integral_inner_eigenResidual_le h466 hf
  have hN := PDE.Analysis.integral_norm_sq_eq_eLpNorm_toReal_sq hf
  have hI0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  -- the sum of Lemma 3 in terms of the raw columns
  have hid : ∑ j, coordOdd f j * ∫ x, ⟪residualOdd j x, f x⟫ =
      -(∑ j, coordOdd f j * ∫ x, ⟪rawResidualOdd j x, f x⟫) +
        (∑ j, massPhiVbar j * coordOdd f j) *
          ∫ x, ⟪eigenResidual vbar qbar lambdaBar x, f x⟫ := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_inner_residualOdd j hf hdiv hfv]
    ring
  -- the product of the two small factors
  have hBC := mul_le_mul hB hC (abs_nonneg _) (mul_nonneg hs ENNReal.toReal_nonneg)
  rw [← abs_mul] at hBC
  have h3 : s * (eLpNorm f 2 volume).toReal * (epsV * (eLpNorm f 2 volume).toReal) =
      epsV * s * ∫ x, ‖f x‖ ^ 2 := by
    rw [hN]
    ring
  rw [h3] at hBC
  have h4 : θ * (∫ x, ‖f x‖ ^ 2) + e * (∫ x, ‖f x‖ ^ 2) + epsV * s * (∫ x, ‖f x‖ ^ 2) ≤
      27 / 1000 * ∫ x, ‖f x‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hsum hI0
    linarith
  rw [hid, sum_coordOdd_mul_integral_rawResidualOdd lam hf]
  have h5 := abs_add_le (-((∑ j, coordOdd f j * ∫ x, ⟪rawResidualOddAt lam j x, f x⟫) +
      (lam - lambdaBar) *
        ∑ j, coordOdd f j * ∫ x, ⟪(rawInverseOdd j).cartesianVelocity x, f x⟫))
    ((∑ j, massPhiVbar j * coordOdd f j) * ∫ x, ⟪eigenResidual vbar qbar lambdaBar x, f x⟫)
  have h6 := abs_add_le (∑ j, coordOdd f j * ∫ x, ⟪rawResidualOddAt lam j x, f x⟫)
    ((lam - lambdaBar) *
      ∑ j, coordOdd f j * ∫ x, ⟪(rawInverseOdd j).cartesianVelocity x, f x⟫)
  rw [abs_neg] at h5
  linarith

/-- **(4.78) from upper matrices, at any budget and any number `lam`**, in the form the
authors' `verify_gram_spectrum` tests. Assume (4.66). Let `s ≥ 0` with `bᵀ GQ b ≤ s²`, let `e`
bound the cost of `lam` as in `odd_residual_le_of_gram`, and `θ ≥ 0` with `θ + e + ε_v s ≤ 0.027`.
Let `U` be a positive definite matrix above `W_r` at `lam`, and `V`, `V'` matrices above `K` and
`-K` in the order of quadratic forms, with `θ U - Uᵀ V U` and `θ U - Uᵀ V' U` of nonnegative
form. Then `Θ_r^v ≤ 0.027`.

The two tests give `|(W_r α)ᵀ K (W_r α)| ≤ θ αᵀ W_r α`, because `W_r` is a Gram matrix: it is
symmetric with a nonnegative form, which is what the certificate of upper matrices asks. -/
theorem odd_residual_le_of_upper_at (h466 : EigenpairResidualLe)
    {U V V' : Matrix (Fin 25 ⊕ Fin 25) (Fin 25 ⊕ Fin 25) ℝ} {lam θ s e : ℝ} (hθ : 0 ≤ θ)
    (hs : 0 ≤ s) (hb : massPhiVbar ⬝ᵥ gramQOdd *ᵥ massPhiVbar ≤ s ^ 2)
    (hshift : ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume → ∫ x, ⟪f x, vbar x⟫ = 0 →
      |(lam - lambdaBar) *
          ∑ j, coordOdd f j * ∫ x, ⟪(rawInverseOdd j).cartesianVelocity x, f x⟫| ≤
        e * ∫ x, ‖f x‖ ^ 2)
    (hsum : θ + e + epsV * s ≤ 27 / 1000)
    (hWU : ∀ x : Fin 25 ⊕ Fin 25 → ℝ, x ⬝ᵥ residualGramOddAt lam *ᵥ x ≤ x ⬝ᵥ U *ᵥ x)
    (hKV : ∀ x : Fin 25 ⊕ Fin 25 → ℝ,
      x ⬝ᵥ PDE.Analysis.Operator.swapHalf (Fin 25) *ᵥ x ≤ x ⬝ᵥ V *ᵥ x)
    (hKV' : ∀ x : Fin 25 ⊕ Fin 25 → ℝ,
      x ⬝ᵥ (-PDE.Analysis.Operator.swapHalf (Fin 25)) *ᵥ x ≤ x ⬝ᵥ V' *ᵥ x)
    (hU : U.PosDef)
    (hcert : ∀ x : Fin 25 ⊕ Fin 25 → ℝ, 0 ≤ x ⬝ᵥ (θ • U - Uᵀ * V * U) *ᵥ x)
    (hcert' : ∀ x : Fin 25 ⊕ Fin 25 → ℝ, 0 ≤ x ⬝ᵥ (θ • U - Uᵀ * V' * U) *ᵥ x) :
    OddResidualLe := by
  refine odd_residual_le_of_gram h466 hθ (fun α ↦ ?_) hs hb hshift hsum
  have h1 := CAS.Numerics.dotProduct_mulVec_mulVec_le_of_upper_posDef hθ
    (residualGramOddAt_isSymm lam) (dotProduct_residualGramOddAt_mulVec_nonneg lam) hWU hKV hU
    hcert α
  have h2 := CAS.Numerics.dotProduct_mulVec_mulVec_le_of_upper_posDef hθ
    (residualGramOddAt_isSymm lam) (dotProduct_residualGramOddAt_mulVec_nonneg lam) hWU hKV' hU
    hcert' α
  rw [Matrix.neg_mulVec, dotProduct_neg] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **(4.78) from upper matrices, at the authors' budget with the printed `ε_v`**, at the
corrected eigenvalue: `θ = 0.02690 - ε_v s`, with `s ≥ 0` an upper bound of `√(bᵀ GQ b)`. The
authors' code takes `4.808·10⁻⁶` for `ε_v`; `epsV` is the printed `4.81·10⁻⁶`, so a certificate
at their `θ` feeds `odd_residual_le_of_upper_at`. The two tests of `verify_gram_spectrum` for `W_r`
with `K` and `-K` at this `θ ≥ 0` give `Θ_r^v ≤ 0.0269 ≤ 0.027`. It is `odd_residual_le_of_upper_at`
at `lam = λ̄`, where the cost of the number is `0`, and at this `θ`. -/
theorem odd_residual_le_of_upper (h466 : EigenpairResidualLe)
    {U V V' : Matrix (Fin 25 ⊕ Fin 25) (Fin 25 ⊕ Fin 25) ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hb : massPhiVbar ⬝ᵥ gramQOdd *ᵥ massPhiVbar ≤ s ^ 2)
    (ht : 0 ≤ 269 / 10000 - epsV * s)
    (hWU : ∀ x : Fin 25 ⊕ Fin 25 → ℝ, x ⬝ᵥ residualGramOddAt lambdaBar *ᵥ x ≤ x ⬝ᵥ U *ᵥ x)
    (hKV : ∀ x : Fin 25 ⊕ Fin 25 → ℝ,
      x ⬝ᵥ PDE.Analysis.Operator.swapHalf (Fin 25) *ᵥ x ≤ x ⬝ᵥ V *ᵥ x)
    (hKV' : ∀ x : Fin 25 ⊕ Fin 25 → ℝ,
      x ⬝ᵥ (-PDE.Analysis.Operator.swapHalf (Fin 25)) *ᵥ x ≤ x ⬝ᵥ V' *ᵥ x)
    (hU : U.PosDef)
    (hcert : ∀ x : Fin 25 ⊕ Fin 25 → ℝ,
      0 ≤ x ⬝ᵥ ((269 / 10000 - epsV * s) • U - Uᵀ * V * U) *ᵥ x)
    (hcert' : ∀ x : Fin 25 ⊕ Fin 25 → ℝ,
      0 ≤ x ⬝ᵥ ((269 / 10000 - epsV * s) • U - Uᵀ * V' * U) *ᵥ x) : OddResidualLe :=
  odd_residual_le_of_upper_at h466 (e := 0) ht hs hb
    (fun f _ _ ↦ by rw [sub_self, zero_mul, abs_zero, zero_mul]) (by linarith) hWU hKV hKV' hU
    hcert hcert'

end Exact.November

end NavierStokes.Nonuniqueness
