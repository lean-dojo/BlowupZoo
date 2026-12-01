/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.Bounds
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.BlockBounds
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.AuxiliaryData
public import NavierStokes.Nonuniqueness.Exact.Candidates.AuxiliaryBound
public import FloatLib.Tactic.Interval
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.MassEnclosure
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.GradientTest
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryGradientFinal
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryMassFinal
public import NavierStokes.Nonuniqueness.Exact.Candidates.AuxiliaryGradientProjection
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.CrossFinal
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.Bound
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.Bound
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Bound

/-!
# `Θ_s^v ≤ 33.6` for the November data, and (4.78) and (4.87) from enclosures of integrals

## Motivation

`Θ_s^v ≤ 33.6`, (4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
pp. 40, 43-44 and 46) for the November data follow from enclosures of integrals of the stored
fields. (4.81) and (4.82) are theorems with no hypothesis (`OddMatrix.amplification_le`,
`MassTest.lean`; `OddMatrix.grad_amplification_le`, `GradientTest.lean`). Which of the three other
bounds is a theorem, and which inequalities, exactly, does a quadrature certificate have to prove
for the rest?

## The idea

One radius for each matrix serves every test of Section 4.5.1 that uses the matrix: the
smallest of the radii of these tests. Four inputs of the tests are theorems. The Gram matrix
`GQ` of the fields `q_j = Q ψ̄_j / λ̄_j` is within `2⁻¹² / 25` of its stored centres, by the node
family of the odd sector (`November.gramQOdd_enclosure`). The cross matrix `X` of the fields
`q_i` and the raw odd inverse fields is within `2.6·10⁻⁴` of its stored centres, by the node
family of the cross pairs (`November.crossQPhi_enclosure`). The Gram matrix `H` of the raw odd
inverse fields is within `0.0099` of its stored centres, by the 76 batches of the mass rows,
read from both sides (`gramPhiRawOdd_enclosure`). The masses `b_j = ⟨Φ_j, v̄⟩` are at most
`1.9·10⁻⁵` in absolute value, by the 76 batches of the pairings with the eigenfunction
(`OddFields.abs_massPhiVbar_le`).

The matrix test of `Θ_s^v` uses these four and nothing else, so `Θ_s^v ≤ 33.6` is a theorem
with no hypothesis (`thetaSBound`). (4.78) takes two more matrices, `G_BR` and `GR`: every entry
within a radius of its stored centre (`residual_le_of_radii`). Both matrices are
formed with the raw residual columns at the stored eigenvalue `rawEigenvalue`, an exact dyadic
number, not at `λ̄`, which is known only within `ε_v` of it: the difference of the columns is
`(λ_raw - λ̄) Φ_j`, and (4.81) bounds what it adds to `Θ_r^v` by `52.1 ε_v`. (4.78) follows from
the two enclosures with the bound `‖E_raw‖ ≤ ε_v` of the raw residual of the eigenpair, which
gives (4.66) and `|λ̄ - λ_raw| ≤ ε_v`. `AuxiliaryEnclosures` lists two families that give
(4.87): the residual of the solve of the trial and the 25 pairings `⟨E_j, v̄⟩` of the
residual columns, at the stored eigenvalue too, with `v̄`. The integral `z₂ = ‖Z‖²` of the
authors' residual is not asked for: `Z` is `η w̄` plus the residual `R` of the solve, the mass
of the trial is a theorem
(`OddFields.integral_inner_rawAuxiliary_le`), and a bound of `‖Z‖²` follows from a bound of
`‖R‖²` (`integral_norm_sq_auxiliaryResidual_le`). The trace `tr(GR·GQ)` of the authors' allowance
is not asked for either: it bounds the part `∑_j ⟨E_j, v̄⟩ q_j` of the source error, and the
pairings bound it directly (`November.eigenvalue_functional_le_of_coeff`). With the pairings
within `10⁻⁴` the source coefficients are within `2·10⁻⁴` of their centres and the allowance of
the source is `√(1/8000)/√η`, about `0.023`, so `‖Z‖² ≤ 31.2` is
enough, which follows from `‖R‖² ≤ 4.6·10⁻³`. Three
more inputs of (4.87) are theorems: the integral `w₁ = ‖∇w⊥‖² ≤ 89.4` of the projected trial
(`integral_sum_norm_sq_fderiv_auxiliaryPerp_le`), the radii `10⁻⁴` of the 25 source centres, by
the node family of the block of the eigenfunction (`November.sourceCoefficient_enclosure`), and
the size of the entries of `GQ`, which comes from the enclosure of `GQ`.

The authors test (4.81) on the stored centre of `H` with the radius `2/25`. With `H` enclosed
that form of the test passes too, and an `example` says so.

## Main results

All for one example, the November data.

* `thetaSBound`: `Θ_s^v ≤ 33.6`, that is `|⟨G^v f, f⟩| ≤ 32.6 ‖f‖²` for every `f ∈ L²(ℝ³)`.
  No hypothesis.
* `residual_le_of_radii`: (4.78) from the bound of the raw residual of the eigenpair
  (`RawResidualBound`) and enclosures of `G_BR` and `GR` at the stored eigenvalue, for all radii
  that the test allows. `residual_le_of_ballEnclosures` (`BallEnclosures.lean`) uses it.
* An `example`: (4.81) in the authors' form of the test, `amplification_le_of_enclosures` at the
  proved enclosures of `GQ` and `H`. No hypothesis.
* `integral_sum_norm_sq_fderiv_auxiliaryPerp_le`: `‖∇w⊥‖² ≤ 89.4` for the projected trial of
  (4.87). No hypothesis: the bounds of `‖∇w̄‖²`, of `⟨w̄, v̄⟩` and `d₀ ≤ 2` are theorems.
* `integral_norm_sq_auxiliaryResidual_le`: `‖Z‖² ≤ (1 + s) r + (1 + 1/s) η² · 566.29` from
  `‖Z - η w̄‖² ≤ r` at `η = 0.23187`, for every `r` and every `s > 0`.
* `AuxiliaryEnclosures`: two families that give (4.87), as a proposition:
  `‖Z - η w̄‖² ≤ 4.6·10⁻³` and `|⟨E_j, v̄⟩| ≤ 9.9·10⁻⁵` for the 25 residual columns at the stored
  eigenvalue. Later modules prove both.
* `AuxiliaryEnclosures.eigenvalue_functional_le`: (4.87) from that proposition and the bound
  of the raw residual of the eigenpair, which moves the pairings to the columns at `λ̄` at the cost
  `ε_v · 1.9·10⁻⁵`.

## Relations

The bounds are `thetaSBound_of_enclosures`, `residual_le_of_enclosures`, `abs_gramQOdd_le`
(`BlockBounds.lean`), `November.eigenvalue_functional_le_of_coeff` with `abs_sourceCoeff_sub_le`
(`Exact/Candidates/AuxiliaryBound.lean`) and `November.abs_integral_inner_rawResidualOdd_vbar_le`
(`Exact/Candidates/OddResidual.lean`), at four theorems:
`November.gramQOdd_enclosure` (`../OddQGram/Bound.lean`), `November.crossQPhi_enclosure`
(`../OddCross/Bound.lean`), `gramPhiRawOdd_enclosure` (`MassEnclosure.lean`) and
`OddFields.abs_massPhiVbar_le` (`../OddFields/CrossFinal.lean`). So this module imports the
node family of the odd sector, the node family of the cross pairs (400 node modules), the 76
batches of the mass rows and the 76 batches of the pairings with the eigenfunction.
`AuxiliaryEnclosures.eigenvalue_functional_le` uses a fifth theorem,
`November.sourceCoefficient_enclosure` (`../OddCentres/Bound.lean`), so this module imports the node
family of the block of the eigenfunction too (80 node modules). The mass of the trial is
`OddFields.integral_inner_rawAuxiliary_le` (`../OddFields/AuxiliaryMassFinal.lean`), from the
same 76 batches as the pairing of the trial with the eigenfunction, and Young's inequality is
PDEAtlas's `PDE.Analysis.integral_sum_norm_sq_le_young_of_norm_le_sub_smul` (staged).
`integral_sum_norm_sq_fderiv_auxiliaryPerp_le` is
`November.integral_sum_norm_sq_fderiv_auxiliaryPerp_le_of_raw`
(`Exact/Candidates/AuxiliaryGradientProjection.lean`) at the three theorems
`OddFields.integral_sum_norm_sq_fderiv_rawAuxiliary_le`
(`../OddFields/AuxiliaryGradientFinal.lean`), `OddFields.abs_integral_inner_rawAuxiliary_vbar_le`
(`../OddFields/AuxiliaryMassFinal.lean`) and `gradVbarSq_le_two` (`GradientTest.lean`), so the
module also imports the three families of batches of gradient rows and the 76 batches of the
pairings of the trial with the eigenfunction. The `example` is
`amplification_le_of_enclosures` (`Bounds.lean`), whose kernel check is `test481_check`
(`Tests.lean`). (4.78), (4.81), (4.82), `Θ_s^v ≤ 33.6` and (4.87) are
among the printed bounds that `November.propositions_of_printed`
(`Candidates/EigenpairPerturbation.lean`) assumes.

## What stays open

`AuxiliaryEnclosures` is not proved in this module: its first field is proved in
`ExactCert/AuxSolve/SolveResidual.lean` and its second in
`ExactCert/OddPairing/PairingChecks.lean`, and with it (4.87)
(`OddMatrix.eigenvalue_functional_le`, `OddFamilyBounds.lean`). The two enclosures that
`residual_le_of_radii` takes (1,250 inequalities, 950 of them distinct, since `GR` is symmetric)
are not proved here either: (4.78) is proved from the enclosures of the ball integrals of the
columns and their norms off the ball (`BallEnclosures.lean`, `OddMatrix.residual_le` in
`OddFamilyBounds.lean`), which give them at the radii `2·10⁻⁶` and `1.93·10⁻⁶`, with the weight
`24/5`. The authors' route to (4.87), with the trace `tr(GR·GQ)` in the place of the pairings
(`November.eigenvalue_functional_le_of_bounds`, `Exact/Candidates/AuxiliaryBound.lean`), is not
carried out: no theorem bounds the trace.

The authors' form of the test of (4.82), on a centre of `D_φ` with a radius, is not stated in
this library: no theorem encloses the entries of `D_φ` or the numbers `d_j`, and (4.82) is
proved from an upper form (`OddMatrix.grad_amplification_le`, `GradientTest.lean`).

The centres are the float values of the planner on the grid `2^-30`. The planner's values at
two grids (`2048, 1536, 1024` and `1536, 1152, 768` nodes) differ by at most `2·10⁻¹²` in every
entry of the six matrices, against a smallest proved radius of `1.93·10⁻⁶` for an entry (`GR`);
its values of `w₁`, `z₂` and
`tr(GR·GQ)` are `89.0710`, `30.4377` and `0.0021916`, and its value of `‖Z - η w̄‖²` at
`η = 0.23187` is `1.2842·10⁻⁴`, against the `4.6·10⁻³` of `AuxiliaryEnclosures` (the multiple
of `w̄` closest to `Z` is `0.23184 w̄`). The 25 pairings `⟨E_j, v̄⟩`, computed with the planner's
operators on the grid `384, 256, 256`, are at most `2.1·10⁻¹¹` in absolute value, against
`9.9·10⁻⁵`. Whether the planner computes the integrals
as this library defines them is checked in Lean for the two matrices `G_BR` and `GR` on the
ball: the kernel compares the totals of the ball family with their centres
(`ExactCert/OddBall/Bound.lean`). The centre of `D_φ` is not stored: no bound uses it. For
`GQ`, `X` and `H`
it is checked: the kernel compares the centres of `GQ` with the matrix of the node family of
the odd sector (`November.oddQTotal_center`), the centres of `X` with the matrix of the node
family of the cross pairs (`November.oddCrossTotal_center`), and the centres of `H` with the
stored values of the mass rows (`massCorners_check`, `MassEnclosure.lean`). The 25 centres of
the source coefficients are checked too: the kernel compares them with the numbers of the node
family of the block of the eigenfunction (`November.eigenCrossTotal_center_bounds`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddMatrix

open MeasureTheory Matrix CAS.Numerics NavierStokes.Nonuniqueness.Exact.November
open scoped RealInnerProductSpace

/-! ### `Θ_s^v ≤ 33.6` -/

/-- **`Θ_s^v ≤ 33.6` for the November data** (Hou, Wang and Yang, arXiv:2509.25116v3,
Section 4.5.1, pp. 40 and 46), with no hypothesis: `|⟨G^v f, f⟩| ≤ 32.6 ‖f‖²` for every
`f ∈ L²(ℝ³)`, so the symmetric part of `G^v` has norm at most `32.6`. Page 40 uses it in the
form `|⟨v₁ + G^v v₁, v₁⟩| ≤ 33.6 ‖v₁‖²` (`ThetaSBound.abs_integral_inner_add_le`). The matrix
test `thetaSBound_of_enclosures` asks for four enclosures and all four are theorems: the entries
of `GQ` (`November.gramQOdd_enclosure`, the node family of the odd sector), of the cross
matrix `X` (`November.crossQPhi_enclosure`, the node family of the cross pairs) and of `H`
(`gramPhiRawOdd_enclosure`, the 76 batches of the mass rows) within their radii of the stored
centres, and `|b_j| ≤ 1.9·10⁻⁵` (`OddFields.abs_massPhiVbar_le`). -/
theorem thetaSBound : ThetaSBound :=
  thetaSBound_of_enclosures gramQOdd_enclosure crossQPhi_enclosure gramPhiRawOdd_enclosure
    OddFields.abs_massPhiVbar_le

/-! ### (4.78) from enclosures of `G_BR` and `GR` -/

/-- **(4.78) from enclosures of `G_BR` and `GR` at the stored eigenvalue, for all radii that the
test allows**: `Θ_r^v ≤ 0.027` under the bound `‖E_raw‖ ≤ ε_v` of the raw residual of the
eigenpair, if every entry of `G_BR` is within `r₁₂` and every entry of `GR` within `r₂₂` of its
stored centre, for a weight `q > 0` with `25 (2⁻¹² / 25 + r₁₂ q) ≤ 2⁻¹¹` and
`25 (r₁₂ + r₂₂ q) ≤ q · 2⁻¹⁴`. The two matrices are two of the six of the authors' Step 6, formed
with the raw residual columns at the stored eigenvalue; the centres are in units of `2^-30`. It
is `residual_le_of_enclosures` at three theorems: the enclosure of
`GQ`, the bound `|b_j| ≤ 1.9·10⁻⁵`, and (4.81) in the authors' form of its test, on the proved
enclosures of `GQ` and `H` (`amplification_le_of_enclosures`). The bound of the raw residual gives
(4.66) and `|λ̄ - λ_raw| ≤ ε_v`; no enclosure of `λ̄` is needed. -/
theorem residual_le_of_radii (hraw : RawResidualBound) {r₁₂ r₂₂ q : ℝ} (hq : 0 < q)
    (hBR : ∀ i j, |crossQResidualOddAt rawEigenvalue i j - (centerBR i j : ℝ) / 2 ^ 30| ≤ r₁₂)
    (hR : ∀ i j, |gramResidualOddAt rawEigenvalue i j - (centerR i j : ℝ) / 2 ^ 30| ≤ r₂₂)
    (h₁ : 25 * (1 / 102400 + r₁₂ * q) ≤ 1 / 2 ^ 11)
    (h₂ : 25 * (r₁₂ + r₂₂ * q) ≤ q * (1 / 2 ^ 14)) : OddResidualLe :=
  residual_le_of_enclosures hraw
    (amplification_le_of_enclosures
        (fun i j ↦ (gramQOdd_enclosure i j).trans (by norm_num [radiusQ]))
      fun i j ↦ (gramPhiRawOdd_enclosure i j).trans (by norm_num [radiusV]))
    gramQOdd_enclosure hq hBR hR h₁ h₂ OddFields.abs_massPhiVbar_le

/-! ### The authors' form of the test of (4.81)

The authors test (4.81) on entrywise enclosures: the stored centre of `GQ` with `2⁻¹⁰` on the
diagonal and the stored centre of `H` with `2` on the diagonal, that is the radii `2⁻¹⁰/25` and
`2/25` (`amplification_le_of_enclosures`, `Bounds.lean`, with the kernel check `test481_check`).
Both enclosures are theorems, within the smaller radii `2⁻¹²/25` and `0.0099`, so this form of the
test passes with no hypothesis. `OddMatrix.amplification_le` (`MassTest.lean`) proves the same
statement from an upper matrix of the mass form, without the centres of `H`. -/

example : OddAmplificationLe :=
  amplification_le_of_enclosures (fun i j ↦ (gramQOdd_enclosure i j).trans (by norm_num [radiusQ]))
    (fun i j ↦ (gramPhiRawOdd_enclosure i j).trans (by norm_num [radiusV]))

/-! ### The gradient of the projected trial -/

/-- **`‖∇w⊥‖² ≤ 89.4`** for the projected trial `w⊥ = w̄ - ⟨w̄, v̄⟩ v̄` of (4.87) of
arXiv:2509.25116v3 (p. 43), with no hypothesis. By Young's inequality with `η = 1/500`
(`November.integral_sum_norm_sq_fderiv_auxiliaryPerp_le_of_raw`),
`‖∇w⊥‖² ≤ 1.002 ‖∇w̄‖² + 501 ⟨w̄, v̄⟩² d₀`. The three numbers are bounded by theorems:
`‖∇w̄‖² ≤ 89.16` (`OddFields.integral_sum_norm_sq_fderiv_rawAuxiliary_le`, from the 77 batches of
the gradient rows of the trial), `|⟨w̄, v̄⟩| ≤ 7.4·10⁻⁵`
(`OddFields.abs_integral_inner_rawAuxiliary_vbar_le`, from the 76 batches of the mass pairings
of the trial with the eigenfunction; `0.005` is used) and `d₀ ≤ 2` (`gradVbarSq_le_two`). -/
theorem integral_sum_norm_sq_fderiv_auxiliaryPerp_le :
    ∫ x, ∑ i : Fin 3, ‖fderiv ℝ auxiliaryPerp x (EuclideanSpace.single i 1)‖ ^ 2 ≤ 894 / 10 :=
  (integral_sum_norm_sq_fderiv_auxiliaryPerp_le_of_raw (η := 1 / 500) (by norm_num)
    OddFields.integral_sum_norm_sq_fderiv_rawAuxiliary_le
    (OddFields.abs_integral_inner_rawAuxiliary_vbar_le.trans
      (by norm_num : (74 : ℝ) / 10 ^ 6 ≤ 1 / 200)) gradVbarSq_le_two).trans (by norm_num)

/-- **The residual `Z` of Step 7 from the residual of the solve of the trial.** The residual
`Z` (the field `E_η` of (4.50) of arXiv:2509.25116v3, p. 39, with the centres `centerC`) is
`η w̄` plus the residual `R = Z - η w̄` of the solve `η w - Δw + ∇p + α v̄ = g₀` for the stored
trial `w̄`, at `η = 0.23187`. If `‖R‖² ≤ r`, then for every `s > 0`

`‖Z‖² ≤ (1 + s) r + (1 + 1/s) η² · 566.29`,

by Young's inequality (`PDE.Analysis.integral_sum_norm_sq_le_young_of_norm_le_sub_smul` for one
function) and the mass of the trial, at most `566.29`
(`OddFields.integral_inner_rawAuxiliary_le`). So a bound of `‖Z‖²`, a number of size `30`, follows
from a bound of the small number `‖R‖²`: `r = 4.6·10⁻³` and `s = 83` give `31.2`. -/
theorem integral_norm_sq_auxiliaryResidual_le {r : ℝ}
    (hR : ∫ x, ‖auxiliaryResidual (fun j ↦ ((centerC j : ℚ) : ℝ)) x -
        (23187 / 100000 : ℝ) • rawAuxiliary.cartesianVelocity x‖ ^ 2 ≤ r) {s : ℝ} (hs : 0 < s) :
    ∫ x, ‖auxiliaryResidual (fun j ↦ ((centerC j : ℚ) : ℝ)) x‖ ^ 2 ≤
      (1 + s) * r + (1 + 1 / s) * ((23187 / 100000 : ℝ) ^ 2 * (56629 / 100)) := by
  have hZ := memLp_two_auxiliaryResidual (fun j ↦ ((centerC j : ℚ) : ℝ))
  have hw := (rawAuxiliary.decayingFieldBounds rawAuxiliary_scale_pos).memLp_two
  have hW : ∫ x, ‖rawAuxiliary.cartesianVelocity x‖ ^ 2 ≤ 56629 / 100 := by
    have h := OddFields.integral_inner_rawAuxiliary_le
    simp only [real_inner_self_eq_norm_sq] at h
    exact h
  -- Young's inequality with the parameter `s`, for the one function `Z = R + η w̄`
  have hY := PDE.Analysis.integral_sum_norm_sq_le_young_of_norm_le_sub_smul (μ := volume)
    (G := fun (_ : Unit) ↦ auxiliaryResidual (fun j ↦ ((centerC j : ℚ) : ℝ)))
    (A := fun (_ : Unit) x ↦ auxiliaryResidual (fun j ↦ ((centerC j : ℚ) : ℝ)) x -
      (23187 / 100000 : ℝ) • rawAuxiliary.cartesianVelocity x)
    (B := fun (_ : Unit) ↦ rawAuxiliary.cartesianVelocity) (t := -(23187 / 100000))
    hs
    (fun _ ↦ (hZ.sub (hw.const_smul (23187 / 100000 : ℝ))).norm.integrable_sq)
    (fun _ ↦ hw.norm.integrable_sq)
    (Filter.Eventually.of_forall fun x _ ↦ le_of_eq (congrArg norm (by
      change auxiliaryResidual (fun j ↦ ((centerC j : ℚ) : ℝ)) x =
        auxiliaryResidual (fun j ↦ ((centerC j : ℚ) : ℝ)) x -
          (23187 / 100000 : ℝ) • rawAuxiliary.cartesianVelocity x -
            -(23187 / 100000 : ℝ) • rawAuxiliary.cartesianVelocity x
      module)))
  simp only [Finset.univ_unique, Finset.sum_singleton] at hY
  rw [neg_sq] at hY
  -- the two bounds
  have h1s : (0 : ℝ) ≤ 1 + s := by linarith
  have h1s' : (0 : ℝ) ≤ 1 + 1 / s := by positivity
  have h2 := mul_le_mul_of_nonneg_left hR h1s
  have h3 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hW (sq_nonneg (23187 / 100000 : ℝ))) h1s'
  linarith

/-- **The enclosures of Step 7 that this module leaves as a proposition**, for the November
data: the two families that (4.87) needs besides `‖∇w⊥‖² ≤ 89.4`, the radii of the 25 source
centres and the size of the entries of `GQ`, which are theorems. Later modules prove both
(`ExactCert/AuxSolve/SolveResidual.lean`, `ExactCert/OddPairing/PairingChecks.lean`). Both ask
for small numbers with room: in floating point the first integral is `1.2842·10⁻⁴` and the 25
pairings are at most `2.1·10⁻¹¹`. -/
structure AuxiliaryEnclosures : Prop where
  /-- `‖Z - η w̄‖² ≤ 4.6·10⁻³` at `η = 0.23187`, for the residual `Z` of Step 7 with the centres
  `centerC` and the stored trial `w̄`: the residual of the solve of the trial. -/
  solveResidual : ∫ x, ‖auxiliaryResidual (fun j ↦ ((centerC j : ℚ) : ℝ)) x -
      (23187 / 100000 : ℝ) • rawAuxiliary.cartesianVelocity x‖ ^ 2 ≤ 46 / 10 ^ 4
  /-- `|⟨E_j(λ_raw), v̄⟩| ≤ 9.9·10⁻⁵` for the 25 raw residual columns at the stored eigenvalue:
  the solves are orthogonal to `v̄`. -/
  pairings : ∀ j, |∫ x, ⟪rawResidualOddAt rawEigenvalue j x, vbar x⟫| ≤ 99 / 10 ^ 6

/-- **(4.87) from the enclosures**: `M₅^v ≤ 15` at the mass weight `0.23187`. It is
`November.eigenvalue_functional_le_of_coeff` with these numbers:

* `‖∇w⊥‖² ≤ 89.4`, a theorem (`integral_sum_norm_sq_fderiv_auxiliaryPerp_le`);
* `‖Z‖² ≤ 31.2`, from the residual of the solve (`integral_norm_sq_auxiliaryResidual_le` at
  `s = 83`);
* the source coefficients `c_j` within `2·10⁻⁴` of the centres `centerC`
  (`November.abs_sourceCoeff_sub_le`): `μ_j - ⟨Q ψ̄_j, v̄⟩` is within `10⁻⁴` of the centre by the
  node family of the block of the eigenfunction (`November.sourceCoefficient_enclosure`), and
  `|⟨E_j, v̄⟩| ≤ 10⁻⁴` follows from the second family, `|⟨E_j(λ_raw), v̄⟩| ≤ 9.9·10⁻⁵`, with
  `|λ̄ - λ_raw| ≤ ε_v` and `|b_j| ≤ 1.9·10⁻⁵`
  (`November.abs_integral_inner_rawResidualOdd_vbar_le`);
* `aᵀ|GQ|a ≤ 625 · 5 · 4·10⁻⁸ = 1/8000`, since the entries of `GQ` are at most `5` by the
  enclosure of `GQ` (`November.gramQOdd_enclosure`).

The closing inequality `√(89.4 + 31.2/η) + √(1/8000)/√η ≤ 15` (left side about `14.9885`) is
checked by interval arithmetic. The enclosures of Step 6 are not used, and neither are the trace
`tr(GR·GQ)` and the Gram matrix `GR` of the residual columns. -/
theorem AuxiliaryEnclosures.eigenvalue_functional_le (ha : AuxiliaryEnclosures)
    (hraw : RawResidualBound) :
    EigenvalueFunctionalLe := by
  refine eigenvalue_functional_le_of_coeff (a := fun _ ↦ 1 / 10 ^ 4 + 1 / 10 ^ 4) (σ := 1 / 8000)
    integral_sum_norm_sq_fderiv_auxiliaryPerp_le
    ((integral_norm_sq_auxiliaryResidual_le ha.solveResidual (s := 83) (by norm_num)).trans
      (by norm_num : _ ≤ (312 / 10 : ℝ)))
    (fun j ↦ abs_sourceCoeff_sub_le (sourceCoefficient_enclosure j)
      ((abs_integral_inner_rawResidualOdd_vbar_le hraw j (OddFields.abs_massPhiVbar_le j)
        (ha.pairings j)).trans (by norm_num [epsV]))) ?_ ?_
  · exact (PDE.Analysis.Operator.sum_sum_mul_abs_mul_le_card_sq
      (g := fun i j ↦ ∫ x, ⟪qOdd i x, qOdd j x⟫) (a := 1 / 10 ^ 4 + 1 / 10 ^ 4) (M := 5)
      (by norm_num) (fun i j ↦ abs_gramQOdd_le gramQOdd_enclosure i j)).trans
        (by rw [Fintype.card_fin]; norm_num)
  · interval

end NavierStokes.Nonuniqueness.Exact.OddMatrix
