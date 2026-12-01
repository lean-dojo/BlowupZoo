/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.StageValues
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.CartesianReconstruction
public import NavierStokes.Nonuniqueness.Determinant.ResidualPTable
public import NavierStokes.Nonuniqueness.Eigenvalue.WeightedVelocityTable
public import PDE.CoordinateSystems.Spherical.Calculus

/-!
# The frame components of a stored odd field at a radius, as sums of angular modes

## Motivation

The bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and
46) needs the cross matrix `X` of the pairings of `Q ψ̄_a` with the 25 odd inverse fields `Φ_b`
on the ball of radius 32. The rule of the ball takes each field at a node `r = 32 u / v` as six
rows of coefficients of `cos (k θ)` and `sin (k θ)`. Which function of `θ` do the rows of a
field in the stored odd layout stand for, and which are its coefficients?

## The idea

At a radius `r > 0` the Cartesian field is its three frame components, and a frame component
is `cos β` times a table of the layout, `β = arctan (r / scale)`. A table is a sum over the 150
spherical columns of a column sum in `β` times an angular part in `θ`. The angular parts are the
zonal harmonic of degree `2l + 1`, minus its derivative, and `sin ((2l+2)θ)`. Each of them is a
finite sum of the modes `cos ((2j+1)θ)`, `sin ((2j+1)θ)`, `sin ((2j+2)θ)` of level 8's table
kernel, with the numbers of the odd angular conversion. So a frame component is a sum of 150
modes, and the coefficient of the mode `j` is a sum over the columns of the column sum times a
conversion number.

The kernel program multiplies a column sum by the scale of its first stage. So the conversion
number is taken over that scale (`ballConv`), and the coefficient of the mode `j` is written
with the scaled column sums (`thetaCoef`): the program computes the scaled column sums first
and multiplies them with stored integers near `2^g · ballConv`.

## Main results

* `Eigenpair.ballConv` (definition; the three components, 150 columns and 150 modes): the
  conversion number over the scale of the first stage.
* `Eigenpair.CandidateCoefficients.thetaCoef`, `ballTableExact` (definitions; all stored odd
  fields with 150 columns, all `β`, all nodes, all scales `σ`): the coefficient of an angular
  mode, and minus the frame component at the node `r = 32 u / v` over `2^σ`.
* `OddFields.BallConvRows` (definition; all grids `2^-g`, all integer tables, all packed
  columns): stored conversion columns in the form of level 8's packed combination.
* `OddFields.columnAngular_eq_sum_ballConv` (scope: all components, columns and `θ`): an
  angular part is the scale of the first stage times the sum of the 150 modes with the
  numbers `ballConv`.
* `CandidateCoefficients.sum_columnValue_mul_columnAngular` (all stored odd fields, all `M`,
  `L`, `β`, `θ`): a table of the layout is the sum over the columns of the column sum times the
  angular part.
* `OddFields.sphericalVelocity_eq_sum_thetaCoef` (all stored odd fields with 150 columns, all
  `r`, `θ`, all components): a frame component is the sum of the 150 modes with the
  coefficients `thetaCoef`.
* `OddFields.ballTableExact_eq_sum`, `continuous_ballTableExact` (all such fields, all nodes,
  all `σ`): the exact function as a sum of modes, and its continuity in `θ`.
* `CandidateCoefficients.inner_frame_cartesianVelocity_point` (all stored odd fields, all `M`,
  `L`, all `r > 0`, all angles): the inner product of a frame vector with the Cartesian field
  at a point is the spherical component.

## Relations

`columnAngular`, `stageScale`, `CandidateCoefficients.columnValue` are in
`Exact/OddFields/StageValues.lean`; `scalarAngularBasis`, `polarAngularBasis`,
`angularConversion` in `Profile/Eigenpair/AngularConversion.lean`; `sphericalVelocity` in
`Profile/Eigenpair/Candidate.lean`. The modes are level 8's `Determinant.oddThetaMode`
(`Determinant/ResidualPTable.lean`) with `FiniteRank.oddThetaMode_zero`, `oddThetaMode_one`,
`oddThetaMode_two` (`Eigenvalue/WeightedVelocityTable.lean`). The frame identity
`inner_frame_cartesianVelocity_point` is `CandidateCoefficients.cartesianVelocity_point`
(`Profile/Eigenpair/CartesianReconstruction.lean`) with PDEAtlas's `frameVector_apply` and
`inner_frame_frameVector`; its twin for level 8's layout is `Determinant.velBallT_eq_inner`
(`Determinant/OddBallVelTablesSpec.lean`), and `Forcing.crossFun_point`
(`Exact/Forcing/CrossTarget.lean`) uses it. `BallConvRows` is the hypothesis of
`FiniteRank.signedSlot_massCombination` (`Profile/FiniteRank/MassGramRows.lean`) for three
integer tables. `Exact/OddFields/BallRowSound.lean` proves that the rows of the kernel are
near `ballTableExact`, `Exact/OddFields/BallConvRows.lean` gives `BallConvRows` from a kernel
check, and `Forcing.two_pi_mul_integral_crossFun_eq` (`Exact/Forcing/CrossTarget.lean`) reads
`ballTableExact` as minus a frame component of the Cartesian field over `2^σ`, by the frame
identity and the definition.

## What stays open

Nothing is computed here. The statements hold at every `β`; that the node `r = 32 u / v` of a
field of scale 22 has `β = Determinant.ballBeta u v` is used in `BallRowSound.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

/-- The conversion number: the coefficient of the angular mode `j` in the column `l` of
component `c`, over the scale of the first stage, so that
`columnAngular 150 c l θ = stageScale c l * ∑ j, ballConv c l j * oddThetaMode c j θ`. It is
`2^10` times the conversion number for the radial component, `-2^9 (2j+1) / ((2l+1)(2l+2))`
times it for the polar component, and `2^10` on the diagonal for the swirl. -/
def ballConv (c : Fin 3) (l j : Fin 150) : ℝ :=
  ![2 ^ 10 * (angularConversion 150 l j : ℝ),
    -(2 ^ 9 * (2 * (j : ℝ) + 1) * (angularConversion 150 l j : ℝ)) /
      ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2)),
    if l = j then 2 ^ 10 else 0] c

namespace CandidateCoefficients

/-- The coefficient of the angular mode `j` in `cos β` times the table of component `c` of a
stored odd field at `β`: the sum over the columns of the scaled column sum
`stageScale c l * (cos β * columnValue c l β)` times the conversion number. -/
def thetaCoef {M : ℕ} (B : CandidateCoefficients M 150) (β : ℝ) (c : Fin 3) (j : Fin 150) : ℝ :=
  ∑ l : Fin 150, stageScale c l * (Real.cos β * B.columnValue c l β) * ballConv c l j

/-- The exact function of the table of a stored odd field at the node `r = 32 u / v`: minus the
frame component over `2^σ`. -/
def ballTableExact {M : ℕ} (B : CandidateCoefficients M 150) (σ u v : ℕ) (i : Fin 3) (θ : ℝ) :
    ℝ :=
  -(B.sphericalVelocity (32 * u / v) θ i) / 2 ^ σ

/-- **A table of the layout is a sum over the columns**, for every stored odd field, every
component and all `β`, `θ`: the column sum times the angular part. The radial and the polar
table are their definitions; in the swirl the two sums are exchanged. -/
theorem sum_columnValue_mul_columnAngular {M L : ℕ} (B : CandidateCoefficients M L) (c : Fin 3)
    (β θ : ℝ) :
    ∑ l : Fin L, B.columnValue c l β * columnAngular L c l θ =
      ![B.radialComponent β θ, B.polarComponent β θ, B.swirlComponent β θ] c := by
  have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases h3 c with rfl | rfl | rfl
  · rfl
  · rfl
  · change _ = B.swirlComponent β θ
    rw [swirlComponent, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show B.columnValue 2 l β = ∑ m : Fin M, B.swirl m l * evenSineMode m β from rfl,
      show columnAngular L 2 l θ = evenSineMode l θ from rfl, Finset.sum_mul]

open PDE.CoordinateSystems.Spherical (frame point frameVector frameVector_apply
  inner_frame_frameVector)
open scoped RealInnerProductSpace

/-- **The frame components of the Cartesian field of a stored odd layout**, at every point of
positive radius and every pair of angles: the inner product with the frame vector `k` is the
spherical component `k`. The field is the frame vector of its spherical components
(`cartesianVelocity_point`) and the frame is orthonormal. -/
theorem inner_frame_cartesianVelocity_point {M L : ℕ} (B : CandidateCoefficients M L) {r : ℝ}
    (hr : 0 < r) (θ φ : ℝ) (k : Fin 3) :
    ⟪frame θ φ k, B.cartesianVelocity (point r θ φ)⟫ = B.sphericalVelocity r θ k := by
  have hB : B.cartesianVelocity (point r θ φ) = frameVector θ φ (B.sphericalVelocity r θ) := by
    rw [B.cartesianVelocity_point hr, frameVector_apply]
  rw [hB, inner_frame_frameVector]

end CandidateCoefficients

end NavierStokes.SpectralProfile.Eigenpair

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.Determinant (oddThetaMode continuous_oddThetaMode)
open PDE.CoordinateSystems.Spherical (frame point frameVector frameVector_apply
  inner_frame_frameVector)
open scoped RealInnerProductSpace

/-- **Stored conversion columns** in the form that `signedSlot_massCombination` asks for:
`col c l'` has 150 slots of width `massWidth` and holds `K c j l'` in the signed slot `149 - j`,
an integer of at most 216 bits within one unit of `2^g · ballConv c l' j`, and the absolute
values of a column add up to at most `2^(g+10) + 150`. -/
structure BallConvRows (g : ℕ) (K : ℕ → ℕ → ℕ → ℤ) (col : ℕ → ℕ → ℕ) : Prop where
  /-- A column has 150 slots of width `massWidth`. -/
  lt : ∀ c < 3, ∀ l' < 150, col c l' < 2 ^ (massWidth * 150)
  /-- The signed slot `149 - j` of the column `l'` is the integer `K c j l'`. -/
  slot_eq : ∀ c < 3, ∀ j < 150, ∀ l' < 150, signedSlot massWidth (149 - j) (col c l') = K c j l'
  /-- The integers have at most 216 bits. -/
  le : ∀ c < 3, ∀ j < 150, ∀ l' < 150, (K c j l').natAbs ≤ 2 ^ 216
  /-- An integer is within one unit of `2^g` times the conversion number. -/
  near : ∀ (c : Fin 3) (l' j : Fin 150), |(K c j l' : ℝ) - 2 ^ g * ballConv c l' j| ≤ 1
  /-- The absolute values of a column add up to at most `2^(g+10) + 150`. -/
  sum_le : ∀ c < 3, ∀ l' < 150, ∑ j ∈ Finset.range 150, (K c j l').natAbs ≤ 2 ^ (g + 10) + 150

/-! ### The angular parts as sums of modes -/

/-- **An angular part is the scale of the first stage times a sum of 150 modes**, for every
component `c`, column `l` and `θ`, with the numbers `ballConv`. The zonal harmonic and its
derivative are their sums of cosines and sines with the numbers of the odd conversion, and the
angular part of the swirl is one mode. -/
theorem columnAngular_eq_sum_ballConv (c : Fin 3) (l : Fin 150) (θ : ℝ) :
    columnAngular 150 c l θ =
      stageScale c l * ∑ j : Fin 150, ballConv c l j * oddThetaMode c j θ := by
  have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases h3 c with rfl | rfl | rfl
  · change scalarAngularBasis 150 l θ = 1 / 2 ^ 10 *
      ∑ j : Fin 150, 2 ^ 10 * (angularConversion 150 l j : ℝ) * oddThetaMode 0 j θ
    rw [scalarAngularBasis, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [oddThetaMode_zero]
    ring
  · change polarAngularBasis 150 l θ =
      -((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2)) / 2 ^ 9 *
        ∑ j : Fin 150, -(2 ^ 9 * (2 * ((j : ℕ) : ℝ) + 1) * (angularConversion 150 l j : ℝ)) /
          ((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2)) * oddThetaMode 1 j θ
    have hμ : (0 : ℝ) < (2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2) := by positivity
    have e : ∀ μ a b s : ℝ, μ ≠ 0 →
        -μ / 2 ^ 9 * (-(2 ^ 9 * a * b) / μ * s) = a * b * s := by
      intro μ a b s h
      calc -μ / 2 ^ 9 * (-(2 ^ 9 * a * b) / μ * s) = μ / μ * (a * b * s) := by ring
        _ = a * b * s := by rw [div_self h, one_mul]
    rw [polarAngularBasis, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [oddThetaMode_one]
    exact (e _ _ _ _ hμ.ne').symm
  · change evenSineMode l θ = 1 / 2 ^ 10 *
      ∑ j : Fin 150, (if l = j then (2 : ℝ) ^ 10 else 0) * oddThetaMode 2 j θ
    rw [Finset.mul_sum, Finset.sum_eq_single l]
    · rw [ite_eq_left rfl, oddThetaMode_two, evenSineMode]
      ring
    · intro j _ hj
      rw [ite_eq_right (fun h ↦ hj h.symm), zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ l) h

/-! ### A frame component as a sum of modes -/

/-- **A frame component at a radius is a sum of 150 angular modes**, for every stored odd field
with 150 columns, every `r`, `θ` and every component: the coefficient of the mode `j` is
`thetaCoef` at `β = arctan (r / scale)`. The component is `cos β` times the table, the table is
the sum over the columns (`sum_columnValue_mul_columnAngular`), each angular part is a sum of
modes (`columnAngular_eq_sum_ballConv`), and the two sums are exchanged. -/
theorem sphericalVelocity_eq_sum_thetaCoef {M : ℕ} (B : CandidateCoefficients M 150) (r θ : ℝ)
    (c : Fin 3) :
    B.sphericalVelocity r θ c =
      ∑ j : Fin 150, B.thetaCoef (Real.arctan (r / B.scale)) c j * oddThetaMode c j θ := by
  have h : B.sphericalVelocity r θ c = Real.cos (Real.arctan (r / B.scale)) *
      ∑ l : Fin 150, B.columnValue c l (Real.arctan (r / B.scale)) * columnAngular 150 c l θ := by
    rw [B.sum_columnValue_mul_columnAngular]
    rfl
  rw [h, Finset.mul_sum]
  calc ∑ l : Fin 150, Real.cos (Real.arctan (r / B.scale)) *
          (B.columnValue c l (Real.arctan (r / B.scale)) * columnAngular 150 c l θ)
      = ∑ l : Fin 150, ∑ j : Fin 150, stageScale c l *
          (Real.cos (Real.arctan (r / B.scale)) *
            B.columnValue c l (Real.arctan (r / B.scale))) * ballConv c l j *
              oddThetaMode c j θ := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [columnAngular_eq_sum_ballConv, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin 150, ∑ l : Fin 150, stageScale c l *
          (Real.cos (Real.arctan (r / B.scale)) *
            B.columnValue c l (Real.arctan (r / B.scale))) * ballConv c l j *
              oddThetaMode c j θ := Finset.sum_comm
    _ = ∑ j : Fin 150, B.thetaCoef (Real.arctan (r / B.scale)) c j * oddThetaMode c j θ :=
        Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm

/-- **The exact function of the table as a sum of 150 modes**, for every stored odd field with
150 columns, every node, every `σ` and every `θ`: the coefficients are `thetaCoef` at
`β = arctan (32 u / v / scale)`. It is `sphericalVelocity_eq_sum_thetaCoef` at the radius of
the node. -/
theorem ballTableExact_eq_sum {M : ℕ} (B : CandidateCoefficients M 150) (σ u v : ℕ) (i : Fin 3)
    (θ : ℝ) :
    B.ballTableExact σ u v i θ =
      -(∑ j : Fin 150, B.thetaCoef (Real.arctan (32 * u / v / B.scale)) i j *
        oddThetaMode i j θ) / 2 ^ σ := by
  rw [CandidateCoefficients.ballTableExact, sphericalVelocity_eq_sum_thetaCoef]

/-- **The exact function of the table is continuous in `θ`**, for every stored odd field with
150 columns, every node and every component: it is a finite sum of sines and cosines
(`ballTableExact_eq_sum`). -/
theorem continuous_ballTableExact {M : ℕ} (B : CandidateCoefficients M 150) (σ u v : ℕ)
    (i : Fin 3) : Continuous (B.ballTableExact σ u v i) := by
  have h : B.ballTableExact σ u v i = fun θ ↦
      -(∑ j : Fin 150, B.thetaCoef (Real.arctan (32 * u / v / B.scale)) i j *
        oddThetaMode i j θ) / 2 ^ σ :=
    funext fun θ ↦ ballTableExact_eq_sum B σ u v i θ
  rw [h]
  have hsum : Continuous fun θ ↦ ∑ j : Fin 150,
      B.thetaCoef (Real.arctan (32 * u / v / B.scale)) i j * oddThetaMode i j θ :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_oddThetaMode i j)
  exact hsum.fun_neg.div_const _

end NavierStokes.Nonuniqueness.Exact.OddFields
