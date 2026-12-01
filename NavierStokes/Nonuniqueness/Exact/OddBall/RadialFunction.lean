/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossRadialBounds
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.TableFieldMeridian
public import Upstream.PDEAtlas.Analysis.Calculus.SeparatedIntegral
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.FrequencyBudget
import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallRadialFunction

/-!
# The radial function of the pairing of two fields "table plus modes"

## Motivation

The bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the integrals over the
ball of radius `32` of the pairings of fields `X = T + Q ψ`, where `T` is a field known through
tables at the scale `22` and `ψ` is a combination of Bessel fields of the ball: the 25 raw
residual columns (table and modes), the fields `Q ψ̄_i` (modes only) and fields without modes.
The rule of the ball takes the pairing `F = ⟨X_a, X_b⟩` through a function `f` of the radius
that is smooth on the line and equals `r² ∫₀^π F (point r θ 0) sin θ dθ` on `(0, 32)`, and asks
that `F` is invariant under the rotations about the axis and integrable on the ball. Which
function is `f`, and of which simpler functions is it the sum?

## The idea

At a meridian point, `r` times the frame component `i` of `X` is

`Y_i (r, θ) = 22 cos β · p_i (β, θ) + r ∑_j E_ij (π r / 64, θ) c_j (r, θ)`, `β = arctan (r / 22)`,

with the tables `p` of `T`, the entries `E` of `Q` and the frame components `c` of `ψ`. The
first term is `r` times a component of `T`: the component itself is `cos² β / sin β · p_i`,
which is of the size `22 / r` near the origin when the table does not vanish at `β = 0`, and
`r cos² β / sin β = 22 cos β`. So `Y` is smooth in `r` on the whole line although `T` need not
be bounded on the ball. By Parseval in the frame, `r² ⟨X_a, X_b⟩ = ∑_i Y^a_i Y^b_i`, and the
radial function is `∫₀^π ∑_i Y^a_i Y^b_i sin θ dθ`.

The product of the two sums has four parts. The pairing of the two table parts is an integral
of a table along `β = arctan (r / 22)`, because the product of two tables is a table. The
pairing of a table part with a mode part is a finite sum of products of a radial factor of
`Q ψ`, times `r`, and the integral of the table against a continuous function of `θ`. The
pairing of the two mode parts is the radial integrand of the Gram matrix of the fields `Q ψ`.
Every part is smooth on the line, and so is the radial function.

Both parts of a field may be absent: the zero field is known through the zero tables, and the
combination with the weights `0` is the zero field.

## Main results

The scope of all statements: every expansion `Q` on the ball of radius `32`, every finite
family of Bessel modes with two vectors of weights, all fields known through tables at the
scale `22` with tables of any degrees. Nothing is assumed about the size of the tables.

* `tableModeField`, `tableModeFrame`, `mul_inner_frame_tableModeField` (all `0 < r ≤ 32`,
  `0 < θ < π`): the field `T + Q ψ` and `r` times its frame components on the meridian.
* `tableModeRadialFun`, `sq_mul_integral_inner_tableModeField_eq` (all `0 < r < 32`): the radial
  function and the identity with the angular integral of the pairing.
* `isInvariantUnderAxisRotation_inner_tableModeField`, `integrableOn_inner_tableModeField`
  (the second for expansions with radial Dirichlet families): the pairing is invariant under
  the rotations about the axis and integrable on the ball.
* `tableModeRadialFun_eq` (all `r`): the radial function is `tableTablePairing` plus two
  `tableModePairing` plus the radial integrand `Expansion.gramRadialFunction` of `Q`.
* `tableTablePairing_eq_sum`, `tableModePairing_eq_sum` (all `r`): the first two parts through
  integrals of a table along `β = arctan (r / 22)`, the second with `tableMoment`.
* `contDiff_tableModeRadialFun`: the radial function is smooth on the line.
* `tableModeField_zero_right`, `tableModeField_oddPsi` (the second for one example, the
  November data): a field without modes, and the fields `T + Q ψ̄_a` of the retained odd
  eigenfunctions.

## Relations

Uses `IsTableField.mul_inner_frame_point`, `IsTableField.apply_axisRotation`
(`TableFieldMeridian.lean`, staged), `TrigPoly2.contDiff_integral_mul_eval_comp_mul`
(`SeparatedIntegral.lean`, staged), `Expansion.inner_frame_operator_sum_frame`,
`Expansion.memLp_two_operator_apply` (`Exact/Forcing/CrossTarget.lean`),
`Expansion.sum_smoothMatrix_mul_combinationFrame`, `Expansion.gramRadialFunction`,
`Expansion.contDiff_gramRadialFunction_combination` (`Exact/Forcing/GramIntegral.lean`),
`Forcing.isInvariantUnderAxisRotation_inner_of_off_axis`,
`Forcing.frameOperator_apply_axisRotation` (`Exact/InverseResidual/BallRadial.lean`), level 8's
`combinationFrame`, `combination_point_eq_frame`, `continuous_combination`,
`isEquivariantUnderAxisRotation_combination`, and PDEAtlas's `inner_eq_sum_frame`,
`TrigPoly2.eval_mul`. The models are `November.inverseRadialFun` with
`sq_mul_integral_inversePairingFun_eq` and `contDiff_inverseRadialFun` for the even sector and
one stored table (`Exact/InverseResidual/BallRadialFunction.lean`, `BallRadialSmooth.lean`), and
`Forcing.crossRadialFun` for the odd sector and a stored field (`Exact/Forcing/CrossRadial.lean`);
neither is derived from the statements here. `OddBall.blockField`
(`ExactCert/OddBall/ColumnNode.lean`) is `tableModeField` of the November `Q` with the weights
of a retained odd eigenfunction: `blockField_eq_tableModeField`
(`ExactCert/OddBall/BlockRadial.lean`) proves it with `tableModeField_oddPsi`. `RadialBound.lean`
bounds the derivatives of the radial function from frequency budgets of the tables. Two
examples at the end of this module prove
that `FiniteRank.inner_frame_tableField_point`
(`Exact/InverseResidual/BallRadialFunction.lean`) and `FiniteRank.tableField_axisRotation`
(`Exact/InverseResidual/BallRadial.lean`) are cases of `inner_frame_point_of_frame_eq` and
`apply_axisRotation_of_inner_frame` (`TableFieldMeridian.lean`); the first of these two files
is imported for its example only.

## What stays open

The bounds of the derivatives of orders `64` and `1` are in `RadialBound.lean`. The two fields
share one family of Bessel modes; two families would need the same statements with two index
types. The scale `22` and the radius `32` are those of the paper.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real
open PDE.Analysis PDE.Fluid.Stokes.Ball PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Ball (compensationSlot symmetricMatrixFromSix_apply
  BasisParameters combinationFrame combination_point_eq_frame
  isEquivariantUnderAxisRotation_combination continuous_combination oddMode oddRoot)
open NavierStokes.Nonuniqueness.Exact.Forcing (isInvariantUnderAxisRotation_inner_of_off_axis
  frameOperator_apply_axisRotation)
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.OddBall

variable {M L : ℕ} (Q : Expansion M L) {ι : Type*} [Fintype ι] {Dβ Dθ Eβ Eθ : ℕ}

/-! ### The field and its frame components -/

/-- **A field "table plus modes"**: `T + Q ψ`, with a field `T`, the operator of the expansion
`Q` on the ball of radius `32` and the combination `ψ = ∑_a w_a ψ_a` of the Bessel fields with
the kinds `k`, the degrees `l` and the roots `α`. With `T = 0` it is a field `Q ψ`, and with
`w = 0` it is `T`. -/
def tableModeField (T : ℝ^3 → ℝ^3) (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (y : ℝ^3) :
    ℝ^3 :=
  T y + Q.operator 32 y (∑ a, w a • besselBasis 32 (k a) (l a) (α a) y)

/-- **`r` times the frame component `i` of a field known through the tables `p`** at the scale
`22`: `22 cos β · p_i (β, θ)` with `β = arctan (r / 22)`. It is smooth in `r` on the line. -/
def tablePartFrame (p : Fin 3 → TrigPoly2 Dβ Dθ ℝ) (r θ : ℝ) (i : Fin 3) : ℝ :=
  22 * cos (arctan (r / 22)) * (p i).eval (arctan (r / 22)) θ

/-- **`r` times the frame component `i` of `Q ψ`** for the combination `ψ` with the weights
`w`: `r ∑_j E_ij (π r / 64, θ) c_j (r, θ)` with the entries `E` of `Q` and the frame components
`c = combinationFrame k l α w` of `ψ`. -/
def modePartFrame (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (r θ : ℝ) (i : Fin 3) : ℝ :=
  r * ∑ j, Q.normalizedEntry (compensationSlot i j) (π * r / (2 * 32)) θ *
    combinationFrame k l α w r θ j

/-- **`r` times the frame component `i` of a field "table plus modes"** on the meridian, in a
form that is smooth in `r` on the whole line: the sum of `tablePartFrame` and
`modePartFrame`. -/
def tableModeFrame (p : Fin 3 → TrigPoly2 Dβ Dθ ℝ) (k : ι → ModeKind) (l : ι → ℕ)
    (α w : ι → ℝ) (r θ : ℝ) (i : Fin 3) : ℝ :=
  tablePartFrame p r θ i + modePartFrame Q k l α w r θ i

/-- A field without modes: with the weights `0` the field "table plus modes" is `T`. -/
theorem tableModeField_zero_right (T : ℝ^3 → ℝ^3) (k : ι → ModeKind) (l : ι → ℕ)
    (α : ι → ℝ) : tableModeField Q T k l α 0 = T := by
  funext y
  simp [tableModeField]

/-- **The frame components of a field "table plus modes" on the meridian.** Let `T` be known
through the tables `p` at the scale `22` and let the modes be parameters of Bessel fields. For
`0 < r ≤ 32` and `0 < θ < π`, `r` times component `i` of `T + Q ψ` at `point r θ 0` is
`tableModeFrame Q p k l α w r θ i`. -/
theorem mul_inner_frame_tableModeField {e₀ eπ : Fin 3 → Bool} {T : ℝ^3 → ℝ^3}
    {p : Fin 3 → TrigPoly2 Dβ Dθ ℝ} (hT : IsTableField 22 e₀ eπ T p) {k : ι → ModeKind}
    {l : ι → ℕ} {α : ι → ℝ} (hP : ∀ a, BasisParameters (k a) (l a) (α a)) (w : ι → ℝ) {r : ℝ}
    (hr0 : 0 < r) (hr32 : r ≤ 32) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) (i : Fin 3) :
    r * ⟪frame θ 0 i, tableModeField Q T k l α w (point r θ 0)⟫ =
      tableModeFrame Q p k l α w r θ i := by
  have hT' := hT.mul_inner_frame_point (by norm_num) hr0 hθ 0 i
  have hQ : ⟪frame θ 0 i, Q.operator 32 (point r θ 0)
      (∑ a, w a • besselBasis 32 (k a) (l a) (α a) (point r θ 0))⟫ =
      ∑ j, Q.normalizedEntry (compensationSlot i j) (π * r / (2 * 32)) θ *
        combinationFrame k l α w r θ j := by
    rw [combination_point_eq_frame hP w hr0.ne' θ]
    exact Q.inner_frame_operator_sum_frame hr0 hr32 (combinationFrame k l α w r θ) i hθ
  unfold tableModeField tableModeFrame tablePartFrame modePartFrame
  rw [inner_add_right, mul_add, hT', hQ]

/-! ### The radial function -/

/-- **The radial function of the pairing of two fields "table plus modes"**:
`∫₀^π ∑_i Y^a_i (r, θ) Y^b_i (r, θ) sin θ dθ` with `Y^c = tableModeFrame` of the tables and the
weights of the field `c`. -/
def tableModeRadialFun (pa : Fin 3 → TrigPoly2 Dβ Dθ ℝ) (pb : Fin 3 → TrigPoly2 Eβ Eθ ℝ)
    (k : ι → ModeKind) (l : ι → ℕ) (α wa wb : ι → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π,
    (∑ i, tableModeFrame Q pa k l α wa r θ i * tableModeFrame Q pb k l α wb r θ i) * sin θ

/-- **The radial function on `(0, 32)`.** Let `T_a`, `T_b` be known through the tables `pa`,
`pb` at the scale `22` and let the modes be parameters of Bessel fields. For `0 < r < 32`,
`r²` times the integral over `[0, π]` of the pairing of the two fields `T_c + Q ψ_c` at
`point r θ 0` against `sin θ` is `tableModeRadialFun Q pa pb k l α wa wb r`. It is Parseval in
the spherical frame; no integral is split. -/
theorem sq_mul_integral_inner_tableModeField_eq {e₀ eπ : Fin 3 → Bool} {Ta Tb : ℝ^3 → ℝ^3}
    {pa : Fin 3 → TrigPoly2 Dβ Dθ ℝ} {pb : Fin 3 → TrigPoly2 Eβ Eθ ℝ}
    (hTa : IsTableField 22 e₀ eπ Ta pa) (hTb : IsTableField 22 e₀ eπ Tb pb) {k : ι → ModeKind}
    {l : ι → ℕ} {α : ι → ℝ} (hP : ∀ a, BasisParameters (k a) (l a) (α a)) (wa wb : ι → ℝ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 32) :
    r ^ 2 * ∫ θ in (0 : ℝ)..π, ⟪tableModeField Q Ta k l α wa (point r θ 0),
        tableModeField Q Tb k l α wb (point r θ 0)⟫ * sin θ =
      tableModeRadialFun Q pa pb k l α wa wb r := by
  unfold tableModeRadialFun
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ ?_
  have hsum : ∑ i, tableModeFrame Q pa k l α wa r θ i * tableModeFrame Q pb k l α wb r θ i =
      r ^ 2 * ⟪tableModeField Q Ta k l α wa (point r θ 0),
        tableModeField Q Tb k l α wb (point r θ 0)⟫ := by
    rw [inner_eq_sum_frame θ 0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_inner_frame_tableModeField Q hTa hP wa hr.1 hr.2.le hθ i,
      ← mul_inner_frame_tableModeField Q hTb hP wb hr.1 hr.2.le hθ i]
    ring
  rw [hsum]
  ring

/-! ### The invariance under the rotations and the integrability -/

/-- **Off the axis a field "table plus modes" commutes with the rotations about the axis**, for
a field `T` known through tables at the scale `22`: `T` commutes with them off the axis, the
combination of Bessel fields everywhere, and the operator of a matrix in the spherical frame
off the axis. -/
theorem tableModeField_axisRotation {e₀ eπ : Fin 3 → Bool} {T : ℝ^3 → ℝ^3}
    {p : Fin 3 → TrigPoly2 Dβ Dθ ℝ} (hT : IsTableField 22 e₀ eπ T p) (k : ι → ModeKind)
    (l : ι → ℕ) (α w : ι → ℝ) (φ : ℝ) {x : ℝ^3} (hx : x ∉ symmetryAxis) :
    tableModeField Q T k l α w (axisRotation φ x) =
      axisRotation φ (tableModeField Q T k l α w x) := by
  have hQ : Q.operator 32 (axisRotation φ x)
      (∑ a, w a • besselBasis 32 (k a) (l a) (α a) (axisRotation φ x)) =
      axisRotation φ (Q.operator 32 x (∑ a, w a • besselBasis 32 (k a) (l a) (α a) x)) :=
    frameOperator_apply_axisRotation (Q.matrix 32)
      (isEquivariantUnderAxisRotation_combination k l α w) φ hx
  unfold tableModeField
  rw [hT.apply_axisRotation (by norm_num) φ hx, hQ, ← coe_axialRotation, _root_.map_add]

/-- **The pairing of two fields "table plus modes" is invariant under the rotations about the
axis**, for fields `T_a`, `T_b` known through tables at the scale `22`. On the axis a rotation
fixes the point. -/
theorem isInvariantUnderAxisRotation_inner_tableModeField {e₀ eπ : Fin 3 → Bool}
    {Ta Tb : ℝ^3 → ℝ^3} {pa : Fin 3 → TrigPoly2 Dβ Dθ ℝ} {pb : Fin 3 → TrigPoly2 Eβ Eθ ℝ}
    (hTa : IsTableField 22 e₀ eπ Ta pa) (hTb : IsTableField 22 e₀ eπ Tb pb) (k : ι → ModeKind)
    (l : ι → ℕ) (α wa wb : ι → ℝ) :
    IsInvariantUnderAxisRotation fun y ↦
      ⟪tableModeField Q Ta k l α wa y, tableModeField Q Tb k l α wb y⟫ :=
  isInvariantUnderAxisRotation_inner_of_off_axis
    (fun φ _ hx ↦ tableModeField_axisRotation Q hTa k l α wa φ hx)
    (fun φ _ hx ↦ tableModeField_axisRotation Q hTb k l α wb φ hx)

/-- **A field "table plus modes" is square integrable on the ball of radius `32`**, for an
expansion with radial Dirichlet families and a field `T` known through tables: `T` is square
integrable on `ℝ³`, and `Q ψ` is bounded and measurable on the ball. The field need not be
bounded there. -/
theorem memLp_two_tableModeField (hD : Q.RadialDirichlet) {e₀ eπ : Fin 3 → Bool}
    {T : ℝ^3 → ℝ^3} {p : Fin 3 → TrigPoly2 Dβ Dθ ℝ} (hT : IsTableField 22 e₀ eπ T p)
    (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) :
    MemLp (tableModeField Q T k l α w) 2 (volume.restrict (ball (0 : ℝ^3) 32)) := by
  have h : MemLp (fun y ↦ T y +
      Q.operator 32 y (∑ a, w a • besselBasis 32 (k a) (l a) (α a) y)) 2
      (volume.restrict (ball (0 : ℝ^3) 32)) :=
    (hT.memLp.restrict _).add
      (Q.memLp_two_operator_apply hD (R₀ := 32) (by norm_num) (continuous_combination k l α w)
        32)
  exact h

/-- **The pairing of two fields "table plus modes" is integrable on the ball of radius `32`**,
for an expansion with radial Dirichlet families and fields `T_a`, `T_b` known through
tables. -/
theorem integrableOn_inner_tableModeField (hD : Q.RadialDirichlet) {e₀ eπ : Fin 3 → Bool}
    {Ta Tb : ℝ^3 → ℝ^3} {pa : Fin 3 → TrigPoly2 Dβ Dθ ℝ} {pb : Fin 3 → TrigPoly2 Eβ Eθ ℝ}
    (hTa : IsTableField 22 e₀ eπ Ta pa) (hTb : IsTableField 22 e₀ eπ Tb pb) (k : ι → ModeKind)
    (l : ι → ℕ) (α wa wb : ι → ℝ) :
    IntegrableOn (fun y ↦ ⟪tableModeField Q Ta k l α wa y, tableModeField Q Tb k l α wb y⟫)
      (ball (0 : ℝ^3) 32) :=
  integrable_inner_of_memLp_two (memLp_two_tableModeField Q hD hTa k l α wa)
    (memLp_two_tableModeField Q hD hTb k l α wb)

/-! ### The mode part as a separated sum -/

/-- **The mode part of a frame component as a finite sum of radial factors times angular
factors**, for all `r` and `θ`: the terms of row `i` of `Q` applied to the combination, with
the radial factors `r · gramRadialTerm` and the angular factors `gramAngularTerm`. -/
theorem modePartFrame_eq_sum (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (r θ : ℝ)
    (i : Fin 3) :
    modePartFrame Q k l α w r θ i = ∑ t : Fin M × Fin 3 × ι × Fin L,
      r * Q.gramRadialTerm k l α w i t r * Q.gramAngularTerm k l i t θ := by
  have hQ : ∑ j, Q.normalizedEntry (compensationSlot i j) (π * r / (2 * 32)) θ *
        combinationFrame k l α w r θ j =
      ∑ t : Fin M × Fin 3 × ι × Fin L,
        Q.gramRadialTerm k l α w i t r * Q.gramAngularTerm k l i t θ := by
    have h := Q.sum_smoothMatrix_mul_combinationFrame k l α w i r θ
    simp only [Expansion.smoothMatrix, symmetricMatrixFromSix_apply] at h
    exact h
  unfold modePartFrame
  rw [hQ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ (mul_assoc _ _ _).symm

/-- The table part of a frame component is continuous in `θ`. -/
theorem continuous_tablePartFrame (p : Fin 3 → TrigPoly2 Dβ Dθ ℝ) (r : ℝ) (i : Fin 3) :
    Continuous fun θ ↦ tablePartFrame p r θ i :=
  continuous_const.mul ((p i).continuous_eval_θ (arctan (r / 22)))

/-- The mode part of a frame component is continuous in `θ`. -/
theorem continuous_modePartFrame (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (r : ℝ)
    (i : Fin 3) : Continuous fun θ ↦ modePartFrame Q k l α w r θ i := by
  have h : (fun θ ↦ modePartFrame Q k l α w r θ i) = fun θ ↦
      ∑ t : Fin M × Fin 3 × ι × Fin L,
        r * Q.gramRadialTerm k l α w i t r * Q.gramAngularTerm k l i t θ :=
    funext fun θ ↦ modePartFrame_eq_sum Q k l α w r θ i
  rw [h]
  exact continuous_finsetSum _ fun t _ ↦ (Q.continuous_gramAngularTerm k l i t).const_mul _

/-! ### The four parts of the radial function -/

/-- **The integral against `sin θ` of the pairing of two sums of two terms**, for functions of
`θ` with three components that are continuous in `θ`: the integral over `[0, π]` of
`∑_i (g^a_i + h^a_i) (g^b_i + h^b_i) sin θ` is the sum of the four integrals of
`∑_i g^a_i g^b_i`, `∑_i g^a_i h^b_i`, `∑_i g^b_i h^a_i` and `∑_i h^a_i h^b_i` against
`sin θ`. -/
theorem integral_sum_add_mul_add_mul_sin {ga gb ha hb : ℝ → Fin 3 → ℝ}
    (hga : ∀ i, Continuous fun θ ↦ ga θ i) (hgb : ∀ i, Continuous fun θ ↦ gb θ i)
    (hha : ∀ i, Continuous fun θ ↦ ha θ i) (hhb : ∀ i, Continuous fun θ ↦ hb θ i) :
    ∫ θ in (0 : ℝ)..π, (∑ i, (ga θ i + ha θ i) * (gb θ i + hb θ i)) * sin θ =
      (∫ θ in (0 : ℝ)..π, (∑ i, ga θ i * gb θ i) * sin θ) +
        (∫ θ in (0 : ℝ)..π, (∑ i, ga θ i * hb θ i) * sin θ) +
        (∫ θ in (0 : ℝ)..π, (∑ i, gb θ i * ha θ i) * sin θ) +
        ∫ θ in (0 : ℝ)..π, (∑ i, ha θ i * hb θ i) * sin θ := by
  have hc : ∀ {f g : ℝ → Fin 3 → ℝ}, (∀ i, Continuous fun θ ↦ f θ i) →
      (∀ i, Continuous fun θ ↦ g θ i) →
      IntervalIntegrable (fun θ ↦ (∑ i, f θ i * g θ i) * sin θ) volume 0 π := fun hf hg ↦
    ((continuous_finsetSum _ fun i _ ↦ (hf i).mul (hg i)).mul continuous_sin).intervalIntegrable
      _ _
  have hpt : ∀ θ : ℝ, (∑ i, (ga θ i + ha θ i) * (gb θ i + hb θ i)) * sin θ =
      (∑ i, ga θ i * gb θ i) * sin θ + (∑ i, ga θ i * hb θ i) * sin θ +
        (∑ i, gb θ i * ha θ i) * sin θ + (∑ i, ha θ i * hb θ i) * sin θ := fun θ ↦ by
    have h : ∀ i, (ga θ i + ha θ i) * (gb θ i + hb θ i) =
        ga θ i * gb θ i + ga θ i * hb θ i + gb θ i * ha θ i + ha θ i * hb θ i :=
      fun i ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    ring
  have i1 := hc hga hgb
  have i2 := hc hga hhb
  have i3 := hc hgb hha
  have i4 := hc hha hhb
  have i12 : IntervalIntegrable (fun θ ↦ (∑ i, ga θ i * gb θ i) * sin θ +
      (∑ i, ga θ i * hb θ i) * sin θ) volume 0 π := i1.add i2
  have i123 : IntervalIntegrable (fun θ ↦ (∑ i, ga θ i * gb θ i) * sin θ +
      (∑ i, ga θ i * hb θ i) * sin θ + (∑ i, gb θ i * ha θ i) * sin θ) volume 0 π :=
    i12.add i3
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ, intervalIntegral.integral_add i123 i4,
    intervalIntegral.integral_add i12 i3, intervalIntegral.integral_add i1 i2]

/-- **The pairing of the table parts of two fields** against `sin θ` at the radius `r`:
`∫₀^π ∑_i (22 cos β)² pa_i (β, θ) pb_i (β, θ) sin θ dθ` with `β = arctan (r / 22)`. -/
def tableTablePairing (pa : Fin 3 → TrigPoly2 Dβ Dθ ℝ) (pb : Fin 3 → TrigPoly2 Eβ Eθ ℝ)
    (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, (∑ i, tablePartFrame pa r θ i * tablePartFrame pb r θ i) * sin θ

/-- **The pairing of the table part of a field with the mode part of a field** against `sin θ`
at the radius `r`. -/
def tableModePairing (p : Fin 3 → TrigPoly2 Dβ Dθ ℝ) (k : ι → ModeKind) (l : ι → ℕ)
    (α w : ι → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, (∑ i, tablePartFrame p r θ i * modePartFrame Q k l α w r θ i) * sin θ

/-- **The integral of a table along `β = arctan (r / 22)` against a weight**:
`∫₀^π 22 cos β · P (β, θ) χ (θ) dθ` at the radius `r`. -/
def tableMoment (P : TrigPoly2 Dβ Dθ ℝ) (χ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, 22 * cos (arctan (r / 22)) * P.eval (arctan (r / 22)) θ * χ θ

/-- **The pairing of the mode parts of two fields is the radial integrand of the Gram matrix of
the fields `Q ψ`**, for all `r`: `r²` times the angular pairing of the rows of `Q` applied to
the frame components of the two combinations. -/
theorem integral_modePartFrame_mul_eq (k : ι → ModeKind) (l : ι → ℕ) (α wa wb : ι → ℝ)
    (r : ℝ) :
    ∫ θ in (0 : ℝ)..π,
        (∑ i, modePartFrame Q k l α wa r θ i * modePartFrame Q k l α wb r θ i) * sin θ =
      Q.gramRadialFunction 32 (combinationFrame k l α wa) (combinationFrame k l α wb) r := by
  have hpt : ∀ θ : ℝ,
      (∑ i, modePartFrame Q k l α wa r θ i * modePartFrame Q k l α wb r θ i) * sin θ =
        r ^ 2 * ((∑ i, (∑ j, Q.smoothMatrix 32 r θ i j * combinationFrame k l α wa r θ j) *
          (∑ j, Q.smoothMatrix 32 r θ i j * combinationFrame k l α wb r θ j)) * sin θ) :=
    fun θ ↦ by
      simp only [modePartFrame, Expansion.smoothMatrix, symmetricMatrixFromSix_apply]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Expansion.gramRadialFunction, Expansion.gramAngularPairing,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦ hpt θ

/-- **The four parts of the radial function.** For all `r`, the radial function of the pairing
of two fields "table plus modes" is the pairing of the two table parts, plus the pairing of
the table part of each field with the mode part of the other, plus the radial integrand of the
Gram matrix of the two fields `Q ψ`. -/
theorem tableModeRadialFun_eq (pa : Fin 3 → TrigPoly2 Dβ Dθ ℝ)
    (pb : Fin 3 → TrigPoly2 Eβ Eθ ℝ) (k : ι → ModeKind) (l : ι → ℕ) (α wa wb : ι → ℝ)
    (r : ℝ) :
    tableModeRadialFun Q pa pb k l α wa wb r =
      tableTablePairing pa pb r + tableModePairing Q pa k l α wb r +
        tableModePairing Q pb k l α wa r +
        Q.gramRadialFunction 32 (combinationFrame k l α wa) (combinationFrame k l α wb) r := by
  have h := integral_sum_add_mul_add_mul_sin
    (ga := fun θ i ↦ tablePartFrame pa r θ i) (gb := fun θ i ↦ tablePartFrame pb r θ i)
    (ha := fun θ i ↦ modePartFrame Q k l α wa r θ i)
    (hb := fun θ i ↦ modePartFrame Q k l α wb r θ i)
    (continuous_tablePartFrame pa r) (continuous_tablePartFrame pb r)
    (continuous_modePartFrame Q k l α wa r) (continuous_modePartFrame Q k l α wb r)
  rw [integral_modePartFrame_mul_eq Q k l α wa wb r] at h
  exact h

/-! ### The parts through integrals of a table -/

/-- **The pairing of two table parts as integrals of the product tables**, for all `r`: the
sum over the three components of
`∫₀^π 22² cos² β · (pa_i pb_i) (β, θ) sin θ dθ`, `β = arctan (r / 22)`, with the product table
`TrigPoly2.mul`. -/
theorem tableTablePairing_eq_sum (pa : Fin 3 → TrigPoly2 Dβ Dθ ℝ)
    (pb : Fin 3 → TrigPoly2 Eβ Eθ ℝ) (r : ℝ) :
    tableTablePairing pa pb r = ∑ i, ∫ θ in (0 : ℝ)..π,
      22 ^ 2 * cos (arctan (r / 22)) ^ 2 * ((pa i).mul (pb i)).eval (arctan (r / 22)) θ *
        sin θ := by
  have hpt : ∀ θ : ℝ, (∑ i, tablePartFrame pa r θ i * tablePartFrame pb r θ i) * sin θ =
      ∑ i, 22 ^ 2 * cos (arctan (r / 22)) ^ 2 *
        ((pa i).mul (pb i)).eval (arctan (r / 22)) θ * sin θ := fun θ ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TrigPoly2.eval_mul]
    unfold tablePartFrame
    ring
  have hc : ∀ i : Fin 3, Continuous fun θ ↦ 22 ^ 2 * cos (arctan (r / 22)) ^ 2 *
      ((pa i).mul (pb i)).eval (arctan (r / 22)) θ * sin θ := fun i ↦
    (continuous_const.mul (((pa i).mul (pb i)).continuous_eval_θ (arctan (r / 22)))).mul
      continuous_sin
  unfold tableTablePairing
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
    intervalIntegral.integral_finsetSum fun i _ ↦ (hc i).intervalIntegrable _ _]

/-- The factor `22² cos² β` of the pairing of two table parts, `β = arctan (r / 22)`, is smooth
in `r`. -/
theorem contDiff_sq_mul_cos_sq_arctan :
    ContDiff ℝ ∞ fun r : ℝ ↦ 22 ^ 2 * cos (arctan (r / 22)) ^ 2 :=
  contDiff_const.mul ((Real.contDiff_cos.comp (contDiff_arctan_div 22)).pow 2)

/-- The factor `22 cos β` of the table part of a frame component, `β = arctan (r / 22)`, is
smooth in `r`. -/
theorem contDiff_mul_cos_arctan : ContDiff ℝ ∞ fun r : ℝ ↦ 22 * cos (arctan (r / 22)) :=
  contDiff_const.mul (Real.contDiff_cos.comp (contDiff_arctan_div 22))

/-- **The pairing of two table parts is smooth in `r`** on the whole line. -/
theorem contDiff_tableTablePairing (pa : Fin 3 → TrigPoly2 Dβ Dθ ℝ)
    (pb : Fin 3 → TrigPoly2 Eβ Eθ ℝ) : ContDiff ℝ ∞ (tableTablePairing pa pb) := by
  rw [show tableTablePairing pa pb = _ from funext (tableTablePairing_eq_sum pa pb)]
  exact ContDiff.sum fun i _ ↦
    ((pa i).mul (pb i)).contDiff_integral_mul_eval_comp_mul contDiff_sq_mul_cos_sq_arctan
      (contDiff_arctan_div 22) continuous_sin 0 π

/-- **The integral of a table along `β = arctan (r / 22)` against a continuous weight is smooth
in `r`** on the whole line. -/
theorem contDiff_tableMoment (P : TrigPoly2 Dβ Dθ ℝ) {χ : ℝ → ℝ} (hχ : Continuous χ) :
    ContDiff ℝ ∞ (tableMoment P χ) := by
  have h : ContDiff ℝ ∞ fun r ↦ ∫ θ in (0 : ℝ)..π,
      22 * cos (arctan (r / 22)) * P.eval (arctan (r / 22)) θ * χ θ :=
    P.contDiff_integral_mul_eval_comp_mul contDiff_mul_cos_arctan (contDiff_arctan_div 22) hχ
      0 π
  exact h

/-- **The pairing of a table part with a mode part through integrals of the table**, for all
`r`: the sum over the components `i` and the terms `t` of row `i` of `Q` applied to the
combination of `r` times the radial factor of the term, times the integral of the table `p i`
along `β = arctan (r / 22)` against the angular factor of the term times `sin θ`. -/
theorem tableModePairing_eq_sum (p : Fin 3 → TrigPoly2 Dβ Dθ ℝ) (k : ι → ModeKind)
    (l : ι → ℕ) (α w : ι → ℝ) (r : ℝ) :
    tableModePairing Q p k l α w r = ∑ i, ∑ t : Fin M × Fin 3 × ι × Fin L,
      r * Q.gramRadialTerm k l α w i t r *
        tableMoment (p i) (fun θ ↦ Q.gramAngularTerm k l i t θ * sin θ) r := by
  have hpt : ∀ θ : ℝ, (∑ i, tablePartFrame p r θ i * modePartFrame Q k l α w r θ i) * sin θ =
      ∑ i, ∑ t : Fin M × Fin 3 × ι × Fin L, r * Q.gramRadialTerm k l α w i t r *
        (22 * cos (arctan (r / 22)) * (p i).eval (arctan (r / 22)) θ *
          (Q.gramAngularTerm k l i t θ * sin θ)) := fun θ ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [modePartFrame_eq_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    unfold tablePartFrame
    ring
  have hc : ∀ (i : Fin 3) (t : Fin M × Fin 3 × ι × Fin L), Continuous fun θ ↦
      r * Q.gramRadialTerm k l α w i t r *
        (22 * cos (arctan (r / 22)) * (p i).eval (arctan (r / 22)) θ *
          (Q.gramAngularTerm k l i t θ * sin θ)) := fun i t ↦
    continuous_const.mul ((continuous_const.mul ((p i).continuous_eval_θ (arctan (r / 22)))).mul
      ((Q.continuous_gramAngularTerm k l i t).mul continuous_sin))
  unfold tableModePairing
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
    intervalIntegral.integral_finsetSum fun i _ ↦
      (continuous_finsetSum Finset.univ fun t _ ↦ hc i t).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun t _ ↦ (hc i t).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun t _ ↦ intervalIntegral.integral_const_mul _ _

/-- **The pairing of a table part with a mode part is smooth in `r`** on the whole line. -/
theorem contDiff_tableModePairing (p : Fin 3 → TrigPoly2 Dβ Dθ ℝ) (k : ι → ModeKind)
    (l : ι → ℕ) (α w : ι → ℝ) : ContDiff ℝ ∞ (tableModePairing Q p k l α w) := by
  rw [show tableModePairing Q p k l α w = _ from
    funext (tableModePairing_eq_sum Q p k l α w)]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun t _ ↦
    (contDiff_id.mul (Q.contDiff_gramRadialTerm k l α w i t)).mul
      (contDiff_tableMoment (p i) ((Q.continuous_gramAngularTerm k l i t).mul continuous_sin))

/-- **The radial function of the pairing of two fields "table plus modes" is smooth** on the
whole line, for all tables and all weights. -/
theorem contDiff_tableModeRadialFun (pa : Fin 3 → TrigPoly2 Dβ Dθ ℝ)
    (pb : Fin 3 → TrigPoly2 Eβ Eθ ℝ) (k : ι → ModeKind) (l : ι → ℕ) (α wa wb : ι → ℝ) :
    ContDiff ℝ ∞ (tableModeRadialFun Q pa pb k l α wa wb) := by
  rw [show tableModeRadialFun Q pa pb k l α wa wb = _ from
    funext (tableModeRadialFun_eq Q pa pb k l α wa wb)]
  exact (((contDiff_tableTablePairing pa pb).add (contDiff_tableModePairing Q pa k l α wb)).add
    (contDiff_tableModePairing Q pb k l α wa)).add
      (Q.contDiff_gramRadialFunction_combination k l α wa k l α wb)

end NavierStokes.Nonuniqueness.Exact.OddBall

/-! ### The November data -/

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open NavierStokes.Nonuniqueness.Exact.November (compensation Q oddCoeff oddPsiFun oddPsiFun_eq)

/-- **The fields `T + Q ψ̄_a` of the November data are fields "table plus modes"**, for every
field `T` and every retained odd eigenfunction: with the November expansion, level 8's tables
`oddMode`, `oddRoot` of the odd Bessel modes and the weights `oddCoeff · a`, `tableModeField`
is `T y + Q y (oddPsiFun a y)`. With `T = 0` it is the field `Q ψ̄_a`. -/
theorem tableModeField_oddPsi (T : ℝ^3 → ℝ^3) (a : Fin 25) (y : ℝ^3) :
    tableModeField compensation T (fun m : Fin 1260 ↦ (oddMode m).kind)
        (fun m : Fin 1260 ↦ (oddMode m).degree) oddRoot (fun m ↦ oddCoeff m a) y =
      T y + Q y (oddPsiFun a y) := by
  rw [oddPsiFun_eq]
  rfl

/-! ### The level's statements about the field of a table are cases -/

/-- `FiniteRank.inner_frame_tableField_point` is the case of `inner_frame_point_of_frame_eq`
for the field `tableField 22 p` of a table `p` at the azimuth `0`: its frame equation is
PDEAtlas's `inner_frame_compactifiedFrameField`. -/
example : type_of% @NavierStokes.Nonuniqueness.FiniteRank.inner_frame_tableField_point := by
  intro Dβ Dθ p k r hr θ hθ
  exact inner_frame_point_of_frame_eq (κ := 22)
    (F := NavierStokes.Nonuniqueness.FiniteRank.tableField 22 p)
    (T := fun k β θ ↦ (p k).eval β θ) (by norm_num)
    (fun _ hβ _ hθ' φ k ↦ inner_frame_compactifiedFrameField (by norm_num) hβ hθ' φ k) hr hθ 0 k

/-- `FiniteRank.tableField_axisRotation` is the case of `apply_axisRotation_of_inner_frame` for
the field `tableField s p` of a table `p` at every scale `s`: the field is an
`axisymmetricField`, whose frame components at a point off the axis do not depend on the
azimuth (`axisymmetricField_point`, `inner_frame_frameVector`). -/
example : type_of% @NavierStokes.Nonuniqueness.FiniteRank.tableField_axisRotation := by
  intro Dβ Dθ s p φ x hx
  exact apply_axisRotation_of_inner_frame
    (F := NavierStokes.Nonuniqueness.FiniteRank.tableField s p)
    (fun r θ hr hθ ψ k ↦ (congrArg (fun v : ℝ^3 ↦ ⟪frame θ ψ k, v⟫)
      (axisymmetricField_point _ hr hθ ψ)).trans (inner_frame_frameVector θ ψ _ k)) φ hx

end NavierStokes.Nonuniqueness.Exact.OddBall
