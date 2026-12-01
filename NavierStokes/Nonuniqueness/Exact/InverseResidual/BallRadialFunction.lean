/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallRadial
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallDerivs

/-!
# The radial function of the pairing of the fields `Q ψ̄_a + P_a`

## Motivation

The radial rule for the Gram matrix on the ball of the fields `P_a + Q ψ̄_a` of the certificate
of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs a function `f` of the radius,
smooth on the line, that equals `r² ∫₀^π ⟨P_a + Q ψ̄_a, P_b + Q ψ̄_b⟩(point r θ 0) sin θ dθ` on
`(0, 32)`. Which function, written so that it is smooth at `r = 0` too?

## The idea

A table field has the frame components `cos² β / sin β` times its tables at
`β = arctan (r / 22)`, which is singular at the origin; but `r cos² β / sin β = 22 cos β`. So
`r` times the frame component `k` of `P_a + Q ψ̄_a` at the meridian point `(r, θ)` is

`z^a_k(r, θ) = 22 cos β · T^a_k(β, θ) + r ∑_j E_kj(π r / 64, θ) f^a_j(r, θ)`,

a function that is smooth in `r` on the whole line (`T` the tables, `E` the entries of the
November `Q`, `f` the frame components of the eigenfunction). By Parseval in the frame,
`r²` times the pairing of two fields is `∑_k z^a_k z^b_k`, and the radial function is its
integral against `sin θ` over `[0, π]`. No integral is split, so no integrability is needed.

## Main results

* `FiniteRank.inner_frame_tableField_point` (all tables, all `r > 0`): the frame components of a
  table field of scale `22` on the meridian.
* `FiniteRank.mul_cos_sq_div_sin` (all `r > 0`): `r cos² β / sin β = 22 cos β`.
* `inverseYFrame a r θ k`, `mul_inner_frame_inverseYFun` (one example, `0 < r < 32`,
  `0 < θ < π`): `r` times the frame component of `inverseYFun a` is `inverseYFrame a r θ k`.
* `inverseRadialFun a b`, `sq_mul_integral_inversePairingFun_eq` (one example): the radial
  function and the identity on `(0, 32)`.

## Relations

Level 8's `inner_frame_tableField_eq`, `sq_mul_cos_sq_div_sin`, `arctan_div_mem`
(`Profile/FiniteRank/IntermediateBallDerivs.lean`: the first is the case of its tables),
`evenTableRadial` with `sq_mul_integral_evenTable_eq` (`IntermediateBallEnergy.lean`: the
diagonal for its data, split into three parts); `inner_frame_Q_evenPsiFun`
(`BallTarget.lean`), `abs_integral_ball_inversePairing_sub_le_of_radial` (`BallRadial.lean`).

## What stays open

That `inverseRadialFun a b` is smooth, and the bounds `B`, `D` of its derivatives, are not
here. Both follow from writing `z^a_k(r, θ)` as a finite sum of products of a function of `r`
and a function of `θ`: the table part is `∑_{m,l} 22 c_{k m l} cos β cos 2mβ · Θ_{k,l}(θ)`, the
other part is `Expansion.sum_smoothMatrix_mul_combinationFrame` (`Forcing/GramIntegral.lean`).
The separation and the smoothness are in `BallRadialSmooth.lean`, the bounds of the derivatives
as sums over the pairs of factors in `BallRadialTerms.lean` and `BallRadialBudget.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real Finset CAS.Numerics
open PDE.Analysis (TrigPoly2)
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball (compensationSlot)
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- **The frame components of a table field on the meridian.** For every table `p`, `r > 0` and
`0 < θ < π`, component `k` of `tableField 22 p` at `point r θ 0` is `cos² β / sin β` times the
table `p k` at `β = arctan (r / 22)` and `θ`. Level 8's `inner_frame_tableField_eq` is the case
of its tables. -/
theorem inner_frame_tableField_point {Dβ Dθ : ℕ} (p : Fin 3 → TrigPoly2 Dβ Dθ ℝ) (k : Fin 3)
    {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    ⟪frame θ 0 k, tableField 22 p (point r θ 0)⟫ =
      cos (arctan (r / 22)) ^ 2 / sin (arctan (r / 22)) * (p k).eval (arctan (r / 22)) θ := by
  have hβ := arctan_div_mem hr
  have hsn : sin (arctan (r / 22)) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).ne'
  have hcs : cos (arctan (r / 22)) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).ne'
  have h := inner_frame_compactifiedFrameField (s := 22)
    (T := fun k β θ ↦ (p k).eval β θ) (by norm_num) hβ hθ 0 k
  rw [tan_arctan, show (22 : ℝ) * (r / 22) = r by ring] at h
  change ⟪frame θ 0 k, compactifiedFrameField 22 (fun k β θ ↦ (p k).eval β θ)
    (point r θ 0)⟫ = _
  rw [← h]
  field_simp

/-- For `r > 0` and `β = arctan (r / 22)`: `r cos² β / sin β = 22 cos β`. -/
theorem mul_cos_sq_div_sin {r : ℝ} (hr : 0 < r) :
    r * (cos (arctan (r / 22)) ^ 2 / sin (arctan (r / 22))) = 22 * cos (arctan (r / 22)) := by
  have h := sq_mul_cos_sq_div_sin hr
  refine mul_left_cancel₀ hr.ne' ?_
  linear_combination h

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.FiniteRank (tableField inner_frame_tableField_point
  mul_cos_sq_div_sin)

/-- **`r` times the frame component of `P_a + Q ψ̄_a` on the meridian**, in a form that is
smooth in `r` on the whole line: `22 cos β · T^a_k(β, θ) + r ∑_j E_kj(π r / 64, θ) f^a_j(r, θ)`
with `β = arctan (r / 22)`, the tables `T^a = inverseTable a`, the entries `E` of the November
`Q` and the frame components `f^a` of the eigenfunction. -/
def inverseYFrame (a : Fin 18) (r θ : ℝ) (k : Fin 3) : ℝ :=
  22 * cos (arctan (r / 22)) * (inverseTable a k).eval (arctan (r / 22)) θ +
    r * ∑ j, compensation.normalizedEntry (compensationSlot k j) (π * r / (2 * 32)) θ *
      evenRows.frame evenCoeff a r θ j

/-- **The frame components of `P_a + Q ψ̄_a` on the meridian.** For `0 < r < 32` and
`0 < θ < π`, `r` times component `k` of `inverseYFun a` at `point r θ 0` is
`inverseYFrame a r θ k`. -/
theorem mul_inner_frame_inverseYFun {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 32) (a : Fin 18)
    (k : Fin 3) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    r * ⟪frame θ 0 k, inverseYFun a (point r θ 0)⟫ = inverseYFrame a r θ k := by
  have hP := inner_frame_tableField_point (inverseTable a) k hr.1 hθ
  have hQ := inner_frame_Q_evenPsiFun hr.1 hr.2.le a k hθ
  have hw := mul_cos_sq_div_sin hr.1
  rw [inverseYFun, inner_add_right, hP, hQ, inverseYFrame, mul_add, ← mul_assoc, hw]

/-- **The radial function of the pairing of two fields `P_c + Q ψ̄_c`**:
`∫₀^π ∑_k z^a_k(r, θ) z^b_k(r, θ) sin θ dθ` with `z^c = inverseYFrame c`. -/
def inverseRadialFun (a b : Fin 18) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, (∑ k, inverseYFrame a r θ k * inverseYFrame b r θ k) * sin θ

/-- **The radial function on `(0, 32)`**: `r²` times the angular integral of the pairing of the
smooth functions of the two fields on the sphere of radius `r`. -/
theorem sq_mul_integral_inversePairingFun_eq (a b : Fin 18) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 32) :
    r ^ 2 * ∫ θ in (0 : ℝ)..π, inversePairingFun a b (point r θ 0) * sin θ =
      inverseRadialFun a b r := by
  unfold inverseRadialFun
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ ?_
  have hsum : ∑ k, inverseYFrame a r θ k * inverseYFrame b r θ k =
      r ^ 2 * inversePairingFun a b (point r θ 0) := by
    rw [inversePairingFun, inner_eq_sum_frame θ 0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_inner_frame_inverseYFun hr a k hθ, ← mul_inner_frame_inverseYFun hr b k hθ]
    ring
  rw [hsum]
  ring

end NavierStokes.Nonuniqueness.Exact.November
