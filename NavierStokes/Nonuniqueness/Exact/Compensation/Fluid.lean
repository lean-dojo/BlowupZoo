/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.NovemberSetting
public import NavierStokes.Nonuniqueness.Exact.Compensation.Bands
public import NavierStokes.Nonuniqueness.Profile.GradientSymmetry
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.FramePairing
import FloatLib.Tactic.Interval

/-!
# The inequality (4.71) on the meridian quarter plane

## Motivation

Hou, Wang and Yang state `(∇Ū + ∇ᵀŪ)/2 + η₁ I + Q ⪰ 0` at every point ((4.71), which is (6.1),
arXiv:2509.25116v3, pp. 42 and 60). The profile is given by tables in the compactified radius
`β` and the polar angle `θ`, and `Q` by an expansion in the radius and `θ`. Which inequality
between these tables, on which set of `(r, θ)`, is the printed statement?

## The idea

At a point `x ≠ 0` the coordinates `w = (⟪eₖ, v⟫)` of a vector `v` in the spherical frame are
orthonormal coordinates. The pairing `⟪(DU + Q) v, v⟫` is the quadratic form at `w` of the
frame matrix of `DU`, which is the table `gradientTrig` of the candidate at
`β = arctan(|x| / s)` and the polar angle, plus the matrix of the expansion at `(|x|, θ)`. The
reflection at the equator conjugates both matrices by the signs `(1, -1, 1)`. So the bound for
`θ ∈ [0, π/2]` gives the bound for `θ ∈ [π/2, π]` at the coordinates with these signs. For the
November data the matrix of `Q` vanishes for `r ≥ 32`, so the statement splits into the ball,
where the matrix is `G + Q`, and its complement, where it is `G` alone.

## Main results

* `Expansion.EquatorSigns.matrix_pi_sub` (all expansions with equator signs, all radii): the
  matrix of the field at `π - θ` is the matrix at `θ` conjugated by the signs.
* `Expansion.neg_le_inner_fderiv_add_operator_of_quarter` (all candidates with a positive
  scale, all expansions whose matrix the reflection at the equator conjugates by the signs of
  the gradient tables, all `η`): the bound `-η |w|² ≤ wᵀ (G + S) w` for `r > 0` and
  `θ ∈ [0, π/2]` gives `-η |v|² ≤ ⟪(DU + Q) v, v⟫` at every `x ≠ 0`.
* `Expansion.ofMarch_matrix`, `Expansion.equatorSigns_ofMarch`,
  `Expansion.neg_le_inner_fderiv_add_cartesianOperator_of_quarter` (all candidates with a
  positive scale, all of level 8's `CompensationCoefficients`): the same reduction for level 8's
  operator `cartesianOperator` and matrix `sphericalMatrix`.
* `November.compensation_equatorSigns` (one example, the November `Q`): the reflection at the
  equator conjugates its matrix by `(1, -1, 1)`.
* `November.strain_compensation_of_quarter`, `November.strain_compensation_of_regions`,
  `November.strain_compensation_of_beta` (one example, the November data): (4.71) from the bound on
  the quarter plane; from the two bounds for `r ≤ 32`, with the expansion of `Q` in `t = π r / 64`,
  and for `r ≥ 32`, with the gradient tables alone; and from the same two bounds in the compactified
  radius `β`, `r = 22 tan β`.

## Relations

`PDE.CoordinateSystems.Spherical.inner_apply_self_eq_sum_frame`,
`inner_frame_matrixInFrame_frame` (staged in `Upstream/`);
`CandidateCoefficients.frame_fderiv_cartesianVelocity`, `gradientTrig_eval_pi_sub` (level 8).
Level 8's `frozen_fluid_compensation_of_quarter` (`Profile/FluidCompensationFrame.lean`) is the
reduction for its own candidate and its own compensation coefficients. Its statement is
`Expansion.neg_le_inner_fderiv_add_cartesianOperator_of_quarter` for that candidate, whose
scale is `22`, and those coefficients; this module proves that statement from the general one
through `Expansion.ofMarch`. Level 8 is not edited, so its own proof stays. The statement
`StrainCompensation` is that of `Ball/NovemberSetting.lean`.

## What stays open

The two bounds of `November.strain_compensation_of_beta` are hypotheses here. The bound outside the
ball is proved from a certificate in `ExactCert/Strain/Final.lean`
(`November.strain_compensation_outer`), by the estimate of Section 7.4 for the six tables of the
symmetric part
(`le_sum_symmetricSixWeight_of_grid`, `Compensation/SymmetricTables.lean`), so (4.71) follows
from the bound inside the ball alone (`November.strain_compensation_of_inner`), and with the
certificate of (4.70) from the bound for `β ≤ 869 π / 2820`
(`November.strain_compensation_of_inner_rows`, `Compensation/FluidRows.lean`). That bound is
`November.Strain.inner_lower` (`ExactCert/Strain/InnerFinal.lean`); the chain rule for `Q` along
`r = 22 tan β` is `Expansion.matrixCellBound_comp_tan`. So `November.strain_compensation` is
`StrainCompensation` without hypotheses.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact

open NavierStokes.SpectralProfile PDE.CoordinateSystems PDE.CoordinateSystems.Spherical Set
open scoped RealInnerProductSpace

namespace Expansion

variable {M L M' L' : ℕ} (E : Expansion M L)

/-- The reflection at the equator conjugates the matrix of the field by the signs, at every
radius: for `ρ ≤ R₀` this is `EquatorSigns`, and for `ρ > R₀` both matrices vanish. -/
theorem EquatorSigns.matrix_pi_sub {E : Expansion M L} {d : Fin 3 → ℝ} (hd : E.EquatorSigns d)
    (R₀ ρ θ : ℝ) (i j : Fin 3) :
    E.matrix R₀ ρ (Real.pi - θ) i j = d i * d j * E.matrix R₀ ρ θ i j := by
  rcases le_or_gt ρ R₀ with h | h
  · rw [E.matrix_eq_normalizedMatrix h, E.matrix_eq_normalizedMatrix h]
    exact hd.2 _ θ i j
  · simp only [matrix, entry, not_le.mpr h, ↓reduceIte]
    fin_cases i <;> fin_cases j <;> simp [symmetricMatrixFromSix]

/-- **The lower bound of `DU + Q` from the meridian quarter plane.** Let `B` be a candidate
with a positive scale `s`, with the frame matrix `G(β, θ)` of its velocity derivative
(`gradientTrig`), and let the reflection at the equator conjugate the matrix `S(r, θ)` of the
expansion `E` by the signs `(1, -1, 1)`. If `-η |w|² ≤ wᵀ (G(arctan(r / s), θ) + S(r, θ)) w`
for every `r > 0`, every `θ ∈ [0, π/2]` and every `w`, then
`-η |v|² ≤ ⟪DU(x) v + Q(x) v, v⟫` at every point `x ≠ 0`, for the velocity `U` of `B` and the
operator field `Q` of `E`. For `θ > π/2` the bound at `π - θ` is applied to the coordinates
with the signs. -/
theorem neg_le_inner_fderiv_add_operator_of_quarter (B : CandidateCoefficients M' L')
    (hs : 0 < B.scale) (hd : E.EquatorSigns CandidateCoefficients.equatorialSign) {R₀ η : ℝ}
    (h : ∀ r : ℝ, 0 < r → ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ w : Fin 3 → ℝ,
      -η * ∑ i, w i ^ 2 ≤ ∑ i, ∑ j, w i * w j *
        ((B.gradientTrig i j).eval (Real.arctan (r / B.scale)) θ + E.matrix R₀ r θ i j))
    {x : ℝ^3} (hx : x ≠ 0) (v : ℝ^3) :
    -η * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ B.cartesianVelocity x v + E.operator R₀ x v, v⟫ := by
  set θ := polarAngle x
  set φ := azimuthalAngle x
  set w : Fin 3 → ℝ := fun k ↦ ⟪frame θ φ k, v⟫
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hv : ‖v‖ ^ 2 = ∑ i, w i ^ 2 := by
    conv_lhs => rw [← frameVector_inner_frame θ φ v]
    exact norm_sq_frameVector θ φ w
  have hG (i j : Fin 3) :
      ⟪frame θ φ i, (fderiv ℝ B.cartesianVelocity x + E.operator R₀ x) (frame θ φ j)⟫ =
      (B.gradientTrig i j).eval (Real.arctan (‖x‖ / B.scale)) θ + E.matrix R₀ ‖x‖ θ i j := by
    rw [_root_.add_apply, inner_add_right, B.frame_fderiv_cartesianVelocity hs hx, operator,
      inner_frame_matrixInFrame_frame]
  rw [← _root_.add_apply, inner_apply_self_eq_sum_frame θ φ, hv]
  simp only [hG]
  rcases le_or_gt θ (Real.pi / 2) with hθ | hθ
  · exact h ‖x‖ hr θ ⟨Real.arccos_nonneg _, hθ⟩ w
  · have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
    calc -η * ∑ i, w i ^ 2
        = -η * ∑ i, (CandidateCoefficients.equatorialSign i * w i) ^ 2 := by
          simp only [mul_pow, hd.1, one_mul]
      _ ≤ _ := h ‖x‖ hr (Real.pi - θ) ⟨by linarith, by linarith⟩
          fun i ↦ CandidateCoefficients.equatorialSign i * w i
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hG' := B.gradientTrig_eval_pi_sub i j (Real.arctan (‖x‖ / B.scale)) (Real.pi - θ)
        have hS' := hd.matrix_pi_sub R₀ ‖x‖ (Real.pi - θ) i j
        rw [sub_sub_cancel] at hG' hS'
        rw [hG', hS']
        ring

/-! ### Level 8's compensation coefficients are a case -/

/-- The matrix of the March expansion on the ball of radius `32` is level 8's
`sphericalMatrix`. -/
theorem ofMarch_matrix (C : CompensationCoefficients M L) (ρ θ : ℝ) :
    (ofMarch C).matrix 32 ρ θ = C.sphericalMatrix ρ θ := by
  have hentry (slot : Fin 6) : (ofMarch C).entry 32 slot ρ θ = C.sphericalEntry slot ρ θ := by
    rw [entry, CompensationCoefficients.sphericalEntry, ofMarch_normalizedEntry,
      show Real.pi * ρ / (2 * 32) = Real.pi * ρ / 64 by ring]
  simp only [matrix, hentry, CompensationCoefficients.sphericalMatrix]

/-- The reflection at the equator conjugates the matrix of a March expansion by
`diag(1, -1, 1)`. -/
theorem equatorSigns_ofMarch (C : CompensationCoefficients M L) :
    (ofMarch C).EquatorSigns CandidateCoefficients.equatorialSign := by
  have h : (ofMarch C).EquatorSigns ![1, -1, 1] := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun t θ i j ↦ ?_⟩
    simp only [Expansion.normalizedMatrix, symmetricMatrixFromSix,
      Expansion.normalizedEntry_pi_sub]
    fin_cases i <;> fin_cases j <;> simp [ofMarch, TrigFamily.signEnd]
  have e : (![1, -1, 1] : Fin 3 → ℝ) = CandidateCoefficients.equatorialSign := by
    funext i
    fin_cases i <;> simp [CandidateCoefficients.equatorialSign]
  exact e ▸ h

/-- **The reduction for level 8's compensation coefficients**: the statement of
`neg_le_inner_fderiv_add_operator_of_quarter` for the operator `cartesianOperator` and the
matrix `sphericalMatrix` of any `CompensationCoefficients`, on the ball of radius `32`. Level
8's `frozen_fluid_compensation_of_quarter` is the case of its candidate, with the scale `22`,
and of its published coefficients. -/
theorem neg_le_inner_fderiv_add_cartesianOperator_of_quarter (B : CandidateCoefficients M' L')
    (hs : 0 < B.scale) (C : CompensationCoefficients M L) {η : ℝ}
    (h : ∀ r : ℝ, 0 < r → ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ w : Fin 3 → ℝ,
      -η * ∑ i, w i ^ 2 ≤ ∑ i, ∑ j, w i * w j *
        ((B.gradientTrig i j).eval (Real.arctan (r / B.scale)) θ + C.sphericalMatrix r θ i j))
    {x : ℝ^3} (hx : x ≠ 0) (v : ℝ^3) :
    -η * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ B.cartesianVelocity x v + C.cartesianOperator x v, v⟫ := by
  have key := (ofMarch C).neg_le_inner_fderiv_add_operator_of_quarter B hs
    (equatorSigns_ofMarch C) (R₀ := 32) (η := η) (by simpa only [ofMarch_matrix] using h) hx v
  rwa [ofMarch_operator] at key

end Expansion

namespace November

/-- **The reflection at the equator** conjugates the matrix of the November `Q` by
`diag(1, -1, 1)`, the signs of the gradient tables of a candidate. -/
theorem compensation_equatorSigns :
    compensation.EquatorSigns CandidateCoefficients.equatorialSign := by
  have h : compensation.EquatorSigns ![1, -1, 1] := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun t θ i j ↦ ?_⟩
    simp only [Expansion.normalizedMatrix, symmetricMatrixFromSix,
      Expansion.normalizedEntry_pi_sub]
    fin_cases i <;> fin_cases j <;> simp [compensation, TrigFamily.signEnd]
  have e : (![1, -1, 1] : Fin 3 → ℝ) = CandidateCoefficients.equatorialSign := by
    funext i
    fin_cases i <;> simp [CandidateCoefficients.equatorialSign]
  exact e ▸ h

/-- **(4.71) of Hou, Wang and Yang for the November data, from the meridian quarter plane**
(arXiv:2509.25116v3, p. 42; (6.1), p. 60): `⟪∇Ū v + Q v, v⟫ ≥ -η₁ |v|²` at every `x ≠ 0`, if
`-η₁ |w|² ≤ wᵀ (G(arctan(r / 22), θ) + S(r, θ)) w` for every `r > 0`, `θ ∈ [0, π/2]` and `w`.
Here `G` is the frame matrix of `∇Ū` as tables in the compactified radius and `S` is the matrix
of `Q` at the radius `r`. -/
theorem strain_compensation_of_quarter
    (h : ∀ r : ℝ, 0 < r → ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ w : Fin 3 → ℝ,
      -eta1 * ∑ i, w i ^ 2 ≤ ∑ i, ∑ j, w i * w j *
        ((profile.gradientTrig i j).eval (Real.arctan (r / 22)) θ +
          compensation.matrix 32 r θ i j)) : StrainCompensation := fun x hx v ↦ by
  have key := compensation.neg_le_inner_fderiv_add_operator_of_quarter profile profile_scale_pos
    compensation_equatorSigns (R₀ := 32) (η := eta1) (by rw [profile_scale]; exact h) hx v
  rw [neg_mul] at key
  exact key

/-- **(4.71) for the November data, from the ball and its complement.** Inside the ball,
`r ≤ 32`, the matrix of `Q` is its expansion at `t = π r / 64` and the bound is asked of
`G + Q`. Outside, `r ≥ 32`, `Q` vanishes and the bound is asked of `G` alone. Both for
`θ ∈ [0, π/2]`. -/
theorem strain_compensation_of_regions
    (hin : ∀ r : ℝ, 0 < r → r ≤ 32 → ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ w : Fin 3 → ℝ,
      -eta1 * ∑ i, w i ^ 2 ≤ ∑ i, ∑ j, w i * w j *
        ((profile.gradientTrig i j).eval (Real.arctan (r / 22)) θ +
          compensation.normalizedMatrix (Real.pi * r / 64) θ i j))
    (hout : ∀ r : ℝ, 32 ≤ r → ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ w : Fin 3 → ℝ,
      -eta1 * ∑ i, w i ^ 2 ≤ ∑ i, ∑ j, w i * w j *
        (profile.gradientTrig i j).eval (Real.arctan (r / 22)) θ) : StrainCompensation :=
  strain_compensation_of_quarter fun r hr θ hθ w ↦ by
    rcases le_or_gt r 32 with h | h
    · have e := compensation.matrix_eq_normalizedMatrix (R₀ := 32) h θ
      rw [e, show Real.pi * r / (2 * 32) = Real.pi * r / 64 by ring]
      exact hin r hr h θ hθ w
    · rw [compensation.matrix_eq_zero_of_le radialDirichlet_compensation (by interval) h.le θ]
      simpa using hout r h.le θ hθ w

/-- **(4.71) for the November data in the compactified radius.** With `r = 22 tan β`: inside
the ball, `β ∈ (0, arctan(32/22)]`, the bound is asked of `G(β, θ)` plus the expansion of `Q` at
`t = (11 π / 32) tan β`; outside, `β ∈ [arctan(32/22), π/2]`, of `G(β, θ)` alone, which is a
table of trigonometric sums on a closed rectangle. Both for `θ ∈ [0, π/2]`. These are the two
statements that a certificate on a grid in `(β, θ)` has to prove. The outer one is
`strain_compensation_outer` (`ExactCert/Strain/Final.lean`). -/
theorem strain_compensation_of_beta
    (hin : ∀ β ∈ Ioc 0 (Real.arctan (32 / 22)), ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ w : Fin 3 → ℝ,
      -eta1 * ∑ i, w i ^ 2 ≤ ∑ i, ∑ j, w i * w j *
        ((profile.gradientTrig i j).eval β θ +
          compensation.normalizedMatrix (11 * Real.pi / 32 * Real.tan β) θ i j))
    (hout : ∀ β ∈ Icc (Real.arctan (32 / 22)) (Real.pi / 2), ∀ θ ∈ Icc 0 (Real.pi / 2),
      ∀ w : Fin 3 → ℝ, -eta1 * ∑ i, w i ^ 2 ≤ ∑ i, ∑ j, w i * w j *
        (profile.gradientTrig i j).eval β θ) : StrainCompensation := by
  refine strain_compensation_of_regions (fun r hr hr32 θ hθ w ↦ ?_) fun r hr θ hθ w ↦ ?_
  · have hβ : Real.arctan (r / 22) ∈ Ioc 0 (Real.arctan (32 / 22)) :=
      ⟨Real.arctan_pos.mpr (by positivity),
        Real.arctan_strictMono.monotone (div_le_div_of_nonneg_right hr32 (by interval))⟩
    have key := hin _ hβ θ hθ w
    rwa [Real.tan_arctan, show 11 * Real.pi / 32 * (r / 22) = Real.pi * r / 64 by ring] at key
  · exact hout _ ⟨Real.arctan_strictMono.monotone (div_le_div_of_nonneg_right hr (by interval)),
      (Real.arctan_lt_pi_div_two _).le⟩ θ hθ w

end November

end NavierStokes.Nonuniqueness.Exact
