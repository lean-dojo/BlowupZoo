/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Gevrey.PeriodicProfile
public import Euler.Packets.Coefficients.Cofactor.Operator
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Low-order bounds for the leading gradient and pressure Hessian

At a packet point the velocity gradient is the parent gradient plus the leading shear
`α f_δ'(θ) w ⊗ r`, and the pressure Hessian is the parent Hessian plus the leading pressure term
`-2α(r·Mw) f_δ'(θ) r ⊗ r/|r|²`, both up to small errors (the increments (3.13) and (3.14) of
Proposition 3.1). `shearTerm` and `pressureTerm` are these two leading terms. The upper
quadratic-form bound for the pressure term only uses the negative part of `f_δ'`, so when the
flux `r·Mw` is nonnegative (as in (4.9)) it avoids the `1/δ` loss of the absolute bound.
`good_step_bounds` and `absolute_step_bounds` collect the resulting norm and quadratic-form
bounds.

## Main definitions

* `shearTerm`: the leading gradient increment `(amp·slope)·(w ⊗ r)`.
* `pressureTerm`: the leading pressure-Hessian increment.

## Main results

* `pressureTerm_upper_flux`: for nonnegative flux, the quadratic form of the pressure term has no
  factor `1/δ`.
* `good_step_bounds`: the bounds on an interval where the flux is nonnegative.
* `absolute_step_bounds`: the bounds without a sign on the flux.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2 and 4.1; Proposition 3.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2, 2.1, 3.1 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketPhysicalLowBounds

open InnerProductSpace ContinuousLinearMap Euler.PeriodicProfile
open Euler.PacketCofactor (EndSpace)

/-- The leading gradient increment `(amp·slope)·(w ⊗ r)`. -/
@[expose] def shearTerm (amp slope : ℝ) (r w : ℝ^3) : EndSpace :=
  (amp*slope) • rankOne ℝ w r

/-- The leading pressure-Hessian increment `(-2·amp·⟪r,Mw⟫·slope/|r|²)·(r ⊗ r)`. -/
@[expose] def pressureTerm (amp slope : ℝ) (M : EndSpace) (r w : ℝ^3) : EndSpace :=
  (-2*amp*⟪r, M w⟫_ℝ*slope/‖r‖^2) • rankOne ℝ r r

/-- The narrow profile satisfies `|f_δ'| ≤ δ⁻¹`. -/
theorem profile_deriv_abs (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (θ : ℝ) :
    |deriv (profile δ) θ| ≤ δ⁻¹ := by
  have hi : 1 ≤ δ⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hδ).2 (by simpa only [one_mul] using hδ1)
  exact abs_le.mpr ⟨by linarith only [profile_deriv_lower δ hδ θ, hi], profile_deriv_upper δ hδ θ⟩

/-- `|⟪r,Mw⟫| ≤ ‖M‖·‖r‖·‖w‖`. -/
private theorem flux_abs_le (M : EndSpace) (r w : ℝ^3) :
    |⟪r, M w⟫_ℝ| ≤ ‖M‖*(‖r‖*‖w‖) := by
  have h := norm_inner_le_norm (𝕜 := ℝ) r (M w)
  calc
    _ ≤ ‖r‖*‖M w‖ := by simpa only [Real.norm_eq_abs] using h
    _ ≤ ‖r‖*(‖M‖*‖w‖) := mul_le_mul_of_nonneg_left (M.le_opNorm w) (norm_nonneg r)
    _ = _ := by ring

/-- `⟪Mz,z⟫ ≤ ‖M‖·‖z‖²`. -/
theorem quadratic_le_norm (M : EndSpace) (z : ℝ^3) :
    ⟪M z, z⟫_ℝ ≤ ‖M‖*‖z‖^2 := by
  have h := (le_abs_self ⟪M z, z⟫_ℝ).trans
    (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (M z) z)
  exact h.trans ((mul_le_mul_of_nonneg_right (M.le_opNorm z) (norm_nonneg z)).trans_eq (by ring))

/-- `‖shearTerm amp slope r w‖ = |amp|·|slope|·‖r‖·‖w‖`. -/
private theorem shearTerm_norm (amp slope : ℝ) (r w : ℝ^3) :
    ‖shearTerm amp slope r w‖=|amp| *|slope| *(‖r‖*‖w‖) := by
  simp only [shearTerm, norm_smul, Real.norm_eq_abs, abs_mul, norm_rankOne]
  ring

/-- `‖pressureTerm amp slope M r w‖ = 2|amp|·|⟪r,Mw⟫|·|slope|`. -/
private theorem pressureTerm_norm (amp slope : ℝ) (M : EndSpace) (r w : ℝ^3) :
    ‖pressureTerm amp slope M r w‖=2*|amp| *|⟪r, M w⟫_ℝ| *|slope| := by
  by_cases hr : r=0
  · simp [pressureTerm, hr]
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  simp only [pressureTerm, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow, abs_norm, norm_rankOne]
  field_simp

/-- With `|slope| ≤ δ⁻¹`, the shear term has norm at most `amp·‖r‖·‖w‖/δ`. -/
theorem shearTerm_norm_le (amp slope δ : ℝ) (r w : ℝ^3)
    (hamp : 0 ≤ amp) (hslope : |slope| ≤ δ⁻¹) :
    ‖shearTerm amp slope r w‖ ≤ (amp*(‖r‖*‖w‖))/δ := by
  rw [shearTerm_norm, abs_of_nonneg hamp]
  calc
    _ ≤ amp*δ⁻¹*(‖r‖*‖w‖) := by gcongr
    _ = _ := by ring

/-- With `|slope| ≤ δ⁻¹`, the pressure term has norm at most `2‖M‖·amp·‖r‖·‖w‖/δ`. -/
private theorem pressureTerm_norm_le (amp slope δ : ℝ) (M : EndSpace) (r w : ℝ^3)
    (hamp : 0 ≤ amp) (hslope : |slope| ≤ δ⁻¹) :
    ‖pressureTerm amp slope M r w‖ ≤ 2*‖M‖*(amp*(‖r‖*‖w‖))/δ := by
  rw [pressureTerm_norm, abs_of_nonneg hamp]
  calc
    _ ≤ 2*amp*(‖M‖*(‖r‖*‖w‖))*δ⁻¹ := by gcongr; exact flux_abs_le M r w
    _ = _ := by ring

/-- The quadratic form of the pressure term is `-2·amp·⟪r,Mw⟫·slope·⟪r,z⟫²/|r|²`. -/
private theorem pressureTerm_quadratic (amp slope : ℝ) (M : EndSpace) (r w z : ℝ^3) :
    ⟪pressureTerm amp slope M r w z, z⟫_ℝ =
      (-2*amp*⟪r, M w⟫_ℝ*slope)*(⟪r, z⟫_ℝ ^ 2/‖r‖^2) := by
  simp only [pressureTerm, smul_apply, rankOne_apply, real_inner_smul_left]
  ring

/-- `⟪r,z⟫²/|r|² ≤ ‖z‖²`. -/
private theorem normal_projection_quadratic_le (r z : ℝ^3) :
    ⟪r, z⟫_ℝ ^ 2/‖r‖^2 ≤ ‖z‖^2 := by
  by_cases hr : r=0
  · simp [hr]
  have hn : 0 < ‖r‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
  have h := norm_inner_le_norm (𝕜 := ℝ) r z
  have hsq := pow_le_pow_left₀ (norm_nonneg ⟪r, z⟫_ℝ) h 2
  rw [Real.norm_eq_abs, sq_abs] at hsq
  exact (div_le_iff₀ hn).2 (by nlinarith only [hsq])

/-- For nonnegative flux and `slope ≥ -1`, the pressure term's quadratic form is at most
`2·amp·⟪r,Mw⟫·‖z‖²`, with no factor `1/δ`. -/
private theorem pressureTerm_upper_flux (amp slope : ℝ) (M : EndSpace) (r w z : ℝ^3)
    (hamp : 0 ≤ amp) (hslope : -1 ≤ slope) (hflux : 0 ≤ ⟪r, M w⟫_ℝ) :
    ⟪pressureTerm amp slope M r w z, z⟫_ℝ ≤ 2*amp*⟪r, M w⟫_ℝ*‖z‖^2 := by
  have hc : 0 ≤ 2*amp*⟪r, M w⟫_ℝ := by positivity
  have hs : -2*amp*⟪r, M w⟫_ℝ*slope ≤ 2*amp*⟪r, M w⟫_ℝ := by nlinarith
  rw [pressureTerm_quadratic]
  exact (mul_le_mul_of_nonneg_right hs (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (normal_projection_quadratic_le r z) hc)

/-- The same one-sided bound with the flux replaced by `‖M‖·‖r‖·‖w‖`. -/
private theorem pressureTerm_upper (amp slope : ℝ) (M : EndSpace) (r w z : ℝ^3)
    (hamp : 0 ≤ amp) (hslope : -1 ≤ slope) (hflux : 0 ≤ ⟪r, M w⟫_ℝ) :
    ⟪pressureTerm amp slope M r w z, z⟫_ℝ ≤
      2*‖M‖*(amp*(‖r‖*‖w‖))*‖z‖^2 := by
  apply (pressureTerm_upper_flux amp slope M r w z hamp hslope hflux).trans
  have hf := (le_abs_self ⟪r, M w⟫_ℝ).trans (flux_abs_le M r w)
  calc
    _ ≤ 2*amp*(‖M‖*(‖r‖*‖w‖))*‖z‖^2 := by gcongr
    _ = _ := by ring

/-- If `‖A-B-Q‖ ≤ e` then `‖A‖ ≤ ‖B‖+‖Q‖+e`. -/
theorem norm_of_remainder (A B Q : EndSpace) (e : ℝ) (he : ‖A - B - Q‖ ≤ e) :
    ‖A‖ ≤ ‖B‖+‖Q‖+e := by
  have h : A=B+Q+(A-B-Q) := by module
  rw [h]
  exact norm_add_le_of_le (norm_add_le _ _) he

/-- If `‖A-B-Q‖ ≤ e` and `B`, `Q` have quadratic forms bounded by `K‖z‖²` and `C‖z‖²`, then
`⟪Az,z⟫ ≤ (K+C+e)‖z‖²`. -/
private theorem quadratic_of_remainder (A B Q : EndSpace) (e K C : ℝ)
    (he : ‖A - B - Q‖ ≤ e) (hB : ∀ z, ⟪B z, z⟫_ℝ ≤ K * ‖z‖ ^ 2)
    (hQ : ∀ z, ⟪Q z, z⟫_ℝ ≤ C * ‖z‖ ^ 2) (z : ℝ^3) :
    ⟪A z, z⟫_ℝ ≤ (K+C+e)*‖z‖^2 := by
  have hE := (quadratic_le_norm (A-B-Q) z).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  have h : A=B+Q+(A-B-Q) := by module
  calc
    _ = ⟪B z, z⟫_ℝ+⟪Q z, z⟫_ℝ+⟪(A-B-Q) z, z⟫_ℝ := by
      conv_lhs => rw [h]
      simp only [add_apply, inner_add_left]
    _ ≤ K*‖z‖^2+C*‖z‖^2+e*‖z‖^2 := add_le_add (add_le_add (hB z) (hQ z)) hE
    _ = _ := by ring

/-- On an interval where the flux `⟪r,Mw⟫` is nonnegative, the gradient and Hessian norms lose the
factor `amp·size/δ`, but the upper quadratic-form bound of the Hessian only loses
`2V·δ·size`. -/
theorem good_step_bounds (A B H J M : EndSpace) (r w : ℝ^3)
    (amp δ θ ev ep V P K size : ℝ)
    (hamp : 0 ≤ amp) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsize : amp * (‖r‖ * ‖w‖) ≤ δ * size) (hM : ‖M‖ ≤ V)
    (hB : ‖B‖ ≤ P) (hJ : ‖J‖ ≤ K)
    (hev : ‖A - B - shearTerm amp (deriv (profile δ) θ) r w‖ ≤ ev)
    (hep : ‖H - J - pressureTerm amp (deriv (profile δ) θ) M r w‖ ≤ ep)
    (hflux : 0 ≤ ⟪r, M w⟫_ℝ) (Kupper : ℝ)
    (hupper : ∀ z, ⟪J z, z⟫_ℝ ≤ Kupper * ‖z‖ ^ 2) :
    ‖A‖ ≤ P+size+ev ∧ ‖H‖ ≤ K+2*V*size+ep ∧
      ∀ z, ⟪H z, z⟫_ℝ ≤ (Kupper+2*V*δ*size+ep)*‖z‖^2 := by
  have hslope := profile_deriv_abs δ hδ hδ1 θ
  have hs : 0 ≤ size :=
      by nlinarith only [hδ, hsize, mul_nonneg hamp (mul_nonneg (norm_nonneg r) (norm_nonneg w))]
  have hv : ‖shearTerm amp (deriv (profile δ) θ) r w‖ ≤ size :=
    (shearTerm_norm_le amp _ δ r w hamp hslope).trans
    ((div_le_iff₀ hδ).2 (by nlinarith only [hsize]))
  have hp : ‖pressureTerm amp (deriv (profile δ) θ) M r w‖ ≤ 2*V*size :=
    (pressureTerm_norm_le amp _ δ M r w hamp hslope).trans
    ((div_le_iff₀ hδ).2
      (by nlinarith only [mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 2*‖M‖),
      mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ 2*δ*size)]))
  refine ⟨(norm_of_remainder A B _ ev hev).trans (by linarith only [hB, hv]),
    (norm_of_remainder H J _ ep hep).trans (by linarith only [hJ, hp]), ?_⟩
  apply quadratic_of_remainder H J _ ep Kupper (2*V*δ*size) hep hupper
  intro z
  have hh := pressureTerm_upper amp _ M r w z hamp (profile_deriv_lower δ hδ θ) hflux
  have hcost : 2*‖M‖*(amp*(‖r‖*‖w‖)) ≤ 2*V*δ*size := by
    nlinarith only [mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 2*‖M‖),
      mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ 2*δ*size)]
  exact hh.trans (mul_le_mul_of_nonneg_right hcost (sq_nonneg _))

/-- Without a sign on the flux the Hessian's upper quadratic form is bounded through its norm,
losing `2V·size`; this is the bound used on the history interval and at early forward times. -/
theorem absolute_step_bounds (A B H J M : EndSpace) (r w : ℝ^3)
    (amp δ θ ev ep V P K size : ℝ)
    (hamp : 0 ≤ amp) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsize : amp * (‖r‖ * ‖w‖) ≤ δ * size) (hM : ‖M‖ ≤ V)
    (hB : ‖B‖ ≤ P) (hJ : ‖J‖ ≤ K)
    (hev : ‖A - B - shearTerm amp (deriv (profile δ) θ) r w‖ ≤ ev)
    (hep : ‖H - J - pressureTerm amp (deriv (profile δ) θ) M r w‖ ≤ ep)
    (Kupper : ℝ) (hupper : ∀ z, ⟪J z, z⟫_ℝ ≤ Kupper * ‖z‖ ^ 2) :
    ‖A‖ ≤ P+size+ev ∧ ‖H‖ ≤ K+2*V*size+ep ∧
      ∀ z, ⟪H z, z⟫_ℝ ≤ (Kupper+2*V*size+ep)*‖z‖^2 := by
  have hslope := profile_deriv_abs δ hδ hδ1 θ
  have hs : 0 ≤ size := by
    nlinarith only [hδ, hsize, mul_nonneg hamp (mul_nonneg (norm_nonneg r) (norm_nonneg w))]
  have hv : ‖shearTerm amp (deriv (profile δ) θ) r w‖ ≤ size :=
    (shearTerm_norm_le amp _ δ r w hamp hslope).trans
      ((div_le_iff₀ hδ).2 (by nlinarith only [hsize]))
  have hp : ‖pressureTerm amp (deriv (profile δ) θ) M r w‖ ≤ 2*V*size :=
    (pressureTerm_norm_le amp _ δ M r w hamp hslope).trans
      ((div_le_iff₀ hδ).2 (by nlinarith only [
        mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 2*‖M‖),
        mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ 2*δ*size)]))
  refine ⟨(norm_of_remainder A B _ ev hev).trans (by linarith only [hB, hv]),
    (norm_of_remainder H J _ ep hep).trans (by linarith only [hJ, hp]), ?_⟩
  apply quadratic_of_remainder H J _ ep Kupper (2*V*size) hep hupper
  intro z
  exact (quadratic_le_norm _ z).trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _))

end Euler.PacketPhysicalLowBounds
