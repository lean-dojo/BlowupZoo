/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Evolution.ODE.Nonautonomous.Lipschitz

public import Mathlib.Analysis.InnerProductSpace.Calculus
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Global flows of energy-conserving quadratic fields

A bounded quadratic field `B(x, x)` on a real Hilbert space with `⟪x, B(x, x)⟫ = 0` has a global
flow that conserves the norm. The field is first normalized by `(1 + ‖x‖)⁻²`, which makes it
globally Lipschitz, and the conserved norm then removes the normalization by a constant rescaling of
time. The regularized ordinary equations of the local theory use this flow.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.HilbertQuadraticFlow

open Filter ContinuousLinearMap InnerProductSpace
open scoped Topology

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial normalization `x / (1 + ‖x‖)`. -/
def radial (x : E) : E := (1 + ‖x‖)⁻¹ • x

/-- The radial normalization has norm at most one. -/
private theorem radial_norm (x : E) : ‖radial x‖ ≤ 1 := by
  rw [radial, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), ← div_eq_inv_mul]
  exact (div_le_one (by positivity)).mpr (by linarith [norm_nonneg x])

/-- The radial normalization is `2`-Lipschitz. -/
private theorem radial_sub_norm (x y : E) : ‖radial x - radial y‖ ≤ 2 * ‖x - y‖ := by
  have hx : 0 < 1 + ‖x‖ := by positivity
  have ha : 0 ≤ (1 + ‖x‖)⁻¹ := (inv_pos.mpr hx).le
  have ha1 : (1 + ‖x‖)⁻¹ ≤ 1 := (inv_le_one₀ hx).mpr (by linarith [norm_nonneg x])
  have he : (1 + ‖x‖)⁻¹ - (1 + ‖y‖)⁻¹ =
      ((1 + ‖x‖)⁻¹ * (‖y‖ - ‖x‖)) * (1 + ‖y‖)⁻¹ := by cas
  have hv : radial x - radial y = (1 + ‖x‖)⁻¹ • (x - y) +
      ((1 + ‖x‖)⁻¹ * (‖y‖ - ‖x‖)) • radial y := by
    calc
      _ = (1 + ‖x‖)⁻¹ • (x - y) + ((1 + ‖x‖)⁻¹ - (1 + ‖y‖)⁻¹) • y := by
        dsimp [radial]
        module
      _ = _ := by rw [he, radial, smul_smul]
  have hd : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
    simpa only [norm_sub_rev] using abs_norm_sub_norm_le y x
  rw [hv]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, norm_mul,
    Real.norm_of_nonneg ha, Real.norm_eq_abs]
  have h1 : (1 + ‖x‖)⁻¹ * ‖x - y‖ ≤ ‖x - y‖ :=
    mul_le_of_le_one_left (norm_nonneg _) ha1
  have h2 : ((1 + ‖x‖)⁻¹*|‖y‖ - ‖x‖|) * ‖radial y‖ ≤ ‖x - y‖ := by
    calc
      _ ≤ ((1 + ‖x‖)⁻¹ * ‖x - y‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd ha) (radial_norm y)
          (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))
      _ ≤ _ := by simpa only [mul_one] using h1
  linarith

/-- The quadratic field normalized by `(1 + ‖x‖)⁻²`. -/
def normalized (B : E →L[ℝ] E →L[ℝ] E) (x : E) : E := B (radial x) (radial x)

/-- The normalized field is globally Lipschitz with constant `4 ‖B‖`. -/
private theorem normalized_lipschitz (B : E →L[ℝ] E →L[ℝ] E) :
    LipschitzWith (4 * ‖B‖₊) (normalized B) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  have he : normalized B x - normalized B y =
      B (radial x - radial y) (radial x) + B (radial y) (radial x - radial y) := by
    simp only [normalized, map_sub, sub_apply]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  have h1 : ‖B (radial x - radial y) (radial x)‖ ≤ ‖B‖ * (2 * ‖x - y‖) := by
    apply (B.le_opNorm₂ _ _).trans
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (radial_sub_norm x y) (norm_nonneg B))
      (radial_norm x) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : ‖B (radial y) (radial x - radial y)‖ ≤ ‖B‖ * (2 * ‖x - y‖) := by
    apply (B.le_opNorm₂ _ _).trans
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (radial_norm y) (norm_nonneg B))
      (radial_sub_norm x y) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact (add_le_add h1 h2).trans_eq
      (by simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm]; ring)

/-- The normalized field is `(1 + ‖x‖)⁻² B(x, x)`. -/
private theorem normalized_eq (B : E →L[ℝ] E →L[ℝ] E) (x : E) :
    normalized B x = ((1 + ‖x‖)⁻¹) ^ 2 • B x x := by
  simp only [normalized, radial, map_smul, smul_apply, smul_smul, pow_two]

end Normed

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An energy-conserving quadratic field has a global solution through every point, and the
solution has constant norm. -/
theorem exists_global_quadratic (B : E →L[ℝ] E →L[ℝ] E)
    (hB : ∀ x, ⟪x, B x x⟫_ℝ = 0) (x : E) :
    ∃ u : ℝ → E, u 0 = x ∧ (∀ t, HasDerivAt u (B (u t) (u t)) t) ∧
      ∀ t, ‖u t‖ = ‖x‖ := by
  have hc : Continuous (Function.uncurry (fun _t : ℝ ↦ normalized B)) :=
    (normalized_lipschitz B).continuous.comp continuous_snd
  obtain ⟨v, hv0, hv⟩ := PDE.Analysis.Evolution.exists_eq_hasDerivAt_of_lipschitz hc
    (fun _t ↦ normalized_lipschitz B) 0 x
  have hd (t : ℝ) : HasDerivAt (fun s ↦ ‖v s‖ ^ 2) 0 t := by
    have h := (hv t).norm_sq
    simpa only [normalized_eq, real_inner_smul_right, hB, mul_zero] using h
  have hn (t : ℝ) : ‖v t‖ = ‖x‖ := by
    have he := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) t 0
    rw [hv0] at he
    nlinarith [norm_nonneg (v t), norm_nonneg x]
  let c := (1 + ‖x‖) ^ 2
  refine ⟨fun t ↦ v (c * t), by simpa only [mul_zero] using hv0, ?_, fun t ↦ hn (c * t)⟩
  intro t
  have hi : HasDerivAt (fun r : ℝ ↦ c * r) c t := by cas
  have h := (hv (c * t)).scomp t hi
  have he : c • normalized B (v (c * t)) = B (v (c * t)) (v (c * t)) := by
    rw [normalized_eq, hn, smul_smul]
    have hp : c * ((1 + ‖x‖)⁻¹) ^ 2 = 1 := by cas
    rw [hp, one_smul]
  simpa only [he, Function.comp_def] using h

end Hilbert
end Euler.HilbertQuadraticFlow
