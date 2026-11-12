/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import PDE.Analysis.Evolution.Time.GronwallInterior
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Gronwall's inequality with an additive error

The closing step of Lemma 10.5 and of the periodic uniqueness argument: if
`E' ≤ K E + ε` inside `[a, b]` and `E a ≤ 0`, then `E t ≤ ε (t - a) e^{K (t - a)}`.
The energies involved are differentiable only in the interior of the time
interval, so the integrating factor `e^{-K t}` is combined with continuity on the
closed interval and the mean-value theorem on its interior.

## Main results

* `le_exp_mul_of_deriv_le`: the Gronwall bound with an additive error.
-/

public section

noncomputable section

open Set

namespace NavierStokesR3.ComparisonGronwall

/-- Gronwall's inequality in integrating-factor form: if `E' ≤ K E + ε` inside `[a, b]`
and `E a ≤ 0`, then `e^{-K (t - a)} E t ≤ ε (t - a)`. Only interior derivatives of `E`
are needed. -/
theorem exp_neg_mul_le_of_deriv_le {a b K ε : ℝ} {E E' : ℝ → ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hcont : ContinuousOn E (Icc a b)) (hinitial : E a ≤ 0)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hbound : ∀ t ∈ Ioo a b, E' t ≤ K * E t + ε) :
    ∀ t ∈ Icc a b, Real.exp (-K * (t - a)) * E t ≤ ε * (t - a) := by
  rcases hab.eq_or_lt with rfl | _
  · simpa using hinitial
  let G : ℝ → ℝ := fun t ↦ Real.exp (-K * (t - a)) * E t
  have hGderiv (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt G (Real.exp (-K * (t - a)) * (E' t - K * E t)) t := by
    convert! (((hasDerivAt_id t).sub_const a).const_mul (-K)).exp.mul
      (hderiv t ht) using 1
    simp only [id]
    ring
  have hG := PDE.Analysis.Evolution.le_gronwallBound_of_deriv_le_interior (e := G)
    ((Real.continuous_exp.comp ((continuous_id.sub continuous_const).const_mul
      (-K))).continuousOn.mul hcont)
    (fun t ht ↦ (hGderiv t ht).differentiableAt)
    (δ := 0) (K := 0) (ε := ε) (by simpa [G] using hinitial) (fun t ht ↦ by
      rw [(hGderiv t ht).deriv, zero_mul, zero_add]
      have hexp : Real.exp (-K * (t - a)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (sub_nonneg.mpr ht.1.le))
      exact (mul_le_mul_of_nonneg_left (by linarith [hbound t ht])
        (Real.exp_pos _).le).trans (mul_le_of_le_one_left hε hexp))
  simpa only [gronwallBound_K0, zero_add] using hG

/-- Gronwall's inequality on `[0, T]`: `E t ≤ ε t e^{K t}`. -/
theorem le_exp_mul_of_deriv_le {T K ε : ℝ} {E E' : ℝ → ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hcont : ContinuousOn E (Icc 0 T)) (hinitial : E 0 ≤ 0)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hbound : ∀ t ∈ Ioo 0 T, E' t ≤ K * E t + ε) :
    ∀ t ∈ Icc 0 T, E t ≤ ε * t * Real.exp (K * t) := by
  intro t ht
  have h := exp_neg_mul_le_of_deriv_le hT hK hε hcont hinitial hderiv hbound t ht
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (K * t)).le
  rwa [mul_right_comm, ← Real.exp_add, sub_zero, neg_mul, neg_add_cancel, Real.exp_zero,
    one_mul] at h'

/-- A forcing error of order `1 / R` gives a uniform energy error of the same
order on `[0, T]`. -/
theorem le_div_radius_of_deriv_le {T K C R : ℝ} {E E' : ℝ → ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hC : 0 ≤ C) (hR : 0 < R)
    (hcont : ContinuousOn E (Icc 0 T)) (hinitial : E 0 = 0)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hbound : ∀ t ∈ Ioo 0 T, E' t ≤ K * E t + C / R) :
    ∀ t ∈ Icc 0 T, E t ≤ (C * T * Real.exp (K * T)) / R := by
  intro t ht
  have hCR : 0 ≤ C / R := div_nonneg hC hR.le
  calc
    E t ≤ C / R * t * Real.exp (K * t) :=
      le_exp_mul_of_deriv_le hT hK hCR hcont hinitial.le hderiv hbound t ht
    _ ≤ C / R * T * Real.exp (K * T) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hCR)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)) (Real.exp_pos _).le
        (mul_nonneg hCR hT)
    _ = (C * T * Real.exp (K * T)) / R := by ring

end NavierStokesR3.ComparisonGronwall
