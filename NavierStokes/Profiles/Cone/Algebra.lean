/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Algebra of the admissible stress cone

Lemma 4.5 of the paper states the stress cone in the profile variables of (4.20): with
`P = P_c`, `J = J_c` and `v = v_s`, the relaxed cone condition (4.21) is `P > 2` and
`v < U(P, J)`, where `U(P, J) = P + J²/4 - |J|·√((P - 2)/2 + J²/16)` is `coneBound`.
The results cover the first assertion of Lemma 4.5 and the two algebraic steps in the proof of
the second one.

## Main definitions

* `coneBound`: the cone bound `U(P, J)`.

## Main results

* `true_cone_iff`: for `v > 2` the admissible stress cone condition is equivalent to the
  quadratic test (4.22), `v < P` and `(v - 2)J² < 2(P - v)²`.
* `normalized_test_negative`: the factorization of the quadratic test in normalized variables
  used for the second assertion.
* `finite_amplitude_cone`: the finite-amplitude cone inequality `v < U(pc, pj)` delivered by the
  compactness threshold `P_K` of that proof.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 4.5: the first assertion and the algebra in the proof of the second, with equations
  (4.20) to (4.22).
-/

public section

namespace NavierStokes.ConeAlgebra

/-- The lower root `U(P, J) = P + J²/4 - |J|·√((P - 2)/2 + J²/16)` of the cone polynomial
`v ↦ 2(P - v)² - (v - 2)J²`, as in (4.21). -/
@[expose] noncomputable def coneBound (P J : ℝ) : ℝ :=
  P + J ^ 2 / 4 - |J| * Real.sqrt ((P - 2) / 2 + J ^ 2 / 16)

/-- For `P > 2`, `U(P, J) = P + J²/4 - r` with `r ≥ 0` and `r² = J²((P - 2)/2 + J²/16)`. -/
private theorem coneBound_root {P J : ℝ} (hP : 2 < P) : ∃ r, coneBound P J = P + J ^ 2 / 4 - r ∧
    0 ≤ r ∧ r ^ 2 = J ^ 2 * ((P - 2) / 2 + J ^ 2 / 16) := by
  refine ⟨_, rfl, mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, sq_abs, Real.sq_sqrt (by nlinarith [sq_nonneg J])]

/-- For `P > 2` the cone bound satisfies `U(P, J) > 2`, for every `J`. -/
theorem coneBound_gt_two {P J : ℝ} (hP : 2 < P) : 2 < coneBound P J := by
  obtain ⟨r, hU, hr, hsq⟩ := coneBound_root (J := J) hP
  have hlt : r < P + J ^ 2 / 4 - 2 := by nlinarith
  linarith

/-- First assertion of Lemma 4.5: for `v > 2`, `P > 2 ∧ v < U(P, J)` holds if and only if `v < P`
and `(v - 2)J² < 2(P - v)²`, the quadratic test (4.22). -/
theorem true_cone_iff {P J v : ℝ} (hv : 2 < v) :
    (2 < P ∧ v < coneBound P J) ↔
      (v < P ∧ (v - 2) * J ^ 2 < 2 * (P - v) ^ 2) := by
  constructor
  · rintro ⟨hP, hcone⟩
    obtain ⟨r, hU, hr, hsq⟩ := coneBound_root (J := J) hP
    have hq : J ^ 2 / 4 ≤ r := by
      nlinarith [sq_nonneg (r - J ^ 2 / 4), mul_nonneg (sq_nonneg J) (by linarith : 0 ≤ P - 2)]
    have hlt : r < P + J ^ 2 / 4 - v := by linarith
    refine ⟨by linarith, ?_⟩
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < P + J ^ 2 / 4 - v + r by linarith)]
  · rintro ⟨hvP, hquad⟩
    have hP : 2 < P := lt_trans hv hvP
    obtain ⟨r, hU, hr, hsq⟩ := coneBound_root (J := J) hP
    refine ⟨hP, ?_⟩
    have hlt : r < P + J ^ 2 / 4 - v := by nlinarith
    linarith

/-- For `P > 2` and `v ≤ 2` the relaxed cone inequality `v < U(P, J)` holds automatically. -/
theorem relaxed_cone_of_le_two {P J v : ℝ} (hP : 2 < P) (hv : v ≤ 2) :
    v < coneBound P J := lt_of_le_of_lt hv (coneBound_gt_two hP)

/-- If `a > 0` and `2bw + b²/a + (a - 2)w² < 2` (the hypothesis on `K` in Lemma 4.5), then
`(v_s - 2)j² - 2c² < 0` in the normalized variables `c = 1 - bw/a`, `j = w + b/a`. The left side
factors as `(1 + (b/a)²)((a - 2)w² + 2bw + b²/a - 2)`. -/
theorem normalized_test_negative {a b w : ℝ} (ha : 0 < a)
    (hcriterion : 2 * b * w + b ^ 2 / a + (a - 2) * w ^ 2 < 2) :
    (a * (1 + (b / a) ^ 2) - 2) * (w + b / a) ^ 2 -
      2 * (1 - b * w / a) ^ 2 < 0 := by
  rw [show (a * (1 + (b / a) ^ 2) - 2) * (w + b / a) ^ 2 - 2 * (1 - b * w / a) ^ 2 =
      (1 + (b / a) ^ 2) * ((a - 2) * w ^ 2 + 2 * b * w + b ^ 2 / a - 2) by field_simp; ring]
  exact mul_neg_of_pos_of_neg (by nlinarith [sq_nonneg (b / a)]) (by linarith)

/-- Finite-amplitude form of the second assertion of Lemma 4.5: if `p > 0`, `pc > 2`, `v < pc` and
`4cv < p(2c² - (v - 2)j²)`, then `v < U(pc, pj)`. -/
theorem finite_amplitude_cone {c j v p : ℝ} (hp : 0 < p)
    (hP : 2 < p * c) (hvP : v < p * c)
    (hscale : 4 * c * v < p * (2 * c ^ 2 - (v - 2) * j ^ 2)) :
    v < coneBound (p * c) (p * j) := by
  by_cases hv : 2 < v
  · apply ((true_cone_iff hv).mpr ⟨hvP, ?_⟩).2
    have hprod : 0 < p * (p * (2 * c ^ 2 - (v - 2) * j ^ 2) - 4 * c * v) :=
      mul_pos hp (sub_pos.mpr hscale)
    nlinarith [sq_nonneg v]
  · exact relaxed_cone_of_le_two hP (le_of_not_gt hv)

end NavierStokes.ConeAlgebra
