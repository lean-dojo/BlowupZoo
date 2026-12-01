/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Two signed covariance slots

The finite-dimensional algebra behind the column formula (7.28) in the proof
of Proposition 7.5. In the orthonormal `(N,K)` coordinates, the two
normalized columns are `(-a,-b)` and `(-a,b)`, with positive column scales.
A target `(-m,t)` lies strictly between them precisely when `|a*t| < b*m`.

## Main definitions

* `signedMatrix`, `target`: the two signed columns and the stress target.
* `coefficients`: the squared amplitudes of the two slots.

## Main results

* `inverse_formula`: the coefficients are the inverse applied to the target.
* `coefficients_pos`: the coefficients are positive.
* `cone_of_ratio`: the ratio choice gives the cone test.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 7.5, Step 2: the squared amplitudes for the columns (7.28), with the
  cone test from the choice of `u∗` in Section 7.1.
-/

public section

noncomputable section

namespace NavierStokes.Covariance

open Matrix

/-- The two columns, with their individual positive size factors. -/
@[expose] def signedMatrix (a b scaleMinus scalePlus : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-a * scaleMinus, -a * scalePlus;
     -b * scaleMinus,  b * scalePlus]

/-- The stress target in normal and transverse coordinates. -/
def target (m t : ℝ) : Fin 2 → ℝ := ![-m, t]

/-- Explicit squared amplitudes for the two signed slots. -/
def coefficients (a b scaleMinus scalePlus m t : ℝ) : Fin 2 → ℝ :=
  ![(b * m - a * t) / (2 * a * b * scaleMinus),
    (b * m + a * t) / (2 * a * b * scalePlus)]

/-- With positive entries and scales, the signed matrix is invertible: its determinant is
`-2 a b s₋ s₊`. -/
theorem determinant_ne_zero {a b scaleMinus scalePlus : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus) :
    (signedMatrix a b scaleMinus scalePlus).det ≠ 0 := by
  have : (signedMatrix a b scaleMinus scalePlus).det = -(2 * a * b * scaleMinus * scalePlus) := by
    cas
  rw [this, neg_ne_zero]
  positivity

/-- The explicit coefficients are the matrix inverse applied to the stress. -/
theorem inverse_formula {a b scaleMinus scalePlus : ℝ} (m t : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus) :
    (signedMatrix a b scaleMinus scalePlus)⁻¹.mulVec (target m t) =
      coefficients a b scaleMinus scalePlus m t := by
  have hsolve : (signedMatrix a b scaleMinus scalePlus).mulVec
      (coefficients a b scaleMinus scalePlus m t) = target m t := by
    ext i
    fin_cases i <;>
      simp [signedMatrix, coefficients, target, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp <;> ring
  rw [← hsolve, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (determinant_ne_zero ha hb hMinus hPlus)), Matrix.one_mulVec]

/-- A strict geometric cone condition makes both squared amplitudes positive. -/
theorem coefficients_pos {a b scaleMinus scalePlus m t : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus)
    (hcone : |a * t| < b * m) :
    ∀ i, 0 < coefficients a b scaleMinus scalePlus m t i := by
  have hc := abs_lt.mp hcone
  intro i
  fin_cases i
  · change 0 < (b * m - a * t) / (2 * a * b * scaleMinus)
    exact div_pos (by linarith) (by positivity)
  · change 0 < (b * m + a * t) / (2 * a * b * scalePlus)
    exact div_pos (by linarith) (by positivity)

/-- Positive normal magnitude in the paper's signed directions. -/
@[expose] def normalMagnitude (c u : ℝ) : ℝ := -c * Real.sqrt (1 + u ^ 2)

/-- The normal magnitude is positive when `c < 0`. -/
theorem normalMagnitude_pos {c u : ℝ} (hc : c < 0) : 0 < normalMagnitude c u := by
  unfold normalMagnitude
  exact mul_pos (neg_pos.mpr hc) (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg u]))

/-- The paper's strict ratio choice for `u_*` implies the exact cone test. -/
theorem cone_of_ratio {c u m t : ℝ} (hm : 0 < m)
    (hratio : |c * t / m| < u / Real.sqrt (1 + u ^ 2)) :
    |normalMagnitude c u * t| < u * m := by
  have hs : 0 < Real.sqrt (1 + u ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg u])
  have hr : |c * t| / m < u / Real.sqrt (1 + u ^ 2) := by
    simpa only [abs_div, abs_of_pos hm] using hratio
  have hcross : |c * t| * Real.sqrt (1 + u ^ 2) < u * m :=
    (div_lt_div_iff₀ hm hs).mp hr
  calc
    |normalMagnitude c u * t| = |c * t| * Real.sqrt (1 + u ^ 2) := by
      rw [show normalMagnitude c u * t = -(c * t) * Real.sqrt (1 + u ^ 2) by
        unfold normalMagnitude
        ring]
      rw [abs_mul, abs_neg, abs_of_pos hs]
    _ < u * m := hcross

end NavierStokes.Covariance
