/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Algebra of the similarity coordinates

The similarity variables (4.1) are `A = 1/2 + h`, `D = 1/2 - h`, `d = 1 - η²`,
`L = 1 - 2hη²`, with `z = q^D η`, `τ = q(1 - η²)` and `X = s/q`. Differentiating these
relations gives `q_t = -L⁻¹`, `η_t = Dη/(qL)`, `X_t = X/(qL)`, `q_z = 2ηq^{1-D}/L`,
`η_z = d/(q^D L)`, `X_z = -2ηX/(q^D L)`, the first step of the proof of Lemma 4.1. They give
the coefficient identities of (4.2): `∂_t(q^b f) = q^{b-1} T_b f` and
`∂_z(q^b f) = q^{b-D} Z_b f`, stated at a jet `(f, D_X f, f_η)`. Here `q ^ b` is the real
power and `η ^ 2` a natural power.

## Main definitions

* `A`, `D`, `d`, `L`: the exponents and coefficients of (4.1).
* `qTime`, `etaTime`, `xTime`, `qAxial`, `etaAxial`, `xAxial`: the first derivatives of the
  similarity variables.
* `timeCoeff`, `axialCoeff`: the operators `T_b` and `Z_b` of (4.2).

## Main results

* `L_pos`: `L > 0`.
* `time_chain_coefficient`, `axial_chain_coefficient`: the identities of (4.2).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 4.1: equation (4.2) and the derivatives in its proof.
-/

public section

namespace NavierStokes.CoordinateAlgebra

noncomputable section

/-- The tangential velocity exponent `A = 1/2 + h`. -/
def A (h : ℝ) : ℝ := 1 / 2 + h
/-- The axial exponent `D = 1/2 - h`. -/
@[expose] def D (h : ℝ) : ℝ := 1 / 2 - h
/-- `d = 1 - η²`. -/
@[expose] def d (η : ℝ) : ℝ := 1 - η ^ 2
/-- `L = 1 - 2hη²`. -/
@[expose] def L (h η : ℝ) : ℝ := 1 - 2 * h * η ^ 2

/-- `L = 1 - 2hη² > 0` for `0 ≤ h < 1/2` and `η² ≤ 1`. -/
theorem L_pos {h η : ℝ} (hh₀ : 0 ≤ h) (hh : h < 1 / 2)
    (hη : η ^ 2 ≤ 1) : 0 < L h η := by cas

/-- `q_t = -L⁻¹`. -/
@[expose] def qTime (h η : ℝ) : ℝ := -1 / L h η
/-- `η_t = Dη/(qL)`. -/
@[expose] def etaTime (q h η : ℝ) : ℝ := D h * η / (q * L h η)
/-- `X_t = X/(qL)`. -/
@[expose] def xTime (q h η X : ℝ) : ℝ := X / (q * L h η)
/-- `q_z = 2ηq/(q^D L)`. -/
def qAxial (q h η : ℝ) : ℝ := 2 * η * q / (q ^ D h * L h η)
/-- `η_z = d/(q^D L)`. -/
@[expose] def etaAxial (q h η : ℝ) : ℝ := d η / (q ^ D h * L h η)
/-- `X_z = -2ηX/(q^D L)`. -/
@[expose] def xAxial (q h η X : ℝ) : ℝ := -2 * η * X / (q ^ D h * L h η)

/-- `q_z = 2ηq^{1-D}/L`. -/
theorem qAxial_rpow {q : ℝ} (hq : 0 < q) (h η : ℝ) :
    qAxial q h η = 2 * η * q ^ (1 - D h) / L h η := by
  rw [Real.rpow_sub hq, Real.rpow_one]
  unfold qAxial
  ring

/-- `T_b f = L⁻¹(-bf + Dηf_η + D_X f)` of (4.2), at a jet `(F, FX, Fη)` with `FX = D_X f`. -/
@[expose] def timeCoeff (b h η X F FX Fη : ℝ) : ℝ :=
  (-b * F + D h * η * Fη + X * FX) / L h η

/-- `Z_b f = L⁻¹(2bηf + df_η - 2ηD_X f)` of (4.2), at a jet `(F, FX, Fη)`. -/
@[expose] def axialCoeff (b h η X F FX Fη : ℝ) : ℝ :=
  (2 * η * b * F + d η * Fη - 2 * η * X * FX) / L h η

/-- The chain rule for `∂_t(q^b f(X, η))` with the derivatives of Lemma 4.1 equals
`q^{b-1} T_b f`, the first identity of (4.2). -/
theorem time_chain_coefficient {q : ℝ} (hq : 0 < q)
    (b h η X F FX Fη : ℝ) :
    b * q ^ (b - 1) * qTime h η * F +
        q ^ b * (FX * xTime q h η X + Fη * etaTime q h η) =
      q ^ (b - 1) * timeCoeff b h η X F FX Fη := by
  rw [Real.rpow_sub_one hq.ne']
  unfold qTime xTime etaTime timeCoeff
  ring

/-- The chain rule for `∂_z(q^b f(X, η))` equals `q^{b-D} Z_b f`, the second identity of (4.2). -/
theorem axial_chain_coefficient {q : ℝ} (hq : 0 < q)
    (b h η X F FX Fη : ℝ) :
    b * q ^ (b - 1) * qAxial q h η * F +
        q ^ b * (FX * xAxial q h η X + Fη * etaAxial q h η) =
      q ^ (b - D h) * axialCoeff b h η X F FX Fη := by
  by_cases hL : L h η = 0
  · simp [qAxial, xAxial, etaAxial, axialCoeff, hL]
  have hpow : q ^ D h ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  rw [Real.rpow_sub_one hq.ne', Real.rpow_sub hq]
  unfold qAxial xAxial etaAxial axialCoeff
  field_simp [hq.ne', hpow, hL]; ring

end

end NavierStokes.CoordinateAlgebra
