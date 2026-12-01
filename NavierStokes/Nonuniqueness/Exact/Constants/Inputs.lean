/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Constants.Defs

/-!
# The numerical inputs of Section 4.5.1 of Hou, Wang and Yang, as numbers

## Motivation

Section 4.5.1 of arXiv:2509.25116v3 (pp. 42-43) lists the bounds (4.65) to (4.87) that the
computation certifies, and Sections 4.5.2 and 4.5.3 derive everything else from them by
arithmetic. Which numbers does that arithmetic take as given, and what does it assume about them?

## The idea

The arithmetic never looks at a field. It sees the value of each certified quantity, a real
number, and the printed bound of that value. So we collect the values in records and the printed
bounds in one proposition per record. The paper has two families, with superscripts `U` and `v`,
and both use the same eight constants of the finite-rank approximation of Section 4.2. Hence
three records: `FamilyInputs` for the eight shared ones, `ProfileInputs` for the profile, which
adds the three numbers behind `M₃`, and `EigenpairInputs` for the eigenpair, which adds the
approximate eigenvalue, the two sup norms of `v̄`, `Θ_F`, `M₅` and `Θ_s`.

The two families share the computation of `M₁` and `M₂` from (4.20). We do it once, for a
family with any bound `k₆` of `K₆` and any bound `θ_r` of `Θ_r`, and (4.88), (4.89), (4.104) and
(4.105) are its four instances.

The numbers that the paper chooses and does not certify are definitions: the weights
`η₁ = 0.1909` and `η₂ = 0.005`, and the residual bounds `ε_U = 4.97·10⁻⁶` and
`ε_v = 4.81·10⁻⁶` of Assumption 1.

## Main results

* `eta1`, `eta2`, `epsU`, `epsV`: the chosen numbers of (4.71), (4.12), (4.65), (4.66).
* `FamilyInputs`, `ProfileInputs`, `EigenpairInputs`: the values, as records of real numbers.
* `FamilyInputs.Certified`, `ProfileInputs.Certified`, `EigenpairInputs.Certified`: the printed
  bounds (4.67) to (4.69) and (4.72) to (4.87) and `Θ_s ≤ 33.6` (p. 46), with the signs that the
  arithmetic uses.
* `FamilyInputs.Certified.M1_le`, `FamilyInputs.Certified.M2_le` (scope: all inputs within the
  bounds, both families): `M₁ ≤ 4.47 · 0.1024 + k₆ / (1 - 2.8·10⁻⁷)²` and
  `M₂ ≤ 0.005 m + 2.8·10⁻⁷ · 4.47 + θ_r` for `M₁ ≤ m`.
* `ProfileInputs.printed_certified`, `EigenpairInputs.printed_certified` (scope: one example):
  the records whose values are the printed bounds satisfy them, so the hypotheses of the two
  later modules can be met.

## Relations

`Profile.lean` proves (4.88) to (4.96) for every `ProfileInputs` with `Certified`, and
`Eigenpair.lean` proves (4.97) to (4.110) for every pair of certified records. The formulas are
those of `Defs.lean`.

## What stays open

Three inputs of Section 4.5.1 are not numbers and are not in these records: the residual bounds
`‖E^U‖ ≤ ε_U` and `‖E^v‖ ≤ ε_v` of (4.65) and (4.66), the positivity (4.70) of `Q` and the
compensation inequality (4.71). They are hypotheses of the analysis, not of the arithmetic. That
the values of the November data of the authors satisfy `Certified` is what the certificates of
Section 4.5.1 have to prove; no certificate is in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact

/-! ## The chosen numbers of Section 4.5.1 -/

/-- The compensation weight `η₁ = 0.1909` of (4.71), p. 42. -/
noncomputable def eta1 : ℝ := 1909 / 10000

/-- The weight `η₂ = 0.005` of the energy inner product on the ball ((4.12), p. 31). -/
noncomputable def eta2 : ℝ := 5 / 1000

/-- The bound `ε_U = 4.97·10⁻⁶` of the residual of the approximate profile ((4.65), p. 42). -/
noncomputable def epsU : ℝ := 497 / 10 ^ 8

/-- The bound `ε_v = 4.81·10⁻⁶` of the residual of the approximate eigenpair ((4.66), p. 42). -/
noncomputable def epsV : ℝ := 481 / 10 ^ 8

/-! ## The constants of one family -/

/-- The values of the constants of the finite-rank approximation of Section 4.2 for one family,
`U` or `v`. -/
structure FamilyInputs where
  /-- `‖λ_max(Q)‖_{L^∞}`, the largest eigenvalue of the compensation matrix ((4.72)). -/
  lamQ : ℝ
  /-- The supremum of `‖u‖²_{L²(Ω)} / ‖u‖²_{H¹(Ω),η₂}` over the `u` orthogonal to the spectral
  space `V_N` ((4.73)). -/
  tail : ℝ
  /-- The constant `K₆` of (4.19) on the `Q`-orthogonal complement of the retained modes. -/
  K₆ : ℝ
  /-- The Gram defect `ε₃` of Lemma 1 ((4.16)). -/
  ε₃ : ℝ
  /-- The angle `ε₄` of Lemma 2. -/
  ε₄ : ℝ
  /-- The residual constant `Θ_r` of Lemma 3. -/
  Θr : ℝ
  /-- The norm `Θ_φ = ‖G‖` of the finite-rank map ((4.21)). -/
  Θφ : ℝ
  /-- The norm `Θ_∇φ = ‖∇G‖` of the gradient of the finite-rank map ((4.21)). -/
  Θdφ : ℝ

namespace FamilyInputs

variable (c : FamilyInputs)

/-- The tail constant `K₅ = ‖λ_max(Q)‖_∞ · sup ‖u‖² / ‖u‖²_{H¹,η₂}` of (4.17), p. 32. -/
noncomputable def K5 : ℝ := c.lamQ * c.tail

/-- The gradient constant `M₁` of the family ((4.20)). -/
noncomputable def M1 : ℝ := Exact.M1 c.K5 c.K₆ c.ε₄

/-- The mass constant `M₂` of the family ((4.20)), with `η₂ = 0.005`. -/
noncomputable def M2 : ℝ := Exact.M2 eta2 c.M1 c.ε₃ c.lamQ c.Θr

/-- The bounds of Section 4.5.1 on the constants of one family (p. 43). The four bounds that
differ between the two families are parameters: `k₆` for `K₆` ((4.74), (4.75)), `θr` for `Θ_r`
((4.77), (4.78)), `θφ` for `Θ_φ` ((4.79), (4.81)) and `θdφ` for `Θ_∇φ` ((4.80), (4.82)). The
three sign conditions hold for every norm. -/
structure Certified (k₆ θr θφ θdφ : ℝ) : Prop where
  /-- A largest eigenvalue of a positive semidefinite matrix is nonnegative. -/
  lamQ_nonneg : 0 ≤ c.lamQ
  /-- (4.72): `‖λ_max(Q)‖_∞ ≤ 4.47`. -/
  lamQ_le : c.lamQ ≤ 447 / 100
  /-- (4.73): the tail ratio is at most `0.1024`. -/
  tail_le : c.tail ≤ 1024 / 10000
  /-- (4.74), (4.75): `K₆ ≤ k₆`. -/
  K₆_le : c.K₆ ≤ k₆
  /-- (4.76): `ε₃ ≤ 2.8·10⁻⁷`. -/
  ε₃_le : c.ε₃ ≤ 28 / 10 ^ 8
  /-- (4.76): `ε₄ ≤ 2.8·10⁻⁷`. -/
  ε₄_le : c.ε₄ ≤ 28 / 10 ^ 8
  /-- (4.77), (4.78): `Θ_r ≤ θr`. -/
  Θr_le : c.Θr ≤ θr
  /-- An operator norm is nonnegative. -/
  Θφ_nonneg : 0 ≤ c.Θφ
  /-- (4.79), (4.81): `Θ_φ ≤ θφ`. -/
  Θφ_le : c.Θφ ≤ θφ
  /-- An operator norm is nonnegative. -/
  Θdφ_nonneg : 0 ≤ c.Θdφ
  /-- (4.80), (4.82): `Θ_∇φ ≤ θdφ`. -/
  Θdφ_le : c.Θdφ ≤ θdφ

variable {c} {k₆ θr θφ θdφ : ℝ}

/-- `K₅ ≤ 4.47 · 0.1024`, the first term of (4.88) and of (4.104). -/
theorem Certified.K5_le (h : c.Certified k₆ θr θφ θdφ) : c.K5 ≤ 447 / 100 * (1024 / 10000) :=
  (mul_le_mul_of_nonneg_left h.tail_le h.lamQ_nonneg).trans
    (mul_le_mul_of_nonneg_right h.lamQ_le (by norm_num))

/-- **The gradient constant of a family**: `M₁ ≤ 4.47 · 0.1024 + k₆ / (1 - 2.8·10⁻⁷)²` for
every family within the printed bounds, where `k₆ ≥ 0` bounds `K₆`. This is the first step of
(4.88) and of (4.104), by the monotonicity of `M₁`. -/
theorem Certified.M1_le (h : c.Certified k₆ θr θφ θdφ) (hk : 0 ≤ k₆) :
    c.M1 ≤ 447 / 100 * (1024 / 10000) + k₆ / (1 - 28 / 10 ^ 8) ^ 2 :=
  M1_le_M1 h.K5_le h.K₆_le hk h.ε₄_le (by norm_num)

/-- **The mass constant of a family**: `M₂ ≤ 0.005 m + 2.8·10⁻⁷ · 4.47 + θr` for every family
within the printed bounds and every bound `m` of its `M₁`. This is the first step of (4.89) and
of (4.105). -/
theorem Certified.M2_le (h : c.Certified k₆ θr θφ θdφ) {m : ℝ} (hm : c.M1 ≤ m) :
    c.M2 ≤ 5 / 1000 * m + 28 / 10 ^ 8 * (447 / 100) + θr :=
  le_of_le_of_eq (M2_le_M2 (by norm_num [eta2]) hm h.ε₃_le (by norm_num) h.lamQ_nonneg h.lamQ_le
    h.Θr_le) (by rw [Exact.M2, eta2])

end FamilyInputs

/-! ## The profile -/

/-- The values that Section 4.5.1 certifies for the profile: the constants of the family `U` and
the three numbers behind the nonlinear constant `M₃` of (4.33). -/
structure ProfileInputs extends FamilyInputs where
  /-- The coefficient bound `Θ_Q` of (4.32). -/
  ΘQ : ℝ
  /-- The root of `∑ᵢⱼ ‖φᵢ · ∇φⱼ‖²_{L²}` of (4.85). -/
  I : ℝ
  /-- The root of `∑ⱼ ‖∇φⱼ‖²_{L^∞}` of (4.86). -/
  G : ℝ

/-- The bounds of Section 4.5.1 for the profile (p. 43): (4.72) to (4.74), (4.76), (4.77),
(4.79), (4.80) for the family, and (4.84) to (4.86). -/
structure ProfileInputs.Certified (s : ProfileInputs) : Prop
    extends s.toFamilyInputs.Certified (449 / 1000) (454 / 10 ^ 6) (429 / 100) (48 / 10) where
  /-- A supremum of sums of squares is nonnegative. -/
  ΘQ_nonneg : 0 ≤ s.ΘQ
  /-- (4.84): `Θ_Q ≤ 5.25`. -/
  ΘQ_le : s.ΘQ ≤ 525 / 100
  /-- (4.85): the interaction aggregate is at most `0.68`. -/
  I_le : s.I ≤ 68 / 100
  /-- (4.86): the gradient aggregate is at most `0.37`. -/
  G_le : s.G ≤ 37 / 100

/-- The profile inputs whose values are the printed bounds. -/
noncomputable def ProfileInputs.printed : ProfileInputs where
  lamQ := 447 / 100
  tail := 1024 / 10000
  K₆ := 449 / 1000
  ε₃ := 28 / 10 ^ 8
  ε₄ := 28 / 10 ^ 8
  Θr := 454 / 10 ^ 6
  Θφ := 429 / 100
  Θdφ := 48 / 10
  ΘQ := 525 / 100
  I := 68 / 100
  G := 37 / 100

/-- The printed bounds satisfy themselves: the hypothesis `ProfileInputs.Certified` can be met
(one example). -/
theorem ProfileInputs.printed_certified : ProfileInputs.printed.Certified := by
  (repeat' constructor) <;> norm_num [ProfileInputs.printed]

/-! ## The eigenpair -/

/-- The values that Section 4.5.1 certifies for the eigenpair: the constants of the family `v`,
the approximate eigenvalue, the two sup norms of `v̄` and the three constants of Section 4.4. -/
structure EigenpairInputs extends FamilyInputs where
  /-- The approximate eigenvalue `λ̄` of Assumption 1. -/
  lam : ℝ
  /-- `‖v̄‖_{L^∞}`. -/
  vSup : ℝ
  /-- `‖∇v̄‖_{L^∞}`. -/
  dvSup : ℝ
  /-- The mixed constant `Θ_F` of (4.57), from the profile fields and `v̄`. -/
  ΘF : ℝ
  /-- The constant `M₅` of the eigenvalue functional ((4.51)). -/
  M₅ : ℝ
  /-- `Θ_s = 1 + ‖(G^v + (G^v)*)/2‖`: one plus the norm of the symmetric part of the
  finite-rank map (p. 40). -/
  Θs : ℝ

/-- The bounds of Section 4.5.1 for the eigenpair (pp. 42-43, 46): (4.67) to (4.69), (4.72),
(4.73), (4.75), (4.76), (4.78), (4.81) to (4.83), (4.87) and `Θ_s ≤ 33.6`. -/
structure EigenpairInputs.Certified (t : EigenpairInputs) : Prop
    extends t.toFamilyInputs.Certified (445 / 1000) (27 / 1000) (521 / 10) (456 / 10) where
  /-- (4.67): `λ̄ ≤ -0.1131`. -/
  lam_le : t.lam ≤ -(1131 / 10000)
  /-- A sup norm is nonnegative. -/
  vSup_nonneg : 0 ≤ t.vSup
  /-- (4.68): `‖v̄‖_∞ ≤ 0.0319`. -/
  vSup_le : t.vSup ≤ 319 / 10000
  /-- A sup norm is nonnegative. -/
  dvSup_nonneg : 0 ≤ t.dvSup
  /-- (4.69): `‖∇v̄‖_∞ ≤ 0.0432`. -/
  dvSup_le : t.dvSup ≤ 432 / 10000
  /-- An operator norm is nonnegative. -/
  ΘF_nonneg : 0 ≤ t.ΘF
  /-- (4.83): `Θ_F ≤ 0.0638`. -/
  ΘF_le : t.ΘF ≤ 638 / 10000
  /-- (4.87): `M₅ ≤ 15`. -/
  M₅_le : t.M₅ ≤ 15
  /-- An operator norm is nonnegative. -/
  Θs_nonneg : 0 ≤ t.Θs
  /-- p. 46: `Θ_s ≤ 33.6`. -/
  Θs_le : t.Θs ≤ 336 / 10

/-- The eigenpair inputs whose values are the printed bounds. -/
noncomputable def EigenpairInputs.printed : EigenpairInputs where
  lamQ := 447 / 100
  tail := 1024 / 10000
  K₆ := 445 / 1000
  ε₃ := 28 / 10 ^ 8
  ε₄ := 28 / 10 ^ 8
  Θr := 27 / 1000
  Θφ := 521 / 10
  Θdφ := 456 / 10
  lam := -(1131 / 10000)
  vSup := 319 / 10000
  dvSup := 432 / 10000
  ΘF := 638 / 10000
  M₅ := 15
  Θs := 336 / 10

/-- The printed bounds satisfy themselves: the hypothesis `EigenpairInputs.Certified` can be met
(one example). -/
theorem EigenpairInputs.printed_certified : EigenpairInputs.printed.Certified := by
  (repeat' constructor) <;> norm_num [EigenpairInputs.printed]

end NavierStokes.Nonuniqueness.Exact
