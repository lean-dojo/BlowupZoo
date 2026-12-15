/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Certificates
public import BoussinesqBlowup.Boundary.Interfaces.StrainBudget
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The scalar inequalities are consistent

## Motivation

Can the ten scalar inequalities hold together, those of Part I, Appendix D.1.3 (two for the
Taylor coefficients, two for the nonlinear modes (5.84), the three of (D.17) and the one for
`c_ω(ω)`), the margin `λ > 0`, which the papers print with no value ("for some `λ > 0`" in (D.6)
and (D.16)), and `c̄_ω + 100 E_* < 0`, which they use without displaying it, with the weights and
scales fixed as in the paper (question `bb-assumed` of the site)? They are
hypotheses of the blowup theorems. If they contradicted each other, the theorems would be true
and empty.

## The idea

The scalar inequalities see a profile only through seven numbers (`ScalarData`): three rates, two
mixed derivatives of the profile at the origin and two jets of its residual. So their
consistency is a finite computation. We take the two rates that Part I prints for the computed
profile, `c̄_l ≈ 3.00649798` and `c̄_ω ≈ -1.02942517`, the stability rate `λ = 1/100`, small
residual jets, and budgets with room to spare, and check every inequality with rational
arithmetic.

## Main results

* `scalarWitness`, `scalarWitnessBudget`: the numbers and the budgets (one example).
* `scalarInequalities_scalarWitness`: the ten inequalities hold for them (one example).
* `exists_scalarInequalities`: so the system has a solution (an existence statement).
* `nonlinearModes_of_printed`: the right-hand comparisons of Part I (5.84),
  `μ₈ μ₆ E_*² + |∂_xy F̄₁(0)| < 400 E_*²` and `μ₇ μ₆ E_*² + |∂_xy F̄₂(0)| < 800 E_*²`, imply the
  two nonlinear-mode fields for every budget with `γ₀ ≥ 400 E_*` and `γ₁ ≥ 800 E_*`, the
  coefficients `5 μ₆`, `10 μ₆` of the bootstrap bound (5.83) included (a two-row implication).
* `nonlinearModes_iff_printed`: for `γ = (400 E_*, 800 E_*)`, the constants `cᵢ` of (5.89) that
  these comparisons give, the two fields are the comparisons themselves. The witness budget
  takes these coefficients.
* `finiteRank_le_of_printed`: with the strain damping `λ̄_{c_ω}` that Part I, Section 5.6.2 fixes,
  the field `StrainBounds.finiteRank_le` holds if the budget dominates the bound of `N_{Ŵ₂,ode}`
  printed on p. 157.

## Relations

`ScalarCertificates P rate strainDamping b` is `ScalarInequalities P.scalarData rate strainDamping
b`, a field of `NumericalBounds`. `StrainBounds` is in `Interfaces/StrainBudget.lean`. This module
does not show that the numbers of a profile satisfy the inequalities: the mixed derivatives, the
residual jets and the strain budgets of the witness are chosen, not computed from a profile.

## What stays open

The inequalities for the numbers of the profile of Chen and Hou: they are hypotheses of the
theorems. The four strain inequalities also involve budgets that rest on the approximate
space-time solutions.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- Seven numbers for the consistency check: the rates `c̄_l = 3.00649798` and
`c̄_ω = -1.02942517`, the rounded values that Part I prints in (2.14), with `c̄_ω^N = c̄_ω` chosen,
mixed derivatives `1/10` and residual jets `10⁻⁹`. The last four are chosen, not computed from a
profile. -/
def scalarWitness : ScalarData where
  spatialRate := 300649798 / 100000000
  vorticityRate := -(102942517 / 100000000)
  numericalVorticityRate := -(102942517 / 100000000)
  vorticityMixed := 1 / 10
  etaMixed := 1 / 10
  residualOmega := 1 / 1000000000
  residualEta := 1 / 1000000000

/-- Budgets for the consistency check: every strain budget equal to `E_*` and the coefficients
`γ = (1/500, 1/250) = (400 E_*, 800 E_*)` of the nonlinear modes, those of Part I (5.84). -/
def scalarWitnessBudget : ScalarBudget where
  strainLinear := fun _ ↦ 5 / 1000000
  strainNonlinear := fun _ ↦ 5 / 1000000
  strainFiniteRank := 5 / 1000000
  nonlinearMode := ![1 / 500, 1 / 250]

/-- **The scalar inequalities hold for the witness**, at the stability rate `λ = 1/100` and the
strain damping `-1`: a finite computation with rational numbers. It shows that the ten
inequalities do not contradict each other for the printed rates. -/
theorem scalarInequalities_scalarWitness :
    ScalarInequalities scalarWitness (1 / 100) (-1) scalarWitnessBudget where
  rate_pos := by norm_num
  vorticityRate_add_lt := by norm_num [scalarWitness, energyThreshold]
  taylor_omega := by norm_num [scalarWitness, energyThreshold, scalarScale]
  taylor_theta := by norm_num [scalarWitness, energyThreshold, scalarScale]
  nonlinearMode_omega := by
    norm_num [scalarWitness, scalarWitnessBudget, energyThreshold, scalarScale]
  nonlinearMode_theta := by
    norm_num [scalarWitness, scalarWitnessBudget, energyThreshold, scalarScale]
  strain_omega_cutoff := by
    norm_num [scalarWitness, scalarWitnessBudget, energyThreshold, scalarScale]
  strain_eta_cutoff := by
    norm_num [scalarWitness, scalarWitnessBudget, energyThreshold, scalarScale]
  strain_eta := by norm_num [scalarWitness, scalarWitnessBudget, energyThreshold, scalarScale]
  strain_omega := by norm_num [scalarWitness, scalarWitnessBudget, energyThreshold, scalarScale]

/-- **The scalar inequalities are consistent**: some numbers, rate, strain damping and budgets
satisfy all of them. -/
theorem exists_scalarInequalities :
    ∃ (n : ScalarData) (rate strainDamping : ℝ) (b : ScalarBudget),
      ScalarInequalities n rate strainDamping b :=
  ⟨_, _, _, _, scalarInequalities_scalarWitness⟩

/-- **The nonlinear modes as printed**, Part I (5.84): the right-hand comparisons of (5.84),
`μ₈ μ₆ E_*² + |∂_xy F̄₁(0)| < 400 E_*²` and `μ₇ μ₆ E_*² + |∂_xy F̄₂(0)| < 800 E_*²`, repeated in
Appendix D.1.3, give the two fields `nonlinearMode_omega` and `nonlinearMode_theta` of
`ScalarInequalities` for every budget whose coefficients are at least `γ = (400 E_*, 800 E_*)`.
That includes the coefficients `5 μ₆` and `10 μ₆` of the bootstrap bound (5.83), which are larger
since `E_* = 5 · 10⁻⁶`, and `γ = (400 E_*, 800 E_*)` itself, the constants `cᵢ` of (5.89) that
these comparisons give, for which the fields are the comparisons themselves
(`nonlinearModes_iff_printed`). The left-hand inequality of (5.84), for the state, is not a
statement about `ScalarData`; it is proved from the energy estimate (`NonlinearModes`). Besides
the scalar rows, the coefficients enter the Boussinesq certificates through
`NumericalBounds.coefficient_ge`, and the Euler bootstrap through the bounds
`ScalarBudget.nonlinearModeBound`. -/
theorem nonlinearModes_of_printed {n : ScalarData} {b : ScalarBudget}
    (hb : ∀ k, ![400, 800] k * (energyThreshold : ℝ) ≤ b.nonlinearMode k)
    (h₁ : scalarScale 5 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 + |n.residualOmega| <
      400 * (energyThreshold : ℝ) ^ 2)
    (h₂ : scalarScale 4 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 + |n.residualEta| <
      800 * (energyThreshold : ℝ) ^ 2) :
    (scalarScale 5 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 + |n.residualOmega| <
        b.nonlinearMode 0 * energyThreshold) ∧
      (scalarScale 4 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 + |n.residualEta| <
        b.nonlinearMode 1 * energyThreshold) := by
  have hE : (0 : ℝ) ≤ energyThreshold := energyThreshold_pos.le
  have h0 : 400 * (energyThreshold : ℝ) * energyThreshold ≤ b.nonlinearMode 0 * energyThreshold :=
    mul_le_mul_of_nonneg_right (by simpa using hb 0) hE
  have h1 : 800 * (energyThreshold : ℝ) * energyThreshold ≤ b.nonlinearMode 1 * energyThreshold :=
    mul_le_mul_of_nonneg_right (by simpa using hb 1) hE
  constructor <;> nlinarith

/-- **The nonlinear-mode fields are Part I (5.84)** for the coefficients `γ = (400 E_*, 800 E_*)`,
those that (5.84) gives for the nonlinear modes in (5.89): with them the fields
`nonlinearMode_omega` and `nonlinearMode_theta` of `ScalarInequalities` hold exactly when
`μ₈ μ₆ E_*² + |∂_xy F̄₁(0)| < 400 E_*²` and `μ₇ μ₆ E_*² + |∂_xy F̄₂(0)| < 800 E_*²`. -/
theorem nonlinearModes_iff_printed {n : ScalarData} {b : ScalarBudget}
    (hb : ∀ k, b.nonlinearMode k = ![400, 800] k * energyThreshold) :
    ((scalarScale 5 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 + |n.residualOmega| <
        b.nonlinearMode 0 * energyThreshold) ∧
      (scalarScale 4 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 + |n.residualEta| <
        b.nonlinearMode 1 * energyThreshold)) ↔
    (scalarScale 5 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 + |n.residualOmega| <
        400 * (energyThreshold : ℝ) ^ 2) ∧
      (scalarScale 4 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 + |n.residualEta| <
        800 * (energyThreshold : ℝ) ^ 2) := by
  have h0 : b.nonlinearMode 0 * energyThreshold = 400 * (energyThreshold : ℝ) ^ 2 := by
    rw [hb 0]; simp; ring
  have h1 : b.nonlinearMode 1 * energyThreshold = 800 * (energyThreshold : ℝ) ^ 2 := by
    rw [hb 1]; simp; ring
  rw [h0, h1]

/-- **The strain damping as printed**, Part I, Section 5.6.2: with `b₁ = c_ω(ω₁)` (5.76), the
rewrite `c̄_ω c_ω(ω₁) + c_ω(F̂_{1,1}(0)) b₁ = λ̄_{c_ω} c_ω(ω₁)` uses the damping
`λ̄_{c_ω} = c̄_ω + c_ω(F̂_{1,1}(0))` that (5.78) defines, with `c̄_ω^N` for `c̄_ω` in the
system (5.104) that the bootstrap uses (Section 5.8); `F̂_1` is the strain mode `.inl none`.
For this damping the difference term of `StrainBounds.finiteRank_le` vanishes, and the field
holds if the budget `N_{Ŵ₂,ode}` dominates the bound that Appendix D.1.3 prints on p. 157,
with `|aᵢ| ≤ cᵢ E_*` ((5.89), p. 84, used on p. 158), in the form of the budgets of
`SpaceTimeBudget`: the initial values of the modes other than the strain mode, the jumps at the
stopping times and the integrals over all times. That the budget dominates this sum is the
hypothesis `h`, a check of numbers. -/
theorem finiteRank_le_of_printed {P : FrozenProfile} {D : FiniteRankData} {strainDamping : ℝ}
    {b : ScalarBudget} {st : SpaceTimeBudget D}
    (hd : strainDamping =
      P.numericalVorticityRate + strainAtOrigin (D.solution (.inl none) 0).omega)
    (h : energyThreshold * (∑ m ∈ Finset.univ.erase (.inl none),
        st.coefficient m * st.strainInitial m +
      ∑ m, st.coefficient m * (st.strainJump m + st.strainDefect m)) ≤ b.strainFiniteRank) :
    energyThreshold * (∑ m ∈ Finset.univ.erase (.inl none),
        st.coefficient m * st.strainInitial m +
      ∑ m, st.coefficient m * (st.strainJump m + st.strainDefect m) +
      vorticityStrainScale * |P.numericalVorticityRate +
        strainAtOrigin (D.solution (.inl none) 0).omega - strainDamping|) ≤
      b.strainFiniteRank := by
  simpa [hd] using h

end Boussinesq.BoundaryBlowup
