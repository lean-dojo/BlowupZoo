/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.Bootstrap
public import BoussinesqBlowup.Boundary.Stability.BudgetNonneg
public import BoussinesqBlowup.Boundary.Stability.NonlinearModes

/-!
# The strict margins of the Boussinesq bootstrap

## Motivation

With how much room do the inequalities of the Boussinesq bootstrap hold, so that estimates that
differ from them by a small amount still close? This module names the two margins `ε₀` and `ε₁`
of the certificate bundle and states the inequalities with them (step 4 of the outline, the
bootstrap; the results are used by the bootstrap of 3D Euler, which is a perturbation of this
one; question `bb-steps`).

## The idea

Chen and Hou extend the stability of 2D Boussinesq to 3D Euler (Part I, Section 6.5) by the
remark that "the energy estimates for 2D Boussinesq satisfy the nonlinear stability conditions
(A.11) with `ε₀ > 0`, and the second inequalities in (5.83) are strict with a gap `ε₁ > 0`": any
perturbation of the estimates by less than these margins keeps the bootstrap closed.

The margin `ε₀`. Lemma A.2 asks, for every component of `E₄` with damping `d` and budget `H` of
its forcing, that `H ≤ M` and `H ≤ d E_* - ε₀` (A.11). Here `ε₀ = λ E_*`. The margin is uniform
over the quadrant and the pairs because the final inequalities (D.4), (D.6), (D.10), (D.16) and
the scalar inequalities are hypotheses with one rate `λ > 0` at every point and pair.

The relaxation. With the common bound `M` of the budgets the margin also absorbs a relative
relaxation of the nonlinear tables. Each budget is a nonnegative part that is not relaxed plus a
nonlinear part `N`. If `N` is multiplied by `s ≥ 1`, the budget grows by `(s - 1) N`, which is at
most `(s - 1) M` because `N` is at most the budget. That is the form of the budgets a forcing
meets when the coefficients of the modes exceed their budgets by a relative amount, as those of
3D Euler do by `O(δ)`, once the forcing has been bounded by the relaxed tables. So a forcing
within the relaxed budgets is within the budgets of the bundle up to the error `(s - 1) M`, which
is below the margin `ε₀` for `s` close to one.

The gap `ε₁`. The coefficients `a_nl,k(W)` of the nonlinear modes have the text bounds
`(5, 10, 10)ₖ μ₆ E_*` of (5.82), which the Euler bootstrap (6.91) uses. Under the bootstrap
assumption they are at most the sharp products `μ₈ μ₆ E_*² + |∂_xy F̄₁(0)|` and
`μ₇ μ₆ E_*² + |∂_xy F̄₂(0)|`. The gap `ε₁` is the smaller of the two differences
`5 μ₆ E_* - (μ₈ μ₆ E_*² + |∂_xy F̄₁(0)|)` and `10 μ₆ E_* - (μ₇ μ₆ E_*² + |∂_xy F̄₂(0)|)`; the third
nonlinear mode has the bound and the gap of the second one, since `ξ_xx(0) = η_xy(0)`. The gap is
positive because the coefficients `γ_k` of the scalar inequalities bound the sharp products and
are within the text bounds. A quantity within less than `ε₁` of `a_nl,k(W)` then stays within the
text bound, which is the form in which Part I (6.91) is improved.

## Main results

* `Budgets.stabilityMargin B = λ E_*`: the margin `ε₀` of (A.11) in the bootstrap of the bundle
  (`FrozenProfile.Spec.energy₄_lt_of_isBootstrapState`) (construction).
  `Certificates.stabilityMargin_pos`: it is positive, by the scalar inequalities (all profiles,
  data and budgets with the bundle `Certificates P D B`).
* `Certificates.componentBudget_le`: (A.11) for the tables of the bundle, without any state: the
  budget of every component of `E₄` is at most the common bound and at most
  `damping · E_* - ε₀` (all bundles, all components and all points of their domains).
* `Budgets.scaleNonlinear B s`: the budgets with the nonlinear tables of (D.3), (D.5), (D.9),
  (D.14)-(D.15) and the nonlinear strain budgets `N_k`, `N_{Ŵ₂,ode}` multiplied by `s`, auxiliary
  budgets for a forcing that has been bounded by the tables relaxed by `s` (construction, from
  `StabilityTables.scaleNonlinear` and `ScalarBudget.scaleNonlinear`).
* `Certificates.componentBudget_scaleNonlinear_le_add`: for `s ≥ 1` the relaxed budget of every
  component exceeds the budget by at most `(s - 1) M`, `M = budgetBound`, because the unscaled
  part of each budget is nonnegative and the budgets are at most `M` (all bundles, components,
  points of the domains and `s ≥ 1`).
* `Certificates.le_componentBudget_add_of_le_scaleNonlinear`: a forcing bound by the relaxed
  budget gives one by the budget of the bundle, with the error `(s - 1) M` (the same scope).
* `Certificates.strainNonlinear_le_mul_budgetBound`: the nonlinear strain budgets are at most
  their scale times `M`, the form for the strain forcings (all bundles).
* `nonlinearModeBound k = (5, 10, 10)ₖ μ₆ E_*`, the text bounds of (5.82), and
  `FrozenProfile.nonlinearModeGap P = ε₁`, the smaller of the two gaps with the sharp products
  (constructions). `ScalarCertificates.nonlinearModeGap_pos`: the gap is positive (all profiles,
  rates and budgets with the scalar inequalities).
* `FrozenProfile.abs_nonlinearFunctional_le_sub_gap`: under the scalar bounds of `E₄ ≤ E_*`,
  `|a_nl,k(W)| ≤ (5, 10, 10)ₖ μ₆ E_* - ε₁` (all profiles and all states with these bounds,
  `ξ_xx(0) = η_xy(0)` and `∂_xx F̄₃(0) = ∂_xy F̄₂(0)`).

## Relations

The dampings `FrozenProfile.componentDamping`, the budgets `FrozenProfile.componentBudget`, their
common bound `FrozenProfile.budgetBound` and the bootstrap
`FrozenProfile.Spec.energy₄_lt_of_isBootstrapState` are in `Stability/Bootstrap.lean`. That
theorem proves the two inequalities of (A.11) inside its proof and does not use this module.
`Certificates.componentBudget_le` puts together the final inequalities on the whole quadrant
(`Certificates.inequality` in `Stability/FarFieldGlue.lean`), their two-point forms
`FrozenProfile.holderBudget_le` and `FrozenProfile.holderBudget_le_offDiagonalBound`
(`Stability/HolderEstimate.lean`) and the scalar form `FrozenProfile.scalarBudget_le`
(`Stability/ScalarComponents.lean`). The unscaled parts of the budgets are nonnegative by
`Certificates.linearDecay_nonneg` and its companions (`Stability/BudgetNonneg.lean`) and by the
field `StrainBounds.strainLinear_nonneg`. The gap uses the fields `nonlinearMode_omega`,
`nonlinearMode_theta` and `nonlinearMode_le` of `ScalarInequalities`
(`Interfaces/Certificates.lean`). The bound by the sharp products themselves is
`abs_nonlinearFunctional_le_of_scalar` in `Stability/NonlinearModes.lean`.

`Certificates.le_componentBudget_add_of_le_scaleNonlinear` is a corollary of
`Certificates.componentBudget_scaleNonlinear_le_add`.

The users are the relaxed tables and the bootstrap of 3D Euler. `Stability/RelaxedTables.lean`
states the certificates of the nonlinear tables for relaxed budgets, with the stability tables of
`Budgets.scaleNonlinear`. `Euler.BoundaryBlowup.modifiedEnergy₄_lt_of_certificates` in
`EulerBlowup/Boundary/Stability/Bootstrap.lean` closes the Euler bootstrap with
`Certificates.componentBudget_le` and `FrozenProfile.abs_nonlinearFunctional_le_sub_gap`.
`EulerBlowup/Boundary/Stability/NonlinearStability.lean` chooses the parameters of (6.112) below
the two margins, with `Certificates.stabilityMargin_pos` and
`ScalarCertificates.nonlinearModeGap_pos`.
`EulerBlowup/Boundary/Stability/OnePointBounds.lean`,
`EulerBlowup/Boundary/Stability/PlanarTables.lean` and
`EulerBlowup/Boundary/Stability/FarXiForcing.lean` compare the Euler forcings with the relaxed
budgets, and `EulerBlowup/Boundary/Stability/StrainForcingEstimate.lean` uses
`Certificates.strainNonlinear_le_mul_budgetBound`.

## What stays open

The inequalities behind the margins are hypotheses: the final inequalities with the rate `λ`
(the fields `box`, `farField`, `separatedPair` and `farPair` of `NumericalBounds`) and the scalar
inequalities (`NumericalBounds.scalar`). No value of `λ`, `ε₀`, `M` or `ε₁` is computed.
`Budgets.scaleNonlinear B s` does not satisfy the hypotheses of the bundle in general: the box
and far-field tables are those of `B`, so the gluing `FiniteRankData.Spec.stability_eq` is not
preserved. The comparison of a forcing with the relaxed tables is not proved here.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.83), (6.91), (6.112),
  Lemma A.2.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set
open scoped ENNReal

set_option linter.missingDocs true

/-! ### The margin `ε₀` of (A.11) -/

/-- The margin `ε₀ = λ E_*` of the hypotheses (A.11) of Lemma A.2 for the tables of the budgets. -/
def Budgets.stabilityMargin {D : FiniteRankData} (B : Budgets D) : ℝ :=
  B.rate * energyThreshold

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- The margin `ε₀` is positive: `λ > 0` is one of the scalar inequalities
(`ScalarInequalities.rate_pos`) and `E_* > 0`. -/
theorem Certificates.stabilityMargin_pos (C : Certificates P D B) : 0 < B.stabilityMargin :=
  mul_pos C.scalar.rate_pos (by norm_num [energyThreshold])

/-- The common bound of the budgets is nonnegative. -/
theorem FrozenProfile.budgetBound_nonneg : 0 ≤ P.budgetBound D B :=
  le_max_right _ _

/-- A table value below the off-diagonal bound, scaled by a factor in `[0, 1]`, is below the common
bound, which contains `0`. -/
private theorem mul_le_budgetBound {s v : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hv : v ≤ B.stability.offDiagonalBound) : s * v ≤ P.budgetBound D B := by
  rcases le_total 0 v with h | h
  · calc s * v ≤ 1 * v := mul_le_mul_of_nonneg_right hs1 h
      _ ≤ P.budgetBound D B := by
          rw [one_mul]; exact hv.trans FrozenProfile.offDiagonalBound_le_budgetBound
  · exact (mul_nonpos_of_nonneg_of_nonpos hs h).trans FrozenProfile.budgetBound_nonneg

/-- **(A.11) for the tables of the bundle.** For every component `c` of `E₄` and every point of
its domain, the budget is at most the common bound and at most `damping · E_* - ε₀`. No state is
involved: these are the final inequalities (D.4), (D.6), (D.10), (D.16) and the scalar
inequalities of Appendix D.1. The bootstrap of 3D Euler compares its forcings with these budgets
and charges its errors to the margin `ε₀`. Proof: for the weighted norms and the Hölder
seminorms the final inequality reads `budget ≤ -d̂ E_* - λ E_*` with the table `d̂` of the damping
coefficient, and `d̂` bounds the damping coefficient from above, so `-d̂` is at most the damping;
for the scalars the inequality is `FrozenProfile.scalarBudget_le`. The common bound contains the
bound `M` of the tables and the scalar budgets, and the couplings `√2/τ₁` and `μ_{g,i}` of the
axis and growing weights are at most one. -/
theorem Certificates.componentBudget_le (C : Certificates P D B) (c : EnergyComponent)
    {p : c.Point} (hp : p ∈ c.domain) (t : ℝ) :
    P.componentBudget D B c p t ≤ P.budgetBound D B ∧
      P.componentBudget D B c p t ≤
        P.componentDamping D B c p t * energyThreshold - B.stabilityMargin := by
  have hI := C.inequality
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  unfold Budgets.stabilityMargin
  cases c with
  | decay i =>
    simp only [FrozenProfile.componentBudget, FrozenProfile.componentDamping]
    refine ⟨(hI.bounded.1 i p hp).1.trans FrozenProfile.offDiagonalBound_le_budgetBound, ?_⟩
    have hd := hI.decay i p hp
    have hdd := hI.dampDecay_le i p hp
    nlinarith [mul_le_mul_of_nonneg_right hdd hE0]
  | axis =>
    simp only [FrozenProfile.componentBudget, FrozenProfile.componentDamping]
    have hs : (0 : ℝ) ≤ √2 / holderCoupling := div_nonneg (Real.sqrt_nonneg _)
      (by norm_num [holderCoupling])
    have hs1 : √2 / (holderCoupling : ℝ) ≤ 1 := by
      rw [div_le_one (by norm_num [holderCoupling])]
      have h : √2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      norm_num [holderCoupling]
      linarith
    refine ⟨mul_le_budgetBound hs hs1 (hI.bounded.2.1 p hp), ?_⟩
    have hd := hI.axis p hp
    have hdd := hI.dampAxis_le p hp
    nlinarith [mul_le_mul_of_nonneg_right hdd hE0]
  | grow i =>
    simp only [FrozenProfile.componentBudget, FrozenProfile.componentDamping]
    have hs : (0 : ℝ) ≤ growScale i := (EnergyComponent.scale_pos (.grow i)).le
    have hs1 : (growScale i : ℝ) ≤ 1 := by fin_cases i <;> norm_num [growScale]
    refine ⟨mul_le_budgetBound hs hs1 (hI.bounded.1 i p hp).2, ?_⟩
    have hd := hI.grow i p hp
    have hdd := hI.dampGrow_le i p hp
    nlinarith [mul_le_mul_of_nonneg_right hdd hE0]
  | holder i =>
    obtain ⟨hx, hz, hxz⟩ := hp
    exact ⟨(FrozenProfile.holderBudget_le_offDiagonalBound hI i hx hz hxz).trans
      FrozenProfile.offDiagonalBound_le_budgetBound, FrozenProfile.holderBudget_le hI i hx hz hxz⟩
  | scalar k =>
    exact ⟨FrozenProfile.scalarBudget_le_budgetBound k, P.scalarBudget_le C.scalar k⟩

/-! ### Relaxed nonlinear tables -/

/-- The tables with the nonlinear tables `NFᵢ(φᵢ)`, `NF₁(φ₄)`, `NFᵢ(φ_{g,i})` of (D.3), (D.5),
(D.9) and the nonlinear two-point tables of (D.14)-(D.15) multiplied by `s`; the damping tables,
the linear tables, the base points and the off-diagonal bound are those of `b`. -/
def StabilityTables.scaleNonlinear (b : StabilityTables) (s : ℝ) : StabilityTables :=
  { b with
    nonlinearDecay := fun i x ↦ s * b.nonlinearDecay i x
    nonlinearAxis := fun x ↦ s * b.nonlinearAxis x
    nonlinearGrow := fun i x ↦ s * b.nonlinearGrow i x
    nonlinearHolder := fun i x z ↦ s * b.nonlinearHolder i x z }

/-- The scalar budgets with the nonlinear strain budgets `N_k` and the finite-rank budget
`N_{Ŵ₂,ode}` multiplied by `s`; the linear budgets `Γ_k`, the coupling constants of (5.73a) and
the coefficients `γ_k` of the nonlinear modes are those of `b`. -/
def ScalarBudget.scaleNonlinear (b : ScalarBudget) (s : ℝ) : ScalarBudget :=
  { b with
    strainNonlinear := fun k ↦ s * b.strainNonlinear k
    strainFiniteRank := s * b.strainFiniteRank }

/-- The budgets with the nonlinear tables of the final inequalities and the nonlinear strain
budgets multiplied by `s` (`StabilityTables.scaleNonlinear`, `ScalarBudget.scaleNonlinear`):
auxiliary budgets for a forcing that has been bounded with the tables relaxed by `s`. When the
coefficients of the modes exceed the coefficient budgets `c_m E_*` by a relative amount, as those
of 3D Euler do by `O(δ)`, a comparison of the forcing with the relaxed tables (with `s` the square
of the relative bound for the tables quadratic in the coefficients) still has to be proved; this
transformation only records its outcome. These budgets need not satisfy the hypotheses of the
bundle: the box and far-field tables are those of `B`, so the gluing `stability_eq` is not
preserved in general. Their budgets exceed those of `B` by at most `(s - 1) M`
(`Certificates.componentBudget_scaleNonlinear_le_add`). The dampings of `B` and of
`B.scaleNonlinear s` coincide. -/
def Budgets.scaleNonlinear (B : Budgets D) (s : ℝ) : Budgets D :=
  { B with
    stability := B.stability.scaleNonlinear s
    scalar := B.scalar.scaleNonlinear s }

/-- A budget `c (L + s N)` with `c ≥ 0`, `L ≥ 0`, `s ≥ 1` and `c (L + N) ≤ M` exceeds
`c (L + N)` by at most `(s - 1) M`. -/
private theorem mul_add_mul_le {c L N M s : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (hs : 1 ≤ s)
    (hM : c * (L + N) ≤ M) : c * (L + s * N) ≤ c * (L + N) + (s - 1) * M := by
  have h1 : c * N ≤ M := by nlinarith [mul_nonneg hc hL]
  have h2 : (s - 1) * (c * N) ≤ (s - 1) * M := mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith

/-- A relaxed budget `r = b + (s - 1) N` with `N ≤ b ≤ M` and `s ≥ 1` is at most
`b + (s - 1) M`. -/
private theorem le_add_sub_one_mul {r b N M s : ℝ} (hs : 1 ≤ s) (hr : r = b + (s - 1) * N)
    (hN : N ≤ b) (hb : b ≤ M) : r ≤ b + (s - 1) * M := by
  rw [hr]
  have := mul_le_mul_of_nonneg_left (hN.trans hb) (by linarith : (0 : ℝ) ≤ s - 1)
  linarith

/-- **The relaxed budgets exceed the budgets by at most `(s - 1) M`.** For `s ≥ 1`, every
component and every point of its domain, the budget of `B.scaleNonlinear s` is at most the budget
of `B` plus `(s - 1) M`, `M = budgetBound`. Each budget is a nonnegative unscaled part plus the
part that `scaleNonlinear` multiplies by `s`: `L + NF` (scaled by `√2/τ₁` for the axis and by
`μ_{g,i}` for the growing weights) with `L ≥ 0` by the links; for the scalars `0, 1, 2, 3` the
unscaled parts `(Γ₀ + μ₅₂ E_*)/μ₅₁`, `Γ₁/μ₅₂`, `(Γ₃ + μ₆₂ E_*)/μ₆`, `Γ₂/μ₆₂` and the scaled parts
`N₀/μ₅₁`, `N₁/μ₅₂`, `(N₃ + N_{Ŵ₂,ode})/μ₆`, `N₂/μ₆₂`; the two Taylor budgets are unscaled. The
scaled part is then at most the budget, which is at most `M` (`Certificates.componentBudget_le`).
So a relative excess `s - 1` of the nonlinear tables costs the additive error `(s - 1) M` in
(A.11), a number fixed by the bundle. -/
theorem Certificates.componentBudget_scaleNonlinear_le_add (C : Certificates P D B)
    (c : EnergyComponent) {p : c.Point} (hp : p ∈ c.domain) (t : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    P.componentBudget D (B.scaleNonlinear s) c p t ≤
      P.componentBudget D B c p t + (s - 1) * P.budgetBound D B := by
  -- the budget of `B` is at most `M`
  have hb := (C.componentBudget_le c hp t).1
  have hM : 0 ≤ P.budgetBound D B := FrozenProfile.budgetBound_nonneg
  have hs1 : 0 ≤ s - 1 := by linarith
  -- in each case the budget is a nonnegative unscaled part plus the part multiplied by `s`
  cases c with
  | decay i =>
    simp only [FrozenProfile.componentBudget, Budgets.scaleNonlinear,
      StabilityTables.scaleNonlinear] at hb ⊢
    simpa using mul_add_mul_le (c := 1) (M := P.budgetBound D B) zero_le_one
      (C.linearDecay_nonneg i hp) hs (by rw [one_mul]; exact hb)
  | axis =>
    simp only [FrozenProfile.componentBudget, Budgets.scaleNonlinear,
      StabilityTables.scaleNonlinear] at hb ⊢
    exact mul_add_mul_le (div_nonneg (Real.sqrt_nonneg _) (by norm_num [holderCoupling]))
      (C.linearAxis_nonneg hp) hs hb
  | grow i =>
    simp only [FrozenProfile.componentBudget, Budgets.scaleNonlinear,
      StabilityTables.scaleNonlinear] at hb ⊢
    exact mul_add_mul_le (EnergyComponent.scale_pos (.grow i)).le
      (C.linearGrow_nonneg i hp) hs hb
  | holder i =>
    obtain ⟨hx, hz, hxz⟩ := hp
    simp only [FrozenProfile.componentBudget, Budgets.scaleNonlinear,
      StabilityTables.scaleNonlinear, StabilityTables.holderBudget] at hb ⊢
    split_ifs at hb ⊢ with h
    · simpa using mul_add_mul_le (c := 1) (M := P.budgetBound D B) zero_le_one
        (C.linearHolder_nonneg i hx hz h hxz) hs (by rw [one_mul]; exact hb)
    · simpa using mul_add_mul_le (c := 1) (M := P.budgetBound D B) zero_le_one
        (C.linearHolder_nonneg i hz hx (lt_of_not_ge h).le hxz.symm) hs
        (by rw [one_mul]; exact hb)
  | scalar k =>
    have hΓ := C.strain.strainLinear_nonneg
    have hμ : ∀ k, (0 : ℝ) ≤ scalarScale k := fun k ↦ by fin_cases k <;> norm_num [scalarScale]
    have hμE : ∀ k, (0 : ℝ) ≤ scalarScale k * energyThreshold := fun k ↦
      mul_nonneg (hμ k) (by norm_num [energyThreshold])
    simp only [FrozenProfile.componentBudget, Budgets.scaleNonlinear] at hb ⊢
    fin_cases k <;>
      simp only [FrozenProfile.scalarBudget, ScalarBudget.scaleNonlinear, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] at hb ⊢
    · exact le_add_sub_one_mul (N := B.scalar.strainNonlinear 0 / scalarScale 0) hs (by ring)
        (div_le_div_of_nonneg_right (by nlinarith [hΓ 0, hμE 1]) (hμ 0)) hb
    · exact le_add_sub_one_mul (N := B.scalar.strainNonlinear 1 / scalarScale 1) hs (by ring)
        (div_le_div_of_nonneg_right (by linarith [hΓ 1]) (hμ 1)) hb
    · exact le_add_sub_one_mul
        (N := (B.scalar.strainNonlinear 3 + B.scalar.strainFiniteRank) / scalarScale 2) hs
        (by ring) (div_le_div_of_nonneg_right (by nlinarith [hΓ 3, hμE 3]) (hμ 2)) hb
    · exact le_add_sub_one_mul (N := B.scalar.strainNonlinear 2 / scalarScale 3) hs (by ring)
        (div_le_div_of_nonneg_right (by linarith [hΓ 2]) (hμ 3)) hb
    · nlinarith
    · nlinarith

/-- **The nonlinear strain budgets are within the common bound**, scaled by their scalar component:
`N₀ ≤ μ₅₁ M`, `N₁ ≤ μ₅₂ M`, `N₃ + N_{Ŵ₂,ode} ≤ μ₆ M` and `N₂ ≤ μ₆₂ M` for the scalar budgets `0`,
`1`, `2`, `3` (`FrozenProfile.scalarBudget`), since `Γ_k ≥ 0`. A relaxation of `N_k` by a factor
`s ≥ 1`, as in a bound `Γ_k + s N_k + μ e` of a strain forcing, then costs at most `μ (s - 1) M`.
Proof: each scalar budget is at most `M` (`FrozenProfile.scalarBudget_le_budgetBound`), and the
budget times its scale is the nonlinear part plus nonnegative terms. -/
theorem Certificates.strainNonlinear_le_mul_budgetBound (C : Certificates P D B) :
    B.scalar.strainNonlinear 0 ≤ scalarScale 0 * P.budgetBound D B ∧
      B.scalar.strainNonlinear 1 ≤ scalarScale 1 * P.budgetBound D B ∧
      B.scalar.strainNonlinear 3 + B.scalar.strainFiniteRank ≤
        scalarScale 2 * P.budgetBound D B ∧
      B.scalar.strainNonlinear 2 ≤ scalarScale 3 * P.budgetBound D B := by
  have hΓ := C.strain.strainLinear_nonneg
  have hμ : ∀ k, (0 : ℝ) < scalarScale k := fun k ↦ by fin_cases k <;> norm_num [scalarScale]
  have hμE : ∀ k, (0 : ℝ) ≤ scalarScale k * energyThreshold := fun k ↦
    mul_nonneg (hμ k).le (by norm_num [energyThreshold])
  have hb : ∀ k, P.scalarBudget B.scalar k ≤ P.budgetBound D B :=
    FrozenProfile.scalarBudget_le_budgetBound
  have h₀ := hb 0
  have h₁ := hb 1
  have h₂ := hb 2
  have h₃ := hb 3
  simp only [FrozenProfile.scalarBudget, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h₀ h₁ h₂ h₃
  rw [div_le_iff₀ (hμ 0)] at h₀
  rw [div_le_iff₀ (hμ 1)] at h₁
  rw [div_le_iff₀ (hμ 2)] at h₂
  rw [div_le_iff₀ (hμ 3)] at h₃
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [hΓ 0, hΓ 1, hΓ 2, hΓ 3, hμE 1, hμE 3]

/-- **A forcing within the relaxed budget is within the budget of the bundle up to `(s - 1) M`**:
if `v ≤ H_s + e` for the budget `H_s` of `B.scaleNonlinear s`, `s ≥ 1`, then
`v ≤ H + ((s - 1) M + e)` for the budget `H` of `B`. This is the form in which the inner estimate
of 3D Euler compares its forcings with the Boussinesq budgets: a relative excess `s - 1 = O(δ)` of
the coefficient envelopes costs the additive error `(s - 1) M`, with `M` fixed by the bundle.
Proof: `Certificates.componentBudget_scaleNonlinear_le_add`. -/
theorem Certificates.le_componentBudget_add_of_le_scaleNonlinear (C : Certificates P D B)
    (c : EnergyComponent) {p : c.Point} (hp : p ∈ c.domain) (t : ℝ) {s v e : ℝ} (hs : 1 ≤ s)
    (h : v ≤ P.componentBudget D (B.scaleNonlinear s) c p t + e) :
    v ≤ P.componentBudget D B c p t + ((s - 1) * P.budgetBound D B + e) := by
  have := C.componentBudget_scaleNonlinear_le_add c hp t hs
  linarith

/-! ### The gap `ε₁` of (5.83) -/

/-- The bounds `(5, 10, 10)ₖ μ₆ E_*` of the coefficients of the nonlinear modes, Part I (5.82) and
(6.91). -/
def nonlinearModeBound (k : Fin 3) : ℝ :=
  ![5, 10, 10] k * (scalarScale 2 : ℝ) * energyThreshold

/-- The gap `ε₁` of the strict inequalities (5.83) with the sharp products: the smaller of
`5 μ₆ E_* - (μ₈ μ₆ E_*² + |∂_xy F̄₁(0)|)` and `10 μ₆ E_* - (μ₇ μ₆ E_*² + |∂_xy F̄₂(0)|)`. -/
def FrozenProfile.nonlinearModeGap (P : FrozenProfile) : ℝ :=
  min (5 * scalarScale 2 * energyThreshold -
      (scalarScale 5 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 +
        |mixedDerivAtOrigin P.residual.omega|))
    (10 * scalarScale 2 * energyThreshold -
      (scalarScale 4 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 +
        |mixedDerivAtOrigin P.residual.eta|))

/-- The gap `ε₁` is positive: the sharp products are below `γ_k E_*`, and `γ_k` is within the text
bound `(5, 10)ₖ μ₆`. The bootstrap of 3D Euler needs this to choose its parameters below `ε₁`. -/
theorem ScalarCertificates.nonlinearModeGap_pos {rate damp : ℝ} {b : ScalarBudget}
    (hcert : ScalarCertificates P rate damp b) : 0 < P.nonlinearModeGap := by
  have hE : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  have h₀ := mul_le_mul_of_nonneg_right (hcert.nonlinearMode_le 0) hE.le
  have h₁ := mul_le_mul_of_nonneg_right (hcert.nonlinearMode_le 1) hE.le
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  exact lt_min (by linarith [hcert.nonlinearMode_omega]) (by linarith [hcert.nonlinearMode_theta])

/-- **(5.83) with the gap.** If `|c_ω(ω)| ≤ μ₆ E`, `|η_xy(0)| ≤ μ₇ E` and `|ω_xy(0)| ≤ μ₈ E` with
`0 ≤ E ≤ E_*`, then `|a_nl,k(W)| ≤ (5, 10, 10)ₖ μ₆ E_* - ε₁`, with the sharp products
`|c_ω(ω) J| ≤ μ₆ μ E_*²`. This is the definition of the gap; its positivity is
`ScalarCertificates.nonlinearModeGap_pos`. The third coefficient needs `ξ_xx(0) = η_xy(0)` and
`∂_xx F̄₃(0) = ∂_xy F̄₂(0)`. The bootstrap of 3D Euler uses it for coefficients that are close to
`a_nl,k(W)`. Proof: the triangle inequality, the sharp product
bound and the definition of the gap as a minimum. -/
theorem FrozenProfile.abs_nonlinearFunctional_le_sub_gap {W : PerturbationState} {E : ℝ}
    (hE0 : 0 ≤ E)
    (hEs : E ≤ energyThreshold) (h2 : |strainAtOrigin W.omega| ≤ scalarScale 2 * E)
    (h4 : |mixedDerivAtOrigin W.eta| ≤ scalarScale 4 * E)
    (h5 : |mixedDerivAtOrigin W.omega| ≤ scalarScale 5 * E)
    (hξ : xxDerivAtOrigin W.xi = mixedDerivAtOrigin W.eta)
    (hF : xxDerivAtOrigin P.residual.xi = mixedDerivAtOrigin P.residual.eta) (k : Fin 3) :
    |P.nonlinearFunctional W k| ≤ nonlinearModeBound k - P.nonlinearModeGap := by
  have hμ₂ : (0 : ℝ) ≤ scalarScale 2 := by norm_num [scalarScale]
  have hμ₄ : (0 : ℝ) ≤ scalarScale 4 := by norm_num [scalarScale]
  have hμ₅ : (0 : ℝ) ≤ scalarScale 5 := by norm_num [scalarScale]
  -- the sharp product: `|c_ω(ω) J| ≤ μ₆ E · μ E ≤ μ μ₆ E_*²` for a jet with `|J| ≤ μ E`
  have prod : ∀ {J μ : ℝ}, 0 ≤ μ → |J| ≤ μ * E →
      |strainAtOrigin W.omega * J| ≤ μ * scalarScale 2 * (energyThreshold : ℝ) ^ 2 :=
    fun {J μ} hμ hJ ↦ by
      rw [abs_mul]
      calc |strainAtOrigin W.omega| * |J| ≤ (scalarScale 2 * E) * (μ * E) :=
            mul_le_mul h2 hJ (abs_nonneg _) (mul_nonneg hμ₂ hE0)
        _ = μ * scalarScale 2 * (E * E) := by ring
        _ ≤ μ * scalarScale 2 * (energyThreshold : ℝ) ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hEs hEs hE0 (hE0.trans hEs))
              (mul_nonneg hμ hμ₂)
  -- the gap is at most each of the two differences of its definition
  have hg₀ := min_le_left (5 * scalarScale 2 * energyThreshold -
      (scalarScale 5 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 +
        |mixedDerivAtOrigin P.residual.omega|))
    (10 * scalarScale 2 * energyThreshold -
      (scalarScale 4 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 +
        |mixedDerivAtOrigin P.residual.eta|))
  have hg₁ := min_le_right (5 * scalarScale 2 * energyThreshold -
      (scalarScale 5 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 +
        |mixedDerivAtOrigin P.residual.omega|))
    (10 * scalarScale 2 * energyThreshold -
      (scalarScale 4 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 +
        |mixedDerivAtOrigin P.residual.eta|))
  rw [← FrozenProfile.nonlinearModeGap] at hg₀ hg₁
  fin_cases k
  -- the first mode, `c_ω ω_xy(0) + ∂_xy F̄₁(0)`
  · change |strainAtOrigin W.omega * mixedDerivAtOrigin W.omega +
      mixedDerivAtOrigin P.residual.omega| ≤ 5 * (scalarScale 2 : ℝ) * energyThreshold - _
    have := prod hμ₅ h5
    calc _ ≤ |strainAtOrigin W.omega * mixedDerivAtOrigin W.omega| +
          |mixedDerivAtOrigin P.residual.omega| := abs_add_le _ _
      _ ≤ _ := by linarith
  -- the second mode, `c_ω η_xy(0) + ∂_xy F̄₂(0)`
  · change |strainAtOrigin W.omega * mixedDerivAtOrigin W.eta +
      mixedDerivAtOrigin P.residual.eta| ≤ 10 * (scalarScale 2 : ℝ) * energyThreshold - _
    have := prod hμ₄ h4
    calc _ ≤ |strainAtOrigin W.omega * mixedDerivAtOrigin W.eta| +
          |mixedDerivAtOrigin P.residual.eta| := abs_add_le _ _
      _ ≤ _ := by linarith
  -- the third mode has the jets of the second: `ξ_xx(0) = η_xy(0)`, `∂_xx F̄₃(0) = ∂_xy F̄₂(0)`
  · change |strainAtOrigin W.omega * xxDerivAtOrigin W.xi +
      xxDerivAtOrigin P.residual.xi| ≤ 10 * (scalarScale 2 : ℝ) * energyThreshold - _
    rw [hξ, hF]
    have := prod hμ₄ h4
    calc _ ≤ |strainAtOrigin W.omega * mixedDerivAtOrigin W.eta| +
          |mixedDerivAtOrigin P.residual.eta| := abs_add_le _ _
      _ ≤ _ := by linarith

end Boussinesq.BoundaryBlowup
