/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.NonlinearVanishing
public import BoussinesqBlowup.Boundary.Stability.GrowingWeights
public import BoussinesqBlowup.Boundary.Interfaces.NonlinearBudget
public import PDE.Analysis.Calculus.PiecewiseQuotients

/-!
# Pointwise bounds of the nonlinear terms

## Motivation

How is the finite-rank nonlinearity `N_{Ŵ₂}` bounded at a point by tables, and how are the
components of the energy read off `E₄`? This module proves the pointwise inequalities that the
weighted sup estimates of the nonlinear terms need beyond the tables of the forcing budget (step
4 of the outline, the bootstrap; question `bb-steps`).

## The idea

The weighted sup estimates of Part I, Section 5.9.2 and Appendix D.1 put the forcing of the
weighted modified equation together from its pieces and bound the pieces with the tables of
`ForcingBudget`. This module supplies three things that those tables do not contain.

* The components of `E₄`. The energy is the supremum of its sixteen scaled components, so a
  bound `E₄ ≤ E` bounds every component at every point of its domain, and in particular the six
  scalars.
* The logarithmic derivatives of the mixed weights `φᵢ`, `φ_{g,i}`, `φ₄` on the open quadrant:
  `|x ∂ₓρ/ρ| ≤ 1/2 + K` and `|y ∂ᵧρ/ρ| ≤ K` with `K` the largest exponent (`12/5`, `5/2`, `5/2`
  for `φᵢ` and `φ_{g,i}`, `2` for `φ₄`), Supplementary material I (8.21) and Section 8.4.1. Each
  weight is `|x₁|^{-1/2}` times a sum of powers of `|x|` plus a sum of powers of `|x|`, with
  nonnegative coefficients.
* The finite-rank nonlinearity: `|N_{Ŵ₂}| ≤ T(Ũ, Ŵ₂ᵢ) + |c| |Ŵ_{2,i,M}| + (stretching)`, (D.3),
  lines 5-7, with `T(b, f) = |b₁| |∂ₓf| + |b₂| |∂ᵧf|` ((D.1)), through the split (5.109). Each
  factor is bounded by a table: the strain `c = U_x(0)` by a number, the strain-free velocity
  and its gradient, the values and first derivatives of `Ŵ₂`, and `Ŵ_{2,M}`.

## Main results

* `EnergyComponent.scale_mul_abs_value_le`, `abs_scalarFunctional_le`: the components of `E₄` are
  bounded by `E₄`; `abs_scalarFunctional_le_of_scalarEnergy`: the scalars by its scalar part
  (all states).
* `SupWeight`, `SupWeight.weight`, `SupWeight.exponentBound`: the seven weights of the sup norms
  and the largest exponents of their radial parts (definitions).
* `abs_mul_partialDeriv_div_le`: the logarithmic derivatives of the sup weights on the open
  quadrant (family: the seven weights).
* `abs_jetCorrectedVelocityTerm_le`: the bound (D.3), lines 5-7, of
  `B_op(U, Ŵ₂) - c D²Ŵ₂(0) f_χ` at a point from bounds of its factors (all velocity fields and
  states).
* `FiniteRankNonlinearBudget.Dominates`: the tables of the finite-rank nonlinear budget bound
  the inputs of `N_{Ŵ₂}` at a point (definition).
* `FrozenProfile.finiteRankNonlinear_le`: `|N_{Ŵ₂,i}| φᵢ` is within the table
  `finiteRankNonlinear` of the forcing budget, the field of that name of
  `ForcingBudget.Dominates` (all profiles with the hypothesis `FiniteRankNonlinearCertificates`,
  all points of the quadrant where the tables dominate the inputs).

## Relations

The components of the energy are `EnergyComponent` with `energy₄_eq_iSup`
(`Analysis/EnergyBootstrap.lean`). The split (5.109) is
`jetCorrectedVelocityTerm_eq_add_strainFlowTerm` (`Stability/NonlinearDecomposition.lean`). The
bound `finiteRankNonlinearBound`, the budget `FiniteRankNonlinearBudget` and the hypothesis
`FiniteRankNonlinearCertificates` are defined in `Interfaces/NonlinearBudget.lean`. The bound of
the logarithmic derivatives is `PDE.Analysis.abs_mul_partialDeriv_mixedSum_le` of PDEAtlas.
`FrozenProfile.finiteRankNonlinear_le` is `abs_jetCorrectedVelocityTerm_le` for the combined
velocity, followed by the inequality of the hypothesis.

`Stability/FiniteRankStability.lean` uses `FrozenProfile.finiteRankNonlinear_le` for the
domination of the forcing tables along a split, and the bounds of the components of `E₄`.
`Stability/ScalarComponents.lean`, `Stability/StrainForcing.lean` and
`Stability/NonlinearModes.lean` use `abs_scalarFunctional_le`. For 3D Euler,
`EulerBlowup/Boundary/Stability/OnePointBounds.lean` uses `SupWeight`, and
`EulerBlowup/Boundary/Stability/PlanarTables.lean` uses `FrozenProfile.finiteRankNonlinear_le`.

## What stays open

That the tables bound the inputs of `N_{Ŵ₂}` (`FiniteRankNonlinearBudget.Dominates`) and the
gradient of `Ũ` is a hypothesis here; along a split it is proved in
`Stability/FiniteRankStability.lean`. The inequality between the bound and the table
`finiteRankNonlinear` is the hypothesis `FiniteRankNonlinearCertificates`
(`NumericalBounds.finiteRankNonlinear`).

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.106)-(5.113),
  Appendix D.1 (D.1), (D.3).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE
open PDE (partialDerivWithin)
open scoped ENNReal

set_option linter.missingDocs true

/-! ### The components of the energy -/

/-- **The components of `E₄` are bounded by `E₄`**: if `E₄(W₁, W) ≤ E` with `E ≥ 0`, then every
scaled component is at most `E`. Every estimate under the bootstrap assumption starts from it.
Proof: `E₄` is the supremum of the scaled components (`energy₄_eq_iSup`). -/
theorem EnergyComponent.scale_mul_abs_value_le {W₁ W : PerturbationState} {E : ℝ} (hE0 : 0 ≤ E)
    (hE : energy₄ W₁ W ≤ ENNReal.ofReal E) (c : EnergyComponent) {p : c.Point}
    (hp : p ∈ c.domain) : c.scale * |c.value W₁ W p| ≤ E := by
  have h : ENNReal.ofReal (c.scale * |c.value W₁ W p|) ≤ energy₄ W₁ W := by
    rw [energy₄_eq_iSup]
    exact le_iSup_of_le c (le_iSup₂_of_le p hp le_rfl)
  exact (ENNReal.ofReal_le_ofReal_iff hE0).1 (h.trans hE)

/-- The scalar part `E_{4,0}` of `E₄` is at most `E₄`. -/
theorem scalarEnergy_le_energy₄ (W₁ W : PerturbationState) : scalarEnergy W₁ W ≤ energy₄ W₁ W :=
  le_max_right _ _

/-- The scalar functionals of `E_{4,0}`: `|scalarFunctional W₁ W k| ≤ scalarScale k · E` if
`E_{4,0}(W₁, W) ≤ E`. -/
theorem abs_scalarFunctional_le_of_scalarEnergy {W₁ W : PerturbationState} {E : ℝ}
    (hE0 : 0 ≤ E) (hE : scalarEnergy W₁ W ≤ ENNReal.ofReal E) (k : Fin 6) :
    |scalarFunctional W₁ W k| ≤ scalarScale k * E := by
  have hk : (0 : ℝ) < scalarScale k := by fin_cases k <;> norm_num [scalarScale]
  have h := (le_iSup (fun k : Fin 6 ↦ ENNReal.ofReal (|scalarFunctional W₁ W k| / scalarScale k))
    k).trans hE
  rw [ENNReal.ofReal_le_ofReal_iff hE0, div_le_iff₀ hk] at h
  linarith

/-- The scalar functionals of `E₄`: `|scalarFunctional W₁ W k| ≤ scalarScale k · E`. -/
theorem abs_scalarFunctional_le {W₁ W : PerturbationState} {E : ℝ} (hE0 : 0 ≤ E)
    (hE : energy₄ W₁ W ≤ ENNReal.ofReal E) (k : Fin 6) :
    |scalarFunctional W₁ W k| ≤ scalarScale k * E :=
  abs_scalarFunctional_le_of_scalarEnergy hE0 ((scalarEnergy_le_energy₄ W₁ W).trans hE) k

/-! ### The logarithmic derivatives of the mixed weights -/

/-- The weights of the sup norms: the decaying weights `φᵢ`, the growing weights `φ_{g,i}` and
the axis weight `φ₄`. -/
inductive SupWeight
  /-- The decaying weight `φᵢ`. -/
  | decay (i : Fin 3)
  /-- The growing weight `φ_{g,i}`. -/
  | grow (i : Fin 3)
  /-- The axis weight `φ₄`. -/
  | axis

namespace SupWeight

/-- The weight as a function. -/
def weight : SupWeight → ℝ^2 → ℝ
  | decay i => decayWeight i
  | grow i => growWeight i
  | axis => axisWeight

/-- The largest absolute exponent of the radial parts: `12/5` for `φ₁`, `φ_{g,1}`, `5/2` for the
temperature weights and `2` for `φ₄`. -/
def exponentBound : SupWeight → ℝ
  | decay i => ![12 / 5, 5 / 2, 5 / 2] i
  | grow i => ![12 / 5, 5 / 2, 5 / 2] i
  | axis => 2

end SupWeight

private theorem mixed_eq (ρ : SupWeight) : ∃ (m₁ m₂ : ℕ) (s c : Fin m₁ → ℝ) (s' c' : Fin m₂ → ℝ),
    (∀ l, 0 ≤ s l) ∧ (∀ l, |c l| ≤ ρ.exponentBound) ∧ (∀ l, 0 ≤ s' l) ∧
      (∀ l, |c' l| ≤ ρ.exponentBound) ∧ (∃ l, 0 < s l) ∧
      ρ.weight = fun y : ℝ^2 ↦ |y 0| ^ (-(1 / 2) : ℝ) * ∑ l, s l * ‖y‖ ^ c l +
        ∑ l, s' l * ‖y‖ ^ c' l := by
  rcases ρ with i | i | _
  · refine ⟨3, 2, fun k ↦ (decayCoeff i (Fin.castLE (by norm_num) k) : ℝ),
      fun k ↦ (decayExponent i (Fin.castLE (by norm_num) k) : ℝ),
      fun k ↦ (decayCoeff i (Fin.natAdd 3 k) : ℝ), fun k ↦ (decayExponent i (Fin.natAdd 3 k) : ℝ),
      ?_, ?_, ?_, ?_, ⟨0, ?_⟩, rfl⟩ <;>
    first
    | (intro l; fin_cases i <;> fin_cases l <;>
        norm_num [decayCoeff, decayExponent, SupWeight.exponentBound])
    | (fin_cases i <;> norm_num [decayCoeff])
  · refine ⟨3, 4, fun k ↦ (decayCoeff i (Fin.castLE (by norm_num) k) : ℝ),
      fun k ↦ (decayExponent i (Fin.castLE (by norm_num) k) : ℝ),
      ![(decayCoeff i 3 : ℝ), decayCoeff i 4, growCoeff i 0, growCoeff i 1],
      ![(decayExponent i 3 : ℝ), decayExponent i 4, growWeightExponent i 0,
        growWeightExponent i 1], ?_, ?_, ?_, ?_, ⟨0, ?_⟩, ?_⟩
    · intro l; fin_cases i <;> fin_cases l <;> norm_num [decayCoeff]
    · intro l; fin_cases i <;> fin_cases l <;>
        norm_num [decayExponent, SupWeight.exponentBound, abs_div]
    · intro l; fin_cases i <;> fin_cases l <;> norm_num [decayCoeff, growCoeff]
    · intro l; fin_cases i <;> fin_cases l <;>
        norm_num [decayExponent, growWeightExponent, growExponent, SupWeight.exponentBound,
          abs_div]
    · fin_cases i <;> norm_num [decayCoeff]
    · funext y
      simp only [SupWeight.weight, growWeight, decayWeight, Fin.sum_univ_two, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      have h3 : (Fin.natAdd 3 (0 : Fin 2) : Fin 5) = 3 := rfl
      have h4 : (Fin.natAdd 3 (1 : Fin 2) : Fin 5) = 4 := rfl
      rw [h3, h4]
      ring
  · refine ⟨4, 0, fun k ↦ (holderWeightCoeff 0 k : ℝ), fun k ↦ (holderWeightExponent 0 k : ℝ),
      Fin.elim0, Fin.elim0, ?_, ?_, fun l ↦ l.elim0, fun l ↦ l.elim0, ⟨0, ?_⟩, ?_⟩
    · intro l; fin_cases l <;> norm_num [holderWeightCoeff]
    · intro l; fin_cases l <;> norm_num [holderWeightExponent, SupWeight.exponentBound]
    · norm_num [holderWeightCoeff]
    · funext y
      simp [SupWeight.weight, axisWeight, holderWeight, mul_comm]

/-- **The logarithmic derivatives of the sup weights**, Supplementary material I (8.21) and
Section 8.4.1: on the open quadrant, `|xⱼ ∂ⱼρ/ρ| ≤ (1/2 if j = 0) + K` for
`ρ ∈ {φᵢ, φ_{g,i}, φ₄}` and `K = ρ.exponentBound`. It bounds the transport of a sup weight by a
velocity. Proof: each weight is `|x₁|^{-1/2}` times a sum of powers of `|x|` plus a sum of
powers of `|x|` with nonnegative coefficients (`mixed_eq`), and
`abs_mul_partialDeriv_mixedSum_le` of PDEAtlas. -/
theorem abs_mul_partialDeriv_div_le (ρ : SupWeight) (j : Fin 2) {x : ℝ^2} (hx : x ∈ quadrant) :
    |x j * (∂[j] ρ.weight) x / ρ.weight x| ≤ (if j = 0 then 1 / 2 else 0) + ρ.exponentBound := by
  obtain ⟨m₁, m₂, s, c, s', c', hs, hc, hs', hc', ⟨l₀, hl₀⟩, hρ⟩ := mixed_eq ρ
  have hx0 : x ≠ 0 := fun h ↦ by simp [h, quadrant] at hx
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hK : 0 ≤ ρ.exponentBound := (abs_nonneg _).trans (hc l₀)
  rw [hρ]
  have hpos : 0 < |x 0| ^ (-(1 / 2) : ℝ) * ∑ l, s l * ‖x‖ ^ c l + ∑ l, s' l * ‖x‖ ^ c' l := by
    have h1 : 0 < ∑ l, s l * ‖x‖ ^ c l :=
      Finset.sum_pos' (fun l _ ↦ mul_nonneg (hs l) (Real.rpow_nonneg hr.le _))
        ⟨l₀, Finset.mem_univ _, mul_pos hl₀ (Real.rpow_pos_of_pos hr _)⟩
    have h2 : 0 ≤ ∑ l, s' l * ‖x‖ ^ c' l :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (hs' l) (Real.rpow_nonneg hr.le _)
    have h3 : 0 < |x 0| ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (abs_pos.2 hx.1.ne') _
    positivity
  have h := PDE.Analysis.abs_mul_partialDeriv_mixedSum_le s c s' c' hx.1 hK hs hc hs' hc' j
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact h

/-! ### The finite-rank nonlinearity -/

/-- **Part I (D.3), lines 5-7**: with `|c| ≤ a`, `(|Ũ_x|, |Ṽ_x|, |Ũ_y|) ≤ k`,
`(|Ũ|, |Ṽ|) ≤ r`, `|Ŵ₂ⱼ| ≤ wⱼ`, `|∂ₗŴ₂ⱼ| ≤ dⱼₗ` and `|Ŵ_{2,j,M}| ≤ mⱼ` at `x`,
`|(B_op(U, Ŵ₂) - c D²Ŵ₂(0) f_χ)ᵢ| ≤ finiteRankNonlinearBound a k r w d m i`. This is the
pointwise bound of the finite-rank nonlinearity by tables. Proof: the split (5.109) and the
triangle inequality in each component. -/
theorem abs_jetCorrectedVelocityTerm_le {U : VelocityComponent → ℝ^2 → ℝ} {c a : ℝ}
    {k : Fin 3 → ℝ} {r : Fin 2 → ℝ} {w : Fin 3 → ℝ} {d : Fin 3 → Fin 2 → ℝ} {m : Fin 3 → ℝ}
    {W₂ : PerturbationState} {x : ℝ^2} (ha : |c| ≤ a)
    (hk : |U .ux x - c| ≤ k 0 ∧ |U .vx x| ≤ k 1 ∧ |U .uy x| ≤ k 2)
    (hr : |U .u x - c * x 0| ≤ r 0 ∧ |U .v x + c * x 1| ≤ r 1)
    (hw : ∀ j, |W₂.component j x| ≤ w j)
    (hd : ∀ j (l : Fin 2), |partialDerivWithin l (W₂.component j) {y | 0 ≤ y 1} x| ≤ d j l)
    (hm : ∀ j, |(strainFlowTerm W₂).component j x| ≤ m j) (i : Fin 3) :
    |(jetCorrectedVelocityTerm U c W₂).component i x| ≤ finiteRankNonlinearBound a k r w d m i := by
  obtain ⟨hk0, hk1, hk2⟩ := hk
  obtain ⟨hr0, hr1⟩ := hr
  set V := strainFreePart U c
  have hVu : V .u x = U .u x - c * x 0 := rfl
  have hVv : V .v x = U .v x + c * x 1 := rfl
  have hVux : V .ux x = U .ux x - c := rfl
  have hVuy : V .uy x = U .uy x := rfl
  have hVvx : V .vx x = U .vx x := rfl
  have mul : ∀ {p q P Q : ℝ}, |p| ≤ P → |q| ≤ Q → |p * q| ≤ P * Q := fun hp hq ↦ by
    rw [abs_mul]
    exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)
  -- the split (5.109): `N_{Ŵ₂} = B_op(Ũ, Ŵ₂) + c Ŵ_{2,M}`
  have hcomp : ∀ j, (jetCorrectedVelocityTerm U c W₂).component j x =
      (velocityTerm V 0 W₂).component j x + c * (strainFlowTerm W₂).component j x := fun j ↦ by
    rw [jetCorrectedVelocityTerm_eq_add_strainFlowTerm, PerturbationState.add_component,
      PerturbationState.smul_component]
    rfl
  -- the transport of `Ŵ₂ⱼ` by `Ũ`
  have htr : ∀ j, |transportTerm (V .u) (V .v) (W₂.component j) x| ≤
      r 0 * d j 0 + r 1 * d j 1 := fun j ↦
    (abs_add_le _ _).trans (add_le_add (mul (hVu ▸ hr0) (hd j 0)) (mul (hVv ▸ hr1) (hd j 1)))
  have hsm := fun j ↦ mul ha (hm j)
  rw [hcomp]
  -- the three components: the transport, `c Ŵ_{2,M}` and, for `η` and `ξ`, the stretching terms
  fin_cases i
  · change |(-transportTerm (V .u) (V .v) W₂.omega x + 0 * W₂.omega x) +
      c * (strainFlowTerm W₂).component 0 x| ≤ r 0 * d 0 0 + r 1 * d 0 1 + a * m 0
    simp only [zero_mul, add_zero]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (htr 0) (hsm 0)
  · change |(-transportTerm (V .u) (V .v) W₂.eta x + 2 * 0 * W₂.eta x - V .ux x * W₂.eta x -
      V .vx x * W₂.xi x) + c * (strainFlowTerm W₂).component 1 x| ≤
        r 0 * d 1 0 + r 1 * d 1 1 + a * m 1 + (k 0 * w 1 + k 1 * w 2)
    have e1 : |V .ux x * W₂.eta x| ≤ k 0 * w 1 := mul (hVux ▸ hk0) (hw 1)
    have e2 : |V .vx x * W₂.xi x| ≤ k 1 * w 2 := mul (hVvx ▸ hk1) (hw 2)
    have t : |transportTerm (V .u) (V .v) W₂.eta x| ≤ r 0 * d 1 0 + r 1 * d 1 1 := htr 1
    have q := hsm 1
    simp only [mul_zero, zero_mul, add_zero]
    calc _ ≤ |transportTerm (V .u) (V .v) W₂.eta x| + |V .ux x * W₂.eta x| +
          |V .vx x * W₂.xi x| + |c * (strainFlowTerm W₂).component 1 x| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) le_rfl)
          rw [abs_neg]
      _ ≤ _ := by linarith
  · change |(-transportTerm (V .u) (V .v) W₂.xi x + 2 * 0 * W₂.xi x - V .uy x * W₂.eta x +
      V .ux x * W₂.xi x) + c * (strainFlowTerm W₂).component 2 x| ≤
        r 0 * d 2 0 + r 1 * d 2 1 + a * m 2 + (k 2 * w 1 + k 0 * w 2)
    have e1 : |V .uy x * W₂.eta x| ≤ k 2 * w 1 := mul (hVuy ▸ hk2) (hw 1)
    have e2 : |V .ux x * W₂.xi x| ≤ k 0 * w 2 := mul (hVux ▸ hk0) (hw 2)
    have t : |transportTerm (V .u) (V .v) W₂.xi x| ≤ r 0 * d 2 0 + r 1 * d 2 1 := htr 2
    have q := hsm 2
    simp only [mul_zero, zero_mul, add_zero]
    calc _ ≤ |transportTerm (V .u) (V .v) W₂.xi x| + |V .uy x * W₂.eta x| +
          |V .ux x * W₂.xi x| + |c * (strainFlowTerm W₂).component 2 x| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) le_rfl)
          rw [abs_neg]
      _ ≤ _ := by linarith

/-- The tables of `bw` bound, at `x`, the inputs of `N_{Ŵ₂}` for the velocity `U` with strain `c`
and the finite-rank part `Ŵ₂` that `ForcingBudget` does not have: the strain-free velocity
`(|Ũ|, |Ṽ|)`, the values and first derivatives of `Ŵ₂`, and `Ŵ_{2,M}`. Under the bootstrap
assumption these come from the velocity estimates and the estimates of `Ŵ₂` (Part I,
Sections 5.6-5.7). -/
structure FiniteRankNonlinearBudget.Dominates (bw : FiniteRankNonlinearBudget)
    (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ) (W₂ : PerturbationState) (x : ℝ^2) : Prop where
  /-- `|Ũ| = |U - c x₁|` and `|Ṽ| = |V + c x₂|` within budget. -/
  velocity : |U .u x - c * x 0| ≤ bw.velocity 0 x ∧ |U .v x + c * x 1| ≤ bw.velocity 1 x
  /-- `|Ŵ₂ⱼ|` within budget. -/
  range : ∀ j, |W₂.component j x| ≤ bw.range j x
  /-- `|∂ₗŴ₂ⱼ|` within budget. -/
  rangeDeriv : ∀ j (l : Fin 2),
    |partialDerivWithin l (W₂.component j) {y | 0 ≤ y 1} x| ≤ bw.rangeDeriv j l x
  /-- `|Ŵ_{2,j,M}|` within budget. -/
  strainFlow : ∀ j, |(strainFlowTerm W₂).component j x| ≤ bw.strainFlow j x

namespace FrozenProfile

variable (P : FrozenProfile) {bf : ForcingBudget} {bw : FiniteRankNonlinearBudget}
  {W₂ : PerturbationState} {ψ : ℝ^2 → ℝ} {x : ℝ^2} {a : ℝ}

/-- **`|N_{Ŵ₂,i}| φᵢ` from the tables**: at `x ∈ ℝ²₊₊`, if `|U_x(0)| ≤ a`, the gradient of `Ũ` is
within `strainFreeGradient` (the field `strainFreeGradient` of `ForcingBudget.Dominates`) and `bw`
dominates the other inputs, then `|N_{Ŵ₂,i}| φᵢ ≤ bw.bound bf a i x · φᵢ`. -/
theorem abs_modifiedNonlinearTerm_mul_le (hx : x ∈ quadrant) (ha : |P.modifiedStrain ψ| ≤ a)
    (hk : |P.modifiedVelocity ψ .ux x - P.modifiedStrain ψ| ≤ bf.strainFreeGradient 0 x ∧
      |P.modifiedVelocity ψ .vx x| ≤ bf.strainFreeGradient 1 x ∧
      |P.modifiedVelocity ψ .uy x| ≤ bf.strainFreeGradient 2 x)
    (hb : bw.Dominates (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₂ x) (i : Fin 3) :
    |(P.modifiedNonlinearTerm W₂ ψ).component i x| * decayWeight i x ≤
      bw.bound bf a i x * decayWeight i x :=
  mul_le_mul_of_nonneg_right (abs_jetCorrectedVelocityTerm_le ha hk hb.velocity hb.range
    hb.rangeDeriv hb.strainFlow i) (decayWeight_pos i hx).le

/-- **The finite-rank nonlinearity within the forcing budget**, the field `finiteRankNonlinear` of
`ForcingBudget.Dominates`, Part I (D.3), lines 5-7: under `FiniteRankNonlinearCertificates`, at
`x ∈ ℝ²₊₊` with `|U_x(0)| ≤ μ₆ E_* + |u_x(ε̄)(0)|` (`FrozenProfile.abs_modifiedStrain_le` at
`E = E_*`), the gradient of `Ũ` within `strainFreeGradient` and the other inputs within `bw`,
`|N_{Ŵ₂,i}| φᵢ ≤ finiteRankNonlinear i x`. Proof: `abs_jetCorrectedVelocityTerm_le` times the
weight, then the inequality `finiteRankNonlinear` of the hypothesis. -/
theorem finiteRankNonlinear_le (hc : FiniteRankNonlinearCertificates P bf bw) (hx : x ∈ quadrant)
    (ha : |P.modifiedStrain ψ| ≤ scalarScale 2 * energyThreshold + |P.poissonStrain|)
    (hk : |P.modifiedVelocity ψ .ux x - P.modifiedStrain ψ| ≤ bf.strainFreeGradient 0 x ∧
      |P.modifiedVelocity ψ .vx x| ≤ bf.strainFreeGradient 1 x ∧
      |P.modifiedVelocity ψ .uy x| ≤ bf.strainFreeGradient 2 x)
    (hb : bw.Dominates (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₂ x) (i : Fin 3) :
    |(P.modifiedNonlinearTerm W₂ ψ).component i x| * decayWeight i x ≤
      bf.finiteRankNonlinear i x :=
  (P.abs_modifiedNonlinearTerm_mul_le hx ha hk hb i).trans (hc.finiteRankNonlinear i x hx)

end FrozenProfile

end Boussinesq.BoundaryBlowup
