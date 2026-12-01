/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.GrowingWeights
public import BoussinesqBlowup.Boundary.Interfaces.DecayingWeightLinks
import BoussinesqBlowup.Boundary.Analysis.EnergyControl

/-!
# Weighted sup estimates with decaying weights

## Motivation

Why is the forcing of the components `‖W₁ᵢ φᵢ‖` and `τ₁⁻¹ √2 ‖ω₁ φ₄‖` of the energy `E₄` smaller
than their damping times `E_*` by the margin `λ E_*` while `E₄ ≤ E_*`? This module bounds that
forcing at every point of the quadrant by the tables of the stability conditions (D.4) and (D.6)
(step 4 of the outline, the bootstrap; question `bb-steps`).

## The idea

Chen and Hou, Part I, Section 5.3 and Appendix D.1, (D.2)-(D.6). The four components are the
weighted sup norms `‖W₁ᵢ φᵢ‖` with the decaying weights `φᵢ` of (C.3), and `τ₁⁻¹ √2 ‖ω₁ φ₄‖` with
the axis weight `φ₄ = ψ₁ |x₁|^{-1/2}` of (5.25). For a weight `ρ` the product `W₁ᵢ ρ` solves a
transport equation with the damping `d^num_{i,L}(ρ)` and the forcing `Fᵢ(ρ)` of the weighted
modified equation (`FrozenProfile.weightedForcing`). The forcing is a sum of pieces, and `|Fᵢ(ρ)|`
is at most the sum of their absolute values (`FrozenProfile.abs_weightedForcing_le`). Each piece is
bounded at the point `x` by a formula in the profile, the weights and tables.

* The linear part is the modified bad term `B_mod,i` of (5.102), bounded by `badTermBound` with the
  coupling bounds `|W₁ⱼ| φᵢ ≤ (φᵢ/φⱼ) E₁` and `|ω₁| φ₄ ≤ (τ₁/√2) E₁`. The remainder of the velocity
  approximation enters through `IsRemainderBound` and the table of `u_A(ε̄₁)`, and for the decaying
  weights also through the table of the nonlocal parts (`IsNonlocalBound`), whichever bound is
  smaller (`abs_modifiedBadTerm_mul_le_decayLinearBound`).
* The nonlinear part is `T_{d,N}(ρ) W₁ᵢ ρ + N_{W₁,i} ρ + N_{Ŵ₂,i} ρ + (F̄_loc,i - R_loc,i) ρ`
  ((5.106)-(5.110)), bounded by the transport of the weight, the stretching bound and the tables of
  a dominating `ForcingBudget`.

These are the bounds (D.2), (D.3) and (D.5) at an energy level `E`. Under the bootstrap assumption
`E₄ ≤ E_*` the level is `E_*`, and the tables of the stability conditions dominate the bounds
(`DecayingWeightLinks`). So the forcing `Fᵢ(ρ)` for `ρ = φᵢ` and for `ρ = φ₄` is bounded at every
point of the quadrant by the tables of (D.4) and (D.6). With (D.4) and (D.6) this is the hypothesis
(A.11) of Lemma A.2 for the four components `EnergyComponent.decay i` and `EnergyComponent.axis`
of `E₄`. The inequalities are weak ones; Part I (A.11) is printed with strict ones.

## Main results

* `abs_mul_decayWeight_le_decayCoupling`, `abs_mul_axisWeight_le_axisCoupling`: the coupling
  bounds `|W₁ⱼ| φᵢ ≤ (φᵢ/φⱼ) E` and `|W₁ⱼ| φ₄ ≤ axisCoupling E x j` when `E₃ ≤ E` (all states and
  all points of the quadrant).
* `abs_modifiedBadTerm_mul_le_decayLinearBound`: `|B_mod,i| φᵢ ≤ Lᵢ(φᵢ)` at one point, for the
  smaller of the two bounds of (D.2) (all profiles, velocity approximations, forcing budgets and
  states; all points of the quadrant where the stated bounds hold).
* `abs_weightedForcing_decayWeight_le_of_couplings`,
  `abs_weightedForcing_axisWeight_le_of_couplings`: the pointwise forms of (D.2), (D.3) and (D.5):
  the forcing at `x` from the values of the state at `x` (the couplings, the remainder velocity,
  `|U_x(0)|`) and the domination of the forcing tables at `x`, so that any energy controlling
  these values gives the bounds (all profiles, velocity approximations, budgets, states and
  energy levels `E`).
* `abs_weightedForcing_decayWeight_le`: `|Fᵢ(φᵢ)| ≤ Lᵢ(φᵢ) + NFᵢ(φᵢ)` with the tables of (D.4)
  (all split states with `E₄ ≤ E_*`, all tables with the hypothesis `DecayingWeightLinks`).
* `axisScale_mul_abs_weightedForcing_le`:
  `(√2/τ₁) |F₁(φ₄)| ≤ (√2/τ₁)(L₁(φ₄) + NF₁(φ₄))` with the tables of (D.6) (the same scope).
* `decayNonlinearBound_scaleState_le`, `axisNonlinearBound_scaleState_le`: with the state tables of
  the forcing budget scaled by `s ≥ 1` (`ForcingBudget.scaleState`) the nonlinear bounds grow at
  most by the factor `s` (all budgets whose residual table is nonnegative at the point).
* `decayBudget_le`, `axisBudget_le`: (D.4) and (D.6) as the hypothesis (A.11) of Lemma A.2: the
  budget bounds the scaled forcing, is at most the common bound `M` of the tables, and is at most
  `-d^num E_* - λ E_*` (all split states with `E₄ ≤ E_*`, all tables with the hypotheses
  `InequalityCertificates` and `DecayingWeightLinks`).
* `decayBudget`, `axisBudget`: the same at every time of the bootstrap, the `hbudget` inequalities
  of `energy₄_lt_of_bootstrap_of_pos` for these components (all histories whose state is split and
  dominated by the forcing budget while the running maximum of `E₄` is below `E_*`).

## Relations

The couplings `decayCoupling`, `axisCoupling`, the bounds `FrozenProfile.decayLinearBound`,
`FrozenProfile.axisLinearBound`, `decayNonlinearBound`, `axisNonlinearBound` and the hypothesis
`DecayingWeightLinks` are defined in `Interfaces/DecayingWeightLinks.lean`. The formulas
`FrozenProfile.badTermBound`, `stretchBound`, `weightTransportBound` and the hypotheses
`VelocityApproximation.IsRemainderBound`, `FrozenProfile.IsNonlocalBound` are defined in
`Interfaces/ForcingBounds.lean`, and `InequalityCertificates`, `ResidualCertificates` in
`Interfaces/Certificates.lean`. The bounds of the pieces of the forcing are
`FrozenProfile.abs_weightedForcing_le`, `FrozenProfile.abs_modifiedBadTerm_mul_le`,
`FrozenProfile.abs_modifiedBadTerm_mul_le_add`, `abs_stretchTerm_mul_le` and
`abs_weightTransport_le` of `Stability/WeightedForcing.lean`, which also defines
`ForcingBudget.Dominates`, `ForcingBudget.scaleState` and `IsSplitState`. The energy gives
`|W₁ⱼ| φⱼ ≤ E` by `abs_mul_decayWeight_le` and `|U_x(0)| ≤ μ₆ E + |u_x(ε̄)(0)|` by
`FrozenProfile.abs_modifiedStrain_le` (`Stability/GrowingWeights.lean`), and `|ω₁| φ₄ ≤ (τ₁/√2) E`
by `abs_omega_mul_axisWeight_le` (`Analysis/EnergyControl.lean`).

Each statement is a corollary of the one before it: `decayBudget` of `decayBudget_le`, that one of
`abs_weightedForcing_decayWeight_le`, and that one of the pointwise form
`abs_weightedForcing_decayWeight_le_of_couplings`, which is the general form. The same holds for
the axis weight. `Stability/GrowingWeights.lean` has the same chain for the growing weights
(`growBudget`).

`FrozenProfile.Spec.energy₄_lt_of_isBootstrapState` (`Stability/Bootstrap.lean`) uses `decayBudget`
and `axisBudget` for four of the sixteen components of `E₄`, with the hypotheses taken from the
certificate bundle; `SplitHistory.IsSplit.energy_lt` follows from it. For 3D Euler,
`Certificates.abs_weightedForcing_decayWeight_le_relaxed` and
`Certificates.axisScale_mul_abs_weightedForcing_le_relaxed`
(`EulerBlowup/Boundary/Stability/OnePointBounds.lean`) use the two pointwise forms and the two
scaling lemmas. The other results are used only in this module.

## What stays open

No table is computed here. The final inequalities (`InequalityCertificates`), the links
(`DecayingWeightLinks`), the residual tables (`ResidualCertificates`) and the tables of the
velocity remainder (`IsRemainderBound`, `IsNonlocalBound`) are hypotheses. For the bundle the first
two are the theorems `Certificates.inequality` and `Certificates.decayingWeight` of
`Stability/FarFieldGlue.lean`, which prove them for the glued tables from the fields `box`,
`farField`, `separatedPair`, `farPair` and `forcing_nonneg` of `NumericalBounds`; the others are
the fields `NumericalBounds.residual`, `VelocityEstimates.velocityRemainder` and
`VelocityEstimates.nonlocalBound`.

That the state is split (`IsSplitState`) and that the forcing budget dominates
(`ForcingBudget.Dominates`) are hypotheses here; along a split history they are
`SplitHistory.IsSplit.isSplitState` (`Stability/SplitState.lean`) and
`SplitHistory.IsSplit.dominates` (`Stability/FiniteRankStability.lean`). That the strain of the
stream `ψ̄ - φ̄^N` of the Poisson error is `c_ω(ε̄)` is a hypothesis; the bootstrap proves it from
`FrozenProfile.Spec` (`FrozenProfile.Spec.streamStrain_poissonErrorStream`,
`FrozenProfile.Spec.poissonStrain_eq`). That `W₁ᵢ ρ` solves its transport equation along
characteristics is not proved here; along a split history it is
`SplitHistory.IsSplit.solvesAlongPaths` (`Stability/ComponentCharacteristics.lean`).

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 5.3, (5.11)-(5.31),
  (5.104)-(5.114), Appendix D.1, (D.1)-(D.6), and Lemma A.2.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE.Hyperbolic.Transport
open scoped ENNReal

set_option linter.missingDocs true

variable {x : ℝ^2}

/-! ### The coupling bounds -/

section Couplings

variable {W₁ : PerturbationState} {E : ℝ}

/-- **The coupling bounds of (D.2)-(D.3)**: `|W₁ⱼ| φᵢ ≤ (φᵢ/φⱼ) E` on the quadrant when
`E₃ ≤ E`. The bad term and the stretching of the `i`-th equation contain the other components
`W₁ⱼ`, and this is how the energy bounds them in the weight `φᵢ`. Proof: the energy gives
`|W₁ⱼ| φⱼ ≤ E` (`abs_mul_decayWeight_le`), and the weights are positive on the quadrant. -/
theorem abs_mul_decayWeight_le_decayCoupling (hE : energy₃ W₁ ≤ ENNReal.ofReal E) (hE0 : 0 ≤ E)
    (hx : x ∈ quadrant) (i j : Fin 3) :
    |W₁.component j x| * decayWeight i x ≤ decayCoupling i E x j :=
  abs_mul_le_div_mul_of_abs_mul_le (decayWeight_pos j hx) (decayWeight_pos i hx).le
    (abs_mul_decayWeight_le hE hE0 hx j)

/-- **The coupling bounds of (D.5)**: on the quadrant, when `E₃ ≤ E`, `|ω₁| φ₄ ≤ (τ₁/√2) E` (the
axis term of `E₁`) and `|W₁ⱼ| φ₄ ≤ (φ₄/φⱼ) E` for `η₁`, `ξ₁`. These are the bounds of the three
components in the axis weight that the estimate of `ω₁ φ₄` uses. Proof: the axis term of `E₁`
bounds `ω₁` (`abs_omega_mul_axisWeight_le`); for `η₁` and `ξ₁` the energy gives `|W₁ⱼ| φⱼ ≤ E`
(`abs_mul_decayWeight_le`), and the weights are positive on the quadrant. -/
theorem abs_mul_axisWeight_le_axisCoupling (hE : energy₃ W₁ ≤ ENNReal.ofReal E) (hE0 : 0 ≤ E)
    (hx : x ∈ quadrant) (j : Fin 3) :
    |W₁.component j x| * axisWeight x ≤ axisCoupling E x j := by
  have hφ₄ := axisWeight_pos hx
  fin_cases j
  · have hE₁ : energy₁ W₁ ≤ ENNReal.ofReal E := ((le_max_left _ _).trans (le_max_left _ _)).trans hE
    have h := abs_omega_mul_axisWeight_le hE₁ hE0 hx
    rw [abs_mul, abs_of_pos hφ₄] at h
    simpa [axisCoupling] using h
  · simpa [axisCoupling] using abs_mul_le_div_mul_of_abs_mul_le (decayWeight_pos 1 hx) hφ₄.le
      (abs_mul_decayWeight_le hE hE0 hx 1)
  · simpa [axisCoupling] using abs_mul_le_div_mul_of_abs_mul_le (decayWeight_pos 2 hx) hφ₄.le
      (abs_mul_decayWeight_le hE hE0 hx 2)

end Couplings

/-! ### The bounds with the state tables scaled -/

/-- The decaying couplings are nonnegative on the quadrant for `E ≥ 0`. -/
theorem decayCoupling_nonneg {E : ℝ} (hE0 : 0 ≤ E) (hx : x ∈ quadrant) (i j : Fin 3) :
    0 ≤ decayCoupling i E x j :=
  mul_nonneg (div_nonneg (decayWeight_pos i hx).le (decayWeight_pos j hx).le) hE0

/-- **The nonlinear bound (D.3) with the state tables scaled by `s ≥ 1`** is at most `s` times
the bound, at a point of the quadrant where the residual table is nonnegative, for `a ≥ 0` and
`E ≥ 0`. The 3D Euler estimate uses it, where the forcing budget dominates only after its state
tables are scaled (`Certificates.abs_weightedForcing_decayWeight_le_relaxed`). Proof: the four
state tables enter linearly, while the strain coefficient `a ≥ 0` and the residual table, which do
not scale, are nonnegative. -/
theorem decayNonlinearBound_scaleState_le {br : ResidualBudget} {bf : ForcingBudget} {s a E : ℝ}
    (hs : 1 ≤ s) (ha : 0 ≤ a) (hE0 : 0 ≤ E) (hx : x ∈ quadrant) {i : Fin 3}
    (hbr : 0 ≤ br.decay i x) :
    decayNonlinearBound br (bf.scaleState s) a E i x ≤ s * decayNonlinearBound br bf a E i x := by
  have hst := stretchBound_smul_le (k := fun j ↦ bf.strainFreeGradient j x) hs ha
    (decayCoupling_nonneg hE0 hx i) i
  have hbr' : br.decay i x ≤ s * br.decay i x := le_mul_of_one_le_left hbr hs
  simp only [decayNonlinearBound, ForcingBudget.scaleState, weightTransportBound_smul]
  nlinarith [hst, hbr']

/-- **The nonlinear bound of (D.5) with the state tables scaled by `s ≥ 1`** is at most `s` times
the bound, at a point of the quadrant where the axis residual table is nonnegative, for `a ≥ 0` and
`E ≥ 0`. The 3D Euler estimate uses it for the axis component
(`Certificates.axisScale_mul_abs_weightedForcing_le_relaxed`). Proof: as for
`decayNonlinearBound_scaleState_le`, with the couplings of the axis weight, which are
nonnegative. -/
theorem axisNonlinearBound_scaleState_le {br : ResidualBudget} {bf : ForcingBudget} {s a E : ℝ}
    (hs : 1 ≤ s) (ha : 0 ≤ a) (hE0 : 0 ≤ E) (hx : x ∈ quadrant) (hbr : 0 ≤ br.axis x) :
    axisNonlinearBound br (bf.scaleState s) a E x ≤ s * axisNonlinearBound br bf a E x := by
  have hX : ∀ j, 0 ≤ axisCoupling E x j := by
    have hτ : (0 : ℝ) ≤ holderCoupling / √2 :=
      div_nonneg (by norm_num [holderCoupling]) (Real.sqrt_nonneg _)
    intro j
    fin_cases j <;> simp only [axisCoupling, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    · exact mul_nonneg hτ hE0
    · exact mul_nonneg (div_nonneg (axisWeight_pos hx).le (decayWeight_pos 1 hx).le) hE0
    · exact mul_nonneg (div_nonneg (axisWeight_pos hx).le (decayWeight_pos 2 hx).le) hE0
  have hst := stretchBound_smul_le (k := fun j ↦ bf.strainFreeGradient j x) hs ha hX 0
  have hbr' : br.axis x ≤ s * br.axis x := le_mul_of_one_le_left hbr hs
  simp only [axisNonlinearBound, ForcingBudget.scaleState, weightTransportBound_smul]
  have e : axisWeight x / decayWeight 0 x *
      (s * bf.finiteRankNonlinear 0 x + s * bf.residualOperator 0 x) =
      s * (axisWeight x / decayWeight 0 x *
        (bf.finiteRankNonlinear 0 x + bf.residualOperator 0 x)) := by ring
  rw [e]
  nlinarith [hst, hbr']

/-! ### The decaying-weight forcing and the stability conditions (D.4), (D.6) -/

section Forcing

variable {P : FrozenProfile} {A : VelocityApproximation} {br : ResidualBudget}
  {bf : ForcingBudget} {bs : StabilityTables} {W₁ W W₂ R : PerturbationState} {ψ₁ ψ : ℝ^2 → ℝ}

/-- The combined remainder `U_A = u_A(ω₁) + u_A(ε̄₁)` within the velocity bounds of (5.95) at `x`,
from the bound of the remainder of `ω₁` at `x` and the table of `u_A(ε̄₁)`. -/
private theorem abs_supWeight_mul_modifiedRemainder_le {E : ℝ}
    (hc : ∀ f, |f.supWeight x * A.remainder W₁.omega ψ₁ f x| ≤ bf.vorticityVelocity f x * E)
    (hB : bf.Dominates P A W₂ R ψ x) (f : VelocityComponent) :
    |f.supWeight x * P.modifiedRemainder A W₁.omega ψ₁ f x| ≤ bf.remainderBound E x f := by
  have he : P.modifiedRemainder A W₁.omega ψ₁ f x = A.remainder W₁.omega ψ₁ f x +
      A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x := rfl
  rw [he, mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hc f) (hB.poissonVelocity f))

/-- **The bad term within (D.2) at one point**: at a point `x` of the quadrant where the forcing
budget dominates, if the couplings `|W₁ⱼ| φᵢ ≤ (φᵢ/φⱼ) E` hold, the velocity remainder of `ω₁` is
within `c_f E` and its nonlocal part within `Uᵢ E`, then `|B_mod,i| φᵢ ≤ Lᵢ(φᵢ)`: the bad term is
within both the term-by-term bound and the combined bound of `decayLinearBound`. This is the
linear half of the bound of the forcing, and a table of (D.2) may use the smaller bound at each
point. Proof: `FrozenProfile.abs_modifiedBadTerm_mul_le` gives the term-by-term bound and
`FrozenProfile.abs_modifiedBadTerm_mul_le_add` the combined bound. -/
theorem abs_modifiedBadTerm_mul_le_decayLinearBound {E : ℝ} (hx : x ∈ quadrant)
    {i : Fin 3} (hX : ∀ j, |W₁.component j x| * decayWeight i x ≤ decayCoupling i E x j)
    (hc : ∀ f, |f.supWeight x * A.remainder W₁.omega ψ₁ f x| ≤ bf.vorticityVelocity f x * E)
    (hU : |(velocityTerm (A.remainder W₁.omega ψ₁) 0 P.state).component i x| * decayWeight i x ≤
      bf.vorticityNonlocal i x * E)
    (hB : bf.Dominates P A W₂ R ψ x) :
    |(P.modifiedBadTerm A W₁ ψ₁).component i x| * decayWeight i x ≤
      P.decayLinearBound bf E i x := by
  have hρ := (decayWeight_pos i hx).le
  exact le_min (P.abs_modifiedBadTerm_mul_le A W₁ ψ₁ hx hρ hX
      (abs_supWeight_mul_modifiedRemainder_le hc hB) i)
    (P.abs_modifiedBadTerm_mul_le_add A W₁ ψ₁ hx hρ hX hB.poissonVelocity hU)

/-- **The decaying-weight forcing at one point, (D.2) and (D.3)**: at a point `x` of the quadrant,
for `W = W₁ + Ŵ₂` with components differentiable within the closed upper half-plane at `x`, the
defect `κᵢ = 0` and `D²ᵢWᵢ(0) = D²ᵢŴ₂,ᵢ(0)`, if at `x` the couplings
`|W₁ⱼ| φᵢ ≤ (φᵢ/φⱼ) E` hold, the velocity remainder of `ω₁` is within `c_f E` and its nonlocal
part within `Uᵢ E`, `|U_x(0)| ≤ a` and the forcing budget dominates, then
`|Fᵢ(φᵢ)| ≤ Lᵢ(φᵢ) + NFᵢ(φᵢ)`, the bounds (D.2) and (D.3) at the level `E`. Only values at `x`
enter: an energy controls the state through the couplings, the two remainder bounds and `a`. So
the bootstrap applies it with the couplings that `E₄` gives, and the 3D Euler estimate with those
of its own energy. Proof: the forcing is at most the sum of its six pieces
(`FrozenProfile.abs_weightedForcing_le`); the bad term is within `Lᵢ(φᵢ)`, and the bounds of the
stretching, of the finite-rank nonlinearity, of the two residuals and of the transport of the
weight add up to `NFᵢ(φᵢ)`. -/
theorem abs_weightedForcing_decayWeight_le_of_couplings (hR : ResidualCertificates P A br)
    {E a : ℝ} (hW : W = W₁ + W₂) (hx : x ∈ quadrant)
    (hW₁ : ∀ j, DifferentiableWithinAt ℝ (W₁.component j) {y | 0 ≤ y 1} x)
    (hW₂ : ∀ j, DifferentiableWithinAt ℝ (W₂.component j) {y | 0 ≤ y 1} x) {i : Fin 3}
    (hκ : P.jetDefect A W W₂ ψ i = 0) (hJ : W.originJet i = W₂.originJet i)
    (hX : ∀ j, |W₁.component j x| * decayWeight i x ≤ decayCoupling i E x j)
    (hc : ∀ f, |f.supWeight x * A.remainder W₁.omega ψ₁ f x| ≤ bf.vorticityVelocity f x * E)
    (hU : |(velocityTerm (A.remainder W₁.omega ψ₁) 0 P.state).component i x| * decayWeight i x ≤
      bf.vorticityNonlocal i x * E)
    (ha : |P.modifiedStrain ψ| ≤ a) (hB : bf.Dominates P A W₂ R ψ x) :
    |P.weightedForcing A W₁ W W₂ R ψ₁ ψ (decayWeight i) i x| ≤
      P.decayLinearBound bf E i x + decayNonlinearBound br bf a E i x := by
  have hρ := decayWeight_pos i hx
  have hmain := P.abs_weightedForcing_le A (R := R) (ψ₁ := ψ₁) hW hx.2.le hW₁ hW₂ hρ.le hκ hJ
  -- (D.2): the modified bad term
  have hlin := abs_modifiedBadTerm_mul_le_decayLinearBound hx hX hc hU hB
  -- (D.3): the stretching `N_{W₁}`, the finite-rank nonlinearity, the residuals
  have hst := abs_stretchTerm_mul_le (k := fun j ↦ bf.strainFreeGradient j x) hρ.le ha
    hB.strainFreeGradient hX i
  have hN := hB.finiteRankNonlinear i
  have hRo := hB.residualOperator i
  have hF := hR.decay i x hx
  -- the transport of the weight
  have hT := abs_weightTransport_le (ρ := decayWeight i) (r := fun j ↦ bf.transportRatio j x)
    (Uu := P.modifiedVelocity ψ .u x) (Uv := P.modifiedVelocity ψ .v x) hx hB.transportRatio
  have hT0 := (abs_nonneg _).trans hT
  have hWi : |W₁.component i x * decayWeight i x| ≤ E := by
    have h := hX i
    rw [decayCoupling, div_self hρ.ne', one_mul] at h
    rw [abs_mul, abs_of_pos hρ]
    exact h
  have hTW := mul_le_mul hT hWi (abs_nonneg _) hT0
  unfold decayNonlinearBound
  linarith

/-- **The decaying-weight forcing (D.2), (D.3)**: under the bootstrap assumption `E₄ ≤ E_*`, for
a split state, at a point of the quadrant where the forcing budget dominates the nonlinear and
error pieces, the forcing of the weighted modified equation for `W₁ᵢ φᵢ` satisfies
`|Fᵢ(φᵢ)| ≤ Lᵢ(φᵢ) + NFᵢ(φᵢ)` with the tables of (D.4). The inputs are the decaying-weight links,
the residual certificates (the table `|F̄_loc,i φᵢ|`), a coefficient table for the velocity
remainder of `ω₁` (`IsRemainderBound`; in the bundle the field
`VelocityEstimates.velocityRemainder`), a table of its nonlocal parts (`IsNonlocalBound`) and the
identification `u_x(ε̄)(0)` of the strain of the Poisson-error stream. This is the first
inequality of (A.11) for the decaying-weight components.
Proof: the pointwise form `abs_weightedForcing_decayWeight_le_of_couplings` at the level `E_*`,
where `E₄ ≤ E_*` gives the couplings, the two remainder bounds and
`|U_x(0)| ≤ μ₆ E_* + |u_x(ε̄)(0)|` (`FrozenProfile.abs_modifiedStrain_le`); then the tables
dominate the two bounds (`DecayingWeightLinks.linear`, `DecayingWeightLinks.nonlinear`). -/
theorem abs_weightedForcing_decayWeight_le (hR : ResidualCertificates P A br)
    (hL : DecayingWeightLinks P br bf bs) (hc : A.IsRemainderBound bf.vorticityVelocity)
    (hU : P.IsNonlocalBound A bf.vorticityNonlocal)
    (hε : streamStrain P.poissonErrorStream = P.poissonStrain)
    (hS : IsSplitState P A W₁ W W₂ ψ₁ ψ) (hE : energy₄ W₁ W ≤ ENNReal.ofReal energyThreshold)
    (hx : x ∈ quadrant) (hB : bf.Dominates P A W₂ R ψ x) (i : Fin 3) :
    |P.weightedForcing A W₁ W W₂ R ψ₁ ψ (decayWeight i) i x| ≤
      bs.linearDecay i x + bs.nonlinearDecay i x := by
  set E : ℝ := (energyThreshold : ℝ)
  have hE0 : 0 ≤ E := by norm_num [E, energyThreshold]
  have hE₃ : energy₃ W₁ ≤ ENNReal.ofReal E := (le_max_left _ _).trans hE
  exact (abs_weightedForcing_decayWeight_le_of_couplings hR hS.add hx
    (hS.differentiable₁ x hx) (hS.differentiable₂ x hx) (hS.jetDefect i)
    (congrFun hS.originJet i) (fun j ↦ abs_mul_decayWeight_le_decayCoupling hE₃ hE0 hx i j)
    (fun f ↦ hc W₁ ψ₁ E hE0 hS.odd hS.stream hE₃ x hx f)
    (hU W₁ ψ₁ E hE0 hS.odd hS.stream hE₃ x hx i)
    (P.abs_modifiedStrain_le hS.strain hε hE hE0) hB).trans
    (add_le_add (hL.linear i x hx) (hL.nonlinear i x hx))

/-- **The axis forcing at one point, (D.5)**: in the situation of
`abs_weightedForcing_decayWeight_le_of_couplings` for the component `ω₁` with the axis weight
`φ₄`, with the couplings `|W₁ⱼ| φ₄ ≤ axisCoupling E x j` at `x`,
`|F₁(φ₄)| ≤ L₁(φ₄) + NF₁(φ₄)`, the unscaled bounds of (D.5) at the level `E`. No table of the
nonlocal parts enters. The bootstrap and the 3D Euler estimate apply it as they apply the
decaying-weight form. Proof: as for the decaying weights, with the term-by-term bound of the bad
term; the tables of `N_{Ŵ₂,1}` and `R_loc,1`, which are given in the weight `φ₁`, are multiplied
by `φ₄/φ₁`, and the local residual has its own table `|F̄_loc,1 φ₄|`. -/
theorem abs_weightedForcing_axisWeight_le_of_couplings (hR : ResidualCertificates P A br)
    {E a : ℝ} (hW : W = W₁ + W₂) (hx : x ∈ quadrant)
    (hW₁ : ∀ j, DifferentiableWithinAt ℝ (W₁.component j) {y | 0 ≤ y 1} x)
    (hW₂ : ∀ j, DifferentiableWithinAt ℝ (W₂.component j) {y | 0 ≤ y 1} x)
    (hκ : P.jetDefect A W W₂ ψ 0 = 0) (hJ : W.originJet 0 = W₂.originJet 0)
    (hX : ∀ j, |W₁.component j x| * axisWeight x ≤ axisCoupling E x j)
    (hc : ∀ f, |f.supWeight x * A.remainder W₁.omega ψ₁ f x| ≤ bf.vorticityVelocity f x * E)
    (ha : |P.modifiedStrain ψ| ≤ a) (hB : bf.Dominates P A W₂ R ψ x) :
    |P.weightedForcing A W₁ W W₂ R ψ₁ ψ axisWeight 0 x| ≤
      P.axisLinearBound bf E x + axisNonlinearBound br bf a E x := by
  have hρ := axisWeight_pos hx
  have hφ := decayWeight_pos 0 hx
  have hmain := P.abs_weightedForcing_le A (R := R) (ψ₁ := ψ₁) hW hx.2.le hW₁ hW₂ hρ.le hκ hJ
  -- the linear part of (D.5)
  have hlin := P.abs_modifiedBadTerm_mul_le A W₁ ψ₁ hx hρ.le hX
    (abs_supWeight_mul_modifiedRemainder_le hc hB) 0
  -- the nonlinear part of (D.5)
  have hst := abs_stretchTerm_mul_le (k := fun j ↦ bf.strainFreeGradient j x) hρ.le ha
    hB.strainFreeGradient hX 0
  have hN := abs_mul_le_div_mul_of_abs_mul_le hφ hρ.le (hB.finiteRankNonlinear 0)
  have hRo := abs_mul_le_div_mul_of_abs_mul_le hφ hρ.le (hB.residualOperator 0)
  have hF : |(P.localResidual A).component 0 x| * axisWeight x ≤ br.axis x := hR.axis x hx
  have hT := abs_weightTransport_le (ρ := axisWeight) (r := fun j ↦ bf.transportRatio j x)
    (Uu := P.modifiedVelocity ψ .u x) (Uv := P.modifiedVelocity ψ .v x) hx hB.transportRatio
  have hT0 := (abs_nonneg _).trans hT
  have hW0 : |W₁.component 0 x * axisWeight x| ≤ holderCoupling / √2 * E := by
    rw [abs_mul, abs_of_pos hρ]
    simpa [axisCoupling] using hX 0
  have hTW := mul_le_mul hT hW0 (abs_nonneg _) hT0
  have h1 : axisWeight x / decayWeight 0 x *
      (bf.finiteRankNonlinear 0 x + bf.residualOperator 0 x) =
      axisWeight x / decayWeight 0 x * bf.finiteRankNonlinear 0 x +
        axisWeight x / decayWeight 0 x * bf.residualOperator 0 x := by ring
  unfold FrozenProfile.axisLinearBound axisNonlinearBound
  linarith

/-- **The axis forcing (D.5)**: under the bootstrap assumption `E₄ ≤ E_*`, for a split state, at
a point of the quadrant where the forcing budget dominates, the forcing of the weighted modified
equation for `ω₁ φ₄` satisfies `(√2/τ₁) |F₁(φ₄)| ≤ (√2/τ₁)(L₁(φ₄) + NF₁(φ₄))` with the tables of
(D.6). This is the first inequality of (A.11) for the axis component, whose coupling in `E₄` is
`√2/τ₁`. Proof: the pointwise form `abs_weightedForcing_axisWeight_le_of_couplings` at the level
`E_*` with the couplings and bounds that `E₄ ≤ E_*` gives, then the links
`DecayingWeightLinks.axisLinear` and `DecayingWeightLinks.axisNonlinear`, and the factor
`√2/τ₁ ≥ 0`. -/
theorem axisScale_mul_abs_weightedForcing_le (hR : ResidualCertificates P A br)
    (hL : DecayingWeightLinks P br bf bs) (hc : A.IsRemainderBound bf.vorticityVelocity)
    (hε : streamStrain P.poissonErrorStream = P.poissonStrain)
    (hS : IsSplitState P A W₁ W W₂ ψ₁ ψ) (hE : energy₄ W₁ W ≤ ENNReal.ofReal energyThreshold)
    (hx : x ∈ quadrant) (hB : bf.Dominates P A W₂ R ψ x) :
    √2 / holderCoupling * |P.weightedForcing A W₁ W W₂ R ψ₁ ψ axisWeight 0 x| ≤
      √2 / holderCoupling * (bs.linearAxis x + bs.nonlinearAxis x) := by
  set E : ℝ := (energyThreshold : ℝ)
  have hE0 : 0 ≤ E := by norm_num [E, energyThreshold]
  have hE₃ : energy₃ W₁ ≤ ENNReal.ofReal E := (le_max_left _ _).trans hE
  have hc0 : (0 : ℝ) ≤ √2 / holderCoupling :=
    div_nonneg (Real.sqrt_nonneg _) (by norm_num [holderCoupling])
  have h := abs_weightedForcing_axisWeight_le_of_couplings hR hS.add hx
    (hS.differentiable₁ x hx) (hS.differentiable₂ x hx) (hS.jetDefect 0)
    (congrFun hS.originJet 0) (fun j ↦ abs_mul_axisWeight_le_axisCoupling hE₃ hE0 hx j)
    (fun f ↦ hc W₁ ψ₁ E hE0 hS.odd hS.stream hE₃ x hx f)
    (P.abs_modifiedStrain_le hS.strain hε hE hE0) hB
  exact mul_le_mul_of_nonneg_left
    (h.trans (add_le_add (hL.axisLinear x hx) (hL.axisNonlinear x hx))) hc0

/-- **(D.4) as the hypothesis (A.11) of Lemma A.2 for the decaying-weight components**: in the
situation of `abs_weightedForcing_decayWeight_le`, with the final inequalities, the budget
`H = linearDecay + nonlinearDecay` satisfies `|Fᵢ(φᵢ)| ≤ H`, `H ≤ M` for the common bound `M` of
the tables, and `H ≤ -d^num_{i,L}(φᵢ) E_* - λ E_*`. These are the three inequalities that
Lemma A.2 asks of a component at one time and one point. Proof: the first is
`abs_weightedForcing_decayWeight_le` and the second is `InequalityCertificates.bounded`; the third
is (D.4) for the table `dampDecay`, which bounds the damping coefficient from above
(`InequalityCertificates.decay`, `InequalityCertificates.dampDecay_le`). -/
theorem decayBudget_le {rate : ℝ} (hI : InequalityCertificates P rate bs)
    (hR : ResidualCertificates P A br) (hL : DecayingWeightLinks P br bf bs)
    (hc : A.IsRemainderBound bf.vorticityVelocity) (hU : P.IsNonlocalBound A bf.vorticityNonlocal)
    (hε : streamStrain P.poissonErrorStream = P.poissonStrain)
    (hS : IsSplitState P A W₁ W W₂ ψ₁ ψ) (hE : energy₄ W₁ W ≤ ENNReal.ofReal energyThreshold)
    (hx : x ∈ quadrant) (hB : bf.Dominates P A W₂ R ψ x) (i : Fin 3) :
    |P.weightedForcing A W₁ W W₂ R ψ₁ ψ (decayWeight i) i x| ≤
        bs.linearDecay i x + bs.nonlinearDecay i x ∧
      bs.linearDecay i x + bs.nonlinearDecay i x ≤ bs.offDiagonalBound ∧
      bs.linearDecay i x + bs.nonlinearDecay i x ≤
        -P.dampingCoefficient i (decayWeight i) x * energyThreshold - rate * energyThreshold := by
  refine ⟨abs_weightedForcing_decayWeight_le hR hL hc hU hε hS hE hx hB i,
    (hI.bounded.1 i x hx).1, ?_⟩
  have hd := hI.decay i x hx
  have hdd := hI.dampDecay_le i x hx
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  linarith [mul_le_mul_of_nonneg_right hdd hE0]

/-- `√2/τ₁ ≤ 1`. -/
private theorem axisScale_le_one : √2 / (holderCoupling : ℝ) ≤ 1 := by
  rw [div_le_one (by norm_num [holderCoupling])]
  have h : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h5 : (2 : ℝ) ≤ holderCoupling := by norm_num [holderCoupling]
  linarith

/-- **(D.6) as the hypothesis (A.11) of Lemma A.2 for the axis component**: in the situation of
`axisScale_mul_abs_weightedForcing_le`, with the final inequalities, the budget
`H = (√2/τ₁)(linearAxis + nonlinearAxis)` satisfies `(√2/τ₁) |F₁(φ₄)| ≤ H`, `H ≤ M` (because
`√2/τ₁ < 1` and `linearAxis + nonlinearAxis ≤ M`), and `H ≤ -d^num_{1,L}(φ₄) E_* - λ E_*`. These
are the three inequalities that Lemma A.2 asks of the axis component at one time and one point.
Proof: the first is `axisScale_mul_abs_weightedForcing_le`; it also shows that
`linearAxis + nonlinearAxis` is nonnegative, so the factor `√2/τ₁ ≤ 1` can be dropped in the
second; the third is (D.6) for the table `dampAxis`, which bounds the damping coefficient from
above (`InequalityCertificates.axis`, `InequalityCertificates.dampAxis_le`). -/
theorem axisBudget_le {rate : ℝ} (hI : InequalityCertificates P rate bs)
    (hR : ResidualCertificates P A br) (hL : DecayingWeightLinks P br bf bs)
    (hc : A.IsRemainderBound bf.vorticityVelocity)
    (hε : streamStrain P.poissonErrorStream = P.poissonStrain)
    (hS : IsSplitState P A W₁ W W₂ ψ₁ ψ) (hE : energy₄ W₁ W ≤ ENNReal.ofReal energyThreshold)
    (hx : x ∈ quadrant) (hB : bf.Dominates P A W₂ R ψ x) :
    √2 / holderCoupling * |P.weightedForcing A W₁ W W₂ R ψ₁ ψ axisWeight 0 x| ≤
        √2 / holderCoupling * (bs.linearAxis x + bs.nonlinearAxis x) ∧
      √2 / holderCoupling * (bs.linearAxis x + bs.nonlinearAxis x) ≤ bs.offDiagonalBound ∧
      √2 / holderCoupling * (bs.linearAxis x + bs.nonlinearAxis x) ≤
        -P.dampingCoefficient 0 axisWeight x * energyThreshold - rate * energyThreshold := by
  have h := axisScale_mul_abs_weightedForcing_le hR hL hc hε hS hE hx hB
  have hc0 : (0 : ℝ) < √2 / holderCoupling :=
    div_pos (by positivity) (by norm_num [holderCoupling])
  have hLN : 0 ≤ bs.linearAxis x + bs.nonlinearAxis x := by
    have := (mul_nonneg hc0.le (abs_nonneg _)).trans h
    exact nonneg_of_mul_nonneg_right (by linarith) hc0
  refine ⟨h, ?_, ?_⟩
  · calc √2 / holderCoupling * (bs.linearAxis x + bs.nonlinearAxis x)
        ≤ 1 * (bs.linearAxis x + bs.nonlinearAxis x) :=
          mul_le_mul_of_nonneg_right axisScale_le_one hLN
      _ ≤ bs.offDiagonalBound := by rw [one_mul]; exact hI.bounded.2.1 x hx
  · have hd := hI.axis x hx
    have hdd := hI.dampAxis_le x hx
    have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
    linarith [mul_le_mul_of_nonneg_right hdd hE0]

/-- The bootstrap gives `E₄ ≤ E_*` at the current time. -/
private theorem energy₄_le_of_runningMax_lt {W₁ W : ℝ → PerturbationState} {t : ℝ}
    (ht : 0 ≤ t)
    (hmax : runningMax (fun s ↦ energy₄ (W₁ s) (W s)) t < ENNReal.ofReal energyThreshold) :
    energy₄ (W₁ t) (W t) ≤ ENNReal.ofReal energyThreshold :=
  (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ energy₄ (W₁ s) (W s)) t ⟨ht, le_rfl⟩).trans hmax.le

/-- **The decaying-weight components of `E₄` in the bootstrap (A.11)**: if at every time of
`[0, T]` at which the running maximum of `E₄` is below `E_*` the state is split and the forcing
budget dominates on the quadrant, then for the components `EnergyComponent.decay i` the forcing of
`FrozenProfile.weightedForcing`, the damping `-d^num_{i,L}(φᵢ)` and the budget
`linearDecay + nonlinearDecay` supply the `hbudget` inequalities of `energy₄_lt_of_bootstrap_of_pos`
for these components, with the common bound `M = offDiagonalBound` and the margin `ε₀ = λ E_*`. The
characteristic form, the continuity of `E₄`, the initial bound, `0 < ε₀` (from
`ScalarInequalities.rate_pos`) and `0 ≤ M` are separate inputs. The inequalities are the weak ones
of that Lean form of Lemma A.2; Part I (A.11) prints strict ones. The bootstrap of the bundle,
`FrozenProfile.Spec.energy₄_lt_of_isBootstrapState`, uses this statement for the three
decaying-weight components. Proof: at such a time `E₄ ≤ E_*`, because the energy is at most its
running maximum, so `decayBudget_le` applies at every point of the quadrant; the coupling of these
components in `E₄` is `1`. -/
theorem decayBudget {rate : ℝ} (hI : InequalityCertificates P rate bs)
    (hR : ResidualCertificates P A br) (hL : DecayingWeightLinks P br bf bs)
    (hc : A.IsRemainderBound bf.vorticityVelocity) (hU : P.IsNonlocalBound A bf.vorticityNonlocal)
    (hε : streamStrain P.poissonErrorStream = P.poissonStrain)
    {W₁ W W₂ R : ℝ → PerturbationState} {ψ₁ ψ : ℝ → ℝ^2 → ℝ} {T : ℝ}
    (hstate : ∀ t ∈ Icc 0 T,
      runningMax (fun s ↦ energy₄ (W₁ s) (W s)) t < ENNReal.ofReal energyThreshold →
        IsSplitState P A (W₁ t) (W t) (W₂ t) (ψ₁ t) (ψ t) ∧
          ∀ x ∈ quadrant, bf.Dominates P A (W₂ t) (R t) (ψ t) x) :
    ∀ t ∈ Icc 0 T,
      runningMax (fun s ↦ energy₄ (W₁ s) (W s)) t < ENNReal.ofReal energyThreshold →
        ∀ (i : Fin 3), ∀ x ∈ (EnergyComponent.decay i).domain,
          (EnergyComponent.decay i).scale *
              |P.weightedForcing A (W₁ t) (W t) (W₂ t) (R t) (ψ₁ t) (ψ t) (decayWeight i) i x| ≤
            bs.linearDecay i x + bs.nonlinearDecay i x ∧
          bs.linearDecay i x + bs.nonlinearDecay i x ≤ bs.offDiagonalBound ∧
          bs.linearDecay i x + bs.nonlinearDecay i x ≤
            -P.dampingCoefficient i (decayWeight i) x * energyThreshold -
              rate * energyThreshold := by
  intro t ht hmax i x hx
  obtain ⟨hS, hB⟩ := hstate t ht hmax
  have h := decayBudget_le hI hR hL hc hU hε hS (energy₄_le_of_runningMax_lt ht.1 hmax) hx
    (hB x hx) i
  simp only [EnergyComponent.scale, one_mul]
  exact h

/-- **The axis component of `E₄` in the bootstrap (A.11)**: in the situation of `decayBudget`,
for the component `EnergyComponent.axis` the forcing of `FrozenProfile.weightedForcing` with the
weight `φ₄`, the damping `-d^num_{1,L}(φ₄)` and the budget `(√2/τ₁)(linearAxis + nonlinearAxis)`
supply the `hbudget` inequalities of `energy₄_lt_of_bootstrap_of_pos` with `M = offDiagonalBound`
and `ε₀ = λ E_*`. The bootstrap of the bundle, `FrozenProfile.Spec.energy₄_lt_of_isBootstrapState`,
uses this statement for the axis component. Proof: at such a time `E₄ ≤ E_*`, so `axisBudget_le`
applies at every point of the quadrant; the coupling `√2/τ₁` of the component is the factor of
the budget. -/
theorem axisBudget {rate : ℝ} (hI : InequalityCertificates P rate bs)
    (hR : ResidualCertificates P A br) (hL : DecayingWeightLinks P br bf bs)
    (hc : A.IsRemainderBound bf.vorticityVelocity)
    (hε : streamStrain P.poissonErrorStream = P.poissonStrain)
    {W₁ W W₂ R : ℝ → PerturbationState} {ψ₁ ψ : ℝ → ℝ^2 → ℝ} {T : ℝ}
    (hstate : ∀ t ∈ Icc 0 T,
      runningMax (fun s ↦ energy₄ (W₁ s) (W s)) t < ENNReal.ofReal energyThreshold →
        IsSplitState P A (W₁ t) (W t) (W₂ t) (ψ₁ t) (ψ t) ∧
          ∀ x ∈ quadrant, bf.Dominates P A (W₂ t) (R t) (ψ t) x) :
    ∀ t ∈ Icc 0 T,
      runningMax (fun s ↦ energy₄ (W₁ s) (W s)) t < ENNReal.ofReal energyThreshold →
        ∀ x ∈ EnergyComponent.axis.domain,
          EnergyComponent.axis.scale *
              |P.weightedForcing A (W₁ t) (W t) (W₂ t) (R t) (ψ₁ t) (ψ t) axisWeight 0 x| ≤
            √2 / holderCoupling * (bs.linearAxis x + bs.nonlinearAxis x) ∧
          √2 / holderCoupling * (bs.linearAxis x + bs.nonlinearAxis x) ≤ bs.offDiagonalBound ∧
          √2 / holderCoupling * (bs.linearAxis x + bs.nonlinearAxis x) ≤
            -P.dampingCoefficient 0 axisWeight x * energyThreshold - rate * energyThreshold := by
  intro t ht hmax x hx
  obtain ⟨hS, hB⟩ := hstate t ht hmax
  exact axisBudget_le hI hR hL hc hε hS (energy₄_le_of_runningMax_lt ht.1 hmax) hx (hB x hx)

end Forcing

end Boussinesq.BoundaryBlowup
