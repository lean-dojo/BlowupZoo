/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.Bootstrap
import BoussinesqBlowup.Boundary.Stability.NonlinearTables

/-!
# The one-point, Hölder and scalar budgets are nonnegative

## Motivation

Are the budgets of the sixteen components of `E₄` nonnegative? Only then is a forcing that
vanishes at a point or at a pair of points within its budget there. This module proves the
nonnegativity for every bundle (step 4 of the outline, the bootstrap; the results are used for
the relaxed budgets and by the bootstrap of 3D Euler; question `bb-steps`).

## The idea

The budgets `L + NF` of the one-point components of `E₄` (Part I (D.2)-(D.9)) and the two-point
budgets `linearHolder + nonlinearHolder` of the Hölder components ((D.12)-(D.16)) dominate,
through the links of the bundle, bound formulas built from nonnegative tables, weights and
couplings, so they are nonnegative at every point and every pair of distinct points of the
quadrant. A forcing that vanishes at a point or a pair is then within its budget there; the inner
estimate of 3D Euler uses this beyond the support of the solution, where the Euler forcings
vanish.

The six scalar budgets are nonnegative as well: they are built from the strain certificates, the
finite-rank budget and sums of absolute values and squares.

The argument uses no estimate of a solution. The bundle does not say that the tables of the
final inequalities are nonnegative. It says that each table dominates a formula. Each formula is
a sum of products, or a minimum of such sums, of quantities that are nonnegative: the tables of
the forcing budget, the weights and their ratios on the quadrant, the couplings of `E₄`, the
threshold `E_*`, absolute values of the profile and of its derivatives, and tables that
themselves dominate nonnegative quantities. So the formula is nonnegative, and with it the table.

## Main results

* `Certificates.linearDecay_nonneg`, `Certificates.linearAxis_nonneg`,
  `Certificates.linearGrow_nonneg`, `Certificates.linearHolder_nonneg`: the linear tables are
  nonnegative on the quadrant and on its ordered pairs of distinct points (all bundles
  `Certificates P D B`).
* `Certificates.componentBudget_decay_nonneg`, `Certificates.componentBudget_axis_nonneg`,
  `Certificates.componentBudget_grow_nonneg`: the budgets of the seven one-point components are
  nonnegative at every point of the quadrant (all bundles).
* `FrozenProfile.linearHolderBound_nonneg`: the linear Hölder coefficient is nonnegative (all
  profiles, velocity budgets, pairs of points of the quadrant and levels `E ≥ 0`).
  `Certificates.nonlinearHolderBound_nonneg`: the bound of the nonlinear Hölder forcing by the
  tables is nonnegative on ordered pairs, with the envelope lemmas
  `Certificates.transportEnvelope_nonneg`, `Certificates.stretchEnvelope_nonneg` and
  `Certificates.finiteRankEnvelope_nonneg` (all bundles).
* `Certificates.holderBudget_nonneg`: the budgets of the three Hölder components are nonnegative
  at every pair of distinct points of the quadrant (all bundles).
* `Certificates.strainFiniteRank_nonneg` and `Certificates.scalarBudget_nonneg`: the finite-rank
  budget `N_{Ŵ₂,ode}` and the six scalar budgets are nonnegative (all bundles).

## Relations

The budgets are `FrozenProfile.componentBudget` (`Stability/Bootstrap.lean`),
`StabilityTables.holderBudget` (`Stability/HolderEstimate.lean`) and `FrozenProfile.scalarBudget`
(`Stability/ScalarComponents.lean`). The links of the tables on the whole quadrant are
`Certificates.decayingWeight`, `Certificates.growingWeight`, `Certificates.holderLinear` and
`Certificates.nonlinearHolder` (`Stability/FarFieldGlue.lean`). The formulas are defined in
`Interfaces/DecayingWeightLinks.lean`, `Interfaces/GrowingWeightLinks.lean`,
`Interfaces/HolderBounds.lean`, `Interfaces/NonlinearBudget.lean` and
`Interfaces/NonlinearTables.lean`. The module uses `FrozenProfile.badTermBound_nonneg`
(`Stability/WeightedForcing.lean`), `FrozenProfile.decayLinearBound_nonneg`
(`Stability/FarFieldInequalities.lean`) and `Certificates.coefficient_nonneg`
(`FiniteRank/CoefficientBounds.lean`). The statements on the one-point budgets and on the Hölder
budget follow from the four statements on the linear tables and from the nonnegativity of the
nonlinear bound formulas, which the nonlinear tables dominate.

`Stability/Margins.lean` uses the four statements on the linear tables: they are the parts of the
budgets that a relaxation of the nonlinear tables does not multiply. `Stability/RelaxedTables.lean`
uses the three envelope lemmas and auxiliary lemmas of this module
(`Certificates.finiteRankVelocity_nonneg`, `Certificates.range_nonneg`,
`Certificates.strainFreeIncrement_nonneg`, `productBound_nonneg`, `remainderPathBound_nonneg`,
`holderGapRateModulus_nonneg`). For 3D Euler,
`EulerBlowup/Boundary/Stability/OnePointComponents.lean` uses the three one-point budgets,
`EulerBlowup/Boundary/Stability/TwoPointBounds.lean` uses `Certificates.holderBudget_nonneg`,
`EulerBlowup/Boundary/Stability/ScalarBounds.lean` uses `Certificates.scalarBudget_nonneg`, and
`EulerBlowup/Boundary/Stability/StrainForcingEstimate.lean` uses
`Certificates.strainFiniteRank_nonneg`. No other module uses
`FrozenProfile.linearHolderBound_nonneg` or `Certificates.nonlinearHolderBound_nonneg`.

## What stays open

No table is computed and no bound better than zero is proved. The statements rest on hypotheses
of the bundle: the nonnegativity of the forcing tables (`NumericalBounds.forcing_nonneg`), the
links of the tables, and the fields of `NumericalBounds` in which a table is nonnegative or
dominates a nonnegative quantity: `residual`, `strainBounds`, `spaceTimeBounds`, `poissonError`,
`coefficient_ge`, `nonlinearTables`, `range_ge`, `holderLocalResidual_ge` and
`holderResidualOperator_ge`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Appendix D.1, (D.2)-(D.9),
  (D.12)-(D.16).
-/

@[expose] public section

namespace Boussinesq.BoundaryBlowup

open Set

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- The bound `stretchBound a k X` is nonnegative for nonnegative inputs. -/
theorem stretchBound_nonneg {a : ℝ} {k X : Fin 3 → ℝ} (ha : 0 ≤ a) (hk : ∀ j, 0 ≤ k j)
    (hX : ∀ j, 0 ≤ X j) (i : Fin 3) : 0 ≤ stretchBound a k X i := by
  have := hk 0
  have := hk 1
  have := hk 2
  have := hX 0
  have := hX 1
  have := hX 2
  fin_cases i
  · change 0 ≤ a * X 0
    positivity
  · change 0 ≤ (a + k 0) * X 1 + k 1 * X 2
    positivity
  · change 0 ≤ k 2 * X 1 + (3 * a + k 0) * X 2
    positivity

/-- The coefficient `𝓣_wg` of the transport of a weight is nonnegative for nonnegative ratios. -/
theorem weightTransportBound_nonneg {r : Fin 2 → ℝ} (hr : ∀ j, 0 ≤ r j) (ρ : ℝ^2 → ℝ)
    (x : ℝ^2) : 0 ≤ weightTransportBound r ρ x := by
  have := hr 0
  have := hr 1
  unfold weightTransportBound
  positivity

namespace Certificates

/-- The coupling of the vorticity-strain rate `|U_x(0)| ≤ μ₆ E_* + |u_x(ε̄)(0)|` is nonnegative. -/
private theorem strainRate_nonneg (P : FrozenProfile) :
    (0 : ℝ) ≤ scalarScale 2 * energyThreshold + |P.poissonStrain| := by
  have : (0 : ℝ) ≤ scalarScale 2 * energyThreshold := by
    norm_num [scalarScale, energyThreshold]
  positivity

/-- The linear tables `Lᵢ(φᵢ)` of (D.2) are nonnegative on the quadrant: they dominate the bound of
the bad term, built from nonnegative tables and couplings. The linear table is the part of the
budget that a relaxation of the nonlinear table does not multiply, and
`Certificates.componentBudget_scaleNonlinear_le_add` uses its sign. Proof: the link
`DecayingWeightLinks.linear` and `FrozenProfile.decayLinearBound_nonneg`. -/
theorem linearDecay_nonneg (C : Certificates P D B) (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    0 ≤ B.stability.linearDecay i x :=
  (P.decayLinearBound_nonneg C.forcing_nonneg (by norm_num [energyThreshold]) i hx).trans
    (C.decayingWeight.linear i x hx)

/-- The linear table `L₁(φ₄)` of (D.5) is nonnegative on the quadrant. It is used as
`linearDecay_nonneg`, for the axis component. Proof: the table dominates the bound of the bad term
of the vorticity equation in the weight `φ₄` (`DecayingWeightLinks.axisLinear`). That bound is
nonnegative because the coupling bounds of `|W₁ⱼ| φ₄` and the velocity bounds are
(`FrozenProfile.badTermBound_nonneg`). -/
theorem linearAxis_nonneg (C : Certificates P D B) {x : ℝ^2} (hx : x ∈ quadrant) :
    0 ≤ B.stability.linearAxis x := by
  obtain ⟨hvv, hpv, -, -, -⟩ := C.forcing_nonneg x hx
  have hE : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hτ : (0 : ℝ) ≤ holderCoupling / √2 := by
    have : (0 : ℝ) ≤ holderCoupling := by norm_num [holderCoupling]
    positivity
  have hX : ∀ j, 0 ≤ axisCoupling energyThreshold x j := fun j ↦ by
    have h1 : 0 ≤ axisWeight x / decayWeight 1 x :=
      div_nonneg (axisWeight_pos hx).le (decayWeight_pos 1 hx).le
    have h2 : 0 ≤ axisWeight x / decayWeight 2 x :=
      div_nonneg (axisWeight_pos hx).le (decayWeight_pos 2 hx).le
    fin_cases j
    · change 0 ≤ holderCoupling / √2 * energyThreshold
      positivity
    · change 0 ≤ axisWeight x / decayWeight 1 x * energyThreshold
      positivity
    · change 0 ≤ axisWeight x / decayWeight 2 x * energyThreshold
      positivity
  have hK : ∀ f, 0 ≤ B.forcing.remainderBound energyThreshold x f := fun f ↦
    add_nonneg (mul_nonneg (hvv f) hE) (hpv f)
  exact (P.badTermBound_nonneg hx (axisWeight_pos hx).le hX hK 0).trans
    (C.decayingWeight.axisLinear x hx)

/-- The linear tables `Lᵢ(φ_{g,i})` of (D.7) are nonnegative on the quadrant. It is used as
`linearDecay_nonneg`, for the growing-weight components. Proof: the table dominates the bound of
the bad term in the weight `φ_{g,i}` (`GrowingWeightLinks.linear`), which is nonnegative because
its coupling bounds and velocity bounds are (`FrozenProfile.badTermBound_nonneg`). -/
theorem linearGrow_nonneg (C : Certificates P D B) (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    0 ≤ B.stability.linearGrow i x := by
  obtain ⟨hvv, hpv, -, -, -⟩ := C.forcing_nonneg x hx
  have hE : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hX : ∀ j, 0 ≤ growRatio j i x * energyThreshold := fun j ↦ by
    have h1 := (decayWeight_pos j hx).le
    have h2 : 0 ≤ growScale j * growWeight j x :=
      mul_nonneg (EnergyComponent.scale_pos (.grow j)).le (growWeight_pos j hx).le
    exact mul_nonneg (mul_nonneg (growWeight_pos i hx).le
      (le_min (inv_nonneg.mpr h1) (inv_nonneg.mpr h2))) hE
  have hK : ∀ f, 0 ≤ B.forcing.vorticityVelocity f x * energyThreshold +
      B.forcing.poissonVelocity f x := fun f ↦ add_nonneg (mul_nonneg (hvv f) hE) (hpv f)
  exact (P.badTermBound_nonneg hx (growWeight_pos i hx).le hX hK i).trans
    (C.growingWeight.linear i x hx)

/-- **The budgets `Lᵢ(φᵢ) + NFᵢ(φᵢ)` of the decaying-weight components are nonnegative** on the
quadrant. The one-point estimate of 3D Euler uses it beyond the support of the solution, where
the Euler forcing vanishes. Proof: the linear table is nonnegative (`linearDecay_nonneg`), and the
nonlinear table dominates the bound (D.3): the transport of the weight, the stretching bound and
the tables of the finite-rank nonlinearity, of the local residual and of the residual operator,
all nonnegative. -/
theorem componentBudget_decay_nonneg (C : Certificates P D B) (i : Fin 3) {x : ℝ^2}
    (hx : x ∈ quadrant) (t : ℝ) : 0 ≤ P.componentBudget D B (.decay i) x t := by
  have hL := C.decayingWeight
  obtain ⟨-, -, htr, hsg, hfr, -⟩ := C.forcing_nonneg x hx
  have hE : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hX : ∀ j, 0 ≤ decayCoupling i energyThreshold x j := fun j ↦
    mul_nonneg (div_nonneg (decayWeight_pos i hx).le (decayWeight_pos j hx).le) hE
  have hlin := C.linearDecay_nonneg i hx
  have hres : 0 ≤ B.residual.decay i x :=
    (mul_nonneg (abs_nonneg _) (decayWeight_pos i hx).le).trans (C.residual.decay i x hx)
  have hnl : 0 ≤ decayNonlinearBound B.residual B.forcing
      (scalarScale 2 * energyThreshold + |P.poissonStrain|) energyThreshold i x := by
    unfold decayNonlinearBound
    have h1 := weightTransportBound_nonneg (r := fun j ↦ B.forcing.transportRatio j x) htr
      (decayWeight i) x
    have h2 := stretchBound_nonneg (strainRate_nonneg P)
      (k := fun j ↦ B.forcing.strainFreeGradient j x) hsg hX i
    have h3 := (hfr i).1
    have h4 := (hfr i).2
    positivity
  simp only [FrozenProfile.componentBudget]
  linarith [hL.nonlinear i x hx]

/-- **The budget `(√2/τ₁)(L₁(φ₄) + NF₁(φ₄))` of the axis component is nonnegative** on the
quadrant. It is used as `componentBudget_decay_nonneg`, for the axis component. Proof: the linear
table is nonnegative (`linearAxis_nonneg`), the nonlinear table dominates the bound (D.5) of the
nonlinear and error terms in the weight `φ₄`, a sum of nonnegative terms, and the factor `√2/τ₁`
is positive. -/
theorem componentBudget_axis_nonneg (C : Certificates P D B) {x : ℝ^2} (hx : x ∈ quadrant)
    (t : ℝ) : 0 ≤ P.componentBudget D B .axis x t := by
  have hL := C.decayingWeight
  obtain ⟨-, -, htr, hsg, hfr, -⟩ := C.forcing_nonneg x hx
  have hE : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hτ : (0 : ℝ) ≤ holderCoupling / √2 := by
    have : (0 : ℝ) ≤ holderCoupling := by norm_num [holderCoupling]
    positivity
  have hX : ∀ j, 0 ≤ axisCoupling energyThreshold x j := fun j ↦ by
    have h1 : 0 ≤ axisWeight x / decayWeight 1 x :=
      div_nonneg (axisWeight_pos hx).le (decayWeight_pos 1 hx).le
    have h2 : 0 ≤ axisWeight x / decayWeight 2 x :=
      div_nonneg (axisWeight_pos hx).le (decayWeight_pos 2 hx).le
    fin_cases j
    · change 0 ≤ holderCoupling / √2 * energyThreshold
      positivity
    · change 0 ≤ axisWeight x / decayWeight 1 x * energyThreshold
      positivity
    · change 0 ≤ axisWeight x / decayWeight 2 x * energyThreshold
      positivity
  have hlin := C.linearAxis_nonneg hx
  have hres : 0 ≤ B.residual.axis x :=
    (mul_nonneg (abs_nonneg _) (axisWeight_pos hx).le).trans (C.residual.axis x hx)
  have hnl : 0 ≤ axisNonlinearBound B.residual B.forcing
      (scalarScale 2 * energyThreshold + |P.poissonStrain|) energyThreshold x := by
    unfold axisNonlinearBound
    have h1 := weightTransportBound_nonneg (r := fun j ↦ B.forcing.transportRatio j x) htr
      axisWeight x
    have h2 := stretchBound_nonneg (strainRate_nonneg P)
      (k := fun j ↦ B.forcing.strainFreeGradient j x) hsg hX 0
    have h3 := (hfr 0).1
    have h4 := (hfr 0).2
    have h5 : 0 ≤ axisWeight x / decayWeight 0 x :=
      div_nonneg (axisWeight_pos hx).le (decayWeight_pos 0 hx).le
    positivity
  have hc : (0 : ℝ) ≤ √2 / holderCoupling := by
    have : (0 : ℝ) < holderCoupling := by norm_num [holderCoupling]
    positivity
  simp only [FrozenProfile.componentBudget]
  exact mul_nonneg hc (by linarith [hL.axisNonlinear x hx])

/-- **The budgets `μ_{g,i}(Lᵢ(φ_{g,i}) + NFᵢ(φ_{g,i}))` of the growing-weight components are
nonnegative** on the quadrant. It is used as `componentBudget_decay_nonneg`, for the
growing-weight components. Proof: the linear table is nonnegative (`linearGrow_nonneg`), and
`μ_{g,i}` times the nonlinear table dominates the nonlinear bound in the weight `φ_{g,i}`
(`GrowingWeightLinks.nonlinear`), a sum of nonnegative terms. -/
theorem componentBudget_grow_nonneg (C : Certificates P D B) (i : Fin 3) {x : ℝ^2}
    (hx : x ∈ quadrant) (t : ℝ) : 0 ≤ P.componentBudget D B (.grow i) x t := by
  have hL := C.growingWeight
  obtain ⟨-, -, htr, hsg, hfr, -⟩ := C.forcing_nonneg x hx
  have hE : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hμ : (0 : ℝ) < growScale i := EnergyComponent.scale_pos (.grow i)
  have hratio : ∀ j, 0 ≤ growRatio j i x := fun j ↦ by
    have h1 := (decayWeight_pos j hx).le
    have h2 : 0 ≤ growScale j * growWeight j x :=
      mul_nonneg (EnergyComponent.scale_pos (.grow j)).le (growWeight_pos j hx).le
    exact mul_nonneg (growWeight_pos i hx).le
      (le_min (inv_nonneg.mpr h1) (inv_nonneg.mpr h2))
  have hX : ∀ j, 0 ≤ growRatio j i x * energyThreshold := fun j ↦ mul_nonneg (hratio j) hE
  have hlin := C.linearGrow_nonneg i hx
  have hres : 0 ≤ B.residual.grow i x :=
    (mul_nonneg (abs_nonneg _) (growWeight_pos i hx).le).trans (C.residual.grow i x hx)
  have hnl : 0 ≤ growNonlinearBound B.residual B.forcing
      (scalarScale 2 * energyThreshold + |P.poissonStrain|) energyThreshold i x := by
    unfold growNonlinearBound
    have h1 := weightTransportBound_nonneg (r := fun j ↦ B.forcing.transportRatio j x) htr
      (growWeight i) x
    have h2 := stretchBound_nonneg (strainRate_nonneg P)
      (k := fun j ↦ B.forcing.strainFreeGradient j x) hsg hX i
    have h3 := (hfr i).1
    have h4 := (hfr i).2
    have h5 : 0 ≤ growWeight i x / decayWeight i x :=
      div_nonneg (growWeight_pos i hx).le (decayWeight_pos i hx).le
    positivity
  simp only [FrozenProfile.componentBudget]
  have h6 := hL.nonlinear i x hx
  nlinarith

/-- The finite-rank budget `N_{Ŵ₂,ode}` of the `c_ω(ω)` inequality is nonnegative: it dominates a
sum of products of nonnegative coefficient budgets and strain budgets of the modes. The scalar
budgets use it, and so does the strain estimate of 3D Euler. Proof: `StrainBounds.finiteRank_le`.
The coefficient budgets are nonnegative by `Certificates.coefficient_nonneg`, and the strain
budgets of the modes bound absolute values or are nonnegative by
`StrainBounds.strainDefect_nonneg`. -/
theorem strainFiniteRank_nonneg (C : Certificates P D B) : 0 ≤ B.scalar.strainFiniteRank := by
  have hE : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hI : ∀ m, 0 ≤ B.spaceTime.strainInitial m := fun m ↦
    (abs_nonneg _).trans (C.spaceTime.strain_le m).1
  have hJ : ∀ m, 0 ≤ B.spaceTime.strainJump m := fun m ↦
    (abs_nonneg _).trans (C.spaceTime.strain_le m).2.1
  have hD := C.strain.strainDefect_nonneg
  have hc := C.coefficient_nonneg
  refine le_trans (mul_nonneg hE (add_nonneg (add_nonneg ?_ ?_) ?_)) C.strain.finiteRank_le
  · exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hc m) (hI m)
  · exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hc m) (add_nonneg (hJ m) (hD m))
  · exact mul_nonneg (by norm_num [vorticityStrainScale]) (abs_nonneg _)

/-- **The scalar budgets are nonnegative**: the linear and nonlinear strain bounds `Γ_k`, `N_k`
of the strain certificates are, the finite-rank budget `N_{Ŵ₂,ode}` dominates a sum of
nonnegative terms, and the Taylor-ODE budgets are sums of absolute values and squares. The scalar
estimate of 3D Euler uses it at the two ends of the horizon, where its forcing is zero. Proof:
each of the six budgets is a sum of nonnegative terms divided by a positive coupling `μ_k`. -/
theorem scalarBudget_nonneg (C : Certificates P D B) (k : Fin 6) :
    0 ≤ P.scalarBudget B.scalar k := by
  have hS := C.strain
  have hE : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hL := hS.strainLinear_nonneg
  have hN := hS.strainNonlinear_nonneg
  have hF := C.strainFiniteRank_nonneg
  have hμ : ∀ k, (0 : ℝ) < scalarScale k := fun k ↦ by fin_cases k <;> norm_num [scalarScale]
  fin_cases k <;> simp only [FrozenProfile.scalarBudget, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    refine div_nonneg ?_ (hμ _).le
  · exact add_nonneg (add_nonneg (hL 0) (hN 0)) (mul_nonneg (hμ 1).le hE)
  · exact add_nonneg (hL 1) (hN 1)
  · exact add_nonneg (add_nonneg (add_nonneg (hL 3) (hN 3)) (mul_nonneg (hμ 3).le hE)) hF
  · exact add_nonneg (hL 2) (hN 2)
  · exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hμ 2).le (abs_nonneg _)) hE)
      (mul_nonneg (mul_nonneg (hμ 2).le (hμ 4).le) (sq_nonneg _))) (abs_nonneg _)
  · exact add_nonneg (add_nonneg (mul_nonneg (add_nonneg (hμ 4).le
      (mul_nonneg (hμ 2).le (abs_nonneg _))) hE)
      (mul_nonneg (mul_nonneg (hμ 2).le (hμ 5).le) (sq_nonneg _))) (abs_nonneg _)

end Certificates

/-! ### The Hölder budgets -/

/-- The product estimate of nonnegative bounds is nonnegative. -/
theorem productBound_nonneg {df fx fz dg gx gz : ℝ} (hdf : 0 ≤ df) (hfx : 0 ≤ fx)
    (hfz : 0 ≤ fz) (hdg : 0 ≤ dg) (hgx : 0 ≤ gx) (hgz : 0 ≤ gz) :
    0 ≤ productBound df fx fz dg gx gz :=
  le_min (le_min (add_nonneg (mul_nonneg hdf hgx) (mul_nonneg hfz hdg))
      (add_nonneg (mul_nonneg hdf hgz) (mul_nonneg hfx hdg)))
    (add_nonneg (mul_nonneg hfx hgx) (mul_nonneg hfz hgz))

/-- The modulus of the gap rate is nonnegative. -/
theorem holderGapRateModulus_nonneg (i : Fin 3) (h e : ℝ^2) :
    0 ≤ holderGapRateModulus i h e := by
  have hq₁ := (holderGapCoeff_pos i 0).le
  have hq₂ := (holderGapCoeff_pos i 1).le
  have hq₃ := (holderGapCoeff_pos i 2).le
  simp only [holderGapRateModulus]
  refine div_nonneg (add_nonneg (mul_nonneg (add_nonneg ?_ ?_) (abs_nonneg _))
    (mul_nonneg (add_nonneg ?_ ?_) (abs_nonneg _)))
    (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hq₃ (Real.sqrt_nonneg _)))
  · positivity
  · exact div_nonneg (mul_nonneg hq₃ hq₂) (by positivity)
  · exact div_nonneg hq₁ (by positivity)
  · exact div_nonneg hq₃ (by positivity)

/-- The Hölder factor `B_j` is nonnegative. -/
theorem holderFactor_nonneg (j : Fin 3) (x z : ℝ^2) : 0 ≤ holderFactor j x z :=
  mul_nonneg (holderScale_nonneg j) (holderGap_nonneg j _)

/-- The linear Hölder coefficient is nonnegative at pairs of the quadrant. With the link
`HolderLinearCertificates.linear_le` it makes the linear two-point tables nonnegative
(`Certificates.linearHolder_nonneg`). Proof: the coefficient is `μ_{h,j}` times the sum of the
bound of the damping difference, of `g_j` times the nonlocal bound and of the local bound. Each
of the three is a product, a sum or a minimum of nonnegative quantities: Hölder quotients, sup
bounds, ratios of weights on the quadrant and the level `E ≥ 0`. -/
theorem FrozenProfile.linearHolderBound_nonneg (P : FrozenProfile) (A : VelocityApproximation)
    (v : VelocityBudget A) (j : Fin 3) (base : Bool) {x z : ℝ^2} (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) {E : ℝ} (hE : 0 ≤ E) : 0 ≤ P.linearHolderBound A v j base x z E := by
  have hg := holderGap_nonneg j (x - z)
  have hcorner : !₂[z 0, x 1] ∈ quadrant ∧ !₂[x 0, z 1] ∈ quadrant :=
    ⟨⟨by simpa using hz.1, by simpa using hx.2⟩, ⟨by simpa using hx.1, by simpa using hz.2⟩⟩
  -- the bounds of the weighted velocity remainders: Hölder quotients and values at a point
  have hVQ : ∀ f i a c, 0 ≤ P.velocityQuotientBound A v f i a c E :=
    fun f i a c ↦ add_nonneg (mul_nonneg (le_max_right _ _) hE)
      HolderSpace.holderQuotient_nonneg
  have hVS : ∀ f {a : ℝ^2}, a ∈ quadrant → 0 ≤ P.velocitySupBound A v f a E :=
    fun f a ha ↦ add_nonneg (mul_nonneg (mul_nonneg (div_nonneg
      (VelocityComponent.seminormWeight_pos f (ne_zero_of_mem_quadrant ha)).le
      (VelocityComponent.supWeight_pos f (ne_zero_of_mem_quadrant ha)).le) (le_max_right _ _)) hE)
      (abs_nonneg _)
  -- the nonlocal part on a segment parallel to an axis, and its sup-norm form at a point
  have hseg : ∀ i {a c : ℝ^2}, a ∈ quadrant → c ∈ quadrant →
      0 ≤ P.nonlocalSegmentBound A v j i a c E := fun i a c ha hc ↦
    Finset.sum_nonneg fun m _ ↦ le_min
      (add_nonneg (mul_nonneg (hVQ _ _ _ _) (abs_nonneg _))
        (mul_nonneg HolderSpace.holderQuotient_nonneg (hVS _ hc)))
      (add_nonneg (mul_nonneg (hVQ _ _ _ _) (abs_nonneg _))
        (mul_nonneg HolderSpace.holderQuotient_nonneg (hVS _ ha)))
  have hsup : ∀ {a : ℝ^2}, a ∈ quadrant → 0 ≤ P.nonlocalSupBound A v j a E :=
    fun ha ↦ Finset.sum_nonneg fun m _ ↦ mul_nonneg (hVS _ ha) (abs_nonneg _)
  have hr : ∀ a : ℝ, 0 ≤ |a| ^ (1 / 2 : ℝ) := fun a ↦ Real.rpow_nonneg (abs_nonneg _) _
  -- the nonlocal bound: the smallest of the two rectangular paths and of the sup-norm bound
  have hN : 0 ≤ P.nonlocalHolderBound A v j x z E :=
    le_min (le_min
      (add_nonneg (mul_nonneg (hseg 0 hx hcorner.1) (hr _))
        (mul_nonneg (hseg 1 hcorner.1 hz) (hr _)))
      (add_nonneg (mul_nonneg (hseg 1 hx hcorner.2) (hr _))
        (mul_nonneg (hseg 0 hcorner.2 hz) (hr _))))
      (add_nonneg (hsup hx) (hsup hz))
  -- the local coupling bound: the smallest of three alternatives with nonnegative ingredients
  have hratio : ∀ k {y : ℝ^2}, y ∈ quadrant → 0 ≤ holderWeight k y / decayWeight k y :=
    fun k y hy ↦ div_nonneg (holderWeight_pos k (ne_zero_of_mem_quadrant hy)).le
      (decayWeight_pos k hy).le
  have hbox : 0 ≤ HolderSpace.boxBound (1 / 2) (P.couplingCoefficient j) 1 x z (x - z) :=
    (abs_nonneg _).trans HolderSpace.abs_sub_le_boxBound
  have hc0 : 0 ≤ holderGap j (x - z) /
      (holderScale (couplingIndex j) * holderGap (couplingIndex j) (x - z)) :=
    div_nonneg hg (mul_nonneg (holderScale_nonneg _) (holderGap_nonneg _ _))
  have hL : 0 ≤ P.localHolderBound j x z E :=
    le_min (le_min
      (add_nonneg (mul_nonneg (mul_nonneg hc0 (abs_nonneg _)) hE)
        (mul_nonneg (mul_nonneg (mul_nonneg hg hbox) (hratio _ hz)) hE))
      (add_nonneg (mul_nonneg (mul_nonneg hc0 (abs_nonneg _)) hE)
        (mul_nonneg (mul_nonneg (mul_nonneg hg hbox) (hratio _ hx)) hE)))
      (mul_nonneg (mul_nonneg hg (add_nonneg (mul_nonneg (abs_nonneg _) (hratio _ hx))
        (mul_nonneg (abs_nonneg _) (hratio _ hz)))) hE)
  -- the damping difference, with the weight ratio at the point other than the base point
  have hp : (if base then z else x) ∈ quadrant := by cases base <;> simp [hx, hz]
  have hD : 0 ≤ P.dampingDifferenceBound j base x z E :=
    mul_nonneg (mul_nonneg (mul_nonneg hg (abs_nonneg _)) (hratio j hp)) hE
  unfold FrozenProfile.linearHolderBound
  exact mul_nonneg (holderScale_nonneg j) (add_nonneg (add_nonneg hD (mul_nonneg hg hN)) hL)

/-- The bound of the increment of a weighted velocity remainder along the rectangular paths is
nonnegative. -/
theorem remainderPathBound_nonneg {A : VelocityApproximation} (v : VelocityBudget A)
    (e : PoissonErrorBudget v) (f : VelocityComponent) (x z : ℝ^2) :
    0 ≤ remainderPathBound v e f x z := by
  have hμ : (0 : ℝ) ≤ growScale 0 := by norm_num [growScale]
  have hq : ∀ i a c, 0 ≤ remainderQuotientBound v e f i a c := by
    intro i a c
    unfold remainderQuotientBound poissonQuotientBound
    exact add_nonneg (le_min (mul_nonneg (le_max_right _ _) energyThreshold_nonneg)
      (mul_nonneg (le_max_right _ _) (div_nonneg energyThreshold_nonneg hμ)))
      (add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (le_max_right _ _) (le_max_right _ _))
        (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
  have hr : ∀ a : ℝ, 0 ≤ |a| ^ (1 / 2 : ℝ) := fun a ↦ Real.rpow_nonneg (abs_nonneg _) _
  unfold remainderPathBound
  exact le_min (add_nonneg (mul_nonneg (hq _ _ _) (hr _)) (mul_nonneg (hq _ _ _) (hr _)))
    (add_nonneg (mul_nonneg (hq _ _ _) (hr _)) (mul_nonneg (hq _ _ _) (hr _)))

namespace Certificates

/-- The bound `|U_{FM,f}(y)|` of the finite-mode velocity is nonnegative. -/
theorem finiteModeValue_nonneg (C : Certificates P D B) (f : VelocityComponent) {y : ℝ^2}
    (hy : y ∈ quadrant) :
    0 ≤ B.nonlinearTables.finiteModeValue B.velocity B.poissonError f y := by
  unfold NonlinearTableBudget.finiteModeValue NonlinearTableBudget.functionalBound
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (add_nonneg (mul_nonneg (C.coefficient_ge.1 i).1 energyThreshold_nonneg)
      ((abs_nonneg _).trans (C.poissonError.functional i))) (abs_nonneg _))
    (mul_nonneg ((abs_nonneg _).trans C.poissonError.mixed) (abs_nonneg _)))
    (C.nonlinearTables.finiteVelocity_ge f y hy).2

/-- The tables of the strain-free velocity are nonnegative. -/
theorem finiteRankVelocity_nonneg (C : Certificates P D B) (l : Fin 2) {y : ℝ^2}
    (hy : y ∈ quadrant) : 0 ≤ B.finiteRankNonlinear.velocity l y := by
  refine le_trans ?_ (C.nonlinearTables.velocity_ge l y hy)
  obtain ⟨hvv, hpv, -⟩ := C.forcing_nonneg y hy
  unfold NonlinearTableBudget.velocityEnvelope
  exact add_nonneg (div_nonneg (add_nonneg (mul_nonneg (hvv _) energyThreshold_nonneg) (hpv _))
    (VelocityComponent.supWeight_pos _ (ne_zero_of_mem_quadrant hy)).le)
    (C.finiteModeValue_nonneg _ hy)

/-- The range tables of `Ŵ₂` and of its first derivatives are nonnegative. -/
theorem range_nonneg (C : Certificates P D B) (j : Fin 3) {y : ℝ^2} (hy : y ∈ quadrant) :
    0 ≤ B.finiteRankNonlinear.range j y ∧ ∀ l, 0 ≤ B.finiteRankNonlinear.rangeDeriv j l y :=
  ⟨(mul_nonneg energyThreshold_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg
      (C.coefficient_nonneg m) (C.spaceTime.derivative_nonneg m j 0 y))).trans
      (C.range_ge j y hy).1,
    fun l ↦ (mul_nonneg energyThreshold_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg
      (C.coefficient_nonneg m) (C.spaceTime.partialDerivative_le m j l y hy).2)).trans
      ((C.range_ge j y hy).2 l)⟩

/-- The bound of `|U_{FM,f}(x) - U_{FM,f}(z)|` is nonnegative on ordered pairs. -/
theorem finiteModeIncrement_nonneg (C : Certificates P D B) (f : VelocityComponent)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    0 ≤ B.nonlinearTables.finiteModeIncrement B.velocity B.poissonError f x z := by
  unfold NonlinearTableBudget.finiteModeIncrement NonlinearTableBudget.functionalBound
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (add_nonneg (mul_nonneg (C.coefficient_ge.1 i).1 energyThreshold_nonneg)
      ((abs_nonneg _).trans (C.poissonError.functional i))) (abs_nonneg _))
    (mul_nonneg ((abs_nonneg _).trans C.poissonError.mixed) (abs_nonneg _)))
    (C.nonlinearTables.finiteVelocityIncrement_ge f x hx z hz hxz hne).2

/-- The segment maxima of the gradient tables are nonnegative on ordered pairs. -/
theorem gradientMax_nonneg (C : Certificates P D B) (k : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    0 ≤ B.nonlinearTables.gradientMax k x z :=
  ((C.forcing_nonneg x hx).2.2.2.1 k).trans
    (C.nonlinearTables.gradientMax_ge k x hx z hz hxz hne x (left_mem_segment ℝ x z))

/-- The strain-free increments are nonnegative on ordered pairs. -/
theorem strainFreeIncrement_nonneg (C : Certificates P D B) (l : Fin 2) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    0 ≤ B.nonlinearTables.strainFreeIncrement B.finiteRankNonlinear l x z := by
  have h := fun k ↦ C.gradientMax_nonneg k hx hz hxz hne
  unfold NonlinearTableBudget.strainFreeIncrement
  refine le_min (add_nonneg (C.finiteRankVelocity_nonneg l hx)
    (C.finiteRankVelocity_nonneg l hz)) ?_
  fin_cases l
  · exact add_nonneg (mul_nonneg (abs_nonneg _) (h 0)) (mul_nonneg (abs_nonneg _) (h 2))
  · exact add_nonneg (mul_nonneg (abs_nonneg _) (h 1)) (mul_nonneg (abs_nonneg _) (h 0))

/-- The bound of `|δ(ψ₁ Ũ_g)|` is nonnegative on ordered pairs. -/
theorem weightedGradientIncrement_nonneg (C : Certificates P D B) (k : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    0 ≤ B.nonlinearTables.weightedGradientIncrement B.velocity B.poissonError B.forcing k x z := by
  have hψx := (holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)).le
  have hψz := (holderWeight_pos 0 (ne_zero_of_mem_quadrant hz)).le
  unfold NonlinearTableBudget.weightedGradientIncrement
  exact le_min (add_nonneg (mul_nonneg ((C.forcing_nonneg x hx).2.2.2.1 k) hψx)
      (mul_nonneg ((C.forcing_nonneg z hz).2.2.2.1 k) hψz))
    (add_nonneg (remainderPathBound_nonneg B.velocity B.poissonError _ x z)
      (productBound_nonneg (C.finiteModeIncrement_nonneg _ hx hz hxz hne)
        (C.finiteModeValue_nonneg _ hx) (C.finiteModeValue_nonneg _ hz) (abs_nonneg _) hψx hψz))

/-- The bound of the increments of the strain-free velocity gradient is nonnegative on ordered
pairs. -/
theorem gradientIncrement_nonneg (C : Certificates P D B) (k : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    0 ≤ B.nonlinearTables.gradientIncrement B.velocity B.poissonError B.forcing k x z := by
  have hψx := holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)
  have hψz := (holderWeight_pos 0 (ne_zero_of_mem_quadrant hz)).le
  have hgx := (C.forcing_nonneg x hx).2.2.2.1 k
  have hgz := (C.forcing_nonneg z hz).2.2.2.1 k
  unfold NonlinearTableBudget.gradientIncrement
  exact le_min (add_nonneg hgx hgz)
    (add_nonneg (div_nonneg (C.weightedGradientIncrement_nonneg k hx hz hxz hne) hψx.le)
      (mul_nonneg (mul_nonneg hgz hψz) (abs_nonneg _)))

/-- **The transport envelope is nonnegative** on ordered pairs. The transport table of the
nonlinear Hölder budget dominates this envelope, so the table is nonnegative;
`nonlinearHolderBound_nonneg` and `Stability/RelaxedTables.lean` use it. Proof: every factor of
the formula is nonnegative: the tables of the strain-free velocity, the strain bound `a`, the
Hölder factor, the bound of the increment of the transport rate (a minimum of sums of product
estimates) and the bounds `holderValue` of `|W₁ⱼ ψⱼ|`. -/
theorem transportEnvelope_nonneg (C : Certificates P D B) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    0 ≤ B.nonlinearTables.transportEnvelope B.velocity B.poissonError P B.forcing
      B.finiteRankNonlinear j x z := by
  have ha := P.strainBound_nonneg
  have hrv : ∀ f {y : ℝ^2}, y ∈ quadrant → 0 ≤ B.forcing.remainderValue f y := fun f y hy ↦
    mul_nonneg (div_nonneg (VelocityComponent.seminormWeight_pos f (ne_zero_of_mem_quadrant hy)).le
      (VelocityComponent.supWeight_pos f (ne_zero_of_mem_quadrant hy)).le)
      (add_nonneg (mul_nonneg ((C.forcing_nonneg y hy).1 f) energyThreshold_nonneg)
        ((C.forcing_nonneg y hy).2.1 f))
  have hT : 0 ≤ B.nonlinearTables.transportRateIncrement B.velocity B.poissonError B.forcing
      B.finiteRankNonlinear j x z := by
    unfold NonlinearTableBudget.transportRateIncrement
    exact le_min (Finset.sum_nonneg fun l _ ↦ productBound_nonneg
        (C.strainFreeIncrement_nonneg l hx hz hxz hne) (C.finiteRankVelocity_nonneg l hx)
        (C.finiteRankVelocity_nonneg l hz) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _))
      (Finset.sum_nonneg fun l _ ↦ add_nonneg
        (productBound_nonneg (remainderPathBound_nonneg B.velocity B.poissonError _ x z)
          (hrv _ hx) (hrv _ hz) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _))
        (productBound_nonneg (C.finiteModeIncrement_nonneg _ hx hz hxz hne)
          (C.finiteModeValue_nonneg _ hx) (C.finiteModeValue_nonneg _ hz)
          (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)))
  unfold NonlinearTableBudget.transportEnvelope
  exact add_nonneg (add_nonneg (mul_nonneg (add_nonneg (Finset.sum_nonneg fun l _ ↦
      mul_nonneg (C.finiteRankVelocity_nonneg l hx) (abs_nonneg _))
      (mul_nonneg ha ((abs_nonneg _).trans (le_max_left _ _)))) energyThreshold_nonneg)
      (mul_nonneg (mul_nonneg (holderFactor_nonneg j x z) hT) (holderValue_nonneg j hz)))
    (mul_nonneg (mul_nonneg (holderFactor_nonneg j x z) (mul_nonneg ha (abs_nonneg _)))
      (le_min (holderValue_nonneg j hx) (holderValue_nonneg j hz)))

/-- **The stretching envelope is nonnegative** on ordered pairs. It is used as
`transportEnvelope_nonneg`, for the stretching table. Proof: for each component the formula is a
sum of products of the strain bound `a`, the gradient tables, the bounds of their increments, the
Hölder factors and their ratios, the bounds `holderValue` and `E_*`, all nonnegative. -/
theorem stretchEnvelope_nonneg (C : Certificates P D B) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    0 ≤ B.nonlinearTables.stretchEnvelope B.velocity B.poissonError P B.forcing j x z := by
  have ha := P.strainBound_nonneg
  have hg := (C.forcing_nonneg x hx).2.2.2.1
  have hi := fun k ↦ C.gradientIncrement_nonneg k hx hz hxz hne
  have hF := fun k ↦ holderFactor_nonneg k x z
  have hV := fun k ↦ holderValue_nonneg k hz
  have hE := energyThreshold_nonneg
  unfold NonlinearTableBudget.stretchEnvelope
  fin_cases j
  · exact mul_nonneg ha hE
  · exact add_nonneg (add_nonneg (mul_nonneg (add_nonneg ha (hg 0)) hE)
      (mul_nonneg (mul_nonneg (hF 1) (hi 0)) (hV 1)))
      (add_nonneg (mul_nonneg (mul_nonneg (div_nonneg (hF 1) (hF 2)) (hg 1)) hE)
        (mul_nonneg (mul_nonneg (hF 1) (hi 1)) (hV 2)))
  · exact add_nonneg (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) ha) (hg 0)) hE)
      (mul_nonneg (mul_nonneg (hF 2) (hi 0)) (hV 2)))
      (add_nonneg (mul_nonneg (mul_nonneg (div_nonneg (hF 2) (hF 1)) (hg 2)) hE)
        (mul_nonneg (mul_nonneg (hF 2) (hi 2)) (hV 1)))

/-- **The finite-rank envelope is nonnegative** on ordered pairs. It is used as
`transportEnvelope_nonneg`, for the finite-rank table. Proof: the formula is the Hölder factor
times the sum of four product estimates, of a velocity factor and a state factor each, plus the
strain bound `a` times the table of the increments of the strain flow. The factors, the bounds
of their increments and that table are nonnegative. -/
theorem finiteRankEnvelope_nonneg (C : Certificates P D B) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    0 ≤ B.nonlinearTables.finiteRankEnvelope B.velocity B.poissonError P B.forcing
      B.finiteRankNonlinear j x z := by
  have ha := P.strainBound_nonneg
  have hψ : ∀ k {y : ℝ^2}, y ∈ quadrant → 0 ≤ holderWeight k y := fun k y hy ↦
    (holderWeight_pos k (ne_zero_of_mem_quadrant hy)).le
  have hu : ∀ {y : ℝ^2}, y ∈ quadrant → 0 < velocityHolderWeight y := fun hy ↦
    velocityHolderWeight_pos (ne_zero_of_mem_quadrant hy)
  -- the four velocity factors at a point: tables of the combined velocity times weights
  have hvv : ∀ (q : Fin 4) {y : ℝ^2}, y ∈ quadrant →
      0 ≤ NonlinearTableBudget.velocityFactorValue B.forcing B.finiteRankNonlinear j y q := by
    intro q y hy
    have hg := (C.forcing_nonneg y hy).2.2.2.1
    unfold NonlinearTableBudget.velocityFactorValue
    fin_cases q
    · exact mul_nonneg (C.finiteRankVelocity_nonneg 0 hy) (hu hy).le
    · exact mul_nonneg (C.finiteRankVelocity_nonneg 1 hy) (hu hy).le
    · refine mul_nonneg ?_ (hψ 0 hy)
      fin_cases j
      · exact le_rfl
      · exact hg 0
      · exact hg 2
    · refine mul_nonneg ?_ (hψ 0 hy)
      fin_cases j
      · exact le_rfl
      · exact hg 1
      · exact hg 0
  -- the bounds of the increments of the velocity factors between `x` and `z`
  have hvi : ∀ q : Fin 4, 0 ≤ B.nonlinearTables.velocityFactorIncrement B.velocity
      B.poissonError B.forcing B.finiteRankNonlinear j x z q := by
    intro q
    have hw := fun k ↦ C.weightedGradientIncrement_nonneg k hx hz hxz hne
    unfold NonlinearTableBudget.velocityFactorIncrement
    fin_cases q
    · exact productBound_nonneg (C.strainFreeIncrement_nonneg 0 hx hz hxz hne)
        (C.finiteRankVelocity_nonneg 0 hx) (C.finiteRankVelocity_nonneg 0 hz) (abs_nonneg _)
        (hu hx).le (hu hz).le
    · exact productBound_nonneg (C.strainFreeIncrement_nonneg 1 hx hz hxz hne)
        (C.finiteRankVelocity_nonneg 1 hx) (C.finiteRankVelocity_nonneg 1 hz) (abs_nonneg _)
        (hu hx).le (hu hz).le
    · fin_cases j
      · exact le_rfl
      · exact hw 0
      · exact hw 2
    · fin_cases j
      · exact le_rfl
      · exact hw 1
      · exact hw 0
  -- the four state factors at a point: weight ratios times the tables of `Ŵ₂` and `∂ₗŴ₂`
  have hsv : ∀ (q : Fin 4) {y : ℝ^2}, y ∈ quadrant →
      0 ≤ NonlinearTableBudget.stateFactorValue B.finiteRankNonlinear j y q := by
    intro q y hy
    have hr := C.range_nonneg
    unfold NonlinearTableBudget.stateFactorValue
    fin_cases q
    · exact mul_nonneg (div_nonneg (hψ j hy) (hu hy).le) ((hr j hy).2 0)
    · exact mul_nonneg (div_nonneg (hψ j hy) (hu hy).le) ((hr j hy).2 1)
    · exact mul_nonneg (div_nonneg (hψ j hy) (hψ 0 hy)) (hr 1 hy).1
    · exact mul_nonneg (mul_nonneg (abs_nonneg _) (div_nonneg (hψ j hy) (hψ 0 hy))) (hr 2 hy).1
  -- the segment maxima dominate the derivative budgets at `x`, which are nonnegative
  have hdm : ∀ k n, 0 ≤ B.nonlinearTables.derivativeMax k n x z := fun k n ↦
    (mul_nonneg energyThreshold_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg
      (C.coefficient_nonneg m) (C.spaceTime.derivative_nonneg m k _ x))).trans
      (C.nonlinearTables.derivativeMax_ge k n x hx z hz hxz hne x (left_mem_segment ℝ x z))
  -- the bounds of the increments of the state factors between `x` and `z`
  have hsi : ∀ q : Fin 4,
      0 ≤ B.nonlinearTables.stateFactorIncrement B.finiteRankNonlinear j x z q := by
    intro q
    have hr := C.range_nonneg
    have hn := norm_nonneg (x - z)
    unfold NonlinearTableBudget.stateFactorIncrement
    fin_cases q
    · exact productBound_nonneg (abs_nonneg _) (div_nonneg (hψ j hx) (hu hx).le)
        (div_nonneg (hψ j hz) (hu hz).le) (mul_nonneg hn (hdm j 1)) ((hr j hx).2 0)
        ((hr j hz).2 0)
    · exact productBound_nonneg (abs_nonneg _) (div_nonneg (hψ j hx) (hu hx).le)
        (div_nonneg (hψ j hz) (hu hz).le) (mul_nonneg hn (hdm j 1)) ((hr j hx).2 1)
        ((hr j hz).2 1)
    · exact productBound_nonneg (abs_nonneg _) (div_nonneg (hψ j hx) (hψ 0 hx))
        (div_nonneg (hψ j hz) (hψ 0 hz)) (mul_nonneg hn (hdm 1 0)) (hr 1 hx).1 (hr 1 hz).1
    · exact mul_nonneg (abs_nonneg _) (productBound_nonneg (abs_nonneg _)
        (div_nonneg (hψ j hx) (hψ 0 hx)) (div_nonneg (hψ j hz) (hψ 0 hz))
        (mul_nonneg hn (hdm 2 0)) (hr 2 hx).1 (hr 2 hz).1)
  -- the envelope: the Hölder factor times the four product estimates plus the strain-flow term
  unfold NonlinearTableBudget.finiteRankEnvelope
  exact mul_nonneg (holderFactor_nonneg j x z) (add_nonneg (Finset.sum_nonneg fun q _ ↦
    productBound_nonneg (hvi q) (hvv q hx) (hvv q hz) (hsi q) (hsv q hx) (hsv q hz))
    (mul_nonneg ha (C.nonlinearTables.strainFlowIncrement_ge j x hx z hz hxz hne).2))

/-- The bound of the nonlinear Hölder forcing by the tables is nonnegative on ordered pairs. It
gives the sign of the nonlinear two-point table in `holderBudget_nonneg`. Proof: the bound is a
sum of the transport, stretching and finite-rank tables, which dominate their envelopes, of the
gap-rate term, and of the tables of the local residual and of the residual operator, which
dominate nonnegative budgets. -/
theorem nonlinearHolderBound_nonneg (C : Certificates P D B) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    0 ≤ B.nonlinearHolder.bound j x z := by
  have L := C.nonlinearTables
  unfold NonlinearHolderBudget.bound
  exact add_nonneg (add_nonneg ((C.transportEnvelope_nonneg j hx hz hxz hne).trans
      (L.holderTransport_ge j x hx z hz hxz hne))
      (mul_nonneg (holderGapRateModulus_nonneg j _ _) energyThreshold_nonneg))
    (add_nonneg (add_nonneg (add_nonneg ((C.stretchEnvelope_nonneg j hx hz hxz hne).trans
        (L.holderStretch_ge j x hx z hz hxz hne))
      ((C.finiteRankEnvelope_nonneg j hx hz hxz hne).trans
        (L.holderFiniteRank_ge j x hx z hz hxz hne)))
      ((mul_nonneg (holderScale_nonneg j) (le_max_right _ _)).trans
        (C.holderLocalResidual_ge j x hx z hz hxz hne)))
      (C.holderResidualOperator_ge j x hx z hz hxz hne).2)

/-- The linear two-point tables of (D.12), (D.13) and the linear line of (D.15) are nonnegative on
the ordered pairs of distinct points of the quadrant: they dominate the linear Hölder
coefficient. It is used as `linearDecay_nonneg`, for the Hölder components. Proof: the link
`HolderLinearCertificates.linear_le` and `FrozenProfile.linearHolderBound_nonneg`. -/
theorem linearHolder_nonneg (C : Certificates P D B) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    0 ≤ B.stability.linearHolder j x z :=
  (P.linearHolderBound_nonneg D.approx B.velocity j _ hx hz energyThreshold_nonneg).trans
    (C.holderLinear.linear_le j _ hx _ hz hxz hne)

/-- **The Hölder budgets are nonnegative**: `linearHolder + nonlinearHolder ≥ 0` at every pair of
distinct points of the quadrant, since through the links of the bundle they dominate the linear
coefficient and the bound of the nonlinear forcing, built from nonnegative tables. A two-point
forcing that vanishes at a pair is then within its budget there; the inner estimate of 3D Euler
uses this for the pairs beyond the support of the solution. Proof: on an ordered pair
`linearHolder_nonneg` and `nonlinearHolderBound_nonneg` with the link
`NonlinearHolderCertificates.nonlinearHolder`; a pair with `x₁ > z₁` has the budget of the
swapped pair. -/
theorem holderBudget_nonneg (C : Certificates P D B) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hne : x ≠ z) :
    0 ≤ B.stability.holderBudget j x z := by
  have key : ∀ {a c : ℝ^2}, a ∈ quadrant → c ∈ quadrant → a 0 ≤ c 0 → a ≠ c →
      0 ≤ B.stability.linearHolder j a c + B.stability.nonlinearHolder j a c :=
    fun ha hc hac hne ↦ add_nonneg (C.linearHolder_nonneg j ha hc hac hne)
      ((C.nonlinearHolderBound_nonneg j ha hc hac hne).trans
        (C.nonlinearHolder.nonlinearHolder j _ ha _ hc hac hne))
  unfold StabilityTables.holderBudget
  split_ifs with h
  · exact key hx hz h hne
  · exact key hz hx (lt_of_not_ge h).le hne.symm

end Certificates

end Boussinesq.BoundaryBlowup
