/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperPhysicalApproximationBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Paper.PhysicalStepStatements

/-!
# Lemmas 5.8 to 5.10: the list of the Eulerian bounds for one expansion

## Motivation

What does the next step need to know about the approximate solution of a step?
Subsection 5.6 of the paper reads the expansion of depth `P` on the graph of the phase and
obtains the approximate solution `V = U + W♮` with the pressure `Π = p_U + 𝖯♮`. Three lemmas say
what the next step needs from it. Lemma 5.8: `V` is smooth, odd and divergence free, it solves
the Euler equations with the residual `R_V`, and the oscillation, the mean and `R_V` have the
bounds (5.47) and (5.48). Lemma 5.9: the added pressure has a Hessian bounded above, (5.49), and
the gradient of `V` at the origin is that of `U` plus the rank-one term of the wave plus a small
error, (5.50). Lemma 5.10: the flow of `V` plus a small divergence-free field has a controlled
deformation, (5.53). This module collects these conclusions in one statement about one
expansion, so that the three lemmas can be asserted for the same profiles, and proves the two
Hölder bounds of (5.48) at every order.

## The idea

The Eulerian fields are readings of profiles: the oscillation is the reading of `W - ⟨W⟩`, the
mean correction that of `⟨W⟩`, the residual that of `R_P` plus the two switching terms.
Lemma 5.7 bounds the Hölder norm of order `m` of a reading by the profile norm of order `m + 1`,
at the cost `(D^C λ^(3/2))^(m+1)` for an oscillating profile and `D^(C(m+1))` for a mean. The
profile norms are the sums over the levels of the bounds of Theorem 5.6: `λ^(-5/4)` for the
oscillation and `λ^(-5/2)` for the mean. This gives the exponents `3(m+1)/2 - 5/4` and `-5/2` of
(5.48). The powers of `D` are collected into `D^(b(m+2))` for one exponent `b` that dominates the
cost of a derivative and the loss of the hierarchy.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.PaperPhysicalApproximationBounds`: for an
  expansion `b` of depth `P` over a parent, numbers `t₀`, `D`, `λ`, a step constant `Γ` with an
  exponent `β`, a switch `χ̃` with a size `σ` of its weighted derivative, and a central amplitude
  `a(·, 0)`: the conjunction of the conclusions of Lemma 5.8 (regularity, parity, the equation
  with residual `R_V`, `|W_osc♮| ≤ Γ D^β λ^(-5/4)`, the two Hölder bounds of (5.48) at every order
  `m`, and `‖R_V‖_{C^{1,1/2}} ≤ Γ D^β λ² (λ^(-2P/3) + σ)`), of Lemma 5.9
  (`D²(Π - p_U) ≤ Γ D^β λ^(-1/4) Id` and the gradient at the origin with error at most
  `λ^(-1/3)` on `[t₀, T]`), and of Lemma 5.10 (for every smooth periodic divergence-free `v` with
  derivatives up to order two at most `λ^(-5/2)`, the flow of `V + v` exists on `[0, T]` and its
  deformation and inverse deformation are at most `Γ D^β λ^(1/4)`).
* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma58_profileHolder_of_levels`:
  for every expansion of depth `P ≥ 1` whose levels satisfy the level bounds at every order with
  constants `C n` and the parent loss `Dʳ`, whose oscillation vanishes before `t₀`, with `γ ≤ 1`,
  and for which the inverse deformation has the weighted bounds `L n · D`: at every order `m` and
  every time of `[0, T]`, the oscillation and the mean correction are of class `C^{m,1/2}` with
  norms at most `c_m D^(β(m+2)) λ^(3(m+1)/2 - 5/4)` and `c'_m D^(β(m+2)) λ^(-5/2)`, where
  `β ≥ max(a, 1) + 1` and `β ≥ 6r`.
* **definition** `TorusEuler.HierarchyTwistedProfile.paperPhysicalOscillationHolderCost`,
  `TorusEuler.HierarchyTwistedProfile.paperPhysicalMeanHolderCost` and
  `TorusEuler.HierarchyTwistedProfile.paperPhysicalLevelCostThrough`: the constants `c_m`, `c'_m`
  as explicit functions of the depth and of the two tables `C` and `L`.

## Relations

The Eulerian fields `oscillation`, `meanCorrection`, `velocity`, `pressure` and `residual` of an
expansion and the record `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationProperties`
are defined in `Euler.Torus.Hierarchy.PhysicalApproximation`. The theorem combines
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma58_oscillationHolder`
(`Euler.Torus.Paper.ApproximateSolution`) with
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.meanCorrection_holder_of_actualLevels`
(`Euler.Torus.Hierarchy.PhysicalVelocityBounds`). The deformation clause is written with
`TorusEuler.ChildFlow.DeformationOn` (`Euler.Torus.Hierarchy.ChildFlow`).
`Euler.Torus.Paper.PhysicalLaterStep` proves the record for the expansion of every smooth
switch, using the theorem of this module for two of its clauses. Neither main theorem uses this
module.

## What stays open

The record is a list of conclusions; nothing in this module shows that it holds. In the theorem
of this module the level bounds of Theorem 5.6 and the bounds for the inverse deformation are
hypotheses. The step constant `C_step = Γ_P D^b` of the paper appears as the pair of a constant
and an exponent, and the Hölder bounds have their own constants `c_m` and `c'_m` in the place of
`C_{m,P}`. The size `σ` of the switch stands for `‖χ̃' γ‖_∞`.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

open ChildFlow

noncomputable section

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "J(" T ")" => Set.prod (Icc (0 : ℝ) T) (univ : Set Vec3)

/-- The physical approximation estimates, all for the same depth and parent graph.

For an expansion `b` over a parent `U` with pressure `p`, this record lists the conclusions of
Lemmas 5.8, 5.9 and 5.10, with `C_step = stepConstant · D^stepPower`:
* `properties`: the velocity `V`, the pressure `Π`, the residual, the oscillation and the mean
  correction are smooth and periodic on `[0, T]`, `V` is odd and divergence free, and the
  residual is `∂ₜV + (V·∇)V + ∇Π`, which is (5.46);
* `oscillation_sup`: `|W_osc♮| ≤ C_step · freq^(-5/4)` on `[0, T]`, which is (5.47);
* `oscillation_holder`, `mean_holder`, `residual_holder`: the three bounds of (5.48), the first
  two at every order `m` with the constants `oscCost m` and `meanCost m` and the power
  `D^(stepPower·(m+2))`, the third with `switchSize` in the place of `‖χ̃' γ‖_∞`;
* `pressure_hessian`: `D²(Π - p) ≤ C_step · freq^(-1/4) · Id` as quadratic forms, which is (5.49);
* `central_gradient`: on `[t₀, T]`, `∇V(t, 0) = ∇U(t, 0) + cutoff(t) · center(t) ⊗ κ(t, 0) + E(t)`
  with `|E(t)| ≤ freq^(-1/3)`, which is (5.50);
* `deformation`: for every smooth, periodic, divergence-free `v` on `[0, T]` whose derivatives of
  order at most two are bounded by `freq^(-5/2)`, the field `V + v` has a flow on `[0, T]` whose
  deformation and inverse deformation are at most `C_step · freq^(1/4)`, which is (5.53).

`Euler.Torus.Paper.PhysicalLaterStep` proves it for the expansion of every smooth switch. -/
structure PaperPhysicalApproximationBounds
    {T : ℝ} {hT : 0 < T} {U : Velocity} {X : ℝ → Velocity} {p : Pressure}
    {k : Vec3} {d : ParentGeometry hT U X k} {depth : ℕ}
    (b : PhysicalApproximationData d p depth)
    (t₀ D freq stepConstant : ℝ) (stepPower : ℕ) (cutoff : ℝ → ℝ) (switchSize : ℝ) (center : ℝ → Vec3)
    (oscCost meanCost : ℕ → ℝ) : Prop where
  properties : PhysicalApproximationProperties b
  oscillation_sup : ∀ t ∈ I(T), ∀ x, ‖b.oscillation t x‖ ≤
    stepConstant * D ^ stepPower * freq ^ (-5 / 4 : ℝ)
  oscillation_holder : ∀ m : ℕ, ∀ t ∈ I(T), SpatialHolderHalf m (b.oscillation t) ∧
    spatialHolderHalfNorm m (b.oscillation t) ≤
      oscCost m * D ^ (stepPower * (m + 2)) * freq ^ ((3 : ℝ) * ((m : ℝ) + 1) / 2 - 5 / 4)
  mean_holder : ∀ m : ℕ, ∀ t ∈ I(T), SpatialHolderHalf m (b.meanCorrection t) ∧
    spatialHolderHalfNorm m (b.meanCorrection t) ≤
      meanCost m * D ^ (stepPower * (m + 2)) * freq ^ (-5 / 2 : ℝ)
  residual_holder : ∀ t ∈ I(T), SpatialHolderHalf 1 (b.residual t) ∧
    spatialHolderHalfNorm 1 (b.residual t) ≤
      (stepConstant * D ^ stepPower) * freq ^ (2 : ℝ) *
        (freq ^ (-2 * (depth : ℝ) / 3) + switchSize)
  pressure_hessian : ∀ t ∈ I(T), ∀ x v,
    ⟪v, fderiv ℝ (gradient (b.pressure t - p t)) x v⟫_ℝ ≤
      ((stepConstant * D ^ stepPower) * freq ^ (-1 / 4 : ℝ)) * ‖v‖ ^ 2
  central_gradient : ∃ E : ℝ → Vec3 →L[ℝ] Vec3, ∀ t ∈ Icc t₀ T,
    fderiv ℝ (b.velocity t) 0 = fderiv ℝ (U t) 0 +
      cutoff t • InnerProductSpace.rankOne ℝ (center t) (labelWaveVector X 0 0 k t) + E t ∧
    ‖E t‖ ≤ freq ^ (-1 / 3 : ℝ)
  deformation : ∀ v : Velocity,
    ContDiffOn ℝ ∞ (Function.uncurry v) J(T) →
    (∀ t ∈ I(T), SpatiallyPeriodic (v t)) →
    (∀ t ∈ I(T), ∀ x, divergence (v t) x = 0) →
    (∀ t ∈ I(T), PhaseJetBound 2 (freq ^ (-5 / 2 : ℝ)) (v t)) →
    ∃ Y : ℝ → Velocity, DeformationOn (b.velocity + v) Y T
      (stepConstant * D ^ stepPower * freq ^ (1 / 4 : ℝ))

/-- The level constant through order `m + 1` used by the mean graph bound: the sum
`C 0 + ... + C (m + 1)` of the constants of the level bounds at the orders up to `m + 1`. -/
def paperPhysicalLevelCostThrough (C : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 2), C j

/-- The constant of the Hölder bound of order `m` for the oscillation in (5.48): the factor
`3(m + 1)` of the Hölder norm, the cost of `m + 1` derivatives of an oscillating reading with the
coframe constant `L (m + 1)`, and `2 · depth · C (m + 1)` for the sum over the levels. -/
def paperPhysicalOscillationHolderCost (depth : ℕ) (C L : ℕ → ℝ) (m : ℕ) : ℝ :=
  (3 * (m + 1) : ℝ) * oscillatoryGraphJetCost (L (m + 1)) (m + 1) *
    (2 * ((Finset.Icc 1 depth).card : ℝ) * C (m + 1))

/-- The constant of the Hölder bound of order `m` for the mean correction in (5.48): the factor
`3(m + 1)` of the Hölder norm, the cost of `m + 1` derivatives of a reading without phase with
the coframe constant `L (m + 1)`, and `depth` times the sum of the level constants up to the
order `m + 1`. -/
def paperPhysicalMeanHolderCost (depth : ℕ) (C L : ℕ → ℝ) (m : ℕ) : ℝ :=
  (3 * (m + 1) : ℝ) * ((3 : ℝ) * (2 : ℝ) ^ (m + 1) * L (m + 1)) ^ (m + 1) *
    (4 : ℝ) ^ (m + 1) * (((Finset.Icc 1 depth).card : ℝ) * paperPhysicalLevelCostThrough C m)

namespace PhysicalApproximationData

variable {T : ℝ} {hT : 0 < T} {U : Velocity} {X : ℝ → Velocity} {p : Pressure}
  {k : Vec3} {d : ParentGeometry hT U X k} {depth : ℕ}

/-- The all-order Hölder estimates on the same actual hierarchy, with the
order-dependent constants fixed by the two input tables.

Statement. Let `b` be an expansion of depth `depth ≥ 1` with the regularity and parity
properties, let `D ≥ 1`, `freq ≥ 1`, `ell > 0` with `ell⁻¹ ≤ Dᵃ`, `h = freq^(-1/2)` and
`|k| ≤ D · freq`, and let `stepPower ≥ max(a, 1) + 1` and `stepPower ≥ 6r`. Let `γ` be continuous
and positive on `[t₀, T]` with `γ ≤ 1`, let the oscillation vanish before `t₀`, and let every
level `1 ≤ i ≤ depth` satisfy the level bounds at every order `n` with the constant `C n` and
the parent loss `Dʳ`. Let `B(t)` be the inverse deformation as a function of the label, so that
`B(t)(a)` is the derivative of `X⁻¹(t, ·)` at the point of the label `a`; let it be smooth with
`ellʲ |DʲB(t)| ≤ L n · D` for `j ≤ n`. Then at every order `m` and every time of `[0, T]` the
oscillation is of class `C^{m,1/2}` with norm at most
`paperPhysicalOscillationHolderCost depth C L m · D^(stepPower·(m+2)) · freq^(3(m+1)/2 - 5/4)`, and
the mean correction is of class `C^{m,1/2}` with norm at most
`paperPhysicalMeanHolderCost depth C L m · D^(stepPower·(m+2)) · freq^(-5/2)`. These are the first
two bounds of (5.48).

Use. `exists_paper_physicalLaterStep` takes the two Hölder clauses of its conclusion from here.

Proof. The oscillation is the reading of the sum of the oscillatory levels and the mean
correction that of the sum of the means; Lemma 5.7 at the order `m` with the level bounds at
the order `m + 1` gives both. -/
theorem paperLemma58_profileHolder_of_levels (b : PhysicalApproximationData d p depth)
    (hDepth : 1 ≤ depth) (props : PhysicalApproximationProperties b)
    {D freq ell h t₀ : ℝ} {a r stepPower : ℕ} (C L : ℕ → ℝ)
    (hC : ∀ n, 0 ≤ C n) (hL : ∀ n, 1 ≤ L n)
    (hD : 1 ≤ D) (hf : 1 ≤ freq) (hell : 0 < ell) (hh : 0 < h)
    (hLabel : ell⁻¹ ≤ D ^ a) (hWidth : h = freq ^ (-1 / 2 : ℝ)) (hCarrier : ‖k‖ ≤ D * freq)
    (hGraph : max a 1 + 1 ≤ stepPower) (hLoss : 6 * r ≤ stepPower)
    (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγmax : ∀ t ∈ Icc t₀ T, γ t ≤ 1)
    (hinactive : ∀ t ∈ I(T), t < t₀ → b.oscillation t = 0)
    (hLevels : ∀ n, ∀ i ∈ Finset.Icc 1 depth, HierarchyLevelBound
      (actualMeasuredLevels b.operators b.profiles depth b.leading.completionSwitch b.parentResidual
        freq (zero_le_one.trans hf) ell h hT ht₀ htT γ hγ hpos) freq (D ^ r) (C n) n i)
    (B : ℝ → Vec3 → Vec3 →L[ℝ] Vec3)
    (hA : ∀ t ∈ I(T), ContDiff ℝ ∞ (X t 0))
    (hB : ∀ t ∈ I(T), ∀ x, B t (X t 0 x) = fderiv ℝ (X t 0) x)
    (hBreg : ∀ t ∈ I(T), ContDiff ℝ ∞ (B t))
    (hCoeff : ∀ n, ∀ t ∈ I(T), ∀ j ≤ n, ∀ x, ell ^ j * ‖iteratedFDeriv ℝ j (B t) x‖ ≤ L n * D) :
    (∀ m, ∀ t ∈ I(T), SpatialHolderHalf m (b.oscillation t) ∧
      spatialHolderHalfNorm m (b.oscillation t) ≤ paperPhysicalOscillationHolderCost depth C L m *
        D ^ (stepPower * (m + 2)) * freq ^ ((3 : ℝ) * ((m : ℝ) + 1) / 2 - 5 / 4)) ∧
    ∀ m, ∀ t ∈ I(T), SpatialHolderHalf m (b.meanCorrection t) ∧
      spatialHolderHalfNorm m (b.meanCorrection t) ≤ paperPhysicalMeanHolderCost depth C L m *
        D ^ (stepPower * (m + 2)) * freq ^ (-5 / 2 : ℝ) := by
  constructor
  · intro m
    exact b.paperLemma58_oscillationHolder hDepth hf (hC (m + 1)) hell hh hD (hL (m + 1))
      hLabel hWidth hCarrier hGraph (by omega : 2 * r ≤ stepPower) ht₀ htT γ hγ hpos hγmax
      hinactive (hLevels (m + 1)) B hA hB hBreg (hCoeff (m + 1))
  · intro m
    let Clevel := paperPhysicalLevelCostThrough C m
    have hClevel : 0 ≤ Clevel := Finset.sum_nonneg fun j _ => hC j
    have hCbound (j : ℕ) (hj : j ≤ m) : C (j + 1) ≤ Clevel :=
      Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.mpr (by omega))
    have hGraphMean : a + 1 ≤ stepPower := (Nat.succ_le_succ (le_max_left _ _)).trans hGraph
    exact b.meanCorrection_holder_of_actualLevels hDepth props hf (one_le_pow₀ hD) hClevel
      hell hD (hL (m + 1)) hLabel (show D ^ r ≤ 1 * D ^ r by rw [one_mul]) hGraphMean hLoss
      ht₀ htT γ hγ hpos (fun j hj i hi => (hLevels (j + 1) i hi).mono hf (one_le_pow₀ hD) (hCbound j hj))
      B hA hB hBreg (hCoeff (m + 1)) (by simp only [paperPhysicalMeanHolderCost, Clevel, one_pow, mul_one, le_refl])
      m le_rfl

end PhysicalApproximationData

end

end TorusEuler.HierarchyTwistedProfile
