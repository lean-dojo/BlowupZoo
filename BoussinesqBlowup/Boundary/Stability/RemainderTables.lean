/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.GrowingWeights
public import BoussinesqBlowup.Boundary.Interfaces.Bundle

/-!
# The tables of the velocity remainder from Part II, Lemma 2.3

## Motivation

The hypothesis `VelocityEstimates` of the blowup theorems has three members: the velocity
estimates of Part II, Lemma 2.3 (`VelocityCertificates`), a table `c` that bounds the weighted
velocity remainder of `ω₁` under `E₃ ≤ E` (`VelocityApproximation.IsRemainderBound`, Part I
(5.60)-(5.61)), and a table `U` that bounds the nonlocal part of the decaying-weight bad terms
(`FrozenProfile.IsNonlocalBound`, Part I (5.102)). Are the second and the third independent
assumptions on all vorticities, or do they follow from the first? (question `bb-assumed`)

## The idea

They follow, for tables that are large enough. Under `E₃(W₁) ≤ E` and the convention
`γ ≤ (1/τ₁, g₁(0, 1)/τ₁)`, the control of Lemma 2.3 with the weight `φ₁` is at most `E` and the
control with the weight `φ_{g,1}` is at most `E/μ_{g,1}` (Part I (5.26) and (5.59)). So the sup
bound of Lemma 2.3 gives `|ρ_f u_A(ω₁)_f(x)| ≤ min(C_{f,∞}(x, φ₁), C_{f,∞}(x, φ_{g,1})/μ_{g,1}) E`,
which is the table `remainderCoefficient`. The bad term `B_op(u_A(ω₁), W̄)ᵢ` is a sum of products
of a component of the remainder with a derivative of the profile, so the sum of the bounds of its
terms, `badTermBound φᵢ 0 c`, is a table of the nonlocal part. Both properties pass to larger
tables.

## Main results

* `velocityControl_decayWeight_le`, `velocityControl_growWeight_le`: the two controls are at most
  `E` and `E/μ_{g,1}` (**all** states with `E₃ ≤ E`, all `γ` with the convention).
* `remainderCoefficient`: the table `min(C_{f,∞}(·, φ₁)⁺, C_{f,∞}(·, φ_{g,1})⁺/μ_{g,1})`
  (definition; `⁺` is the positive part).
* `VelocityCertificates.isRemainderBound`: Lemma 2.3 gives `IsRemainderBound` for this table
  (**all** velocity approximations and budgets).
* `VelocityApproximation.IsRemainderBound.isNonlocalBound`: a table of the remainder gives the
  term-by-term table of the nonlocal part (**all** profiles, approximations and tables).
* `VelocityApproximation.IsRemainderBound.mono`, `FrozenProfile.IsNonlocalBound.mono`: both
  properties pass to tables that are larger on the quadrant.
* `VelocityEstimates.of_velocity`: `VelocityEstimates` from `VelocityCertificates`, the convention
  on `γ` and two inequalities between tables at every point of the quadrant (**all** profiles,
  data and budgets).

## Relations

`VelocityCertificates`, `velocityControl` and `velocityNormWeight` are from
`Interfaces/Certificates.lean`, `IsRemainderBound`, `IsNonlocalBound` and `badTermBound` from
`Interfaces/ForcingBounds.lean`, `VelocityEstimates` from `Interfaces/Bundle.lean`. The control is
bounded by the energy in `Analysis/EnergyControl.lean` (`velocityControl_le_max_energy₁`,
`controlFactor_eq_one`), and the bound of the bad terms by their terms is
`FrozenProfile.abs_numericalCoupling_add_velocityTerm_mul_le` (`Stability/WeightedForcing.lean`).

`Stability/NonlinearTables.lean` uses the two bounds of the control for the Hölder estimate of
the remainder. `Outline.lean` names `VelocityEstimates.of_velocity` among the theorems on the
hypotheses. The convention on `γ` is the field `NumericalBounds.velocityGamma_le`.

## What stays open

The estimates of Lemma 2.3 themselves (`VelocityCertificates`) are not proved. The blowup theorems
keep the two tables as hypotheses, because a table of the nonlocal part that is certified as one
functional of `ω₁` can be smaller than the term-by-term table; with `VelocityEstimates.of_velocity`
they are consequences of Lemma 2.3 whenever the tables dominate the ones of this module. The
estimate of `ρ₄ u_A` by `‖ω₁ φ₁‖` of Part I, Section 5.3, which would give a third candidate for
the minimum in the component `u`, is not among the hypotheses and is not used.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.26), (5.59)-(5.61), (5.102),
  (D.2).
* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data II: Rigorous numerics*, arXiv:2305.05660v3, Lemma 2.3.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE.Common
open scoped ENNReal

set_option linter.missingDocs true

/-! ### The control of Lemma 2.3 under `E₃ ≤ E` -/

section Control

variable {W₁ : PerturbationState} {γ : Fin 2 → ℝ} {E : ℝ}

/-- **The control with the decaying weight**: for `γ ≤ (1/τ₁, g₁(0, 1)/τ₁)`, a vorticity odd in
`x₁` and `E₃(W₁) ≤ E`, the control of Part II, Lemma 2.3 with the weight `φ₁` is at most `E`.
Proof: the control is at most `max(‖ω₁ φ₁‖, E₁)` by (5.26), and both are at most `E₃`. -/
theorem velocityControl_decayWeight_le
    (hγ : γ 0 ≤ 1 / holderCoupling ∧
      γ 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling)
    (hω : IsTangentiallyOdd W₁.omega) (hE : energy₃ W₁ ≤ ENNReal.ofReal E)
    (f : VelocityComponent) :
    velocityControl γ f.holderSwitch (velocityNormWeight 0) W₁.omega quadrant upperHalfPlane ≤
      ENNReal.ofReal E := by
  have hE₁ : energy₁ W₁ ≤ ENNReal.ofReal E :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hE
  have hctrl := velocityControl_le_max_energy₁ (velocityNormWeight 0) hω γ f.holderSwitch_le_one
  rw [controlFactor_eq_one hγ, ENNReal.ofReal_one, one_mul] at hctrl
  exact hctrl.trans (max_le ((weightedNorm_decayWeight_le_energy₁ W₁ 0).trans hE₁) hE₁)

/-- **The control with the growing weight**: for `γ ≤ (1/τ₁, g₁(0, 1)/τ₁)`, a vorticity odd in
`x₁` and `E₃(W₁) ≤ E`, the control of Part II, Lemma 2.3 with the weight `φ_{g,1}` is at most
`E/μ_{g,1}`. Proof: `μ_{g,1} ‖ω₁ φ_{g,1}‖ ≤ E₃` by the definition (5.59) of `E₃`, and
`E₁ ≤ E ≤ E/μ_{g,1}` since `μ_{g,1} ≤ 1`. -/
theorem velocityControl_growWeight_le
    (hγ : γ 0 ≤ 1 / holderCoupling ∧
      γ 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling)
    (hω : IsTangentiallyOdd W₁.omega) (hE0 : 0 ≤ E) (hE : energy₃ W₁ ≤ ENNReal.ofReal E)
    (f : VelocityComponent) :
    velocityControl γ f.holderSwitch (velocityNormWeight 1) W₁.omega quadrant upperHalfPlane ≤
      ENNReal.ofReal (E / growScale 0) := by
  have hμ := growScale_pos 0
  have hE₁ : energy₁ W₁ ≤ ENNReal.ofReal E :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hE
  have hEμ : E ≤ E / growScale 0 := le_div_self hE0 hμ (growScale_le_one 0)
  have hctrl := velocityControl_le_max_energy₁ (velocityNormWeight 1) hω γ f.holderSwitch_le_one
  rw [controlFactor_eq_one hγ, ENNReal.ofReal_one, one_mul] at hctrl
  refine hctrl.trans (max_le ?_ (hE₁.trans (ENNReal.ofReal_le_ofReal hEμ)))
  change weightedNorm W₁.omega (growWeight 0) ≤ ENNReal.ofReal (E / growScale 0)
  -- the growing-weight part of `E₃`
  have h1 : ENNReal.ofReal (growScale 0) * weightedNorm W₁.omega (growWeight 0) ≤
      ENNReal.ofReal E :=
    ((le_iSup (fun i : Fin 3 ↦ ENNReal.ofReal (growScale i) *
      weightedNorm (W₁.component i) (growWeight i)) 0).trans (le_max_right _ _)).trans hE
  calc weightedNorm W₁.omega (growWeight 0)
      = ENNReal.ofReal (growScale 0 : ℝ)⁻¹ *
          (ENNReal.ofReal (growScale 0) * weightedNorm W₁.omega (growWeight 0)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hμ.le), inv_mul_cancel₀ hμ.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (growScale 0 : ℝ)⁻¹ * ENNReal.ofReal E := mul_le_mul' le_rfl h1
    _ = _ := by rw [← ENNReal.ofReal_mul (inv_nonneg.2 hμ.le), inv_mul_eq_div]

end Control

/-! ### The table of the remainder -/

/-- From `ofReal |a| ≤ ofReal C * N` and `N ≤ ofReal B` with `B ≥ 0`, `|a| ≤ max C 0 * B`. -/
private theorem abs_le_max_mul_of_ofReal_le {a C B : ℝ} {N : ℝ≥0∞} (hB : 0 ≤ B)
    (h : ENNReal.ofReal |a| ≤ ENNReal.ofReal C * N) (hN : N ≤ ENNReal.ofReal B) :
    |a| ≤ max C 0 * B := by
  have h' := h.trans (mul_le_mul' le_rfl hN)
  rcases le_total 0 C with hC | hC
  · rw [max_eq_left hC]
    rwa [← ENNReal.ofReal_mul hC, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hB)] at h'
  · rw [max_eq_right hC, zero_mul]
    rw [ENNReal.ofReal_of_nonpos hC, zero_mul] at h'
    exact ENNReal.ofReal_eq_zero.1 (le_antisymm h' zero_le)

/-- The coefficient of `E` in the bound of `|ρ_f u_A(ω₁)_f(x)|` under `E₃(W₁) ≤ E` that Part II,
Lemma 2.3 gives, Part I (5.60)-(5.61): the smaller of the decaying-weight table `C_{f,∞}(x, φ₁)`
(its control is at most `E`) and the growing-weight table `C_{f,∞}(x, φ_{g,1})` divided by
`μ_{g,1}` (its control is at most `E/μ_{g,1}`), each replaced by its positive part. Since the
tables of Lemma 2.3 combine the norms of the control into one coefficient, the division by
`μ_{g,1}` also applies to the Hölder part, which (5.61) keeps apart. -/
def remainderCoefficient {A : VelocityApproximation} (b : VelocityBudget A)
    (f : VelocityComponent) (x : ℝ^2) : ℝ :=
  min (max (b.sup f 0 x) 0) (max (b.sup f 1 x) 0 / growScale 0)

/-- **Lemma 2.3 gives the bound (5.60)-(5.61) of the remainder**: with the velocity estimates of
Part II, Lemma 2.3 and the convention `γ ≤ (1/τ₁, g₁(0, 1)/τ₁)`, the table
`remainderCoefficient` bounds the weighted velocity remainder of `ω₁` under `E₃ ≤ E`. So the
member `velocityRemainder` of `VelocityEstimates` holds for every table that dominates this one
(`VelocityEstimates.of_velocity`). Proof: the sup bound of Lemma 2.3 with each of the two weights,
whose controls are at most `E` and `E/μ_{g,1}`. -/
theorem VelocityCertificates.isRemainderBound {A : VelocityApproximation} {bv : VelocityBudget A}
    (hV : VelocityCertificates A bv)
    (hγ : bv.gamma 0 ≤ 1 / holderCoupling ∧
      bv.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling) :
    A.IsRemainderBound (remainderCoefficient bv) := by
  intro W₁ ψ₁ E hE0 hodd hψ hE x hx f
  have hμ := growScale_pos 0
  -- the two controls
  have hc₀ := velocityControl_decayWeight_le hγ hodd hE f
  have hc₁ := velocityControl_growWeight_le hγ hodd hE0 hE f
  -- the sup bound of Lemma 2.3 with the decaying weight
  have h₀ : |f.supWeight x * A.remainder W₁.omega ψ₁ f x| ≤ max (bv.sup f 0 x) 0 * E :=
    abs_le_max_mul_of_ofReal_le hE0
      (hV.sup f 0 W₁.omega ψ₁ hodd hψ (hc₀.trans_lt ENNReal.ofReal_lt_top) x hx) hc₀
  -- and with the growing weight
  have h₁ : |f.supWeight x * A.remainder W₁.omega ψ₁ f x| ≤
      max (bv.sup f 1 x) 0 / growScale 0 * E := by
    have h := abs_le_max_mul_of_ofReal_le (div_nonneg hE0 hμ.le)
      (hV.sup f 1 W₁.omega ψ₁ hodd hψ (hc₁.trans_lt ENNReal.ofReal_lt_top) x hx) hc₁
    calc |f.supWeight x * A.remainder W₁.omega ψ₁ f x|
        ≤ max (bv.sup f 1 x) 0 * (E / growScale 0) := h
      _ = max (bv.sup f 1 x) 0 / growScale 0 * E := by ring
  unfold remainderCoefficient
  rw [min_mul_of_nonneg _ _ hE0]
  exact le_min h₀ h₁

/-- A table of the velocity remainder stays one when it is enlarged on the quadrant. -/
theorem VelocityApproximation.IsRemainderBound.mono {A : VelocityApproximation}
    {c c' : VelocityComponent → ℝ^2 → ℝ} (hc : A.IsRemainderBound c)
    (h : ∀ x ∈ quadrant, ∀ f, c f x ≤ c' f x) : A.IsRemainderBound c' :=
  fun W₁ ψ₁ E hE0 hodd hψ hE x hx f ↦
    (hc W₁ ψ₁ E hE0 hodd hψ hE x hx f).trans (mul_le_mul_of_nonneg_right (h x hx f) hE0)

/-! ### The table of the nonlocal part -/

/-- A table of the nonlocal part of the bad terms stays one when it is enlarged on the
quadrant. -/
theorem FrozenProfile.IsNonlocalBound.mono {P : FrozenProfile} {A : VelocityApproximation}
    {U U' : Fin 3 → ℝ^2 → ℝ} (hU : P.IsNonlocalBound A U)
    (h : ∀ x ∈ quadrant, ∀ i, U i x ≤ U' i x) : P.IsNonlocalBound A U' :=
  fun W₁ ψ₁ E hE0 hodd hψ hE x hx i ↦
    (hU W₁ ψ₁ E hE0 hodd hψ hE x hx i).trans (mul_le_mul_of_nonneg_right (h x hx i) hE0)

/-- **The term-by-term bound is a bound of the nonlocal part**: in a weight `ρ ≥ 0` at a point of
the quadrant, if `|ρ_f(x) U_f(x)| ≤ K f`, then `|B_op(U, W̄)ᵢ(x)| ρ(x) ≤ badTermBound ρ 0 K i x`,
the bound of the bad terms without the coupling. -/
theorem FrozenProfile.abs_velocityTerm_mul_le (P : FrozenProfile)
    (U : VelocityComponent → ℝ^2 → ℝ) {ρ : ℝ^2 → ℝ} {x : ℝ^2} (hx : x ∈ quadrant)
    (hρ : 0 ≤ ρ x) {K : VelocityComponent → ℝ} (hK : ∀ f, |f.supWeight x * U f x| ≤ K f)
    (i : Fin 3) :
    |(velocityTerm U 0 P.state).component i x| * ρ x ≤ P.badTermBound ρ 0 K i x := by
  have h := P.abs_numericalCoupling_add_velocityTerm_mul_le 0 U hx hρ (X := 0)
    (fun j ↦ by fin_cases j <;> simp [PerturbationState.component]) hK i
  have hc : P.numericalCoupling 0 = 0 := by
    ext y <;> simp [numericalCoupling]
  rwa [hc, zero_add] at h

/-- **The term-by-term table of the nonlocal parts**, Part I (5.102) and (D.2): if `c` bounds the
velocity remainder of `ω₁` under `E₃ ≤ E`, the sum `badTermBound φᵢ 0 c(x) i x` of the bounds of
the terms of `B_op(u_A(ω₁), W̄)ᵢ` bounds the nonlocal parts of the decaying-weight bad terms. So
the member `nonlocalBound` of `VelocityEstimates` holds for every table that dominates this sum
(`VelocityEstimates.of_velocity`). -/
theorem VelocityApproximation.IsRemainderBound.isNonlocalBound {A : VelocityApproximation}
    {c : VelocityComponent → ℝ^2 → ℝ} (hc : A.IsRemainderBound c) (P : FrozenProfile) :
    P.IsNonlocalBound A fun i x ↦ P.badTermBound (decayWeight i) 0 (fun f ↦ c f x) i x := by
  intro W₁ ψ₁ E hE hodd hψ hE₃ x hx i
  refine (P.abs_velocityTerm_mul_le (A.remainder W₁.omega ψ₁) hx (decayWeight_pos i hx).le
    (fun f ↦ hc W₁ ψ₁ E hE hodd hψ hE₃ x hx f) i).trans (le_of_eq ?_)
  fin_cases i <;> simp [FrozenProfile.badTermBound] <;> ring

/-! ### The hypothesis `VelocityEstimates` from Lemma 2.3 -/

/-- **`VelocityEstimates` from Part II, Lemma 2.3.** Let the velocity estimates of Lemma 2.3 hold
for the approximation and its budget (`VelocityCertificates`), with the convention
`γ ≤ (1/τ₁, g₁(0, 1)/τ₁)` (the field `NumericalBounds.velocityGamma_le`). If at every point of the
quadrant the table `c = B.forcing.vorticityVelocity` dominates `remainderCoefficient`, and the
table `U = B.forcing.vorticityNonlocal` dominates the term-by-term sum `badTermBound φᵢ 0 c`, then
the hypothesis `VelocityEstimates P D B` of the blowup theorems holds. So its members
`velocityRemainder` and `nonlocalBound` are no further assumptions on all vorticities: for such
tables they are two inequalities between tables. -/
theorem VelocityEstimates.of_velocity {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (hV : VelocityCertificates D.approx B.velocity)
    (hγ : B.velocity.gamma 0 ≤ 1 / holderCoupling ∧
      B.velocity.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling)
    (hc : ∀ x ∈ quadrant, ∀ f,
      remainderCoefficient B.velocity f x ≤ B.forcing.vorticityVelocity f x)
    (hU : ∀ x ∈ quadrant, ∀ i,
      P.badTermBound (decayWeight i) 0 (fun f ↦ B.forcing.vorticityVelocity f x) i x ≤
        B.forcing.vorticityNonlocal i x) :
    VelocityEstimates P D B :=
  have hR : D.approx.IsRemainderBound B.forcing.vorticityVelocity :=
    (hV.isRemainderBound hγ).mono hc
  ⟨hV, hR, (hR.isNonlocalBound P).mono hU⟩

end Boussinesq.BoundaryBlowup
