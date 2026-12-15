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

Part I bounds the weighted velocity remainder of `ω₁` under `E₃ ≤ E` by a table `c` times `E`
((5.60)-(5.61)), and the bad terms of the decaying weights by the sum of the bounds of their terms
((D.2)). Does the table follow from the velocity estimates of Part II, Lemma 2.3
(`VelocityCertificates`), or is it a further assumption on all vorticities? (question
`bb-assumed`)

## The idea

It follows, for a table that is large enough. Under `E₃(W₁) ≤ E` and the convention
`γ ≤ (1/τ₁, g₁(0, 1)/τ₁)`, the control of Lemma 2.3 with the weight `φ₁` is at most `E` and the
control with the weight `φ_{g,1}` is at most `E/μ_{g,1}` (Part I (5.26) and (5.59)). So the sup
bound of Lemma 2.3 gives `|ρ_f u_A(ω₁)_f(x)| ≤ min(C_{f,∞}(x, φ₁), C_{f,∞}(x, φ_{g,1})/μ_{g,1}) E`,
which is the table `remainderCoefficient`. This bounds every normalized observation. Its supremum,
the least physical coefficient, therefore bounds the remainder as well. The bundle uses at least
this price and need not dominate an independently maximized upper table.
The bad term `B_op(u_A(ω₁), W̄)ᵢ` is a sum of products
of a component of the remainder with a derivative of the profile; the bound of its terms is
`FrozenProfile.abs_velocityTerm_mul_le`.

## Main results

* `velocityControl_decayWeight_le`, `velocityControl_growWeight_le`: the two controls are at most
  `E` and `E/μ_{g,1}` (**all** states with `E₃ ≤ E`, all `γ` with the convention).
* `VelocityCertificates.isRemainderBound`: Lemma 2.3 gives `IsRemainderBound` for the table
  `remainderCoefficient` (**all** velocity approximations and budgets).
* `VelocityApproximation.IsRemainderBound.mono`: the property passes to tables that are larger on
  the quadrant.
* `Certificates.velocityRemainder`: the table `vorticityVelocity` of the bundle bounds the
  remainder (**all** profiles, data and budgets with the hypotheses of the bundle).
* `FrozenProfile.abs_velocityTerm_mul_le`: the term-by-term bound of `B_op(U, W̄)ᵢ` in a weight.

## Relations

`VelocityCertificates`, `velocityControl` and `velocityNormWeight` are from
`Interfaces/Certificates.lean`, `IsRemainderBound`, `remainderCoefficient` and `badTermBound` from
`Interfaces/ForcingBounds.lean`, `Certificates` from `Interfaces/Bundle.lean`. The control is
bounded by the energy in `Analysis/EnergyControl.lean` (`velocityControl_le_max_energy₁`,
`controlFactor_eq_one`), and the bound of the bad terms by their terms is
`FrozenProfile.abs_numericalCoupling_add_velocityTerm_mul_le` (`Stability/WeightedForcing.lean`).

`Stability/NonlinearTables.lean` uses the two bounds of the control for the Hölder estimate of
the remainder. `Stability/Bootstrap.lean` and the Euler estimates use
`Certificates.velocityRemainder`; `Stability/ModeErrors.lean` uses the term-by-term bound in the
weight `φ_elli`. `Outline.lean` names `Certificates.velocityRemainder` among the theorems on the
hypotheses. The convention on `γ` is the field `NumericalBounds.velocityGamma_le`.

## What stays open

The estimates of Lemma 2.3 themselves (`VelocityCertificates`) are not proved. The estimate of
`ρ₄ u_A` by `‖ω₁ φ₁‖` of Part I, Section 5.3, which would give a third candidate for the minimum
in the component `u`, is not among the hypotheses and is not used.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.26), (5.59)-(5.61), (5.103),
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
  simpa only [controlFactor_eq_one hγ, one_mul] using
    velocityControl_decayWeight_le_controlFactor_mul (γ := γ) hω hE f

/-- Dividing both directional parameters by the same subunit divisor enlarges the control
factor by at most its reciprocal. -/
theorem controlFactor_div_le {gamma : Fin 2 → ℝ} {scale : ℝ} (hs : 0 < scale)
    (hs1 : scale ≤ 1) (hgamma : controlFactor gamma ≤ 1) :
    controlFactor (fun dir ↦ gamma dir / scale) ≤ 1 / scale := by
  unfold controlFactor at *
  obtain ⟨_, ha, hb⟩ := max_le_iff.mp hgamma |>.imp_right max_le_iff.mp
  refine max_le ((le_div_iff₀ hs).2 (by simpa using hs1)) (max_le ?_ ?_)
  · calc gamma 0 / scale * holderCoupling = (gamma 0 * holderCoupling) / scale := by ring
         _ ≤ _ := div_le_div_of_nonneg_right ha hs.le
  · calc gamma 1 / scale * holderCoupling / holderGap 0 (EuclideanSpace.single 1 1) =
             (gamma 1 * holderCoupling / holderGap 0 (EuclideanSpace.single 1 1)) / scale := by ring
         _ ≤ _ := div_le_div_of_nonneg_right hb hs.le

/-- The growing supremum and the directional Hölder control fit the same energy conversion,
provided the directional factor costs no more than the reciprocal growing coupling. -/
theorem velocityControl_growing_price {state : PerturbationState} {gamma : Fin 2 → ℝ} {energy : ℝ}
    (odd : IsTangentiallyOdd state.omega)
    (bound : energy₃ state ≤ ENNReal.ofReal energy)
    (factor : controlFactor gamma ≤ 1 / growScale 0) (component : VelocityComponent) :
    velocityControl gamma component.holderSwitch (velocityNormWeight 1) state.omega quadrant
        upperHalfPlane ≤ ENNReal.ofReal (energy / growScale 0) := by
  have pos := growScale_pos 0
  have first : energy₁ state ≤ ENNReal.ofReal energy :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans bound
  have weighted : ENNReal.ofReal (growScale 0) * weightedNorm state.omega (growWeight 0) ≤
      ENNReal.ofReal energy :=
    ((le_iSup (fun index : Fin 3 ↦ ENNReal.ofReal (growScale index) *
      weightedNorm (state.component index) (growWeight index)) 0).trans (le_max_right _ _)).trans
        bound
  have hinv : 0 ≤ ((growScale 0 : ℝ)⁻¹) := inv_nonneg.mpr pos.le
  refine (velocityControl_le_max_energy₁ (velocityNormWeight 1) odd gamma
    component.holderSwitch_le_one).trans (max_le ?_ ?_)
  · change weightedNorm state.omega (growWeight 0) ≤ _
    calc weightedNorm state.omega (growWeight 0) = ENNReal.ofReal (growScale 0 : ℝ)⁻¹ *
            (ENNReal.ofReal (growScale 0) * weightedNorm state.omega (growWeight 0)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hinv, inv_mul_cancel₀ pos.ne',
                ENNReal.ofReal_one, one_mul]
         _ ≤ _ := (mul_le_mul' le_rfl weighted).trans_eq (by
           rw [← ENNReal.ofReal_mul hinv, inv_mul_eq_div])
  · calc ENNReal.ofReal (controlFactor gamma) * energy₁ state ≤
            ENNReal.ofReal (1 / (growScale 0 : ℝ)) * ENNReal.ofReal energy :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal factor) first
         _ = _ := by rw [one_div, ← ENNReal.ofReal_mul hinv, inv_mul_eq_div]

/-- **The control with the growing weight**: for `γ ≤ (1/τ₁, g₁(0, 1)/τ₁)`, a vorticity odd in
`x₁` and `E₃(W₁) ≤ E`, the control of Part II, Lemma 2.3 with the weight `φ_{g,1}` is at most
`E/μ_{g,1}`. Proof: `μ_{g,1} ‖ω₁ φ_{g,1}‖ ≤ E₃` by the definition (5.59) of `E₃`, and
`E₁ ≤ E ≤ E/μ_{g,1}` since `μ_{g,1} ≤ 1`. -/
theorem velocityControl_growWeight_le
    (hγ : γ 0 ≤ 1 / holderCoupling ∧
      γ 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling)
    (hω : IsTangentiallyOdd W₁.omega) (_hE0 : 0 ≤ E) (hE : energy₃ W₁ ≤ ENNReal.ofReal E)
    (f : VelocityComponent) :
    velocityControl γ f.holderSwitch (velocityNormWeight 1) W₁.omega quadrant upperHalfPlane ≤
      ENNReal.ofReal (E / growScale 0) := by
  apply velocityControl_growing_price hω hE _ f
  rw [controlFactor_eq_one hγ]
  exact (le_div_iff₀ (by exact_mod_cast growScale_pos 0)).2 (by simpa using growScale_le_one 0)

/-- The growing global sup row uses the December directional normalization. The inequality
`μ ≤ b ≤ 1` lets this row use the same `E/μ` paid by the growing supremum. -/
theorem velocityControl_growSup_le {A : VelocityApproximation} {v : VelocityBudget A}
    (hγ : v.gamma 0 ≤ 1 / holderCoupling ∧
      v.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling)
    (hω : IsTangentiallyOdd W₁.omega) (hE : energy₃ W₁ ≤ ENNReal.ofReal E)
    (f : VelocityComponent) :
    velocityControl (v.supGamma 1) f.holderSwitch (velocityNormWeight 1) W₁.omega quadrant
      upperHalfPlane ≤ ENNReal.ofReal (E / growScale 0) := by
  apply velocityControl_growing_price hω hE _ f
  change controlFactor (fun dir ↦ v.gamma dir / growingDirectionDivisor) ≤ _
  have hg := controlFactor_div_le (gamma := v.gamma) (scale := (growingDirectionDivisor : ℝ))
    (by norm_num [growingDirectionDivisor]) (by norm_num [growingDirectionDivisor])
    (controlFactor_eq_one hγ).le
  exact hg.trans (by norm_num [growingDirectionDivisor, growScale])

end Control

/-! ### The table of the remainder -/

/-- **Lemma 2.3 gives the bound (5.60)-(5.61) of the remainder**: with the velocity estimates of
Part II, Lemma 2.3 and the convention `γ ≤ (1/τ₁, g₁(0, 1)/τ₁)`, the table
`remainderCoefficient` bounds the weighted velocity remainder of `ω₁` under `E₃ ≤ E`. So every
table that dominates this one bounds it (`Certificates.velocityRemainder`). Proof: the sup bound
of Lemma 2.3 with each of the two weights, whose controls are at most `E` and `E/μ_{g,1}`. -/
theorem VelocityCertificates.isRemainderBound {A : VelocityApproximation} {bv : VelocityBudget A}
    (hV : VelocityCertificates A bv)
    (hγ : bv.gamma 0 ≤ 1 / holderCoupling ∧
      bv.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling) :
    A.IsRemainderBound (remainderCoefficient bv) := by
  intro W₁ ψ₁ E hE0 hodd hψ hE x hx f
  have hμ := growScale_pos 0
  -- the two controls
  have hc₀ := velocityControl_decayWeight_le hγ hodd hE f
  have hc₁ := velocityControl_growSup_le (v := bv) hγ hodd hE f
  -- the sup bound of Lemma 2.3 with the decaying weight
  have h₀ : |f.supWeight x * A.remainder W₁.omega ψ₁ f x| ≤ max (bv.sup f 0 x) 0 * E :=
    hV.sup_le_of_control f 0 hodd hψ hx hE0 hc₀
  -- and with the growing weight
  have h₁ : |f.supWeight x * A.remainder W₁.omega ψ₁ f x| ≤
      max (bv.sup f 1 x) 0 / growScale 0 * E := by
    have h := hV.sup_le_of_control f 1 hodd hψ hx (div_nonneg hE0 hμ.le) hc₁
    calc |f.supWeight x * A.remainder W₁.omega ψ₁ f x|
        ≤ max (bv.sup f 1 x) 0 * (E / growScale 0) := h
      _ = max (bv.sup f 1 x) 0 / growScale 0 * E := by ring
  unfold remainderCoefficient
  rw [min_mul_of_nonneg _ _ hE0]
  exact le_min h₀ h₁

/-- An old forcing budget satisfying the comparison with the Part II coefficient is unchanged
by completion. No separate comparison is required by the new hypotheses. -/
theorem VelocityCertificates.withPhysicalRemainder_eq {A : VelocityApproximation}
    {bv : VelocityBudget A} (velocity : VelocityCertificates A bv)
    (gamma : bv.gamma 0 ≤ 1 / holderCoupling ∧
      bv.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling)
    (raw : ForcingBudget) (old : ∀ x ∈ quadrant, ∀ f,
      remainderCoefficient bv f x ≤ raw.vorticityVelocity f x) :
    raw.withPhysicalRemainder A = raw := by
  apply raw.withPhysicalRemainder_eq
  intro x hx f
  refine le_trans ?_ (old x hx f)
  apply VelocityApproximation.physicalRemainderPrice_le
  · exact le_min (le_max_right _ _) (div_nonneg (le_max_right _ _) (growScale_pos 0).le)
  · intro state stream energy he ho hs hE
    exact velocity.isRemainderBound gamma state stream energy he.le ho hs hE x hx f

/-- **The completed forcing table bounds the velocity remainder**, Part I (5.60)-(5.61). -/
theorem Certificates.velocityRemainder {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (C : Certificates P D B) : D.approx.IsRemainderBound B.forcing.vorticityVelocity :=
  C.toVelocityEstimates.velocityRemainder

/-- An upper bound on the nonlocal part remains valid when its table is enlarged. -/
theorem FrozenProfile.IsNonlocalBound.mono {P : FrozenProfile} {A : VelocityApproximation}
    {U U' : Fin 3 → ℝ^2 → ℝ} (hU : P.IsNonlocalBound A U)
    (h : ∀ x ∈ quadrant, ∀ i, U i x ≤ U' i x) : P.IsNonlocalBound A U' :=
  fun W₁ ψ₁ E hE0 hodd hψ hE x hx i ↦
    (hU W₁ ψ₁ E hE0 hodd hψ hE x hx i).trans (mul_le_mul_of_nonneg_right (h x hx i) hE0)

/-! ### The bad terms term by term -/

/-- **The term-by-term bound of the bad terms**: in a weight `ρ ≥ 0` at a point of the quadrant,
if `|ρ_f(x) U_f(x)| ≤ K f`, then `|B_op(U, W̄)ᵢ(x)| ρ(x) ≤ badTermBound ρ 0 K i x`, the bound of
the bad terms without the coupling. -/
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

/-- A componentwise velocity bound gives a decaying-weight bound on its action on the profile. -/
theorem VelocityApproximation.IsRemainderBound.isNonlocalBound {A : VelocityApproximation}
    {c : VelocityComponent → ℝ^2 → ℝ} (hc : A.IsRemainderBound c) (P : FrozenProfile) :
    P.IsNonlocalBound A fun i x ↦ P.badTermBound (decayWeight i) 0 (fun f ↦ c f x) i x := by
  intro W₁ ψ₁ E hE hodd hψ hE₃ x hx i
  refine (P.abs_velocityTerm_mul_le (A.remainder W₁.omega ψ₁) hx (decayWeight_pos i hx).le
    (fun f ↦ hc W₁ ψ₁ E hE hodd hψ hE₃ x hx f) i).trans (le_of_eq ?_)
  fin_cases i <;> simp [FrozenProfile.badTermBound] <;> ring

end Boussinesq.BoundaryBlowup
