/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Label.Budgets
public import Euler.Packets.Parent.JoinedBudget
public import Euler.Packets.Parent.ForwardBudget
public import Euler.Packets.Source.Propagator

/-!
# Budgets from the physical parent fields

These constructors take the parent displacement `X - id` and velocity `X_t` with the factorial
Sobolev bounds (3.15), together with the physical growth estimate of the transverse propagator.
The propagator hypothesis (iii) of §3.2 and every inverse radius guard are derived. The
quadratic-form and smallness hypothesis (ii) stays in the data. The acceleration `X_tt` of (3.15)
is not used: the history inverse needs no bound on `F_tt` or on the Hessian.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketParentPhysicalBudgets

open Set ContinuousLinearMap EulerLpTranslation Euler.PacketCofactor Euler.PacketPiola
  Euler.PacketParentLabelBounds Euler.PacketSourcePropagator Euler.TransversePacketProvider
  Euler.Gevrey Euler.VolterraConvolution Euler.TimeIntervalRestriction
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The ball `|x| ≤ 1/2` on which the transverse bounds are required. -/
@[expose] def halfBall : Set ℝ^3 := {x | ‖x‖ ≤ (1/2 : ℝ)}

/-- The propagator cost `3 (frameAmplitude K)³ C_p` in physical labels. -/
@[expose] def physicalCost (K Cp : ℝ) : ℝ := 3*(frameAmplitude K)^3*Cp

/-- The propagator cost is nonnegative. -/
theorem physicalCost_nonneg (K Cp : ℝ) (hCp : 0 ≤ Cp) : 0 ≤ physicalCost K Cp := by
  have h := frameAmplitude_nonneg K
  unfold physicalCost
  positivity

/-- At a zero-history stage the label bounds and the physical propagator give the forward budget,
before any forcing is chosen. -/
@[expose] def forwardBudget (D : Data U) (q : ℕ)
    (A V : Icc (0 : ℝ) D.T → SmoothL2Field ℝ^3)
    (ℓ K Cp : ℝ) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hK : 0 ≤ K) (hCp : 0 ≤ Cp)
    (hA : ∀ t, HasLabelBound K (A t)) (hV : ∀ t, HasLabelBound K (V t))
    (hF : ∀ t x, D.F.field t x = ContinuousLinearMap.id ℝ ℝ^3 + fderiv ℝ (A t).field (ℓ • x))
    (hF₁ : ∀ t x, D.F₁.field t x = fderiv ℝ (V t).field (ℓ • x))
    (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
    (g : C(Icc (0 : ℝ) D.T, ℝ)) (hg : ∀ t, 0 < g t)
    (hg0 : g ⟨0, le_rfl, D.T_pos.le⟩ = 1)
    (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω)
    (hsub : D.support ⊆ Ω) (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))
    (hphysical : PhysicalGrowth D halfBall g Cp) : Euler.TransversePacketForward.Budget D
    (Fin 4) q := by
  have hbF := coefficient_deformation_bound D.F A (ℓ • ContinuousLinearMap.id ℝ ℝ^3)
    (labelScaling_norm_le ℓ hℓ hℓ1) hF K hK hA
  have hbF₁ := coefficient_gradient_bound D.F₁ V (ℓ • ContinuousLinearMap.id ℝ ℝ^3)
    (labelScaling_norm_le ℓ hℓ hℓ1) hF₁ K hK hV
  have hz : ∀ t x, ‖D.F.field t x‖ ≤ frameAmplitude K := by
    intro t x
    simpa only [norm_iteratedFDeriv_zero, majorant, Nat.zero_add, Nat.factorial_zero,
      Nat.cast_one, pow_zero, mul_one, one_pow] using hbF 0 t x
  apply Euler.PacketParentForwardBudget.sourceForwardBudget D q (coefficientRadius K)
    (frameAmplitude K) (gradientAmplitude K) (physicalCost K Cp)
    (coefficientRadius_nonneg K) (frameAmplitude_nonneg K) (gradientAmplitude_nonneg K)
    (physicalCost_nonneg K Cp hCp) hdet hbF hbF₁ g hg hg0 Ω hΩ hΩo hsub hΩball
  intro t s hst x hx
  exact propagator_bound_of_deformation D halfBall g hg Cp (frameAmplitude K)
    hCp (frameAmplitude_nonneg K) hphysical (fun r y _ ↦ hdet r y)
    (fun r y _ ↦ hz r y) t s hst x hx

/-- With positive history the label bounds and the physical propagator give the joined budget,
before any forcing is chosen. -/
@[expose] def joinedBudget (D : Data U) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T) (q : ℕ)
    (A V : Icc (0 : ℝ) D.T → SmoothL2Field ℝ^3)
    (ℓ K Ti Cp : ℝ) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hK : 0 ≤ K)
    (hτ1 : τ ≤ 1) (hTi : τ⁻¹ ≤ Ti) (hCp : 0 ≤ Cp)
    (hA : ∀ t, HasLabelBound K (A t)) (hV : ∀ t, HasLabelBound K (V t))
    (hF : ∀ t x, D.F.field t x = ContinuousLinearMap.id ℝ ℝ^3 + fderiv ℝ (A t).field (ℓ • x))
    (hF₁ : ∀ t x, D.F₁.field t x = fderiv ℝ (V t).field (ℓ • x))
    (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
    (g : C(Icc (0 : ℝ) (D.T - τ), ℝ)) (hg : ∀ t, 0 < g t)
    (hg0 : g ⟨0, le_rfl, (sub_pos.mpr hτT).le⟩ = 1)
    (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω)
    (hsub : D.support ⊆ Ω) (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))
    (hphysical : PhysicalGrowth (D.tail τ hτ.le hτT) halfBall g Cp) :
    Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) q := by
  have hbF := coefficient_deformation_bound D.F A (ℓ • ContinuousLinearMap.id ℝ ℝ^3)
    (labelScaling_norm_le ℓ hℓ hℓ1) hF K hK hA
  have hbF₁ := coefficient_gradient_bound D.F₁ V (ℓ • ContinuousLinearMap.id ℝ ℝ^3)
    (labelScaling_norm_le ℓ hℓ hℓ1) hF₁ K hK hV
  have hz : ∀ t x, ‖D.F.field t x‖ ≤ frameAmplitude K := by
    intro t x
    simpa only [norm_iteratedFDeriv_zero, majorant, Nat.zero_add, Nat.factorial_zero,
      Nat.cast_one, pow_zero, mul_one, one_pow] using hbF 0 t x
  apply Euler.PacketParentJoinedBudget.sourceJoinedBudget D τ hτ hτT q Ti (coefficientRadius K)
    (frameAmplitude K) (gradientAmplitude K) (physicalCost K Cp)
    hτ1 hTi (coefficientRadius_nonneg K) (frameAmplitude_nonneg K) (gradientAmplitude_nonneg K)
    (physicalCost_nonneg K Cp hCp) hdet hbF hbF₁
    g hg hg0 Ω hΩ hΩo hsub hΩball
  intro t s hst x hx
  exact propagator_bound_of_deformation (D.tail τ hτ.le hτT) halfBall g hg Cp (frameAmplitude K)
    hCp (frameAmplitude_nonneg K) hphysical
    (fun r y _ ↦ hdet (tailInclusion D.T τ hτ.le r) y)
    (fun r y _ ↦ hz (tailInclusion D.T τ hτ.le r) y) t s hst x hx

end Euler.PacketParentPhysicalBudgets
