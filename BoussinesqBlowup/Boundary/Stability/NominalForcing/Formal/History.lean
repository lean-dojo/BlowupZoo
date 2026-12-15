module

public import BoussinesqBlowup.Boundary.Stability.ModeErrors

/-!
# Scaling an entire stopped history at one observation

## Motivation
Does the jet correction of the mode field remain quadratic along a scaled comparison history?

## The idea
Factor the history coefficient out of each integral. Both the transport action and the origin
jet scale in the mode field; velocity and strain enter the corrected action linearly.

## Main results
* `FiniteRankData.duhamelSum_scale_history` (all): the state scales with the whole history.
* `jetCorrectedVelocityTerm_on_ray` (all): the signed corrected action on the scaled state.
* `streamVelocity_strain_scale_history` (all): velocity and origin strain scale together.

## Relations
Reuses `velocityTerm_sum_smul_right`, `originJet_sum_smul` and `velocityTerm_add_left`.

## What stays open
The authors' test domain and the signed two-point margin are separate comparisons.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- Scaling every coefficient in the stopped history scales its Duhamel state, even at a stop. -/
theorem FiniteRankData.duhamelSum_scale_history (D : FiniteRankData) (a : D.Mode → ℝ → ℝ)
    (t factor : ℝ) : D.duhamelSum (fun m r ↦ factor * a m r) t = factor • D.duhamelSum a t := by
  unfold FiniteRankData.duhamelSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ext x <;> simp [duhamel, mul_assoc, intervalIntegral.integral_const_mul]

/-- The same linearity holds for the actual streams, not only for the vorticity data. -/
theorem streamDuhamel_scale_history (a : ℝ → ℝ) (field : ℝ → ℝ^2 → ℝ) (t factor : ℝ) :
    streamDuhamel (fun r ↦ factor * a r) field t = factor • streamDuhamel a field t := by
  funext x
  simp [streamDuhamel, mul_assoc, intervalIntegral.integral_const_mul]

/-- Scale the origin jet before subtracting it. The result prices the actual signed jet term,
not the sum of two separately maximized absolute jet estimates. -/
theorem jetCorrectedVelocityTerm_on_ray (fixed varying : VelocityComponent → ℝ^2 → ℝ)
    (c d factor : ℝ) (G : PerturbationState)
    (hG : ∀ j, ContDiffOn ℝ 2 (G.component j) {y | 0 ≤ y 1}) (j : Fin 3) (x : ℝ^2) :
    (jetCorrectedVelocityTerm (fixed + factor • varying) (c + factor * d) (factor • G)).component
        j x = factor * (jetCorrectedVelocityTerm fixed c G).component j x +
      factor ^ 2 * (jetCorrectedVelocityTerm varying d G).component j x := by
  let singleton := ({()} : Finset Unit)
  have hr (V e) : (velocityTerm V e (factor • G)).component j x =
      factor * (velocityTerm V e G).component j x := by
    simpa only [singleton, Finset.sum_singleton] using velocityTerm_sum_smul_right singleton
      (fun _ ↦ factor) V e (fun _ ↦ G) (fun _ _ k ↦ (hG k).differentiableOn (by norm_num)) j x
  have hl : velocityTerm (factor • varying) (factor * d) G = factor • velocityTerm varying d G := by
    simpa only [singleton, Finset.sum_singleton, Pi.smul_def, smul_eq_mul] using
      velocityTerm_sum_smul_left G singleton
      (fun _ ↦ factor) (fun _ ↦ varying) (fun _ ↦ d)
  have hj : (factor • G).originJet j = factor * G.originJet j := by
    simpa only [singleton, Finset.sum_singleton] using originJet_sum_smul singleton
      (fun _ ↦ factor) (fun _ ↦ G) (fun _ _ ↦ hG) j
  simp only [jetCorrectedVelocityTerm, PerturbationState.sub_component, Pi.sub_apply,
    sum_smul_nonlinearRange_component, hr, velocityTerm_add_left, hl, hj,
    PerturbationState.add_component, PerturbationState.smul_component, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- On a scalar comparison history the observed velocity and origin strain scale together. -/
theorem streamVelocity_strain_scale_history (ψ : ℝ^2 → ℝ) (hψ : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1})
    (s : ℝ) : streamVelocity (s • ψ) = s • streamVelocity ψ ∧
        streamStrain (s • ψ) = s * streamStrain ψ := by
  let singleton := ({()} : Finset Unit)
  have hs : streamStrain (s • ψ) = s * streamStrain ψ := by
    simpa only [singleton, Finset.sum_singleton] using streamStrain_sum_smul singleton
      (fun _ ↦ s) (fun _ ↦ ψ) (fun _ _ ↦ hψ)
  refine ⟨?_, hs⟩
  funext k x
  have hk : strainFreeVelocity (s • ψ) k x = s * strainFreeVelocity ψ k x := by
    simpa only [singleton, Finset.sum_singleton] using strainFreeVelocity_sum_smul singleton
      (fun _ ↦ s) (fun _ ↦ ψ) (fun _ _ ↦ hψ) k x
  change streamVelocity (s • ψ) k x = s * streamVelocity ψ k x
  cases k <;> simp only [strainFreeVelocity_u_eq, strainFreeVelocity_v_eq, strainFreeVelocity_ux_eq,
    strainFreeVelocity_uy_eq, strainFreeVelocity_vx_eq, hs] at hk <;> linear_combination hk

end Boussinesq.BoundaryBlowup
