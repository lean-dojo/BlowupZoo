/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Source.Profiles

/-!
# Regularity of the source profiles

The residual computation of §3.6 differentiates every profile in time along slices and
differentiates the pressures in space and angle. The profile witnesses of the high, mean and
corrector profiles of the forward source recursion give their slice differentiability, and the high
and mean pressures are smooth at every grade. The mean pressure does not depend on the angle, and
each high profile is tangent to the normal `m`, as the fast pressure term `m ∂_θ π` of (3.29)
requires.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketPointJets Euler.PacketProfileRecursion
open scoped ContDiff

/-- A field with a time derivative is slice differentiable at every point of the interval. -/
private theorem Field.sliceDifferentiable {P T : ℝ} [Fact (0 < P)] {raw raw_t : VectorField}
    (G : Field P T raw) (H : Field P T raw_t) (hT : 0 ≤ T) (hd : TimeDerivative hT G H)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) (θ : ℝ) :
    SliceDifferentiable (Icc (0 : ℝ) T) raw (t, (x, θ)) :=
  ⟨(G.raw_hasDerivWithinAt hT H hd t x θ).differentiableWithinAt,
    (G.raw_smooth t).differentiable (by simp) (x, θ)⟩

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} (hT : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  (A : Euler.TransversePacketProvider.Solution P D 0)

include hT in
/-- Each high profile of the source recursion is slice differentiable. -/
theorem source_high_slice (p : ℕ) (t : Icc (0 : ℝ) M.T) (x : ℝ^3) (θ : ℝ) :
    SliceDifferentiable (Icc (0 : ℝ) M.T) (sourceProfiles M S A p).high (t, (x, θ)) :=
  let W := sourceProfileWitness M hT S A p
  W.high.sliceDifferentiable W.highDerivative M.T_pos.le W.high_time t x θ

include hT in
/-- Each mean profile of the source recursion is slice differentiable. -/
theorem source_mean_slice (p : ℕ) (t : Icc (0 : ℝ) M.T) (x : ℝ^3) (θ : ℝ) :
    SliceDifferentiable (Icc (0 : ℝ) M.T) (sourceProfiles M S A p).mean (t, (x, θ)) :=
  let W := sourceProfileWitness M hT S A p
  W.mean.sliceDifferentiable W.meanDerivative M.T_pos.le W.mean_time t x θ

include hT in
/-- Each corrector of the source recursion is slice differentiable. -/
theorem source_corrector_slice (p : ℕ) (t : Icc (0 : ℝ) M.T) (x : ℝ^3) (θ : ℝ) :
    SliceDifferentiable (Icc (0 : ℝ) M.T) (sourceProfiles M S A p).corrector (t, (x, θ)) :=
  let W := sourceProfileWitness M hT S A p
  W.corrector.sliceDifferentiable W.correctorDerivative M.T_pos.le W.corrector_time t x θ

include hT in
/-- Each high pressure of the source recursion is smooth in space and angle at every time. -/
theorem source_highPressure_smooth (p : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ^3 × ℝ ↦ (sourceProfiles M S A p).highPressure (t, y)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [sourceProfiles, profiles_zero]
    exact contDiff_const
  obtain ⟨_, B, -, h⟩ := sourceProfiles_high_solution M hT S A p hp
  rw [h]
  exact B.scalar_smooth t

include hT in
/-- Each mean pressure of the source recursion is smooth in space and angle at every time. -/
theorem source_meanPressure_smooth (p : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ^3 × ℝ ↦ (sourceProfiles M S A p).meanPressure (t, y)) := by
  obtain rfl | rfl | hp : p = 0 ∨ p = 1 ∨ 2 ≤ p := by omega
  · rw [sourceProfiles, profiles_zero]
    exact contDiff_const
  · rw [sourceProfiles, profiles_one]
    exact contDiff_const
  rw [(sourceProfiles_mean_eq M hT S A p hp).2]
  exact (sourceMeanSolution M hT S A p hp).scalar_spatial_smooth t

include hT in
/-- The angular derivative of each mean pressure of the source recursion vanishes. -/
theorem source_meanPressure_angle (p : ℕ) (t : ℝ) (x : ℝ^3) (θ : ℝ) :
    (pressureJet (sourceProfiles M S A p).meanPressure (t, (x, θ))).2 angleDirection = 0 := by
  obtain rfl | rfl | hp : p = 0 ∨ p = 1 ∨ 2 ≤ p := by omega
  · simp only [sourceProfiles, profiles_zero]
    change (pressureJet (0 : ScalarField) (t, (x, θ))).2 angleDirection = 0
    rw [pressureJet_zero]
    rfl
  · simp only [sourceProfiles, profiles_one, primaryProfile]
    rw [pressureJet_zero]
    rfl
  rw [(sourceProfiles_mean_eq M hT S A p hp).2]
  exact (sourceMeanSolution M hT S A p hp).scalar_angle_jet t x θ

include hT in
/-- Each high profile of the source recursion is orthogonal to the transported normal `m`. -/
theorem source_high_tangent (p : ℕ) (t : Icc (0 : ℝ) M.T) (x : ℝ^3) (θ : ℝ) :
    inner ℝ (D.normalField (t, (x, θ))) ((sourceProfiles M S A p).high (t, (x, θ))) = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [sourceProfiles, profiles_zero]
    exact inner_zero_right _
  obtain ⟨_, B, h, -⟩ := sourceProfiles_high_solution M hT S A p hp
  rw [h]
  exact B.vector_tangent ⟨t, by rw [← hT]; exact t.property⟩ x θ

end Euler.PacketCylinderField
