/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Amplification
public import Euler.Packets.Source.Propagator

/-!
# Growth profile of a geometry stage in source time

The source packet budgets measure time from the activation time `t₀`, on `[0, T]`, while
Proposition 4.1 is proved in the rescaled time `τ = a (t - t₀)/ε`. Read in source time, the growth
profile `Z` of a stage has the weighted-growth property `PhysicalGrowth` with constant
`560 Θ¹⁰ / ε`, by the transverse propagator bound of Claim 4 of Proposition 4.1. The bridge
hypotheses only identify the coefficient interval, the strain and the normal field of the stage with
those of the source data.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

namespace Euler.PacketGeometrySourceGrowth

open Set InnerProductSpace Euler.PacketMovingFrame Euler.PacketMovingFrame.PhysicalGeometryData
  Euler.PacketSourcePropagator Euler.TransversePacketProvider

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U) {Ω : Set ℝ^3} (G : PhysicalGeometryData {x : ℝ^3 // x ∈ Ω})
  {F F₁ Z Z₁ : ℝ → ℝ} (H : PhysicalGeometryConclusion G F F₁ Z Z₁)

/-- The growth profile `g(t) = Z (a t / ε)` on the source interval `[0, T]`, a continuous function
because `Z` is differentiable. -/
@[expose] def growthProfile : C(Icc (0 : ℝ) D.T, ℝ) where
  toFun t := Z ((G.a/G.ε)*t)
  continuous_toFun := (continuous_iff_continuousAt.mpr
    (fun t ↦ (H.Z_derivative t).continuousAt)).comp
      (continuous_const.mul continuous_subtypeVal)

/-- The growth profile agrees with the physical profile of `Z` at time `t₀ + t`. -/
private theorem growthProfile_eq_physical (t : Icc (0 : ℝ) D.T) :
    growthProfile D G H t = physicalProfile Z G.t₀ G.a G.ε (G.t₀+t) := by
  simp only [growthProfile, ContinuousMap.coe_mk, physicalProfile, scaledTime, add_sub_cancel_left]

/-- The growth profile starts at `g(0) = Z(0) = 1`. -/
theorem growthProfile_initial :
    growthProfile D G H ⟨0, le_rfl, D.T_pos.le⟩=1 := by
  simpa only [growthProfile, ContinuousMap.coe_mk, mul_zero] using H.initial_values.2.2.1

/-- The growth profile is positive when the stage horizon ends at the source time `t₀ + T`. -/
theorem growthProfile_pos (hhorizon : G.time G.H = G.t₀ + D.T)
    (t : Icc (0 : ℝ) D.T) : 0 < growthProfile D G H t := by
  rw [growthProfile_eq_physical]
  apply H.physical_profile_positive
  rw [hhorizon]
  exact ⟨by linarith [t.property.1], by linarith [t.property.2]⟩

/-- The propagator constant `560 Θ¹⁰ / ε` of Claim 4 of Proposition 4.1. -/
@[expose] def growthConstant : ℝ := 560*G.Θ^10/G.ε

/-- The transverse propagator bound of Proposition 4.1, Claim 4, transported to source time: every
tangent solution `w` of the linearized equation satisfies `‖w t‖ ≤ (560 Θ¹⁰/ε) g(t)/g(s) ‖w s‖`
for `s ≤ t`. -/
theorem physicalGrowth_of_geometry
    (hinterval : G.S = Icc G.t₀ (G.t₀ + D.T))
    (hhorizon : G.time G.H = G.t₀ + D.T)
    (hstrain : ∀ (x : {x : ℝ^3 // x ∈ Ω}) (t : Icc (0 : ℝ) D.T),
      G.M x (G.t₀ + t) = D.M.field t x.val)
    (hnormal : ∀ (x : {x : ℝ^3 // x ∈ Ω}) (t : Icc (0 : ℝ) D.T),
      G.r x (G.t₀ + t) = D.normal.field t x.val) :
    PhysicalGrowth D Ω (growthProfile D G H) (growthConstant G) := by
  intro x hx w hw hw0 t s hst
  let ξ : {x : ℝ^3 // x ∈ Ω} := ⟨x, hx⟩
  let u : ℝ → ℝ^3 := fun r ↦ w (r-G.t₀)
  have hmap : MapsTo (fun r ↦ r-G.t₀) G.S (Icc (0 : ℝ) D.T) := by
    intro r hr
    rw [hinterval] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hu : ∀ r ∈ G.S, HasDerivWithinAt u
      (-(G.M ξ r) (u r)+(2*⟪G.r ξ r, (G.M ξ r) (u r)⟫_ℝ/‖G.r ξ r‖^2) • G.r ξ r) G.S r := by
    intro r hr
    let sr : Icc (0 : ℝ) D.T := ⟨r-G.t₀, hmap hr⟩
    have he : G.t₀+(sr : ℝ)=r := by dsimp only [sr]; ring
    have hM : G.M ξ r=D.M.field sr x := by rw [← he]; exact hstrain ξ sr
    have hm : G.r ξ r=D.normal.field sr x := by rw [← he]; exact hnormal ξ sr
    rw [hM, hm]
    have hd := (hw sr).scomp r ((hasDerivAt_id r).sub_const G.t₀).hasDerivWithinAt hmap
    simpa only [one_smul, Function.comp_def, id_eq, physicalRhs, u, sr] using hd
  have htan : ⟪G.r ξ G.t₀, u G.t₀⟫_ℝ=0 := by
    have hm := hnormal ξ ⟨0, le_rfl, D.T_pos.le⟩
    simp only [add_zero] at hm
    rw [hm]
    simpa only [u, sub_self] using hw0
  have hmem (r : Icc (0 : ℝ) D.T) : G.t₀+r ∈ Icc G.t₀ (G.time G.H) := by
    rw [hhorizon]
    exact ⟨by linarith [r.property.1], by linarith [r.property.2]⟩
  have hb := H.tangent_propagator ξ u hu htan (G.t₀+s) (G.t₀+t) (hmem s) (hmem t)
    (add_le_add le_rfl (show (s : ℝ) ≤ t from hst))
  rw [← growthProfile_eq_physical D G H t, ← growthProfile_eq_physical D G H s] at hb
  calc
    ‖w t‖ ≤ growthConstant G*(growthProfile D G H t/growthProfile D G H s)*‖w s‖ := by
      simpa only [growthConstant, u, add_sub_cancel_left] using hb
    _ = growthConstant G*growthProfile D G H t/growthProfile D G H s*‖w s‖ := by ring

end Euler.PacketGeometrySourceGrowth
