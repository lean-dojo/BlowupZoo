/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Geometry.Forward.LowBounds

/-!
# Amplitude bounds along the source growth profile

The primary amplitude `α` of (4.13) and the growth profile `g` are chosen together, because the
uniform source-frequency estimate needs both the propagator bound for `g` and the bound
`α g ≤ 8 exp 6 · δ hchild / s₀` of Claim 4 of Proposition 4.1. This bound holds in source time, the
amplitude is positive, and `halfBall_controlledGrowth` makes the combined choice on the half ball
`|x| ≤ 1/2`, both for an interior activation time (`Guards`) and for the first stage
(`ForwardGuards`, `t₀ = 0`, ray scale one).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.1: Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

namespace Euler.PacketGeometrySourceGrowth

open Set Euler.PacketMovingFrame Euler.TransversePacketProvider

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U) {Ω : Set ℝ^3} (G : PhysicalGeometryData {x : ℝ^3 // x ∈ Ω})
  {F F₁ Z Z₁ : ℝ → ℝ} (H : PhysicalGeometryConclusion G F F₁ Z Z₁)

/-- The amplitude bound `α g(t) ≤ 8 exp 6 · δ hchild / s₀` on the source interval `[0, T]`. -/
private theorem growthProfile_amplitude_bound (hhorizon : G.time G.H = G.t₀ + D.T)
    (t : Icc (0 : ℝ) D.T) :
    G.amplitude*growthProfile D G H t ≤ 8*Real.exp 6*G.δ*G.hchild/G.s₀ := by
  have ha : 0 < G.a := by linarith only [G.a_lower]
  have htime : D.T=(G.ε/G.a)*G.H := by
    change G.t₀+(G.ε/G.a)*G.H=G.t₀+D.T at hhorizon
    linarith only [hhorizon]
  have htop : (G.a/G.ε)*D.T=G.H := by
    rw [htime]
    field_simp [ha.ne', G.epsilon_pos.ne']
  have hcoef : 0 ≤ G.a/G.ε := (div_pos ha G.epsilon_pos).le
  apply H.amplitude_profile
  constructor
  · exact mul_nonneg hcoef t.property.1
  · exact (mul_le_mul_of_nonneg_left t.property.2 hcoef).trans_eq htop

end Euler.PacketGeometrySourceGrowth

namespace Euler.PacketGeometryLowBounds

open Euler.PacketMovingFrame

/-- The amplitude of a stage is positive when `δ` and `hchild` are, because `α A_tar = δ hchild`
and `A_tar > 0`. -/
private theorem amplitude_pos {ι : Type*} (G : PhysicalGeometryData ι)
    (hδ : 0 < G.δ) (hh : 0 < G.hchild) : 0 < G.amplitude := by
  obtain ⟨F, F₁, Z, Z₁, H⟩ := G.exists_geometry
  have hp : 0 < G.amplitude*G.targetSize := by
    rw [H.amplitude_normalization]
    exact mul_pos hδ hh
  exact pos_of_mul_pos_left hp H.target_positive.le

end Euler.PacketGeometryLowBounds

namespace Euler.PacketSourceGeometry.Guards

open Set Euler.PacketMovingFrame Euler.TransversePacketProvider Euler.PacketGeometrySourceGrowth
  Euler.PacketSourcePropagator

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T} {P : ParentFrame D τ}
  {H : HistoryData (D.initial τ hτ hτT.le)} (A : Guards hτ hτT P H)
  (hball : (1 / 2 : ℝ) ≤ A.radius)

/-- The primary amplitude of an interior stage is positive. -/
theorem primaryAmplitude_pos (hδ : 0 < A.δ) (hh : 0 < A.hchild) :
    0 < A.primaryAmplitude hball :=
  Euler.PacketGeometryLowBounds.amplitude_pos (A.lowGeometry hball) hδ hh

/-- Exponential smallness `α ≤ (4 Θ δ hchild / s₀) exp (-1/(4σ))` of the amplitude of an interior
stage. -/
theorem primaryAmplitude_exponential : A.primaryAmplitude hball ≤
    (4*P.horizon*A.δ*A.hchild/P.rayScale hτ hτT)*Real.exp (-(1/(4*P.sigma))) := by
  obtain ⟨F, F₁, Z, Z₁, J⟩ := (A.lowGeometry hball).exists_geometry
  exact J.amplitude_exponential

/-- On the half ball there is a positive growth profile `g` with `g(0) = 1`, the physical growth
bound with cost `P.growthCost`, and `α g ≤ 8 exp 6 · δ hchild / s₀`. -/
theorem halfBall_controlledGrowth :
    ∃ g : C(Icc (0 : ℝ) (D.T-τ), ℝ),
      (∀ t, 0 < g t) ∧ g ⟨0, le_rfl, (sub_pos.mpr hτT).le⟩=1 ∧
        PhysicalGrowth (D.tail τ hτ.le hτT) {x | ‖x‖ ≤ (1/2 : ℝ)} g
          P.growthCost ∧
        ∀ t, A.primaryAmplitude hball*g t ≤
          8*Real.exp 6*A.δ*A.hchild/P.rayScale hτ hτT := by
  obtain ⟨F, F₁, Z, Z₁, J, hpos, hzero, hgrowth⟩ :=
    A.exists_geometry_and_growth {x | ‖x‖ ≤ (1/2 : ℝ)} (by norm_num)
      (fun _ hx ↦ hx.trans hball)
  refine ⟨_, hpos, hzero, hgrowth, ?_⟩
  intro t
  exact growthProfile_amplitude_bound (D.tail τ hτ.le hτT) _ J
    (A.source_horizon {x | ‖x‖ ≤ (1/2 : ℝ)} (by norm_num) (fun _ hx ↦ hx.trans hball)) t

end Euler.PacketSourceGeometry.Guards

namespace Euler.PacketSourceGeometry.ForwardGuards

open Set Euler.PacketMovingFrame Euler.TransversePacketProvider Euler.PacketGeometrySourceGrowth
  Euler.PacketSourcePropagator

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {P : ParentFrame D 0} (A : ForwardGuards P)
  (hball : (1 / 2 : ℝ) ≤ A.radius)

/-- The primary amplitude of the first stage is positive. -/
theorem primaryAmplitude_pos (hδ : 0 < A.δ) (hh : 0 < A.hchild) :
    0 < A.primaryAmplitude hball :=
  Euler.PacketGeometryLowBounds.amplitude_pos (A.lowGeometry hball) hδ hh

/-- The combined growth and amplitude choice for the first stage, where `s₀ = 1` and the
amplitude bound reads `α g ≤ 8 exp 6 · δ hchild`. -/
theorem halfBall_controlledGrowth :
    ∃ g : C(Icc (0 : ℝ) D.T, ℝ),
      (∀ t, 0 < g t) ∧ g ⟨0, le_rfl, D.T_pos.le⟩=1 ∧
        PhysicalGrowth D {x | ‖x‖ ≤ (1/2 : ℝ)} g
          P.growthCost ∧
        ∀ t, A.primaryAmplitude hball*g t ≤ 8*Real.exp 6*A.δ*A.hchild := by
  obtain ⟨F, F₁, Z, Z₁, J, hpos, hzero, hgrowth⟩ :=
    A.exists_geometry_and_growth {x | ‖x‖ ≤ (1/2 : ℝ)} (by norm_num)
      (fun _ hx ↦ hx.trans hball)
  refine ⟨_, hpos, hzero, hgrowth, ?_⟩
  intro t
  have h := growthProfile_amplitude_bound D _ J
    (A.source_horizon {x | ‖x‖ ≤ (1/2 : ℝ)} (by norm_num) (fun _ hx ↦ hx.trans hball)) t
  change A.primaryAmplitude hball * _ ≤ 8*Real.exp 6*A.δ*A.hchild/(1 : ℝ) at h
  simpa only [div_one] using h

end Euler.PacketSourceGeometry.ForwardGuards
