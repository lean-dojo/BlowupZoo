/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Geometry.ControlledGrowth
public import Euler.Packets.Parent.Data.ForwardInput
public import Euler.Packets.Parent.PhysicalBudgets

/-!
# Budgets for the first packet from the amplification geometry

In the first normal stage (`j = J` in §5.4 of the paper, with activation time zero) the forward
budget comes from the amplification geometry, so the large parent shear does not force a short-time
condition of the form `CM T ≤ 1/2`. The growth profile is chosen from the controlled growth of the
half ball: it is positive, equal to one at time zero, and obeys the physical propagator bound with
constant `560 H¹⁰/ε`. The primary amplitude times this profile is at most `8 e⁶ δ h`.
`geometryForwardInputs` then assembles the `ForwardInputs` of the first packet from this budget and
the normal and mean budgets of the label data.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 17.1.
-/

public section

noncomputable section

namespace Euler.PacketSourceGeometry.ForwardGuards

open Set Euler.TransversePacketProvider Euler.PacketSourcePropagator

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {P : ParentFrame D 0} (G : ForwardGuards P) (hball : (1 / 2 : ℝ) ≤ G.radius)

/-- A growth profile for the half ball supplied by controlled growth of the forward guards. -/
@[expose]
def sourceGrowthProfile : C(Icc (0 : ℝ) D.T,ℝ) := (G.halfBall_controlledGrowth hball).choose

/-- The growth profile is positive. -/
theorem sourceGrowthProfile_pos (t : Icc (0 : ℝ) D.T) : 0 < G.sourceGrowthProfile hball t :=
  (G.halfBall_controlledGrowth hball).choose_spec.1 t

/-- The growth profile equals one at time zero. -/
theorem sourceGrowthProfile_initial : G.sourceGrowthProfile hball ⟨0,le_rfl,D.T_pos.le⟩=1 :=
  (G.halfBall_controlledGrowth hball).choose_spec.2.1

/-- The growth profile obeys the physical growth bound on the half ball with constant
`560 H¹⁰/ε`. -/
theorem sourceGrowthProfile_propagator :
    PhysicalGrowth D Euler.PacketParentPhysicalBudgets.halfBall (G.sourceGrowthProfile hball)
      P.growthCost :=
  (G.halfBall_controlledGrowth hball).choose_spec.2.2.1

/-- The primary amplitude times the growth profile is at most `8 e⁶ δ h` at every time. -/
theorem sourceGrowthProfile_amplitude (t : Icc (0 : ℝ) D.T) :
    G.primaryAmplitude hball*G.sourceGrowthProfile hball t ≤ 8*Real.exp 6*G.δ*G.hchild :=
  (G.halfBall_controlledGrowth hball).choose_spec.2.2.2 t

omit [CompleteSpace U] in
include G in
/-- The propagator constant `560 H¹⁰/ε` is positive. -/
theorem growth_constant_pos : 0 < P.growthCost := by
  exact div_pos
      (mul_pos (by norm_num) (pow_pos (zero_lt_one.trans_le G.horizon_lower) 10)) G.epsilon_pos

end Euler.PacketSourceGeometry.ForwardGuards

namespace Euler.ParentPacketFrames.LabelData

open Set Euler.TransversePacketProvider Euler.PacketSourceGeometry Euler.PacketParentLabelBounds

variable {A : Parent} (L : LabelData A) (H : LowBounds A)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)
  (P : ParentFrame (A.transverseData m hm J support hSupport) 0)
  (G : ForwardGuards P) (hball : (1 / 2 : ℝ) ≤ G.radius)
  (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω)
  (hsub : support ⊆ Ω) (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))

/-- The forward budget of the first packet, built from the label data and the geometric growth
profile. -/
@[expose] def geometryForwardRaw :
    Euler.TransversePacketForward.Budget (A.transverseData m hm J support hSupport) (Fin 4) 6 :=
  Euler.PacketParentPhysicalBudgets.forwardBudget (A.transverseData m hm J support hSupport) 6
    L.displacement L.velocity A.ell L.K P.growthCost
    A.ell_pos.le A.ell_le_one (zero_le_one.trans L.K_one) G.growth_constant_pos.le
    L.displacement_bound L.velocity_bound L.frame_match L.first_match A.frame_det
    (G.sourceGrowthProfile hball) (G.sourceGrowthProfile_pos hball)
        (G.sourceGrowthProfile_initial hball)
    Ω hΩ hΩo hsub hΩball (G.sourceGrowthProfile_propagator hball)

/-- The `ForwardInputs` of the first packet: the geometric forward budget with the normal and
mean budgets of the label data, enlarged to a common radius. -/
@[expose] def geometryForwardInputs (Ti : ℝ) (hT1 : A.T ≤ 1) (hTi : A.T⁻¹ ≤ Ti) :
    ForwardInputs (A.meanData H) (A.transverseData m hm J support hSupport) := by
  let V := L.geometryForwardRaw m hm J support hSupport P G hball Ω hΩ hΩo hsub hΩball
  let N := L.normalBudget m hm J support hSupport 6
  let M := L.meanBudget H 6 Ti hT1 hTi
  let Rn := Euler.PacketParentNormalBudget.radius (coefficientRadius L.K)
    (frameAmplitude L.K) (gradientAmplitude L.K)
  let Rm := Euler.PacketParentMeanBudget.radius 6 A.T Ti (coefficientRadius L.K)
    (frameAmplitude L.K) (gradientAmplitude L.K) H.L
  let Rc := max V.R (max Rn Rm)
  exact {
    linear := V.enlargeRadius Rc (le_max_left _ _)
    normal := N.enlargeRadius Rc ((le_max_left Rn Rm).trans (le_max_right _ _))
    mean := M.enlargeRadius Rc ((le_max_right Rn Rm).trans (le_max_right _ _)) }

end Euler.ParentPacketFrames.LabelData
