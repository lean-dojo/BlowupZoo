/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Data.ScaledBounds
public import Euler.Packets.Flow.ShortTime.PhysicalGrowth
public import Euler.Packets.Scales.Common.Radius

/-!
# Budgets for the first packet

`ForwardInputs` collects the three source budgets that the Packets library needs to build a
zero-history packet, the coefficient bounds of §3.2 (iii) of the paper: the forward transverse
budget, the normal budget and the mean budget, all at one common radius. They are inputs of the
construction. `forwardInputs` supplies them from the label data of a parent under the short-time
hypothesis `CM T ≤ 1/2`, where `CM` bounds the strain on the half ball; in that regime the growth
profile of the forward budget is the constant one, as for the first packet (`g = 1`) in §5.6 of the
paper. The three budgets are enlarged to the maximum of their radii.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2 and 5.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2, 13.1, 16.2 and 16.3.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set Euler.TransversePacketProvider Euler.PacketSourcePropagator Euler.PacketParentLabelBounds

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The source budgets assumed by a zero-history packet over mean data `M` and transverse data
`D`: the forward budget `linear`, a normal budget and a mean budget, the last two at the
radius of `linear`. -/
structure ForwardInputs (M : Euler.MeanPacketProvider.Data) (D : Data U) where
  /-- The forward radius budget: growth profile, radius, propagator and coefficient bounds. -/
  linear : Euler.TransversePacketForward.Budget D (Fin 4) 6
  /-- The budget of the inverse-deformation and strain jets, at the radius of `linear`. -/
  normal : Euler.TransversePacketJoin.NormalBudget D 6 linear.R
  /-- The budget of the mean source coefficients, at the radius of `linear`. -/
  mean : Euler.MeanPacketProvider.Budget M 6 linear.R

namespace LabelData

variable {G : Parent} (L : LabelData G) (H : LowBounds G)
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S) (CM : ℝ) (hCM : 0 ≤ CM)
  (hM : ∀ t x, ‖x‖ ≤ (1 / 2 : ℝ) → ‖G.strain.field t x‖ ≤ CM)
  (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω)
  (hsub : S ⊆ Ω) (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))
  (hshort : CM * G.T ≤ 1 / 2)

/-- The short-time forward budget of a parent with label data `L`, valid when the strain on the
half ball is bounded by `CM` and `CM T ≤ 1/2`. -/
@[expose]
def forwardRaw : Euler.TransversePacketForward.Budget (G.transverseData m hm R S hS) (Fin 4) 6 :=
  shortPhysicalForwardBudget (G.transverseData m hm R S hS) 6 L.scaledRadius
    (frameAmplitude L.K) (gradientAmplitude L.K) CM L.scaledRadius_nonneg
    (frameAmplitude_nonneg L.K) (gradientAmplitude_nonneg L.K) hCM
    G.frame_det L.frame_scaled_bound L.first_scaled_bound hM Ω hΩ hΩo hsub hΩball hshort

/-- The short-time `ForwardInputs` of a parent: forward, normal and mean budgets built from the
label data and enlarged to a common radius. -/
@[expose] def forwardInputs (Ti : ℝ) (hT1 : G.T ≤ 1) (hTi : G.T⁻¹ ≤ Ti) :
    ForwardInputs (G.meanData H) (G.transverseData m hm R S hS) := by
  let A := L.forwardRaw m hm R S hS CM hCM hM Ω hΩ hΩo hsub hΩball hshort
  let N := L.normalBudget m hm R S hS 6
  let M := L.meanBudget H 6 Ti hT1 hTi
  let Rn := Euler.PacketParentNormalBudget.radius (coefficientRadius L.K)
    (frameAmplitude L.K) (gradientAmplitude L.K)
  let Rm := Euler.PacketParentMeanBudget.radius 6 G.T Ti (coefficientRadius L.K)
    (frameAmplitude L.K) (gradientAmplitude L.K) H.L
  let Rc := max A.R (max Rn Rm)
  exact {
    linear := A.enlargeRadius Rc (le_max_left _ _)
    normal := N.enlargeRadius Rc ((le_max_left Rn Rm).trans (le_max_right _ _))
    mean := M.enlargeRadius Rc ((le_max_right Rn Rm).trans (le_max_right _ _)) }

end LabelData
end Euler.ParentPacketFrames
