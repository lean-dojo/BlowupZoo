/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Data.Restriction
public import Euler.Packets.Parent.PhysicalBudgets
public import Euler.Packets.Scales.Common.Radius

/-!
# The joined-packet input of a parent

`JoinedInputs` bundles the three budgets the joined packet reads: the linear budget, the normal
budget and the mean budget, all at one common radius. For a parent with label data, the history
Jacobi law, the inverse coefficients and the coefficient matches are proved from the parent. The
physical tangent growth estimate `PhysicalGrowth` and the time guards `τ ≤ 1` and `τ⁻¹ ≤ Ti` are
hypotheses here, discharged by later stages. `joinedInputs` enlarges the three radii to their
maximum. This is the input of the inductive step of §5.7 of the paper, where the history interval
`[0,τ]` ends at the activation time.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14 and 17.2.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set ContinuousLinearMap Euler.PacketParentLabelBounds Euler.TimeIntervalRestriction
  Euler.TransversePacketProvider Euler.PacketSourcePropagator Euler.VolterraConvolution
  Euler.TransverseSourceCoefficientPath

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The linear, normal and mean budgets of a joined packet at one common radius. -/
structure JoinedInputs (M : Euler.MeanPacketProvider.Data) (D : Data U)
    (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T) where
  /-- The joined radius budget of the transverse source, with history interval `[0,τ]`. -/
  linear : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6
  /-- The budget of the inverse-deformation and strain jets, at the radius of `linear`. -/
  normal : Euler.TransversePacketJoin.NormalBudget D 6 linear.R
  /-- The budget of the mean source coefficients, at the radius of `linear`. -/
  mean : Euler.MeanPacketProvider.Budget M 6 linear.R

namespace Parent

variable (G : Parent) (H : LowBounds G)
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < G.T)

/-- The history data of the parent restricted to `[0,τ]`. -/
@[expose] def historyOn : HistoryData ((G.transverseData m hm R S hS).initial τ hτ hτT.le) :=
  (G.historyData m hm R S hS H).initial τ hτ hτT.le

end Parent

namespace LabelData

variable {G : Parent} (L : LabelData G) (H : LowBounds G)
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < G.T)
  (Ti Cp : ℝ) (hτ1 : τ ≤ 1) (hTi : τ⁻¹ ≤ Ti) (hCp : 0 ≤ Cp)
  (g : C(Icc (0 : ℝ) (G.T - τ), ℝ)) (hg : ∀ t, 0 < g t)
  (hg0 : g ⟨0, le_rfl, (sub_pos.mpr hτT).le⟩ = 1)
  (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω)
  (hsub : S ⊆ Ω) (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))
  (hphysical : PhysicalGrowth ((G.transverseData m hm R S hS).tail τ hτ.le hτT)
    Euler.PacketParentPhysicalBudgets.halfBall g Cp)

/-- The linear joined budget from the label bounds and the physical growth hypothesis. -/
@[expose] def joinedRaw : Euler.TransversePacketJoin.Budget (G.transverseData m hm R S hS) τ hτ hτT
    (Fin 4) 6 :=
  Euler.PacketParentPhysicalBudgets.joinedBudget (G.transverseData m hm R S hS) τ hτ hτT
    6 L.displacement L.velocity
    G.ell L.K Ti Cp G.ell_pos.le G.ell_le_one (zero_le_one.trans L.K_one) hτ1 hTi hCp
    L.displacement_bound L.velocity_bound
    L.frame_match L.first_match G.frame_det
    g hg hg0 Ω hΩ hΩo hsub hΩball hphysical

/-- The joined inputs of a parent, with all three budgets enlarged to a common radius. -/
@[expose] def joinedInputs (TiTotal : ℝ) (hT1 : G.T ≤ 1) (hTiTotal : G.T⁻¹ ≤ TiTotal) :
    JoinedInputs (G.meanData H) (G.transverseData m hm R S hS) τ hτ hτT := by
  let A :=
      L.joinedRaw m hm R S hS τ hτ hτT Ti Cp hτ1 hTi hCp g hg hg0 Ω hΩ hΩo hsub hΩball hphysical
  let N := L.normalBudget m hm R S hS 6
  let M := L.meanBudget H 6 TiTotal hT1 hTiTotal
  let Rn := Euler.PacketParentNormalBudget.radius (coefficientRadius L.K)
    (frameAmplitude L.K) (gradientAmplitude L.K)
  let Rm := Euler.PacketParentMeanBudget.radius 6 G.T TiTotal (coefficientRadius L.K)
    (frameAmplitude L.K) (gradientAmplitude L.K) H.L
  let Rc := max A.R (max Rn Rm)
  exact {
    linear := A.enlargeRadius Rc (le_max_left _ _)
    normal := N.enlargeRadius Rc ((le_max_left Rn Rm).trans (le_max_right _ _))
    mean := M.enlargeRadius Rc ((le_max_right Rn Rm).trans (le_max_right _ _)) }

end LabelData
end Euler.ParentPacketFrames
