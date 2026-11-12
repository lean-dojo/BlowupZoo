/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Budgets.Initialized.UniformCosts
public import Euler.Construction.Stage.Geometry.InitialAmplitude
public import Euler.Construction.Stage.Bounds.InitialPolynomialBounds

/-!
# Initial bounds from the activation geometry

The joined packet built from a parent with label data `L`, low bounds `H` and activation geometry
`J` has its initial field bounded polynomially in one parameter size
`X = geometryParameterSize ... ξ`. `geometry_initial_primitives` shows `X` dominates `1`, the
horizon and the child scale, and that the radius primitives hold with envelope `sourceEnvelope X`.
`geometry_initial_amplitude` bounds the primary amplitude by `C X^d exp(-x/8)`, and
`geometry_initial_bounds` bounds every derivative sum of the high and mean parts of the initial
field. All inputs are source data: no bound on the initial field itself is assumed.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14 and 17.2.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.LabelData

open Set Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.PacketSourceGeometry
  Euler.ParentInitializedRadius Euler.PacketUniformSource Euler.PacketTerminalDatum
  Euler.PacketCylinderField EulerMeanHarmonic Euler.PhysicalL2Scaling Euler.PacketSourceFrequency

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {G : Parent} (L : LabelData G) (H : LowBounds G)
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < G.T)
  (P : ParentFrame (G.transverseData m hm R S hS) τ)
  (J : Guards hτ hτT P (G.historyOn H m hm R S hS τ hτ hτT))
  (hball : (1 / 2 : ℝ) ≤ J.radius)
  (Ti TiTotal : ℝ) (hτ1 : τ ≤ 1) (hTi : τ⁻¹ ≤ Ti)
  (hT1 : G.T ≤ 1) (hTiTotal : G.T⁻¹ ≤ TiTotal)
  (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω)
  (hsub : S ⊆ Ω) (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))

local notation "A" => L.geometryInputs H m hm R S hS τ hτ hτT P J hball Ti TiTotal
  hτ1 hTi hT1 hTiTotal Ω hΩ hΩo hsub hΩball
local notation "BC" => sourceCoefficientBudget (G.meanData H)
  (Solver.joined (P := period) τ hτ hτT (G.historyOn H m hm R S hS τ hτ hτT)) rfl
    (JoinedInputs.normal A)

/-- The parameter size dominates `1`, the horizon and the child scale, and the radius primitives
hold with envelope `sourceEnvelope X`. -/
theorem geometry_initial_primitives (ξ : U) (hδ : 0 < J.δ) :
    let X := L.geometryParameterSize H m hm R S hS τ hτ hτT P J Ti TiTotal ξ
    1 ≤ X ∧ P.horizon ≤ X ∧ J.hchild ≤ X ∧
      Euler.PacketRadiusPolynomial.RadiusPrimitives (A).mean (A).linear (A).normal BC J.δ ξ
        (sourceEnvelope X) := by
  let X := L.geometryParameterSize H m hm R S hS τ hτ hτT P J Ti TiTotal ξ
  have hL0 : 0 ≤ H.L := (mul_nonneg boundaryLocalizationC1_nonneg H.Bc_nonneg).trans H.L_lower
  obtain ⟨hx,hK,hI,hIT,hC,hB,hD,hN⟩ := parameterSize_bounds L.K Ti TiTotal
    P.growthCost H.L J.δ ‖ξ‖ (zero_le_one.trans L.K_one)
    ((inv_pos.mpr hτ).le.trans hTi) ((inv_pos.mpr G.T_pos).le.trans hTiTotal)
    J.growth_constant_pos.le hL0 hδ (norm_nonneg ξ)
  have hbase : parameterSize L.K Ti TiTotal P.growthCost H.L J.δ ‖ξ‖ ≤ X :=
    le_add_of_nonneg_right J.child_nonneg
  have hX : 1 ≤ X := hx.trans hbase
  have hhX : J.hchild ≤ X := le_add_of_nonneg_left (zero_le_one.trans hx)
  have hp := L.joined_radius_primitives H m hm R S hS τ hτ hτT Ti
    P.growthCost hτ1 hTi J.growth_constant_pos.le
    (J.sourceGrowthProfile hball) (J.sourceGrowthProfile_pos hball)
    (J.sourceGrowthProfile_initial hball) Ω hΩ hΩo hsub hΩball
    (J.sourceGrowthProfile_propagator hball) TiTotal hT1 hTiTotal J.δ ξ X
    (hK.trans hbase) (hI.trans hbase) (hIT.trans hbase) (hC.trans hbase)
    (hB.trans hbase) (hD.trans hbase) (hN.trans hbase)
  exact ⟨hX,J.horizon_le_growthCost.trans (hC.trans hbase),hhX,hp⟩

include hτ1 hTi hT1 hTiTotal hΩ hΩo hsub hΩball

/-- The primary amplitude is at most `constant * X^degree * exp(-x/8)`. -/
theorem geometry_initial_amplitude (ξ : U) (hδ : 0 < J.δ) (hδ1 : J.δ ≤ 1)
    (x : ℝ) (hσ : P.sigma * x ≤ 2) :
    let X := L.geometryParameterSize H m hm R S hS τ hτ hτT P J Ti TiTotal ξ
    J.primaryAmplitude hball ≤ Euler.PacketInitialAmplitude.constant*
      X^Euler.PacketInitialAmplitude.degree*Real.exp (-x/8) := by
  obtain ⟨hX,hH,hh,hp⟩ := L.geometry_initial_primitives H m hm R S hS τ hτ hτT P J hball
    Ti TiTotal hτ1 hTi hT1 hTiTotal Ω hΩ hΩo hsub hΩball ξ hδ
  exact J.primaryAmplitude_polynomial hball (A).linear _ x hX hH hh hδ1 hp.joined_frame hσ

/-- Derivative bounds of order `s` for the initialized high and mean fields: the high part is at
most `ℓ^{-s} k^s C X^p exp(-x/8)` and the mean part at most `ℓ^{-s} k^{-2} C X^p`. -/
theorem geometry_initial_bounds (ξ : U) (hs : tsupport Euler.SpatialCutoffs.innerCutoff ⊆ S)
    (hδ : 0 < J.δ) (hδ1 : J.δ ≤ 1) (hh : 0 < J.hchild)
    (x : ℝ) (hσ : P.sigma * x ≤ 2) (k : ℝ) (hk : 4 ≤ k)
    (hfrequency : frequencyConstant *
      (L.geometryParameterSize H m hm R S hS τ hτ hτT P J Ti TiTotal ξ) ^ frequencyPower ≤
        smallPower k)
    (s : ℕ) :
    let X := L.geometryParameterSize H m hm R S hS τ hτ hτT P J Ti TiTotal ξ
    derivativeSum s (initializedInitialHigh (G.meanData H) (G.transverseData m hm R S hS)
      τ hτ hτT (G.historyOn H m hm R S hS τ hτ hτT) J.δ hδ ξ hs
      (J.primaryAmplitude hball) (truncation k) k) ≤
      (G.ell⁻¹)^s*k^s*(Euler.PacketInitialAmplitude.constant*
        Euler.PacketInitialCost.sourceConstant s*
        X^(Euler.PacketInitialAmplitude.degree+Euler.PacketInitialCost.sourcePower s))*Real.exp
            (-x/8) ∧
    derivativeSum s (initializedInitialMean (G.meanData H) (G.transverseData m hm R S hS)
      τ hτ hτT (G.historyOn H m hm R S hS τ hτ hτT) J.δ hδ ξ hs
      (J.primaryAmplitude hball) (truncation k) k) ≤
      (G.ell⁻¹)^s/k^2*(Euler.PacketInitialCost.sourceConstant s*
        X^Euler.PacketInitialCost.sourcePower s) := by
  let X := L.geometryParameterSize H m hm R S hS τ hτ hτT P J Ti TiTotal ξ
  have hp := L.geometry_uniform_primitives H m hm R S hS τ hτ hτT P J hball
    Ti TiTotal hτ1 hTi hT1 hTiTotal Ω hΩ hΩo hsub hΩball ξ hδ hδ1
  have hx := L.geometry_initial_primitives H m hm R S hS τ hτ hτT P J hball
    Ti TiTotal hτ1 hTi hT1 hTiTotal Ω hΩ hΩo hsub hΩball ξ hδ
  have ha := L.geometry_initial_amplitude H m hm R S hS τ hτ hτT P J hball
    Ti TiTotal hτ1 hTi hT1 hTiTotal Ω hΩ hΩo hsub hΩball ξ hδ hδ1 x hσ
  have hb := derivativeSum_initializedInitial_le (G.meanData H) (G.transverseData m hm R S hS)
    rfl τ hτ hτT (G.historyOn H m hm R S hS τ hτ hτT) J.δ hδ hδ1 ξ hs
    (J.primaryAmplitude hball) (J.primaryAmplitude_pos hball hδ hh)
    (A).linear (A).normal (A).mean X hx.1 hp.1 hp.2.1 k hk hfrequency s
  have hell : 0 ≤ G.ell⁻¹ := (inv_pos.mpr G.ell_pos).le
  have hX0 : 0 ≤ X := zero_le_one.trans hx.1
  have hC0 := (Euler.PacketInitialCost.sourceConstant_pos s).le
  refine ⟨hb.1.trans ?_,hb.2⟩
  calc
    _ ≤ (G.ell⁻¹)^s*k^s*(Euler.PacketInitialAmplitude.constant*
        X^Euler.PacketInitialAmplitude.degree*Real.exp (-x/8))*
        (Euler.PacketInitialCost.sourceConstant s*X^Euler.PacketInitialCost.sourcePower s) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha (mul_nonneg (pow_nonneg hell s) (by positivity)))
        (by positivity)
    _ = _ := by rw [pow_add]; ring

end Euler.ParentPacketFrames.LabelData
