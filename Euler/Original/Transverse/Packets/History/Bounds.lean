/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Packets.IntervalForcing
public import Euler.Original.Analysis.Cylinder.Dirichlet.Bounds.PhysicalBounds
import Euler.Analysis.Parameters.Sobolev.Summation.CostMonotone

/-!
# Bounds for the history and its terminal trace

The inputs are the source coefficient jets and the fixed-Sobolev word bounds of the forcing. The
output bounds the history path and its terminal coordinate `ξ_t(t0)` at the same radius.

## Main results

* `Data.frame_spatial_bound`, `Data.frameDerivative_spatial_bound`: spatial derivative bounds
  for the frame and its time derivative.
* `Euler.LpCylinderTranslation.trace_block_le`: a block bound on a path bounds each time slice.
* `HistoryData.source_coordinate_bound`, `HistoryData.source_terminal_bound`: block bounds for
  the coordinate path and its terminal trace.
* `HistoryData.source_velocity_bound`, `HistoryData.source_derivative_bound`: block bounds for
  the history velocity and its time derivative.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider.Data

open Set ContinuousLinearMap Euler.TransverseBoundedFrame Euler.Gevrey
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

/-- Spatial derivative bounds for the frame from those of the deformation. -/
theorem frame_spatial_bound (n : ℕ) (C : ℝ)
    (hb : ∀ t x, ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (D.frame.field t : ℝ^3 → U →L[ℝ] ℝ^3) x‖ ≤ C :=
  coefficient_derivative_bound D.m₀ D.R D.F n C hb t x

/-- Spatial derivative bounds for the frame derivative from those of the deformation derivative. -/
theorem frameDerivative_spatial_bound (n : ℕ) (C : ℝ)
    (hb : ∀ t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (D.frameDerivative.field t : ℝ^3 → U →L[ℝ] ℝ^3) x‖ ≤ C :=
  coefficient_derivative_bound D.m₀ D.R D.F₁ n C hb t x

end Euler.TransversePacketProvider.Data

namespace Euler.LpCylinderTranslation

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.ParameterWordGevrey
open scoped ContDiff

/-- A block bound on a continuous path gives the same bound at any time. -/
theorem trace_block_le (P : ℝ) [Fact (0 < P)]
    {K V ι : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (directions : ι → LiftTangent) (q : ℕ) (p : C(K, CylinderL2 P V))
    (hp : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a p)) (t : K) (n : ℕ) (a : LiftTangent) :
    block directions q (fun b ↦ translate P b (p t)) n a ≤
      block directions q (fun b ↦ pathTranslate P b p) n a := by
  let L : C(K,CylinderL2 P V) →L[ℝ] CylinderL2 P V := ContinuousMap.evalCLM ℝ t
  have hL : ‖L‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro f
    change ‖f t‖ ≤ 1*‖f‖
    simpa only [one_mul] using f.norm_coe_le_norm t
  exact block_comp_clm_le_of_norm_le_one directions q L hL _ hp n a

end Euler.LpCylinderTranslation

namespace Euler.TransversePacketProvider.HistoryData

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.PacketProfileRecursion Euler.Gevrey Euler.ParameterWordGevrey Euler.TransverseFixedSobolev
  Euler.FixedEvolutionSobolev Euler.TimeLpGramSobolev
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (B : HistoryData D) {raw : VectorField} (G : Forcing P D raw)
  {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (Rc C₀ C₁ CH Cf R : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀)
  (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH) (hCf : 0 ≤ Cf)
  (hbF : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤
        C₀ * majorant Rc 0 n)
  (hbF₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤
        C₁ * majorant Rc 0 n)
  (hbH : ∀ n t x, ‖iteratedFDeriv ℝ n (B.H.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤
        CH * majorant Rc 0 n)
  (hRweak : 2 * blockCost ι q D.T Rc C₀ C₁ CH D.frameLower Cf *
        (sobolevCoefficientRadius ι Rc + 1) ≤ R)
  (hRstrong : 2 * gramBlockCost ι q D.frameLower Rc C₀
    (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf 1) * (sobolevCoefficientRadius ι Rc + 1) ≤ R)
  (hT1 : D.T ≤ 1) (d : ℕ)
  (hforce : ∀ n, block directions q (fun a ↦ pathTranslate P a (forcingPath G)) n 0 ≤
        Cf * majorant R d n)

include hdir hRc hC₀ hC₁ hCH hCf hbF hbF₁ hbH hRweak hRstrong hT1 hforce

/-- Block bound for the continuous coordinate path `ξ_t` of the zero-endpoint solve. -/
private theorem source_coordinate_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a (B.coordinatePath G)) n 0 ≤
      traceCost D.T*majorant R (d+2) n := by
  exact B.coefficients.continuousVelocity_block_bound P directions hdir q
    D.frame.translation_contDiff D.frameDerivative.translation_contDiff B.H.translation_contDiff
    Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
    (fun j a ↦ D.frame.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hC₀ (majorant_nonneg Rc hRc 0 j)) (D.frame_spatial_bound j _ (hbF j)) a)
    (fun j a ↦ D.frameDerivative.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hC₁ (majorant_nonneg Rc hRc 0 j))
          (D.frameDerivative_spatial_bound j _ (hbF₁ j)) a)
    (fun j a ↦ B.H.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hCH (majorant_nonneg Rc hRc 0 j)) (hbH j) a)
    hRweak hRstrong hT1 (forcingPath G) G.path_orbit d hforce n 0

/-- The terminal trace used by the forward solve has the same block bound. -/
theorem source_terminal_bound (n : ℕ) :
    block directions q (fun a ↦ translate P a ((B.terminalInitial G).value : CylinderL2 P U)) n 0 ≤
      traceCost D.T*majorant R (d+2) n :=
  (trace_block_le P directions q (B.coordinatePath G) (B.coordinatePath_orbit G)
    ⟨D.T,D.T_pos.le,le_rfl⟩ n 0).trans
      (B.source_coordinate_bound G directions hdir q Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
        hbF hbF₁ hbH hRweak hRstrong hT1 d hforce n)

/-- Block bound for the history velocity, with the reference-plane factor absorbed into the
constant. -/
theorem source_velocity_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a (B.velocityPath G)) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C₀*traceCost D.T)*majorant R (d+2) n := by
  exact B.coefficients.physicalVelocity_block_bound P directions hdir q
    D.frame.translation_contDiff D.frameDerivative.translation_contDiff B.H.translation_contDiff
    Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
    (fun j a ↦ D.frame.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hC₀ (majorant_nonneg Rc hRc 0 j)) (D.frame_spatial_bound j _ (hbF j)) a)
    (fun j a ↦ D.frameDerivative.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hC₁ (majorant_nonneg Rc hRc 0 j))
          (D.frameDerivative_spatial_bound j _ (hbF₁ j)) a)
    (fun j a ↦ B.H.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hCH (majorant_nonneg Rc hRc 0 j)) (hbH j) a)
    hRweak hRstrong hT1 (forcingPath G) G.path_orbit d hforce n

omit hRstrong in
/-- Block bound for the time derivative of the history velocity, at the same spatial radius. -/
theorem source_derivative_bound
    (hRuniform : 2 * gramBlockCost ι q D.frameLower Rc C₀
      (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf (traceCost D.T)) *
        (sobolevCoefficientRadius ι Rc + 1) ≤ R)
    (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a (B.derivativePath G)) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C₁*traceCost D.T+
        3*sobolevCoefficientAmplitude ι q Rc C₀)*majorant R (d+3) n := by
  -- The strong radius condition follows from the uniform one, since `traceCost T ≥ 1` for
  -- `0 < T ≤ 1` and the costs are monotone.
  have hT0 := D.T_pos
  have hs0 : 0 < Real.sqrt D.T := Real.sqrt_pos.2 hT0
  have hsq : Real.sqrt D.T ≤ 1 := (Real.sqrt_le_sqrt hT1).trans_eq Real.sqrt_one
  have htr : 1 ≤ traceCost D.T := by
    have h1 : 1 ≤ D.T⁻¹ * Real.sqrt D.T := by
      rw [inv_mul_eq_div, le_div_iff₀ hT0, one_mul]
      calc D.T = Real.sqrt D.T * Real.sqrt D.T := (Real.mul_self_sqrt hT0.le).symm
        _ ≤ 1 * Real.sqrt D.T := mul_le_mul_of_nonneg_right hsq hs0.le
        _ = Real.sqrt D.T := one_mul _
    unfold traceCost
    linarith
  have hacc : accelerationBlockAmplitude ι q Rc C₀ C₁ Cf 1 ≤
      accelerationBlockAmplitude ι q Rc C₀ C₁ Cf (traceCost D.T) := by
    have ha := sobolevCoefficientAmplitude_nonneg (ι := ι) q Rc C₀ hRc hC₀
    have hb := sobolevCoefficientAmplitude_nonneg (ι := ι) q Rc C₁ hRc hC₁
    unfold accelerationBlockAmplitude
    gcongr
  have hrad := sobolevCoefficientRadius_nonneg (ι := ι) Rc hRc
  have hRstrong : 2 * gramBlockCost ι q D.frameLower Rc C₀
      (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf 1) * (sobolevCoefficientRadius ι Rc + 1) ≤ R := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      (by linarith)) hRuniform
    exact inverseBlockCost_mono q (inv_nonneg.2 D.frameLower_pos.le) hRc (by positivity)
      (accelerationBlockAmplitude_nonneg q Rc C₀ C₁ Cf 1 hRc hC₀ hC₁ hCf zero_le_one) le_rfl
      le_rfl hacc
  exact B.coefficients.physicalDerivative_block_bound P directions hdir q
    D.frame.translation_contDiff D.frameDerivative.translation_contDiff B.H.translation_contDiff
    Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
    (fun j a ↦ D.frame.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hC₀ (majorant_nonneg Rc hRc 0 j)) (D.frame_spatial_bound j _ (hbF j)) a)
    (fun j a ↦ D.frameDerivative.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hC₁ (majorant_nonneg Rc hRc 0 j))
          (D.frameDerivative_spatial_bound j _ (hbF₁ j)) a)
    (fun j a ↦ B.H.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hCH (majorant_nonneg Rc hRc 0 j)) (hbH j) a)
    hRweak hRstrong hT1 hRuniform (forcingPath G) G.path_orbit d hforce n

end Euler.TransversePacketProvider.HistoryData
