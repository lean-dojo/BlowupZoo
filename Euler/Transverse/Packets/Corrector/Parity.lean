/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Corrector.Operator
import Euler.Packets.Potential.Parity

/-!
# Parity of the corrector

If the inverse deformation is even in `y`, the corrector `C_A` is jointly odd in `(y, θ)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.PacketProfileRecursion
  Euler.PacketPiola Euler.PacketAngularPotential
open scoped ContDiff

/-- The derivative of an even smooth function is odd. -/
private theorem fderiv_of_even (f : LiftTangent → ℝ^3) (hf : ContDiff ℝ ∞ f)
    (he : ∀ z, f (-z) = f z) (z : LiftTangent) : fderiv ℝ f (-z) = -fderiv ℝ f z := by
  have hd := ((hf.differentiable (by simp) (-z)).hasFDerivAt).comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).neg)
  have heq : (fun y ↦ f (-y)) = f := funext he
  have h : fderiv ℝ f z = -fderiv ℝ f (-z) := by
    simpa only [Function.comp_def, heq, comp_neg, comp_id] using hd.fderiv
  simpa only [neg_neg] using congrArg Neg.neg h.symm

namespace Data

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)
  (P : ℝ) [Fact (0 < P)] (A : VectorField) (t : ℝ)

omit [Fact (0 < P)] in
/-- The raw vector potential is smooth. -/
private theorem rawPotential_smooth (hA : ContDiff ℝ ∞ (fun y : LiftTangent ↦ A (t,y))) :
    ContDiff ℝ ∞ (fun y : LiftTangent ↦ D.rawPotential P A (t,y)) := by
  have hn (x : ℝ^3) : D.normal.field (D.clamp t) x ≠ 0 := by
    intro hz
    have hl := D.normal_lower (D.clamp t) x
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hl
    exact (not_le_of_gt D.normalLower_pos) hl
  exact coveringPotential_contDiff P
    (fun x ↦ D.normal.field (D.clamp t) x) (fun y ↦ A (t,y))
    (D.normal.smooth (D.clamp t)) hn hA

variable (hInv : ∀ x, D.FInv.field (D.clamp t) (-x) = D.FInv.field (D.clamp t) x)
  (hA : ContDiff ℝ ∞ (fun y : LiftTangent ↦ A (t, y)))
  (hper : ∀ x, Function.Periodic (fun θ ↦ A (t, (x, θ))) P)
  (hmean : ∀ x, (∫ θ in (0 : ℝ)..P, A (t, (x, θ))) = 0)
  (hodd : ∀ x θ, A (t, (-x, -θ)) = -A (t, (x, θ)))

include hInv hA hper hmean hodd in
/-- The raw vector potential is even under the joint spatial and angular reflection. -/
private theorem rawPotential_even (x : ℝ^3) (θ : ℝ) :
    D.rawPotential P A (t,(-x,-θ)) = D.rawPotential P A (t,(x,θ)) := by
  have hn (y : ℝ^3) : D.normal.field (D.clamp t) (-y) = D.normal.field (D.clamp t) y := by
    change (D.FInv.field (D.clamp t) (-y)).adjoint D.m₀ =
      (D.FInv.field (D.clamp t) y).adjoint D.m₀
    rw [hInv y]
  exact potential_joint_even P (Fact.out : 0 < P).ne'
    (fun y ↦ D.normal.field (D.clamp t) y) (fun y θ ↦ A (t,(y,θ))) hn
    (fun y ↦ hA.continuous.comp (continuous_const.prodMk continuous_id)) hper hmean hodd x θ

include hInv hA hper hmean hodd in
/-- The curl corrector `C_A` is odd under the joint spatial and angular reflection. -/
theorem curlCorrector_odd (x : ℝ^3) (θ : ℝ) :
    D.curlCorrector P A (t,(-x,-θ)) = -D.curlCorrector P A (t,(x,θ)) := by
  have he (z : LiftTangent) : D.rawPotential P A (t,-z) = D.rawPotential P A (t,z) :=
    D.rawPotential_even P A t hInv hA hper hmean hodd z.1 z.2
  have hd := fderiv_of_even (fun z : LiftTangent ↦ D.rawPotential P A (t,z))
    (D.rawPotential_smooth P A t hA) he (x,θ)
  change Core.SpatialCurl.curlLinear
      ((fderiv ℝ (fun z : LiftTangent ↦ D.rawPotential P A (t,z)) (-(x,θ))).comp
        ((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).comp (D.FInv.field (D.clamp t) (-x)))) =
    -Core.SpatialCurl.curlLinear
      ((fderiv ℝ (fun z : LiftTangent ↦ D.rawPotential P A (t,z)) (x,θ)).comp
        ((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).comp (D.FInv.field (D.clamp t) x)))
  rw [hd, hInv, neg_comp, map_neg]

end Data

namespace Forcing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

/-- The corrector field is odd under the joint spatial and angular reflection. -/
theorem corrector_odd (t : Icc (0 : ℝ) D.T)
    (hInv : ∀ x, D.FInv.field t (-x) = D.FInv.field t x)
    (hA : ∀ x θ, G.vector I (t, (-x, -θ)) = -G.vector I (t, (x, θ))) (x : ℝ^3) (θ : ℝ) :
    G.corrector I (t,(-x,-θ)) = -G.corrector I (t,(x,θ)) := by
  rw [← G.curlCorrector_eq I t (-x) (-θ), ← G.curlCorrector_eq I t x θ]
  apply D.curlCorrector_odd P (G.vector I) t
  · simpa only [D.clamp_coe] using hInv
  · exact G.vector_spatial_smooth I t
  · exact G.vector_periodic I t
  · exact G.vector_mean_zero I t
  · exact hA

end Forcing
end Euler.TransversePacketProvider
