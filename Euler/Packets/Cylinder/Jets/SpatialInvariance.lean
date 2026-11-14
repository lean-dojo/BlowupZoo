/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Field.Support

/-!
# Angle-independent jets

Outside a closed set where a field vanishes, and wherever a field is angle independent, its jet
has constant value and spatial part in `θ` and zero angular part. These are the jet parts that
enter the packet nonlinearities.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5: the support of the oscillatory coefficients in `|y| ≤ 1/2`.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Filter ContinuousLinearMap Euler.PacketPointJets Euler.PacketProfileRecursion
open scoped Topology ContDiff

/-- A jet along a circle with constant value and spatial part and zero angular part. -/
structure AngleIndependentJet (J : ℝ → VectorJet) : Prop where
  /-- The value is constant in `θ`. -/
  value : ∀ θ, (J θ).1 = (J 0).1
  /-- The spatial part is constant in `θ`. -/
  spatial : ∀ θ v, (J θ).2 (spatialInjection v) = (J 0).2 (spatialInjection v)
  /-- The angular part vanishes. -/
  angular : ∀ θ, (J θ).2 angleDirection = 0

namespace AngleIndependentJet

/-- The zero jet is angle independent. -/
theorem zero : AngleIndependentJet (fun _ ↦ (0 : VectorJet)) where
  value _ := rfl
  spatial _ _ := rfl
  angular _ := rfl

/-- Sums of angle-independent jets are angle independent. -/
theorem add {J K : ℝ → VectorJet} (hJ : AngleIndependentJet J) (hK : AngleIndependentJet K) :
    AngleIndependentJet (fun θ ↦ J θ+K θ) where
  value θ := by
    change (J θ).1+(K θ).1 = (J 0).1+(K 0).1
    rw [hJ.value, hK.value]
  spatial θ v := by
    change (J θ).2 (spatialInjection v)+(K θ).2 (spatialInjection v) =
      (J 0).2 (spatialInjection v)+(K 0).2 (spatialInjection v)
    rw [hJ.spatial, hK.spatial]
  angular θ := by
    change (J θ).2 angleDirection+(K θ).2 angleDirection = 0
    rw [hJ.angular, hK.angular, add_zero]

end AngleIndependentJet

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

/-- The derivative of a field vanishes outside the closed set where the field vanishes. -/
theorem raw_fderiv_zero_outside (S : Set ℝ^3) (hS : IsClosed S)
    (h : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, raw (t, (x, θ)) = 0)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) (hx : x ∉ S) (θ : ℝ) :
    fderiv ℝ (fun y : ℝ^3 × ℝ ↦ raw (t, y)) (x, θ) = 0 := by
  have hn : {y : ℝ^3 × ℝ | y.1 ∉ S} ∈ 𝓝 (x, θ) :=
    (hS.isOpen_compl.preimage continuous_fst).mem_nhds hx
  have he : (fun y : ℝ^3 × ℝ ↦ raw (t, y)) =ᶠ[𝓝 (x, θ)] fun _ ↦ (0 : ℝ^3) := by
    filter_upwards [hn] with y hy
    exact h t y.1 hy y.2
  simpa only [fderiv_const_apply] using he.fderiv_eq (𝕜 := ℝ)

/-- Outside the support the sliced jet is angle independent. -/
theorem slicedJet_angleIndependent_of_support (s : Set ℝ) (S : Set ℝ^3) (hS : IsClosed S)
    (h : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, raw (t, (x, θ)) = 0)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) (hx : x ∉ S) :
    AngleIndependentJet (fun θ ↦ slicedJet s raw (t, (x, θ))) where
  value θ := by
    change raw (t, (x, θ)) = raw (t, (x, 0))
    rw [h t x hx θ, h t x hx 0]
  spatial θ v := by
    rw [slicedJet_space, slicedJet_space, raw_fderiv_zero_outside S hS h t x hx θ,
      raw_fderiv_zero_outside S hS h t x hx 0]
  angular θ := by
    rw [slicedJet_angle, raw_fderiv_zero_outside S hS h t x hx θ, zero_apply]

/-- The derivative of an angle-independent field is the derivative at angle zero. -/
private theorem Field.raw_fderiv_of_angleIndependent (G : Field P T raw)
    (h : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t, (x, θ)) = raw (t, (x, 0)))
    (t : Icc (0 : ℝ) T) (x : ℝ^3) (θ : ℝ) :
    fderiv ℝ (fun y : ℝ^3 × ℝ ↦ raw (t, y)) (x, θ) =
      (fderiv ℝ (fun y : ℝ^3 ↦ raw (t, (y, 0))) x).comp (ContinuousLinearMap.fst ℝ ℝ^3 ℝ) := by
  have hg : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ raw (t, (y, 0))) :=
    (G.raw_smooth t).comp (contDiff_id.prodMk contDiff_const)
  have hd := (hg.differentiable (by simp) x).hasFDerivAt.comp (x, θ)
    (ContinuousLinearMap.fst ℝ ℝ^3 ℝ).hasFDerivAt
  have he : (fun y : ℝ^3 × ℝ ↦ raw (t, y)) = fun y ↦ raw (t, (y.1, 0)) :=
    funext (fun y ↦ h t y.1 y.2)
  rw [he]
  exact hd.fderiv

/-- The sliced jet of an angle-independent field is angle independent. -/
theorem Field.slicedJet_angleIndependent (G : Field P T raw) (s : Set ℝ)
    (h : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t, (x, θ)) = raw (t, (x, 0)))
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    AngleIndependentJet (fun θ ↦ slicedJet s raw (t, (x, θ))) where
  value θ := h t x θ
  spatial θ v := by
    rw [slicedJet_space, slicedJet_space, G.raw_fderiv_of_angleIndependent h t x θ,
      G.raw_fderiv_of_angleIndependent h t x 0]
  angular θ := by
    rw [slicedJet_angle, G.raw_fderiv_of_angleIndependent h t x θ]
    change (fderiv ℝ (fun y : ℝ^3 ↦ raw (t, (y, 0))) x) 0 = 0
    exact map_zero _

end Euler.PacketCylinderField
