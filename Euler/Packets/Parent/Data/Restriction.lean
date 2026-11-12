/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Data.LabelData
import Euler.Analysis.Smooth.TimeField.Restriction

/-!
# Restricting a parent to a shorter lifetime

A parent on `[0,T]` restricts to any shorter lifetime `[0,S]` by composing its fields with the
initial inclusion. The restriction keeps the flow identities, and its first frame derivative,
strain, curvature and initial strain are those of the original at the included times. Its label data
and its low-order bounds restrict as well. The smallness condition only improves, since every term
grows with the lifetime. The induction of §5.4 (iv) in the paper uses these restrictions to
`[0, S_{j-1}]`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 17.1.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set ContinuousLinearMap Euler.TimeIntervalRestriction EulerMeanHarmonic

namespace Parent

variable (G : Parent) (S : ℝ) (hS : 0 < S) (hST : S ≤ G.T)

/-- The parent restricted to the lifetime `[0,S]`. -/
@[expose] def restrictTime : Parent where
  T := S
  T_pos := hS
  ell := G.ell
  ell_pos := G.ell_pos
  ell_le_one := G.ell_le_one
  displacement := G.displacement.compTime (initialInclusion G.T S hST)
  velocity := G.velocity.compTime (initialInclusion G.T S hST)
  acceleration := G.acceleration.compTime (initialInclusion G.T S hST)
  displacement_time := by
    exact SmoothTimeField.TimeDerivative.restrictInitial hS.le hST G.displacement_time
  velocity_time := by
    exact SmoothTimeField.TimeDerivative.restrictInitial hS.le hST G.velocity_time
  initial := G.initial
  determinant t x := G.determinant (initialInclusion G.T S hST t) x

/-- The restricted strain is the original at the included time. -/
theorem restrictTime_strain (t : Icc (0 : ℝ) S) (x : ℝ^3) :
    (G.restrictTime S hS hST).strain.field t x=G.strain.field (initialInclusion G.T S hST t) x := by
  rfl

/-- The restricted curvature is the original at the included time. -/
theorem restrictTime_curvature (t : Icc (0 : ℝ) S) (x : ℝ^3) :
    (G.restrictTime S hS hST).curvature.field t x=G.curvature.field
    (initialInclusion G.T S hST t) x := by rfl

/-- The restricted initial strain is the original initial strain. -/
theorem restrictTime_initialStrain (x : ℝ^3) :
    (G.restrictTime S hS hST).initialStrain.field x=G.initialStrain.field x := by rfl

end Parent

namespace LabelData

variable {G : Parent} (L : LabelData G) (S : ℝ) (hS : 0 < S) (hST : S ≤ G.T)

/-- The label data restricted to the lifetime `[0,S]`. -/
@[expose] def restrictTime : LabelData (G.restrictTime S hS hST) where
  K := L.K
  K_one := L.K_one
  displacement t := L.displacement (initialInclusion G.T S hST t)
  velocity t := L.velocity (initialInclusion G.T S hST t)
  acceleration t := L.acceleration (initialInclusion G.T S hST t)
  displacement_match t x := L.displacement_match (initialInclusion G.T S hST t) x
  velocity_match t x := L.velocity_match (initialInclusion G.T S hST t) x
  acceleration_match t x := L.acceleration_match (initialInclusion G.T S hST t) x
  displacement_bound t := L.displacement_bound (initialInclusion G.T S hST t)
  velocity_bound t := L.velocity_bound (initialInclusion G.T S hST t)
  acceleration_bound t := L.acceleration_bound (initialInclusion G.T S hST t)

end LabelData

namespace LowBounds

variable {G : Parent} (H : LowBounds G) (S : ℝ) (hS : 0 < S) (hST : S ≤ G.T)

/-- The low-order bounds restricted to the lifetime `[0,S]`. -/
@[expose] def restrictTime : LowBounds (G.restrictTime S hS hST) where
  Be := H.Be
  Bc := H.Bc
  L := H.L
  r := H.r
  K := H.K
  Be_nonneg := H.Be_nonneg
  Bc_nonneg := H.Bc_nonneg
  L_lower := H.L_lower
  r_nonneg := H.r_nonneg
  r_le_quarter := H.r_le_quarter
  K_nonneg := H.K_nonneg
  exterior_lower x hx v := by
    rw [G.restrictTime_initialStrain]
    exact H.exterior_lower x hx v
  core_lower x hx v := by
    rw [G.restrictTime_initialStrain]
    exact H.core_lower x hx v
  curvature_upper t x v := by
    erw [G.restrictTime_curvature]
    exact H.curvature_upper (initialInclusion G.T S hST t) x v
  small := by
    apply le_trans ?_ H.small
    change H.K*(S^2/2)+H.Be*S+boundaryLocalizationC2*H.Bc*H.r^3*S ≤ _
    have h1 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hS.le hST 2) (by norm_num : (0 : ℝ) ≤ 2))
          H.K_nonneg
    have h2 := mul_le_mul_of_nonneg_left hST H.Be_nonneg
    have h3 := mul_le_mul_of_nonneg_left hST
      (mul_nonneg (mul_nonneg boundaryLocalizationC2_nonneg H.Bc_nonneg) (pow_nonneg H.r_nonneg 3))
    exact add_le_add (add_le_add h1 h2) h3

end LowBounds
end Euler.ParentPacketFrames
