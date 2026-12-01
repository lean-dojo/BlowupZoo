/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Data.SourceData
public import Euler.Construction.Stage.Geometry.Source.Data

/-!
# Reframing a parent frame

A `ParentFrame` over the transverse data of a parent records the older frame (the strain matrix `B`,
the ray `m`, the transverse vector `v`, their equations and bounds) together with the choice of
source normal and reference plane. `reframe` keeps every field and replaces only the normal `m'` and
the isometry `R'` onto its reference plane. The simp lemmas state that the frame, its scalar
parameters, the ray scale and the terminal bound are unchanged by reframing.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14 and 17.2.
-/

public section

noncomputable section

namespace Euler.PacketSourceGeometry.ParentFrame

open Set Euler.ParentPacketFrames Euler.TransverseFrameCoordinates

variable {A : Parent} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {m : ℝ^3} {hm : ‖m‖ = 1} {R : U ≃ₗᵢ[ℝ] referencePlane m}
  {S : Set ℝ^3} {hS : IsCompact S} {τ : ℝ}
  (P : ParentFrame (A.transverseData m hm R S hS) τ)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (m' : ℝ^3) (hm' : ‖m'‖ = 1) (R' : V ≃ₗᵢ[ℝ] referencePlane m')

/-- The same parent frame over the transverse data with source normal `m'` and reference isometry
`R'`. -/
@[expose] def reframe : ParentFrame (A.transverseData m' hm' R' S hS) τ where
  B := P.B
  B₁ := P.B₁
  m := P.m
  v := P.v
  c := P.c
  G := P.G
  error := P.error
  G_lower := P.G_lower
  error_nonneg := P.error_nonneg
  B_derivative := P.B_derivative
  ray_equation := P.ray_equation
  velocity_equation := P.velocity_equation
  ray_nonzero := P.ray_nonzero
  velocity_nonzero := P.velocity_nonzero
  tangent := P.tangent
  B_bound := P.B_bound
  B₁_bound := P.B₁_bound
  remainder_bound := P.remainder_bound

/-- Reframing keeps the older strain matrix `B`. -/
@[simp] theorem reframe_B : (P.reframe m' hm' R').B=P.B := by rfl
/-- Reframing keeps the time derivative `B₁` of the strain matrix. -/
@[simp] theorem reframe_B₁ : (P.reframe m' hm' R').B₁=P.B₁ := by rfl
/-- Reframing keeps the ray. -/
@[simp] theorem reframe_m : (P.reframe m' hm' R').m=P.m := by rfl
/-- Reframing keeps the transverse vector `v`. -/
@[simp] theorem reframe_v : (P.reframe m' hm' R').v=P.v := by rfl
/-- Reframing keeps the shear coefficient `c`. -/
@[simp] theorem reframe_c : (P.reframe m' hm' R').c=P.c := by rfl
/-- Reframing keeps the strain bound `G`. -/
@[simp] theorem reframe_G : (P.reframe m' hm' R').G=P.G := by rfl
/-- Reframing keeps the center remainder bound. -/
@[simp] theorem reframe_error : (P.reframe m' hm' R').error=P.error := by rfl
/-- Reframing keeps the normalized coupling `a`. -/
@[simp] theorem reframe_a : (P.reframe m' hm' R').a=P.a := by rfl
/-- Reframing keeps the tilt parameter `sigma`. -/
@[simp] theorem reframe_sigma : (P.reframe m' hm' R').sigma=P.sigma := by rfl
/-- Reframing keeps the shear. -/
@[simp] theorem reframe_shear : (P.reframe m' hm' R').shear=P.shear := by rfl
/-- Reframing keeps `epsilon = √(a / shear)`. -/
@[simp] theorem reframe_epsilon : (P.reframe m' hm' R').epsilon=P.epsilon := by rfl
/-- Reframing keeps the horizon. -/
@[simp] theorem reframe_horizon : (P.reframe m' hm' R').horizon=P.horizon := by rfl

/-- Reframing keeps the ray scale. -/
@[simp] theorem reframe_rayScale (hτ : 0 < τ) (hτT : τ < A.T) :
    (P.reframe m' hm' R').rayScale hτ hτT=P.rayScale hτ hτT := by rfl

/-- Reframing keeps the terminal bound. -/
@[simp] theorem reframe_terminalBound (CM CH : ℝ) :
    (P.reframe m' hm' R').terminalBound CM CH=P.terminalBound CM CH := by rfl

end Euler.PacketSourceGeometry.ParentFrame
