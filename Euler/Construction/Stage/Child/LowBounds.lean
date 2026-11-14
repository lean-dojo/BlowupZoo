/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Child.FieldMatch
public import Euler.Construction.Stage.Geometry.LowBounds
public import Euler.Construction.Parent.Evolution.State
public import Euler.Packets.Physical.Bounds.LowBounds
public import Euler.Packets.Primary.Shear.PressureShear

/-!
# Low-order bounds for the child

The child must satisfy the low bounds (5.4) and the one-sided Hessian bound (5.5) on its whole
interval (§5.4 (iii)). On good times only the negative part of `f_δ'` can raise the upper pressure
bound, by (3.14). On the history and early times the exponentially small target ratio controls the
increment. No low bound of the child is assumed.

## Main definitions

* `Euler.ParentPacketFrames.Evolution.ShearErrors`: the errors of (3.13) and (3.14) on the
  normalized packet against a primary shear.
* `Euler.ParentPacketFrames.Evolution.SourceErrors`: the same errors for the joined primary.

## Main results

* `Euler.ParentPacketFrames.Evolution.exactPacket_whole_horizon_low_bounds_of_shear`: the
  gradient, Hessian and one-sided Hessian bounds of the child, from the shear errors and the
  primary size on good and on bad times.
* `Euler.ParentPacketFrames.Evolution.exactPacket_whole_horizon_low_bounds`: the same bounds for
  the joined primary, with the sum of the good and bad ratios.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 17.1.
-/

public section

noncomputable section

namespace Euler.PacketPhysicalLowBounds

open Set InnerProductSpace ContinuousLinearMap Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.PacketPrimaryFactorization

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (H : HistoryData (D.initial τ hτ hτT.le)) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (a slope : ℝ)

/-- The leading pressure term equals the pressure coefficient of the primary. -/
theorem pressureTerm_eq_coefficient (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    pressureTerm a slope (D.M.field t x) (D.normal.field t x)
      (canonicalVelocity τ hτ hτT H ξ hs t x) =
    (Euler.PacketPrimaryPressure.coefficient τ hτ hτT H ξ hs a t x*slope) •
      rankOne ℝ (D.normal.field t x) (D.normal.field t x) := by
  unfold pressureTerm Euler.PacketPrimaryPressure.coefficient
  congr 1
  ring

end Euler.PacketPhysicalLowBounds

namespace Euler.ParentPacketFrames.Evolution

open Set InnerProductSpace ContinuousLinearMap Euler.TransverseFrameCoordinates
  Euler.TransversePacketProvider Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.PacketCorrectionCoefficients Euler.PacketSourceGeometry Euler.PacketMovingFrame
  Euler.PacketGeometryLowBounds Euler.PacketPhysicalLowBounds Euler.PacketPrimaryFactorization
  Euler.PeriodicProfile Euler.SpatialCutoffs Euler.PacketTerminalDatum
open scoped ContDiff Gradient

variable {A : Parent} (E : Evolution A)

/-- The strain of the child at normalized labels. -/
theorem strain_at_normalized_inverse (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.strain.field t (E.inverse.normalized t (A.ell⁻¹ • x)) =
      fderiv ℝ (fun y ↦ E.velocity (t, y)) x := by
  rw [E.strain_eq]
  have hi : A.ell • E.inverse.normalized t (A.ell⁻¹ • x)=E.inverse.field t x := by
    simp only [ParticleInverse.normalized, Parent.packetInverse,
      projIcc_of_mem A.T_pos.le t.property, smul_smul, mul_inv_cancel₀ A.ell_pos.ne', one_smul]
  rw [hi, E.inverse.right_inverse]


/-- The pressure Hessian of the child is its force derivative. -/
theorem pressure_hessian_eq_force (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    fderiv ℝ (∇ (fun y ↦ E.pressure (t, y))) x=fderiv ℝ (E.force t) x := by
  rw [show ∇ (fun y ↦ E.pressure (t, y))=E.force t from funext (E.pressure_gradient t)]

/-- The parent low bounds give an upper bound on the quadratic form of the force. -/
theorem force_quadratic_upper_of_lowBounds (L : LowBounds A)
    (t : Icc (0 : ℝ) A.T) (x z : ℝ^3) :
    ⟪fderiv ℝ (E.force t) x z, z⟫_ℝ ≤ L.K*‖z‖^2 := by
  have hh := L.curvature_upper t (A.ell⁻¹ • E.inverse.field t x) z
  rw [E.curvature_eq] at hh
  simpa only [smul_smul, mul_inv_cancel₀ A.ell_pos.ne', one_smul, E.inverse.right_inverse] using hh

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)
  {κ : ℝ} {hκ : |κ| ≤ 1} {Z R : FieldTower period A.T}
  (B : Budget period A.T_pos
    (correctionData (A.transverseData m hm J support hSupport) period κ hκ Z R))
  (residual : ApproximationResidual period A.T_pos
    (correctionData (A.transverseData m hm J support hSupport) period κ hκ Z R))
  (k : ℝ) (hk : k * κ = 1)

include hk in
omit [CompleteSpace U] in
/-- The derivative of the exact packet splits into leading and error terms. -/
theorem exactPacket_derivative_split (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    fderiv ℝ
        (fun y ↦ A.exactPacketVelocity m hm J support hSupport B residual k E.inverse.field
          E.velocity (t, y)) x =
      fderiv ℝ (fun y ↦ E.velocity (t, y)) x+
        fderiv ℝ (A.normalizedPacketVelocity m hm J support hSupport B residual k E.inverse t)
            (A.ell⁻¹ • x) ∧
    fderiv ℝ
        (∇
          (fun y ↦ A.exactPacketPressure m hm J support hSupport B residual k E.inverse.field
            E.pressure (t, y))) x =
      fderiv ℝ (E.force t) x+
        fderiv ℝ
            (∇ (A.normalizedPacketPressure m hm J support hSupport B residual k E.inverse t))
            (A.ell⁻¹ • x) := by
  refine ⟨A.exactPacketVelocity_fderiv m hm J support hSupport B residual k E.inverse E.velocity t x
    ((E.velocity_smooth t).differentiable (by simp) x), ?_⟩
  have hp1 : DifferentiableAt ℝ (∇ (fun y ↦ E.pressure (t, y))) x := by
    rw [show ∇ (fun y ↦ E.pressure (t, y))=E.force t from funext (E.pressure_gradient t)]
    exact (E.force_smooth t).differentiable (by simp) x
  rw [A.exactPacketPressure_hessian m hm J support hSupport B residual k E.inverse hk E.pressure t x
    (E.pressure_differentiable t) hp1, E.pressure_hessian_eq_force]

/-- The errors of (3.13) and (3.14) on the normalized packet that defines the physical child,
against the primary shear of amplitude `a` and width `δ` along the velocity field `v`. -/
@[expose] def ShearErrors (a δ : ℝ) (v : ℝ → ℝ^3 → ℝ^3) (ev ep : ℝ) : Prop :=
  ∀ (t : Icc (0 : ℝ) A.T) (x : ℝ^3),
    ‖fderiv ℝ (A.normalizedPacketVelocity m hm J support hSupport B residual k E.inverse t) x-
      shearTerm a (deriv (profile δ) (k*⟪m, E.inverse.normalized t x⟫_ℝ))
        ((A.transverseData m hm J support hSupport).normal.field t (E.inverse.normalized t x))
        (v t (E.inverse.normalized t x))‖ ≤ ev ∧
    ‖fderiv ℝ
        (∇ (A.normalizedPacketPressure m hm J support hSupport B residual k E.inverse t)) x-
      pressureTerm a (deriv (profile δ) (k*⟪m, E.inverse.normalized t x⟫_ℝ))
        ((A.transverseData m hm J support hSupport).M.field t (E.inverse.normalized t x))
        ((A.transverseData m hm J support hSupport).normal.field t (E.inverse.normalized t x))
        (v t (E.inverse.normalized t x))‖ ≤ ep

include hk in
omit [CompleteSpace U] in
/-- The child low bounds from the shear errors. Where the scaled time `σ t` is at least `1` the
primary flux is nonnegative and the primary size is at most `δ h g`, elsewhere the size is at most
`δ h r`. The gradient, Hessian and one-sided Hessian of the child then exceed the parent bounds
`CM`, `CH` and `Kupper` by the shear terms and the errors. In the one-sided Hessian bound the
factor `δ` stays on the good ratio `g`. -/
theorem exactPacket_whole_horizon_low_bounds_of_shear (a δ h g r : ℝ) (v : ℝ → ℝ^3 → ℝ^3)
    (σ : ℝ → ℝ) (ha : 0 ≤ a) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h) (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hgood : ∀ t : Icc (0 : ℝ) A.T, 1 ≤ σ t → ∀ y,
      a*(‖(A.transverseData m hm J support hSupport).normal.field t y‖*‖v t y‖) ≤ δ*h*g)
    (hflux : ∀ t : Icc (0 : ℝ) A.T, 1 ≤ σ t → ∀ y,
      0 ≤ ⟪(A.transverseData m hm J support hSupport).normal.field t y,
        (A.transverseData m hm J support hSupport).M.field t y (v t y)⟫_ℝ)
    (hbad : ∀ t : Icc (0 : ℝ) A.T, σ t ≤ 1 → ∀ y,
      a*(‖(A.transverseData m hm J support hSupport).normal.field t y‖*‖v t y‖) ≤ δ*h*r)
    (ev ep CM CH Kupper : ℝ)
    (herr : E.ShearErrors m hm J support hSupport B residual k a δ v ev ep)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3)
    (hCM : ‖fderiv ℝ (fun y ↦ E.velocity (t, y)) x‖ ≤ CM)
    (hCH : ‖fderiv ℝ (E.force t) x‖ ≤ CH)
    (hupper : ∀ z, ⟪fderiv ℝ (E.force t) x z, z⟫_ℝ ≤ Kupper * ‖z‖ ^ 2) :
    ‖fderiv ℝ
        (fun y ↦ A.exactPacketVelocity m hm J support hSupport B residual k E.inverse.field
          E.velocity (t, y)) x‖ ≤
      CM+h*(g+r)+ev ∧
    ‖fderiv ℝ
        (∇
          (fun y ↦ A.exactPacketPressure m hm J support hSupport B residual k E.inverse.field
            E.pressure (t, y))) x‖ ≤
      CH+2*CM*h*(g+r)+ep ∧
    ∀ z,
        ⟪fderiv ℝ
            (∇
              (fun y ↦ A.exactPacketPressure m hm J support hSupport B residual k E.inverse.field
                E.pressure (t, y))) x z, z⟫_ℝ ≤
      (Kupper+2*CM*h*(δ*g+r)+ep)*‖z‖^2 := by
  let y := E.inverse.normalized t (A.ell⁻¹ • x)
  have hCM0 : 0 ≤ CM := (norm_nonneg _).trans hCM
  have hm' : (A.transverseData m hm J support hSupport).M.field t y=
      fderiv ℝ (fun y ↦ E.velocity (t, y)) x := E.strain_at_normalized_inverse t x
  have hM : ‖(A.transverseData m hm J support hSupport).M.field t y‖ ≤ CM := by cas
  obtain ⟨hsv, hsp⟩ := E.exactPacket_derivative_split m hm J support hSupport B residual k hk t x
  have hev : ‖fderiv ℝ (fun y ↦ E.velocity (t, y)) x+
      fderiv ℝ (A.normalizedPacketVelocity m hm J support hSupport B residual k E.inverse t)
        (A.ell⁻¹ • x)-fderiv ℝ (fun y ↦ E.velocity (t, y)) x-
      shearTerm a (deriv (profile δ) (k*⟪m, y⟫_ℝ))
        ((A.transverseData m hm J support hSupport).normal.field t y) (v t y)‖ ≤ ev := by
    rw [add_sub_cancel_left]
    exact (herr t (A.ell⁻¹ • x)).1
  have hep : ‖fderiv ℝ (E.force t) x+
      fderiv ℝ (∇ (A.normalizedPacketPressure m hm J support hSupport B residual k
        E.inverse t)) (A.ell⁻¹ • x)-fderiv ℝ (E.force t) x-
      pressureTerm a (deriv (profile δ) (k*⟪m, y⟫_ℝ))
        ((A.transverseData m hm J support hSupport).M.field t y)
        ((A.transverseData m hm J support hSupport).normal.field t y) (v t y)‖ ≤ ep := by
    rw [add_sub_cancel_left]
    exact (herr t (A.ell⁻¹ • x)).2
  rw [hsv, hsp]
  by_cases ht : 1 ≤ σ t
  · obtain ⟨hv, hp, hq⟩ := good_step_bounds _ _ _ _ _ _ _ a δ _ ev ep CM CM CH (h*g)
      ha hδ hδ1 (by simpa only [mul_assoc] using hgood t ht y) hM hCM hCH hev hep
      (hflux t ht y) Kupper hupper
    refine ⟨hv.trans ?_, hp.trans ?_, fun z ↦ (hq z).trans ?_⟩
    · nlinarith only [mul_nonneg hh hr]
    · nlinarith only [mul_nonneg (mul_nonneg hCM0 hh) hr]
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [mul_nonneg (mul_nonneg hCM0 hh) hr]
  · obtain ⟨hv, hp, hq⟩ := absolute_step_bounds _ _ _ _ _ _ _ a δ _ ev ep CM CM CH (h*r)
      ha hδ hδ1 (by simpa only [mul_assoc] using hbad t (le_of_not_ge ht) y) hM hCM hCH hev hep
      Kupper hupper
    refine ⟨hv.trans ?_, hp.trans ?_, fun z ↦ (hq z).trans ?_⟩
    · nlinarith only [mul_nonneg hh hg]
    · nlinarith only [mul_nonneg (mul_nonneg hCM0 hh) hg]
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hCM0 hh) hδ.le) hg]

variable {τ : ℝ} {hτ : 0 < τ} {hτT : τ < A.T}
  {F : ParentFrame (A.transverseData m hm J support hSupport) τ}
  {H : HistoryData ((A.transverseData m hm J support hSupport).initial τ hτ hτT.le)}
  (G : Guards hτ hτT F H) (hball : (1 / 2 : ℝ) ≤ G.radius)
  (hs : tsupport innerCutoff ⊆ support) (hδ : 0 < G.δ) (hδ1 : G.δ ≤ 1)

/-- The errors of (3.13) and (3.14), expressed on the normalized packet that defines the physical
child. They are the two errors supplied by the packet choice. -/
@[expose] def SourceErrors (ev ep : ℝ) : Prop :=
  E.ShearErrors m hm J support hSupport B residual k (G.primaryAmplitude hball) G.δ
    (canonicalVelocity τ hτ hτT H G.terminal hs) ev ep

include hk hδ hδ1 in
/-- On the whole horizon the child bounds hold with the sum `goodRatio + G.badRatio` of the two
ratios. In the one-sided Hessian bound the factor `δ` stays on the good ratio. -/
theorem exactPacket_whole_horizon_low_bounds
    (ev ep CM CH Kupper : ℝ)
    (herr : E.SourceErrors m hm J support hSupport B residual k G hball hs ev ep)
    (hCM : ∀ (t : Icc (0 : ℝ) A.T) x, ‖fderiv ℝ (fun y ↦ E.velocity (t, y)) x‖ ≤ CM)
    (hCH : ∀ (t : Icc (0 : ℝ) A.T) x, ‖fderiv ℝ (E.force t) x‖ ≤ CH)
    (hupper : ∀ (t : Icc (0 : ℝ) A.T) x z, ⟪fderiv ℝ (E.force t) x z, z⟫_ℝ ≤ Kupper * ‖z‖ ^ 2)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    ‖fderiv ℝ
        (fun y ↦ A.exactPacketVelocity m hm J support hSupport B residual k E.inverse.field
          E.velocity (t, y)) x‖ ≤
      CM+G.hchild*(goodRatio+G.badRatio)+ev ∧
    ‖fderiv ℝ
        (∇
          (fun y ↦ A.exactPacketPressure m hm J support hSupport B residual k E.inverse.field
            E.pressure (t, y))) x‖ ≤
      CH+2*CM*G.hchild*(goodRatio+G.badRatio)+ep ∧
    ∀ z,
        ⟪fderiv ℝ
            (∇
              (fun y ↦ A.exactPacketPressure m hm J support hSupport B residual k E.inverse.field
                E.pressure (t, y))) x z, z⟫_ℝ ≤
      (Kupper+2*CM*G.hchild*(G.δ*goodRatio+G.badRatio)+ep)*‖z‖^2 :=
  E.exactPacket_whole_horizon_low_bounds_of_shear m hm J support hSupport B residual k hk
    (G.primaryAmplitude hball) G.δ G.hchild goodRatio G.badRatio _ (scaledTime τ F.a F.epsilon)
    (G.primaryAmplitude_nonneg hball) hδ hδ1 G.child_nonneg goodRatio_pos.le G.badRatio_nonneg
    (fun t ht y ↦ G.good_primary_size hball t ht y hs)
    (fun t ht y ↦ G.good_primary_flux hball t ht y hs)
    (fun t ht y ↦ G.bad_primary_size hball t ht y hs) ev ep CM CH Kupper herr t x (hCM t x)
    (hCH t x) (hupper t x)

end Euler.ParentPacketFrames.Evolution
