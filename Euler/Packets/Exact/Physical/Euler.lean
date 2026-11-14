/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Exact.SourceEquation
public import Euler.Analysis.Cylinder.Lifted.Exact.GraphPressure
public import Euler.Packets.Parent.FlowDifferentiation
import Euler.Packets.Flow.VolumeDivergence

/-!
# The exact packet solves Euler

The exact lifted packet gives the momentum equation after the parent-flow change of
coordinates. The scalar pressure is the normalized radial potential of the constructed pressure
tower. Since the parent flow has unit Jacobian determinant, the new velocity stays divergence
free, and the parent velocity plus the packet satisfies both classical Euler equations in
physical coordinates. This is the last assertion of Lemma 3.3 (§3.6), that the velocity and
pressure (3.47)–(3.48) solve Euler's equations, for a parent rescaled by `ℓ`:
`Euler/Construction/` applies it to `ℓ⁻¹ u(t, ℓ y)` and `ℓ⁻² p(t, ℓ y)`.

## Main results

* `Euler.PacketPhysicalTransform.exact_source_momentum`: the parent solution plus the exact packet
  solves the momentum equation at interior times.
* `Euler.PacketPhysicalTransform.exact_source_divergence`: the exact physical velocity is divergence
  free.
* `Euler.PacketPhysicalTransform.exact_source_euler`: the parent solution plus the exact packet
  solves both Euler equations.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6: Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

section

noncomputable section

namespace Euler.PacketPhysicalTransform

open Set Filter InnerProductSpace ContinuousLinearMap EulerSmoothLimit Euler.LiftedGradientSpace
  Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.PacketCorrectionCoefficients Euler.Lagrangian
open scoped Topology ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) {P : ℝ} [Fact (0 < P)]
  {κ : ℝ} {hκ : |κ| ≤ 1} {Z R : FieldTower P D.T}
  {B : Budget P D.T_pos (correctionData D P κ hκ Z R)}
  (S : ExactLiftedPacket P D.T_pos (correctionData D P κ hκ Z R) B)

/-- If the parent `(u, p)` solves the momentum equation at `(t, X x)`, so does `u` plus the exact
physical velocity with pressure `p` plus the exact physical pressure. The derivatives and the
pressure of the perturbation come from the exact lifted solution; only the parent flow `X` and its
inverse `Y` enter as geometric data. -/
theorem exact_source_momentum
    (k : ℝ) (hk : k * κ = 1)
    (F : ℝ × ℝ^3 → ℝ^3 →L[ℝ] ℝ^3)
    (u : ℝ × ℝ^3 → ℝ^3) (p : ℝ × ℝ^3 → ℝ) (X Y : ℝ × ℝ^3 → ℝ^3)
    (hmatch : ∀ s : Icc (0 : ℝ) D.T, ∀ y, F (s, y) = D.F.field s y)
    (t : ℝ) (ht : t ∈ Ioo 0 D.T) (x : ℝ^3)
    (hleft : ∀ s y, Y (s, X (s, y)) = y)
    (hY : DifferentiableAt ℝ (inverseCoordinates Y) (t, X (t, x)))
    (hX : ContDiffAt ℝ 2 X (t, x))
    (hframe : F =ᶠ[𝓝 (t, x)] fun r ↦ (fderiv ℝ X r).comp (inr ℝ ℝ ℝ^3))
    (hflow : (fun r ↦ fderiv ℝ X r (1, 0)) =ᶠ[𝓝 (t, x)] fun r ↦ u (r.1, X r))
    (hu : DifferentiableAt ℝ u (t, X (t, x)))
    (hp : DifferentiableAt ℝ (fun y ↦ p (t, y)) (X (t, x)))
    (hparent : momentumResidual u p (t, X (t, x)) = 0) :
    momentumResidual (fun q ↦ u q+physicalVelocity κ k D.m₀ F S.rawVelocity Y q)
      (fun q ↦ p q+physicalPressure (S.rawGraphPotential k) Y q) (t, X (t, x)) = 0 := by
  have hDF : DifferentiableAt ℝ (fun r ↦ (fderiv ℝ X r).comp (inr ℝ ℝ ℝ^3)) (t, x) :=
    ((hX.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_comp
      (differentiableAt_const (inr ℝ ℝ ℝ^3))
  have hF : HasFDerivAt F (fderiv ℝ F (t, x)) (t, x) :=
    (hDF.congr_of_eventuallyEq hframe).hasFDerivAt
  have hz : HasFDerivAt S.rawVelocity
      (fderiv ℝ S.rawVelocity (spaceTimeGraph k D.m₀ (t, x)))
      (spaceTimeGraph k D.m₀ (t, x)) :=
    (S.rawVelocity_hasFDerivAt t ht (x, k*⟪D.m₀, x⟫_ℝ)).differentiableAt.hasFDerivAt
  have hA : F (t, x) = (D.deformationEquiv ⟨t, ht.1.le, ht.2.le⟩ x).toContinuousLinearMap :=
    hmatch ⟨t, ht.1.le, ht.2.le⟩ x
  exact physical_euler_momentum_of_flow κ k hk D.m₀ F S.rawVelocity u p
    (S.rawGraphPotential k) X Y t x (D.deformationEquiv ⟨t, ht.1.le, ht.2.le⟩ x)
    (fderiv ℝ F (t, x)) (fderiv ℝ S.rawVelocity (spaceTimeGraph k D.m₀ (t, x)))
    (fderiv ℝ u (t, X (t, x))) (S.rawPressure (spaceTimeGraph k D.m₀ (t, x)))
    hleft hY hX hframe hflow hF hz hA hu.hasFDerivAt hp
    ((S.rawGraphPotential_smooth k hk t).differentiable (by simp) x)
    (S.rawGraphPotential_gradient k hk t x) hparent
    (S.source_equation_of_frame D F hmatch t ht (x, k*⟪D.m₀, x⟫_ℝ) _ hF)

end Euler.PacketPhysicalTransform

end

end

section

/-! The exact packet remains incompressible after the
unit-Jacobian parent-flow coordinate change. -/

noncomputable section

namespace Euler.PacketPhysicalTransform

open Set Filter InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  Euler.LiftedGradientSpace Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.PacketCorrectionCoefficients Euler.PacketVolumeDivergence Euler.GraphPressurePotential
  Euler.CylinderSmoothOrbit Euler.GraphPullback
open scoped Topology ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) {P : ℝ} [Fact (0 < P)]
  {κ : ℝ} {hκ : |κ| ≤ 1} {Z R : FieldTower P D.T}
  {B : Budget P D.T_pos (correctionData D P κ hκ Z R)}
  (S : ExactLiftedPacket P D.T_pos (correctionData D P κ hκ Z R) B)

/-- The exact physical velocity is divergence free at `X x`, provided the
parent flow `X` has unit Jacobian determinant and `Y` inverts it. -/
private theorem exact_source_divergence
    (k : ℝ) (hk : k * κ = 1)
    (F : ℝ × ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) (X Y : ℝ × ℝ^3 → ℝ^3)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3)
    (hmatch : ∀ y, F (t, y) = D.F.field t y)
    (hX : ContDiffAt ℝ 2 (fun y ↦ X (t, y)) x)
    (hspace : ∀ y, fderiv ℝ (fun a ↦ X (t, a)) y = F (t, y))
    (hdet : ∀ y, (Euler.PacketPiola.operatorMatrix (F (t, y))).det = 1)
    (hleft : ∀ y, Y (t, X (t, y)) = y)
    (hY : DifferentiableAt ℝ (fun y ↦ Y (t, y)) (X (t, x))) :
    divergence (fun y ↦ physicalVelocity κ k D.m₀ F S.rawVelocity Y (t, y)) (X (t, x)) = 0 := by
  let g : ℝ^3 → ℝ^3 := fun y ↦ S.velocity.pointField t (cylinderGraph P k D.m₀ y)
  have hg : ContDiff ℝ ∞ g := by
    have h :=
        (coverField_contDiff P (S.velocity.pointField t) (S.velocity.pointField_smooth t)).comp
      (graphMap k D.m₀).contDiff
    simpa only [g, Function.comp_def, graphMap_apply, cylinderGraph] using h
  have hdg : divergence g x = 0 := by
    rw [divergence_eq_coordinate_sum]
    exact S.graphVelocity_divergence k hk t x
  have hv : DifferentiableAt ℝ (fun y ↦ κ • g y) x :=
    (hg.differentiable (by simp) x).const_smul κ
  have hvzero : divergence (fun y ↦ κ • g y) x = 0 := by
    rw [divergence_eq_trace, ← coordinateTrace_eq_linearTrace]
    change coordinateTrace (fderiv ℝ (κ • g) x) = 0
    rw [
      ((hg.differentiable (by simp) x).hasFDerivAt.const_smul κ).fderiv,
      map_smul, coordinateTrace_eq_linearTrace]
    change κ • divergence g x = 0
    rw [hdg, smul_zero]
  have he : (fun y ↦ physicalVelocity κ k D.m₀ F S.rawVelocity Y (t, y)) =
      (fun y ↦ fderiv ℝ (fun a ↦ X (t, a)) (Y (t, y)) (κ • g (Y (t, y)))) := by
    funext y
    simp only [physicalVelocity, inverseCoordinates, graphVelocity, spaceTimeGraph_apply,
      ExactLiftedPacket.rawVelocity, FieldTower.rawField, projIcc_of_mem D.T_pos.le t.property,
      g, cylinderGraph, coveringMap, hspace, map_smul]
  rw [he]
  have hdet' : (fun y ↦ (Euler.PacketPiola.operatorMatrix
      (fderiv ℝ (fun a ↦ X (t, a)) y)).det) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    Filter.Eventually.of_forall (fun y ↦ by
      change (Euler.PacketPiola.operatorMatrix (fderiv ℝ (fun a ↦ X (t, a)) y)).det = 1
      rw [hspace, hdet])
  exact (divergence_pushforward (fun y ↦ X (t, y)) (fun y ↦ Y (t, y))
    (fun y ↦ κ • g y) x (D.deformationEquiv t x) hX
    ((hspace x).trans (hmatch x)) hdet' hleft hY hv).trans hvzero

end Euler.PacketPhysicalTransform

end

end

section

/-! The parent velocity plus the constructed exact packet satisfies
both classical Euler equations in physical coordinates. -/

noncomputable section

namespace Euler.PacketPhysicalTransform

open Set Filter InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  Euler.LiftedGradientSpace Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.PacketCorrectionCoefficients Euler.Lagrangian
open scoped Topology ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) {P : ℝ} [Fact (0 < P)]
  {κ : ℝ} {hκ : |κ| ≤ 1} {Z R : FieldTower P D.T}
  {B : Budget P D.T_pos (correctionData D P κ hκ Z R)}
  (S : ExactLiftedPacket P D.T_pos (correctionData D P κ hκ Z R) B)

/-- The exact physical velocity is jointly differentiable in time and space
at `(t, X x)` for interior times. -/
theorem exact_source_velocity_differentiableAt
    (k : ℝ) (F : ℝ × ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) (X Y : ℝ × ℝ^3 → ℝ^3)
    (t : ℝ) (ht : t ∈ Ioo 0 D.T) (x : ℝ^3)
    (hleft : Y (t, X (t, x)) = x)
    (hY : DifferentiableAt ℝ (inverseCoordinates Y) (t, X (t, x)))
    (hX : ContDiffAt ℝ 2 X (t, x))
    (hframe : F =ᶠ[𝓝 (t, x)] fun r ↦ (fderiv ℝ X r).comp (inr ℝ ℝ ℝ^3)) :
    DifferentiableAt ℝ (physicalVelocity κ k D.m₀ F S.rawVelocity Y) (t, X (t, x)) := by
  have hDF : DifferentiableAt ℝ (fun r ↦ (fderiv ℝ X r).comp (inr ℝ ℝ ℝ^3)) (t, x) :=
    ((hX.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_comp
      (differentiableAt_const (inr ℝ ℝ ℝ^3))
  have hF : HasFDerivAt F (fderiv ℝ F (t, x)) (t, x) :=
    (hDF.congr_of_eventuallyEq hframe).hasFDerivAt
  have hz : HasFDerivAt S.rawVelocity
      (fderiv ℝ S.rawVelocity (spaceTimeGraph k D.m₀ (t, x)))
      (spaceTimeGraph k D.m₀ (t, x)) :=
    (S.rawVelocity_hasFDerivAt t ht (x, k*⟪D.m₀, x⟫_ℝ)).differentiableAt.hasFDerivAt
  have hG := graphVelocity_hasFDerivAt κ k D.m₀ F S.rawVelocity (t, x) _ _ hF hz
  have hyx : inverseCoordinates Y (t, X (t, x)) = (t, x) := by
    simp only [inverseCoordinates, hleft]
  apply DifferentiableAt.comp _ _ hY
  rw [hyx]
  exact hG.differentiableAt

/-- **The exact solution of Lemma 3.3, (3.47)–(3.48).** The classical momentum and
incompressibility equations at `X (t, x)`, `0 < t < T`, for the new velocity, the parent velocity
`u` plus the physical velocity of the exact packet, with the new pressure, `p` plus the physical
pressure of the constructed normalized scalar potential. -/
theorem exact_source_euler
    (k : ℝ) (hk : k * κ = 1)
    (F : ℝ × ℝ^3 → ℝ^3 →L[ℝ] ℝ^3)
    (u : ℝ × ℝ^3 → ℝ^3) (p : ℝ × ℝ^3 → ℝ) (X Y : ℝ × ℝ^3 → ℝ^3)
    (hmatch : ∀ s : Icc (0 : ℝ) D.T, ∀ y, F (s, y) = D.F.field s y)
    (t : ℝ) (ht : t ∈ Ioo 0 D.T) (x : ℝ^3)
    (hleft : ∀ s y, Y (s, X (s, y)) = y)
    (hY : DifferentiableAt ℝ (inverseCoordinates Y) (t, X (t, x)))
    (hX : ContDiffAt ℝ 2 X (t, x))
    (hframe : F =ᶠ[𝓝 (t, x)] fun r ↦ (fderiv ℝ X r).comp (inr ℝ ℝ ℝ^3))
    (hflow : (fun r ↦ fderiv ℝ X r (1, 0)) =ᶠ[𝓝 (t, x)] fun r ↦ u (r.1, X r))
    (hspace : ∀ y, fderiv ℝ (fun a ↦ X (t, a)) y = F (t, y))
    (hdet : ∀ y, (Euler.PacketPiola.operatorMatrix (F (t, y))).det = 1)
    (hu : DifferentiableAt ℝ u (t, X (t, x)))
    (hp : DifferentiableAt ℝ (fun y ↦ p (t, y)) (X (t, x)))
    (hparent : momentumResidual u p (t, X (t, x)) = 0)
    (hdiv : divergence (fun y ↦ u (t, y)) (X (t, x)) = 0) :
    momentumResidual (fun q ↦ u q+physicalVelocity κ k D.m₀ F S.rawVelocity Y q)
      (fun q ↦ p q+physicalPressure (S.rawGraphPotential k) Y q) (t, X (t, x)) = 0 ∧
    divergence (fun y ↦ u (t, y)+physicalVelocity κ k D.m₀ F S.rawVelocity Y (t, y))
      (X (t, x)) = 0 := by
  refine ⟨exact_source_momentum D S k hk F u p X Y hmatch t ht x
    hleft hY hX hframe hflow hu hp hparent, ?_⟩
  have hXs : ContDiffAt ℝ 2 (fun y ↦ X (t, y)) x :=
    hX.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hYs := hY.snd.comp (X (t, x)) (hasFDerivAt_prodMk_right t (X (t, x))).differentiableAt
  change DifferentiableAt ℝ (fun y ↦ Y (t, y)) (X (t, x)) at hYs
  have hWdiv := exact_source_divergence D S k hk F X Y ⟨t, ht.1.le, ht.2.le⟩ x
    (hmatch ⟨t, ht.1.le, ht.2.le⟩) hXs hspace hdet (hleft t) hYs
  have huS : DifferentiableAt ℝ (fun y ↦ u (t, y)) (X (t, x)) :=
    hu.comp (X (t, x)) (hasFDerivAt_prodMk_right t (X (t, x))).differentiableAt
  have hW := exact_source_velocity_differentiableAt D S k F X Y t ht x
    (hleft t x) hY hX hframe
  have hWS : DifferentiableAt ℝ
      (fun y ↦ physicalVelocity κ k D.m₀ F S.rawVelocity Y (t, y)) (X (t, x)) :=
    hW.comp (X (t, x)) (hasFDerivAt_prodMk_right t (X (t, x))).differentiableAt
  rw [divergence_eq_trace, ← coordinateTrace_eq_linearTrace, fderiv_fun_add huS hWS,
    map_add, coordinateTrace_eq_linearTrace, coordinateTrace_eq_linearTrace]
  change divergence (fun y ↦ u (t, y)) (X (t, x)) +
    divergence (fun y ↦ physicalVelocity κ k D.m₀ F S.rawVelocity Y (t, y)) (X (t, x)) = 0
  rw [hdiv, hWdiv, add_zero]

end Euler.PacketPhysicalTransform

end

end
