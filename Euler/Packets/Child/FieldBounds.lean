/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Smooth.L2.ClassicalBounds
public import Euler.Analysis.Smooth.L2.GevreyCalculus
import CAS.CEGA

/-!
# Gevrey L² bounds for the child particle fields

At a fixed time, the child particle map `X(Y(a))` is built from a parent displacement, velocity and
acceleration with physical-label bound `K`, and a change of labels `Y(a) = a + D(a)` whose
displacement, velocity and acceleration have Gevrey jet and sup bounds with amplitude `amp` and
radius `rad`, with `Y` volume preserving. Composition with `Y` and the chain-rule products keep
Gevrey bounds with the common radius `radius = (1+rad)((1+amp)·16K + 2) + rad`, linear in `rad`. The
child displacement, velocity and acceleration then have jet bounds with amplitude
`amplitude = K + amp + 9·K₁·amp + 9·K₂·amp²`, where `K₁ = embeddingCost·K²` and `K₂ = 4K·K₁` bound
the first and second derivatives of the parent fields. This is the composition step in the proof
of the particle-map bound (3.16) of Proposition 3.1 (§3.8 of the paper). The conversion back into a
physical-label bound is `Data.source_physical_label_bound` in
`Euler.Packets.Child.Physical.SourceBound`.

## Main definitions

* `Data`: parent fields with a label bound and a volume-preserving change of labels.
* `Data.childDisplacement`, `Data.childVelocity`, `Data.childAcceleration`: the child fields.
* `Data.radius`, `Data.amplitude`: the common Gevrey radius and the child amplitude.

## Main results

* `Data.childDisplacement_bound`, `Data.childVelocity_bound`, `Data.childAcceleration_bound`:
  the child fields have jet bounds with amplitude `amplitude` and radius `radius`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8 and Proposition 3.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6, 11 and 13.1.
-/

public section

noncomputable section

namespace Euler.ChildParticleFieldBounds

open MeasureTheory ContinuousLinearMap EulerLpTranslation EulerLpTranslation.SmoothL2Field
  Euler.PacketParentLabelBounds Euler.Gevrey
open scoped ContDiff

/-- The data at one time: parent displacement, velocity and acceleration with label bound
`K ≥ 1`, and label displacement, velocity and acceleration with jet and sup bounds of
amplitude `amp ≥ 1` and radius `rad ≥ 1`, whose label map `x ↦ x + displacement x` preserves
volume. -/
structure Data where
  /-- The parent particle displacement `X(a) - a`. -/
  parentDisplacement : SmoothL2Field ℝ^3
  /-- The parent particle velocity `∂ₜX`. -/
  parentVelocity : SmoothL2Field ℝ^3
  /-- The parent particle acceleration `∂ₜ²X`. -/
  parentAcceleration : SmoothL2Field ℝ^3
  /-- The physical-label bound constant of the three parent fields. -/
  K : ℝ
  /-- The parent physical-label constant K is at least one. -/
  K_one : 1 ≤ K
  /-- Every order-n classical block of the parent displacement, with Sobolev base order six, is
  at most K^(n+1)(n!)². -/
  parentDisplacement_bound : HasLabelBound K parentDisplacement
  /-- Every order-n classical block of the parent velocity, with Sobolev base order six, is at
  most K^(n+1)(n!)². -/
  parentVelocity_bound : HasLabelBound K parentVelocity
  /-- Every order-n classical block of the parent acceleration, with Sobolev base order six, is
  at most K^(n+1)(n!)². -/
  parentAcceleration_bound : HasLabelBound K parentAcceleration
  /-- The displacement `D` of the change of labels `Y(a) = a + D(a)`. -/
  displacement : SmoothL2Field ℝ^3
  /-- The time derivative of the change of labels. -/
  velocity : SmoothL2Field ℝ^3
  /-- The second time derivative of the change of labels. -/
  acceleration : SmoothL2Field ℝ^3
  /-- The Gevrey amplitude of the change-of-labels fields. -/
  amp : ℝ
  /-- The Gevrey radius of the change-of-labels fields. -/
  rad : ℝ
  /-- The amplitude for the change-of-labels fields is at least one. -/
  amp_one : 1 ≤ amp
  /-- The derivative radius for the change-of-labels fields is at least one. -/
  rad_one : 1 ≤ rad
  /-- The n-th L² jet of the label displacement is bounded by amp*rad^n*(n!)² at every order. -/
  displacement_bound : displacement.HasJetBound amp rad
  /-- The n-th L² jet of label velocity is bounded by amp*rad^n*(n!)² at every order. -/
  velocity_bound : velocity.HasJetBound amp rad
  /-- The n-th L² jet of label acceleration is bounded by amp*rad^n*(n!)² at every order. -/
  acceleration_bound : acceleration.HasJetBound amp rad
  /-- Every pointwise order-n derivative of label displacement is bounded by amp*rad^n*(n!)². -/
  displacement_sup : HasSupBound displacement.field amp rad
  /-- Every pointwise order-n derivative of label velocity is bounded by amp*rad^n*(n!)². -/
  velocity_sup : HasSupBound velocity.field amp rad
  /-- The label change x ↦ x+displacement(x) preserves Lebesgue volume. -/
  volume_preserving : MeasurePreserving (fun x ↦ x+displacement.field x) volume volume

namespace Data

variable (G : Data)

/-- The change of labels `x ↦ x + D(x)`. -/
@[expose] def inner (x : ℝ^3) : ℝ^3 := x+G.displacement.field x
/-- The Gevrey radius `(1+rad)((1+amp)s + 2)` of a field of radius `s` composed with the change
of labels. -/
@[expose] def compositionRadius (s : ℝ) : ℝ := (1+G.rad)*((1+G.amp)*s+2)
/-- The common Gevrey radius of all child terms. -/
@[expose] def radius : ℝ := G.compositionRadius (16*G.K)+G.rad
/-- The sup amplitude `embeddingCost·K²` of the first derivative of a parent field. -/
@[expose] def firstAmplitude : ℝ := (embeddingCost*G.K)*G.K
/-- The sup amplitude `4K·firstAmplitude` of the second derivative of a parent field. -/
@[expose] def secondAmplitude : ℝ := G.firstAmplitude*(4*G.K)
/-- The Gevrey amplitude `K + amp + 9·firstAmplitude·amp + 9·secondAmplitude·amp²` of the child
fields. -/
@[expose] def amplitude : ℝ := G.K+G.amp+9*G.firstAmplitude*G.amp+9*G.secondAmplitude*G.amp^2

/-- The label bound is nonnegative. -/
theorem K_nonneg : 0 ≤ G.K := le_trans zero_le_one G.K_one
/-- The amplitude is nonnegative. -/
theorem amp_nonneg : 0 ≤ G.amp := le_trans zero_le_one G.amp_one
/-- The radius is nonnegative. -/
private theorem rad_nonneg : 0 ≤ G.rad := le_trans zero_le_one G.rad_one
/-- The composition radius is nonnegative. -/
private theorem compositionRadius_nonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ G.compositionRadius s := by
  have := G.amp_nonneg
  have := G.rad_nonneg
  unfold compositionRadius
  positivity
/-- The common radius is nonnegative. -/
theorem radius_nonneg : 0 ≤ G.radius :=
  add_nonneg (G.compositionRadius_nonneg _ (mul_nonneg (by norm_num) G.K_nonneg)) G.rad_nonneg
/-- The radius is at most the common radius. -/
private theorem rad_le_radius : G.rad ≤ G.radius :=
  le_add_of_nonneg_left (G.compositionRadius_nonneg _ (mul_nonneg (by norm_num) G.K_nonneg))
/-- The first composition amplitude is nonnegative. -/
theorem firstAmplitude_nonneg : 0 ≤ G.firstAmplitude :=
  mul_nonneg (mul_nonneg embeddingCost_nonneg G.K_nonneg) G.K_nonneg
/-- The second composition amplitude is nonnegative. -/
private theorem secondAmplitude_nonneg : 0 ≤ G.secondAmplitude :=
  mul_nonneg G.firstAmplitude_nonneg (mul_nonneg (by norm_num) G.K_nonneg)
/-- The child amplitude is nonnegative. -/
theorem amplitude_nonneg : 0 ≤ G.amplitude := by
  have := G.K_nonneg
  have := G.amp_nonneg
  have := G.firstAmplitude_nonneg
  have := G.secondAmplitude_nonneg
  unfold amplitude
  positivity

/-- For `s ≤ 16K`, the composition radius is at most the common radius. -/
private theorem compositionRadius_le_radius (s : ℝ) (hs : s ≤ 16 * G.K) :
    G.compositionRadius s ≤ G.radius := by
  calc
    G.compositionRadius s ≤ G.compositionRadius (16*G.K) := by
      unfold compositionRadius
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hs (add_nonneg zero_le_one G.amp_nonneg))
            (le_refl (2 : ℝ)))
        (add_nonneg zero_le_one G.rad_nonneg)
    _ ≤ G.radius := le_add_of_nonneg_right G.rad_nonneg

/-- The new label map `x + D(x)` is smooth. -/
theorem inner_smooth : ContDiff ℝ ∞ G.inner := contDiff_id.add G.displacement.smooth
/-- The derivatives of order `n ≥ 1` of the change of labels are at most `(1+amp)(1+rad)ⁿ(n!)²`. -/
theorem inner_positive (n : ℕ) (hn : 0 < n) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n G.inner x‖ ≤ (1+G.amp)*(1+G.rad)^n*(n.factorial : ℝ)^2 :=
  positive_id_add_bound G.displacement.field G.displacement.smooth G.amp G.rad
    G.amp_nonneg G.rad_nonneg G.displacement_sup n hn x

/-- A parent field with label bound `K` composed with the change of labels, as a smooth L² field. -/
def parentComposed (U : SmoothL2Field ℝ^3) (hU : HasLabelBound G.K U) : SmoothL2Field ℝ^3 :=
  composeField G.inner G.inner_smooth G.volume_preserving (1+G.amp) (1+G.rad)
    (by linarith [G.amp_nonneg]) (by linarith [G.rad_nonneg]) G.inner_positive
    U G.K G.K (hasJetBound_of_labelBound U G.K hU)

/-- A composed parent field has jet bound with amplitude `K` and the common radius. -/
private theorem parentComposed_bound (U : SmoothL2Field ℝ^3) (hU : HasLabelBound G.K U) :
    (G.parentComposed U hU).HasJetBound G.K G.radius := by
  have h := composeField_bound G.inner G.inner_smooth G.volume_preserving (1+G.amp) (1+G.rad)
    (by linarith [G.amp_nonneg]) (by linarith [G.rad_nonneg]) G.inner_positive
    U G.K G.K (hasJetBound_of_labelBound U G.K hU)
  exact h.mono G.K_nonneg (G.compositionRadius_nonneg G.K G.K_nonneg) le_rfl
    (G.compositionRadius_le_radius G.K (by nlinarith [G.K_nonneg]))

/-- The first derivative `DU(x + D(x))` of a parent field at the new label. -/
def firstCoefficient (U : SmoothL2Field ℝ^3) (x : ℝ^3) : ℝ^3 →L[ℝ] ℝ^3 :=
  fderiv ℝ U.field (G.inner x)
/-- The second derivative `D²U(x + D(x))` of a parent field at the new label. -/
def secondCoefficient (U : SmoothL2Field ℝ^3) (x : ℝ^3) : ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3 :=
  fderiv ℝ (fderiv ℝ U.field) (G.inner x)

/-- The first coefficient of a parent field is smooth. -/
theorem firstCoefficient_smooth (U : SmoothL2Field ℝ^3) : ContDiff ℝ ∞ (G.firstCoefficient U) :=
  (U.smooth.fderiv_right (m := ∞) (by simp)).comp G.inner_smooth
/-- The second coefficient of a parent field is smooth. -/
private theorem secondCoefficient_smooth (U : SmoothL2Field ℝ^3) :
    ContDiff ℝ ∞ (G.secondCoefficient U) :=
  ((U.smooth.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp G.inner_smooth

/-- The first-derivative coefficient has sup bound `firstAmplitude` with the common radius. -/
theorem firstCoefficient_bound (U : SmoothL2Field ℝ^3) (hU : HasLabelBound G.K U) :
    HasSupBound (G.firstCoefficient U) G.firstAmplitude G.radius := by
  have hu : HasSupBound U.field (embeddingCost*G.K) G.K := sup_bound_of_labelBound U G.K hU
  have hd := hu.derivative (mul_nonneg embeddingCost_nonneg G.K_nonneg) G.K_nonneg
  have hc := hd.comp G.inner_smooth (U.smooth.fderiv_right (m := ∞) (by simp))
    G.firstAmplitude_nonneg (by linarith [G.amp_nonneg]) (by linarith [G.rad_nonneg])
    (mul_nonneg (by norm_num) G.K_nonneg) G.inner_positive
  exact hc.mono G.firstAmplitude_nonneg (G.compositionRadius_nonneg _ (by nlinarith [G.K_nonneg]))
    le_rfl (G.compositionRadius_le_radius (4*G.K) (by nlinarith [G.K_nonneg]))

/-- The second-derivative coefficient has sup bound `secondAmplitude` with the common radius. -/
private theorem secondCoefficient_bound (U : SmoothL2Field ℝ^3) (hU : HasLabelBound G.K U) :
    HasSupBound (G.secondCoefficient U) G.secondAmplitude G.radius := by
  have hu : HasSupBound U.field (embeddingCost*G.K) G.K := sup_bound_of_labelBound U G.K hU
  have hd := (hu.derivative (mul_nonneg embeddingCost_nonneg G.K_nonneg) G.K_nonneg).derivative
    G.firstAmplitude_nonneg (mul_nonneg (by norm_num) G.K_nonneg)
  have hc := hd.comp G.inner_smooth
    ((U.smooth.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp))
    G.secondAmplitude_nonneg (by linarith [G.amp_nonneg]) (by linarith [G.rad_nonneg])
    (by nlinarith [G.K_nonneg]) G.inner_positive
  have he : (4 : ℝ)*(4*G.K)=16*G.K := by ring
  rw [he] at hc
  exact hc.mono G.secondAmplitude_nonneg (G.compositionRadius_nonneg _ (by nlinarith [G.K_nonneg]))
    le_rfl (G.compositionRadius_le_radius (16*G.K) le_rfl)

/-- The velocity jet bound holds at the common radius. -/
theorem velocity_bound_radius : G.velocity.HasJetBound G.amp G.radius :=
  G.velocity_bound.mono G.amp_nonneg G.rad_nonneg le_rfl G.rad_le_radius
/-- The acceleration jet bound holds at the common radius. -/
theorem acceleration_bound_radius : G.acceleration.HasJetBound G.amp G.radius :=
  G.acceleration_bound.mono G.amp_nonneg G.rad_nonneg le_rfl G.rad_le_radius
/-- The displacement jet bound holds at the common radius. -/
private theorem displacement_bound_radius : G.displacement.HasJetBound G.amp G.radius :=
  G.displacement_bound.mono G.amp_nonneg G.rad_nonneg le_rfl G.rad_le_radius
/-- The velocity sup bound holds at the common radius. -/
private theorem velocity_sup_radius : HasSupBound G.velocity.field G.amp G.radius :=
  G.velocity_sup.mono G.amp_nonneg G.rad_nonneg le_rfl G.rad_le_radius

/-- The product `DU(x + D(x))·D₁(x)` of a first-derivative coefficient with the label velocity. -/
def firstTerm (U : SmoothL2Field ℝ^3) (hU : HasLabelBound G.K U) : SmoothL2Field ℝ^3 :=
  productField (G.firstCoefficient U) (G.firstCoefficient_smooth U) G.velocity
    G.firstAmplitude G.amp G.radius G.firstAmplitude_nonneg G.amp_nonneg G.radius_nonneg
    (G.firstCoefficient_bound U hU) G.velocity_bound_radius

/-- The first chain-rule term has jet bound `3·firstAmplitude·amp`. -/
private theorem firstTerm_bound (U : SmoothL2Field ℝ^3) (hU : HasLabelBound G.K U) :
    (G.firstTerm U hU).HasJetBound (3*G.firstAmplitude*G.amp) G.radius :=
  productField_bound (G.firstCoefficient U) (G.firstCoefficient_smooth U) G.velocity
    G.firstAmplitude G.amp G.radius G.firstAmplitude_nonneg G.amp_nonneg G.radius_nonneg
    (G.firstCoefficient_bound U hU) G.velocity_bound_radius

/-- The linear map `D²P(x + D(x))(D₁(x), ·)`. -/
def quadraticCoefficient (x : ℝ^3) : ℝ^3 →L[ℝ] ℝ^3 :=
  G.secondCoefficient G.parentDisplacement x (G.velocity.field x)

/-- The quadratic coefficient is smooth. -/
theorem quadraticCoefficient_smooth : ContDiff ℝ ∞ G.quadraticCoefficient :=
  (G.secondCoefficient_smooth G.parentDisplacement).clm_apply G.velocity.smooth

/-- The quadratic coefficient has sup bound `3·secondAmplitude·amp`. -/
theorem quadraticCoefficient_bound :
    HasSupBound G.quadraticCoefficient (3*G.secondAmplitude*G.amp) G.radius :=
  (G.secondCoefficient_bound G.parentDisplacement G.parentDisplacement_bound).apply
    G.velocity_sup_radius
    (G.secondCoefficient_smooth G.parentDisplacement) G.velocity.smooth G.secondAmplitude_nonneg
    G.amp_nonneg G.radius_nonneg

/-- The second-order chain-rule term `D²P(x + D(x))(D₁(x), D₁(x))`. -/
def quadraticTerm : SmoothL2Field ℝ^3 :=
  productField G.quadraticCoefficient G.quadraticCoefficient_smooth G.velocity
    (3*G.secondAmplitude*G.amp) G.amp G.radius
    (mul_nonneg (mul_nonneg (by norm_num) G.secondAmplitude_nonneg) G.amp_nonneg) G.amp_nonneg
        G.radius_nonneg
    G.quadraticCoefficient_bound G.velocity_bound_radius

/-- The second-order chain-rule term has jet bound `9·secondAmplitude·amp²`. -/
private theorem quadraticTerm_bound :
    G.quadraticTerm.HasJetBound (9*G.secondAmplitude*G.amp^2) G.radius := by
  have h := productField_bound G.quadraticCoefficient G.quadraticCoefficient_smooth G.velocity
    (3*G.secondAmplitude*G.amp) G.amp G.radius
    (mul_nonneg (mul_nonneg (by norm_num) G.secondAmplitude_nonneg) G.amp_nonneg) G.amp_nonneg
        G.radius_nonneg
    G.quadraticCoefficient_bound G.velocity_bound_radius
  have he : 3*(3*G.secondAmplitude*G.amp)*G.amp = 9*G.secondAmplitude*G.amp^2 := by ring
  rw [he] at h
  exact h

/-- The term `DP(x + D(x))·D₂(x)` from the label acceleration. -/
def accelerationTerm : SmoothL2Field ℝ^3 :=
  productField (G.firstCoefficient G.parentDisplacement)
    (G.firstCoefficient_smooth G.parentDisplacement)
    G.acceleration G.firstAmplitude G.amp G.radius G.firstAmplitude_nonneg G.amp_nonneg
        G.radius_nonneg
    (G.firstCoefficient_bound G.parentDisplacement G.parentDisplacement_bound)
        G.acceleration_bound_radius

/-- The label-acceleration term has jet bound `3·firstAmplitude·amp`. -/
private theorem accelerationTerm_bound :
    G.accelerationTerm.HasJetBound (3*G.firstAmplitude*G.amp) G.radius :=
  productField_bound (G.firstCoefficient G.parentDisplacement)
    (G.firstCoefficient_smooth G.parentDisplacement)
    G.acceleration G.firstAmplitude G.amp G.radius G.firstAmplitude_nonneg G.amp_nonneg
        G.radius_nonneg
    (G.firstCoefficient_bound G.parentDisplacement G.parentDisplacement_bound)
        G.acceleration_bound_radius

/-- The child displacement `P(x + D(x)) + D(x)`. -/
@[expose] def childDisplacement : SmoothL2Field ℝ^3 :=
  addField (G.parentComposed G.parentDisplacement G.parentDisplacement_bound) G.displacement
/-- The child velocity `P₁(x + D(x)) + D₁(x) + DP(x + D(x))·D₁(x)`. -/
@[expose] def childVelocity : SmoothL2Field ℝ^3 :=
  addField (addField (G.parentComposed G.parentVelocity G.parentVelocity_bound) G.velocity)
    (G.firstTerm G.parentDisplacement G.parentDisplacement_bound)
/-- The child acceleration `P₂∘Y + 2 DP₁∘Y·D₁ + D²P∘Y(D₁,D₁) + D₂ + DP∘Y·D₂`. -/
@[expose] def childAcceleration : SmoothL2Field ℝ^3 :=
  addField (addField (addField (addField (addField
    (G.parentComposed G.parentAcceleration G.parentAcceleration_bound)
    (G.firstTerm G.parentVelocity G.parentVelocity_bound))
    (G.firstTerm G.parentVelocity G.parentVelocity_bound)) G.quadraticTerm) G.acceleration)
        G.accelerationTerm

/-- The child displacement has jet bound with the child amplitude and the common radius. -/
theorem childDisplacement_bound : G.childDisplacement.HasJetBound G.amplitude G.radius := by
  have h :=
      (G.parentComposed_bound G.parentDisplacement G.parentDisplacement_bound).add
          G.displacement_bound_radius
  apply h.mono (add_nonneg G.K_nonneg G.amp_nonneg) G.radius_nonneg _ le_rfl
  have h₁ := mul_nonneg G.firstAmplitude_nonneg G.amp_nonneg
  have h₂ := mul_nonneg G.secondAmplitude_nonneg (sq_nonneg G.amp)
  unfold amplitude
  nlinarith

/-- The child velocity has jet bound with the child amplitude and the common radius. -/
theorem childVelocity_bound : G.childVelocity.HasJetBound G.amplitude G.radius := by
  have h :=
    ((G.parentComposed_bound G.parentVelocity G.parentVelocity_bound).add
        G.velocity_bound_radius).add
    (G.firstTerm_bound G.parentDisplacement G.parentDisplacement_bound)
  have h₁ := mul_nonneg G.firstAmplitude_nonneg G.amp_nonneg
  have h₂ := mul_nonneg G.secondAmplitude_nonneg (sq_nonneg G.amp)
  apply h.mono (by nlinarith [G.K_nonneg,G.amp_nonneg]) G.radius_nonneg _ le_rfl
  unfold amplitude
  nlinarith

/-- The child acceleration has jet bound with the child amplitude and the common radius. -/
theorem childAcceleration_bound : G.childAcceleration.HasJetBound G.amplitude G.radius := by
  have h := (((((G.parentComposed_bound G.parentAcceleration G.parentAcceleration_bound).add
    (G.firstTerm_bound G.parentVelocity G.parentVelocity_bound)).add
    (G.firstTerm_bound G.parentVelocity G.parentVelocity_bound)).add G.quadraticTerm_bound).add
    G.acceleration_bound_radius).add G.accelerationTerm_bound
  have he : G.K+3*G.firstAmplitude*G.amp+3*G.firstAmplitude*G.amp+
      9*G.secondAmplitude*G.amp^2+G.amp+3*G.firstAmplitude*G.amp = G.amplitude := by cas
  rw [he] at h
  exact h

/-- The child displacement is the parent displacement at the new label plus the displacement. -/
theorem childDisplacement_apply (x : ℝ^3) :
    G.childDisplacement.field x = G.parentDisplacement.field (G.inner x)+G.displacement.field x :=
  by rfl

/-- The child velocity by the chain rule through the new label map. -/
theorem childVelocity_apply (x : ℝ^3) :
    G.childVelocity.field x = G.parentVelocity.field (G.inner x)+G.velocity.field x+
      fderiv ℝ G.parentDisplacement.field (G.inner x) (G.velocity.field x) := by rfl

/-- The child acceleration by the chain rule through the new label map. -/
theorem childAcceleration_apply (x : ℝ^3) :
    G.childAcceleration.field x = G.parentAcceleration.field (G.inner x)+
      fderiv ℝ G.parentVelocity.field (G.inner x) (G.velocity.field x)+
      fderiv ℝ G.parentVelocity.field (G.inner x) (G.velocity.field x)+
      fderiv ℝ (fderiv ℝ G.parentDisplacement.field) (G.inner x) (G.velocity.field x)
      (G.velocity.field x)+
      G.acceleration.field x+fderiv ℝ G.parentDisplacement.field (G.inner x)
      (G.acceleration.field x) := by rfl

end Data
end Euler.ChildParticleFieldBounds
