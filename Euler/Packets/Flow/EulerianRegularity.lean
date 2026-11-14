/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.Basic
import Euler.Packets.Flow.Inverse.Gevrey
import Euler.Analysis.Fields.Tower.VolumeSobolev
import Euler.Packets.Flow.ContinuousInverse
public import Euler.Packets.Flow.VolumeDivergence
public import Euler.Analysis.Smooth.L2.CoefficientPath
public import Euler.Analysis.Fields.Tower.Algebra
public import Euler.Analysis.Transport.Flow.L2Transport
public import Euler.Packets.Source.Coefficients.Correction
import CAS.CEGA

/-!
# Eulerian regularity of the correction field

The correction of §3.6 of the Euler paper is built in labels and then read in Eulerian coordinates
through the inverse particle map `Y`. This pullback loses nothing. The Gevrey bounds on the
deformation `F` and `det F = 1` give a finite-order bound on the derivatives of `Y`, so composing a
field tower with `Y` gives spatial `L²` tensor paths of every order, continuous in time. Applied to
the reconstruction `W = κ F z` of (3.46) and to the pressure force `κ F^{-T} p` of (3.50), this
produces smooth `L²` fields and bounded smooth coefficient paths for both. No integrability of the
perturbation is assumed separately.

## Main definitions

* `Euler.PacketInverseFlowGevrey.finiteOrderConstant`: the constant bounding the inverse-flow
  derivatives up to a given order.
* `Euler.PacketSourceVolumeSobolev.tensorPath`: a spatial derivative of a pullback as a continuous
  path in `L²`.
* `Euler.PacketSourceVolumeSobolev.smoothField`: the pullback of a field tower by the inverse flow
  as a smooth `L²` field.
* `Euler.PacketPhysicalField.reconstructedTower`, `Euler.PacketPhysicalField.pressureForceTower`:
  the towers of `κ F z` and `κ F^{-T} p`.
* `Euler.PacketPhysicalField.eulerianSmoothField`,
  `Euler.PacketPhysicalField.pressureForceSmoothField`: their Eulerian smooth fields.

## Main results

* `Euler.PacketInverseFlowGevrey.inverseFlow_finiteOrderBound`: the finite-order bound on the
  derivatives of `Y`.
* `Euler.PacketSourceVolumeSobolev.inversePath_volume`: the inverse flow preserves Lebesgue measure.
* `Euler.PacketSourceVolumeSobolev.smoothField_jetLp_continuous`: the `L²` jets of a pullback are
  continuous in time.
* `Euler.PacketPhysicalField.eulerianSmoothField_jetLp_continuous`,
  `Euler.PacketPhysicalField.pressureForceSmoothField_jetLp_continuous`: the same for the two
  Eulerian fields.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

section

/-! A finite-order Sobolev composition constant obtained from the parent
deformation. No inverse-flow derivative budget is assumed. -/

noncomputable section

namespace Euler.PacketInverseFlowGevrey

open Set Euler.Gevrey Euler.PacketPiola
open scoped ContDiff BoundedContinuousFunction

/-- The constant `1 + 9 C² ρ^n (n!)²`, with `ρ = sourceInverseRadius C R`, whose `i`-th power
bounds the derivative of order `i` of the inverse flow for `1 ≤ i ≤ n`. -/
def finiteOrderConstant (C R : ℝ) (n : ℕ) : ℝ :=
  1+9*C^2*(sourceInverseRadius C R)^n*(n.factorial : ℝ)^2

/-- The inverse-flow Gevrey radius is at least one. -/
private theorem one_le_sourceInverseRadius (C R : ℝ) (hR : 0 ≤ R) :
    1 ≤ sourceInverseRadius C R := by
  unfold sourceInverseRadius
  have h : 0 ≤ 18*C^2*R := by positivity
  linarith

/-- The finite-order constant is at least one. -/
private theorem one_le_finiteOrderConstant (C R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    1 ≤ finiteOrderConstant C R n := by
  have hL := (sourceInverseRadius_pos C R hR).le
  unfold finiteOrderConstant
  have h : 0 ≤ 9*C^2*(sourceInverseRadius C R)^n*(n.factorial : ℝ)^2 := by positivity
  linarith

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U)
  (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
  (hY : ∀ t, Differentiable ℝ (Y t))
  (hXY : ∀ t x, X t (Y t x) = x)
  (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
  (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
  (hF : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → (ℝ^3 →L[ℝ] ℝ^3)) x‖ ≤ C * majorant R 0 n)

include hX hY hXY hR hC hdet hF in
/-- Every derivative of order `1 ≤ i ≤ n` of the inverse flow is bounded by
the `i`-th power of the finite-order constant. -/
private theorem inverseFlow_finiteOrderBound (n i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ i (Y t) x‖ ≤ (finiteOrderConstant C R n)^i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hjn : j ≤ n := by omega
  have hL := one_le_sourceInverseRadius C R hR
  have hD := one_le_finiteOrderConstant C R hR n
  have hfac : (j.factorial : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hjn
  have hbound : 9*C^2*(sourceInverseRadius C R)^j*(j.factorial : ℝ)^2 ≤
      9*C^2*(sourceInverseRadius C R)^n*(n.factorial : ℝ)^2 := by
    gcongr
  calc
    _ ≤ 9*C^2*(sourceInverseRadius C R)^j*(j.factorial : ℝ)^2 :=
      inverseFlow_gevrey D X Y hX hY hXY R C hR hC hdet hF j t x
    _ ≤ finiteOrderConstant C R n := by cas
    _ = (finiteOrderConstant C R n)^1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ hD hi

end Euler.PacketInverseFlowGevrey

end

end

section

/-! Spatial Sobolev paths for the inverse parent flow. Its measure
preservation, smoothness, derivative bounds and jet continuity are all
derived from the deformation and the inverse identities. -/

noncomputable section

namespace Euler.PacketSourceVolumeSobolev

open Set MeasureTheory Euler.AllOrderCorrectionData Euler.FlowL2Transport
  Euler.PacketInverseFlowGevrey Euler.PacketPiola Euler.GraphPressurePotential Euler.Gevrey
open scoped ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) {P : ℝ} [Fact (0 < P)]
  (Z : FieldTower P D.T) (k : ℝ) (m : ℝ^3)
  (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
  (hYX : ∀ t, Function.LeftInverse (Y t) (X t))
  (hXY : ∀ t, Function.RightInverse (Y t) (X t))
  (hYjoint : Continuous (Function.uncurry Y))
  (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
  (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
  (hF : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → (ℝ^3 →L[ℝ] ℝ^3)) x‖ ≤ C * majorant R 0 n)

include hX hYX hXY hYjoint hdet in
/-- The inverse flow preserves Lebesgue measure, since `det F = 1`. -/
theorem inversePath_volume (t : Icc (0 : ℝ) D.T) :
    MeasurePreserving (inversePath Y hYjoint t) volume volume := by
  apply inversePath_measurePreserving X Y (fun s x ↦ D.F.field s x) hX hYX hXY hYjoint
  intro s x
  rw [← Euler.PacketVolumeDivergence.operatorMatrix_det]
  exact hdet s x

/-- The `n`-th spatial derivative of the pullback `x ↦ Z (Y t x)` as a
continuous path in `L²`. -/
def tensorPath (n : ℕ) :
    C(Icc (0 : ℝ) D.T, Lp (ℝ^3 [×n]→L[ℝ] ℝ^3) 2 (volume : Measure ℝ^3)) :=
  Z.volumeTensorPath k m (inversePath Y hYjoint)
    (inversePath_volume D X Y hX hYX hXY hYjoint hdet) n
    (finiteOrderConstant C R n) (zero_le_one.trans (one_le_finiteOrderConstant C R hR n))
    (fun i _ _ ↦ continuousInverse_jet_continuous D X Y hX hXY hYjoint i)
    (fun i hi hin ↦ inverseFlow_finiteOrderBound D X Y hX
      (continuousInverse_differentiable D X Y hX hXY hYjoint) hXY R C hR hC hdet hF n i hi hin)

/-- The tensor path agrees almost everywhere with the iterated derivative of
the pullback. -/
private theorem tensorPath_ae (n : ℕ) (t : Icc (0 : ℝ) D.T) :
    (tensorPath D Z k m X Y hX hYX hXY hYjoint R C hR hC hdet hF n t :
      ℝ^3 → (ℝ^3 [×n]→L[ℝ] ℝ^3)) =ᵐ[volume]
      iteratedFDeriv ℝ n (fun x ↦ Z.pointField t (cylinderGraph P k m (Y t x))) :=
  Z.volumeTensorPath_ae k m (inversePath Y hYjoint)
    (inversePath_volume D X Y hX hYX hXY hYjoint hdet) n
    (finiteOrderConstant C R n) (zero_le_one.trans (one_le_finiteOrderConstant C R hR n))
    (fun i _ _ ↦ continuousInverse_jet_continuous D X Y hX hXY hYjoint i)
    (fun i hi hin ↦ inverseFlow_finiteOrderBound D X Y hX
      (continuousInverse_differentiable D X Y hX hXY hYjoint) hXY R C hR hC hdet hF n i hi hin)
    (continuousInverse_contDiff D X Y hX hXY hYjoint) t

end Euler.PacketSourceVolumeSobolev

end

end

section

/-! The inverse-flow pullback is a smooth spatial L² field at
every time. Its tensor paths also give a bounded smooth coefficient
path, with continuity in the uniform norm at every spatial order. -/

noncomputable section

namespace Euler.PacketSourceVolumeSobolev

open Set MeasureTheory Euler.AllOrderCorrectionData Euler.FlowL2Transport
  Euler.PacketInverseFlowGevrey Euler.PacketPiola Euler.GraphPressurePotential Euler.Gevrey
  EulerLpTranslation
open scoped ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) {P : ℝ} [Fact (0 < P)]
  (Z : FieldTower P D.T) (k : ℝ) (m : ℝ^3)
  (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
  (hYX : ∀ t, Function.LeftInverse (Y t) (X t))
  (hXY : ∀ t, Function.RightInverse (Y t) (X t))
  (hYjoint : Continuous (Function.uncurry Y))
  (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
  (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
  (hF : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → (ℝ^3 →L[ℝ] ℝ^3)) x‖ ≤ C * majorant R 0 n)

/-- The pullback of a field tower by the inverse flow, as a smooth field
whose derivatives of all orders are in `L²`. -/
def smoothField (t : Icc (0 : ℝ) D.T) : SmoothL2Field ℝ^3 where
  field x := Z.pointField t (cylinderGraph P k m (Y t x))
  smooth := (Z.physicalPointField_smooth k m t).comp
    (continuousInverse_contDiff D X Y hX hXY hYjoint t)
  integrable n :=
    (Lp.memLp (tensorPath D Z k m X Y hX hYX hXY hYjoint R C hR hC hdet hF n t)).ae_eq
      (tensorPath_ae D Z k m X Y hX hYX hXY hYjoint R C hR hC hdet hF n t)

/-- The `L²` jets of the pulled-back field are the tensor paths. -/
private theorem smoothField_jetLp (n : ℕ) (t : Icc (0 : ℝ) D.T) :
    (smoothField D Z k m X Y hX hYX hXY hYjoint R C hR hC hdet hF t).jetLp n =
      tensorPath D Z k m X Y hX hYX hXY hYjoint R C hR hC hdet hF n t := by
  apply Lp.ext
  exact (SmoothL2Field.jetLp_ae _ n).trans
    (tensorPath_ae D Z k m X Y hX hYX hXY hYjoint R C hR hC hdet hF n t).symm

/-- Each `L²` jet of the pulled-back field is continuous in time. -/
private theorem smoothField_jetLp_continuous (n : ℕ) :
    Continuous
        (fun t ↦ (smoothField D Z k m X Y hX hYX hXY hYjoint R C hR hC hdet hF t).jetLp n) := by
  simp only [smoothField_jetLp]
  exact (tensorPath D Z k m X Y hX hYX hXY hYjoint R C hR hC hdet hF n).continuous

end Euler.PacketSourceVolumeSobolev

end

end

section

/-! Reconstruction W=κFz is an all-order field tower. Its graph
restriction and its inverse-flow pullback are continuous spatial L²
paths, with no independent integrability assumption on the perturbation. -/

noncomputable section

namespace Euler.PacketPhysicalField

open Set MeasureTheory Euler.LiftedGradientSpace Euler.AllOrderCorrectionData
  Euler.PacketCorrectionCoefficients Euler.GraphPressurePotential Euler.FlowL2Transport

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) (P : ℝ) [Fact (0 < P)]
  (κ : ℝ) (Z : FieldTower P D.T)

/-- The field tower of the reconstruction `W = κ F z` of (3.46). -/
def reconstructedTower : FieldTower P D.T :=
  (Z.multiply ((frameCoefficient D).toCoefficientTower P)).smul κ

/-- Pointwise, the reconstructed tower is `κ F z`. -/
private theorem reconstructedTower_pointField (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    (reconstructedTower D P κ Z).pointField t x =
      κ • D.F.field t x.1 (Z.pointField t x) := by
  rw [reconstructedTower, FieldTower.smul_pointField, FieldTower.multiply_pointField]
  rfl

end Euler.PacketPhysicalField

end

end

section

/-! Eulerian reconstructions have every spatial derivative in L²,
continuously in time. Sobolev embedding also supplies bounded smooth
coefficient paths for the velocity and pressure force. -/

noncomputable section

namespace Euler.PacketPhysicalField

open Set MeasureTheory Euler.AllOrderCorrectionData Euler.PacketCorrectionCoefficients
  Euler.GraphPressurePotential Euler.Gevrey EulerLpTranslation Euler.PacketPiola

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) (P : ℝ) [Fact (0 < P)]
  (κ : ℝ) (Z : FieldTower P D.T)

/-- The field tower of the pressure force `κ F^{-T} p` of (3.50). -/
def pressureForceTower : FieldTower P D.T :=
  (Z.multiply ((inverseCoefficient D).adjoint.toCoefficientTower P)).smul κ

/-- Pointwise, the pressure-force tower is `κ F^{-T} p`. -/
private theorem pressureForceTower_pointField (t : Icc (0 : ℝ) D.T)
    (x : Euler.LiftedGradientSpace.LiftDomain P) :
    (pressureForceTower D P κ Z).pointField t x =
      κ • (D.FInv.field t x.1).adjoint (Z.pointField t x) := by
  rw [pressureForceTower, FieldTower.smul_pointField, FieldTower.multiply_pointField]
  rfl

variable (k : ℝ) (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
  (hYX : ∀ t, Function.LeftInverse (Y t) (X t))
  (hXY : ∀ t, Function.RightInverse (Y t) (X t))
  (hY : Continuous (Function.uncurry Y))
  (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
  (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
  (hF : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → (ℝ^3 →L[ℝ] ℝ^3)) x‖ ≤ C * majorant R 0 n)

/-- The Eulerian reconstruction as a smooth field with all derivatives in
`L²`. -/
def eulerianSmoothField (t : Icc (0 : ℝ) D.T) : SmoothL2Field ℝ^3 :=
  Euler.PacketSourceVolumeSobolev.smoothField D (reconstructedTower D P κ Z) k D.m₀
    X Y hX hYX hXY hY R C hR hC hdet hF t

/-- The Eulerian smooth field evaluates to `κ F z` at `Y t x`. -/
theorem eulerianSmoothField_apply (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    (eulerianSmoothField D P κ Z k X Y hX hYX hXY hY R C hR hC hdet hF t).field x =
      κ • D.F.field t (Y t x) (Z.pointField t (cylinderGraph P k D.m₀ (Y t x))) :=
  reconstructedTower_pointField D P κ Z t (cylinderGraph P k D.m₀ (Y t x))

/-- Each `L²` jet of the Eulerian reconstruction is continuous in time. -/
theorem eulerianSmoothField_jetLp_continuous (n : ℕ) :
    Continuous (fun t ↦
      (eulerianSmoothField D P κ Z k X Y hX hYX hXY hY R C hR hC hdet hF t).jetLp n) :=
  Euler.PacketSourceVolumeSobolev.smoothField_jetLp_continuous D (reconstructedTower D P κ Z)
    k D.m₀ X Y hX hYX hXY hY R C hR hC hdet hF n

/-- The Eulerian pressure force as a smooth field with all derivatives in
`L²`. -/
def pressureForceSmoothField (t : Icc (0 : ℝ) D.T) : SmoothL2Field ℝ^3 :=
  Euler.PacketSourceVolumeSobolev.smoothField D (pressureForceTower D P κ Z) k D.m₀
    X Y hX hYX hXY hY R C hR hC hdet hF t

/-- The Eulerian pressure force evaluates to `κ F^{-T} p` at `Y t x`. -/
theorem pressureForceSmoothField_apply (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    (pressureForceSmoothField D P κ Z k X Y hX hYX hXY hY R C hR hC hdet hF t).field x =
      κ • (D.FInv.field t (Y t x)).adjoint
        (Z.pointField t (cylinderGraph P k D.m₀ (Y t x))) :=
  pressureForceTower_pointField D P κ Z t (cylinderGraph P k D.m₀ (Y t x))

/-- Each `L²` jet of the Eulerian pressure force is continuous in time. -/
theorem pressureForceSmoothField_jetLp_continuous (n : ℕ) :
    Continuous (fun t ↦
      (pressureForceSmoothField D P κ Z k X Y hX hYX hXY hY R C hR hC hdet hF t).jetLp n) :=
  Euler.PacketSourceVolumeSobolev.smoothField_jetLp_continuous D (pressureForceTower D P κ Z)
    k D.m₀ X Y hX hYX hXY hY R C hR hC hdet hF n

end Euler.PacketPhysicalField

end

end
