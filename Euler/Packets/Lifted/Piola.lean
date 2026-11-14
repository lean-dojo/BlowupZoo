/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Potential.Piola.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

public import Euler.Packets.Lifted.Curl
public import Euler.Packets.Potential.Piola.Algebra
public import Euler.Transverse.Frame.Gram.Inverse

/-!
# The Piola identity for the lifted curl

The Jacobian of the label map acts only on the three label variables. For a potential pulled
back by `F^T`, the second derivative of the map cancels in the lifted curl by symmetry, and the
angular component passes through unchanged. Since `det F = 1`, the curl of the pulled-back
potential is `F⁻¹` times the transformed curl (`lifted_piola_curl`). Together with
`Euler.Packets.Lifted.Curl` this produces an element of the closed divergence-free `L²` space
from a compact smooth potential, which is how the velocity coefficients stay incompressible after
transport.

## Main definitions

* `Euler.PacketPiola.coveringCurl`: the lifted curl on the covering space.
* `Euler.PacketPiola.liftedPullbackCovector`: the pulled-back potential on the periodic cylinder.
* `Euler.PacketPiola.transformedLiftedCurl`: the lifted curl in the directions transported by
  `F⁻¹`.
* `Euler.PacketPiola.piolaLiftedCurlLp`: the `L²` realization of the curl of the pulled-back
  potential.

## Main results

* `Euler.PacketPiola.coveringCurl_pullback`: the Hessian of the label map cancels.
* `Euler.PacketPiola.lifted_piola_curl`: the Piola curl identity on the periodic cylinder.
* `Euler.PacketPiola.piolaLiftedCurlLp_mem`: the curl of the pulled-back potential is divergence
  free.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section


namespace Euler.PacketPiola

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.LiftedWeakDerivative Euler.TransverseGramInverse
open Core.SpatialCurl (curlLinear curlLinear_apply)
open scoped ContDiff

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance

/-- The real adjoint of a linear map is its Hilbert adjoint. -/
theorem realAdjoint_apply (A : ℝ^3 →L[ℝ] ℝ^3) :
    realAdjoint A = A.adjoint := by rfl

/-- The lifted curl on the covering space. -/
def coveringCurl (κ : ℝ) (m : ℝ^3) (q : LiftTangent → ℝ^3)
    (z : LiftTangent) : ℝ^3 :=
  curlLinear ((fderiv ℝ q z).comp (Euler.GraphPullback.liftedDirection κ m))

/-- The potential `(DΞ)^T q` pulled back through the label map. -/
def coveringPullbackCovector (Ξ : ℝ^3 → ℝ^3) (q : LiftTangent → ℝ^3)
    (z : LiftTangent) : ℝ^3 :=
  (fderiv ℝ Ξ z.1).adjoint (q z)

/-- The Hessian of the label map cancels in the lifted curl of a pulled-back potential. -/
private theorem coveringCurl_pullback (κ : ℝ) (m : ℝ^3) (Ξ : ℝ^3 → ℝ^3)
    (q : LiftTangent → ℝ^3) (hΞ : ContDiff ℝ 2 Ξ) (z : LiftTangent)
    (hq : DifferentiableAt ℝ q z) :
    coveringCurl κ m (coveringPullbackCovector Ξ q) z =
      curlLinear ((fderiv ℝ Ξ z.1).adjoint.comp
        ((fderiv ℝ q z).comp (Euler.GraphPullback.liftedDirection κ m))) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ Ξ) z.1 :=
    ((hΞ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt
  have hX : HasFDerivAt (fun w : LiftTangent ↦ fderiv ℝ Ξ w.1)
      ((fderiv ℝ (fderiv ℝ Ξ) z.1).comp (ContinuousLinearMap.fst ℝ ℝ^3 ℝ)) z :=
    hD.hasFDerivAt.comp z hasFDerivAt_fst
  have hA : HasFDerivAt (fun w : LiftTangent ↦ (fderiv ℝ Ξ w.1).adjoint)
      ((realAdjoint (U := ℝ^3) (E := ℝ^3)).comp
        ((fderiv ℝ (fderiv ℝ Ξ) z.1).comp (ContinuousLinearMap.fst ℝ ℝ^3 ℝ))) z :=
    (realAdjoint (U := ℝ^3) (E := ℝ^3)).hasFDerivAt.comp z hX
  have hp := hA.clm_apply hq.hasFDerivAt
  have hzero : curlLinear
      ((((realAdjoint (U := ℝ^3) (E := ℝ^3)).comp
        ((fderiv ℝ (fderiv ℝ Ξ) z.1).comp (ContinuousLinearMap.fst ℝ ℝ^3 ℝ))).flip (q z)).comp
          (Euler.GraphPullback.liftedDirection κ m)) = 0 := by
    ext i
    simp only [curlLinear_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, Euler.GraphPullback.liftedDirection_apply,
      ContinuousLinearMap.coe_fst', realAdjoint_apply, PiLp.zero_apply]
    change
      ((fderiv ℝ (fderiv ℝ Ξ) z.1 (κ • EuclideanSpace.single (i + 1) 1)).adjoint (q z)) (i + 2) -
      ((fderiv ℝ (fderiv ℝ Ξ) z.1 (κ • EuclideanSpace.single (i + 2) 1)).adjoint (q z)) (i + 1) = 0
    rw [adjoint_apply_coordinate, adjoint_apply_coordinate]
    simp only [map_smul, smul_apply, real_inner_smul_left]
    have hs := ((hΞ.contDiffAt (x := z.1)).isSymmSndFDerivAt (n := 2) (by simp)).eq
      (EuclideanSpace.single (i + 1) 1) (EuclideanSpace.single (i + 2) 1)
    rw [hs, sub_self]
  change curlLinear ((fderiv ℝ (fun w : LiftTangent ↦ (fderiv ℝ Ξ w.1).adjoint (q w)) z).comp
      (Euler.GraphPullback.liftedDirection κ m)) = _
  rw [hp.fderiv, ContinuousLinearMap.add_comp, map_add, hzero, add_zero]
  rfl

/-- With unit determinant, the curl of the pulled-back potential is the inverse Jacobian applied to
the transformed curl. -/
private theorem covering_piola_curl (κ : ℝ) (m : ℝ^3) (Ξ : ℝ^3 → ℝ^3)
    (q : LiftTangent → ℝ^3) (hΞ : ContDiff ℝ 2 Ξ) (z : LiftTangent)
    (F : ℝ^3 ≃L[ℝ] ℝ^3) (hF : fderiv ℝ Ξ z.1 = F.toContinuousLinearMap)
    (hdet : (operatorMatrix F.toContinuousLinearMap).det = 1)
    (hq : DifferentiableAt ℝ q z) :
    F.symm (curlLinear ((fderiv ℝ q z).comp
      ((Euler.GraphPullback.liftedDirection κ m).comp F.symm.toContinuousLinearMap))) =
      coveringCurl κ m (coveringPullbackCovector Ξ q) z := by
  rw [coveringCurl_pullback κ m Ξ q hΞ z hq, hF]
  exact (curlLinear_piola F hdet
    ((fderiv ℝ q z).comp (Euler.GraphPullback.liftedDirection κ m))).symm

variable (period : ℝ)

/-- The pulled-back potential on the periodic cylinder. -/
def liftedPullbackCovector (Ξ : ℝ^3 → ℝ^3) (Q : LiftDomain period → ℝ^3)
    (x : LiftDomain period) : ℝ^3 :=
  (fderiv ℝ Ξ x.1).adjoint (Q x)

/-- The lifted curl taken in the directions transported by `F⁻¹`. -/
@[expose] def transformedLiftedCurl (κ : ℝ) (m : ℝ^3)
    (F : ℝ^3 → ℝ^3 ≃L[ℝ] ℝ^3) (Q : LiftDomain period → ℝ^3)
    (x : LiftDomain period) : ℝ^3 :=
  curlLinear ((fieldFDeriv period Q x).comp
    ((Euler.GraphPullback.liftedDirection κ m).comp (F x.1).symm.toContinuousLinearMap))

/-- The local chart of the pulled-back potential is the pullback of the local chart. -/
private theorem localFieldLift_pullbackCovector (Ξ : ℝ^3 → ℝ^3)
    (Q : LiftDomain period → ℝ^3) (x : LiftDomain period) :
    localFieldLift period (liftedPullbackCovector period Ξ Q) x =
      coveringPullbackCovector (fun y ↦ Ξ (x.1 + y)) (localFieldLift period Q x) := by
  funext z
  simp only [localFieldLift, liftedPullbackCovector, coveringPullbackCovector,
    fderiv_comp_add_left]

/-- The Piola curl identity on the periodic cylinder, with the scaled lifted directions. -/
theorem lifted_piola_curl (κ : ℝ) (m : ℝ^3) (Ξ : ℝ^3 → ℝ^3)
    (Q : LiftDomain period → ℝ^3) (hΞ : ContDiff ℝ 2 Ξ)
    (F : ℝ^3 → ℝ^3 ≃L[ℝ] ℝ^3)
    (hF : ∀ y, fderiv ℝ Ξ y = (F y).toContinuousLinearMap)
    (hdet : ∀ y, (operatorMatrix (F y).toContinuousLinearMap).det = 1)
    (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) (x : LiftDomain period) :
    (F x.1).symm (transformedLiftedCurl period κ m F Q x) =
      liftedCurl period κ m (liftedPullbackCovector period Ξ Q) x := by
  have hshift : ContDiff ℝ 2 (fun y ↦ Ξ (x.1 + y)) :=
    hΞ.comp (contDiff_const.add contDiff_id)
  have hF0 : fderiv ℝ (fun y ↦ Ξ (x.1 + y)) (0 : LiftTangent).1 =
      (F x.1).toContinuousLinearMap := by
    simpa only [fderiv_comp_add_left, Prod.fst_zero, add_zero] using hF x.1
  have he := covering_piola_curl κ m (fun y ↦ Ξ (x.1 + y))
    (localFieldLift period Q x) hshift 0 (F x.1) hF0 (hdet x.1)
    (((hQ x).differentiable (by simp)).differentiableAt)
  simpa only [transformedLiftedCurl, liftedCurl, fieldFDeriv, coveringCurl,
    ← localFieldLift_pullbackCovector period Ξ Q x] using he

/-- The pulled-back potential is smooth when the map and the potential are. -/
theorem liftedPullbackCovector_smooth (Ξ : ℝ^3 → ℝ^3)
    (Q : LiftDomain period → ℝ^3) (hΞ : ContDiff ℝ ∞ Ξ)
    (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (liftedPullbackCovector period Ξ Q) x) := by
  change ContDiff ℝ ∞ (fun z : LiftTangent ↦
    (fderiv ℝ Ξ (x.1 + z.1)).adjoint (localFieldLift period Q x z))
  exact ((realAdjoint (U := ℝ^3) (E := ℝ^3)).contDiff.comp
    ((hΞ.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_const.add contDiff_fst))).clm_apply (hQ x)

/-- The pulled-back potential has compact support when the potential does. -/
theorem liftedPullbackCovector_compact (Ξ : ℝ^3 → ℝ^3)
    (Q : LiftDomain period → ℝ^3) (hc : HasCompactSupport Q) :
    HasCompactSupport (liftedPullbackCovector period Ξ Q) := by
  apply hc.mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support, not_not] at hx ⊢
  simp only [liftedPullbackCovector, hx, map_zero]

variable [Fact (0 < period)]

/-- The `L²` realization of the lifted curl of the pulled-back potential. -/
@[expose] def piolaLiftedCurlLp (κ : ℝ) (m : ℝ^3) (Ξ : ℝ^3 → ℝ^3)
    (Q : LiftDomain period → ℝ^3) (hΞ : ContDiff ℝ ∞ Ξ)
    (hc : HasCompactSupport Q) (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) :
    LiftL2 period :=
  liftedCurlLp period κ m (liftedPullbackCovector period Ξ Q)
    (liftedPullbackCovector_compact period Ξ Q hc)
    (liftedPullbackCovector_smooth period Ξ Q hΞ hQ)

/-- The lifted curl of the pulled-back potential lies in the closed divergence-free space. -/
theorem piolaLiftedCurlLp_mem (κ : ℝ) (m : ℝ^3) (Ξ : ℝ^3 → ℝ^3)
    (Q : LiftDomain period → ℝ^3) (hΞ : ContDiff ℝ ∞ Ξ)
    (hc : HasCompactSupport Q) (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) :
    piolaLiftedCurlLp period κ m Ξ Q hΞ hc hQ ∈ divergenceFreeSpace period κ m :=
  liftedCurlLp_mem period κ m (liftedPullbackCovector period Ξ Q)
    (liftedPullbackCovector_compact period Ξ Q hc)
    (liftedPullbackCovector_smooth period Ξ Q hΞ hQ)

end Euler.PacketPiola
