/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Energy.Coordinates.GraphPullback
public import Core.Calculus.SpatialCurl
public import Euler.Analysis.Cylinder.Lifted.Curl

/-!
# The lifted curl

Incompressibility of the lifted velocity is expressed through the constant derivatives
`Dᵢ = κ∂_{yᵢ} + (m₀)ᵢ∂_θ` of (3.46). `liftedCurl` is the curl `D × Q` on the periodic cylinder.
Its components are differences of lifted derivatives of the components of `Q`. For a compactly
supported smooth potential the curl is therefore a finite sum of scalar curl tests, which places
it in the closed divergence-free `L²` space used by the correction.

## Main definitions

* `Euler.PacketPiola.liftedCurl`: the curl `D × Q` in the lifted directions.
* `Euler.PacketPiola.liftedCurlLp`: its `L²` realization for a compact smooth potential.

## Main results

* `Euler.PacketPiola.liftedCurl_eq_tests`: the lifted curl is a sum of scalar curl tests.
* `Euler.PacketPiola.liftedCurlLp_mem`: the lifted curl lies in the divergence-free space.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section


namespace Euler.PacketPiola

open MeasureTheory InnerProductSpace
  Euler.LiftedGradientSpace Euler.MetricTransport Euler.TransportDerivatives
  Euler.LiftedWeakDerivative Euler.LiftedCurl
open Core.SpatialCurl (curlLinear curlLinear_apply)
open scoped ContDiff

variable (period : ℝ)

/-- The lifted direction of the `i`th basis vector is `(κeᵢ, (m₀)ᵢ)`. -/
private theorem liftedDirection_coordinate (κ : ℝ) (m : ℝ^3) (i : Fin 3) :
    Euler.GraphPullback.liftedDirection κ m (EuclideanSpace.single i 1) =
      coordinateDirection κ m i := by
  rw [Euler.GraphPullback.liftedDirection_apply]
  simp only [coordinateDirection, EuclideanSpace.inner_single_right, conj_trivial, one_mul]

/-- The curl `D × Q` in the lifted directions. -/
@[expose] def liftedCurl (κ : ℝ) (m : ℝ^3) (Q : LiftDomain period → ℝ^3)
    (x : LiftDomain period) : ℝ^3 :=
  curlLinear ((fieldFDeriv period Q x).comp (Euler.GraphPullback.liftedDirection κ m))

/-- The components of the lifted curl, as differences of lifted derivatives of the components of
`Q`. -/
private theorem liftedCurl_component (κ : ℝ) (m : ℝ^3) (Q : LiftDomain period → ℝ^3)
    (x : LiftDomain period) (i : Fin 3) :
    liftedCurl period κ m Q x i =
      (fieldDerivative period (coordinateDirection κ m (i + 1)) Q x) (i + 2) -
      (fieldDerivative period (coordinateDirection κ m (i + 2)) Q x) (i + 1) := by
  simp only [liftedCurl, curlLinear_apply, ContinuousLinearMap.comp_apply,
      liftedDirection_coordinate]
  rfl

/-- The components of a smooth lifted field are smooth. -/
private theorem component_smooth (Q : LiftDomain period → ℝ^3)
    (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) (i : Fin 3) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (fun y ↦ Q y i) x) :=
  (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).contDiff.comp (hQ x)

/-- The components of the lifted curl, written with scalar lifted derivatives. -/
private theorem liftedCurl_component_scalar (κ : ℝ) (m : ℝ^3) (Q : LiftDomain period → ℝ^3)
    (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) (x : LiftDomain period) (i : Fin 3) :
    liftedCurl period κ m Q x i =
      fieldDerivative period (coordinateDirection κ m (i + 1)) (fun y ↦ Q y (i + 2)) x -
      fieldDerivative period (coordinateDirection κ m (i + 2)) (fun y ↦ Q y (i + 1)) x := by
  rw [liftedCurl_component]
  congr 1
  · exact (fieldDerivative_linear period (EuclideanSpace.proj (i + 2)) Q hQ _ x).symm
  · exact (fieldDerivative_linear period (EuclideanSpace.proj (i + 1)) Q hQ _ x).symm

/-- The lifted curl is a finite sum of antisymmetric scalar curl tests. -/
private theorem liftedCurl_eq_tests (κ : ℝ) (m : ℝ^3) (Q : LiftDomain period → ℝ^3)
    (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) :
    liftedCurl period κ m Q = fun x ↦
      curlTest period κ m 0 1 (fun y ↦ Q y 2) x +
      curlTest period κ m 1 2 (fun y ↦ Q y 0) x +
      curlTest period κ m 2 0 (fun y ↦ Q y 1) x := by
  funext x
  ext i
  rw [liftedCurl_component_scalar period κ m Q hQ]
  fin_cases i <;>
    norm_num [curlTest, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      EuclideanSpace.single, Pi.single_apply, Fin.add_def, Fin.ext_iff]
  · rfl
  · change
      fieldDerivative period (coordinateDirection κ m 2) (fun y ↦ Q y 0) x -
        fieldDerivative period (coordinateDirection κ m 0) (fun y ↦ Q y 2) x =
      -fieldDerivative period (coordinateDirection κ m 0) (fun y ↦ Q y 2) x +
        fieldDerivative period (coordinateDirection κ m 2) (fun y ↦ Q y 0) x
    ring
  · change
      fieldDerivative period (coordinateDirection κ m 0) (fun y ↦ Q y 1) x -
        fieldDerivative period (coordinateDirection κ m 1) (fun y ↦ Q y 0) x =
      -fieldDerivative period (coordinateDirection κ m 1) (fun y ↦ Q y 0) x +
        fieldDerivative period (coordinateDirection κ m 0) (fun y ↦ Q y 1) x
    ring

/-- The components of a compactly supported field are compactly supported. -/
private theorem component_compact (Q : LiftDomain period → ℝ^3) (hQ : HasCompactSupport Q)
    (i : Fin 3) : HasCompactSupport (fun x ↦ Q x i) :=
  hQ.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_comp_subset (g := fun v : ℝ^3 ↦ v i) rfl Q)

variable [Fact (0 < period)]

/-- The lifted curl of a compact smooth potential as an element of the cylinder `L²` space. -/
def liftedCurlLp (κ : ℝ) (m : ℝ^3) (Q : LiftDomain period → ℝ^3)
    (hc : HasCompactSupport Q) (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) :
    LiftL2 period :=
  curlTestLp period κ m 0 1 (fun y ↦ Q y 2) (component_compact period Q hc 2)
      (component_smooth period Q hQ 2) +
  curlTestLp period κ m 1 2 (fun y ↦ Q y 0) (component_compact period Q hc 0)
      (component_smooth period Q hQ 0) +
  curlTestLp period κ m 2 0 (fun y ↦ Q y 1) (component_compact period Q hc 1)
      (component_smooth period Q hQ 1)

/-- The `L²` lifted curl agrees almost everywhere with the pointwise lifted curl. -/
theorem liftedCurlLp_ae (κ : ℝ) (m : ℝ^3) (Q : LiftDomain period → ℝ^3)
    (hc : HasCompactSupport Q) (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) :
    (liftedCurlLp period κ m Q hc hQ : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
      liftedCurl period κ m Q := by
  let a :=
      curlTestLp period κ m 0 1 (fun y ↦ Q y 2) (component_compact period Q hc 2)
          (component_smooth period Q hQ 2)
  let b :=
      curlTestLp period κ m 1 2 (fun y ↦ Q y 0) (component_compact period Q hc 0)
          (component_smooth period Q hQ 0)
  let c :=
      curlTestLp period κ m 2 0 (fun y ↦ Q y 1) (component_compact period Q hc 1)
          (component_smooth period Q hQ 1)
  filter_upwards [Lp.coeFn_add (a + b) c, Lp.coeFn_add a b,
    curlTestLp_ae period κ m 0 1 (fun y ↦ Q y 2) (component_compact period Q hc 2)
        (component_smooth period Q hQ 2),
    curlTestLp_ae period κ m 1 2 (fun y ↦ Q y 0) (component_compact period Q hc 0)
        (component_smooth period Q hQ 0),
    curlTestLp_ae period κ m 2 0 (fun y ↦ Q y 1) (component_compact period Q hc 1)
        (component_smooth period Q hQ 1)]
    with x habc hab ha hb hc'
  change (a + b + c) x = _
  change (a + b + c) x = (a + b) x + c x at habc
  change (a + b) x = a x + b x at hab
  rw [habc, hab, ha, hb, hc', liftedCurl_eq_tests period κ m Q hQ]

/-- Lifted curls of compact smooth potentials lie in the closed divergence-free space used by the
correction. -/
theorem liftedCurlLp_mem (κ : ℝ) (m : ℝ^3) (Q : LiftDomain period → ℝ^3)
    (hc : HasCompactSupport Q) (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) :
    liftedCurlLp period κ m Q hc hQ ∈ divergenceFreeSpace period κ m := by
  intro p hp
  simp only [liftedCurlLp, inner_add_right]
  rw [gradient_curl_pairing period κ m 0 1 _ _ _ hp,
    gradient_curl_pairing period κ m 1 2 _ _ _ hp,
    gradient_curl_pairing period κ m 2 0 _ _ _ hp]
  ring

end Euler.PacketPiola
