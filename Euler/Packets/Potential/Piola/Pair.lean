/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import Euler.Packets.Lifted.Piola
public import Euler.Packets.Potential.Angular

/-!
# The fast and slow parts of the packet curl

A packet velocity is the Piola curl of a vector potential `Q` on the lifted
cylinder. The lifted derivative splits into a slow spatial part and an
angular part, and the angular part is the cross product with `F⁻ᵀ m₀`. When
`∂θ Q` is the angular primitive of a tangential field `A`, that cross
product returns `A` itself, so the curl is the pair `A + κ C` with `C` the
slow curl. Weighting by `κ^p` gives the summand `κ^p A_p + κ^{p+1} C_p` of
(3.34), realized as a divergence-free element of the lifted L² space.

## Main definitions

* `coveringPotential`: the angular primitive at each label of the covering space.
* `liftedSlowCurl`: the slow curl on the periodic cylinder.
* `piolaPairLp`: the weighted pair `κ^p (A + κ C)` in the lifted `L²` space.

## Main results

* `curl_lifted_split`: the lifted derivative splits into a slow and an angular part.
* `lifted_pair_piola`: the pair `F⁻¹(A + κ C)` is the Piola curl of the pulled back potential.
* `weighted_lifted_pair_piola`: the same for the weighted pair of (3.34).
* `piolaPairLp_mem`: the weighted pair is divergence free.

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
  Euler.TransportDerivatives Euler.LiftedWeakDerivative Euler.PacketCrossProduct
  Euler.PacketAngularPotential
open Core.SpatialCurl (curlLinear curlLinear_apply)
open scoped ContDiff

/-- The curl of a rank-one matrix `a bᵀ` is `b × a`. -/
theorem curlLinear_rankOne (a b : ℝ^3) :
    curlLinear (rankOne ℝ a b) = cross b a := by
  ext i
  fin_cases i <;>
    simp [curlLinear_apply, rankOne_apply, EuclideanSpace.inner_single_right,
      cross, cross_apply]

/-- The four-dimensional derivative splits into its slow part and the angular cross product `Gᵀ m ×
L(0, 1)`. -/
private theorem curl_lifted_split (κ : ℝ) (m : ℝ^3) (L : LiftTangent →L[ℝ] ℝ^3)
    (G : ℝ^3 →L[ℝ] ℝ^3) :
    curlLinear (L.comp ((Euler.GraphPullback.liftedDirection κ m).comp G)) =
      κ • curlLinear (L.comp ((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).comp G)) +
        cross (G.adjoint m) (L (0, 1)) := by
  have he : L.comp ((Euler.GraphPullback.liftedDirection κ m).comp G) =
      κ • (L.comp ((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).comp G)) +
        rankOne ℝ (L (0, 1)) (G.adjoint m) := by
    apply ContinuousLinearMap.ext
    intro v
    change L (κ • G v, ⟪m, G v⟫_ℝ) =
      κ • L (G v, 0) + ⟪G.adjoint m, v⟫_ℝ • L (0, 1)
    rw [G.adjoint_inner_left]
    have hv : (κ • G v, ⟪m, G v⟫_ℝ) =
        κ • (G v, (0 : ℝ)) + ⟪m, G v⟫_ℝ • ((0 : ℝ^3), (1 : ℝ)) := by norm_num
    rw [hv, map_add, map_smul, map_smul]
  rw [he, map_add, map_smul, curlLinear_rankOne]

/-- The angular vector potential on the covering space `ℝ^3 × ℝ`: at the label `z.1`, the
`potential` of `θ ↦ A (z.1, θ)` with normal `m z.1`, evaluated at the angle `z.2`. -/
@[expose] def coveringPotential (P : ℝ) (m : ℝ^3 → ℝ^3) (A : LiftTangent → ℝ^3)
    (z : LiftTangent) : ℝ^3 :=
  potential P (m z.1) (fun θ ↦ A (z.1, θ)) z.2

/-- The angle derivative of the covering potential is the potential multiplier applied to `A`. -/
theorem coveringPotential_angle_derivative (P : ℝ) (m : ℝ^3 → ℝ^3)
    (A : LiftTangent → ℝ^3) (z : LiftTangent)
    (hA : Continuous (fun θ ↦ A (z.1, θ)))
    (hq : DifferentiableAt ℝ (coveringPotential P m A) z) :
    fderiv ℝ (coveringPotential P m A) z (0, 1) =
      potentialMultiplier (m z.1) (A z) := by
  have hline : HasDerivAt (fun θ ↦ coveringPotential P m A (z.1, θ))
      (fderiv ℝ (coveringPotential P m A) z (0, 1)) z.2 :=
    by
      have hh : HasFDerivAt (coveringPotential P m A)
          (fderiv ℝ (coveringPotential P m A) z) (z.1, z.2) := hq.hasFDerivAt
      simpa only [Function.comp_def, id_eq] using hh.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  exact hline.unique (potential_hasDerivAt P (m z.1) (fun θ ↦ A (z.1, θ)) hA z.2)

variable (period : ℝ)

/-- The slow curl on the periodic cylinder, the spatial curl of `Q` pulled
back by `F⁻¹`. -/
@[expose] def liftedSlowCurl (F : ℝ^3 → ℝ^3 ≃L[ℝ] ℝ^3) (Q : LiftDomain period → ℝ^3)
    (x : LiftDomain period) : ℝ^3 :=
  curlLinear ((fieldFDeriv period Q x).comp
    ((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).comp (F x.1).symm.toContinuousLinearMap))

/-- On the cylinder, the transformed curl is `κ` times the slow curl plus
`F⁻ᵀ m₀ × ∂θ Q`. -/
private theorem transformedLiftedCurl_split (κ : ℝ) (m₀ : ℝ^3)
    (F : ℝ^3 → ℝ^3 ≃L[ℝ] ℝ^3) (Q : LiftDomain period → ℝ^3)
    (x : LiftDomain period) :
    transformedLiftedCurl period κ m₀ F Q x =
      κ • liftedSlowCurl period F Q x +
        cross ((F x.1).symm.toContinuousLinearMap.adjoint m₀)
          (fieldDerivative period (0, 1) Q x) :=
  curl_lifted_split κ m₀ (fieldFDeriv period Q x) (F x.1).symm.toContinuousLinearMap

/-- On the cylinder, the pair `F⁻¹(A + κ C)` is the Piola curl of the pulled back potential `Q`,
given only the angular derivative formula for `Q`. -/
private theorem lifted_pair_piola (κ : ℝ) (m₀ : ℝ^3) (Ξ : ℝ^3 → ℝ^3)
    (A Q : LiftDomain period → ℝ^3) (hΞ : ContDiff ℝ 2 Ξ)
    (F : ℝ^3 → ℝ^3 ≃L[ℝ] ℝ^3)
    (hF : ∀ y, fderiv ℝ Ξ y = (F y).toContinuousLinearMap)
    (hdet : ∀ y, (operatorMatrix (F y).toContinuousLinearMap).det = 1)
    (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) (x : LiftDomain period)
    (hm : (F x.1).symm.toContinuousLinearMap.adjoint m₀ ≠ 0)
    (htan : ⟪(F x.1).symm.toContinuousLinearMap.adjoint m₀, A x⟫_ℝ = 0)
    (hangle : fieldDerivative period (0, 1) Q x =
      potentialMultiplier ((F x.1).symm.toContinuousLinearMap.adjoint m₀) (A x)) :
    (F x.1).symm (A x + κ • liftedSlowCurl period F Q x) =
      liftedCurl period κ m₀ (liftedPullbackCovector period Ξ Q) x := by
  have hp := lifted_piola_curl period κ m₀ Ξ Q hΞ F hF hdet hQ x
  rw [transformedLiftedCurl_split, hangle, cross_potentialMultiplier _ _ hm htan] at hp
  simpa only [add_comm] using hp

/-- The weighted pair `κ^p A + κ^{p+1} C` of (3.34), keeping the corrector term. -/
private theorem weighted_lifted_pair_piola (κ : ℝ) (m₀ : ℝ^3) (Ξ : ℝ^3 → ℝ^3)
    (A Q : LiftDomain period → ℝ^3) (hΞ : ContDiff ℝ 2 Ξ)
    (F : ℝ^3 → ℝ^3 ≃L[ℝ] ℝ^3)
    (hF : ∀ y, fderiv ℝ Ξ y = (F y).toContinuousLinearMap)
    (hdet : ∀ y, (operatorMatrix (F y).toContinuousLinearMap).det = 1)
    (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) (x : LiftDomain period)
    (hm : (F x.1).symm.toContinuousLinearMap.adjoint m₀ ≠ 0)
    (htan : ⟪(F x.1).symm.toContinuousLinearMap.adjoint m₀, A x⟫_ℝ = 0)
    (hangle : fieldDerivative period (0, 1) Q x =
      potentialMultiplier ((F x.1).symm.toContinuousLinearMap.adjoint m₀) (A x)) (p : ℕ) :
    (F x.1).symm (κ ^ p • A x + κ ^ (p + 1) • liftedSlowCurl period F Q x) =
      κ ^ p • liftedCurl period κ m₀ (liftedPullbackCovector period Ξ Q) x := by
  have he : κ ^ p • A x + κ ^ (p + 1) • liftedSlowCurl period F Q x =
      κ ^ p • (A x + κ • liftedSlowCurl period F Q x) := by
    rw [smul_add, smul_smul, pow_succ]
  rw [he, map_smul, lifted_pair_piola period κ m₀ Ξ A Q hΞ F hF hdet hQ x hm htan hangle]

variable [Fact (0 < period)]

/-- The weighted pair `κ^p (A + κ C)` as an element of the lifted L² space,
given by the Piola curl of the pulled back potential. -/
@[expose] def piolaPairLp (κ : ℝ) (m₀ : ℝ^3) (Ξ : ℝ^3 → ℝ^3)
    (Q : LiftDomain period → ℝ^3) (hΞ : ContDiff ℝ ∞ Ξ)
    (hc : HasCompactSupport Q) (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) (p : ℕ) :
    LiftL2 period := κ ^ p • piolaLiftedCurlLp period κ m₀ Ξ Q hΞ hc hQ

/-- The weighted pair lies in the divergence-free subspace. -/
theorem piolaPairLp_mem (κ : ℝ) (m₀ : ℝ^3) (Ξ : ℝ^3 → ℝ^3)
    (Q : LiftDomain period → ℝ^3) (hΞ : ContDiff ℝ ∞ Ξ)
    (hc : HasCompactSupport Q) (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) (p : ℕ) :
    piolaPairLp period κ m₀ Ξ Q hΞ hc hQ p ∈ divergenceFreeSpace period κ m₀ :=
  (divergenceFreeSpace period κ m₀).smul_mem (κ ^ p)
    (piolaLiftedCurlLp_mem period κ m₀ Ξ Q hΞ hc hQ)

/-- Almost everywhere, the L² pair equals `F⁻¹(κ^p A + κ^{p+1} C)` with `C`
the slow curl of the potential. -/
theorem piolaPairLp_ae (κ : ℝ) (m₀ : ℝ^3) (Ξ : ℝ^3 → ℝ^3)
    (A Q : LiftDomain period → ℝ^3) (hΞ : ContDiff ℝ ∞ Ξ)
    (hc : HasCompactSupport Q) (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x))
    (F : ℝ^3 → ℝ^3 ≃L[ℝ] ℝ^3)
    (hF : ∀ y, fderiv ℝ Ξ y = (F y).toContinuousLinearMap)
    (hdet : ∀ y, (operatorMatrix (F y).toContinuousLinearMap).det = 1)
    (hm : ∀ x, (F x).symm.toContinuousLinearMap.adjoint m₀ ≠ 0)
    (htan : ∀ x, ⟪(F x.1).symm.toContinuousLinearMap.adjoint m₀, A x⟫_ℝ = 0)
    (hangle : ∀ x, fieldDerivative period (0, 1) Q x =
      potentialMultiplier ((F x.1).symm.toContinuousLinearMap.adjoint m₀) (A x)) (p : ℕ) :
    (piolaPairLp period κ m₀ Ξ Q hΞ hc hQ p : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
      fun x ↦ (F x.1).symm (κ ^ p • A x + κ ^ (p + 1) • liftedSlowCurl period F Q x) := by
  filter_upwards [Lp.coeFn_smul (κ ^ p) (piolaLiftedCurlLp period κ m₀ Ξ Q hΞ hc hQ),
    liftedCurlLp_ae period κ m₀ (liftedPullbackCovector period Ξ Q)
      (liftedPullbackCovector_compact period Ξ Q hc)
      (liftedPullbackCovector_smooth period Ξ Q hΞ hQ)] with x hs hx
  calc
    piolaPairLp period κ m₀ Ξ Q hΞ hc hQ p x =
        κ ^ p • piolaLiftedCurlLp period κ m₀ Ξ Q hΞ hc hQ x := hs
    _ = κ ^ p • liftedCurl period κ m₀ (liftedPullbackCovector period Ξ Q) x :=
      congrArg (fun v : ℝ^3 ↦ κ ^ p • v) hx
    _ = (F x.1).symm (κ ^ p • A x + κ ^ (p + 1) • liftedSlowCurl period F Q x) :=
      (weighted_lifted_pair_piola period κ m₀ Ξ A Q (hΞ.of_le (by simp)) F hF hdet hQ x
        (hm x.1) (htan x) (hangle x) p).symm

end Euler.PacketPiola
