/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Curl.Classical.PressureCurl
public import Euler.Analysis.Cylinder.Angle.Evolution
public import Euler.Analysis.Cylinder.Lp.Rectangular.Regularity
public import Euler.Packets.Potential.Periodic

/-!
# The periodic vector potential as a cylinder path

`potentialPath P B p` multiplies the angular primitive of `p` by the angle-independent coefficient
`B`. It has a smooth orbit, and for mean-zero `p` its continuous representative is `B` applied to
the classical mean-zero primitive of the point field. With `B = potentialMultiplier m` it is the
periodic potential of the compact Piola construction.

## Main definitions

* `potentialPath`: the vector potential `B · ∂θ⁻¹ p`
* `potentialField`: the continuous representative of the potential at time `t`

## Main results

* `potentialPath_orbit`: the potential path has a smooth orbit
* `potentialPath_ae`: the potential is represented by `B` applied to the representative of the
  primitive
* `potentialField_formula`: for mean-zero `p`, the representative is `B` times the classical angular
  primitive
* `potentialField_source_formula`: with `B = potentialMultiplier m`, the representative is the
  angular potential of the source
* `potentialPath_block_bound`: angular integration and multiplication retain the input radius and
  external shift

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderPotential

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.CylinderSmoothOrbit Euler.LpCylinderTranslation Euler.LpCylinderRectangular
  Euler.CylinderAnglePrimitive Euler.MeanCoefficients Euler.PacketCrossProduct
  Euler.ParameterWordGevrey Euler.Gevrey
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (B : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
  (hB : ContDiff ℝ ∞ (translateCoefficientPath B))
  (p : C(K, LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))

/-- The vector potential `B · ∂θ⁻¹ p`. -/
@[expose] def potentialPath : C(K,LiftL2 P) := fullMultiplierMap P B (pathPrimitive P p)

include hB hp in
/-- The potential path has a smooth orbit. -/
theorem potentialPath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (potentialPath P B p)) :=
  product_orbit_contDiff P B hB (pathPrimitive P p) (pathPrimitive_orbit_contDiff P p hp)

/-- The continuous representative of the potential at time `t`. -/
@[expose] def potentialField (t : K) : LiftDomain P → ℝ^3 :=
  pointField P (potentialPath P B p) (potentialPath_orbit P B hB p hp) t

/-- The potential is represented by `B` applied to the representative of the primitive. -/
private theorem potentialPath_ae (t : K) :
    (potentialPath P B p t : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P]
      fun x ↦ B t x.1
      (pointField P (pathPrimitive P p) (pathPrimitive_orbit_contDiff P p hp) t x) := by
  filter_upwards [Euler.LpOperatorField.full_ae (liftMeasure P) (fieldLift P (B t))
      (pathPrimitive P p t),
    pointField_ae P (pathPrimitive P p) (pathPrimitive_orbit_contDiff P p hp) t] with x hB hp
  exact hB.trans (congrArg (B t x.1) hp)

/-- For mean-zero `p`, the representative is `B` times the classical angular primitive. -/
private theorem potentialField_formula
    (hmean : ∀ t y, (∫ s in (0 : ℝ)..P, pointField P p hp t (y, (s : AddCircle P))) = 0)
    (t : K) (y : ℝ^3) (θ : ℝ) :
    potentialField P B hB p hp t (y,(θ : AddCircle P)) =
      B t y (Euler.AngleMeanZeroPrimitive.primitive P
        (fun s ↦ pointField P p hp t (y,(s : AddCircle P))) θ) := by
  have he : potentialField P B hB p hp t = fun x ↦
      B t x.1 (pointField P (pathPrimitive P p) (pathPrimitive_orbit_contDiff P p hp) t x) := by
    apply Measure.eq_of_ae_eq
      ((pointField_ae P (potentialPath P B p) (potentialPath_orbit P B hB p hp) t).symm.trans
        (potentialPath_ae P B p hp t))
    · exact smoothField_continuous P _ (pointField_smooth P _ _ t)
    · exact ((B t).continuous.comp continuous_fst).clm_apply
        (smoothField_continuous P _ (pointField_smooth P _ _ t))
  rw [he]
  change B t y (pointField P (pathPrimitive P p)
    (pathPrimitive_orbit_contDiff P p hp) t (y,(θ : AddCircle P))) = _
  rw [pointField_primitive_formula P p hp hmean t y θ]

/-- With `B = potentialMultiplier m`, the representative is the angular potential of the source. -/
theorem potentialField_source_formula
    (hmean : ∀ t y, (∫ s in (0 : ℝ)..P, pointField P p hp t (y, (s : AddCircle P))) = 0)
    (m : K → ℝ^3 → ℝ^3) (hBm : ∀ t y, B t y = potentialMultiplier (m t y))
    (t : K) (y : ℝ^3) (θ : ℝ) :
    potentialField P B hB p hp t (y,(θ : AddCircle P)) =
      Euler.PacketAngularPotential.potential P (m t y)
        (fun s ↦ pointField P p hp t (y,(s : AddCircle P))) θ := by
  rw [potentialField_formula P B hB p hp hmean t y θ, hBm]
  exact Euler.AngleMeanZeroPrimitive.primitive_map _ P _
    ((smoothField_continuous P _ (pointField_smooth P p hp t)).comp
      (continuous_const.prodMk (AddCircle.continuous_mk' P))) θ

include hB hp in
/-- Angular integration and multiplication retain the input radius and external shift. -/
theorem potentialPath_block_bound {ι : Type*} [Fintype ι]
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (Rc C R D : ℝ) (hRc : 0 ≤ Rc) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbB : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath B) a‖ ≤ C * majorant Rc 0 n)
    (d : ℕ) (hbp : ∀ n, block directions q (fun a : LiftTangent ↦ pathTranslate P a p) n 0 ≤
      D*majorant R d n) (n : ℕ) :
    block directions q (fun a : LiftTangent ↦ pathTranslate P a (potentialPath P B p)) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C*(P*D))*majorant R d n := by
  have hC : 0 ≤ C := by
    have h := hbB 0 0
    rw [show majorant Rc 0 0 = 1 by simp [majorant], mul_one] at h
    exact (norm_nonneg _).trans h
  apply product_orbit_block_bound P B hB directions hd q (pathPrimitive P p)
    (pathPrimitive_orbit_contDiff P p hp) Rc C R (P*D) hRc hC
    (mul_nonneg (le_of_lt (Fact.out : 0 < P)) hD) hR hbB d _ n
  intro j
  have h := pathPrimitive_block_bound P directions q
    (fun a : LiftTangent ↦ pathTranslate P a p) hp j 0
  simp only [pathPrimitive_translation] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (hbp j) (le_of_lt (Fact.out : 0 < P))).trans_eq
    (mul_assoc P D _).symm)

end Euler.CylinderPotential
