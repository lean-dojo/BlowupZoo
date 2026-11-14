/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Corrector.Basic
import Euler.Analysis.Cylinder.SlowCurl.Weight
import Euler.Analysis.Cylinder.Potential.TimeWeight

/-!
# Bounds for the angular potential and its slow curl

These are same-radius estimates for `Q_A` and `C_A` of Lemma 3.2(b), divided by a positive time
profile. They apply to any path with a smooth translation orbit and the stated block bounds. The
time expressions are Leibniz sums, so no time differentiability is needed to estimate them.

## Main results

* `Data.potentialPath_normalized_bound`, `Data.potentialTimePath_normalized_bound`: bounds for
  `Q_A` and its time derivative at the input radius and shift.
* `Data.correctorPath_normalized_bound`, `Data.correctorTimePath_normalized_bound`: bounds for
  `C_A` and its time derivative at the input radius with one more shift.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider.Data

open Set Euler.LiftedGradientSpace Euler.MeanCoefficients Euler.Gevrey Euler.CylinderSobolev
  Euler.ParameterWordGevrey Euler.LpCylinderTranslation Euler.ContinuousTimeWeight
open Euler.CylinderPotential (potentialPath potentialPath_orbit)
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U) (v vTime : C(Icc (0 : ℝ) D.T, LiftL2 P))
  (hv : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a v))
  (hvTime : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a vTime))
  (g : C(Icc (0 : ℝ) D.T, ℝ)) (hg : ∀ t, 0 < g t)
  (q : ℕ) (Rc C R A : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hA : 0 ≤ A)
  (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R) (d : ℕ)
  (hbA : ∀ n, block standardDirection q
    (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg v)) n 0 ≤
      A * majorant R d n)
  (hbAt : ∀ n, block standardDirection q
    (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg vTime)) n 0 ≤
      A * majorant R d n)
  (hbK : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialCoefficientPath) a‖ ≤
    C * majorant Rc 0 n)
  (hbKt : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialDerivative) a‖ ≤
    C * majorant Rc 0 n)
  (hbI : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤
        C * majorant Rc 0 n)
  (hbIt : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.inverseDerivative) a‖ ≤
    C * majorant Rc 0 n)

include hv hRc hA hR hbA hbK in
/-- Angular integration and multiplication by the potential coefficient preserve the radius. -/
theorem potentialPath_normalized_bound (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent ↦ pathTranslate P a
        (normalize g hg (potentialPath P D.potentialCoefficientPath v))) n 0 ≤
      (3*sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A))*majorant R d n :=
  Euler.CylinderPotential.normalized_potentialPath_block_bound P g v
    D.potentialCoefficientPath hg D.potentialCoefficientPath_orbit
    (Euler.CylinderPotential.weighted_orbit P (reciprocal g hg) v hv)
    standardDirection standardDirection_norm_le q Rc C R A hRc hA hR hbK d hbA n

include hv hvTime hRc hA hR hbA hbAt hbK hbKt in
/-- The two potential Leibniz terms obey the same radius bound with twice the amplitude. -/
private theorem potentialTimePath_normalized_bound (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg
        (Euler.CylinderPotential.potentialDerivative P D.T
          D.potentialCoefficientPath D.potentialDerivative v vTime))) n 0 ≤
      (6*sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A))*majorant R d n :=
  Euler.CylinderPotential.normalized_potentialDerivative_block_bound P D.T
    D.potentialCoefficientPath D.potentialDerivative
    D.potentialCoefficientPath_orbit D.potentialDerivative_orbit v vTime hv hvTime
    g hg standardDirection standardDirection_norm_le q Rc C R A hRc hA hR hbK hbKt d hbA hbAt n

include hv hRc hC hA hR hbA hbK hbI in
/-- Taking the slow curl costs one majorant derivative and a second coefficient amplitude. -/
theorem correctorPath_normalized_bound (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg
        (Euler.CylinderSlowCurl.path P D.FInv.field
          (potentialPath P D.potentialCoefficientPath v)))) n 0 ≤
      (27*(sobolevCoefficientAmplitude (Fin 4) q Rc C)^2*(P*A))*majorant R (d+1) n := by
  have hp : 0 ≤ P := (Fact.out : 0 < P).le
  have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q Rc C hRc hC
  have h := Euler.CylinderSlowCurl.normalized_path_block_bound P g D.FInv.field
    (potentialPath P D.potentialCoefficientPath v)
    (potentialPath_orbit P D.potentialCoefficientPath D.potentialCoefficientPath_orbit v hv)
    hg D.FInv.translation_contDiff
    q Rc C R (3*sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A)) hRc hC (by positivity) hR hbI d
    (D.potentialPath_normalized_bound v hv g hg q Rc C R A hRc hA hR d hbA hbK) n
  exact h.trans_eq (by ring)

include hv hvTime hRc hC hA hR hbA hbAt hbK hbKt hbI hbIt in
/-- Both slow-curl Leibniz terms fit one common potential amplitude at the original radius. -/
theorem correctorTimePath_normalized_bound (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg
        (Euler.CylinderSlowCurl.derivative P D.T D.FInv.field D.inverseDerivative
          (potentialPath P D.potentialCoefficientPath v)
          (Euler.CylinderPotential.potentialDerivative P D.T
            D.potentialCoefficientPath D.potentialDerivative v vTime))))
        n 0 ≤
      (108*(sobolevCoefficientAmplitude (Fin 4) q Rc C)^2*(P*A))*majorant R (d+1) n := by
  have hp : 0 ≤ P := (Fact.out : 0 < P).le
  have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q Rc C hRc hC
  have hRn : 0 ≤ R := (sobolevCoefficientRadius_nonneg (ι := Fin 4) Rc hRc).trans hR
  -- Use the larger Leibniz amplitude for the undifferentiated potential as well.
  have hQ (j : ℕ) : block standardDirection q
      (fun a : LiftTangent ↦ pathTranslate P a
        (normalize g hg (potentialPath P D.potentialCoefficientPath v))) j 0 ≤
        (6*sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A))*majorant R d j := by
    apply (D.potentialPath_normalized_bound v hv g hg q Rc C R A hRc hA hR d hbA hbK j).trans
    have hn := mul_nonneg
      (show 0 ≤ sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A) by positivity)
      (majorant_nonneg R hRn d j)
    nlinarith
  have h := Euler.CylinderSlowCurl.normalized_derivative_block_bound P D.T g hg
    D.FInv.field D.inverseDerivative
    (potentialPath P D.potentialCoefficientPath v)
    (Euler.CylinderPotential.potentialDerivative P D.T
      D.potentialCoefficientPath D.potentialDerivative v vTime)
    (potentialPath_orbit P D.potentialCoefficientPath D.potentialCoefficientPath_orbit v hv)
    (Euler.CylinderPotential.potentialDerivative_orbit P D.T
      D.potentialCoefficientPath D.potentialDerivative
      D.potentialCoefficientPath_orbit D.potentialDerivative_orbit v vTime hv hvTime)
    D.FInv.translation_contDiff D.inverseDerivative_orbit
    q Rc C R (6*sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A)) hRc hR
    hbI hbIt d hQ
    (D.potentialTimePath_normalized_bound v vTime hv hvTime g hg q Rc C R A
      hRc hA hR d hbA hbAt hbK hbKt) n
  exact h.trans_eq (by ring)

end Euler.TransversePacketProvider.Data
