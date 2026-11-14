/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Mean.Coefficients.PathJets
import Euler.Transverse.Forward.CoefficientGevrey

public import Euler.Transverse.Source.Normal.Coefficient
public import Euler.Analysis.Cylinder.Lp.NormalBounds
public import Euler.Analysis.Cylinder.Scalar.Primitive

/-!
# Coefficient bounds for the pressure path

The normal inverse is constructed from m, and the angular primitive is the
bounded scalar cylinder operator. The resulting fixed-Hq estimate keeps the
external radius and the shift of its inputs.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.SourceNormalResidualBounds

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.MeanCoefficients
  Euler.LpCylinderTranslation Euler.LpCylinderRectangular Euler.SourceNormalCoefficient
  Euler.CylinderScalarPrimitive Euler.ParameterWordGevrey Euler.Gevrey Euler.TimeLpGramGevrey
  Euler.TransverseForwardCoefficientGevrey Euler.OperatorGevreyCalculus
open scoped BoundedContinuousFunction ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K ι : Type*} [TopologicalSpace K] [CompactSpace K] [Fintype ι]
  (M : SmoothTimeField K ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)) (m : SmoothTimeField K ℝ^3 ℝ^3)
  (cm : ℝ) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m.field t x‖ ^ 2)
  (f v : C(K, CylinderL2 P ℝ^3))

/-- The scalar normal residual of the forcing and velocity paths. -/
@[expose] def sourceResidual : C(K,CylinderL2 P ℝ) :=
  normalResidualPath P (normalFunctional m cm hcm hm) M.field f v

/-- The pressure: the angular primitive of the normal residual. -/
@[expose] def sourcePressure : C(K,CylinderL2 P ℝ) :=
  pathPrimitive P (sourceResidual P M m cm hcm hm f v)

/-- The normal residual has a smooth translation orbit. -/
theorem sourceResidual_contDiff
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a f))
    (hv : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a v)) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (sourceResidual P M m cm hcm hm f v)) :=
  normalResidualPath_contDiff P (normalFunctional m cm hcm hm) M.field f v
    (normalFunctional_translation_contDiff m cm hcm hm) M.translation_contDiff hf hv

/-- The pressure has a smooth translation orbit. -/
theorem sourcePressure_contDiff
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a f))
    (hv : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a v)) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (sourcePressure P M m cm hcm hm f v)) :=
  pathPrimitive_orbit_contDiff P _ (sourceResidual_contDiff P M m cm hcm hm f v hf hv)

/-- An explicit fixed-order coefficient polynomial for the pressure source. -/
@[expose] def pressureCost (ι : Type*) [Fintype ι] (q : ℕ) (Ri Cm CM Df Dv : ℝ) : ℝ :=
  3*sobolevCoefficientAmplitude ι q (4*Ri) (3*Ri*Cm)*
    (Df+6*sobolevCoefficientAmplitude ι q (4*Ri) CM*Dv)

/-- Factorial block bound for the normal residual at the radius of the forcing and velocity. -/
private theorem sourceResidual_block_bound
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a f))
    (hv : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a v))
    (Rc Cm CM Ri R Df Dv : ℝ) (hRc : 0 ≤ Rc) (hCm : 0 ≤ Cm) (hCM : 0 ≤ CM)
    (hDf : 0 ≤ Df) (hDv : 0 ≤ Dv) (hRi : 2*gramCost cm Cm 1*(Rc+1) ≤ Ri)
    (hR : sobolevCoefficientRadius ι (4*Ri) ≤ R)
    (hbm : ∀ n t x, ‖iteratedFDeriv ℝ n (m.field t : ℝ^3 → ℝ^3) x‖ ≤ Cm*majorant Rc 0 n)
    (hbM : ∀ n t x, ‖iteratedFDeriv ℝ n (M.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤
      CM * majorant Rc 0 n)
    (d : ℕ)
    (hbf : ∀ n, block directions q (fun a : LiftTangent ↦ pathTranslate P a f) n 0 ≤
      Df * majorant R d n)
    (hbv : ∀ n, block directions q (fun a : LiftTangent ↦ pathTranslate P a v) n 0 ≤
      Dv * majorant R d n)
    (n : ℕ) :
    block directions q
      (fun a : LiftTangent ↦ pathTranslate P a (sourceResidual P M m cm hcm hm f v)) n 0 ≤
      pressureCost ι q Ri Cm CM Df Dv*majorant R d n := by
  obtain ⟨hi,hbase⟩ := inverseRadius_bounds cm Cm Rc Ri hcm hRc hRi
  have hMr (j : ℕ) (a : ℝ^3) :
      ‖iteratedFDeriv ℝ j (translateCoefficientPath M.field) a‖ ≤ CM*majorant (4*Ri) 0 j :=
    (M.norm_iteratedFDeriv_translation_le j _ (mul_nonneg hCM (majorant_nonneg Rc hRc 0 j)) (hbM j)
          a).trans
      (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc (4*Ri) hRc hbase 0 j) hCM)
  exact normalResidualPath_block_bound P (normalFunctional m cm hcm hm) M.field f v directions hd q
    (normalFunctional_translation_contDiff m cm hcm hm) M.translation_contDiff hf hv
    (4*Ri) (3*Ri*Cm) CM R Df Dv (by positivity) (by positivity) hCM hDf hDv hR
    (normalFunctional_translation_bound m cm hcm hm Rc Cm Ri hRc hCm hRi hbm) hMr d hbf hbv n

/-- The normalized angular pressure costs a factor of the period `P`, and keeps the fixed-order
block, external radius and shift of its inputs. -/
theorem sourcePressure_block_bound
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a f))
    (hv : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a v))
    (Rc Cm CM Ri R Df Dv : ℝ) (hRc : 0 ≤ Rc) (hCm : 0 ≤ Cm) (hCM : 0 ≤ CM)
    (hDf : 0 ≤ Df) (hDv : 0 ≤ Dv) (hRi : 2*gramCost cm Cm 1*(Rc+1) ≤ Ri)
    (hR : sobolevCoefficientRadius ι (4*Ri) ≤ R)
    (hbm : ∀ n t x, ‖iteratedFDeriv ℝ n (m.field t : ℝ^3 → ℝ^3) x‖ ≤ Cm*majorant Rc 0 n)
    (hbM : ∀ n t x, ‖iteratedFDeriv ℝ n (M.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤
      CM * majorant Rc 0 n)
    (d : ℕ)
    (hbf : ∀ n, block directions q (fun a : LiftTangent ↦ pathTranslate P a f) n 0 ≤
      Df * majorant R d n)
    (hbv : ∀ n, block directions q (fun a : LiftTangent ↦ pathTranslate P a v) n 0 ≤
      Dv * majorant R d n)
    (n : ℕ) :
    block directions q
      (fun a : LiftTangent ↦ pathTranslate P a (sourcePressure P M m cm hcm hm f v)) n 0 ≤
      (P*pressureCost ι q Ri Cm CM Df Dv)*majorant R d n := by
  have hr := sourceResidual_block_bound P M m cm hcm hm f v directions hd q hf hv
    Rc Cm CM Ri R Df Dv hRc hCm hCM hDf hDv hRi hR hbm hbM d hbf hbv n
  have hp := pathPrimitive_block_le P directions q (sourceResidual P M m cm hcm hm f v)
    (sourceResidual_contDiff P M m cm hcm hm f v hf hv) n 0
  exact hp.trans (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hr (le_of_lt (Fact.out : 0 < P)))

end Euler.SourceNormalResidualBounds
