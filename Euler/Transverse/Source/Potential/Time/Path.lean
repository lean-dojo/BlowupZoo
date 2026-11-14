/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Time.NormalTimeMap

public import Euler.Transverse.Source.Potential.Time.Coefficient
import Euler.Analysis.Gevrey.OperatorGevreyCalculus
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The time derivative of the vector potential

The potential coefficient has the constructed time derivative `potentialTimePath` on the closed
time interval. This path is built from a continuous, translation-smooth normal derivative path,
has a smooth translation orbit and a uniform factorial bound.

## Main definitions

* `columnPath`, `potentialTimePath`

## Main results

* `potentialTimePath_orbit`, `potentialTimePath_bound`, `potentialTimePath_hasDerivWithinAt`

## Implementation notes

The `private local instance` declarations speed up instance search for the bounded-function
spaces.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.SourcePotentialCoefficient

open Set ContinuousLinearMap Euler.MeanCoefficients Euler.PacketCrossProduct
  Euler.VolterraConvolution Euler.LiftedGradientSpace
open scoped ContDiff BoundedContinuousFunction

variable (T : ℝ) (hT : 0 ≤ T)
  (m m₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 ℝ^3)
  (c : ℝ) (hc : 0 < c) (hm : ∀ t y, c ≤ ‖m.field t y‖ ^ 2)

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance

variable (hmt : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : ℝ^3,
  HasDerivWithinAt (fun r ↦ extendPath T hT m.field r y)
    (extendPath T hT m₁.field t y) (Icc (0 : ℝ) T) t)

variable (P : ℝ) [Fact (0 < P)]
  (p f : C(Icc (0 : ℝ) T, LiftL2 P))
  (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

end Euler.SourcePotentialCoefficient

end

/-! ### The potential time path -/

noncomputable section

namespace Euler.SourcePotentialCoefficient

open Set ContinuousLinearMap Euler.MeanCoefficients Euler.SourceNormalCoefficient
  Euler.PacketCrossProduct Euler.OperatorGevreyCalculus Euler.Gevrey Euler.VolterraConvolution
open scoped ContDiff BoundedContinuousFunction

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (ℝ →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup C(K,ℝ^3 →ᵇ ℝ^3) := inferInstance
private local instance : NormedSpace ℝ C(K,ℝ^3 →ᵇ ℝ^3) := inferInstance
private local instance : NormedAddCommGroup C(K,ℝ^3 →ᵇ ℝ →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ C(K,ℝ^3 →ᵇ ℝ →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup NormalField := inferInstance
private local instance : NormedSpace ℝ NormalField := inferInstance
private local instance : NormedAddCommGroup C(K,NormalField) := inferInstance
private local instance : NormedSpace ℝ C(K,NormalField) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup PotentialField := inferInstance
private local instance : NormedSpace ℝ PotentialField := inferInstance
private local instance : NormedAddCommGroup C(K,PotentialField) := inferInstance
private local instance : NormedSpace ℝ C(K,PotentialField) := inferInstance

/-- Pointwise embedding of vectors as one-column operators along a path. -/
@[expose] def columnPath : C(K,ℝ^3 →ᵇ ℝ^3) →L[ℝ] C(K,ℝ^3 →ᵇ ℝ →L[ℝ] ℝ^3) :=
  SmoothTimeField.mapPath (E := ℝ^3)
      (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ^3).toLinearIsometry.toContinuousLinearMap

/-- The column embedding has norm at most one. -/
private theorem norm_columnPath_le : ‖columnPath (K := K)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).mpr
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg A)).mpr
  intro y
  change ‖(ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ^3) (A t y)‖ ≤ ‖A‖
  rw [LinearIsometryEquiv.norm_map]
  exact ((A t).norm_coe_le_norm y).trans (A.norm_coe_le_norm t)

section Coefficient

variable (m : SmoothTimeField K ℝ^3 ℝ^3) (m₁ : C(K, ℝ^3 →ᵇ ℝ^3))
  (c : ℝ) (hc : 0 < c) (hm : ∀ t y, c ≤ ‖m.field t y‖ ^ 2)

/-- The time derivative of the potential coefficient. -/
@[expose] def potentialTimePath : C(K,PotentialField) :=
  potentialPathMap (timeNormalPath (normalFunctional m c hc hm) (columnPath m₁))

include hc hm in
/-- The lower bound `c ≤ ‖m‖²` with `0 < c` keeps the normal field away from zero. -/
private theorem field_ne_zero_of_lower (t : K) (y : ℝ^3) : m.field t y ≠ 0 := by
  intro hz
  have h := hm t y
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  linarith

/-- Pointwise formula for the potential time path. -/
private theorem potentialTimePath_apply (t : K) (y : ℝ^3) :
    potentialTimePath m m₁ c hc hm t y = potentialMultiplierDerivative (m.field t y) (m₁ t y) :=
  normalTimeMap_potential (m.field t y) (m₁ t y) (normalFunctional m c hc hm t y)
    (field_ne_zero_of_lower m c hc hm t y) (normalFunctional_apply m c hc hm t y)

/-- The translation orbit of the potential time path, written through the translated inputs. -/
private theorem potentialTimePath_translation :
    translateCoefficientPath (potentialTimePath m m₁ c hc hm) = fun a ↦
      potentialPathMap (timeNormalPath (translateCoefficientPath (normalFunctional m c hc hm) a)
        (columnPath (translateCoefficientPath m₁ a))) := by rfl

/-- The potential time path has a smooth translation orbit. -/
theorem potentialTimePath_orbit (h₁ : ContDiff ℝ ∞ (translateCoefficientPath m₁)) :
    ContDiff ℝ ∞ (translateCoefficientPath (potentialTimePath m m₁ c hc hm)) := by
  rw [potentialTimePath_translation]
  have hcol := (columnPath (K := K)).contDiff.comp h₁
  have h := timeNormalPath_contDiff _ _ (normalFunctional_translation_contDiff m c hc hm) hcol
  exact (potentialPathMap (K := K)).contDiff.comp h

/-- Factorial bound for the potential time path, with constant `27 C² D`. -/
theorem potentialTimePath_bound (h₁ : ContDiff ℝ ∞ (translateCoefficientPath m₁))
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbN : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath (normalFunctional m c hc hm)) a‖ ≤
      C * majorant R 0 n)
    (hb₁ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath m₁) a‖ ≤ D * majorant R 0 n)
    (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (potentialTimePath m m₁ c hc hm)) a‖ ≤
      (27*C^2*D)*majorant R 0 n := by
  rw [potentialTimePath_translation]
  have hcol := (columnPath (K := K)).contDiff.comp h₁
  have hbcol := contraction_bound (columnPath (K := K)) norm_columnPath_le
    (translateCoefficientPath m₁) h₁ R D hR hD 0 hb₁
  have h := timeNormalPath_contDiff _ _ (normalFunctional_translation_contDiff m c hc hm) hcol
  exact contraction_bound (potentialPathMap (K := K)) norm_potentialPathMap_le _ h
    R (27*C^2*D) hR (by positivity) 0
    (timeNormalPath_bound _ _ (normalFunctional_translation_contDiff m c hc hm)
      hcol R C D hR hC hD hbN hbcol) n a

end Coefficient

section Time

variable (T : ℝ) (hT : 0 ≤ T) (m : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 ℝ^3)
  (m₁ : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ ℝ^3))
  (c : ℝ) (hc : 0 < c) (hm : ∀ t y, c ≤ ‖m.field t y‖ ^ 2)
  (hmt : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : ℝ^3,
    HasDerivWithinAt (fun r ↦ extendPath T hT m.field r y)
      (extendPath T hT m₁ t y) (Icc (0 : ℝ) T) t)

include hmt in
/-- The potential time path is the time derivative of the potential coefficient on the
closed interval. -/
theorem potentialTimePath_hasDerivWithinAt (t : Icc (0 : ℝ) T) (y : ℝ^3) :
    HasDerivWithinAt
      (fun r ↦ extendPath (Y := ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) T hT (potentialCoefficient m c hc hm) r y)
      (potentialTimePath m m₁ c hc hm t y) (Icc (0 : ℝ) T) t := by
  have hn : extendPath T hT m.field t y ≠ 0 :=
    field_ne_zero_of_lower m c hc hm (projIcc 0 T hT t) y
  have h := potentialMultiplier_hasDerivWithinAt (Icc (0 : ℝ) T) t
    (fun r ↦ extendPath T hT m.field r y) (extendPath T hT m₁ t y) (hmt t t.property y) hn
  convert h using 1
  · funext r
    exact potentialCoefficient_apply m c hc hm (projIcc 0 T hT r) y
  · rw [potentialTimePath_apply]
    change potentialMultiplierDerivative (m.field t y) (m₁ t y) =
      potentialMultiplierDerivative (m.field (projIcc 0 T hT t) y) (m₁ (projIcc 0 T hT t) y)
    rw [projIcc_of_mem hT t.property]

end Time
end Euler.SourcePotentialCoefficient

end
