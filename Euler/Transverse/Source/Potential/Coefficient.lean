/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import Euler.Transverse.Source.Normal.Coefficient
public import Euler.Packets.Potential.NormalMap

/-!
# The vector-potential coefficient

The vector-potential multiplier is the image of the normal functional under a pointwise linear
map of norm at most one. It therefore has a smooth translation orbit and the factorial bounds
of the normal coefficient, at the same radius and shift.

## Main definitions

* `potentialPathMap`, `potentialCoefficient`

## Main results

* `potentialCoefficient_translation_contDiff`, `potentialCoefficient_translation_bound`

## Implementation notes

The local instance declarations speed up instance search for the bounded-function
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
  Euler.SourceNormalCoefficient Euler.TimeLpGramGevrey Euler.Gevrey
open scoped BoundedContinuousFunction ContDiff

/-- Bounded continuous fields of linear functionals on ℝ³. -/
abbrev NormalField := ℝ^3 →ᵇ (ℝ^3 →L[ℝ] ℝ)
/-- Bounded continuous fields of operators on ℝ³. -/
abbrev PotentialField := ℝ^3 →ᵇ (ℝ^3 →L[ℝ] ℝ^3)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The canonical uniform normed additive group of bounded normal functionals. -/
public local instance normalFieldNormedAddCommGroup :
    NormedAddCommGroup NormalField := inferInstance
/-- The real normed space of bounded normal functionals. -/
public local instance normalFieldNormedSpace :
    NormedSpace ℝ NormalField := inferInstance
/-- The canonical uniform normed additive group of bounded potential operators. -/
public local instance potentialFieldNormedAddCommGroup :
    NormedAddCommGroup PotentialField := inferInstance
/-- The real normed space of bounded potential operators. -/
public local instance potentialFieldNormedSpace :
    NormedSpace ℝ PotentialField := inferInstance
/-- The uniform normed additive group of compact paths of normal functionals. -/
public local instance normalPathNormedAddCommGroup :
    NormedAddCommGroup C(K,NormalField) := inferInstance
/-- The real normed space of compact paths of normal functionals. -/
public local instance normalPathNormedSpace :
    NormedSpace ℝ C(K,NormalField) := inferInstance
/-- The uniform normed additive group of compact paths of potential operators. -/
public local instance potentialPathNormedAddCommGroup :
    NormedAddCommGroup C(K,PotentialField) := inferInstance
/-- The real normed space of compact paths of potential operators. -/
public local instance potentialPathNormedSpace :
    NormedSpace ℝ C(K,PotentialField) := inferInstance

/-- Pointwise application of the normal-to-potential map along a path. -/
@[expose] def potentialPathMap : C(K,NormalField) →L[ℝ] C(K,PotentialField) :=
  (normalPotentialMap.compLeftContinuousBounded ℝ^3).compLeftContinuous ℝ K

omit [CompactSpace K] in
/-- The path map applies `normalPotentialMap` pointwise. -/
@[simp] theorem potentialPathMap_apply (N : C(K, NormalField)) (t : K) (x : ℝ^3) :
    potentialPathMap N t x = normalPotentialMap (N t x) := by rfl

/-- The path map has norm at most one. -/
theorem norm_potentialPathMap_le : ‖potentialPathMap (K := K)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro N
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg N)).mpr
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg N)).mpr
  intro x
  change ‖normalPotentialMap (N t x)‖ ≤ ‖N‖
  exact (normalPotentialMap.le_of_opNorm_le normalPotentialMap_norm (N t x)).trans
    (by simpa only [one_mul] using ((N t).norm_coe_le_norm x).trans (N.norm_coe_le_norm t))

variable (m : SmoothTimeField K ℝ^3 ℝ^3) (c : ℝ) (hc : 0 < c)
  (hm : ∀ t x, c ≤ ‖m.field t x‖ ^ 2)

/-- The vector-potential multiplier as a path of bounded operator fields. -/
@[expose] def potentialCoefficient : C(K,PotentialField) :=
  potentialPathMap (normalFunctional m c hc hm)

/-- The potential coefficient at `(t, x)` is the potential multiplier of the normal. -/
theorem potentialCoefficient_apply (t : K) (x : ℝ^3) :
    potentialCoefficient m c hc hm t x = potentialMultiplier (m.field t x) :=
  normalPotentialMap_eq (m.field t x) (normalFunctional m c hc hm t x)
    (normalFunctional_apply m c hc hm t x)

/-- Translating the potential coefficient is the path map of the translated normal
functional. -/
private theorem potentialCoefficient_translated (a : ℝ^3) :
    translateCoefficientPath (potentialCoefficient m c hc hm) a =
      potentialPathMap (translateCoefficientPath (normalFunctional m c hc hm) a) := by rfl

/-- The potential coefficient has a smooth translation orbit. -/
theorem potentialCoefficient_translation_contDiff :
    ContDiff ℝ ∞ (translateCoefficientPath (potentialCoefficient m c hc hm)) := by
  have he : translateCoefficientPath (potentialCoefficient m c hc hm) =
      fun a ↦ potentialPathMap (translateCoefficientPath (normalFunctional m c hc hm) a) :=
    funext (potentialCoefficient_translated m c hc hm)
  rw [he]
  exact potentialPathMap.contDiff.comp (normalFunctional_translation_contDiff m c hc hm)

/-- The normal coefficient bounds pass through the contraction `potentialPathMap`, at the same
radius and shift. -/
theorem potentialCoefficient_translation_bound (Rc C Ri : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hRi : 2 * gramCost c C 1 * (Rc + 1) ≤ Ri)
    (hbm : ∀ n t x, ‖iteratedFDeriv ℝ n (m.field t : ℝ^3 → ℝ^3) x‖ ≤ C * majorant Rc 0 n)
    (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (potentialCoefficient m c hc hm)) a‖ ≤
      (3*Ri*C)*majorant (4*Ri) 0 n := by
  have he : translateCoefficientPath (potentialCoefficient m c hc hm) =
      fun a ↦ potentialPathMap (translateCoefficientPath (normalFunctional m c hc hm) a) :=
    funext (potentialCoefficient_translated m c hc hm)
  rw [he]
  have h := (potentialPathMap (K := K)).norm_iteratedFDeriv_comp_left
    ((normalFunctional_translation_contDiff m c hc hm).contDiffAt (x := a)) (n := n) (by simp)
  exact h.trans
      ((mul_le_mul_of_nonneg_right (norm_potentialPathMap_le (K := K)) (norm_nonneg _)).trans
    (by simpa only [one_mul] using
      normalFunctional_translation_bound m c hc hm Rc C Ri hRc hC hRi hbm n a))

end Euler.SourcePotentialCoefficient
