/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.OperatorGevreyCalculus

import Euler.Analysis.Gevrey.Basic
public import Euler.Transverse.Source.Potential.Coefficient

/-!
# The time normal path

The time derivative of the normal functional, written through the normal functional and the
derivative column. It depends smoothly on smooth families of its inputs and has a uniform
factorial bound.

## Main definitions

* `timeNormalPath`

## Main results

* `timeNormalPath_contDiff`, `timeNormalPath_bound`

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

open Set ContinuousLinearMap InnerProductSpace Euler.BoundedFieldCalculus
  Euler.OperatorGevreyCalculus Euler.Gevrey
open scoped BoundedContinuousFunction ContDiff

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The canonical normed additive group of normal functionals on ℝ³. -/
public local instance normalFunctionalOperatorNormedAddCommGroup :
    NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ) := inferInstance
/-- The canonical real normed space of normal functionals on ℝ³. -/
public local instance normalFunctionalOperatorNormedSpace :
    NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ) := inferInstance
/-- The canonical normed additive group of linear column maps from ℝ to ℝ³. -/
public local instance columnOperatorNormedAddCommGroup :
    NormedAddCommGroup (ℝ →L[ℝ] ℝ^3) := inferInstance
/-- The canonical real normed space of linear column maps from ℝ to ℝ³. -/
public local instance columnOperatorNormedSpace :
    NormedSpace ℝ (ℝ →L[ℝ] ℝ^3) := inferInstance
attribute [local instance] normalFieldNormedAddCommGroup
attribute [local instance] normalFieldNormedSpace
/-- The canonical normed additive group of bounded fields of linear columns. -/
public local instance columnFieldNormedAddCommGroup :
    NormedAddCommGroup (ℝ^3 →ᵇ ℝ →L[ℝ] ℝ^3) := inferInstance
/-- The canonical real normed space of bounded fields of linear columns. -/
public local instance columnFieldNormedSpace :
    NormedSpace ℝ (ℝ^3 →ᵇ ℝ →L[ℝ] ℝ^3) := inferInstance
/-- The canonical normed additive group of scalar endomorphisms. -/
public local instance scalarOperatorNormedAddCommGroup :
    NormedAddCommGroup (ℝ →L[ℝ] ℝ) := inferInstance
/-- The canonical real normed space of scalar endomorphisms. -/
public local instance scalarOperatorNormedSpace :
    NormedSpace ℝ (ℝ →L[ℝ] ℝ) := inferInstance
/-- The canonical normed additive group of bounded fields of scalar endomorphisms. -/
public local instance scalarFieldNormedAddCommGroup :
    NormedAddCommGroup (ℝ^3 →ᵇ ℝ →L[ℝ] ℝ) := inferInstance
/-- The canonical real normed space of bounded fields of scalar endomorphisms. -/
public local instance scalarFieldNormedSpace :
    NormedSpace ℝ (ℝ^3 →ᵇ ℝ →L[ℝ] ℝ) := inferInstance
attribute [local instance] normalPathNormedAddCommGroup
attribute [local instance] normalPathNormedSpace
/-- The canonical normed additive group of compact paths of bounded column fields. -/
public local instance columnPathNormedAddCommGroup :
    NormedAddCommGroup C(K,ℝ^3 →ᵇ ℝ →L[ℝ] ℝ^3) := inferInstance
/-- The canonical real normed space of compact paths of bounded column fields. -/
public local instance columnPathNormedSpace :
    NormedSpace ℝ C(K,ℝ^3 →ᵇ ℝ →L[ℝ] ℝ^3) := inferInstance
/-- The canonical normed additive group of compact paths of bounded scalar fields. -/
public local instance scalarPathNormedAddCommGroup :
    NormedAddCommGroup C(K,ℝ^3 →ᵇ ℝ →L[ℝ] ℝ) := inferInstance
/-- The canonical real normed space of compact paths of bounded scalar fields. -/
public local instance scalarPathNormedSpace :
    NormedSpace ℝ C(K,ℝ^3 →ᵇ ℝ →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup PotentialField := inferInstance
private local instance : NormedSpace ℝ PotentialField := inferInstance
private local instance : NormedAddCommGroup C(K,PotentialField) := inferInstance
private local instance : NormedSpace ℝ C(K,PotentialField) := inferInstance

/-- The time derivative of the normal functional, written through the normal functional and
the derivative column. -/
@[expose]
def timeNormalPath (N : C(K, NormalField)) (Q₁ : C(K, ℝ^3 →ᵇ ℝ →L[ℝ] ℝ^3)) : C(K,NormalField) :=
  pathCompositionMap (pathCompositionMap N (pathAdjointMap N)) (pathAdjointMap Q₁) -
    (2 : ℝ) • pathCompositionMap (pathCompositionMap N Q₁) N

section Families

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (N : X → C(K, NormalField)) (Q₁ : X → C(K, ℝ^3 →ᵇ ℝ →L[ℝ] ℝ^3))
  (hN : ContDiff ℝ ∞ N) (hQ₁ : ContDiff ℝ ∞ Q₁)

include hN hQ₁ in
/-- The time normal path depends smoothly on smooth families of its inputs. -/
theorem timeNormalPath_contDiff : ContDiff ℝ ∞ (fun a ↦ timeNormalPath (N a) (Q₁ a)) := by
  have hNa := (pathAdjointMap (α := ℝ^3) (K := K) (U := ℝ^3) (E := ℝ)).contDiff.comp hN
  have hQa := (pathAdjointMap (α := ℝ^3) (K := K) (U := ℝ) (E := ℝ^3)).contDiff.comp hQ₁
  have hNN := pathComposition_contDiff N (fun x ↦ pathAdjointMap (N x)) hN hNa
  have hNQ := pathComposition_contDiff N Q₁ hN hQ₁
  have hA := pathComposition_contDiff
    (fun x ↦ pathCompositionMap (N x) (pathAdjointMap (N x)))
    (fun x ↦ pathAdjointMap (Q₁ x)) hNN hQa
  have hB := pathComposition_contDiff (fun x ↦ pathCompositionMap (N x) (Q₁ x)) N hNQ hN
  exact hA.sub (hB.const_smul 2)

include hN hQ₁ in
/-- Factorial bound for the time normal path, with constant `27 C² D`. -/
theorem timeNormalPath_bound (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbN : ∀ n a, ‖iteratedFDeriv ℝ n N a‖ ≤ C * majorant R 0 n)
    (hbQ₁ : ∀ n a, ‖iteratedFDeriv ℝ n Q₁ a‖ ≤ D * majorant R 0 n)
    (n : ℕ) (a : X) :
    ‖iteratedFDeriv ℝ n (fun x ↦ timeNormalPath (N x) (Q₁ x)) a‖ ≤
      (27*C^2*D)*majorant R 0 n := by
  let A := fun x ↦ pathCompositionMap (pathCompositionMap (N x) (pathAdjointMap (N x)))
    (pathAdjointMap (Q₁ x))
  let B := fun x ↦ pathCompositionMap (pathCompositionMap (N x) (Q₁ x)) (N x)
  have hNa := (pathAdjointMap (α := ℝ^3) (K := K) (U := ℝ^3) (E := ℝ)).contDiff.comp hN
  have hQa := (pathAdjointMap (α := ℝ^3) (K := K) (U := ℝ) (E := ℝ^3)).contDiff.comp hQ₁
  have hNN := pathComposition_contDiff N (fun x ↦ pathAdjointMap (N x)) hN hNa
  have hNQ := pathComposition_contDiff N Q₁ hN hQ₁
  have hA : ContDiff ℝ ∞ A := pathComposition_contDiff _ _ hNN hQa
  have hB : ContDiff ℝ ∞ B := pathComposition_contDiff _ _ hNQ hN
  have hbNa := contraction_bound (pathAdjointMap (α := ℝ^3) (K := K) (U := ℝ^3) (E := ℝ))
    pathAdjointMap_norm N hN R C hR hC 0 hbN
  have hbQa := contraction_bound (pathAdjointMap (α := ℝ^3) (K := K) (U := ℝ) (E := ℝ^3))
    pathAdjointMap_norm Q₁ hQ₁ R D hR hD 0 hbQ₁
  have hbNN := pathComposition_bound N (fun x ↦ pathAdjointMap (N x)) hN hNa
    R C C hR hC hC 0 0 hbN hbNa
  have hbNQ := pathComposition_bound N Q₁ hN hQ₁ R C D hR hC hD 0 0 hbN hbQ₁
  have hbA : ∀ j x, ‖iteratedFDeriv ℝ j A x‖ ≤ (3*(3*C*C)*D)*majorant R 0 j :=
    pathComposition_bound _ _ hNN hQa R (3*C*C) D hR (by positivity) hD 0 0 hbNN hbQa
  have hbB : ∀ j x, ‖iteratedFDeriv ℝ j B x‖ ≤ (3*(3*C*D)*C)*majorant R 0 j :=
    pathComposition_bound _ _ hNQ hN R (3*C*D) C hR (by positivity) hC 0 0 hbNQ hbN
  have hb₂B (j : ℕ) (x : X) :
      ‖iteratedFDeriv ℝ j (fun y ↦ (2 : ℝ) • B y) x‖ ≤
        (2*(3*(3*C*D)*C))*majorant R 0 j := by
    rw [iteratedFDeriv_const_smul_apply' (hB.contDiffAt.of_le (by simp)), norm_smul]
    norm_num only [Real.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left (hbB j x) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have h := sub_bound A (fun y ↦ (2 : ℝ) • B y) hA (hB.const_smul 2)
    R (3*(3*C*C)*D) (2*(3*(3*C*D)*C)) 0 hbA hb₂B n a
  exact h.trans_eq (by ring)

end Families

variable (m m₁ : SmoothTimeField K ℝ^3 ℝ^3) (c : ℝ) (hc : 0 < c)
  (hm : ∀ t y, c ≤ ‖m.field t y‖ ^ 2)

end Euler.SourcePotentialCoefficient
