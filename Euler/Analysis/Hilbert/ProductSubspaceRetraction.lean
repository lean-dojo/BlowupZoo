/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Retractions onto closed subspaces of finite products

Every closed subspace of a finite product `ι → E` of Hilbert spaces has a bounded linear retraction.
It is built from the orthogonal projection for the equivalent `ℓ²` product norm, while the stated
spaces keep their sup norms. The file also packs a tuple of continuous paths into one path of tuples
by a bounded linear map, which is used for Sobolev orbits on the cylinder.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.HilbertProductSubspace

open ContinuousLinearMap

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The identity from the sup-normed product to the `ℓ²` product, as a continuous linear
equivalence. -/
@[expose] def hilbertEquiv : (ι → E) ≃L[ℝ] PiLp 2 (fun _ : ι ↦ E) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ E)).symm

/-- The image of a closed subspace in the `ℓ²` product. -/
def hilbertSubspace (S : ClosedSubmodule ℝ (ι → E)) :
    ClosedSubmodule ℝ (PiLp 2 (fun _ : ι ↦ E)) := S.mapEquiv hilbertEquiv

/-- The map from the `ℓ²` copy of a subspace back to the subspace. -/
@[expose] def restriction (S : ClosedSubmodule ℝ (ι → E)) : hilbertSubspace S →L[ℝ] S :=
  (hilbertEquiv.symm.toContinuousLinearMap.comp
      (hilbertSubspace S).toSubmodule.subtypeL).codRestrict
    S.toSubmodule (fun u ↦ by
      exact (ClosedSubmodule.mem_mapEquiv_iff hilbertEquiv S u).mp u.property)

/-- A bounded retraction, obtained from orthogonal projection in the equivalent Hilbert norm. -/
@[expose] def retraction (S : ClosedSubmodule ℝ (ι → E)) : (ι → E) →L[ℝ] S :=
  (restriction S).comp ((hilbertSubspace S).toSubmodule.orthogonalProjectionOnto.comp
    hilbertEquiv.toContinuousLinearMap)

/-- The retraction fixes the points of `S`. -/
@[simp] theorem retraction_subtype (S : ClosedSubmodule ℝ (ι → E)) (u : S) :
    retraction S (u : ι → E) = u := by
  have hu : hilbertEquiv (u : ι → E) ∈ hilbertSubspace S :=
    (ClosedSubmodule.mem_mapEquiv_iff' hilbertEquiv S (u : ι → E)).mpr u.property
  have hp := (hilbertSubspace S).toSubmodule.orthogonalProjectionOnto_mem_subspace_eq_self
    (⟨hilbertEquiv (u : ι → E), hu⟩ : hilbertSubspace S)
  apply Subtype.ext
  change hilbertEquiv.symm
    (((hilbertSubspace S).toSubmodule.orthogonalProjectionOnto (hilbertEquiv (u : ι → E))) :
      PiLp 2 (fun _ : ι ↦ E)) = (u : ι → E)
  rw [hp]
  exact hilbertEquiv.symm_apply_apply (u : ι → E)

section Paths

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Interchange a finite tuple and a continuous path by a bounded linear map. -/
@[expose] def packPaths : (ι → C(K, V)) →L[ℝ] C(K, ι → V) := by
  classical
  exact ∑ i : ι, ((ContinuousLinearMap.single ℝ (fun _ : ι ↦ V) i).compLeftContinuous ℝ K).comp
    (ContinuousLinearMap.proj i)

omit [CompactSpace K] in
/-- The packed path at `t` has the components `p i t`. -/
@[simp] theorem packPaths_apply (p : ι → C(K, V)) (t : K) (i : ι) :
    packPaths (ι := ι) (K := K) (V := V) p t i = p i t := by
  classical
  simp only [packPaths, sum_apply, comp_apply, proj_apply, compLeftContinuous_apply,
    ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, ContinuousMap.coe_sum, Finset.sum_apply]
  change (∑ j : ι, Pi.single j (p j t) i) = p i t
  simp [Pi.single_apply]

end Paths
end Euler.HilbertProductSubspace
