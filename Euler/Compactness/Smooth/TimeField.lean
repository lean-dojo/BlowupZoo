/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.TimeField.Basic

/-!
# Compactly supported smooth time fields

A continuous family with one compact spatial support is a continuous path of bounded continuous
functions in the uniform norm. Applied to every spatial jet, this turns a jointly smooth,
spatially compact family into a smooth time field. `Euler.Comparator.Recovery.TruncationFamily`
uses this for the radial-potential truncations of a solution in the Clay-type class.

## Main definitions

* `Euler.CompactSupportBounded.compactSupportBoundedPath`
* `SmoothTimeField.reparametrize`: pulling a smooth time field back along a continuous map.
* `SmoothTimeField.ofCompactSupportJets`
* `SmoothTimeField.ofContDiffOnCompactSupport`

## Main results

* `Euler.CompactSupportBounded.continuous_boundedOfCompactSupport`
* `Euler.CompactSmoothTimeField.contDiffOn_spatial_jet`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

public section

noncomputable section

section

open Set Filter Topology
open scoped BoundedContinuousFunction

namespace Euler.CompactSupportBounded

variable {A E V : Type*} [TopologicalSpace A] [TopologicalSpace E]
  [NormedAddCommGroup V]

/-- A continuous, compactly supported function, regarded as a bounded continuous function. -/
def boundedOfCompactSupport (f : E → V) (hf : Continuous f)
    (hs : HasCompactSupport f) : E →ᵇ V where
  toFun := f
  continuous_toFun := hf
  map_bounded' := Metric.isBounded_range_iff.mp (hs.isCompact_range hf).isBounded

/-- Evaluating the bounded continuous version of a compactly supported function. -/
@[simp] theorem boundedOfCompactSupport_apply (f : E → V) (hf : Continuous f)
    (hs : HasCompactSupport f) (x : E) : boundedOfCompactSupport f hf hs x = f x := by rfl

/-- Uniformly compact spatial support upgrades joint continuity to continuity in the
bounded-continuous-function norm. No compactness assumption on the parameter space is needed. -/
theorem continuous_boundedOfCompactSupport
    (u : A × E → V) (hu : Continuous u) (K : Set E) (hK : IsCompact K)
    (hs : ∀ t, tsupport (fun x ↦ u (t, x)) ⊆ K) :
    Continuous (fun t ↦ boundedOfCompactSupport (fun x ↦ u (t, x))
      (hu.comp (continuous_const.prodMk continuous_id))
      (hK.of_isClosed_subset (isClosed_tsupport _) (hs t))) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨U, hU, hclose⟩ := hK.mem_uniformity_of_prod
    (f := fun t x ↦ u (t, x)) (s := Set.univ) hu.continuousOn
    (Set.mem_univ t) (Metric.dist_mem_uniformity hε2)
  rw [nhdsWithin_univ] at hU
  filter_upwards [hU] with s hsU
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (BoundedContinuousFunction.dist_le hε2.le).mpr
  intro x
  change dist (u (s, x)) (u (t, x)) ≤ ε / 2
  by_cases hx : x ∈ K
  · exact (hclose s hsU x hx).le
  · have hsx : u (s, x) = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun y ↦ u (s, y)) (fun h ↦ hx (hs s h))
    have htx : u (t, x) = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun y ↦ u (t, y)) (fun h ↦ hx (hs t h))
    simpa [hsx, htx] using hε2.le

/-- A continuous family with one common compact spatial support, bundled as a continuous
path of bounded continuous functions. -/
def compactSupportBoundedPath
    (u : A × E → V) (hu : Continuous u) (K : Set E) (hK : IsCompact K)
    (hs : ∀ t, tsupport (fun x ↦ u (t, x)) ⊆ K) : C(A, E →ᵇ V) where
  toFun t := boundedOfCompactSupport (fun x ↦ u (t, x))
    (hu.comp (continuous_const.prodMk continuous_id))
    (hK.of_isClosed_subset (isClosed_tsupport _) (hs t))
  continuous_toFun := continuous_boundedOfCompactSupport u hu K hK hs

/-- Evaluating the bounded continuous path built from a compactly supported family. -/
@[simp] theorem compactSupportBoundedPath_apply
    (u : A × E → V) (hu : Continuous u) (K : Set E) (hK : IsCompact K)
    (hs : ∀ t, tsupport (fun x ↦ u (t, x)) ⊆ K) (t : A) (x : E) :
    compactSupportBoundedPath u hu K hK hs t x = u (t, x) := by rfl

end Euler.CompactSupportBounded

end

section

/-!
### Smooth time fields from jointly smooth families

Jointly smooth spatially compact families define smooth time fields.
The compact support is common to the time slices, so compact joint continuity
upgrades to continuity in the uniform spatial norm at every derivative order.
-/

open Set Filter
open scoped ContDiff BoundedContinuousFunction Topology

namespace Euler.CompactSmoothTimeField

variable {P E V : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Taking a spatial derivative preserves joint smoothness on an arbitrary
parameter set. Only the spatial domain needs unique derivatives. -/
private theorem contDiffOn_spatial_fderiv {s : Set P} {u : P × E → V}
    (hu : ContDiffOn ℝ ∞ u (s ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : P × E ↦ fderiv ℝ (fun x ↦ u (z.1, x)) z.2)
      (s ×ˢ univ) := by
  intro z hz
  have ha : ContDiffOn ℝ ∞
      (fun w : (P × E) × E ↦ u (w.1.1, w.2))
      ((s ×ˢ univ) ×ˢ univ) :=
    hu.comp (contDiffOn_fst.fst.prodMk contDiffOn_snd)
      (fun w hw ↦ ⟨hw.1.1, mem_univ _⟩)
  have hb := (ha (z, z.2) ⟨hz, mem_univ _⟩).fderivWithin
    (f := fun (w : P × E) (x : E) ↦ u (w.1, x))
    contDiffWithinAt_snd uniqueDiffOn_univ (m := ∞) (by simp) hz
    (fun _ _ ↦ mem_univ _)
  simpa only [fderivWithin_univ] using hb

/-- Every spatial jet is jointly smooth, including at the boundary of
the parameter set. -/
private theorem contDiffOn_spatial_jet {s : Set P} {u : P × E → V}
    (hu : ContDiffOn ℝ ∞ u (s ×ˢ univ)) (n : ℕ) :
    ContDiffOn ℝ ∞
      (fun z : P × E ↦ iteratedFDeriv ℝ n (fun x ↦ u (z.1, x)) z.2)
      (s ×ˢ univ) := by
  induction n with
  | zero =>
    simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.contDiff.contDiffOn.comp
        hu (mapsTo_univ _ _)
  | succ n ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E)
          V).symm.toContinuousLinearEquiv.contDiff.contDiffOn.comp
      (contDiffOn_spatial_fderiv ih) (mapsTo_univ _ _)

end Euler.CompactSmoothTimeField

namespace SmoothTimeField

variable {K L E V : Type} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace L] [CompactSpace L]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pulling back time by a continuous map preserves all uniform spatial jets. -/
def reparametrize (A : SmoothTimeField K E V) (r : C(L, K)) : SmoothTimeField L E V where
  field := A.field.comp r
  smooth t := A.smooth (r t)
  jet n := (A.jet n).comp r
  jet_eq n t x := A.jet_eq n (r t) x

/-- The reparametrized field is the original field at the reparametrized time. -/
@[simp] theorem reparametrize_apply (A : SmoothTimeField K E V) (r : C(L, K))
    (t : L) (x : E) : (A.reparametrize r).field t x = A.field (r t) x := by rfl

/-- The reparametrized jets are the original jets at the reparametrized time. -/
@[simp] theorem reparametrize_jet_apply (A : SmoothTimeField K E V) (r : C(L, K))
    (n : ℕ) (t : L) (x : E) : (A.reparametrize r).jet n t x = A.jet n (r t) x := by rfl

end SmoothTimeField

namespace SmoothTimeField

variable {A E V : Type} [TopologicalSpace A] [CompactSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

/-- Continuous spatial jets with one common compact support yield a bounded
smooth coefficient path. The support condition on derivatives is derived. -/
def ofCompactSupportJets (u : A × E → V) (hu : Continuous u)
    (hsmooth : ∀ t, ContDiff ℝ ∞ (fun x ↦ u (t, x)))
    (hjet : ∀ n : ℕ, Continuous
      (fun z : A × E ↦ iteratedFDeriv ℝ n (fun x ↦ u (z.1, x)) z.2))
    (K : Set E) (hK : IsCompact K)
    (hsupp : ∀ t, tsupport (fun x ↦ u (t, x)) ⊆ K) : SmoothTimeField A E V where
  field := Euler.CompactSupportBounded.compactSupportBoundedPath u hu K hK hsupp
  smooth := hsmooth
  jet n := Euler.CompactSupportBounded.compactSupportBoundedPath _ (hjet n) K hK
    (fun t ↦ (tsupport_iteratedFDeriv_subset n).trans (hsupp t))
  jet_eq _ _ _ := by rfl

/-- Evaluating the smooth time field built from compactly supported jets. -/
@[simp] theorem ofCompactSupportJets_apply (u : A × E → V) (hu : Continuous u)
    (hsmooth : ∀ t, ContDiff ℝ ∞ (fun x ↦ u (t, x)))
    (hjet : ∀ n : ℕ, Continuous
      (fun z : A × E ↦ iteratedFDeriv ℝ n (fun x ↦ u (z.1, x)) z.2))
    (K : Set E) (hK : IsCompact K)
    (hsupp : ∀ t, tsupport (fun x ↦ u (t, x)) ⊆ K) (t : A) (x : E) :
    (ofCompactSupportJets u hu hsmooth hjet K hK hsupp).field t x = u (t, x) := by rfl

end SmoothTimeField

namespace SmoothTimeField

variable {P E V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A jointly smooth family on a compact parameter set with common compact
spatial support has all spatial jets continuous in the uniform norm. -/
def ofContDiffOnCompactSupport (s : Set P) [CompactSpace s]
    (u : P × E → V) (hu : ContDiffOn ℝ ∞ u (s ×ˢ univ))
    (K : Set E) (hK : IsCompact K)
    (hsupp : ∀ t ∈ s, tsupport (fun x ↦ u (t, x)) ⊆ K) :
    SmoothTimeField s E V :=
  ofCompactSupportJets (fun z : s × E ↦ u (z.1, z.2))
    (hu.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z ↦ ⟨z.1.property, mem_univ _⟩))
    (fun t ↦ by
      change ContDiff ℝ ∞ (fun x : E ↦ u ((t : P), x))
      apply contDiffOn_univ.mp
      exact hu.comp ((contDiffOn_const (c := (t : P))).prodMk contDiffOn_id)
        (fun _ _ ↦ ⟨t.property, mem_univ _⟩))
    (fun n ↦
      (Euler.CompactSmoothTimeField.contDiffOn_spatial_jet hu n).continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z ↦ ⟨z.1.property, mem_univ _⟩))
    K hK (fun t ↦ hsupp t t.property)

/-- Evaluating the smooth time field built from a jointly smooth compactly supported family. -/
@[simp] theorem ofContDiffOnCompactSupport_apply (s : Set P) [CompactSpace s]
    (u : P × E → V) (hu : ContDiffOn ℝ ∞ u (s ×ˢ univ))
    (K : Set E) (hK : IsCompact K)
    (hsupp : ∀ t ∈ s, tsupport (fun x ↦ u (t, x)) ⊆ K) (t : s) (x : E) :
    (ofContDiffOnCompactSupport s u hu K hK hsupp).field t x = u (t, x) := by rfl

/-- Its jets are the spatial iterated derivatives of the family. -/
@[simp] theorem ofContDiffOnCompactSupport_jet_apply (s : Set P) [CompactSpace s]
    (u : P × E → V) (hu : ContDiffOn ℝ ∞ u (s ×ˢ univ))
    (K : Set E) (hK : IsCompact K)
    (hsupp : ∀ t ∈ s, tsupport (fun x ↦ u (t, x)) ⊆ K)
    (n : ℕ) (t : s) (x : E) :
    (ofContDiffOnCompactSupport s u hu K hK hsupp).jet n t x =
      iteratedFDeriv ℝ n (fun y ↦ u (t, y)) x := by rfl

end SmoothTimeField

end
