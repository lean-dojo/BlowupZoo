/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Euler.Compactness.Smooth.SpatialJets
import Euler.Vorticity.Transport.Scalar

/-!
# Spatial derivative energies of Comparator solutions

Let `v` be a solution in the Clay-type class `Euler.EulerExistenceAndSmoothnessR3` whose vorticity
stays in a compact set `K` for `0 ≤ t ≤ T`. Since `div v = 0`, the Laplacian `Δv = −curl curl v`
is supported in `K`. The coordinates of `Δv` are jointly smooth up to `t = 0`, so
`EulerComparatorRecovery.iteratedPartialDeriv_energy_uniform_of_compact_support` bounds the
energies of all their spatial derivatives uniformly on `[0, T]`. The elliptic recovery
`EulerComparatorRecovery.component_iteratedPartialDeriv_energy_uniform` then bounds the energy of
every coordinate derivative of `v` by these bounds and the energy bound of the class.
`Euler.Comparator.Recovery.LocalEvolution` uses the result to make the slices of `v` smooth `L²`
fields with uniformly bounded jets. The recovery belongs to the Comparator transfer and has no
counterpart in the paper.

## Main results

* `Euler.EulerExistenceAndSmoothnessR3.velocity_laplacian_eq_neg_curl_curl`
* `Euler.EulerExistenceAndSmoothnessR3.velocity_laplacian_tsupport_subset`
* `Euler.EulerExistenceAndSmoothnessR3.laplacian_component_word_energy_uniform_of_commonCompactCurl`
* `Euler.EulerExistenceAndSmoothnessR3.component_word_energy_uniform_of_commonCompactCurl`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

noncomputable section


open Set MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
  EulerMeanHarmonic EulerMeanVectorIdentities EulerMeanCutoffCurl EulerComparatorRecovery
open scoped ContDiff Topology

namespace Euler.EulerExistenceAndSmoothnessR3

open PDE

variable {u₀ : Space → Space} {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
  (h : EulerExistenceAndSmoothnessR3 u₀ v p)

include h

/-- The Laplacian of the velocity is the negative curl of its
vorticity, by solenoidality and the ordinary curl-curl identity. -/
private theorem velocity_laplacian_eq_neg_curl_curl (t : ℝ) (ht : 0 ≤ t) :
    Δ (v · t) = -vectorCurl (vectorCurl (v · t)) := by
  have hi := vectorCurl_vectorCurl (v · t) (h.velocity_contDiff t ht)
  have hg : gradient (EulerSmoothLimit.divergence (v · t)) = 0 := by
    rw [show EulerSmoothLimit.divergence (v · t) = (fun _ : Space ↦ (0 : ℝ)) from
      funext (fun x ↦ h.div_free x t ht)]
    funext x
    exact gradient_fun_const x 0
  rw [hg, zero_sub] at hi
  rw [hi, neg_neg]

/-- Locality of curl places the Laplacian support inside the vorticity support. -/
private theorem velocity_laplacian_tsupport_subset (t : ℝ) (ht : 0 ≤ t) :
    tsupport (Δ (v · t)) ⊆ tsupport (vectorCurl (v · t)) := by
  rw [h.velocity_laplacian_eq_neg_curl_curl t ht, tsupport_neg]
  exact vectorCurl_support _

/-- Every scalar component of the velocity Laplacian remains jointly
smooth through time zero. -/
private theorem velocity_laplacian_component_joint_contDiffOn (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space ↦ Δ (v · z.1) z.2 j)
      (Ici 0 ×ˢ (univ : Set Space)) := by
  have hs : ContDiffOn ℝ ∞ (fun z : ℝ × Space ↦ v z.2 z.1 j)
      (Ici 0 ×ˢ (univ : Set Space)) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn h.velocity_joint_contDiffOn
  apply (joint_scalar_laplacian_contDiffOn hs).congr
  intro z hz
  exact vector_laplacian_coordinate (v · z.1) (h.velocity_contDiff z.1 hz.1) z.2 j

/-- Common compact support of vorticity and Comparator joint smoothness
uniformly control every scalar coordinate derivative of the Laplacian. -/
private theorem laplacian_component_word_energy_uniform_of_commonCompactCurl
    (T : ℝ) (K : Set Space) (hK : IsCompact K)
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, tsupport (vectorCurl (v · t)) ⊆ K)
    (j : Fin 3) (word : List (Fin 3)) :
    ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      (∫ x, iteratedPartialDeriv word (fun y ↦ Δ (v · t) y j) x ^ 2) ≤ B := by
  apply iteratedPartialDeriv_energy_uniform_of_compact_support
    (fun z : ℝ × Space ↦ Δ (v · z.1) z.2 j) T K hK
  · exact (h.velocity_laplacian_component_joint_contDiffOn j).mono
      (by intro z hz; exact ⟨hz.1.1, hz.2⟩)
  · intro t ht
    exact (tsupport_comp_subset (g := fun q : Space ↦ q j) rfl (Δ (v · t))).trans
      ((h.velocity_laplacian_tsupport_subset t ht.1).trans (hsupport t ht))

/-- A Comparator solution with common compact vorticity support has uniform
energies for all scalar coordinate derivatives of its velocity. -/
theorem component_word_energy_uniform_of_commonCompactCurl
    (T : ℝ) (K : Set Space) (hK : IsCompact K)
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, tsupport (vectorCurl (v · t)) ⊆ K)
    (j : Fin 3) (word : List (Fin 3)) :
    ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      (∫ x, iteratedPartialDeriv word (fun y ↦ v y t j) x ^ 2) ≤ B := by
  let u (t : Icc (0 : ℝ) T) : Space → Space := fun x ↦ v x (t : ℝ)
  have hsource (a : Fin 3) (w : List (Fin 3)) : ∃ B : ℝ,
      ∀ t : Icc (0 : ℝ) T,
        (∫ x, iteratedPartialDeriv w (fun y ↦ Δ (u t) y a) x ^ 2) ≤ B := by
    obtain ⟨B, hB⟩ := h.laplacian_component_word_energy_uniform_of_commonCompactCurl
      T K hK hsupport a w
    exact ⟨B, fun t ↦ hB t t.property⟩
  have henergy : ∃ B : ℝ, ∀ t : Icc (0 : ℝ) T, (∫ x, ‖u t x‖ ^ 2) ≤ B := by
    obtain ⟨B, hB⟩ := h.globally_bounded_energy
    exact ⟨B, fun t ↦ (hB t t.property.1).le⟩
  obtain ⟨B, hB⟩ := component_iteratedPartialDeriv_energy_uniform u
    (fun t ↦ h.velocity_contDiff t t.property.1)
    (fun t ↦ h.velocity_memLp t t.property.1)
    (fun t x ↦ h.div_free x t t.property.1)
    (fun t ↦ hK.of_isClosed_subset (isClosed_tsupport _) (hsupport t t.property))
    henergy hsource j word
  exact ⟨B, fun t ht ↦ hB ⟨t, ht⟩⟩

end Euler.EulerExistenceAndSmoothnessR3
