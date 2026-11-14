/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Gaussian.TailFlat
import NavierStokes.Torus.CommonCover.Class

/-!
# Source envelopes along an entire common-cover slot path

The pulse equation of Proposition 7.2 is integrated along the path `H_w` of
(6.21) on the common torus of Section 6.3, and its source carries the Gaussian
envelope (7.16) of the native copy it came from. The common-cover envelope is a
sum over native copies. When the padded native rectangle injects into the
torus, a slot path meets exactly one copy, so the envelope along the whole path,
entry and exit included, is the envelope of that copy. The source itself is not
assumed periodic on the native torus. The last section gives the Leibniz bound
for applying a smooth family of linear maps to a source.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.2: the source envelope `P(v)` along the path (6.21), with the bounds (7.16).
-/

noncomputable section

namespace NavierStokes.WaveEnvelopeTransport

open Set Function Filter
open scoped ContDiff Topology BigOperators
open CommonCoverSolve CommonCoverClass TorusInverse

/-- The full padded integration rectangle, including both time endpoints. -/
noncomputable def rectangle (r L : ℝ) : Set Plane := Icc (-r) r ×ˢ Icc 0 L

/-- The image of the padded rectangle in the plane under the native chart. -/
noncomputable def nativeRegion (g : Geometry) (r L : ℝ) : Set Plane :=
  (fun z ↦ g.center + g.basis z) '' rectangle r L

/-- A geometric injectivity condition, independent of all source fields. -/
noncomputable def Separated (g : Geometry) (r L : ℝ) : Prop :=
  InjOn TorusAverages.quotientPoint (nativeRegion g r L)

/-- The native chart of the coordinates of copy `k` is the cover power shifted by a lattice point.
-/
theorem native_coordinate_lattice (g : Geometry) (k : Frequency) (Y : Plane) :
    g.center + g.basis (g.coordinates k Y) =
      TorusAverages.latticePoint (-k) + coverPower g.gap Y := by
  have hneg : TorusAverages.latticePoint (-k) = -TorusAverages.latticePoint k := by
    ext <;> simp [TorusAverages.latticePoint]
  rw [Geometry.coordinates, ContinuousLinearEquiv.apply_symm_apply, hneg]
  abel

/-- On a separated rectangle, at most one native copy contains a given point. -/
private theorem copy_unique {g : Geometry} {r L : ℝ} (hsep : Separated g r L)
    {k l : Frequency} {Y : Plane} (hk : g.coordinates k Y ∈ rectangle r L)
    (hl : g.coordinates l Y ∈ rectangle r L) : k = l := by
  have hkm : TorusAverages.latticePoint (-k) + coverPower g.gap Y ∈ nativeRegion g r L := by
    rw [← native_coordinate_lattice]
    exact ⟨g.coordinates k Y, hk, rfl⟩
  have hlm : TorusAverages.latticePoint (-l) + coverPower g.gap Y ∈ nativeRegion g r L := by
    rw [← native_coordinate_lattice]
    exact ⟨g.coordinates l Y, hl, rfl⟩
  exact neg_injective (TorusAverages.latticeTranslate_unique hsep hkm hlm)

/-- The envelope of the grouped label on the common cover. The summands
are nonzero only on their own native integration rectangles. -/
noncomputable def copyEnvelope (g : Geometry) (r L : ℝ) (W : ℝ → ℝ) (Y : Plane) : ℝ := by
  classical
  exact ∑' k : Frequency, if g.coordinates k Y ∈ rectangle r L then W (g.coordinates k Y).2 else 0

/-- The copy envelope is nonnegative when the profile is. -/
theorem copyEnvelope_nonneg (g : Geometry) (r L : ℝ) {W : ℝ → ℝ}
    (hW : ∀ s, 0 ≤ W s) (Y : Plane) : 0 ≤ copyEnvelope g r L W Y := by
  classical
  apply tsum_nonneg
  intro k
  split_ifs
  · exact hW _
  · exact le_rfl

/-- On a separated rectangle, the copy envelope is the profile of the unique copy. -/
theorem copyEnvelope_eq_copy {g : Geometry} {r L : ℝ} (hsep : Separated g r L)
    (W : ℝ → ℝ) {k : Frequency} {Y : Plane} (hk : g.coordinates k Y ∈ rectangle r L) :
    copyEnvelope g r L W Y = W (g.coordinates k Y).2 := by
  classical
  unfold copyEnvelope
  rw [tsum_eq_single k]
  · simp only [ite_eq_left hk]
  · intro l hl
    split_ifs with hmem
    · exact (hl (copy_unique hsep hmem hk)).elim
    · rfl

/-- A slot path that starts in the padded transverse range stays in the rectangle
for all integration times. -/
private theorem coordinates_path_in_rectangle (g : Geometry) (k : Frequency) (Y : Plane)
    {r L s : ℝ} (hξ : (g.coordinates k Y).1 ∈ Icc (-r) r) (hs : s ∈ Icc 0 L) :
    g.coordinates k (g.path k Y s) ∈ rectangle r L := by
  rw [g.coordinates_path]
  exact ⟨hξ, hs⟩

/-- Exact envelope identification at every integration time, including
the entry and exit. No bound at the current point is extrapolated. -/
theorem copyEnvelope_path {g : Geometry} {r L : ℝ} (hsep : Separated g r L)
    (W : ℝ → ℝ) (k : Frequency) (Y : Plane)
    (hξ : (g.coordinates k Y).1 ∈ Icc (-r) r) {s : ℝ} (hs : s ∈ Icc 0 L) :
    copyEnvelope g r L W (g.path k Y s) = W s := by
  rw [copyEnvelope_eq_copy hsep W (coordinates_path_in_rectangle g k Y hξ hs),
    g.coordinates_path]

section ForcingJetTransport

open WeightedClasses

variable {X P V H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Leibniz bound for `A y (f y)` on an open set: if `j ≤ N`, `‖DᵏA(x)‖ ≤ C` and `‖Dᵏf(x)‖ ≤ D`
for every `k ≤ N`, then `‖Dʲ(y ↦ A y (f y))(x)‖ ≤ 2ᴺ C D`. -/
theorem clm_apply_jet_bound_on {U : Set X} (hU : IsOpen U)
    {A : X → V →L[ℝ] H} {f : X → V} (hA : ContDiffOn ℝ ∞ A U)
    (hf : ContDiffOn ℝ ∞ f U) {x : X} (hx : x ∈ U) (N : ℕ) {C D : ℝ}
    (hAj : ∀ j ≤ N, ‖iteratedFDeriv ℝ j A x‖ ≤ C)
    (hfj : ∀ j ≤ N, ‖iteratedFDeriv ℝ j f x‖ ≤ D) (j : ℕ) (hj : j ≤ N) :
    ‖iteratedFDeriv ℝ j (fun y ↦ A y (f y)) x‖ ≤ (2 : ℝ) ^ N * C * D := by
  have hb := norm_iteratedFDerivWithin_clm_apply hA hf hU.uniqueDiffOn hx
    (Core.natCast_le_infty j)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at hb
  exact hb.trans (Core.sum_choose_mul_norm_iteratedFDeriv_le hj hAj hfj)

end ForcingJetTransport

end NavierStokes.WaveEnvelopeTransport
