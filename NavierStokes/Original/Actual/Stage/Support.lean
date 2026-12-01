/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Stage.Bounds
import NavierStokes.Original.Iteration.Mixed.CandidateAssembly
import NavierStokes.Original.Actual.Initial.Initialization

/-!
# A common shrinking support for the physical increments

The native outer radii of every stage are bounded by one fixed patch radius, so the physical
increments share one outer-support constant `outerConstant R = 4 √2 R`. Wave parts inherit it
from their copy supports. Coherent mean fields are read in a comparable native band, whose
moving annulus bounds the physical radius; no physical support property is an input.

## Main definitions

* `outerConstant`: the outer-support constant of a patch radius.
* `geometryOuterConstant`, `patchOuterConstant`: the constant for a geometry and for the fixed
  patch of the construction.

## Main results

* `wave_vector_support`, `wave_pressure_support`: supports of wave parts.
* `coherent_support`: supports of coherent mean fields.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.9, Step 1: one bounded interval in `X` containing the supports of
  all corrections.
-/

noncomputable section

namespace NavierStokes.PhysicalStageSupport

open Set Function Filter ProblemStatement PhysicalStageBounds
open MixedDiagonalExtensions
open scoped Topology ContDiff BigOperators

section SupportAlgebra

variable {V : Type*} [NormedAddCommGroup V]

/-- Shrinking support with constant `C` implies it with any larger constant. -/
theorem support_mono {h C D qbig : ℝ} {f : SpaceTime → V}
    (hf : SublevelShrinkingSupport h C qbig f) (hCD : C ≤ D) :
    SublevelShrinkingSupport h D qbig f := by
  intro w ht hq hn
  exact (hf w ht hq hn).trans (mul_le_mul_of_nonneg_right hCD (Real.sqrt_nonneg _))

/-- Shrinking support is preserved by a pointwise map that fixes zero. -/
private theorem support_map_zero {E : Type*} [NormedAddCommGroup E]
    {h C qbig : ℝ} {f : SpaceTime → V}
    (hf : SublevelShrinkingSupport h C qbig f)
    (T : SpaceTime → V → E) (hT : ∀ w, T w 0 = 0) :
    SublevelShrinkingSupport h C qbig (fun w ↦ T w (f w)) := by
  intro w ht hq hn
  apply hf w ht hq
  intro hz
  exact hn (by simpa only [hz] using hT w)

/-- Shrinking support with a common constant is preserved by sums. -/
theorem support_add {h C qbig : ℝ} {f g : SpaceTime → V}
    (hf : SublevelShrinkingSupport h C qbig f)
    (hg : SublevelShrinkingSupport h C qbig g) :
    SublevelShrinkingSupport h C qbig (fun w ↦ f w + g w) := by
  intro w ht hq hn
  by_cases hz : f w = 0
  · apply hg w ht hq
    intro hgz
    exact hn (by simp only [hz, hgz, add_zero])
  · exact hf w ht hq hz

end SupportAlgebra

/-- The outer-support constant `4 √2 R`, shared by the whole stage sequence. -/
noncomputable def outerConstant (R : ℝ) : ℝ := 4 * R * Real.sqrt 2

section Waves

variable {h : ℝ} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {I K J : Type*}

/-- A wave copy sum with native outer radius at most `2R` has shrinking support with
constant `outerConstant R`. -/
private theorem wave_scalar_support (W : WaveData h D I K J) (i : J) {qbig R : ℝ}
    (hR : W.upperRadius ≤ 2 * R) :
    SublevelShrinkingSupport h (outerConstant R) qbig (W.scalar i) := by
  apply support_mono
    (SublevelShrinkingSupport.of_global (localCopy_sum_support (W.support i)))
  dsimp only [outerConstant]
  nlinarith [Real.sqrt_nonneg (2 : ℝ)]

/-- The vector copy sum has shrinking support with constant `outerConstant R`. -/
theorem wave_vector_support (W : WaveData h D I K (Fin 3)) {qbig R : ℝ}
    (hR : W.upperRadius ≤ 2 * R) :
    SublevelShrinkingSupport h (outerConstant R) qbig W.vector := by
  apply support_mono
    (SublevelShrinkingSupport.of_global (localCopy_vector_support W.support))
  dsimp only [outerConstant]
  nlinarith [Real.sqrt_nonneg (2 : ℝ)]

/-- The pressure copy sum has shrinking support with constant `outerConstant R`. -/
theorem wave_pressure_support (W : WaveData h D I K Unit) {qbig R : ℝ}
    (hR : W.upperRadius ≤ 2 * R) :
    SublevelShrinkingSupport h (outerConstant R) qbig W.pressure :=
  support_map_zero (wave_scalar_support W () hR) (fun _ z ↦ z.re) (fun _ ↦ rfl)

end Waves

section CoherentMeans

variable {h degree : ℝ} {N gap : ℕ} {U : Set Plane}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The selected comparable band lies in the open normalized window `(1/2, 2)`. No
enlargement of the native mean domain is required. -/
theorem comparable_graph_mem (hh : 0 < h) (hh1 : h < 1 / 2)
    (n d : ℕ) {w : SpaceTime} (ht : w.1 < 1)
    (hlo : PhysicalWaveSum.physicalQ h w ≤ ChartScales.Q n)
    (hhi : ChartScales.Q n < 2 * PhysicalWaveSum.physicalQ h w) :
    (PhysicalMeanJetBounds.graph h n d w).2.1 ∈
      PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 := by
  refine ⟨PhysicalMeanJetBounds.graph_time_pos h n d ht, ?_⟩
  rw [PhysicalMeanJetBounds.graph_q_eq hh hh1 n d ht]
  have hQ := ChartScales.Q_pos n
  constructor
  · apply (lt_div_iff₀ hQ).mpr
    linarith
  · apply (div_lt_iff₀ hQ).mpr
    linarith

/-- A coherent mean field with native support in the moving annulus up to `b ≤ R` has
shrinking support with constant `outerConstant R`. -/
private theorem coherent_field_support (D : PhysicalMeanJetBounds.CoherentFamily h degree N gap U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) {a b qbig R : ℝ}
    (ha : 0 < a) (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hs : PhysicalMeanJetBounds.NativeSupport h a b N U D.native)
    (hq : qbig ≤ ChartScales.Q N) (hR : b ≤ R) :
    SublevelShrinkingSupport h (outerConstant R) qbig D.field := by
  intro w ht hqw hn
  have hqpos := PhysicalWaveSum.physicalQ_pos hh hh1 ht
  obtain ⟨n, hnN, hqn, hnq⟩ := PhysicalMeanJetBounds.exists_comparable_band
    N hqpos (hqw.le.trans hq)
  have hlo : PhysicalWaveSum.physicalQ h w / 2 ≤ ChartScales.Q n := by linarith
  have hu := hcover (comparable_graph_mem hh hh1 n (D.gap n) ht hqn hnq)
  have hann := D.annulus_on_tsupport hh hh1 ha hU hs n hnN ht hu hlo hnq.le
    (subset_tsupport _ hn)
  have hb := AnnularEndpoint.radius_le_of_scaled_annulus hann hnq.le
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  dsimp only [outerConstant]
  nlinarith [Real.sqrt_nonneg (2 : ℝ)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The angular field of a coherent family has the same shrinking support as its scalar
field. -/
private theorem coherent_angular_support
    (D : PhysicalMeanJetBounds.CoherentFamily h degree N gap U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) {a b qbig R : ℝ}
    (ha : 0 < a) (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hs : PhysicalMeanJetBounds.NativeSupport h a b N U D.native)
    (hq : qbig ≤ ChartScales.Q N) (hR : b ≤ R) :
    SublevelShrinkingSupport h (outerConstant R) qbig D.angularField :=
  support_map_zero (coherent_field_support D hh hh1 ha hU hcover hs hq hR)
    (fun w c ↦ c • PhysicalMeanJetBounds.angularVector (PhysicalGraphBounds.radialProjection w))
    (fun _ ↦ zero_smul _ _)

end CoherentMeans

section FixedPatch

/-- The outer-support constant of a signed-gain geometry, from its patch radius. -/
noncomputable def geometryOuterConstant (G : SignedMeanGain.Geometry) : ℝ :=
  outerConstant G.patch.b

/-- The outer-support constant of the fixed patch of the construction. -/
noncomputable def patchOuterConstant : ℝ := geometryOuterConstant SelectedInitialization.geometry

/-- The fixed-patch constant is `4 √2` times the right radius of the nominal primary target. -/
theorem patchOuterConstant_eq :
    patchOuterConstant = 4 * PrimaryTargetBounds.rightRadius
      CorrectionInitialization.SelectedPrimary.nominal * Real.sqrt 2 := rfl

/-- A coherent family on the fixed mean domain with native support on the fixed patch has
shrinking support with the fixed-patch constant, for both its scalar and angular fields. -/
theorem coherent_support {degree : ℝ} {N gap : ℕ}
    (D : PhysicalMeanJetBounds.CoherentFamily
      CorrectionInitialization.SelectedPrimary.h degree N gap
      CorrectionInitialization.SelectedPrimary.standardRegion.carrier ℝ)
    (hs : PhysicalMeanJetBounds.NativeSupport CorrectionInitialization.SelectedPrimary.h
      SelectedInitialization.geometry.patch.a SelectedInitialization.geometry.patch.b N
      CorrectionInitialization.SelectedPrimary.standardRegion.carrier D.native)
    {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N) :
    SublevelShrinkingSupport CorrectionInitialization.SelectedPrimary.h
      patchOuterConstant qbig D.field ∧
    SublevelShrinkingSupport CorrectionInitialization.SelectedPrimary.h patchOuterConstant
      qbig D.angularField := by
  have hcover : PhysicalMeanDomain.normalizedSlowDomain
      (2 * CorrectionInitialization.SelectedPrimary.h) (1 / 2) 2 ⊆
      CorrectionInitialization.SelectedPrimary.standardRegion.carrier := fun _ hx ↦ hx
  exact ⟨coherent_field_support D
      CorrectionInitialization.SelectedPrimary.outgoing.data.h_pos
      CorrectionInitialization.SelectedPrimary.outgoing.data.h_lt_half
      SelectedInitialization.geometry.patch.a_pos
      CorrectionInitialization.SelectedPrimary.standardRegion.isOpen hcover hs hq le_rfl,
    coherent_angular_support D
      CorrectionInitialization.SelectedPrimary.outgoing.data.h_pos
      CorrectionInitialization.SelectedPrimary.outgoing.data.h_lt_half
      SelectedInitialization.geometry.patch.a_pos
      CorrectionInitialization.SelectedPrimary.standardRegion.isOpen hcover hs hq le_rfl⟩

end FixedPatch

end NavierStokes.PhysicalStageSupport
