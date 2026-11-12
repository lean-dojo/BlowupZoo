/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Waves.Physical.CopyBounds
import NavierStokes.Iteration.Endpoint.SimilarityApproach
import NavierStokes.Mean.Gauge.Potential.Tail

/-!
# Terminal extensions from a common shrinking outer support

The proof of Lemma 10.2 covers the terminal slice away from the origin in two regions. One of them
consists of the terminal points with `z = 0` and `x ≠ 0`, where `r > 0`. The similarity coordinate
`q` tends jointly to zero at such a point, so a family supported in `r ≤ C√q` vanishes on one common
open past neighborhood of it. The argument runs before summing or taking the spatial curl, needs
no lower support radius and no estimates on the individual summands, and gives the one-sided
extension by zero.

## Main definitions

* `radius`: the distance to the symmetry axis.
* `outerRadius`: the shrinking outer support radius `C√q`.
* `ShrinkingSupport`: the pointwise support condition `r ≤ C√q` of a field.
* `zeroExtension`, `curlExtension`: the one-sided extensions by zero of a field and of the curl
  of a potential.

## Main results

* `exists_separating_neighborhood`: an open neighborhood of a terminal point on whose past
  `C√q < r`, so that every field with shrinking support constant `C` vanishes there.
* `shrinkingSupport_of_normalized_annulus`: support in the normalized annuli gives shrinking
  support.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.2: the terminal points with `z = 0` and `x ≠ 0`.
-/

open NavierStokes.ProblemStatement (SpaceTime)

noncomputable section

namespace NavierStokes.AnnularEndpoint

open Set Filter Function
open scoped Topology ContDiff BigOperators

/-- The Cartesian distance to the symmetry axis. -/
noncomputable def radius (w : SpaceTime) : ℝ :=
  PolarCharts.radius (PhysicalGraphBounds.radialProjection w)

/-- The distance to the axis is continuous. -/
theorem radius_continuous : Continuous radius :=
  PolarCharts.radius_continuous.comp PhysicalGraphBounds.radialProjection.continuous

/-- The distance to the axis is nonnegative. -/
theorem radius_nonneg (w : SpaceTime) : 0 ≤ radius w :=
  PolarCharts.radius_nonneg _

/-- The outer support radius `C√q`, in the physical similarity coordinate `q` of the wave
construction. -/
noncomputable def outerRadius (h C : ℝ) (w : SpaceTime) : ℝ :=
  C * Real.sqrt (PhysicalWaveSum.physicalQ h w)

/-- The similarity coordinate tends to zero at a terminal point with zero axial coordinate. -/
theorem physicalQ_tendsto_zero {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {x : ℝ^3} (hz : x 2 = 0) :
    Tendsto (PhysicalWaveSum.physicalQ h) (𝓝[SpacetimeEndpoint.openPast 1] (1, x)) (𝓝 0) := by
  apply SimilarityApproach.physical_q_tendsto_zero hh hh1
  · exact continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · exact (((AxisymmetricFields.projection 2).continuous.comp continuous_snd).tendsto' (1, x) 0
      hz).mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun w hw ↦ hw.1

/-- An open neighborhood of a terminal point `(1, x)` with `x ≠ 0` and `x 2 = 0` on whose past
the outer radius `C√q` is below the axis distance. It serves every field with the same support
constant, and `C` may have any sign. -/
theorem exists_separating_neighborhood {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (C : ℝ) {x : ℝ^3} (hx : x ≠ 0) (hz : x 2 = 0) :
    ∃ U : Set SpaceTime, IsOpen U ∧ (1, x) ∈ U ∧
      ∀ w ∈ U, w.1 < 1 → outerRadius h C w < radius w := by
  have hr : 0 < radius (1, x) := by
    have hs := SlowBaseEndpoint.radialEnergy_pos_of_nonzero_of_axial_zero hx hz
    dsimp only [AxisymmetricFields.radialEnergy] at hs
    exact Real.sqrt_pos.2 (by change 0 < x 0 ^ 2 + x 1 ^ 2; linarith)
  have ho := tendsto_const_nhds (x := C) |>.mul
    ((Real.continuous_sqrt.tendsto 0).comp (physicalQ_tendsto_zero hh hh1 hz))
  simp only [Real.sqrt_zero, mul_zero] at ho
  have hout := ho.eventually (gt_mem_nhds (half_pos hr))
  have hin := (radius_continuous.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := SpacetimeEndpoint.openPast 1))).eventually
      (lt_mem_nhds (half_lt_self hr))
  obtain ⟨U, hU, hxU, hsep⟩ := mem_nhdsWithin.mp ((hout.and hin).mono fun _ h ↦ h.1.trans h.2)
  exact ⟨U, hU, hxU, fun w hw ht ↦ hsep ⟨hw, ht, mem_univ _⟩⟩

section Support

variable {V : Type*} [Zero V]

/-- The pointwise support condition `r ≤ C√q` on the open past of `t = 1`. -/
def ShrinkingSupport (h C : ℝ) (f : SpaceTime → V) : Prop :=
  ∀ w, w.1 < 1 → f w ≠ 0 → radius w ≤ outerRadius h C w

/-- Zero-preserving pointwise reconstructions, including real parts and
vector-valued coefficient maps, preserve the physical support invariant. -/
theorem ShrinkingSupport.map_zero {W : Type*} [Zero W] {h C : ℝ}
    {f : SpaceTime → V} (hf : ShrinkingSupport h C f)
    (T : SpaceTime → V → W) (hT : ∀ w, T w 0 = 0) :
    ShrinkingSupport h C (fun w ↦ T w (f w)) :=
  fun w ht hn ↦ hf w ht fun hz ↦ hn (by simpa only [hz] using hT w)

end Support

section Sums

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- Finite sums preserve shrinking support. -/
theorem ShrinkingSupport.finset_sum {ι : Type*} {h C : ℝ} {f : ι → SpaceTime → V}
    (s : Finset ι) (hf : ∀ i ∈ s, ShrinkingSupport h C (f i)) :
    ShrinkingSupport h C (fun w ↦ ∑ i ∈ s, f i w) := by
  intro w ht hn
  by_contra hs
  exact hn (Finset.sum_eq_zero fun i hi ↦ not_not.1 fun h' ↦ hs (hf i hi w ht h'))

end Sums

section WaveSupport

/-- The normalized annulus and the dyadic-mask comparison imply a
uniform physical outer radius.  The product norm costs a factor of two. -/
theorem radius_le_of_scaled_annulus {a b q : ℝ} {n : ℕ} {w : SpaceTime}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a b)
    (hQ : ChartScales.Q n ≤ 2 * q) :
    radius w ≤ (2 * b * Real.sqrt 2) * Real.sqrt q := by
  have hn : ‖PhysicalGraphBounds.scaledRadial n w‖ ≤ b := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw.1
  have hb : 0 ≤ b := (norm_nonneg _).trans hn
  have hr : PolarCharts.radius (PhysicalGraphBounds.scaledRadial n w) ≤ 2 * b :=
    (PolarCharts.radius_le_two_norm _).trans (mul_le_mul_of_nonneg_left hn (by norm_num))
  have he : radius w = Real.sqrt (ChartScales.Q n) *
      PolarCharts.radius (PhysicalGraphBounds.scaledRadial n w) := by
    unfold radius
    rw [← PhysicalGraphBounds.unscale_radial n w,
      PolarCharts.radius_smul (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _),
      ← Real.sqrt_eq_rpow]
  calc
    radius w ≤ Real.sqrt (ChartScales.Q n) * (2 * b) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (2 * q) * (2 * b) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hQ) (mul_nonneg (by norm_num) hb)
    _ = (2 * b * Real.sqrt 2) * Real.sqrt q := by cas

/-- Support in the normalized annuli gives shrinking support with constant `2√2 b`. -/
theorem shrinkingSupport_of_normalized_annulus {V : Type*} [Zero V]
    {a b h : ℝ} {f : SpaceTime → V}
    (hf : ∀ w, w.1 < 1 → f w ≠ 0 → ∃ n : ℕ,
      PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a b ∧
      ChartScales.Q n ≤ 2 * PhysicalWaveSum.physicalQ h w) :
    ShrinkingSupport h (2 * b * Real.sqrt 2) f :=
  fun w ht hn ↦ (hf w ht hn).elim fun _ hn ↦ radius_le_of_scaled_annulus hn.1 hn.2

end WaveSupport

section Extensions

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The one-sided extension by the zero function on an open neighborhood `U` of `(1, x)`, for a
field vanishing on the past part of `U`. -/
noncomputable def zeroExtension {f : SpaceTime → V} {x : ℝ^3} {U : Set SpaceTime}
    (hU : IsOpen U) (hxU : (1, x) ∈ U)
    (hf : EqOn f (fun _ ↦ 0) (U ∩ SpacetimeEndpoint.openPast 1)) :
    JointResidualLimits.OneSidedExtension f x where
  value := fun _ ↦ 0
  domain := U
  isOpen := hU
  mem := hxU
  smooth := contDiffOn_const
  agrees := hf.symm

end Extensions

section Curl

/-- The extension of a potential yields the extension of its
Cartesian spatial curl. -/
noncomputable def curlExtension {A : SpaceTime → ℝ^3} {x : ℝ^3}
    (e : JointResidualLimits.OneSidedExtension A x) :
    JointResidualLimits.OneSidedExtension (SpatialCurl.spatialCurl A) x where
  value := SpatialCurl.spatialCurl e.value
  domain := e.domain
  isOpen := e.isOpen
  mem := e.mem
  smooth := fun w hw ↦ (SpatialCurl.contDiffAt_spatialCurl
    (e.smooth.contDiffAt (e.isOpen.mem_nhds hw)) (by simp)).contDiffWithinAt
  agrees := fun w hw ↦ by
    apply SpatialCurl.spatialCurl_eq_of_eventuallyEq
    filter_upwards [(e.isOpen.inter (SpacetimeEndpoint.openPast_isOpen 1)).mem_nhds hw]
      with y hy
    exact e.agrees hy

end Curl

end NavierStokes.AnnularEndpoint
