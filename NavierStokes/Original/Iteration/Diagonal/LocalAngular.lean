/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Mixed.AxisPreservation
import NavierStokes.Iteration.Diagonal.CutStageEstimates

/-!
# Direct angular diagonal from local raw data

The direct angular part of Step 1 of Proposition 9.9 (Section 9.5) is run
here with raw angular means that are smooth only where the similarity
parameter `q` is below `qbig`. All cutoffs use one sequence `a` as in
Lemma 5.4, and the first cutoff support `q ≤ 1 / a 0` lies strictly inside
the raw domain. Above the raw domain every cutoff vanishes on a common
neighborhood, so the cut sum is smooth and divergence-free on the whole
preterminal region without replacing the raw scalars by global ones.

## Main definitions

* `slowQ`, `localSlowDomain`: the similarity parameter and its sublevel domain.
* `rawSeries`: the uncut direct angular fields of the raw data.

## Main results

* `angularSum_divergence`, `spatialCut_angularSum_divergence`: the cut sums are
  divergence-free.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.9, Step 1: the direct angular fields `B_j = b_j e_θ`; Lemma 5.4: the
  cut sum (5.34).
-/

noncomputable section

namespace NavierStokes.LocalAngularDiagonal

open Set Function Filter ProblemStatement
open scoped Topology ContDiff BigOperators

/-- The similarity parameter depends only on physical time and the
axial coordinate, and not on radius or angle. -/
noncomputable def slowQ (h : ℝ) (s : DirectAngularDiagonal.Slow) : ℝ :=
  SimilarityCoordinates.coordinateQ (2 * h) (1 - s.1, s.2)

/-- The slow points before time `1` where the similarity parameter is below `qbig`. -/
noncomputable def localSlowDomain (h qbig : ℝ) : Set DirectAngularDiagonal.Slow :=
  {s | s.1 < 1 ∧ slowQ h s < qbig}

/-- The similarity parameter is smooth at every slow point before time `1`. -/
theorem slowQ_smoothAt {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {s : DirectAngularDiagonal.Slow} (hs : s.1 < 1) : ContDiffAt ℝ ∞ (slowQ h) s := by
  exact (SimilarityCoordinates.coordinateQ_smooth (by linarith : 0 < 2 * h)
    (by linarith : 2 * h < 1) (p := (1 - s.1, s.2)) (sub_pos.mpr hs)).comp s
    ((contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd)

/-- The local slow domain is open. -/
theorem localSlowDomain_open {h : ℝ} (qbig : ℝ) :
    IsOpen (localSlowDomain h qbig) := by
  by_cases hc : 0 < h ∧ h < 1 / 2
  · apply isOpen_iff_mem_nhds.mpr
    intro s hs
    exact Filter.inter_mem (DirectAngularDiagonal.preterminalSlow_open.mem_nhds hs.1)
      ((slowQ_smoothAt hc.1 hc.2 hs.1).continuousAt (gt_mem_nhds hs.2))
  · -- Outside `0 < h < 1/2`, `slowQ ≡ 1`: the domain is `{t < 1}` or empty.
    have hq : ∀ s, slowQ h s = 1 := fun s ↦ by
      unfold slowQ SimilarityCoordinates.coordinateQ
      split_ifs with hp
      · exact absurd ⟨by linarith [hp.1], by linarith [hp.2.1]⟩ hc
      · rfl
    have he : localSlowDomain h qbig = DirectAngularDiagonal.preterminalSlow ∩ {_s | 1 < qbig} := by
      ext s
      simp [localSlowDomain, hq, DirectAngularDiagonal.preterminalSlow]
    rw [he]
    exact DirectAngularDiagonal.preterminalSlow_open.inter isOpen_const

variable {h qbig : ℝ}

/-- The uncut direct angular fields used in the diagonal. -/
noncomputable def rawSeries
    (D : ℕ → DirectAngularDiagonal.AngularData (localSlowDomain h qbig)) : ℕ → VelocityField :=
  fun j ↦ DirectAngularDiagonal.angularField (D j).scalar

/-! ## One common zero neighborhood above the cutoff support -/

/-- Where `q` exceeds `1 / a 0` at a point of continuity, every cut stage vanishes on one common
neighborhood. -/
private theorem cutStages_zero_germ {a : ℕ → ℝ} (ha0 : 0 < a 0) (ham : ∀ j, a 0 ≤ a j)
    {q : SpaceTime → ℝ} {w : SpaceTime} (hq : ContinuousAt q w)
    (hlarge : 1 / a 0 < q w) (F : ℕ → VelocityField) :
    ∀ᶠ y in 𝓝 w, ∀ j, SolenoidalDiagonal.cutStage a q F j y = 0 := by
  filter_upwards [hq (lt_mem_nhds hlarge)] with y hy
  intro j
  have haj := ha0.trans_le (ham j)
  have hz := SmoothCutoffs.scaledCutoff_zero_of_inv_le haj
    ((one_div_le_one_div_of_le ha0 (ham j)).trans hy.le)
  simp only [SolenoidalDiagonal.cutStage, hz, zero_smul]

/-- Where `q` exceeds `1 / a 0` at a point of continuity, the cut sum vanishes near the point. -/
private theorem sum_zero_germ {a : ℕ → ℝ} (ha0 : 0 < a 0) (ham : ∀ j, a 0 ≤ a j)
    {q : SpaceTime → ℝ} {w : SpaceTime} (hq : ContinuousAt q w)
    (hlarge : 1 / a 0 < q w) (F : ℕ → VelocityField) :
    SolenoidalDiagonal.potentialSum a q F =ᶠ[𝓝 w] fun _ ↦ 0 := by
  filter_upwards [cutStages_zero_germ ha0 ham hq hlarge F] with y hy
  simp only [SolenoidalDiagonal.potentialSum, hy, tsum_zero]

/-- Where `q ≥ qbig`, the cut angular sum vanishes near the point. -/
private theorem angularSum_zero_germ (hh : 0 < h) (hh1 : h < 1 / 2)
    (D : ℕ → DirectAngularDiagonal.AngularData (localSlowDomain h qbig))
    {a : ℕ → ℝ} (ha0 : 0 < a 0) (ham : ∀ j, a 0 ≤ a j) (hgap : 1 / a 0 < qbig)
    {w : SpaceTime} (ht : w.1 < 1) (hq : qbig ≤ PhysicalWaveSum.physicalQ h w) :
    DirectAngularDiagonal.angularSum a (PhysicalWaveSum.physicalQ h) (fun j ↦ (D j).scalar)
      =ᶠ[𝓝 w] fun _ ↦ 0 :=
  sum_zero_germ ha0 ham (PhysicalWaveSum.physicalQ_smoothAt hh hh1 ht).continuousAt
    (hgap.trans_le hq) (rawSeries D)

/-- The spatial cutoff of a field that vanishes near a point also vanishes near that point. -/
private theorem spatialCut_zero_germ {f : VelocityField} {w : SpaceTime}
    (hf : f =ᶠ[𝓝 w] fun _ ↦ 0) :
    SpatialLocalization.cutPotential f =ᶠ[𝓝 w] fun _ ↦ 0 := by
  filter_upwards [hf] with y hy
  simp only [SpatialLocalization.cutPotential, hy, smul_zero]

/-! ## Smoothness on the whole preterminal region -/

/-- The similarity coefficient at the cylindrical point is smooth on the physical local domain. -/
private theorem physicalQ_smooth :
    ContDiffOn ℝ ∞ (fun w ↦ DirectAngularDiagonal.qCoefficient h
        (DirectAngularDiagonal.cylPoint w))
      (DirectAngularDiagonal.physicalDomain (localSlowDomain h qbig)) := by
  by_cases hc : 0 < h ∧ h < 1 / 2
  · exact fun _ hw ↦ (PhysicalWaveSum.physicalQ_smoothAt hc.1 hc.2 hw.1).contDiffWithinAt
  · rw [show DirectAngularDiagonal.qCoefficient h = fun _ ↦ 1 from
      SimilarityProfile.q_eq_one_of_not hc]
    exact contDiffOn_const

/-- The cut angular sum is divergence-free before time `1`. -/
theorem angularSum_divergence (hh : 0 < h) (hh1 : h < 1 / 2)
    (D : ℕ → DirectAngularDiagonal.AngularData (localSlowDomain h qbig))
    {a : ℕ → ℝ} (hat : Tendsto a atTop atTop) (ha0 : 0 < a 0)
    (ham : ∀ j, a 0 ≤ a j) (hgap : 1 / a 0 < qbig)
    {w : SpaceTime} (ht : w.1 < 1) :
    spatialDivergence
      (DirectAngularDiagonal.angularSum a (PhysicalWaveSum.physicalQ h) (fun j ↦ (D j).scalar))
      w.1 w.2 = 0 := by
  by_cases hq : PhysicalWaveSum.physicalQ h w < qbig
  · exact DirectAngularDiagonal.angularSum_divergence (localSlowDomain_open qbig) D hat
      (DirectAngularDiagonal.qCoefficient h) physicalQ_smooth
      (fun _ hx ↦ PhysicalWaveSum.physicalQ_pos hh hh1 hx.1) (x := w) ⟨ht, hq⟩
  · rw [ResidualRegularity.spatialDivergence_congr
      (angularSum_zero_germ hh hh1 D ha0 ham hgap ht (le_of_not_gt hq))]
    simp [spatialDivergence, spatialDerivative]

/-- Multiplication by the existing axisymmetric spatial cutoff preserves
divergence of the same local-data diagonal on every preterminal point. -/
theorem spatialCut_angularSum_divergence (hh : 0 < h) (hh1 : h < 1 / 2)
    (D : ℕ → DirectAngularDiagonal.AngularData (localSlowDomain h qbig))
    {a : ℕ → ℝ} (hat : Tendsto a atTop atTop) (ha0 : 0 < a 0)
    (ham : ∀ j, a 0 ≤ a j) (hgap : 1 / a 0 < qbig)
    (t : ℝ) (ht : t < 1) (x : ℝ^3) :
    spatialDivergence (SpatialLocalization.cutPotential
      (DirectAngularDiagonal.angularSum a (PhysicalWaveSum.physicalQ h)
          (fun j ↦ (D j).scalar))) t x = 0 := by
  by_cases hq : PhysicalWaveSum.physicalQ h (t, x) < qbig
  · exact DirectAngularDiagonal.spatialCut_angularSum_divergence
      (localSlowDomain_open qbig) D hat (DirectAngularDiagonal.qCoefficient h) physicalQ_smooth
      (fun _ hx ↦ PhysicalWaveSum.physicalQ_pos hh hh1 hx.1) (x := (t, x)) ⟨ht, hq⟩
  · rw [ResidualRegularity.spatialDivergence_congr (spatialCut_zero_germ
      (angularSum_zero_germ hh hh1 D ha0 ham hgap (w := (t, x)) ht (le_of_not_gt hq)))]
    simp [spatialDivergence, spatialDerivative]

end NavierStokes.LocalAngularDiagonal
