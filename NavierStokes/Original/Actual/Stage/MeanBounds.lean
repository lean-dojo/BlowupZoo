/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Stage.Support

/-!
# Physical mean estimates on the normalized slow region

These are the mean-field cases of Lemma 9.8 (Section 9.4): derivative bounds
of the form (9.17) for a coherent physical mean field and its angular field.
Each preterminal point lies in a comparable band with `q ≤ Q_n < 2q`, so its
normalized slow scale lies in `(1/2, 2)` and the coherent field agrees near
the point with that band's field. The bounds follow from native smoothness
and jet bounds on this open region, with the losses of (9.19). The results
are restated on the physical sublevel set `q < qbig` used by Lemma 9.7.

## Main results

* `field_smoothAt`, `field_smooth`: smoothness of the mean field.
* `field_sublevel_smooth`, `angularField_sublevel_smooth`: smoothness of the mean field and its
  angular field on `q < qbig`.
* `field_sublevel_bound`, `angularField_sublevel_bound`: the derivative bounds (9.17) on
  `q < qbig`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 9.8: the bounds (9.17) for mean fields, with the losses (9.19); Lemma 9.7: the domain
  `q < qbig`.
-/

noncomputable section

namespace NavierStokes.LocalMeanPhysicalBounds

open Set Function Filter ProblemStatement PhysicalWaveSum LocalPhysicalCopyBounds
open PhysicalMeanJetBounds
open scoped Topology ContDiff BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {h degree a b : ℝ} {N Δ : ℕ} {U : Set Plane}

/-- Band selection gives a field germ on the original native
region, even when the physical point lies on a band-selection boundary. -/
private theorem exists_field_germ (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    {w : SpaceTime} (hw : w ∈ preterminal) (hsmall : physicalQ h w ≤ ChartScales.Q N) :
    ∃ n : ℕ, N ≤ n ∧ physicalQ h w ≤ ChartScales.Q n ∧
      ChartScales.Q n < 2 * physicalQ h w ∧
      (graph h n (D.gap n) w).2.1 ∈ U ∧
      D.field =ᶠ[𝓝 w] bandField h n (D.gap n) degree (D.native n) := by
  obtain ⟨n, hn, hqn, hnq⟩ := exists_comparable_band N (physicalQ_pos hh hh1 hw) hsmall
  have hu := hcover (PhysicalStageSupport.comparable_graph_mem hh hh1 n (D.gap n) hw hqn hnq)
  exact ⟨n, hn, hqn, hnq, hu, D.field_germ hU n hn hw hu⟩

/-- The angular version of `exists_field_germ`: the angular field agrees near the point with a
comparable band's angular field. -/
private theorem exists_angularField_germ (D : CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    {w : SpaceTime} (hw : w ∈ preterminal) (hsmall : physicalQ h w ≤ ChartScales.Q N) :
    ∃ n : ℕ, N ≤ n ∧ physicalQ h w ≤ ChartScales.Q n ∧
      ChartScales.Q n < 2 * physicalQ h w ∧
      (graph h n (D.gap n) w).2.1 ∈ U ∧
      D.angularField =ᶠ[𝓝 w] bandAngularField h n (D.gap n) degree (D.native n) := by
  obtain ⟨n, hn, hqn, hnq, hu, _⟩ := exists_field_germ D hh hh1 hU hcover hw hsmall
  exact ⟨n, hn, hqn, hnq, hu, D.angularField_germ hU n hn hw hu⟩

/-- The original physical loss holds on the smaller, native region. -/
private theorem field_jet_bound (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hN : 4 ≤ N)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) {gain : ℝ} (hj : NativeJets N U gain D.native)
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : SpaceTime, w ∈ preterminal → |w.1| ≤ 1 →
      physicalQ h w ≤ ChartScales.Q N →
      ‖iteratedFDeriv ℝ m D.field w‖ ≤ C * physicalQ h w ^ (gain - loss degree m) := by
  obtain ⟨A, hA, e, hjet⟩ := hj m
  obtain ⟨C, hC, hb⟩ := bandField_jet_bound (E := E) (b := 2 * b)
    hh.le hh1.le (div_pos ha (by norm_num : (0 : ℝ) < 4)) Δ m gain degree e A hA
  refine ⟨C, hC, ?_⟩
  intro w hw ht hsmall
  have hq := physicalQ_pos hh hh1 hw
  by_cases hts : w ∈ tsupport D.field
  · obtain ⟨n, hn, hqn, hnq, hu, he⟩ := exists_field_germ D hh hh1 hU hcover hw hsmall
    have hlo : physicalQ h w / 2 ≤ ChartScales.Q n := by linarith
    have hann := D.annulus_on_tsupport hh hh1 ha hU hs n hn hw hu hlo hnq.le hts
    rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]
    apply hb n (hN.trans hn) (D.gap n) (D.gap_le n hn) w hann ht
      (physicalQ h w) hq hlo hnq.le (D.native n)
    · exact SmoothNear.of_open (PhysicalMeanDomain.slowDomain_open hU) (hsm n hn) hu
    · intro j hjm
      simpa only [Real.rpow_natCast] using hjet n hn _ hu j hjm
  · rw [jet_zero_off_tsupport _ _ hts, norm_zero]
    positivity

/-- The coherent field is smooth at every preterminal point with `q ≤ Q_N`. -/
theorem field_smoothAt (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) {w : SpaceTime} (hw : w ∈ preterminal)
    (hsmall : physicalQ h w ≤ ChartScales.Q N) : ContDiffAt ℝ ∞ D.field w := by
  classical
  by_cases hts : w ∈ tsupport D.field
  · obtain ⟨n, hn, hqn, hnq, hu, he⟩ := exists_field_germ D hh hh1 hU hcover hw hsmall
    have hlo : physicalQ h w / 2 ≤ ChartScales.Q n := by linarith
    have hann := D.annulus_on_tsupport hh hh1 ha hU hs n hn hw hu hlo hnq.le hts
    have hnative := (hsm n hn).contDiffAt ((PhysicalMeanDomain.slowDomain_open hU).mem_nhds hu)
    have hc := (hnative.comp w (graph_smoothAt (div_pos ha (by norm_num : (0 : ℝ) < 4)) h n
      (D.gap n) hann)).const_smul (ChartScales.Q n ^ (-degree))
    exact hc.congr_of_eventuallyEq he
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hts)

/-- The coherent field is smooth on the physical domain `q ≤ Q_N` before time `1`. -/
theorem field_smooth (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) :
    ContDiffOn ℝ ∞ D.field (physicalDomain h N) := by
  intro w hw
  exact (field_smoothAt D hh hh1 ha hU hcover hsm hs hw.1 hw.2.le).contDiffWithinAt

/-- Every derivative of the angular field is bounded by `C q^(gain - loss m)` for `q ≤ Q_N`. -/
private theorem angularField_jet_bound (D : CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hN : 4 ≤ N)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) {gain : ℝ} (hj : NativeJets N U gain D.native)
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : SpaceTime, w ∈ preterminal → |w.1| ≤ 1 →
      physicalQ h w ≤ ChartScales.Q N →
      ‖iteratedFDeriv ℝ m D.angularField w‖ ≤ C * physicalQ h w ^ (gain - loss degree m) := by
  obtain ⟨A, hA, e, hjet⟩ := hj m
  obtain ⟨C, hC, hb⟩ := bandAngularField_jet_bound (b := 2 * b)
    hh.le hh1.le (div_pos ha (by norm_num : (0 : ℝ) < 4)) Δ m gain degree e A hA
  refine ⟨C, hC, ?_⟩
  intro w hw ht hsmall
  have hq := physicalQ_pos hh hh1 hw
  by_cases hts : w ∈ tsupport D.field
  · obtain ⟨n, hn, hqn, hnq, hu, he⟩ := exists_angularField_germ D hh hh1 hU hcover hw hsmall
    have hlo : physicalQ h w / 2 ≤ ChartScales.Q n := by linarith
    have hann := D.annulus_on_tsupport hh hh1 ha hU hs n hn hw hu hlo hnq.le hts
    rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]
    apply hb n (hN.trans hn) (D.gap n) (D.gap_le n hn) w hann ht
      (physicalQ h w) hq hlo hnq.le (D.native n)
    · exact SmoothNear.of_open (PhysicalMeanDomain.slowDomain_open hU) (hsm n hn) hu
    · intro j hjm
      simpa only [Real.rpow_natCast] using hjet n hn _ hu j hjm
  · rw [jet_zero_off_tsupport _ _
      (notMem_tsupport_iff_eventuallyEq.mpr (D.angularField_zero_germ hts)), norm_zero]
    positivity

/-- The angular field is smooth at every preterminal point with `q ≤ Q_N`. -/
private theorem angularField_smoothAt (D : CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) {w : SpaceTime} (hw : w ∈ preterminal)
    (hsmall : physicalQ h w ≤ ChartScales.Q N) : ContDiffAt ℝ ∞ D.angularField w := by
  classical
  by_cases hts : w ∈ tsupport D.field
  · obtain ⟨n, hn, hqn, hnq, hu, _⟩ := exists_field_germ D hh hh1 hU hcover hw hsmall
    have hlo : physicalQ h w / 2 ≤ ChartScales.Q n := by linarith
    have hann := D.annulus_on_tsupport hh hh1 ha hU hs n hn hw hu hlo hnq.le hts
    have haxis := PhysicalGraphBounds.scaledRadial_ne_zero
      (PhysicalGraphBounds.annulus_axisFree (div_pos ha (by norm_num : (0 : ℝ) < 4)) hann)
    exact (field_smoothAt D hh hh1 ha hU hcover hsm hs hw hsmall).smul
      ((angularVector_smooth.contDiffAt (PhysicalGraphBounds.axisFree_open.mem_nhds haxis)).comp w
        PhysicalGraphBounds.radialProjection.contDiff.contDiffAt)
  · exact contDiffAt_const.congr_of_eventuallyEq (D.angularField_zero_germ hts)

/-- The angular field is smooth on the physical domain. -/
private theorem angularField_smooth (D : CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) :
    ContDiffOn ℝ ∞ D.angularField (physicalDomain h N) := by
  intro w hw
  exact (angularField_smoothAt D hh hh1 ha hU hcover hsm hs hw.1 hw.2.le).contDiffWithinAt

/-! ## Open physical sublevel interfaces -/

/-- The coherent field is smooth on the sublevel set `q < qbig` when `qbig ≤ Q_N`. -/
theorem field_sublevel_smooth (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N) :
    ContDiffOn ℝ ∞ D.field (CutStageEstimates.physicalSublevel h qbig) :=
  (field_smooth D hh hh1 ha hU hcover hsm hs).mono
    (fun _ hw ↦ ⟨hw.1, hw.2.trans_le hq⟩)

/-- The angular field is smooth on the sublevel set `q < qbig` when `qbig ≤ Q_N`. -/
theorem angularField_sublevel_smooth (D : CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N) :
    ContDiffOn ℝ ∞ D.angularField (CutStageEstimates.physicalSublevel h qbig) :=
  (angularField_smooth D hh hh1 ha hU hcover hsm hs).mono
    (fun _ hw ↦ ⟨hw.1, hw.2.trans_le hq⟩)

/-- Derivative bounds for the coherent field on the sublevel set where also `q ≤ 1`. -/
theorem field_sublevel_bound (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hN : 4 ≤ N)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) {gain : ℝ} (hj : NativeJets N U gain D.native)
    {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m D.field w‖ ≤ C * physicalQ h w ^ (gain - loss degree m) := by
  obtain ⟨C, hC, hb⟩ := field_jet_bound D hh hh1 ha hN hU hcover hsm hs hj m
  exact ⟨C, hC, fun w hw hqw ↦ hb w hw.1
    (PhysicalStageBounds.abs_time_le_one hh hh1 hw.1 hqw) (hw.2.le.trans hq)⟩

/-- Derivative bounds for the angular field on the sublevel set where also `q ≤ 1`. -/
theorem angularField_sublevel_bound (D : CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hN : 4 ≤ N)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) {gain : ℝ} (hj : NativeJets N U gain D.native)
    {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m D.angularField w‖ ≤ C * physicalQ h w ^ (gain - loss degree m) := by
  obtain ⟨C, hC, hb⟩ := angularField_jet_bound D hh hh1 ha hN hU hcover hsm hs hj m
  exact ⟨C, hC, fun w hw hqw ↦ hb w hw.1
    (PhysicalStageBounds.abs_time_le_one hh hh1 hw.1 hqw) (hw.2.le.trans hq)⟩

end NavierStokes.LocalMeanPhysicalBounds
