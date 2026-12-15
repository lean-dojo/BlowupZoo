import Upstream.PDEAtlas.Elliptic.HalfPlane.FoldedPole

/-!
# Localizing a folded principal value inside the quadrant

## Motivation
What remains of the four reflected poles on a window strictly inside the quadrant?

## The idea
For small disks only the physical image is cut. On the window the other images give an
ordinary integral; on its complement no truncation remains. Subtract these integrals first.

## Main results
* `hasPrincipalValueAt_local_of_folded` (all): the remaining local principal value.
* `continuousOn_symmetrizedKernel_sub_translate` (all): continuity of the three other images.

## Relations
Uses `symmetrizedKernel` and `PDE.Analysis.HasPrincipalValueAt`.

## What stays open
No bounds or boundary principal values are asserted.
-/

noncomputable section

open Metric MeasureTheory Set Filter Topology PDE.Common
open PDE.Analysis

namespace GreenFunction

/-- In the open quadrant each nonphysical image is farther than the distance to the axes. -/
theorem symmetrizedKernel_diskTruncatedKernel_inside (k : ℝ^2 → ℝ) {ε : ℝ} {x y : ℝ^2}
    (hy : y ∈ quadrant) (hε : ε < min (x 0) (x 1)) :
    symmetrizedKernel (diskTruncatedKernel k ε) x y = diskTruncatedKernel k ε (x - y) +
      (symmetrizedKernel k x y - k (x - y)) := by
  have hcoord (i : Fin 2) : ε < x i ∧ 0 < y i := by
    fin_cases i
    · exact ⟨(lt_min_iff.mp hε).1, hy.1⟩
    · exact ⟨(lt_min_iff.mp hε).2, hy.2⟩
  have hr (i : Fin 2) : ε < ‖x - coordinateReflection i y‖ := by
    have ht := PiLp.norm_apply_le (x - coordinateReflection i y) i
    rw [PiLp.sub_apply, coordinateReflection_apply_same, Real.norm_eq_abs, sub_neg_eq_add] at ht
    linarith [(hcoord i).1, (hcoord i).2, le_abs_self (x i + y i)]
  have hs : ε < ‖x + y‖ := by
    have ht := PiLp.norm_apply_le (x + y) 0
    rw [PiLp.add_apply, Real.norm_eq_abs] at ht
    linarith [(hcoord 0).1, hy.1, le_abs_self (x 0 + y 0)]
  simp only [symmetrizedKernel, diskTruncatedKernel, ite_eq_left (hr 0), ite_eq_left (hr 1),
    ite_eq_left hs]; ring

/-- On an interior set containing a disk, only the physical kernel has a pole. Its local
principal value is the corrected folded limit minus two ordinary integrals. -/
theorem hasPrincipalValueAt_local_of_folded {k C W : ℝ^2 → ℝ} {x : ℝ^2} (hx : x ∈ quadrant)
    {S : Set (ℝ^2)} (hS : MeasurableSet S) (hs : S ⊆ quadrant) {r v : ℝ} (hr : 0 < r)
    (hb : ball x r ⊆ S) :
    let H := fun y ↦ symmetrizedKernel k x y - C y
    let B := fun y ↦ (H y - k (x - y)) * W y
    let row := fun ε y ↦ (symmetrizedKernel (diskTruncatedKernel k ε) x y - C y) * W y
    IntegrableOn B S → (∀ᶠ ε in 𝓝[>] 0, IntegrableOn (row ε) quadrant) →
      Tendsto (fun ε ↦ ∫ y in quadrant, row ε y) (𝓝[>] 0) (𝓝 v) →
      IntegrableOn (fun y ↦ H y * W y) (quadrant \ S) ∧
        PDE.Analysis.HasPrincipalValueAt S (fun p y ↦ k (p - y)) W x
          (v - (∫ y in quadrant \ S, H y * W y) - ∫ y in S, B y) := by
  intro H B row hB hi ht
  let P ε := {y : ℝ^2 | ε < ‖x - y‖}
  have hm ε : MeasurableSet (P ε) :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_id).norm
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min r (min (x 0) (x 1)) :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (lt_min hr (lt_min hx.1 hx.2)))
  have identities : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ H y * W y) (quadrant \ S) ∧
      IntegrableOn (fun y ↦ k (x - y) * W y) (S ∩ P ε) ∧
      (∫ y in quadrant, row ε y) - (∫ y in quadrant \ S, H y * W y) - (∫ y in S, B y) =
        ∫ y in S ∩ P ε, k (x - y) * W y := by
    filter_upwards [hi, hsmall] with ε hI hε
    have hej (y : ℝ^2) (hy : y ∈ quadrant) :=
      symmetrizedKernel_diskTruncatedKernel_inside k hy (lt_min_iff.mp hε).2
    have hfar : EqOn (row ε) (fun y ↦ H y * W y) (quadrant \ S) := by
      intro y hy; dsimp [row, H]; rw [hej y hy.1]
      have hnot : y ∉ ball x r := fun h ↦ hy.2 (hb h)
      have hdist : r ≤ ‖x - y‖ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev y x] using hnot
      rw [diskTruncatedKernel, ite_eq_left ((lt_min_iff.mp hε).1.trans_le hdist)]; ring
    have hcut : EqOn (row ε - B) ((P ε).indicator (fun y ↦ k (x - y) * W y)) S := by
      intro y hy
      simp only [Pi.sub_apply, row, B, H, hej y (hs hy), diskTruncatedKernel, P, indicator,
        mem_ofPred_eq]; split <;> ring
    have hIE := (hI.mono_set sdiff_subset).congr_fun hfar (measurableSet_quadrant.diff hS)
    have hIP := ((hI.mono_set hs).sub hB).congr_fun hcut hS
    have hmI := Measure.restrict_restrict (μ := volume) (s := P ε) (t := S) (hm ε)
    refine ⟨hIE, ?_, ?_⟩
    · rw [IntegrableOn, integrable_indicator_iff (hm ε), IntegrableOn, hmI, inter_comm] at hIP
      exact hIP
    · rw [← setIntegral_congr_fun (measurableSet_quadrant.diff hS) hfar,
        setIntegral_sdiff hS hI hs]
      have he := setIntegral_congr_fun (μ := volume) hS hcut
      rw [Pi.sub_def, integral_sub (hI.mono_set hs) hB, setIntegral_indicator (hm ε)] at he
      linarith only [he]
  refine ⟨identities.exists.choose_spec.1, identities.mono fun _ h ↦ h.2.1, ?_⟩
  exact ((ht.sub (tendsto_const_nhds (x := ∫ y in quadrant \ S, H y * W y))).sub
    (tendsto_const_nhds (x := ∫ y in S, B y))).congr' (identities.mono fun _ h ↦ h.2.2)

/-- Only the physical translate can be singular when both points lie in the open quadrant. -/
theorem continuousOn_symmetrizedKernel_sub_translate {k : ℝ^2 → ℝ}
    (hk : ∀ z ≠ 0, ContinuousAt k z) {x : ℝ^2} (hx : x ∈ quadrant) :
    ContinuousOn (fun y ↦ symmetrizedKernel k x y - k (x - y)) quadrant := by
  intro y hy
  have hr (i : Fin 2) : x - coordinateReflection i y ≠ 0 := by
    intro he
    have h := congrArg (fun z : ℝ^2 ↦ z i) he
    simp only [PiLp.sub_apply, coordinateReflection_apply_same, PiLp.zero_apply,
      sub_neg_eq_add] at h
    have hpos : 0 < x i + y i := by
      fin_cases i
      · exact add_pos hx.1 hy.1
      · exact add_pos hx.2 hy.2
    exact hpos.ne' h
  have ha : x + y ≠ 0 := by
    intro he
    have h := congrArg (fun z : ℝ^2 ↦ z 0) he
    simp only [PiLp.add_apply, PiLp.zero_apply] at h
    linarith [hx.1, hy.1]
  have hi (i : Fin 2) : ContinuousAt (fun p ↦ k (x - coordinateReflection i p)) y :=
    (hk _ (hr i)).comp (f := fun p ↦ x - coordinateReflection i p) (continuousAt_const.sub
      (contDiff_coordinateReflection i 0).continuous.continuousAt)
  have hj : ContinuousAt (fun p ↦ k (x + p)) y :=
    (hk _ ha).comp (f := fun p ↦ x + p) (continuousAt_const.add continuousAt_id)
  convert (((hi 0).neg.sub (hi 1)).add hj).continuousWithinAt using 1
  funext p; simp [symmetrizedKernel]; ring

end GreenFunction
