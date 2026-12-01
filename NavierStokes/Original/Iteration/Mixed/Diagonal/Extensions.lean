/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Endpoint.OffplaneCorrectionExtensions
import NavierStokes.Original.Iteration.Endpoint.TerminalExtensions
import NavierStokes.Original.Waves.Physical.LocalCopyBounds

/-!
# Endpoint extensions for locally constructed diagonal stages

Step 3 of the proof of Proposition 9.9 and the proof of Lemma 10.2 extend
the summed field smoothly to the terminal slice away from the origin. The
raw stages need endpoint models only where the physical scale is below their
construction threshold; farther away the cutoffs give a common zero
neighborhood. On the central plane a uniform outer annulus removes every
positive stage at once, and the initial cutoff is identically one there. The
results cover the full sum, including stage zero.

## Main definitions

* `SublevelShrinkingSupport`: support inside the outer radius where `q < qbig`.

## Main results

* `diagonal_awayExtensions_local`: one-sided extensions of the full sum away from the origin.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.9, Steps 3 and 4: finitely many nonzero cutoff terms near `c ≤ q ≤ c′`,
  and corrections vanishing beyond `Xb`; the proof of Lemma 10.2: the two regions covering the
  terminal slice away from the origin.
-/

noncomputable section

namespace NavierStokes.MixedDiagonalExtensions

open Set Filter ProblemStatement
open JointResidualLimits (OneSidedExtension AwayExtensions)
open scoped Topology ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Transfer a local extension using equality on a past
neighborhood; no equality on the future side is needed. -/
theorem extension_of_eventuallyEq {f g : SpaceTime → V} {x : ℝ^3}
    (hfg : f =ᶠ[𝓝[SpacetimeEndpoint.openPast 1] (1, x)] g)
    (e : OneSidedExtension g x) : Nonempty (OneSidedExtension f x) := by
  obtain ⟨U, hU, hxU, he⟩ := mem_nhdsWithin.mp hfg
  refine ⟨{ value := e.value
            domain := e.domain ∩ U
            isOpen := e.isOpen.inter hU
            mem := ⟨e.mem, hxU⟩
            smooth := e.smooth.mono inter_subset_left
            agrees := ?_ }⟩
  intro w hw
  exact (e.agrees ⟨hw.1.1, hw.2⟩).trans (he ⟨hw.1.2, hw.2⟩).symm

/-- A function vanishing near `(1, x)` from the past has a one-sided extension there, namely zero.
-/
theorem extension_of_eventually_zero {f : SpaceTime → V} {x : ℝ^3}
    (hf : f =ᶠ[𝓝[SpacetimeEndpoint.openPast 1] (1, x)] fun _ ↦ 0) :
    Nonempty (OneSidedExtension f x) := by
  obtain ⟨U, hU, hxU, he⟩ := mem_nhdsWithin.mp hf
  exact ⟨AnnularEndpoint.zeroExtension hU hxU he⟩

/-- At a nonzero axial coordinate the implicit scale has the
positive limit used by the continued finite-stage models. -/
theorem physicalQ_tendsto_endpoint {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {x : ℝ^3} (hx : x 2 ≠ 0) :
    Tendsto (PhysicalWaveSum.physicalQ h)
      (𝓝[SpacetimeEndpoint.openPast 1] (1, x))
      (𝓝 (EndpointCoordinates.endpointRoot (2 * h) (x 2))) := by
  have hc := (EndpointCoordinates.cartesianExtension_smoothAt hh hh1
    (EndpointCoordinates.cartesian_endpoint_mem hh1 hx)).fst.continuousAt
  have he : (fun w ↦ (EndpointCoordinates.cartesianExtension h w).1) =ᶠ[
      𝓝[SpacetimeEndpoint.openPast 1] (1, x)] PhysicalWaveSum.physicalQ h := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact OffplaneCorrectionExtensions.physicalQExtension_eq hh hh1 hw.1
  have ht := (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' he
  simpa only [EndpointCoordinates.cartesianExtension_endpoint hh hh1 hx] using ht

/-- Where the endpoint scale exceeds `1 / a 0`, the potential sum vanishes near `(1, x)` in the
open past. -/
private theorem sum_eventually_zero_of_scale_large {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {a : ℕ → ℝ} (ha0 : 0 < a 0) (ham : ∀ j, a 0 ≤ a j)
    (F : ℕ → SpaceTime → V) {x : ℝ^3} (hx : x 2 ≠ 0)
    (hlarge : 1 / a 0 < EndpointCoordinates.endpointRoot (2 * h) (x 2)) :
    SolenoidalDiagonal.potentialSum a (PhysicalWaveSum.physicalQ h) F =ᶠ[
      𝓝[SpacetimeEndpoint.openPast 1] (1, x)] fun _ ↦ 0 := by
  filter_upwards [(physicalQ_tendsto_endpoint hh hh1 hx).eventually
    (lt_mem_nhds hlarge)] with w hw
  have hz (j : ℕ) : SolenoidalDiagonal.cutStage a (PhysicalWaveSum.physicalQ h) F j w = 0 := by
    have haj := ha0.trans_le (ham j)
    have hcut := SmoothCutoffs.scaledCutoff_zero_of_inv_le haj
      ((one_div_le_one_div_of_le ha0 (ham j)).trans hw.le)
    simp only [SolenoidalDiagonal.cutStage, hcut, zero_smul]
  simp only [SolenoidalDiagonal.potentialSum, hz, tsum_zero]

/-- Off the central plane the potential sum has a one-sided extension at `(1, x)`, given
extensions of the stages where the endpoint scale is below `qbig`. -/
private theorem offplane_extension_local {h qbig : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {a : ℕ → ℝ} (hat : Tendsto a atTop atTop)
    (ha0 : 0 < a 0) (ham : ∀ j, a 0 ≤ a j) (hgap : 1 / a 0 < qbig)
    {F : ℕ → SpaceTime → V} {x : ℝ^3} (hx : x 2 ≠ 0)
    (he : EndpointCoordinates.endpointRoot (2 * h) (x 2) < qbig →
      ∀ j, Nonempty (OneSidedExtension (F j) x)) :
    Nonempty (OneSidedExtension
      (SolenoidalDiagonal.potentialSum a (PhysicalWaveSum.physicalQ h) F) x) := by
  by_cases hsmall : EndpointCoordinates.endpointRoot (2 * h) (x 2) < qbig
  · exact OffplaneCorrectionExtensions.diagonal_extension hh hh1 hat hx (he hsmall)
  · exact extension_of_eventually_zero
      (sum_eventually_zero_of_scale_large hh hh1 ha0 ham F hx
        (hgap.trans_le (le_of_not_gt hsmall)))

/-- Before `t = 1` and where `q < qbig`, the support of `f` lies inside the outer radius. -/
def SublevelShrinkingSupport (h C qbig : ℝ) (f : SpaceTime → V) : Prop :=
  ∀ w, w.1 < 1 → PhysicalWaveSum.physicalQ h w < qbig → f w ≠ 0 →
    AnnularEndpoint.radius w ≤ AnnularEndpoint.outerRadius h C w

omit [NormedSpace ℝ V] in
/-- Global shrinking support implies shrinking support on every sublevel set. -/
theorem SublevelShrinkingSupport.of_global {h C qbig : ℝ} {f : SpaceTime → V}
    (hf : AnnularEndpoint.ShrinkingSupport h C f) :
    SublevelShrinkingSupport h C qbig f := fun w ht _ hn ↦ hf w ht hn

omit [NormedSpace ℝ V] in
/-- A field with sublevel shrinking support vanishes near every terminal point off the origin on the
central plane. -/
theorem SublevelShrinkingSupport.eventually_zero {h C qbig : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hqbig : 0 < qbig) {f : SpaceTime → V}
    (hf : SublevelShrinkingSupport h C qbig f) {x : ℝ^3}
    (hx : x ≠ 0) (hz : x 2 = 0) :
    f =ᶠ[𝓝[SpacetimeEndpoint.openPast 1] (1, x)] fun _ ↦ 0 := by
  obtain ⟨U, hU, hxU, hsep⟩ := AnnularEndpoint.exists_separating_neighborhood hh hh1 C hx hz
  have hq := AnnularEndpoint.physicalQ_tendsto_zero hh hh1 hz
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hxU), self_mem_nhdsWithin,
    hq.eventually (gt_mem_nhds hqbig)] with w hw ht hsmall
  by_contra hn
  exact (not_lt_of_ge (hf w ht.1 hsmall hn)) (hsep w hw ht.1)

/-- On the central plane away from the origin, adding a field with shrinking support keeps a
one-sided extension of the base. -/
theorem initial_add_extension {h C qbig : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hqbig : 0 < qbig)
    {base delta : SpaceTime → V} (hd : SublevelShrinkingSupport h C qbig delta)
    {x : ℝ^3} (hx : x ≠ 0) (hz : x 2 = 0) (eb : OneSidedExtension base x) :
    Nonempty (OneSidedExtension (fun w ↦ base w + delta w) x) := by
  apply extension_of_eventuallyEq (g := base) ?_ eb
  filter_upwards [hd.eventually_zero hh hh1 hqbig hx hz] with w hw
  simp only [hw, add_zero]

/-- The outer support of a copy-and-label sum follows from its
primitive geometric data; no global raw smoothness is required. -/
theorem localCopy_sum_support {H gap : ℕ} {K : Type*}
    {f : PhysicalCopyBounds.CopyFamily H K} {a b h r0 Z : ℝ}
    (hf : LocalPhysicalCopyBounds.SupportData f a b h r0 Z gap) :
    AnnularEndpoint.ShrinkingSupport h (2 * b * Real.sqrt 2) (f.sum a h r0) := by
  apply AnnularEndpoint.shrinkingSupport_of_normalized_annulus (a := a)
  intro w ht hn
  obtain ⟨I, k, hk⟩ := f.sum_nonzero_term hn
  have hamp := PhysicalWaveSum.globalWave_ne_zero_amp hk
  have hm := PhysicalWaveSum.physicalMask_support_subset _ _ (hf.mask_support k I w ht hamp)
  exact ⟨I.1.val.1, (hf.geometry_support k I w hamp).1,
    (PhysicalWaveSum.labelRegion_active_relation hm).2⟩

/-- A vector copy sum with the local support data has shrinking support. -/
theorem localCopy_vector_support {H gap : ℕ} {K : Type*}
    {f : Fin 3 → PhysicalCopyBounds.CopyFamily H K} {a b h r0 Z : ℝ}
    (hf : ∀ i, LocalPhysicalCopyBounds.SupportData (f i) a b h r0 Z gap) :
    AnnularEndpoint.ShrinkingSupport h (2 * b * Real.sqrt 2)
      (PhysicalCopyBounds.vectorSum f a h r0) := by
  apply AnnularEndpoint.ShrinkingSupport.finset_sum
  intro i _
  exact (localCopy_sum_support (hf i)).map_zero
    (fun _ z ↦ PhysicalWaveSum.realCoordinate i z) (by intro; simp)

/-- At a nonzero point of the central plane, every positive stage
vanishes together and stage zero is retained without its cutoff. -/
private theorem sum_eventually_eq_initial {h C qbig : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hqbig : 0 < qbig)
    (a : ℕ → ℝ) {F : ℕ → SpaceTime → V}
    (hs : ∀ j, j ≠ 0 → SublevelShrinkingSupport h C qbig (F j))
    {x : ℝ^3} (hx : x ≠ 0) (hz : x 2 = 0) :
    SolenoidalDiagonal.potentialSum a (PhysicalWaveSum.physicalQ h) F =ᶠ[
      𝓝[SpacetimeEndpoint.openPast 1] (1, x)] F 0 := by
  have hq := AnnularEndpoint.physicalQ_tendsto_zero hh hh1 hz
  obtain ⟨U, hU, hxU, hsep⟩ := AnnularEndpoint.exists_separating_neighborhood hh hh1 C hx hz
  have hcut := (SmoothCutoffs.scaledCutoff_eventually_one_at_zero (a 0)).comp_tendsto hq
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hxU), self_mem_nhdsWithin,
    hq.eventually (gt_mem_nhds hqbig), hcut] with w hw ht hsmall hc
  have hzero (j : ℕ) (hj : j ≠ 0) : F j w = 0 := by
    by_contra hn
    exact (not_lt_of_ge (hs j hj w ht.1 hsmall hn)) (hsep w hw ht.1)
  have he : SolenoidalDiagonal.potentialSum a (PhysicalWaveSum.physicalQ h) F w =
      SolenoidalDiagonal.cutStage a (PhysicalWaveSum.physicalQ h) F 0 w := by
    apply tsum_eq_single 0
    intro j hj
    simp only [SolenoidalDiagonal.cutStage, hzero j hj, smul_zero]
  rw [he]
  change SmoothCutoffs.scaledCutoff (a 0) (PhysicalWaveSum.physicalQ h w) • F 0 w = F 0 w
  change SmoothCutoffs.scaledCutoff (a 0) (PhysicalWaveSum.physicalQ h w) = 1 at hc
  rw [hc, one_smul]

/-- On the central plane away from the origin the cut sum has a one-sided extension. -/
private theorem central_extension_local {h C qbig : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hqbig : 0 < qbig)
    (a : ℕ → ℝ) {F : ℕ → SpaceTime → V}
    (hs : ∀ j, j ≠ 0 → SublevelShrinkingSupport h C qbig (F j))
    {x : ℝ^3} (hx : x ≠ 0) (hz : x 2 = 0)
    (e0 : OneSidedExtension (F 0) x) :
    Nonempty (OneSidedExtension
      (SolenoidalDiagonal.potentialSum a (PhysicalWaveSum.physicalQ h) F) x) :=
  extension_of_eventuallyEq (sum_eventually_eq_initial hh hh1 hqbig a hs hx hz) e0

/-- The full sum has one-sided extensions at every terminal point away from the origin, given
extensions of the raw stages in their valid domain and of the initial field on the central plane. -/
theorem diagonal_awayExtensions_local {h C qbig : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hqbig : 0 < qbig)
    {a : ℕ → ℝ} (hat : Tendsto a atTop atTop)
    (ha0 : 0 < a 0) (ham : ∀ j, a 0 ≤ a j) (hgap : 1 / a 0 < qbig)
    {F : ℕ → SpaceTime → V}
    (hs : ∀ j, j ≠ 0 → SublevelShrinkingSupport h C qbig (F j))
    (he0 : ∀ x : ℝ^3, x ≠ 0 → x 2 = 0 → Nonempty (OneSidedExtension (F 0) x))
    (he : ∀ x : ℝ^3, x 2 ≠ 0 →
      EndpointCoordinates.endpointRoot (2 * h) (x 2) < qbig →
      ∀ j, Nonempty (OneSidedExtension (F j) x)) :
    AwayExtensions (SolenoidalDiagonal.potentialSum a (PhysicalWaveSum.physicalQ h) F) := by
  intro x hx
  by_cases hz : x 2 = 0
  · exact central_extension_local hh hh1 hqbig a hs hx hz (Classical.choice (he0 x hx hz))
  · exact offplane_extension_local hh hh1 hat ha0 ham hgap hz (he x hz)

end NavierStokes.MixedDiagonalExtensions
