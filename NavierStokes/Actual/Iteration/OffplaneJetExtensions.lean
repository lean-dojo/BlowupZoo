/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Iteration.Physical.StageBounds

/-!
# Off-plane endpoint extensions from raw jets

Off the singular plane, Step 3 of the proof of Proposition 9.9 and the proof of Lemma 10.2 give
limits of all derivatives of the constructed fields as `t ↑ 1`. We obtain them as smooth one-sided
extensions past the terminal time, which come from derivative bounds. A compact spacetime bump
localizes a field to a past half-ball around `(1, x)`, and bounds on every derivative there give a
smooth extension through `GenericEndpointExtension`. Away from the plane `x 2 = 0` the physical
scale `Q` is bounded below on a neighborhood, so jet bounds of power-logarithmic type in `Q` become
uniform bounds (`extension_of_powerLog_jets`). One-sided extensions add (`extension_add`) and
transfer along agreement on the physical sublevel set (`extension_of_eqOn_sublevel`).

## Main definitions

* `pastBall`, `localBump`, `localized`: the past half-ball, the bump and the localized field.

## Main results

* `extension_of_local_jets`: local bounds on every derivative give a smooth extension.
* `extension_of_powerLog_jets`: power-logarithmic jet bounds on the physical sublevel set give a
  one-sided extension.
* `extension_add`, `extension_of_eqOn_sublevel`: extensions add and transfer along agreement.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Step 3 of the proof of Proposition 9.9 and the proof of Lemma 10.2: limits of all derivatives
  as `t ↑ 1` where `q` is bounded below, which covers the points with `z ≠ 0`.
-/

noncomputable section

namespace NavierStokes.OffplaneJetExtensions

open Set Function Filter Metric ProblemStatement
open scoped Topology ContDiff BigOperators

/-- The part of the ball of radius `r` around `(1, x)` lying in the open past `t < 1`. -/
noncomputable def pastBall (x : ℝ^3) (r : ℝ) : Set SpaceTime :=
  Metric.ball (1, x) r ∩ SpacetimeEndpoint.openPast 1

/-- The past half-ball is open. -/
private theorem pastBall_open (x : ℝ^3) (r : ℝ) : IsOpen (pastBall x r) :=
  isOpen_ball.inter (SpacetimeEndpoint.openPast_isOpen 1)

/-- A smooth bump centered at `(1, x)` with support in the ball of radius `r`. -/
noncomputable def localBump (x : ℝ^3) {r : ℝ} (hr : 0 < r) : ContDiffBump ((1 : ℝ), x) where
  rIn := r / 4
  rOut := r / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- The bump is supported in the ball of radius `r`. -/
private theorem localBump_support (x : ℝ^3) {r : ℝ} (hr : 0 < r) :
    tsupport (localBump x hr) ⊆ Metric.ball ((1 : ℝ), x) r := by
  rw [(localBump x hr).tsupport_eq]
  exact Metric.closedBall_subset_ball (by change r / 2 < r; linarith)

/-- Every derivative of the bump is bounded. -/
private theorem localBump_jet_bounded (x : ℝ^3) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : SpaceTime, ‖iteratedFDeriv ℝ m (localBump x hr) w‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    ((localBump x hr).hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) m).exists_bound_of_continuous
      ((localBump x hr).contDiff.continuous_iteratedFDeriv
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))
  exact ⟨max C 0, le_max_right _ _, fun w ↦ (hC w).trans (le_max_left _ _)⟩

section LocalExtension

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The field multiplied by the bump. -/
noncomputable def localized (f : SpaceTime → V) (x : ℝ^3) {r : ℝ} (hr : 0 < r)
    (w : SpaceTime) : V := localBump x hr w • f w

/-- Outside the support of the bump the localized field vanishes near each point. -/
private theorem localized_zero_germ (f : SpaceTime → V) (x : ℝ^3) {r : ℝ} (hr : 0 < r)
    {w : SpaceTime} (hw : w ∉ tsupport (localBump x hr)) :
    localized f x hr =ᶠ[𝓝 w] fun _ ↦ 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hw] with z hz
  simp only [localized, hz, Pi.zero_apply, zero_smul]

/-- A field smooth on the past half-ball becomes smooth on the whole open strip after
localization. -/
private theorem localized_smooth {f : SpaceTime → V} {x : ℝ^3} {r : ℝ} (hr : 0 < r)
    (hf : ContDiffOn ℝ ∞ f (pastBall x r)) :
    ContDiffOn ℝ ∞ (localized f x hr) GenericEndpointExtension.openStrip := by
  intro w hw
  by_cases hs : w ∈ tsupport (localBump x hr)
  · have hlocal : w ∈ pastBall x r :=
      ⟨localBump_support x hr hs, hw.1.2, mem_univ _⟩
    exact (((localBump x hr).contDiff.contDiffAt).smul
      (hf.contDiffAt ((pastBall_open x r).mem_nhds hlocal))).contDiffWithinAt
  · exact ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : SpaceTime ↦ (0 : V)) w)
      |>.congr_of_eventuallyEq (localized_zero_germ f x hr hs)).contDiffWithinAt

/-- Derivative bounds on the past half-ball give derivative bounds for the localized field on the
open strip. -/
private theorem localized_jets_bounded {f : SpaceTime → V} {x : ℝ^3} {r : ℝ} (hr : 0 < r)
    (hf : ContDiffOn ℝ ∞ f (pastBall x r))
    (hb : ∀ m : ℕ, ∃ C : ℝ, ∀ w ∈ pastBall x r, ‖iteratedFDeriv ℝ m f w‖ ≤ C) :
    ∀ m : ℕ, ∃ C : ℝ, ∀ w ∈ GenericEndpointExtension.openStrip,
      ‖iteratedFDeriv ℝ m (localized f x hr) w‖ ≤ C := by
  choose A hA using hb
  choose C hC hCb using localBump_jet_bounded x hr
  intro m
  let K : ℝ := ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * C i * max (A (m - i)) 0
  have hK : 0 ≤ K :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) (le_max_right _ _)
  refine ⟨K, fun w hw ↦ ?_⟩
  by_cases hs : w ∈ tsupport (localBump x hr)
  · have hlocal : w ∈ pastBall x r :=
      ⟨localBump_support x hr hs, hw.1.2, mem_univ _⟩
    have hprod := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ)
      (localBump x hr).contDiff.contDiffOn hf (pastBall_open x r).uniqueDiffOn
      hlocal (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
    simp only [iteratedFDerivWithin_of_isOpen _ (pastBall_open x r) hlocal] at hprod
    apply hprod.trans
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul
      (mul_le_mul_of_nonneg_left (hCb i w) (Nat.cast_nonneg _))
      ((hA (m - i) w hlocal).trans (le_max_left _ _))
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hC i))
  · have hz : iteratedFDeriv ℝ m (localized f x hr) w = 0 := by
      simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using
        (Filter.EventuallyEq.iteratedFDeriv ℝ
          (localized_zero_germ f x hr hs) m).self_of_nhds
    rw [hz, norm_zero]
    exact hK

variable [CompleteSpace V]

/-- A local bound for every joint derivative supplies a
smooth extension. Endpoint derivative limits are constructed by the
generic extension theorem; they are not additional inputs. -/
private theorem extension_of_local_jets {f : SpaceTime → V} {x : ℝ^3} {r : ℝ} (hr : 0 < r)
    (hf : ContDiffOn ℝ ∞ f (pastBall x r))
    (hb : ∀ m : ℕ, ∃ C : ℝ, ∀ w ∈ pastBall x r, ‖iteratedFDeriv ℝ m f w‖ ≤ C) :
    Nonempty (JointResidualLimits.OneSidedExtension f x) := by
  let g := localized f x hr
  have hg : ContDiffOn ℝ ∞ g GenericEndpointExtension.openStrip := localized_smooth hr hf
  have hgb : ∀ m : ℕ, ∃ C : ℝ, ∀ w ∈ GenericEndpointExtension.openStrip,
      ‖iteratedFDeriv ℝ m g w‖ ≤ C := localized_jets_bounded hr hf hb
  refine ⟨{
    value := GenericEndpointExtension.extension g hg hgb
    domain := Metric.ball ((1 : ℝ), x) (r / 4) ∩ {w : SpaceTime | -1 < w.1}
    isOpen := isOpen_ball.inter (isOpen_lt continuous_const continuous_fst)
    mem := ⟨Metric.mem_ball_self (by positivity), by norm_num⟩
    smooth := (GenericEndpointExtension.extension_contDiff hg hgb).contDiffOn
    agrees := ?_ }⟩
  intro w hw
  have hstrip : w ∈ GenericEndpointExtension.openStrip :=
    ⟨⟨hw.1.2, hw.2.1⟩, mem_univ _⟩
  rw [GenericEndpointExtension.extension_eq hg hgb hstrip]
  have hc : localBump x hr w = 1 :=
    (localBump x hr).one_of_mem_closedBall (Metric.mem_closedBall.mpr hw.1.1.le)
  simp only [g, localized, hc, one_smul]

end LocalExtension

section PhysicalScale

/-- One neighborhood controls the physical scale for all derivative
orders. Only the past coordinate is used in the conclusion. -/
private theorem exists_scale_neighborhood {h qbig : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {x : ℝ^3} (hx : x 2 ≠ 0)
    (hq : EndpointCoordinates.endpointRoot (2 * h) (x 2) < qbig) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ pastBall x r,
      w ∈ CutStageEstimates.physicalSublevel h qbig ∧
      EndpointCoordinates.endpointRoot (2 * h) (x 2) / 2 < PhysicalWaveSum.physicalQ h w ∧
      |w.1| ≤ 1 := by
  have hp := EndpointCoordinates.endpointRoot_pos (2 * h) hx
  have hlim := MixedDiagonalExtensions.physicalQ_tendsto_endpoint hh hh1 hx
  have he : ∀ᶠ w in 𝓝[SpacetimeEndpoint.openPast 1] (1, x),
      PhysicalWaveSum.physicalQ h w ∈
        Ioo (EndpointCoordinates.endpointRoot (2 * h) (x 2) / 2) qbig :=
    hlim.eventually (isOpen_Ioo.mem_nhds ⟨by linarith, hq⟩)
  obtain ⟨U, hU, hxU, hsub⟩ := mem_nhdsWithin.mp he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  refine ⟨min r 1, lt_min hr zero_lt_one, fun w hw ↦ ?_⟩
  have hwU : w ∈ U := hball (ball_subset_ball (min_le_left _ _) hw.1)
  have hscale := hsub ⟨hwU, hw.2⟩
  have hfst : dist w.1 (1 : ℝ) ≤ dist w ((1 : ℝ), x) := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hdist : dist w.1 (1 : ℝ) < 1 :=
    hfst.trans_lt (hw.1.trans_le (min_le_right _ _))
  have htime : 0 < w.1 := by
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  exact ⟨⟨hw.2.1, hscale.2⟩, hscale.1,
    by rw [abs_of_pos htime]; exact hw.2.1.le⟩

/-- Arbitrary real powers and logarithmic losses are uniformly bounded
when the scale lies in a fixed compact subinterval of `(0,∞)`. -/
private theorem powerLog_bounded {a : ℝ} (ha : 0 < a) (C p e : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q ∈ Icc a 1,
      C * (1 + |Real.log q|) ^ p * q ^ e ≤ K := by
  have hne : ∀ q ∈ Icc a (1 : ℝ), q ≠ 0 := fun q hq ↦ (ha.trans_le hq.1).ne'
  have hl : ContinuousOn (fun q : ℝ ↦ 1 + |Real.log q|) (Icc a 1) :=
    continuousOn_const.add ((continuousOn_id.log hne).abs)
  have hc : ContinuousOn (fun q : ℝ ↦ C * (1 + |Real.log q|) ^ p * q ^ e) (Icc a 1) :=
    (continuousOn_const.mul (hl.rpow_const fun q _ ↦ Or.inl (by positivity))).mul
      (continuousOn_id.rpow_const fun q hq ↦ Or.inl (hne q hq))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max K 0, le_max_right _ _, fun q hq ↦
    (le_abs_self _).trans ((hK q hq).trans (le_max_left _ _))⟩

end PhysicalScale

section PhysicalExtensions

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Power-logarithmic jet bounds on the physical sublevel set give a one-sided extension. This
covers the bounded finite pieces at stage zero, using only their interior jet estimates. -/
theorem extension_of_powerLog_jets {h qbig : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hqbig : qbig ≤ 1) {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f (CutStageEstimates.physicalSublevel h qbig))
    (hb : ∀ m : ℕ, ∃ C p e : ℝ, ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      |w.1| ≤ 1 → PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m f w‖ ≤
        C * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ p *
          PhysicalWaveSum.physicalQ h w ^ e)
    {x : ℝ^3} (hx : x 2 ≠ 0)
    (hqx : EndpointCoordinates.endpointRoot (2 * h) (x 2) < qbig) :
    Nonempty (JointResidualLimits.OneSidedExtension f x) := by
  obtain ⟨r, hr, hscale⟩ := exists_scale_neighborhood hh hh1 hx hqx
  apply extension_of_local_jets hr (hf.mono (fun w hw ↦ (hscale w hw).1))
  intro m
  obtain ⟨C, p, e, hm⟩ := hb m
  obtain ⟨K, _, hK⟩ :=
    powerLog_bounded (half_pos (EndpointCoordinates.endpointRoot_pos (2 * h) hx)) C p e
  refine ⟨K, fun w hw ↦ ?_⟩
  have hs := hscale w hw
  have hq1 : PhysicalWaveSum.physicalQ h w ≤ 1 := hs.1.2.le.trans hqbig
  exact (hm w hs.1 hs.2.2 hq1).trans (hK _ ⟨hs.2.1.le, hq1⟩)

end PhysicalExtensions

section Assembly

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- One-sided extensions add, on the intersection of their domains. This combines, for example, the
base-gauge extension with the extension of the finite initial correction. -/
theorem extension_add {f g : SpaceTime → V} {x : ℝ^3}
    (hf : Nonempty (JointResidualLimits.OneSidedExtension f x))
    (hg : Nonempty (JointResidualLimits.OneSidedExtension g x)) :
    Nonempty (JointResidualLimits.OneSidedExtension (fun w ↦ f w + g w) x) :=
  hf.elim fun ef ↦ hg.elim fun eg ↦ ⟨{
    value := fun w ↦ ef.value w + eg.value w
    domain := ef.domain ∩ eg.domain
    isOpen := ef.isOpen.inter eg.isOpen
    mem := ⟨ef.mem, eg.mem⟩
    smooth := (ef.smooth.mono inter_subset_left).add (eg.smooth.mono inter_subset_right)
    agrees := fun w hw ↦ by
      change ef.value w + eg.value w = f w + g w
      rw [ef.agrees ⟨hw.1.1, hw.2⟩, eg.agrees ⟨hw.1.2, hw.2⟩] }⟩

/-- The constructed stage need only agree with the bounded model on its
validity region. The positive scale margin supplies the required
past neighborhood automatically. -/
theorem extension_of_eqOn_sublevel {h qbig : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {f g : SpaceTime → V} (he : EqOn f g (CutStageEstimates.physicalSublevel h qbig))
    {x : ℝ^3} (hx : x 2 ≠ 0)
    (hqx : EndpointCoordinates.endpointRoot (2 * h) (x 2) < qbig)
    (eg : Nonempty (JointResidualLimits.OneSidedExtension g x)) :
    Nonempty (JointResidualLimits.OneSidedExtension f x) := by
  obtain ⟨eg⟩ := eg
  apply MixedDiagonalExtensions.extension_of_eventuallyEq _ eg
  filter_upwards [self_mem_nhdsWithin,
    (MixedDiagonalExtensions.physicalQ_tendsto_endpoint hh hh1 hx).eventually
      (gt_mem_nhds hqx)] with w hw hq
  exact he ⟨hw.1, hq⟩

end Assembly

end NavierStokes.OffplaneJetExtensions
