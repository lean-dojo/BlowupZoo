/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Mean.Physical.JetBounds
import NavierStokes.Iteration.Diagonal.CutStageEstimates
import NavierStokes.Iteration.Mixed.Diagonal.Extensions
import NavierStokes.Torus.Charts.ValidBandGluing

/-!
# Gluing over the open dyadic bands

Band `ℓ` of Section 6.2 is the open set of preterminal points where `q/Q ∈ (1/2, 2)`, with
`Q = 2^{-ℓ}` from (6.1). Every point with `q ≤ Q_N` lies in some band `ℓ ≥ N`, and can be put
in one with `q ≤ Q_ℓ < 2q`. Band formulas that agree on overlaps glue by
`ValidBandGluing.representative` into one field on the sublevel set `q < q_big`; its
smoothness, jets, jet bounds and zero germs are read off from the band formulas.

## Main definitions

* `band`: the open dyadic band `q/Q_n ∈ (1/2, 2)`.
* `Compatible`: band formulas that agree on overlaps.
* `field`: the glued field of compatible band formulas.

## Main results

* `exists_band`: every point with `q ≤ Q_N` lies in a band `n ≥ N` with `q ≤ Q_n < 2q`.
* `field_germ`, `field_smooth`: the glued field is the band formula near each point of a band,
  and is smooth on the sublevel set.
* `field_jet_bound_at`, `field_zero_germ`: jet bounds and zero germs pass to the glued field.
-/

noncomputable section

namespace NavierStokes.ValidDyadicBandCover

open Set Filter ProblemStatement PhysicalWaveSum
open scoped Topology ContDiff

/-- The open band `ℓ = n`: preterminal points with `q/Q_n ∈ (1/2, 2)`. -/
noncomputable def band (h : ℝ) (n : ℕ) : Set SpaceTime :=
  {w | w ∈ preterminal ∧ ChartScales.Q n / 2 < physicalQ h w ∧
    physicalQ h w < 2 * ChartScales.Q n}

/-- Band membership as `q/Q_n ∈ (1/2, 2)`. -/
theorem mem_band_iff {h : ℝ} {n : ℕ} {w : SpaceTime} :
    w ∈ band h n ↔ w ∈ preterminal ∧
      physicalQ h w / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 := by
  have hQ := ChartScales.Q_pos n
  simp only [band, Set.mem_ofPred_eq, mem_Ioo, lt_div_iff₀ hQ, div_lt_iff₀ hQ]
  constructor <;> rintro ⟨ht, hl, hr⟩ <;> refine ⟨ht, ?_, hr⟩ <;> linarith

/-- Bands are open, since `q` is continuous on the preterminal region. -/
theorem band_open {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (n : ℕ) :
    IsOpen (band h n) :=
  isOpen_iff_mem_nhds.mpr fun _ hw ↦
    have hc := (physicalQ_smoothAt hh hh1 hw.1).continuousAt
    inter_mem (preterminal_open.mem_nhds hw.1)
      (inter_mem (hc (isOpen_Ioi.mem_nhds hw.2.1)) (hc (isOpen_Iio.mem_nhds hw.2.2)))

/-- If `q ≤ Q_N`, some band `n ≥ N` contains the point with `q ≤ Q_n < 2q`. -/
theorem exists_band {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (N : ℕ)
    {w : SpaceTime} (ht : w ∈ preterminal) (hq : physicalQ h w ≤ ChartScales.Q N) :
    ∃ n : ℕ, N ≤ n ∧ w ∈ band h n ∧ physicalQ h w ≤ ChartScales.Q n := by
  obtain ⟨n, hn, hlo, hhi⟩ := PhysicalMeanJetBounds.exists_comparable_band N
    (physicalQ_pos hh hh1 ht) hq
  exact ⟨n, hn, ⟨ht, by linarith, by linarith [ChartScales.Q_pos n]⟩, hlo⟩

/-- Band indices `n ≥ N`. -/
abbrev Index (N : ℕ) := {n : ℕ // N ≤ n}

/-- The bands above `N`, as a chart family. -/
noncomputable def charts (h : ℝ) (N : ℕ) (n : Index N) : Set SpaceTime := band h n.val

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Band formulas agreeing on overlaps of bands. -/
def Compatible (h : ℝ) (N : ℕ) (f : ℕ → SpaceTime → E) : Prop :=
  ValidBandGluing.Compatible (charts h N) (fun n ↦ f n.val)

/-- The glued field of compatible band formulas. -/
noncomputable def field (h : ℝ) (N : ℕ) (f : ℕ → SpaceTime → E) : SpaceTime → E :=
  ValidBandGluing.representative (charts h N) (fun n ↦ f n.val)

omit [NormedSpace ℝ E] in
/-- On band `n`, the glued field is the band formula. -/
theorem field_eq {h : ℝ} {N n : ℕ} {f : ℕ → SpaceTime → E}
    (hf : Compatible h N f) (hn : N ≤ n) {w : SpaceTime} (hw : w ∈ band h n) :
    field h N f w = f n w :=
  ValidBandGluing.representative_eq_of_mem hf (i := ⟨n, hn⟩) hw

omit [NormedSpace ℝ E] in
/-- Near each point of band `n`, the glued field is the band formula. -/
theorem field_germ {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {N n : ℕ} {f : ℕ → SpaceTime → E} (hf : Compatible h N f)
    (hn : N ≤ n) {w : SpaceTime} (hw : w ∈ band h n) :
    field h N f =ᶠ[𝓝 w] f n :=
  ValidBandGluing.representative_germ (fun n : Index N ↦ band_open hh hh1 n.val)
    hf (i := ⟨n, hn⟩) hw

/-- The glued field is smooth on the sublevel set if each band formula is smooth on its band. -/
theorem field_smooth {h qbig : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {N : ℕ} {f : ℕ → SpaceTime → E} (hf : Compatible h N f)
    (hqbig : qbig ≤ ChartScales.Q N)
    (hs : ∀ n, N ≤ n → ContDiffOn ℝ ∞ (f n) (band h n)) :
    ContDiffOn ℝ ∞ (field h N f) (CutStageEstimates.physicalSublevel h qbig) :=
  (ValidBandGluing.representative_contDiffOn (fun n : Index N ↦ band_open hh hh1 n.val)
    hf (fun n : Index N ↦ hs n.val n.property)).mono fun _ hw ↦
    have ⟨n, hn, hb, _⟩ := exists_band hh hh1 N hw.1 (hw.2.le.trans hqbig)
    ValidBandGluing.mem_domain_iff.mpr ⟨⟨n, hn⟩, hb⟩

/-- A jet bound for the band formulas in the bands containing `w` with `q ≤ Q_n`
bounds the jet of the glued field at `w`. -/
theorem field_jet_bound_at {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {N : ℕ} {f : ℕ → SpaceTime → E} (hf : Compatible h N f)
    {w : SpaceTime} (ht : w ∈ preterminal) (hq : physicalQ h w ≤ ChartScales.Q N)
    (m : ℕ) {B : ℝ}
    (hb : ∀ n, N ≤ n → w ∈ band h n → physicalQ h w ≤ ChartScales.Q n →
      ‖iteratedFDeriv ℝ m (f n) w‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (field h N f) w‖ ≤ B := by
  obtain ⟨n, hn, hband, hcomp⟩ := exists_band hh hh1 N ht hq
  rw [((field_germ hh hh1 hf hn hband).iteratedFDeriv ℝ m).self_of_nhds]
  exact hb n hn hband hcomp

omit [NormedSpace ℝ E] in
/-- If every band formula vanishes near `w`, so does the glued field. This includes points on
the axis. -/
theorem field_zero_germ {h qbig : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {N : ℕ} {f : ℕ → SpaceTime → E} (hf : Compatible h N f)
    (hqbig : qbig ≤ ChartScales.Q N) {w : SpaceTime}
    (hw : w ∈ CutStageEstimates.physicalSublevel h qbig)
    (hz : ∀ n, N ≤ n → w ∈ band h n → f n =ᶠ[𝓝 w] fun _ ↦ 0) :
    field h N f =ᶠ[𝓝 w] fun _ ↦ 0 := by
  obtain ⟨n, hn, hband, _⟩ := exists_band hh hh1 N hw.1 (hw.2.le.trans hqbig)
  exact (field_germ hh hh1 hf hn hband).trans (hz n hn hband)

end NavierStokes.ValidDyadicBandCover
