/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.Coordinates.GraphBounds
import NavierStokes.Torus.CommonCover.Solve
import NavierStokes.Torus.Patches.SquaredPartition
import NavierStokes.Profiles.Similarity.Profile

/-!
# Physical waves on common covers and locally finite label sums

A physical wave (Definition 6.5) is an amplitude on a covering torus times the native phase
character of its label. The amplitude may live on a common cover coarser than the native one
(Lemma 6.2): `downLift d` changes only the auxiliary coordinate, by the inverse `d`-th power of
the cover map, and costs the factor `coverBound Δ ^ m` in the `m`-th jet.

The label regions are the closed supports of the dyadic and slow masks. Regions meeting at a
point carry distinct colors of the slot coloring of Lemma 6.1, so at most
`paletteSize * (2H + 1)` wave indices are active near any point with `q > 0`. Hence masked label
sums are locally finite and smooth on `t < 1`, and their jets are bounded by
`paletteSize * (2H + 1)` times the largest active term.

## Main definitions

* `downLift`, `upLift`, `coverBound`: the change of cover and its norm bound.
* `commonLift`: the common-cover lift of a space-time point.
* `CarrierData`, `commonWave`, `globalWave`: the phase data of a label and its wave terms.
* `labelRegion`, `physicalMask`: the label regions and masks.
* `WaveFamily`: a family of waves indexed by `WaveIndex H`.

## Main results

* `common_stripped_physical_bound`, `common_carrier_physical_bound`: jet bounds on a common cover.
* `waveRegion_card_le`, `waveRegion_locallyFinite`: at most `paletteSize * (2H + 1)` active wave
  indices, and local finiteness.
* `masked_finsum_smooth`, `masked_finsum_jet_bound`: smoothness and jet bounds of masked sums.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Definition 6.5 and Lemmas 6.1 to 6.3: waves on a common cover and the bounded number of
  labels near a point.
-/

open NavierStokes.PhysicalGraphBounds (LiftPoint)
open NavierStokes.SlotColoring (Label Position)

noncomputable section

namespace NavierStokes.PhysicalWaveSum

open Set Function Filter
open ProblemStatement
open scoped Topology ContDiff BigOperators

/-- Change the auxiliary coordinate from the native to the common cover by the inverse `d`-th
cover power; the chart coordinate is unchanged. -/
noncomputable def downLift (d : ℕ) : LiftPoint →L[ℝ] LiftPoint :=
  (ContinuousLinearMap.id ℝ PhysicalGraphBounds.ChartPoint).prodMap
    ((CommonCoverSolve.coverPower d).symm : Plane →L[ℝ] Plane)

/-- Inverse of `downLift d`: apply the `d`-th cover power to the auxiliary coordinate. -/
noncomputable def upLift (d : ℕ) : LiftPoint →L[ℝ] LiftPoint :=
  (ContinuousLinearMap.id ℝ PhysicalGraphBounds.ChartPoint).prodMap
    (CommonCoverSolve.coverPower d : Plane →L[ℝ] Plane)

/-- Evaluation of `downLift`. -/
@[simp] theorem downLift_apply (d : ℕ) (y : LiftPoint) :
    downLift d y = (y.1, (CommonCoverSolve.coverPower d).symm y.2) := rfl

/-- Evaluation of `upLift`. -/
@[simp] theorem upLift_apply (d : ℕ) (y : LiftPoint) :
    upLift d y = (y.1, CommonCoverSolve.coverPower d y.2) := rfl

/-- `upLift d` undoes `downLift d`. -/
theorem upLift_downLift (d : ℕ) (y : LiftPoint) : upLift d (downLift d y) = y := by simp

/-- Common bound `1 + coveringBound Δ` for the operator norms of the cover changes of depth `≤ Δ`.
-/
noncomputable def coverBound (Δ : ℕ) : ℝ := 1 + CommonCoverSolve.coveringBound Δ

/-- `coverBound Δ ≥ 1`. -/
private theorem coverBound_ge_one (Δ : ℕ) : 1 ≤ coverBound Δ := by
  unfold coverBound
  linarith [CommonCoverSolve.coveringBound_pos Δ]

/-- `‖downLift d‖ ≤ coverBound Δ` for `d ≤ Δ`. -/
private theorem norm_downLift_le {d Δ : ℕ} (hd : d ≤ Δ) : ‖downLift d‖ ≤ coverBound Δ := by
  have hK := coverBound_ge_one Δ
  have hc := CommonCoverSolve.inverseCoveringNorm_le_bound hd
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) ?_
  intro y
  rw [downLift_apply, Prod.norm_def]
  apply max_le
  · exact (norm_fst_le y).trans (le_mul_of_one_le_left (norm_nonneg y) hK)
  · calc
      _ ≤ ‖((CommonCoverSolve.coverPower d).symm : Plane →L[ℝ] Plane)‖ * ‖y.2‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ CommonCoverSolve.coveringBound Δ * ‖y‖ :=
        mul_le_mul hc (norm_snd_le y) (norm_nonneg _) (CommonCoverSolve.coveringBound_pos Δ).le
      _ ≤ _ := by unfold coverBound; nlinarith [norm_nonneg y]

/-- The physical lift of label scale `n`, read on the common cover `d` levels below the native one.
-/
noncomputable def commonLift (h : ℝ) (n d : ℕ) : SpaceTime → LiftPoint :=
  downLift d ∘ PhysicalGraphBounds.physicalLift h n

/-- For `d ≤ i(n)` the auxiliary coordinate of the common lift is `J_g^(i(n)-d) Y`, where `Y` is the
native auxiliary coordinate. -/
theorem commonLift_formula (h : ℝ) (n d : ℕ) (hd : d ≤ ChartScales.nativeIndex h n)
    (w : SpaceTime) :
    commonLift h n d w =
      (PhysicalGraphBounds.physicalChart h n w,
        (SlotGeometry.cover ^ (ChartScales.nativeIndex h n - d))
          (PhysicalGraphBounds.radialProfile (ChartScales.radialExponent h)
            (PhysicalGraphBounds.radialProjection w) +
            w.1 • PhysicalGraphBounds.timeDirection)) := by
  apply Prod.ext
  · rfl
  · apply (CommonCoverSolve.coverPower d).injective
    simp only [commonLift, comp_apply, downLift_apply, PhysicalGraphBounds.physicalLift,
      ContinuousLinearEquiv.apply_symm_apply, CommonCoverSolve.coverPower_apply]
    rw [← _root_.mul_apply_eq_comp, ← pow_add, Nat.add_sub_of_le hd]
    rfl

/-- The common lift is smooth away from the axis `radialProjection w = 0`. -/
theorem commonLift_smoothAt (h : ℝ) (n d : ℕ) {w : SpaceTime}
    (hw : PhysicalGraphBounds.radialProjection w ≠ 0) : ContDiffAt ℝ ∞ (commonLift h n d) w :=
  (downLift d).contDiff.contDiffAt.comp w
    ((PhysicalGraphBounds.physicalChart_smooth h n).contDiffAt.prodMk
      (PhysicalGraphBounds.contDiffAt_nativeGraph h n hw))

/-- Precomposition with `downLift d`, `d ≤ Δ`, multiplies jet bounds up to order `m` by at most
`coverBound Δ ^ m`. -/
private theorem downLift_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : LiftPoint → E} (hf : ContDiff ℝ ∞ f) {d Δ m : ℕ} (hd : d ≤ Δ)
    (y : LiftPoint) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f (downLift d y)‖ ≤ B) :
    ∀ i ≤ m, ‖iteratedFDeriv ℝ i (f ∘ downLift d) y‖ ≤ B * coverBound Δ ^ m := by
  intro i hi
  have h := JetBounds.norm_jet_comp_linear (x := y) isOpen_univ hf.contDiffOn
    (downLift d) (mem_univ _) i
  apply h.trans
  exact mul_le_mul (hb i hi)
    ((pow_le_pow_left₀ (norm_nonneg _) (norm_downLift_le hd) i).trans
      (pow_le_pow_right₀ (coverBound_ge_one Δ) hi)) (by positivity) hB

/-- Descent from a common cover keeps the graph loss: if the jets of `f` at the common lift are
bounded by `A Q^g S^e`, then `‖D^m (f ∘ commonLift)(w)‖ ≤ C q^(g - (graphLoss m + 1))` on the
annulus, uniformly in the label and in `d ≤ Δ`. -/
theorem common_stripped_physical_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    (Δ m : ℕ) (g e A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ d : ℕ, d ≤ Δ →
      ∀ w : SpaceTime, PhysicalGraphBounds.scaledRadial n w ∈
        PhysicalGraphBounds.annulus a b → |w.1| ≤ 1 →
      ∀ q : ℝ, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ f : LiftPoint → E, ContDiff ℝ ∞ f →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i f (commonLift h n d w)‖ ≤
        A * ChartScales.Q n ^ g * ChartScales.S n ^ e) →
      ‖iteratedFDeriv ℝ m (f ∘ commonLift h n d) w‖ ≤
        C * q ^ (g - (PhysicalGraphBounds.graphLoss m + 1)) := by
  have hK : 0 ≤ coverBound Δ := zero_le_one.trans (coverBound_ge_one Δ)
  obtain ⟨C, hC, hb⟩ := PhysicalGraphBounds.stripped_class_physical_bound
    (E := E) (b := b) hh hh1 ha m
    g e (A * coverBound Δ ^ m) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro n hn d hd w hw ht q hq hlo hhi f hf hfb
  have hQ := ChartScales.Q_pos n
  have hS := ChartScales.S_pos (show 1 ≤ n by omega)
  apply hb n hn w hw ht q hq hlo hhi (f ∘ downLift d) (hf.comp (downLift d).contDiff)
  intro i hi
  have h := downLift_jet_bound hf hd (PhysicalGraphBounds.physicalLift h n w)
    (B := A * ChartScales.Q n ^ g * ChartScales.S n ^ e) (by positivity) hfb i hi
  exact h.trans_eq (by ring)

/-- Native phase data of one label: the polar chart, the slot center, the angular, axial and radial
frequencies, and the two slow profiles `F`, `G` of the phase. -/
structure CarrierData where
  /-- The polar chart of the phase. -/
  chart : PolarCharts.Index
  /-- The slot center. -/
  center : Plane
  /-- The angular frequency. -/
  angular : ℝ
  /-- The axial frequency. -/
  axial : ℝ
  /-- The radial frequency. -/
  radial : ℝ
  /-- The first slow profile of the phase. -/
  F : PhaseCalculus.Slow → ℝ
  /-- The second slow profile of the phase. -/
  G : PhaseCalculus.Slow → ℝ

/-- The native lifted phase of the carrier at scale `n`. -/
noncomputable def CarrierData.phase (c : CarrierData) (a h : ℝ) (n : ℕ) (r0 : ℝ) :
    LiftPoint → ℝ :=
  PhysicalGraphBounds.liftedPhase (PolarCharts.chart a c.chart) h n c.center r0
    c.angular c.axial c.radial c.F c.G

/-- One wave term: a common-cover amplitude times the native character
`exp(i k_n j Φ)` of harmonic `j`. -/
noncomputable def commonWave (a h : ℝ) (n d : ℕ) (r0 : ℝ) (c : CarrierData)
    (amp : LiftPoint → ℂ) (j : ℤ) (w : SpaceTime) : ℂ :=
  amp (commonLift h n d w) *
    PhysicalGraphBounds.character ((ChartScales.carrier h n : ℝ) * (j : ℝ))
      (c.phase a h n r0 (PhysicalGraphBounds.physicalLift h n w))

/-- A wave term with smooth amplitude and profiles is smooth away from the axis. -/
theorem commonWave_smoothAt {a : ℝ} (ha : 0 < a) (h : ℝ) (n d : ℕ) (r0 : ℝ)
    (c : CarrierData) {amp : LiftPoint → ℂ} (hamp : ContDiff ℝ ∞ amp)
    (hF : ContDiff ℝ ∞ c.F) (hG : ContDiff ℝ ∞ c.G) (j : ℤ) {w : SpaceTime}
    (hw : PhysicalGraphBounds.radialProjection w ≠ 0) :
    ContDiffAt ℝ ∞ (commonWave a h n d r0 c amp j) w := by
  have hp := PhysicalGraphBounds.liftedPhase_smooth (PolarCharts.chart_contDiff ha c.chart)
    h n c.center r0 c.angular c.axial c.radial hF hG
  have hl := (PhysicalGraphBounds.physicalChart_smooth h n).contDiffAt.prodMk
    (PhysicalGraphBounds.contDiffAt_nativeGraph h n hw)
  exact (hamp.contDiffAt.comp w (commonLift_smoothAt h n d hw)).mul
    ((PhysicalGraphBounds.character_smooth _).contDiffAt.comp w (hp.contDiffAt.comp w hl))

/-- Jet bound for a wave term: with amplitude jets `≤ A Q^g S^eAmp` at the common lift and profile
jets `≤ B S^eBase`, one has `‖D^m commonWave(w)‖ ≤ C q^(g - waveLoss h m)` on the support
geometry, uniformly in the label, the harmonic `|j| ≤ H`, the carrier and `d ≤ Δ`. -/
theorem common_carrier_physical_bound {h a b Z r0 P B eBase : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    (hZ : 0 ≤ Z) (hr0 : 0 ≤ r0) (hP : 1 ≤ P) (hB : 1 ≤ B) (heBase : 0 ≤ eBase)
    (Δ m : ℕ) (g eAmp A H : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ d : ℕ, d ≤ Δ →
      ∀ w : SpaceTime, PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a b →
      |w.1| ≤ 1 → ‖PhysicalGraphBounds.liftZT (PhysicalGraphBounds.physicalLift h n w)‖ ≤ Z →
      ∀ q : ℝ, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ (c : CarrierData) (amp : LiftPoint → ℂ) (j : ℤ),
      |c.angular| ≤ P → |c.axial| ≤ P → |c.radial| ≤ P →
      |PhysicalGraphBounds.etaCoordinate (PhysicalGraphBounds.nativeGraph h n w - c.center)| ≤ r0 →
      ContDiff ℝ ∞ amp → ContDiff ℝ ∞ c.F → ContDiff ℝ ∞ c.G → |(j : ℝ)| ≤ H →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i amp (commonLift h n d w)‖ ≤
        A * ChartScales.Q n ^ g * ChartScales.S n ^ eAmp) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i c.F
        (PhysicalGraphBounds.slotMap (PolarCharts.chart a c.chart)
          (ChartScales.timeCoefficient h n) c.center r0
            (PhysicalGraphBounds.physicalLift h n w)).1‖ ≤
            B * ChartScales.S n ^ eBase) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i c.G
        (PhysicalGraphBounds.slotMap (PolarCharts.chart a c.chart)
          (ChartScales.timeCoefficient h n) c.center r0
            (PhysicalGraphBounds.physicalLift h n w)).1‖ ≤
            B * ChartScales.S n ^ eBase) →
      ‖iteratedFDeriv ℝ m (commonWave a h n d r0 c amp j) w‖ ≤
        C * q ^ (g - PhysicalGraphBounds.waveLoss h m) := by
  have hK : 0 ≤ coverBound Δ := zero_le_one.trans (coverBound_ge_one Δ)
  obtain ⟨C, hC, hb⟩ := PhysicalGraphBounds.native_carrier_physical_bound (b := b)
    hh hh1 ha hZ hr0 hP hB heBase m g eAmp (A * coverBound Δ ^ m) H (by positivity) hH
  refine ⟨C, hC, ?_⟩
  intro n hn d hd w hw ht hz q hq hlo hhi c amp j hp hpz hx0 hslot hamp hF hG hj hab hFb hGb
  have hQ := ChartScales.Q_pos n
  have hS := ChartScales.S_pos (show 1 ≤ n by omega)
  apply hb n hn w hw ht hz q hq hlo hhi c.chart c.center c.angular c.axial c.radial hp hpz hx0 hslot
    (amp ∘ downLift d) c.F c.G j (hamp.comp (downLift d).contDiff) hF hG hj
  · intro i hi
    have hh := downLift_jet_bound hamp hd (PhysicalGraphBounds.physicalLift h n w)
      (B := A * ChartScales.Q n ^ g * ChartScales.S n ^ eAmp) (by positivity) hab i hi
    exact hh.trans_eq (by ring)
  · exact hFb
  · exact hGb

/-- The label region: the product of the closed supports of the dyadic mask and the slow mask of
the label. -/
noncomputable def labelRegion (D : ℝ) (L : Label) : Set (ℝ × Position) :=
  tsupport (SquaredPartition.dyadicMask (L.1 : ℤ)) ×ˢ
    tsupport (SquaredPartition.physicalSlowMask D L.1 L.2.1)

/-- Label regions are closed. -/
theorem labelRegion_closed (D : ℝ) (L : Label) : IsClosed (labelRegion D L) :=
  isClosed_closure.prod isClosed_closure

/-- The product of the dyadic mask and the slow mask of a label. -/
noncomputable def physicalMask (D : ℝ) (L : Label) (z : ℝ × Position) : ℝ :=
  SquaredPartition.dyadicMask (L.1 : ℤ) z.1 *
    SquaredPartition.physicalSlowMask D L.1 L.2.1 z.2

/-- The mask of a label is supported in its label region. -/
theorem physicalMask_support_subset (D : ℝ) (L : Label) :
    support (physicalMask D L) ⊆ labelRegion D L := by
  intro z hz
  obtain ⟨hd, hs⟩ := mul_ne_zero_iff.mp hz
  exact ⟨subset_tsupport _ hd, subset_tsupport _ hs⟩

/-- Points of a label region have `Q_n / 2 ≤ q ≤ 2 Q_n`. -/
theorem labelRegion_band {D : ℝ} {L : Label} {z : ℝ × Position}
    (hz : z ∈ labelRegion D L) :
    ChartScales.Q L.1 / 2 ≤ z.1 ∧ z.1 ≤ 2 * ChartScales.Q L.1 := by
  simpa only [SquaredPartition.dyadicMask_tsupport, SquaredPartition.integerQ_nat, mem_Icc]
    using hz.1

/-- Points of a label region have `q / 2 ≤ Q_n ≤ 2 q`. -/
theorem labelRegion_active_relation {D : ℝ} {L : Label} {z : ℝ × Position}
    (hz : z ∈ labelRegion D L) : z.1 / 2 ≤ ChartScales.Q L.1 ∧ ChartScales.Q L.1 ≤ 2 * z.1 := by
  have hb := labelRegion_band hz
  constructor <;> linarith [hb.1, hb.2]

/-- If `Q_n / 2 ≤ q ≤ 2 Q_n`, the dyadic log coordinate of `q` lies in `[n - 1, n + 1]`. -/
theorem logCoordinate_in_band {q : ℝ} (hq : 0 < q) {n : ℕ}
    (hlo : ChartScales.Q n / 2 ≤ q) (hhi : q ≤ 2 * ChartScales.Q n) :
    SquaredPartition.logCoordinate q ∈ Icc ((n : ℝ) - 1) ((n : ℝ) + 1) := by
  have hQ := ChartScales.Q_pos n
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogQ : Real.log (ChartScales.Q n) = -(n : ℝ) * Real.log 2 := by
    rw [← SquaredPartition.integerQ_nat, SquaredPartition.log_integerQ]
    simp only [Int.cast_natCast]
  have hl := Real.log_le_log (div_pos hQ (by norm_num : (0 : ℝ) < 2)) hlo
  have hu := Real.log_le_log hq hhi
  rw [Real.log_div hQ.ne' (by norm_num : (2 : ℝ) ≠ 0), hlogQ] at hl
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hQ.ne', hlogQ] at hu
  change (n : ℝ) - 1 ≤ -Real.log q / Real.log 2 ∧ -Real.log q / Real.log 2 ≤ (n : ℝ) + 1
  constructor
  · apply (le_div_iff₀ h2).mpr
    nlinarith
  · apply (div_le_iff₀ h2).mpr
    nlinarith

/-- Distinct labels whose regions share a point with `q > 0` are adjacent in the slot graph. -/
private theorem labelRegion_adjacency {D : ℝ} {L M : Label} {z : ℝ × Position}
    (hq : 0 < z.1) (hL : 1 ≤ L.1) (hM : 1 ≤ M.1) (hne : L ≠ M)
    (hzL : z ∈ labelRegion D L) (hzM : z ∈ labelRegion D M) : SlotColoring.Adj D L M := by
  have hl := logCoordinate_in_band hq (labelRegion_band hzL).1 (labelRegion_band hzL).2
  have hm := logCoordinate_in_band hq (labelRegion_band hzM).1 (labelRegion_band hzM).2
  have hLM : L.1 ≤ M.1 + 4 := by
    have h : (L.1 : ℝ) ≤ (M.1 : ℝ) + 4 := by linarith [hl.1, hm.2]
    exact_mod_cast h
  have hML : M.1 ≤ L.1 + 4 := by
    have h : (M.1 : ℝ) ≤ (L.1 : ℝ) + 4 := by linarith [hm.1, hl.2]
    exact_mod_cast h
  exact ⟨hL, hM, hne, hLM, hML, z.2,
    SquaredPartition.physicalSlowMask_tsupport_subset_physicalBox D hL _ _ hzL.2,
    SquaredPartition.physicalSlowMask_tsupport_subset_physicalBox D hM _ _ hzM.2⟩

/-- At a point with `q > 0`, the labels whose regions contain it carry distinct colors. -/
private theorem labelRegion_color_injective {D : ℝ} {z : ℝ × Position} (hq : 0 < z.1) :
    Set.InjOn SlotColoring.colorData {L : Label | 1 ≤ L.1 ∧ z ∈ labelRegion D L} := by
  intro L hL M hM hc
  by_contra hne
  exact SlotColoring.colorData_proper D
    (labelRegion_adjacency hq hL.1 hM.1 hne hL.2 hM.2) hc

/-- The number of colors of the slot coloring,
`Fintype.card SlotColoring.Palette = 2250` (`SlotColoring.palette_card`). Labels whose
regions meet at a point receive distinct colors, so at most `paletteSize` labels, and at
most `paletteSize * (2H + 1)` wave indices with harmonics `|j| ≤ H`, are active at any
point. This is the overlap constant in every locally finite label sum. -/
abbrev paletteSize : ℕ := 2250

/-- Parameters `(q, position)` with `q > 0`. -/
abbrev PositiveParam := Ioi (0 : ℝ) × Position

/-- The closed supports of the dyadic masks form a locally finite family on `q > 0`. -/
private theorem dyadic_closed_locallyFinite :
    LocallyFinite fun n : ℕ ↦ {q : Ioi (0 : ℝ) |
      (q : ℝ) ∈ tsupport (SquaredPartition.dyadicMask (n : ℤ))} := by
  have hc : Continuous (fun q : Ioi (0 : ℝ) ↦ SquaredPartition.logCoordinate q) :=
    ((continuous_subtype_val.log (fun q ↦ q.property.ne')).neg).div_const (Real.log 2)
  have hl :=
    (SquaredPartition.lineMask_locallyFinite.comp_injective
      Int.ofNat_injective).preimage_continuous hc
  apply hl.subset
  intro n q hq
  change SquaredPartition.logCoordinate q ∈ tsupport (SquaredPartition.lineMask (n : ℤ))
  rw [SquaredPartition.lineMask_tsupport]
  have hb : ChartScales.Q n / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * ChartScales.Q n := by
    simp only [SquaredPartition.dyadicMask_tsupport, SquaredPartition.integerQ_nat, mem_Icc] at hq
    exact hq
  simpa only [Int.cast_natCast] using logCoordinate_in_band q.property hb.1 hb.2

/-- The label regions form a locally finite family on `q > 0`. -/
private theorem labelRegion_locallyFinite (D : ℝ) :
    LocallyFinite fun L : Label ↦ {z : PositiveParam | ((z.1 : ℝ), z.2) ∈ labelRegion D L} := by
  have hb := dyadic_closed_locallyFinite.preimage_continuous
    (continuous_fst : Continuous (Prod.fst : PositiveParam → Ioi (0 : ℝ)))
  have hg (n : ℕ) : LocallyFinite fun k : SlotColoring.Grid ↦
      {z : PositiveParam | z.2 ∈ tsupport (SquaredPartition.physicalSlowMask D n k)} :=
    (SquaredPartition.physicalSlowMask_locallyFinite D n).closure.preimage_continuous continuous_snd
  have hs (n : ℕ) : LocallyFinite fun k : SlotColoring.Grid × Bool ↦
      {z : PositiveParam | z.2 ∈ tsupport (SquaredPartition.physicalSlowMask D n k.1)} := by
    simpa only [inter_univ] using SquaredPartition.locallyFinite_pair_inter (hg n)
      (fun _ ↦ locallyFinite_of_finite (fun _ : Bool ↦ (univ : Set PositiveParam)))
  exact SquaredPartition.locallyFinite_pair_inter hb hs

/-- Labels in the wave bands, `n ≥ 4`. -/
abbrev BandLabel := {L : Label // 4 ≤ L.1}
/-- Harmonics `j ∈ [-H, H]`. -/
abbrev Harmonic (H : ℕ) := ↥(Finset.Icc (-(H : ℤ)) (H : ℤ))
/-- Wave indices: a band label and a harmonic. -/
abbrev WaveIndex (H : ℕ) := BandLabel × Harmonic H

/-- `|j| ≤ H` for a harmonic `j`. -/
theorem harmonic_bound {H : ℕ} (j : Harmonic H) : |((j : ℤ) : ℝ)| ≤ (H : ℝ) := by
  have hj : |(j : ℤ)| ≤ (H : ℤ) := abs_le.mpr (Finset.mem_Icc.mp j.property)
  exact_mod_cast hj

/-- There are `2H + 1` harmonics. -/
private theorem harmonic_card (H : ℕ) : Fintype.card (Harmonic H) = 2 * H + 1 := by
  simp only [Harmonic, Fintype.card_coe, Int.card_Icc]
  omega

/-- The color of a wave index: the color of its label and its harmonic. -/
private noncomputable def waveColor {H : ℕ} (I : WaveIndex H) : SlotColoring.Palette × Harmonic H :=
  (SlotColoring.colorData I.1.val, I.2)

/-- At most `paletteSize * (2H + 1)` wave indices have label regions containing a given point with
`q > 0`. -/
theorem waveRegion_card_le {D : ℝ} {H : ℕ} {z : ℝ × Position} (hq : 0 < z.1)
    (s : Finset (WaveIndex H)) (hs : ∀ I ∈ s, z ∈ labelRegion D I.1.val) :
    s.card ≤ paletteSize * (2 * H + 1) := by
  classical
  have hi : Set.InjOn waveColor (s : Set (WaveIndex H)) := by
    intro I hI J hJ hcol
    change (SlotColoring.colorData I.1.val, I.2) = (SlotColoring.colorData J.1.val, J.2) at hcol
    have hlabel : I.1.val = J.1.val := labelRegion_color_injective hq
      ⟨by have := I.1.property; omega, hs I hI⟩
      ⟨by have := J.1.property; omega, hs J hJ⟩ (congrArg Prod.fst hcol)
    exact Prod.ext (Subtype.ext hlabel)
      (congrArg (fun z : SlotColoring.Palette × Harmonic H ↦ z.2) hcol)
  have hf : Function.Injective (fun I : s ↦ waveColor (H := H) I.val) := by
    intro I J he
    exact Subtype.ext (hi I.property J.property he)
  have hc := Fintype.card_le_of_injective (fun I : s ↦ waveColor (H := H) I.val) hf
  calc
    s.card ≤ Fintype.card (SlotColoring.Palette × Harmonic H) := by
      simpa only [Fintype.card_coe] using hc
    _ = _ := by rw [Fintype.card_prod, SlotColoring.palette_card, harmonic_card]

/-- The label regions indexed by wave indices form a locally finite family on `q > 0`. -/
private theorem waveRegion_locallyFinite (D : ℝ) (H : ℕ) :
    LocallyFinite fun I : WaveIndex H ↦
      {z : PositiveParam | ((z.1 : ℝ), z.2) ∈ labelRegion D I.1.val} := by
  have hb := (labelRegion_locallyFinite D).comp_injective
    (Subtype.val_injective : Function.Injective (fun L : BandLabel ↦ L.val))
  simpa only [inter_univ, Function.comp_def] using SquaredPartition.locallyFinite_pair_inter hb
    (fun _ ↦ locallyFinite_of_finite (fun _ : Harmonic H ↦ (univ : Set PositiveParam)))

/-- Spacetime before the blowup time: `t < 1`. -/
noncomputable def preterminal : Set SpaceTime := {w | w.1 < 1}

/-- The set `t < 1` is open. -/
theorem preterminal_open : IsOpen preterminal := isOpen_lt continuous_fst continuous_const

/-- The similarity coordinate `q` at a Cartesian spacetime point. -/
noncomputable def physicalQ (h : ℝ) (w : SpaceTime) : ℝ :=
  SimilarityProfile.q h (AxisymmetricFields.profilePoint w.1 w.2)

/-- `q > 0` before the blowup time. -/
theorem physicalQ_pos {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {w : SpaceTime} (hw : w ∈ preterminal) : 0 < physicalQ h w :=
  SimilarityProfile.q_pos hh hh1 hw

/-- `q` is smooth before the blowup time. -/
theorem physicalQ_smoothAt {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {w : SpaceTime} (hw : w ∈ preterminal) : ContDiffAt ℝ ∞ (physicalQ h) w :=
  (SimilarityProfile.q_smoothAt (p := AxisymmetricFields.profilePoint w.1 w.2) hh hh1 hw).comp w
    AxisymmetricFields.contDiff_profilePoint.contDiffAt

/-- The three physical variables whose rescalings enter the slow masks. -/
noncomputable def physicalPosition (w : SpaceTime) : Position :=
  ![PolarCharts.radius (PhysicalGraphBounds.radialProjection w), w.2 2, 1 - w.1]

/-- The slow physical position is continuous. -/
theorem physicalPosition_continuous : Continuous physicalPosition := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact PolarCharts.radius_continuous.comp PhysicalGraphBounds.radialProjection.continuous
  · exact ((AxisymmetricFields.projection 2).continuous.comp continuous_snd)
  · exact continuous_const.sub continuous_fst

/-- The mask parameters `(q, position)` of a spacetime point. -/
noncomputable def physicalParams (h : ℝ) (w : SpaceTime) : ℝ × Position :=
  (physicalQ h w, physicalPosition w)

/-- Outside `0 < h < 1/2` the coordinate `q` is the constant `1`. -/
theorem physicalQ_eq_one_of_not {h : ℝ} (hh : ¬ (0 < h ∧ h < 1 / 2)) :
    physicalQ h = fun _ ↦ 1 := by
  funext w
  simp only [physicalQ, SimilarityProfile.q_eq_one_of_not hh]

/-- The mask parameters are continuous before the blowup time. -/
theorem physicalParams_continuousAt {h : ℝ}
    {w : SpaceTime} (hw : w ∈ preterminal) : ContinuousAt (physicalParams h) w := by
  by_cases hc : 0 < h ∧ h < 1 / 2
  · exact (physicalQ_smoothAt hc.1 hc.2 hw).continuousAt.prodMk
      physicalPosition_continuous.continuousAt
  · have he : physicalParams h = fun w ↦ ((1 : ℝ), physicalPosition w) := by
      funext w; simp only [physicalParams, physicalQ_eq_one_of_not hc]
    rw [he]
    exact continuousAt_const.prodMk physicalPosition_continuous.continuousAt

/-- The mask parameters of a point with `t < 1`, as a point of `PositiveParam`. -/
noncomputable def positiveParams {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (w : preterminal) : PositiveParam :=
  (⟨physicalQ h w, physicalQ_pos hh hh1 w.property⟩, physicalPosition w)

/-- `positiveParams` is continuous. -/
private theorem positiveParams_continuous {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) :
    Continuous (positiveParams hh hh1) := by
  have hq : Continuous (fun w : preterminal ↦ physicalQ h w) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (physicalQ_smoothAt hh hh1 w.property).continuousAt.comp continuousAt_subtype_val
  exact (hq.subtype_mk _).prodMk (physicalPosition_continuous.comp continuous_subtype_val)

/-- The label region of a wave index is closed in `PositiveParam`. -/
private theorem waveRegion_closed (D : ℝ) {H : ℕ} (I : WaveIndex H) :
    IsClosed {z : PositiveParam | ((z.1 : ℝ), z.2) ∈ labelRegion D I.1.val} :=
  (labelRegion_closed D I.1.val).preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- For a locally finite family of closed sets, the indices whose set contains `x` form a finite set
`s`, and near `x` only indices from `s` occur. -/
private theorem active_neighborhood {ι X : Type*} [TopologicalSpace X]
    {V : ι → Set X} (hV : LocallyFinite V) (hc : ∀ i, IsClosed (V i)) (x : X) :
    ∃ s : Finset ι, (∀ i, i ∈ s ↔ x ∈ V i) ∧
      ∀ᶠ y in 𝓝 x, ∀ i, y ∈ V i → i ∈ s := by
  classical
  let s := (hV.point_finite x).toFinset
  refine ⟨s, fun i ↦ (hV.point_finite x).mem_toFinset, ?_⟩
  filter_upwards [hV.iInter_compl_mem_nhds hc x] with y hy
  intro i hi
  by_contra hn
  have hx : x ∉ V i := by simpa [s] using hn
  exact (mem_iInter₂.mp hy i hx) hi

/-- Before the blowup time, only the wave indices active at `w` occur in a neighborhood of `w`. -/
private theorem physical_active_neighborhood {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (H : ℕ) {w : SpaceTime} (hw : w ∈ preterminal) :
    ∃ s : Finset (WaveIndex H),
      (∀ I, I ∈ s ↔ physicalParams h w ∈ labelRegion (CoordinateAlgebra.D h) I.1.val) ∧
      ∀ᶠ y in 𝓝 w, y ∈ preterminal ∧
        ∀ I, physicalParams h y ∈ labelRegion (CoordinateAlgebra.D h) I.1.val → I ∈ s := by
  obtain ⟨s, hs, hnear⟩ := active_neighborhood (waveRegion_locallyFinite (CoordinateAlgebra.D h) H)
    (waveRegion_closed (CoordinateAlgebra.D h)) (positiveParams hh hh1 ⟨w, hw⟩)
  have hsub : ∀ᶠ y : preterminal in 𝓝 (⟨w, hw⟩ : preterminal),
      ∀ I, physicalParams h y ∈ labelRegion (CoordinateAlgebra.D h) I.1.val → I ∈ s :=
    (positiveParams_continuous hh hh1).continuousAt hnear
  obtain ⟨U, hU, hUs⟩ := (mem_nhds_subtype preterminal ⟨w, hw⟩ _).mp hsub
  refine ⟨s, hs, ?_⟩
  filter_upwards [hU, preterminal_open.mem_nhds hw] with y hy hyt
  exact ⟨hyt, hUs (show (⟨y, hyt⟩ : preterminal) ∈ Subtype.val ⁻¹' U from hy)⟩

/-- If every summand is nonzero only where its label is active, the finite sum `∑ᶠ` equals a sum
over the finite active set near each point with `t < 1`. -/
theorem masked_finsum_eventually {E : Type*} [AddCommMonoid E] {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {H : ℕ} (f : WaveIndex H → SpaceTime → E)
    (hsupp : ∀ I y, y ∈ preterminal → f I y ≠ 0 →
      physicalParams h y ∈ labelRegion (CoordinateAlgebra.D h) I.1.val)
    {w : SpaceTime} (hw : w ∈ preterminal) :
    ∃ s : Finset (WaveIndex H),
      (∀ I, I ∈ s ↔ physicalParams h w ∈ labelRegion (CoordinateAlgebra.D h) I.1.val) ∧
      (fun y ↦ ∑ᶠ I, f I y) =ᶠ[𝓝 w] fun y ↦ ∑ I ∈ s, f I y := by
  obtain ⟨s, hs, hn⟩ := physical_active_neighborhood hh hh1 H hw
  refine ⟨s, hs, ?_⟩
  filter_upwards [hn] with y hy
  apply finsum_eq_sum_of_support_subset
  intro I hI
  exact hy.2 I (hsupp I y hy.1 hI)

/-- A masked `∑ᶠ` of smooth summands is smooth on `t < 1`. -/
theorem masked_finsum_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {H : ℕ}
    (f : WaveIndex H → SpaceTime → E)
    (hf : ∀ I w, w ∈ preterminal → ContDiffAt ℝ ∞ (f I) w)
    (hsupp : ∀ I y, y ∈ preterminal → f I y ≠ 0 →
      physicalParams h y ∈ labelRegion (CoordinateAlgebra.D h) I.1.val) :
    ContDiffOn ℝ ∞ (fun y ↦ ∑ᶠ I, f I y) preterminal := by
  intro w hw
  obtain ⟨s, _, he⟩ := masked_finsum_eventually hh hh1 f hsupp hw
  exact ((ContDiffAt.sum (fun I _ ↦ hf I w hw)).congr_of_eventuallyEq he).contDiffWithinAt

/-- If each active summand has `‖D^m f_I(w)‖ ≤ B`, the masked sum has
`‖D^m (∑ᶠ f_I)(w)‖ ≤ paletteSize (2H + 1) B`. -/
theorem masked_finsum_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {H : ℕ}
    (f : WaveIndex H → SpaceTime → E)
    (hf : ∀ I w, w ∈ preterminal → ContDiffAt ℝ ∞ (f I) w)
    (hsupp : ∀ I y, y ∈ preterminal → f I y ≠ 0 →
      physicalParams h y ∈ labelRegion (CoordinateAlgebra.D h) I.1.val)
    {w : SpaceTime} (hw : w ∈ preterminal) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ I, physicalParams h w ∈ labelRegion (CoordinateAlgebra.D h) I.1.val →
      ‖iteratedFDeriv ℝ m (f I) w‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun y ↦ ∑ᶠ I, f I y) w‖ ≤ (paletteSize * (2 * H + 1) : ℕ) * B := by
  classical
  obtain ⟨s, hs, he⟩ := masked_finsum_eventually hh hh1 f hsupp hw
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply (u := s) (fun I _ ↦ (hf I w hw).of_le (by simp))]
  calc
    _ ≤ ∑ I ∈ s, ‖iteratedFDeriv ℝ m (f I) w‖ := norm_sum_le _ _
    _ ≤ ∑ _I ∈ s, B := Finset.sum_le_sum (fun I hI ↦ hb I ((hs I).mp hI))
    _ = (s.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      exact_mod_cast waveRegion_card_le (physicalQ_pos hh hh1 hw) s (fun I hI ↦ (hs I).mp hI)) hB

/-- If `g y ∈ S` wherever `f y ≠ 0` on an open set, with `S` closed and `g` continuous at `x`, then
`g x ∈ S` for every `x` in the closed support of `f`. -/
theorem closed_property_on_tsupport {E X Y : Type*} [Zero E]
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → E} {g : X → Y}
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U)
    (hg : ContinuousAt g x) {S : Set Y} (hS : IsClosed S)
    (hs : ∀ y ∈ U, f y ≠ 0 → g y ∈ S) (ht : x ∈ tsupport f) : g x ∈ S := by
  by_contra ho
  have he : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hU.mem_nhds hx, hg (hS.isOpen_compl.mem_nhds ho)] with y hy hys
    by_contra hfy
    exact hys (hs y hy hfy)
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) ht

/-- Every iterated derivative vanishes off the closed support. -/
theorem jet_zero_off_tsupport {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (m : ℕ) {x : E}
    (hx : x ∉ tsupport f) : iteratedFDeriv ℝ m f x = 0 :=
  not_not.1 fun hn ↦ hx (tsupport_iteratedFDeriv_subset m (subset_tsupport _ hn))

/-- The same carrier read in the polar chart `i`. -/
noncomputable def CarrierData.withChart (c : CarrierData) (i : PolarCharts.Index) : CarrierData :=
  {c with chart := i}

/-- A polar chart whose domain contains `x`, chosen when one exists. -/
noncomputable def chooseChart (a : ℝ) (x : Plane) : PolarCharts.Index := by
  classical
  exact if hi : ∃ i : PolarCharts.Index, x ∈ PolarCharts.chartDomain a i then
    Classical.choose hi else 0

/-- On the annulus the chosen chart contains the point. -/
theorem chooseChart_valid {a b : ℝ} (ha : 0 < a) {x : Plane}
    (hx : x ∈ PhysicalGraphBounds.annulus a b) : x ∈ PolarCharts.chartDomain
      a (chooseChart a x) := by
  obtain ⟨i, hi⟩ := PolarCharts.annulus_covered ha hx
  have he : ∃ j : PolarCharts.Index, x ∈ PolarCharts.chartDomain a j :=
    ⟨i, PolarCharts.sector_subset_chartDomain ha i hi⟩
  simp only [chooseChart, dite_eq_left he]
  exact Classical.choose_spec he

/-- The carrier harmonic in polar variables `(r, θ)`. -/
noncomputable def polarCarrier (c : CarrierData) (k : ℝ) (j : ℤ) (ε : ℝ)
    (zt : ℝ × ℝ) (v : ℝ) (rθ : Plane) : ℂ :=
  PhaseCalculus.harmonic k j ε c.angular c.axial c.radial c.F c.G ((rθ.1, zt), (rθ.2, v))

/-- `withChart i` sets the chart index to `i`. -/
@[simp] theorem withChart_chart (c : CarrierData) (i : PolarCharts.Index) :
    (c.withChart i).chart = i := rfl

/-- `withChart` keeps the center. -/
@[simp] theorem withChart_center (c : CarrierData) (i : PolarCharts.Index) :
    (c.withChart i).center = c.center := rfl

/-- The polar carrier does not depend on the chart index. -/
@[simp] theorem polarCarrier_withChart (c : CarrierData) (i : PolarCharts.Index)
    (k : ℝ) (j : ℤ) (ε : ℝ) (zt : ℝ × ℝ) (v : ℝ) :
    polarCarrier (c.withChart i) k j ε zt v = polarCarrier c k j ε zt v := rfl

/-- With integer angular mode `k · angular ∈ ℤ`, the polar carrier is `2π`-periodic in `θ`. -/
private theorem polarCarrier_periodic (c : CarrierData) (k : ℝ) (j : ℤ) (ε : ℝ)
    (zt : ℝ × ℝ) (v : ℝ) (m : ℤ) (hkp : k * c.angular = (m : ℝ)) :
    ∀ r : ℝ, Periodic (fun θ ↦ polarCarrier c k j ε zt v (r, θ)) (2 * Real.pi) := by
  intro r
  exact PhaseCalculus.harmonic_theta_periodic k j m ε c.angular c.axial c.radial c.F c.G
    (r, zt) v hkp

/-- A wave term in polar variables: amplitude times `polarCarrier`. -/
theorem commonWave_polar (a h : ℝ) (n d : ℕ) (r0 : ℝ) (c : CarrierData)
    (amp : LiftPoint → ℂ) (j : ℤ) (w : SpaceTime) :
    commonWave a h n d r0 c amp j w = amp (commonLift h n d w) *
      polarCarrier c (ChartScales.carrier h n) j (ChartScales.epsilon h n)
        (PhysicalGraphBounds.liftZT (PhysicalGraphBounds.physicalLift h n w))
        (PhysicalGraphBounds.slotTime h n c.center r0 w)
        (PolarCharts.chart a c.chart (PhysicalGraphBounds.scaledRadial n w)) := by
  unfold commonWave CarrierData.phase PhysicalGraphBounds.liftedPhase
  rw [Function.comp_apply, PhysicalGraphBounds.character_phase_eq_harmonic,
    PhysicalGraphBounds.slotMap_formula, PhysicalGraphBounds.liftXY_physicalLift]
  rfl

/-- With integer angular mode, the wave term does not depend on which valid polar chart is used. -/
theorem commonWave_charts_agree {a : ℝ} (ha : 0 < a) (h : ℝ) (n d : ℕ) (r0 : ℝ)
    (c : CarrierData) (amp : LiftPoint → ℂ) (j : ℤ) (w : SpaceTime)
    (m : ℤ) (hkp : (ChartScales.carrier h n : ℝ) * c.angular = (m : ℝ))
    (i k : PolarCharts.Index)
    (hi : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i)
    (hk : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a k) :
    commonWave a h n d r0 (c.withChart i) amp j w =
      commonWave a h n d r0 (c.withChart k) amp j w := by
  rw [commonWave_polar, commonWave_polar]
  simp only [withChart_center, withChart_chart, polarCarrier_withChart]
  have hp := polarCarrier_periodic c (ChartScales.carrier h n : ℝ) j (ChartScales.epsilon h n)
    (PhysicalGraphBounds.liftZT (PhysicalGraphBounds.physicalLift h n w))
    (PhysicalGraphBounds.slotTime h n c.center r0 w) m hkp
  have he := PolarCharts.chart_periodic_agree ha
    (polarCarrier c (ChartScales.carrier h n) j (ChartScales.epsilon h n)
      (PhysicalGraphBounds.liftZT (PhysicalGraphBounds.physicalLift h n w))
      (PhysicalGraphBounds.slotTime h n c.center r0 w)) hp i k hi hk
  exact congrArg (fun z : ℂ ↦ amp (commonLift h n d w) * z) he

/-- The wave term with the polar chart chosen pointwise; integrality of the angular mode makes the
choice immaterial. -/
noncomputable def globalWave (a h : ℝ) (n d : ℕ) (r0 : ℝ) (c : CarrierData)
    (amp : LiftPoint → ℂ) (j : ℤ) (w : SpaceTime) : ℂ :=
  commonWave a h n d r0 (c.withChart (chooseChart a (PhysicalGraphBounds.scaledRadial n w))) amp j w

/-- The wave vanishes where its amplitude vanishes. -/
theorem globalWave_eq_zero {a h r0 : ℝ} {n d : ℕ} {c : CarrierData}
    {amp : LiftPoint → ℂ} {j : ℤ} {w : SpaceTime} (hz : amp (commonLift h n d w) = 0) :
    globalWave a h n d r0 c amp j w = 0 := by simp only [globalWave, commonWave, hz, zero_mul]

/-- Near a point of a chart domain the global wave equals the wave term in that chart. -/
theorem globalWave_eventually_common {a b h r0 : ℝ} (ha : 0 < a) (n d : ℕ)
    (c : CarrierData) (amp : LiftPoint → ℂ) (j : ℤ) (m : ℤ)
    (hkp : (ChartScales.carrier h n : ℝ) * c.angular = (m : ℝ))
    (hs : ∀ y, amp (commonLift h n d y) ≠ 0 →
      PhysicalGraphBounds.scaledRadial n y ∈ PhysicalGraphBounds.annulus a b)
    {w : SpaceTime} (i : PolarCharts.Index)
    (hi : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    globalWave a h n d r0 c amp j =ᶠ[𝓝 w] commonWave a h n d r0 (c.withChart i) amp j := by
  filter_upwards [(PhysicalGraphBounds.scaledRadial n).continuous.continuousAt
    ((PolarCharts.chartDomain_open a i).mem_nhds hi)] with y hy
  by_cases hz : amp (commonLift h n d y) = 0
  · simp only [globalWave, commonWave, hz, zero_mul]
  · exact commonWave_charts_agree ha h n d r0 c amp j y m hkp _ i
      (chooseChart_valid ha (hs y hz)) hy

/-- Where the global wave is nonzero, its amplitude is nonzero. -/
theorem globalWave_ne_zero_amp {a h r0 : ℝ} {n d : ℕ} {c : CarrierData}
    {amp : LiftPoint → ℂ} {j : ℤ} {w : SpaceTime}
    (hw : globalWave a h n d r0 c amp j w ≠ 0) : amp (commonLift h n d w) ≠ 0 :=
  fun hz ↦ hw (globalWave_eq_zero hz)

/-- The closed support of the global wave keeps the support geometry of its amplitude: annulus,
slow bound `Z` and slot width `r0`. -/
theorem globalWave_tsupport_geometry {a b h r0 Z : ℝ} {n d : ℕ} (c : CarrierData)
    (amp : LiftPoint → ℂ) (j : ℤ)
    (hs : ∀ y, amp (commonLift h n d y) ≠ 0 →
      PhysicalGraphBounds.scaledRadial n y ∈ PhysicalGraphBounds.annulus a b ∧
      ‖PhysicalGraphBounds.liftZT (PhysicalGraphBounds.physicalLift h n y)‖ ≤ Z ∧
      |PhysicalGraphBounds.etaCoordinate (PhysicalGraphBounds.nativeGraph h n y - c.center)| ≤ r0)
    {w : SpaceTime} (hw : w ∈ tsupport (globalWave a h n d r0 c amp j)) :
    PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a b ∧
      ‖PhysicalGraphBounds.liftZT (PhysicalGraphBounds.physicalLift h n w)‖ ≤ Z ∧
      |PhysicalGraphBounds.etaCoordinate
        (PhysicalGraphBounds.nativeGraph h n w - c.center)| ≤ r0 := by
  have hZ : Continuous fun w ↦
      PhysicalGraphBounds.liftZT (PhysicalGraphBounds.physicalLift h n w) := by
    have he : (fun w ↦ PhysicalGraphBounds.liftZT (PhysicalGraphBounds.physicalLift h n w)) =
        fun w : SpaceTime ↦ (ChartScales.Q n ^ (-CoordinateAlgebra.D h) * w.2 2,
          (1 - w.1) / ChartScales.Q n) := by
      funext w
      simp only [PhysicalGraphBounds.liftZT_apply, PhysicalGraphBounds.physicalLift,
        PhysicalGraphBounds.physicalChart, PhysicalGraphBounds.chartLinear_apply]
      ext <;> simp [Real.rpow_neg_one, div_eq_mul_inv]
      ring
    rw [he]
    exact (continuous_const.mul ((AxisymmetricFields.projection 2).continuous.comp
      continuous_snd)).prodMk ((continuous_const.sub continuous_fst).div_const _)
  have hη : Continuous fun w ↦ PhysicalGraphBounds.etaCoordinate
      (PhysicalGraphBounds.nativeGraph h n w - c.center) := by
    simp_rw [map_sub, PhysicalGraphBounds.etaCoordinate_nativeGraph]
    exact (continuous_const.mul continuous_fst).sub continuous_const
  refine ⟨?_, ?_, ?_⟩
  · exact closed_property_on_tsupport isOpen_univ (mem_univ w)
      (PhysicalGraphBounds.scaledRadial n).continuous.continuousAt
      (PhysicalGraphBounds.isCompact_annulus a b).isClosed
      (fun y _ hy ↦ (hs y (globalWave_ne_zero_amp hy)).1) hw
  · exact closed_property_on_tsupport isOpen_univ (mem_univ w)
      hZ.norm.continuousAt isClosed_Iic
      (fun y _ hy ↦ (hs y (globalWave_ne_zero_amp hy)).2.1) hw
  · exact closed_property_on_tsupport isOpen_univ (mem_univ w)
      hη.abs.continuousAt isClosed_Iic
      (fun y _ hy ↦ (hs y (globalWave_ne_zero_amp hy)).2.2) hw

/-- A family of waves indexed by `WaveIndex H`: a cover gap and a carrier per band label, and a
common-cover amplitude per wave index. -/
structure WaveFamily (H : ℕ) where
  /-- The cover gap of each band label. -/
  gap : BandLabel → ℕ
  /-- The carrier of each band label. -/
  carrier : BandLabel → CarrierData
  /-- The common-cover amplitude of each wave index. -/
  amplitude : WaveIndex H → LiftPoint → ℂ

/-- The wave of index `I`. -/
noncomputable def WaveFamily.term {H : ℕ} (f : WaveFamily H) (a h r0 : ℝ)
    (I : WaveIndex H) : SpaceTime → ℂ :=
  globalWave a h I.1.val.1 (f.gap I.1) r0 (f.carrier I.1) (f.amplitude I) I.2.val

/-- The real part of a complex number placed in the `i`-th coordinate of space. -/
noncomputable def realCoordinate (i : Fin 3) : ℂ →L[ℝ] ℝ^3 :=
  Complex.reCLM.smulRight (coordinateVector i)

/-- Evaluation of `realCoordinate`. -/
@[simp] theorem realCoordinate_apply (i : Fin 3) (z : ℂ) :
    realCoordinate i z = z.re • coordinateVector i := rfl

/-- `‖realCoordinate i‖ ≤ 1`. -/
theorem norm_realCoordinate_le (i : Fin 3) : ‖realCoordinate i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro z
  rw [realCoordinate_apply, norm_smul, coordinateVector, PiLp.norm_single, norm_one,
    mul_one, one_mul]
  exact Complex.abs_re_le_norm z

end NavierStokes.PhysicalWaveSum
