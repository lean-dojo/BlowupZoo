/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Actual.Initial.Coherence
import NavierStokes.Actual.Primary.Covariance
import NavierStokes.Precision.PulseSize
import Questions.NavierStokes

/-!
# The stage-zero seed oscillation against the swirl of the base flow

## Motivation

Question `precision` (Hou's sixth question; the thought experiment `precision`): how many digits
would a computation need to see the waves beside the vortex? That depends on how small the waves
are next to the base flow, as a pointwise inequality with named parts. This file proves such an
inequality for the stage-zero waves in the chart of every band: at every strip point, the absolute
value of every component of the wave part is at most `K ε_n^(1/2) (max 1 S_n)^d` times the
absolute value of the azimuthal component of the base part.

## The idea

In the chart of band `n` the velocity of the construction is, in cylindrical components, the base
flow plus the mean corrections plus the oscillation (`CorrectionState.State.totalVelocity`). The
seed state `SelectedInitialCoherence.seed B N0` has zero mean correction, and its oscillation is the
sum of the primary pieces over the active labels, with their curl correction; the initialized state
of Proposition 9.5 is defined from it by the mean updates. This file bounds the seed oscillation by
the azimuthal component of the base flow at the same chart point.

Three facts are combined. First, at a strip point at most one signed piece is not zero, because the
slots of adjacent labels are disjoint; so the sum is as large as one piece, which the module
`PulseSize` bounds by `A ε_n^(1/2) (max 1 S_n)^d`. Second, where the piece of a label `L` is not
zero, the slow point lies in the carrier of `L` when it is read in the chart of the band `m` of `L`,
and there the swirl of the base flow is at least `1 / (4 M³)` (module `BaseFloor`). Third, the base
swirl in the chart of band `n` is `Q_n^A Q_m^(-A)` times the one in the chart of band `m`, and `Q_m
/ 8 ≤ Q_n`, so the floor costs the factor `8`: `1 / (32 M³) ≤ |base|` wherever a piece is active.
Where no piece is active the oscillation is zero. Dividing gives `K = 32 M³ A`.

## Main results

Every statement is for the selected construction with every budget `B` and every threshold `N0`,
and there for every band chart, every strip point, every angle and every component. `M` is the
constant of its prepared geometry, `ε_n = Q_n^h` and `S_n = n²`. The constants `A`, `K` and `d`
are existential.

* **construction** `velocity_eq_zero_of_ne`: at a strip point of a chart, at most one signed
  primary piece has a nonzero velocity (the slots of adjacent labels are disjoint).
* **construction** `abs_seed_oscillation_le`: there are `A ≥ 0` and `d` such that
  `|oscillation n (x, θ) i| ≤ A ε_n^(1/2) (max 1 S_n)^d` for every band `n`, every point `x` of
  the strip, every angle `θ` and every component `i`.
* **construction** `nativePoint_mem_carrier`: where the velocity of a piece is not zero, the slow
  point in the chart of the band of its label lies in the carrier of the label.
* **construction** `base_angular_eq`: the azimuthal component of the base flow in the chart of
  band `n` is `Q_n^A Q_m^(-A)` times the one in the chart of the band `m` of a label.
* **construction** `abs_base_angular_ge_of_window`: if the slow point of `x` in the chart of the
  band `m` of a label `L` lies in the carrier of `L`, and the dyadic log coordinate of the
  physical scale of `x` is at most `m + 2` (the upper edge of the window of `L`), then
  `1 / (32 M³) ≤ |base.angular n x|`.
* **construction** `abs_base_angular_ge_of_ne`: so `1 / (32 M³) ≤ |base.angular n x|` wherever a
  piece is active.
* **construction** `abs_seed_oscillation_le_base` (the waves against the base flow): there are
  `K ≥ 0` and `d` such that for every band `n`, every strip point `x` of the chart of band `n`,
  every angle `θ` and every component `i`,
  `|oscillation n (x, θ) i| ≤ K ε_n^(1/2) (max 1 S_n)^d |base.angular n x|`.
* **construction** `abs_seed_oscillation_le_base_of_le`: `K = 32 M³ A` serves for every pair
  `(A, d)` that bounds the absolute size of the oscillation on the strips.

## Relations

* Uses `PulseSize.abs_velocity_le` (one piece), `BaseFloor.prepared_abs_swirl_ge` (the floor on a
  carrier), and for "one piece per point" `SelectedPrimaryCovariance.piece_support`,
  `LabelSumBounds.closedWindow_adjacency` and the disjointness of `SelectedPrimary.slots`.

* `abs_seed_oscillation_le_base` is `abs_seed_oscillation_le` divided by
  `abs_base_angular_ge_of_ne`, which is `abs_base_angular_ge_of_window` at the label of the active
  piece.

* Used by `exists_isWaveBound` (module `Law`), which hands the pair `(K, d)` on as a parameter, and
  by `abs_curl_potential_le_swirl` (module `Physical`), the same bound for the physical fields at a
  space-time point. `abs_base_angular_ge_of_window` is stated for a label and a window so that the
  later stages can use it.

* At the chart point of a space-time point the seed oscillation and the base components are the
  rotating-frame components of physical fields multiplied by the same factor `Q_n^A`: the
  oscillation through `InitialPhysicalData.velocity_chart_slow` (the curl of the primary potential)
  and the base through `SelectedBaseResidual.velocityAtScale_eq_baseComponents`.

## What stays open

`A`, `K` and `d` come from existence statements and are not computed: `A` and `d` are the
constant and the degree of the wave class of order `1/2` after the edge weight is absorbed, and
`M` is the constant of the prepared geometry. The power of `S_n` is not shown to be `1/4`. So no
number of bits follows for the first pulse band; `NavierStokes.Precision.Law` states what follows
from `√ε (n⁴ - 1) ≤ 1` with the two unknowns `K` and `d` as parameters.

The statement is for the stage-zero seed oscillation: the primary waves with their curl
correction. The wave increments of the correction cycles and the mean corrections are not
included in this file. The comparison is with the azimuthal component of the base flow only. It
bounds each component of the oscillation, at chart points of the strip; where the oscillation
vanishes it says nothing. This file proves no lower bound for the waves; the module `Lower` proves
one for the radial component at one strip point of each large band (`Lower.exists_oscillation_ge`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.5 and Lemma 7.7: the primary waves in the wave class of order `1/2`;
  Proposition 9.5: the initial state; Lemma 6.1: the slots.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.Precision.WaveSize

open WeightedClasses CorrectionInitialization SelectedPrimaryBounds

variable {B N0 : ℕ}

/-! ### At most one piece at a point -/

/-- **At most one signed primary piece has nonzero velocity at a strip point.** At `(x, θ)` with
`x` in the strip of the chart of band `n`, two different signed labels do not both have a nonzero
velocity: their closed windows would share a point, so they would be adjacent, and the slots of
adjacent labels are disjoint.

Why it matters: the sum over the active labels has at most one nonzero term at each point, so no
factor for the number of labels enters the bound. Proof idea: a nonzero piece puts the point in the
closed window and in the slot of its label; two overlapping windows belong to adjacent labels, and
adjacent slots are disjoint. -/
@[answers precision : construction]
theorem velocity_eq_zero_of_ne {l l' : SelectedPrimary.Label B N0 × Fin 2} (hne : l ≠ l')
    (n : ℕ) {x : Point}
    (hx : x ∈ (BaseContextAssembly.nativeStrip SelectedPrimary.nominal
      SelectedPrimary.standardRegion).domain) (θ : ℝ)
    (h1 : (SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).velocity n (x, θ) ≠ 0) :
    (SelectedPrimary.piece SelectedPrimary.standardRegion l'.2 l'.1).velocity n (x, θ) = 0 := by
  by_contra h2
  have s1 := SelectedPrimaryCovariance.piece_support l n x hx θ
    (PrimaryPiece.velocity_tsupport_subset_tangent _ n (subset_tsupport _ h1))
  have s2 := SelectedPrimaryCovariance.piece_support l' n x hx θ
    (PrimaryPiece.velocity_tsupport_subset_tangent _ n (subset_tsupport _ h2))
  have hadj := LabelSumBounds.closedWindow_adjacency l.1.val.property.1 l'.1.val.property.1
    (fun he ↦ hne (SelectedPrimaryCovariance.signedLabelOf_injective he)) s1.1 s2.1
  exact Set.disjoint_left.1 (SelectedPrimary.slots.disjoint _ _ hadj) s1.2 s2.2

/-- A finite sum with at most one nonzero term, each term of absolute value at most `C ≥ 0`,
has absolute value at most `C`. -/
theorem abs_sum_le_of_single {ι : Type*} (s : Finset ι) (f : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hsingle : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a ≠ 0 → f b = 0) (hb : ∀ a ∈ s, |f a| ≤ C) :
    |∑ a ∈ s, f a| ≤ C := by
  classical
  by_cases h : ∃ a ∈ s, f a ≠ 0
  · obtain ⟨a, ha, hfa⟩ := h
    rw [Finset.sum_eq_single a (fun b hb' hba ↦ hsingle a ha b hb' (Ne.symm hba) hfa)
      (fun hna ↦ (hna ha).elim)]
    exact hb a ha
  · have hz : ∑ a ∈ s, f a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by_contra fun hfa ↦ h ⟨a, ha, hfa⟩
    rw [hz, abs_zero]
    exact hC

/-! ### The oscillation of the initial state -/

/-- **The stage-zero oscillation.** For the selected construction with budget `B` and threshold
`N0` there are `A ≥ 0` and `d` such that for every band `n`, every point `x` of the strip of the
chart, every angle `θ` and every component `i`, the oscillation of the seed state (the sum of the
primary pieces over the active labels, with their curl correction) satisfies
`|oscillation n (x, θ) i| ≤ A ε_n^(1/2) (max 1 S_n)^d`.

Why it matters: it is the absolute size of the stage-zero waves, with the constants of one piece
and no factor for the number of labels. Proof idea: by `velocity_eq_zero_of_ne` the sum is one
piece, which `PulseSize.abs_velocity_le` bounds. -/
theorem abs_seed_oscillation_le (B N0 : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ d : ℕ, ∀ (n : ℕ) (x : Point), x ∈ strip.domain → ∀ (θ : ℝ) (i : Fin 3),
      |(SelectedInitialCoherence.seed B N0).oscillation n (x, θ) i| ≤
        A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ d := by
  obtain ⟨A, hA, d, hb⟩ := PulseSize.abs_velocity_le B N0
  refine ⟨A, hA, d, fun n x hx θ i ↦ ?_⟩
  change |∑ l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n,
    (SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).velocity n (x, θ) i| ≤ _
  refine abs_sum_le_of_single _ _ ?_ (fun a _ b _ hab ha ↦ ?_)
    (fun a _ ↦ hb (a.2, a.1) n (x, θ) hx i)
  · exact mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (ChartScales.epsilon_pos _ n).le _))
      (pow_nonneg (zero_le_one.trans (BaseContextAssembly.one_le_slowScale n)) _)
  · have hv : (SelectedPrimary.piece SelectedPrimary.standardRegion a.2 a.1).velocity n (x, θ) ≠
        0 := fun hz ↦ ha (by rw [hz]; rfl)
    rw [velocity_eq_zero_of_ne hab n hx θ hv]
    rfl

/-! ### The base flow where a piece is active -/

open NavierStokes.SelectedPrimaryCovariance (commonAmplitude_zero_of_mask)

/-- The slow point of a chart point in the chart of the band of a label is continuous in the
chart point. -/
private theorem continuous_nativePoint (n : ℕ) (L : SelectedPrimary.Label B N0) :
    Continuous (fun y : Point × ℝ ↦ SelectedPrimaryCovariance.nativePoint n y.1 L) :=
  ((SelectedPrimary.nativeSlow_smooth L).continuous.comp
    (SelectedPrimary.toAbsolute_smooth n).continuous).comp continuous_fst

/-- **Where a piece is active, the point lies in the carrier of its label.** If the velocity of
the piece of a signed label `(L, j)` is not zero at a strip point `x` of the chart of band `n`,
then the slow point of `x` in the chart of the band of `L` lies in the carrier of `L`.

Why it matters: the floor of the base swirl (`BaseFloor.prepared_abs_swirl_ge`) holds on the
carrier of a label, so it holds where the piece of the label is active. Proof idea: the amplitude
of the piece carries the spatial mask of the label as a factor, the mask is supported in the
carrier, and the property passes to the closed support because the slow point depends
continuously on the chart point. -/
theorem nativePoint_mem_carrier (l : SelectedPrimary.Label B N0 × Fin 2) (n : ℕ) {x : Point}
    (hx : x ∈ strip.domain) (θ : ℝ)
    (hv : (SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).velocity n (x, θ) ≠ 0) :
    SelectedPrimaryCovariance.nativePoint n x l.1 ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier l.1 := by
  have ht : (x, θ) ∈ tsupport (SelectedPrimaryCovariance.cutAmplitude l.2 l.1 n) :=
    PrimaryPiece.velocity_tsupport_subset_tangent _ n (subset_tsupport _ hv)
  have hT := BaseContextAssembly.nativeStrip_time SelectedPrimary.nominal
    SelectedPrimary.standardRegion hx
  have hU : IsOpen (Prod.fst ⁻¹' strip.domain : Set (Point × ℝ)) :=
    strip.isOpen_domain.preimage continuous_fst
  have hS := PhysicalWaveSum.closed_property_on_tsupport hU
    (show (x, θ) ∈ (Prod.fst ⁻¹' strip.domain : Set (Point × ℝ)) from hx)
    (continuous_nativePoint n l.1).continuousAt (isClosed_tsupport _)
    (fun y hy hn ↦ SelectedPrimary.spatialMask_native_support l.1 _ (fun hm ↦ hn (by
      obtain ⟨y1, y2⟩ := y
      rw [SelectedPrimaryCovariance.cutAmplitude_eq_common l.2 l.1 n hy y2,
        commonAmplitude_zero_of_mask l.2 l.1 _ hm, smul_zero]))) ht
  exact PrimaryGeometryAssembly.native_support_in_carrier SelectedPrimary.nominal l.1
    ⟨hS, SelectedPrimaryCovariance.nativePoint_time n hT l.1⟩

/-- **The base swirl in two charts.** At a strip point `x` of the chart of band `n`, for a label
`L` of band `m` with slow point `p` of `x` in the chart of band `m`:
`base.angular n x = Q_n^A Q_m^(-A) (p.1 · F_m p)`, with `F_m` the normalized angular frequency of
the base flow in band `m` and `A = 1/2 + h`. Both sides are multiples of the azimuthal component
of the physical base velocity at the same space-time point.

Why it matters: it carries the floor of the swirl from the chart of the band of a label to the
chart of a neighbouring band. Proof idea: in the chart of band `n` the base swirl is `Q_n^A` times
the physical azimuthal velocity, in the chart of band `m` the frequency is `Q_m^A` times that
velocity divided by the normalized radius, and the two chart points are the same physical
point. -/
theorem base_angular_eq (n : ℕ) {x : Point} (hx : x ∈ strip.domain)
    (L : SelectedPrimary.Label B N0) :
    (SelectedPrimary.commonContext B).base.angular n x =
      ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h *
        ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A SelectedPrimary.h) *
        ((SelectedPrimaryCovariance.nativePoint n x L).1 *
          PrimaryGeometryAssembly.frequency SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (BaseChartJets.cellBand L)
            (SelectedPrimaryCovariance.nativePoint n x L)) := by
  have hT := BaseContextAssembly.nativeStrip_time SelectedPrimary.nominal
    SelectedPrimary.standardRegion hx
  have hR := BaseContextAssembly.nativeStrip_radius SelectedPrimary.nominal
    SelectedPrimary.standardRegion hx
  have hTm := SelectedPrimaryCovariance.nativePoint_time n hT L
  have hRm := SelectedPrimaryCovariance.nativePoint_radius n hR L
  have hQm := ChartScales.Q_pos (BaseChartJets.cellBand L)
  -- chart of band `n`: the base swirl is `Q_n^A` times the physical azimuthal velocity
  have hn := CommonBaseContext.context_angular_physical SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.upper B
    (CommonWindow.index SelectedPrimary.h) n hT hR
  -- chart of band `m`: the frequency is `Q_m^A` times that velocity divided by the radius
  have hm := BaseChartJets.frequency_eq_normalized_velocity
    (AnnularSlowBase.scales_strictMono SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.upper B) SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half hQm
    (AnnularSlowBase.coefficients_smooth SelectedPrimary.certificate SelectedPrimary.modulation)
    (C := SelectedPrimary.nominal.axis.normalization)
    (p := SelectedPrimaryCovariance.nativePoint n x L) hTm hRm
  -- the two chart points are the same physical point
  have hpos := SelectedPrimaryCovariance.nativePoint_position n x L
  have h0 : Real.sqrt (ChartScales.Q (BaseChartJets.cellBand L)) *
      (SelectedPrimaryCovariance.nativePoint n x L).1 =
      Real.sqrt (ChartScales.Q n) * x.1 := congrFun hpos 0
  have h1 : ChartScales.Q (BaseChartJets.cellBand L) ^ CoordinateAlgebra.D SelectedPrimary.h *
      (SelectedPrimaryCovariance.nativePoint n x L).2.1 =
      ChartScales.Q n ^ CoordinateAlgebra.D SelectedPrimary.h * x.2.1.2 := congrFun hpos 1
  have h2 : ChartScales.Q (BaseChartJets.cellBand L) *
      (SelectedPrimaryCovariance.nativePoint n x L).2.2 =
      ChartScales.Q n * x.2.1.1 := congrFun hpos 2
  have hband : BaseChartJets.bandPoint SelectedPrimary.h
      (ChartScales.Q (BaseChartJets.cellBand L)) (SelectedPrimaryCovariance.nativePoint n x L) =
      BaseContextAssembly.physicalPoint SelectedPrimary.h n x := by
    unfold BaseContextAssembly.physicalPoint BaseChartJets.bandPoint
    rw [h0, h1, h2]
    rfl
  have hA : ChartScales.Q (BaseChartJets.cellBand L) ^
      (-CoordinateAlgebra.A SelectedPrimary.h) *
      ChartScales.Q (BaseChartJets.cellBand L) ^ CoordinateAlgebra.A SelectedPrimary.h = 1 := by
    rw [← Real.rpow_add hQm, neg_add_cancel, Real.rpow_zero]
  -- insert the two chart identities; the radius cancels and `Q_m^(-A) Q_m^A = 1`
  change (CommonBaseContext.context SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.upper B (CommonWindow.index SelectedPrimary.h)).base.angular n x = _
  rw [hn]
  change _ = _ * ((SelectedPrimaryCovariance.nativePoint n x L).1 *
    BaseChartJets.frequency _ _ _ _ _ _)
  rw [hm, hband]
  change _ = _ * ((SelectedPrimaryCovariance.nativePoint n x L).1 *
    (_ * AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.upper B (BaseContextAssembly.physicalPoint SelectedPrimary.h n x) 1 /
      (SelectedPrimaryCovariance.nativePoint n x L).1))
  rw [mul_div_cancel₀ _ hRm.ne']
  linear_combination (-(ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h *
    AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.upper B (BaseContextAssembly.physicalPoint SelectedPrimary.h n x) 1)) * hA

/-- **The swirl of the base flow at a point of the window of a label.** Let `x` be a strip point
of the chart of band `n` and `L` a label of band `m`. If the slow point of `x` in the chart of
band `m` lies in the carrier of `L` and the dyadic log coordinate of the physical scale of `x` is
at most `m + 2`, then `1 / (32 M³) ≤ |base.angular n x|`, with `M` the constant of the prepared
geometry: the second hypothesis and the strip condition on `x` give `Q_m / 8 ≤ Q_n`, which
costs the factor `8` against the bound
`1 / (4 M³)` in the chart of band `m`.

Why it matters: this is the lower bound for the base part at the points where a wave is active; it
is stated for a label and a window so that later stages can use it. Proof idea: the floor `1 / (4
M³)` in the chart of the band `m` of the label (`BaseFloor.prepared_abs_swirl_ge`), the change of
chart `base_angular_eq`, and `Q_m / 8 ≤ Q_n`. -/
@[answers precision : construction]
theorem abs_base_angular_ge_of_window (L : SelectedPrimary.Label B N0) (n : ℕ) {x : Point}
    (hx : x ∈ strip.domain)
    (hcar : SelectedPrimaryCovariance.nativePoint n x L ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier L)
    (hupper : SquaredPartition.logCoordinate (SelectedPrimary.physicalScale n x) ≤
      (BaseChartJets.cellBand L : ℝ) + 2) :
    1 / (32 * (SelectedPrimary.choice B N0).prepared.M ^ 3) ≤
      |(SelectedPrimary.commonContext B).base.angular n x| := by
  have hM0 : 0 < (SelectedPrimary.choice B N0).prepared.M :=
    zero_lt_one.trans_le (SelectedPrimary.choice B N0).prepared.one_le_M
  -- the floor `1 / (4 M³)` of the swirl in the chart of the band `m` of the label
  have hfloor := BaseFloor.prepared_abs_swirl_ge (SelectedPrimary.choice B N0).prepared L hcar
  have hQn := ChartScales.Q_pos n
  have hQm := ChartScales.Q_pos (BaseChartJets.cellBand L)
  -- the band of the label: `Q_m / 8 ≤ Q_n`
  have hχ := ((BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal
    SelectedPrimary.standardRegion x).mp hx).1
  have hχ0 : 0 < SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) x.2.1 :=
    lt_trans (by norm_num) hχ.2.1
  have hs0 : 0 < SelectedPrimary.physicalScale n x := mul_pos hQn hχ0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogQ : Real.log (ChartScales.Q (BaseChartJets.cellBand L)) =
      -(BaseChartJets.cellBand L : ℝ) * Real.log 2 := by
    rw [← SquaredPartition.integerQ_nat, SquaredPartition.log_integerQ]
    simp only [Int.cast_natCast]
  have hlog : Real.log (ChartScales.Q (BaseChartJets.cellBand L) / 4) ≤
      Real.log (SelectedPrimary.physicalScale n x) := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [Real.log_div hQm.ne' (by norm_num), hlogQ, h4]
    unfold SquaredPartition.logCoordinate at hupper
    rw [div_le_iff₀ hlog2] at hupper
    linarith
  have hscale : ChartScales.Q (BaseChartJets.cellBand L) / 4 ≤
      SelectedPrimary.physicalScale n x :=
    (Real.log_le_log_iff (by positivity) hs0).1 hlog
  have h8 : ChartScales.Q (BaseChartJets.cellBand L) / 8 ≤ ChartScales.Q n := by
    have h1 : SelectedPrimary.physicalScale n x ≤ ChartScales.Q n * 2 :=
      mul_le_mul_of_nonneg_left hχ.2.2.le hQn.le
    linarith
  -- `0 ≤ A ≤ 1`, so the change of chart `Q_n^A Q_m^(-A)` is at least `(1/8)^A ≥ 1/8`
  have hA0 : 0 ≤ CoordinateAlgebra.A SelectedPrimary.h := by
    have := SelectedPrimary.outgoing.data.h_pos
    change 0 ≤ 1 / 2 + SelectedPrimary.h
    linarith
  have hA1 : CoordinateAlgebra.A SelectedPrimary.h ≤ 1 := by
    have := SelectedPrimary.outgoing.data.h_lt_half
    change 1 / 2 + SelectedPrimary.h ≤ 1
    linarith
  have hratio : (1 / 8 : ℝ) ≤ ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h *
      ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A SelectedPrimary.h) := by
    have hq : (1 / 8 : ℝ) ≤ ChartScales.Q n / ChartScales.Q (BaseChartJets.cellBand L) := by
      rw [le_div_iff₀ hQm]
      linarith
    calc
      (1 / 8 : ℝ) = (1 / 8 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 8 : ℝ) ^ CoordinateAlgebra.A SelectedPrimary.h :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hA1
      _ ≤ (ChartScales.Q n / ChartScales.Q (BaseChartJets.cellBand L)) ^
          CoordinateAlgebra.A SelectedPrimary.h := Real.rpow_le_rpow (by norm_num) hq hA0
      _ = _ := by
        rw [Real.div_rpow hQn.le hQm.le, Real.rpow_neg hQm.le, div_eq_mul_inv]
  have hpos : 0 < ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h *
      ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A SelectedPrimary.h) :=
    mul_pos (Real.rpow_pos_of_pos hQn _) (Real.rpow_pos_of_pos hQm _)
  -- change of chart: the swirl in band `n` is that factor times the swirl in band `m`
  rw [base_angular_eq n hx L, abs_mul, abs_of_pos hpos]
  calc
    1 / (32 * (SelectedPrimary.choice B N0).prepared.M ^ 3) =
        1 / 8 * (1 / (4 * (SelectedPrimary.choice B N0).prepared.M ^ 3)) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul hratio hfloor (by positivity) hpos.le

/-- **The swirl of the base flow where a piece is active.** If the velocity of the piece of a
signed label is not zero at a strip point `x` of the chart of band `n`, at some angle, then
`1 / (32 M³) ≤ |base.angular n x|`, with `M` the constant of the prepared geometry.

Why it matters: wherever a stage-zero wave is not zero the base swirl has a floor, so the wave can
be divided by it. Proof idea: `abs_base_angular_ge_of_window` at the label of the active piece;
`nativePoint_mem_carrier` gives the carrier and the support of the piece gives the window. -/
theorem abs_base_angular_ge_of_ne (l : SelectedPrimary.Label B N0 × Fin 2) (n : ℕ) {x : Point}
    (hx : x ∈ strip.domain) (θ : ℝ)
    (hv : (SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).velocity n (x, θ) ≠ 0) :
    1 / (32 * (SelectedPrimary.choice B N0).prepared.M ^ 3) ≤
      |(SelectedPrimary.commonContext B).base.angular n x| :=
  abs_base_angular_ge_of_window l.1 n hx (nativePoint_mem_carrier l n hx θ hv)
    (SelectedPrimaryCovariance.piece_support l n x hx θ
      (PrimaryPiece.velocity_tsupport_subset_tangent _ n (subset_tsupport _ hv))).1.1.2

/-! ### The waves against the base flow -/

/-- **The waves against the base flow, with the constant.** For the selected construction with
budget `B` and threshold `N0`: if `A` and `d` bound the stage-zero seed oscillation,
`|oscillation n (x, θ) i| ≤ A ε_n^(1/2) (max 1 S_n)^d` at every strip point of every band chart,
then at every strip point `x` of the chart of every band `n`, for every angle and every component,
`|oscillation n (x, θ) i| ≤ 32 M³ A ε_n^(1/2) (max 1 S_n)^d |base.angular n x|`, with `M` the
constant of the prepared geometry.

Why it matters: it says which constants are left: the constant `M` of the prepared geometry and a
pair `(A, d)` for the absolute size of the waves (`abs_seed_oscillation_le` gives one). Proof
idea: where the oscillation is not zero one piece is active, so the base component is at least
`1 / (32 M³)` (`abs_base_angular_ge_of_ne`); elsewhere the left side is zero. -/
@[answers precision : construction]
theorem abs_seed_oscillation_le_base_of_le (B N0 : ℕ) {A : ℝ} {d : ℕ}
    (hb : ∀ (n : ℕ) (x : Point), x ∈ strip.domain → ∀ (θ : ℝ) (i : Fin 3),
      |(SelectedInitialCoherence.seed B N0).oscillation n (x, θ) i| ≤
        A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ d)
    (n : ℕ) {x : Point} (hx : x ∈ strip.domain) (θ : ℝ) (i : Fin 3) :
    |(SelectedInitialCoherence.seed B N0).oscillation n (x, θ) i| ≤
      32 * (SelectedPrimary.choice B N0).prepared.M ^ 3 * A *
          ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ d *
        |(SelectedPrimary.commonContext B).base.angular n x| := by
  have hM := (SelectedPrimary.choice B N0).prepared.one_le_M
  have hM0 : 0 < (SelectedPrimary.choice B N0).prepared.M := zero_lt_one.trans_le hM
  have h1 := hb n x hx θ i
  have h5 : 0 ≤ A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
      BaseContextAssembly.slowScale n ^ d := (abs_nonneg _).trans h1
  by_cases hz : (SelectedInitialCoherence.seed B N0).oscillation n (x, θ) i = 0
  · -- no wave at this point: the left side is zero
    rw [hz, abs_zero]
    have h6 : 0 ≤ 32 * (SelectedPrimary.choice B N0).prepared.M ^ 3 := by positivity
    calc
      (0 : ℝ) ≤ 32 * (SelectedPrimary.choice B N0).prepared.M ^ 3 *
          (A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
            BaseContextAssembly.slowScale n ^ d) *
          |(SelectedPrimary.commonContext B).base.angular n x| :=
        mul_nonneg (mul_nonneg h6 h5) (abs_nonneg _)
      _ = _ := by ring
  · -- a wave at this point: one piece is active, so the base swirl has its floor
    have hsum : ∑ l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n,
        (SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).velocity n (x, θ) i ≠ 0 :=
      hz
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hv : (SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).velocity n (x, θ) ≠
        0 := fun h0 ↦ hl (by rw [h0]; rfl)
    have h2 := abs_base_angular_ge_of_ne l n hx θ hv
    have h3 : 1 ≤ 32 * (SelectedPrimary.choice B N0).prepared.M ^ 3 *
        |(SelectedPrimary.commonContext B).base.angular n x| := by
      have h4 := (div_le_iff₀ (by positivity : (0 : ℝ) <
        32 * (SelectedPrimary.choice B N0).prepared.M ^ 3)).1 h2
      linarith
    calc
      _ ≤ A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ d := h1
      _ ≤ A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ d *
          (32 * (SelectedPrimary.choice B N0).prepared.M ^ 3 *
            |(SelectedPrimary.commonContext B).base.angular n x|) :=
        le_mul_of_one_le_right h5 h3
      _ = _ := by ring

/-- **The waves against the base flow.** For the selected construction with budget `B` and
threshold `N0` there are `K ≥ 0` and `d` such that for every band `n`, every point `x` of the strip
of the chart of band `n`, every angle `θ` and every component `i`: the absolute value of the
stage-zero seed oscillation is at most `K ε_n^(1/2) (max 1 S_n)^d` times the absolute value of the
azimuthal component of the base flow at `x`. The statement only says that some `K ≥ 0` and `d`
exist; `abs_seed_oscillation_le_base_of_le` shows that `K = 32 M³ A` serves for every pair
`(A, d)` that bounds the absolute size of the oscillation. Where the oscillation vanishes the
inequality says nothing; where it does not, the base component is at least `1 / (32 M³)`
(`abs_base_angular_ge_of_ne`).

Why it matters: this gives a named pointwise relative upper bound for the seed oscillation: the
wave part, the base part, the points and the ratio are all named. It is an upper bound: it shows
smallness only in the bands where the factor `K ε_n^(1/2) (max 1 S_n)^d` is below `1`, and it is
no lower bound for the waves. Proof idea:
`abs_seed_oscillation_le_base_of_le` with a pair `(A, d)` given by `abs_seed_oscillation_le`. -/
@[answers precision : construction]
theorem abs_seed_oscillation_le_base (B N0 : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d : ℕ, ∀ (n : ℕ) (x : Point), x ∈ strip.domain →
      ∀ (θ : ℝ) (i : Fin 3),
      |(SelectedInitialCoherence.seed B N0).oscillation n (x, θ) i| ≤
        K * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ d *
          |(SelectedPrimary.commonContext B).base.angular n x| := by
  obtain ⟨A, hA, d, hb⟩ := abs_seed_oscillation_le B N0
  have hM0 : 0 < (SelectedPrimary.choice B N0).prepared.M :=
    zero_lt_one.trans_le (SelectedPrimary.choice B N0).prepared.one_le_M
  exact ⟨32 * (SelectedPrimary.choice B N0).prepared.M ^ 3 * A, by positivity, d,
    fun n x hx θ i ↦ abs_seed_oscillation_le_base_of_le B N0 hb n hx θ i⟩

end NavierStokes.Precision.WaveSize
