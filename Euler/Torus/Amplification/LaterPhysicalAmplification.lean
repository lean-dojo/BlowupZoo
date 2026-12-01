/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/LaterPhysicalAmplification.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.LocalizedAmplitudeComparison
public import Euler.Torus.Amplification.LocalizedSeed
public import Euler.Torus.Amplification.PhysicalGrowthPropagator
public import Euler.Torus.Flow.Piola
public import Euler.Torus.Induction.ChildEstimates
public import Euler.Torus.Induction.ParentVelocityEstimates
public import Euler.Torus.Launch.FirstWaveInitialization
public import Euler.Torus.Launch.FrameCouplingVariation
public import Euler.Torus.Limit.EulerLimitClosure
public import Euler.Torus.Limit.InductiveActivationClock
public import Euler.Torus.Limit.PeriodicEulerLimit
public import Euler.Torus.Schedule.InductionAmplificationSmallness
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Choosing a later wave: the amplification window of a stage of Theorem 7.1

For a later wave, the comparison runs over the gradient of the parent at the origin, and we check
its hypotheses on the frequency schedule.
`TorusEuler.MovingWaveVector.exists_frequencySchedule_selectLaterWave`: if the first frequency is
large and the scheduled bounds hold, there is a growing wave of frequency `freq (j + 2)` with its
first crossing in the first half of its interval. The record
`TorusEuler.MovingWaveVector.LaterWaveSelection` also holds the smallness conditions and
`CenterWaveOn`, and `Euler.Torus.Induction.StageConstruction` applies the theorem to the stages of
the induction.

## Motivation

Theorem 7.1 of the paper builds wave `j ≥ 2` over the parent `U_{j-1}`. Its proof (Section 7.2,
items 2 and 3) applies the comparison of Section 2.2 at the origin, in the setting of
Section 6.2: once the preceding wave is fully switched on, the gradient of the parent at the
origin is `∇U_{j-2}(t, 0) + 𝐚 ⊗ κ + E_c`, the splitting (6.5). Do the hypotheses of the comparison
hold for the stages of the construction, with constants that do not depend on `j`, and does the
next crossing come early enough? This module answers both. It builds the data of the comparison
from property (T4) of the preceding stage, bounds the error `δ` by (6.6), verifies the smallness
(2.5) on the schedule (1.14), and selects the wave: its first crossing lies in the first half of
its time interval, and the two conditions (5.5) hold with `D = λ_{j-1}⁹`. This is how the
induction for Theorem 1.1 passes the growth from one wave to the next.

## The idea

Write `μ` for the frequency of the parent, `L` for the logarithmic gain of the new wave and
`L'` for the gain of the wave after it. At the activation time the preceding stage gives the
coupling ratio `ε = L⁻²`, a first coupling `π ≤ ν ≤ 4π` and a strength `σ` between `c μ^(1/4)`
and `C μ^(1/4) L²`. So the growth rate `r = √(2σν)` lies between multiples of `μ^(1/8)` and
`μ^(1/8) L`. The time interval of the wave has the length `2τ` with `τ = μ^(-1/8) L'³`, so its
length in the clock of the wave, `2rτ`, is at least two and at most a multiple of `L'⁴`.

The older gradient `B = ∇U_{j-2}(t, 0)` and its time derivative are bounded by powers of the
frequency before `μ`, which are small powers of `μ`, and `|E_c| ≤ μ^(-1/4)`. The bound (6.6),
`δ ≤ 8 [ 2τ (‖B‖² + ‖∂ₜB‖)/η + ‖B‖/r + ‖E_c‖/ν ]`, then makes `δ` a negative power of `μ` times
powers of the gains. The gains are at most `(log μ)²` by (1.15), so for a large first frequency
every such product is small, and (2.5) holds with a fixed constant. The right end of the bracket
of Proposition 2.6 is `2(ε ε')^(-1/2) = 2LL'` in the clock of the wave, which is at most `rτ`:
the first crossing lies in the first half of the interval. Finally the two constants of (6.7),
`C S` and `2/(νε)`, are at most `μ`, hence at most `D = μ⁹`.

The bounds on `B` come from the equation `∂ₜU = -ℙ div(U ⊗ U) + R` of a stage, (7.5), and from
Bernstein's inequality for fields with bounded frequencies; this gives (7.6).

In Lean the frequencies are a sequence `freq`. For an index `j` the older velocity has the
frequency `freq j`, the parent `μ = freq (j + 1)`, the new wave `freq (j + 2)`, and
`L = 4 log (freq (j + 3))`, `L' = 4 log (freq (j + 4))`. This is step `j + 2` of the paper.

## Main results

* **definition** `TorusEuler.MovingWaveVector.LaterPhysicalWindow` and
  `TorusEuler.MovingWaveVector.LaterWaveSelection`: the data of the comparison over the central
  gradient of a parent; and the selected wave with its window, the smallness (2.5), its first
  crossing in the first half of the interval and the two conditions (5.5).
* **family** `TorusEuler.MovingWaveVector.exists_laterPhysicalWindow_of_stage`: the data exist on
  `[t₀, finish]` if, on a larger interval, the preceding pair is nonzero, perpendicular and
  solves the wave equations over `∇older(t, 0)`, the gradient of the parent at the origin is
  `∇older(t, 0) + cutoff(t) 𝐚 ⊗ κ + E(t)`, the cutoff equals one on `[t₀, finish]`, both central
  gradients are continuous there, `older` is divergence free at the origin, and both couplings
  are positive at `t₀`.
* **family** `TorusEuler.MovingWaveVector.PhysicalAmplification.errorSize_le_of_older_gradient`:
  the bound (6.6) with the constant `8`, for data on `[t₀, finish]` with `ε ≤ 1` whose older
  gradient has a time derivative, in terms of bounds for `B`, `∂ₜB` and `E`.
* **all** `TorusEuler.exists_parent_projectedMomentum_bounds`: there are `N ≥ 1` and `K ≥ 0`
  such that every velocity that is smooth on `[0, T] × ℝ³`, periodic and divergence free, with
  `|U| ≤ old`, frequencies at most `2 old⁵`, `old ≥ N`, and with a residual
  `R = ℙ(∂ₜU + (U·∇)U)` of size `|R| ≤ μ⁻³`, `μ ≥ 1`, satisfies (7.5), has a smooth residual
  with frequencies at most `4 old⁵`, and has `|∇U| ≤ old⁹`, `|∂ₜ∇U| ≤ old¹⁸` and
  `|∇R| ≤ K old⁵ μ⁻³` at every point and at every time of `[0, T]`.
* **family** `TorusEuler.exists_frequencySchedule_laterPhysicalWindow`: for every `C₀` and all
  `c, C > 0` there is `N₀` such that, on every schedule (1.14) with first frequency at least
  `N₀`, the scheduled bounds on `ε`, `σ`, `ν`, `B`, `∂ₜB`, `E` and the bound (6.6) imply: the
  window has length at least two, (2.5) holds with `C₀`, the next ratio is at most `ε/32`, and
  the right end of the crossing bracket is at most `rτ`.
* **family** `TorusEuler.MovingWaveVector.PhysicalAmplification.exists_later_center_bounds`: for
  every `C > 0` there is `N > 1` such that, for data with `ν ≥ π` and `ε = L⁻²`, if `μ ≥ N`,
  `0 < L ≤ (log μ)²` and `r ≤ √(8Cπ) μ^(1/8) L`, then `252 e S ≤ μ⁹` and `2/(νε) ≤ μ⁹`.
* **family** (the strength bounds of (7.3))
  `TorusEuler.MovingWaveVector.PhysicalAmplification.GrowingCrossing.strength_bounds_for_next`:
  for a growing wave of frequency `λ` with peak `λ^(-3/4)`, `ε = Lprev⁻²`, next ratio `L⁻²`,
  `Lprev ≥ 1` and `640 Lprev ≤ L`: at the crossing
  `(e⁻¹/4) λ^(1/4) ≤ |κ||𝐚| ≤ 18e³ λ^(1/4) L²`.
* **family** (the launch covector of Section 6.2)
  `TorusEuler.MovingWaveVector.PhysicalAmplification.GrowingCrossing.transport_launch_covector`:
  if the gradient of the data is the central gradient of an odd periodic parent with flow `X`,
  the vector `k_* = λ (D_aX(t₀, 0))ᵀ E₃(t₀)` is nonzero and its transport by the flow is the wave
  vector of the selected wave on `[t₀, finish]`.
* **family** `TorusEuler.MovingWaveVector.exists_frequencySchedule_selectLaterWave`: for all
  `c, C > 0` there are `C₀ ≥ 240` and `N₀` such that, on every schedule with first frequency at
  least `N₀` and for every `j`, data over the parent with `finish = start + 2τ`, `ε = L⁻²`,
  `c μ^(1/4) ≤ σ ≤ C μ^(1/4) L²`, `π ≤ ν ≤ 4π`, `‖B‖ ≤ (freq j)⁹`, `‖∂ₜB‖ ≤ (freq j)¹⁸` and
  `‖E‖ ≤ μ^(-1/4)` have a selected wave of frequency `freq (j + 2)`, with next ratio `L'⁻²` and
  `D = μ⁹`.

## Relations

The data `TorusEuler.MovingWaveVector.PhysicalAmplification` and the passage to normalized time
are from `Euler.Torus.Amplification.PhysicalAmplification`. The growing wave with its first
crossing is `TorusEuler.MovingWaveVector.PhysicalAmplification.exists_growingCrossing`
(`Euler.Torus.Amplification.PhysicalAmplificationCrossing`), and the two conditions are
`TorusEuler.LocalizedAmplitude.exists_laterWave_centerWaveOn_threshold`
(`Euler.Torus.Amplification.LocalizedSeed`). The estimate (6.6) is
`TorusEuler.MovingWaveVector.amplificationPhysicalError_le_movingFrame`
(`Euler.Torus.Launch.FrameCouplingVariation`). The smallness on the schedule is
`TorusEuler.exists_induction_amplification_step_comparison`
(`Euler.Torus.Schedule.InductionAmplificationSmallness`), with
`TorusEuler.couplingRatioOfGain_step`, `TorusEuler.crossingClock_le_endpointHalfLength`
(`Euler.Torus.Schedule.InductionScales`) and `TorusEuler.activationGrowthRate_bounds`
(`Euler.Torus.Limit.InductiveActivationClock`). The bounds (7.6) are
`TorusEuler.exists_parentDerivedLowBounds` (`Euler.Torus.Induction.ParentVelocityEstimates`).

The induction uses the module in `Euler.Torus.Induction.StageConstruction`:
`TorusEuler.InductiveEulerTip.exists_laterPhysicalWindow` applies
`exists_laterPhysicalWindow_of_stage`, `TorusEuler.exists_inductiveEulerTip_olderGradient_threshold`
applies `TorusEuler.exists_older_central_gradient_raw_bounds_of_projectedMomentum`, and
`TorusEuler.exists_inductiveEulerTip_laterWave_threshold` applies
`exists_frequencySchedule_selectLaterWave`.
`TorusEuler.InductiveEulerStage.exists_onSlab_threshold` (`Euler.Torus.Induction.ParentGeometry`)
uses `exists_parent_projectedMomentum_bounds`, and `Euler.Torus.Induction.LaterWaveSelection` uses
the strength bounds and the transport of the launch covector.

## What stays open

The splitting (T4) of the preceding stage, the values `ε`, `ν`, `σ` at the preceding crossing
and the bound on `E` are hypotheses here; the induction supplies them. The bound `π ≤ ν ≤ 4π`
along all crossings is proved in `Euler.Torus.Induction.CumulativeCouplings`. The thresholds `N₀`
and `C₀` are not computed. The module works at the origin only: the localization of the wave
near the origin and the bound for the switching term, which uses (6.8), are in
`Euler.Torus.Amplification.LocalizedSeed` and `Euler.Torus.Induction.WaveSwitchBound`.
-/

@[expose] public section

open ContinuousLinearMap Set UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace TorusEuler.MovingWaveVector

open AmplificationCrossing (crossingHorizon)

/-- A parent stored on its smooth closed slab has a continuous actual
central gradient on every comparison subslab. -/
theorem continuousOn_central_gradient_of_smooth
    {u : Velocity} {T start finish : ℝ}
    (hT : 0 < T) (hStart : 0 ≤ start) (hFinish : finish ≤ T)
    (hU : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Vec3))) :
    ContinuousOn (fun t => fderiv ℝ (u t) 0) (Icc start finish) := by
  have hGrad : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => fderiv ℝ (u z.1) z.2)
      (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    contDiffOn_spatialDerivative_of_joint_contDiff (uniqueDiffOn_Icc hT) (by simpa using hU)
  let e : ℝ → ℝ × Vec3 := fun t => (t, 0)
  have he : Continuous e := continuous_id.prodMk continuous_const
  have hm : MapsTo e (Icc start finish) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    fun _ ht => mem_prod.mpr ⟨⟨hStart.trans ht.1, ht.2.trans hFinish⟩, mem_univ _⟩
  exact hGrad.continuousOn.comp he.continuousOn hm

/-- The exact older pair, older gradient and correction underlying a
physical comparison. Its strain is the gradient of the actual parent.

For velocities `older` and `parent`, a pair `(kp, ap)`, an error `E` and times `t₀`, `finish`,
this record holds a datum `physical` of the comparison of Section 2.2 on `[t₀, finish]`, with
activation time `t₀`, such that: its preceding wave is `(kp, ap)`; its older gradient is
`B(t) = ∇older(t, 0)`; its error is `E`; and its full gradient `B + ap ⊗ kp + E` equals
`∇parent(t, 0)` on `[t₀, finish]`. So it is the splitting (6.5) of the paper together with the
hypotheses of the comparison: continuity, trace zero, the wave equations of the preceding pair
over `B`, and positive couplings at `t₀`. `exists_laterPhysicalWindow_of_stage` constructs the
record from a stage, and `exists_frequencySchedule_selectLaterWave` selects the next wave over
it. -/
structure LaterPhysicalWindow (older parent : Velocity) (kp ap : ℝ → Space)
    (E : ℝ → Space →L[ℝ] Space) (t₀ finish : ℝ) where
  physical : PhysicalAmplification (Icc t₀ finish) t₀
  preceding_vector_eq : physical.kp = kp
  preceding_amplitude_eq : physical.ap = ap
  older_gradient_eq : physical.B = fun t => fderiv ℝ (older t) 0
  error_eq : physical.E = E
  parent_gradient_eq : EqOn physical.gradient (fun t => fderiv ℝ (parent t) 0) (Icc t₀ finish)

/-- The completed cutoff in (T4) constructs a physical amplification window
over the actual new parent. The physical error field is the given stage
error, whose continuity follows from the gradient splitting.

Let `[t₀, finish]` be a nonempty interval inside `[startPrev, endPrev]`. Suppose that on
`[startPrev, endPrev]` the pair `(kp, ap)` is nonzero and perpendicular and solves the wave
equations (2.1) over `∇older(t, 0)`, and that there
`∇parent(t, 0) = ∇older(t, 0) + cutoff(t) ap ⊗ kp + E(t)`, which is the splitting in (T4) of
Theorem 7.1. Suppose that on `[t₀, finish]` the cutoff equals one, the two gradients at the
origin are continuous in time and `older` is divergence free at the origin, and that at `t₀`
the couplings `ν = E₁·B E₂` and `η = E₃·B E₂` of `B = ∇older(t₀, 0)` in the frame of the pair
are positive. Then a `LaterPhysicalWindow` exists. No bound on `E` is assumed here.

The induction uses this to start the choice of wave `j` from stage `j - 1`
(`InductiveEulerTip.exists_laterPhysicalWindow`). The proof reads off the fields of the record;
continuity of `E` follows because `E` is the difference of continuous functions on
`[t₀, finish]`, and trace zero is the vanishing of the divergence. -/
theorem exists_laterPhysicalWindow_of_stage
    {older parent : Velocity} {kp ap : ℝ → Space}
    {E : ℝ → Space →L[ℝ] Space} {cutoff : ℝ → ℝ}
    {startPrev endPrev t₀ finish : ℝ}
    (hTime : t₀ ≤ finish) (hSlab : Icc t₀ finish ⊆ Icc startPrev endPrev)
    (hOlder : ContinuousOn (fun t => fderiv ℝ (older t) 0) (Icc t₀ finish))
    (hParent : ContinuousOn (fun t => fderiv ℝ (parent t) 0) (Icc t₀ finish))
    (hDiv : ∀ t ∈ Icc t₀ finish, divergence (older t) 0 = 0)
    (hPair : ∀ t ∈ Icc startPrev endPrev,
      kp t ≠ 0 ∧ ap t ≠ 0 ∧ ⟪kp t, ap t⟫_ℝ = 0)
    (hk : ∀ t ∈ Icc startPrev endPrev, HasDerivWithinAt kp
      (-((fderiv ℝ (older t) 0).adjoint (kp t))) (Icc startPrev endPrev) t)
    (ha : ∀ t ∈ Icc startPrev endPrev, HasDerivWithinAt ap
      (affineWaveAmplitudeOperator (fderiv ℝ (older t) 0) (kp t) (ap t))
      (Icc startPrev endPrev) t)
    (hT4 : ∀ t ∈ Icc startPrev endPrev,
      fderiv ℝ (parent t) 0 = fderiv ℝ (older t) 0 +
        cutoff t • (innerSL ℝ (kp t)).smulRight (ap t) + E t)
    (hComplete : ∀ t ∈ Icc t₀ finish, cutoff t = 1)
    (hν : 0 < entry (frame kp ap t₀) (fderiv ℝ (older t₀) 0) 0 1)
    (hη : 0 < entry (frame kp ap t₀) (fderiv ℝ (older t₀) 0) 2 1) :
    Nonempty (LaterPhysicalWindow older parent kp ap E t₀ finish) := by
  let I := Icc t₀ finish
  let B (t : ℝ) := fderiv ℝ (older t) 0
  let M (t : ℝ) := fderiv ℝ (parent t) 0
  let R (t : ℝ) := InnerProductSpace.rankOne ℝ (ap t) (kp t)
  have hSplit (t : ℝ) (ht : t ∈ I) : M t = B t + R t + E t := by
    simpa only [M, B, R, InnerProductSpace.rankOne_def, hComplete t ht, one_smul] using
      hT4 t (hSlab ht)
  have hkc : ContinuousOn kp I := (HasDerivWithinAt.continuousOn hk).mono hSlab
  have hac : ContinuousOn ap I := (HasDerivWithinAt.continuousOn ha).mono hSlab
  have hR : ContinuousOn R I := by
    let L : Space →L[ℝ] Space →L[ℝ] (Space →L[ℝ] Space) := InnerProductSpace.rankOne ℝ
    exact (L.continuous.comp_continuousOn hac).clm_apply hkc
  have hE : ContinuousOn E I :=
    ((hParent.sub hOlder).sub hR).congr fun t ht => by
      change E t = M t - B t - R t
      rw [hSplit t ht]
      abel
  let w : PhysicalAmplification I t₀ :=
    { kp := kp
      ap := ap
      B := B
      E := E
      compact := isCompact_Icc
      activation := left_mem_Icc.mpr hTime
      older_continuous := hOlder
      error_continuous := hE
      trace_zero := fun t ht => (divergence_eq_trace_fderiv (older t) 0).symm.trans (hDiv t ht)
      preceding_data := fun t ht => hPair t (hSlab ht)
      preceding_vector := fun t ht => (hk t (hSlab ht)).mono hSlab
      preceding_amplitude := fun t ht => (ha t (hSlab ht)).mono hSlab
      first_coupling_positive := hν
      third_coupling_positive := hη }
  exact ⟨⟨w, rfl, rfl, rfl, rfl, fun t ht => (hSplit t ht).symm⟩⟩

namespace PhysicalAmplification

/-- The explicit physical-frame estimate (6.6) for the actual older
gradient on a closed comparison slab.

Let `w` be a datum of the comparison on `[t₀, finish]` with `ε = η/ν ≤ 1`. Suppose the older
gradient `B` has the time derivative `Bt` within `[t₀, finish]`, and `‖B‖ ≤ Bmax`,
`‖Bt‖ ≤ Btmax`, `‖E‖ ≤ Emax` there. Then the error `δ = w.errorSize` of (2.4) satisfies
`0 ≤ δ ≤ 8 ((finish - t₀) (Bmax² + Btmax)/η + Bmax/r + Emax/ν)`, where `ν`, `η` are the two
couplings at `t₀` and `r` is the growth rate. This is (6.6) with the constant `8`.
`exists_frequencySchedule_selectLaterWave` inserts the bounds of the schedule into it. The
proof is `amplificationPhysicalError_le_movingFrame`: the frame of the preceding wave turns at a
rate of at most `2 ‖B‖`, which bounds the variation of the two couplings over the interval. -/
theorem errorSize_le_of_older_gradient {t₀ finish Bmax Btmax Emax : ℝ}
    (w : PhysicalAmplification (Icc t₀ finish) t₀)
    (hRatio : w.ratio ≤ 1)
    (Bt : ℝ → Space →L[ℝ] Space)
    (hBd : ∀ t ∈ Icc t₀ finish, HasDerivWithinAt w.B (Bt t) (Icc t₀ finish) t)
    (hB : ∀ t ∈ Icc t₀ finish, ‖w.B t‖ ≤ Bmax)
    (hBt : ∀ t ∈ Icc t₀ finish, ‖Bt t‖ ≤ Btmax)
    (hE : ∀ t ∈ Icc t₀ finish, ‖w.E t‖ ≤ Emax) :
    0 ≤ w.errorSize ∧ w.errorSize ≤
      8 * ((finish - t₀) * (Bmax ^ 2 + Btmax) / w.thirdCoupling +
        Bmax / w.rate + Emax / w.firstCoupling) := by
  have hsome := w.preceding_data t₀ w.activation
  have hrate := normalized_rates_of_physical_error
    (e := w.basis) (B := w.B) (E := w.E) w.compact w.activation
    (orthonormal_movingFrame hsome.1 hsome.2.1 hsome.2.2) w.continuousOn_basis
    w.older_continuous w.error_continuous w.initialStrength_pos w.first_coupling_positive
    w.third_coupling_positive hRatio
  refine ⟨hrate.1, ?_⟩
  have hη : w.thirdCoupling ≤ w.firstCoupling := by
    have h := (div_le_iff₀ w.first_coupling_positive).mp hRatio
    rwa [one_mul] at h
  exact amplificationPhysicalError_le_movingFrame (k := w.kp) (a := w.ap) (B := w.B)
    (E := w.E) w.activation.2 w.rate_pos w.trace_zero w.preceding_data w.preceding_vector
    (fun t ht => by simpa only [affineWaveAmplitudeOperator_apply] using w.preceding_amplitude t ht)
    hBd hB hBt hE w.third_coupling_positive hη

/-- The frozen shear is the physical rate divided by twice the first
coupling. -/
theorem shear_eq_rate_div_firstCoupling {I : Set ℝ} {t₀ : ℝ}
    (w : PhysicalAmplification I t₀) :
    w.shear = w.rate / (2 * w.firstCoupling) := by
  have hν : 0 < 2 * w.firstCoupling := mul_pos (by norm_num) w.first_coupling_positive
  have hsq : w.rate ^ 2 = 2 * w.initialStrength * w.firstCoupling :=
    amplificationGrowthRate_sq w.initialStrength_pos w.first_coupling_positive
  unfold shear
  apply (div_eq_div_iff w.rate_pos.ne' hν.ne').mpr
  rw [← pow_two]
  rw [hsq]
  ring


/-- Both center bounds in (5.5) fit the same parameter (D=mu^9)
as the actual parent gradient.

For every `CStrength > 0` there is `N > 1` such that the following holds for every datum `w` of
the comparison and all `μ ≥ N` and `L` with `0 < L ≤ (log μ)²`. If the first coupling satisfies
`ν ≥ π`, the coupling ratio is `ε = L⁻²` and the rate satisfies
`r ≤ √(8 CStrength π) μ^(1/8) L`, then `252 e S ≤ μ⁹` and `2/(ν ε) ≤ μ⁹`, where `S` is the shear
ratio. The two left sides are the constants of the estimates (6.7) for a later wave, so the two
conditions (5.5) hold with `D = μ⁹`, the same number that bounds the gradient of the parent.
`exists_frequencySchedule_selectLaterWave` uses the theorem. The proof: `S = r/(2ν) ≤ r/2`
and `1/ε = L²`, and for large `μ` a constant times `L` is at most `μ^(7/8)` and `2 L²` is at most
`μ`, because `L ≤ (log μ)²`. -/
theorem exists_later_center_bounds (CStrength : ℝ) (hCStrength : 0 < CStrength) :
    ∃ N : ℝ, 1 < N ∧
      ∀ {I : Set ℝ} {t₀ μ L : ℝ} (w : PhysicalAmplification I t₀),
        N ≤ μ → 0 < L → L ≤ (Real.log μ) ^ 2 →
        Real.pi ≤ w.firstCoupling →
        w.ratio = couplingRatioOfGain L →
        w.rate ≤ Real.sqrt (8 * CStrength * Real.pi) * μ ^ (1 / 8 : ℝ) * L →
        252 * Real.exp 1 * w.shear ≤ μ ^ 9 ∧
          2 / (w.firstCoupling * w.ratio) ≤ μ ^ 9 := by
  -- two requirements on `μ`: a multiple of `L` is at most `μ^(7/8)`, and `2 L²` is at most `μ`
  let Cr := Real.sqrt (8 * CStrength * Real.pi)
  let coefficients (i : Bool) := if i then 126 * Real.exp 1 * Cr else (2 : ℝ)
  let exponent (i : Bool) := if i then (1 : ℕ) else 2
  let decay (i : Bool) := if i then (7 / 8 : ℝ) else 1
  have hCoef : ∀ i, 0 ≤ coefficients i := by intro i; cases i <;> dsimp [coefficients, Cr] <;> positivity
  have hDecay : ∀ i, 0 < decay i := by intro i; cases i <;> norm_num [decay]
  obtain ⟨N, hN, hBudget⟩ := exists_uniform_log_gain_budget coefficients exponent decay hCoef hDecay
  refine ⟨N, hN, ?_⟩
  intro I t₀ μ L w hμ hL hLog hν hRatio hRate
  have hμ₁ : 1 ≤ μ := hN.le.trans hμ
  have hμ₀ : 0 < μ := zero_lt_one.trans_le hμ₁
  have hBig : μ ≤ μ ^ 9 := le_self_pow₀ hμ₁ (by decide)
  have hOne : 1 ≤ w.firstCoupling := by linarith [Real.pi_gt_three, hν]
  have hOneTwo : 2 ≤ 2 * w.firstCoupling := by linarith
  have h1 : 126 * Real.exp 1 * Cr * L ≤ μ ^ (7 / 8 : ℝ) := by
    simpa [coefficients, exponent, decay] using
      hBudget μ hμ L hL.le hLog true
  have h2' : 2 * L ^ 2 ≤ μ := by
    simpa [coefficients, exponent, decay] using hBudget μ hμ L hL.le hLog false
  have hPowers : μ ^ (7 / 8 : ℝ) * μ ^ (1 / 8 : ℝ) = μ := by
    rw [← Real.rpow_add hμ₀, show (7 / 8 + 1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one]
  -- the bound for the shear ratio `S = r/(2ν)`, then the bound for `2/(νε) ≤ 2 L²`
  constructor
  · calc
      252 * Real.exp 1 * w.shear = (252 * Real.exp 1) * (w.rate / (2 * w.firstCoupling)) := by
        rw [w.shear_eq_rate_div_firstCoupling]
      _ ≤ (252 * Real.exp 1) * (w.rate / 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left w.rate_pos.le (by norm_num) hOneTwo)
          (by positivity)
      _ = (126 * Real.exp 1) * w.rate := by ring
      _ ≤ (126 * Real.exp 1) * (Cr * μ ^ (1 / 8 : ℝ) * L) :=
        mul_le_mul_of_nonneg_left hRate (by positivity)
      _ = (126 * Real.exp 1 * Cr * L) * μ ^ (1 / 8 : ℝ) := by ring
      _ ≤ μ ^ (7 / 8 : ℝ) * μ ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = μ := hPowers
      _ ≤ _ := hBig
  · calc
      2 / (w.firstCoupling * w.ratio) ≤ 2 / w.ratio :=
        div_le_div_of_nonneg_left (by norm_num) w.ratio_pos
          (le_mul_of_one_le_left w.ratio_pos.le hOne)
      _ = 2 * L ^ 2 := by rw [hRatio, couplingRatioOfGain, div_inv_eq_mul]
      _ ≤ μ := h2'
      _ ≤ _ := hBig

end PhysicalAmplification

end TorusEuler.MovingWaveVector


namespace TorusEuler

/-- The common upper strength constant also gives the reciprocal lower
constant used in the central-wave induction invariant. -/
theorem inductionCrossingStrengthConstants :
    2 ≤ 18 * Real.exp 3 ∧ (18 * Real.exp 3)⁻¹ ≤ Real.exp (-1) / 4 := by
  have hehi : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
  have hprod : Real.exp (-1) * Real.exp 3 = Real.exp 2 := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have he₂ : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  refine ⟨by linarith, ?_⟩
  rw [← one_div]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [he₂, hprod])

namespace MovingWaveVector.PhysicalAmplification

variable {I : Set ℝ} {t₀ T scale peak next : ℝ}
  {w : PhysicalAmplification I t₀}

/-- At the prescribed peak the previous crossing supplies the two strength
bounds for the next activation, with the same constants for all gains.

Let `d` be a growing wave of frequency `scale > 0` over a datum `w`, with its maximum normalized
to `scale^(-3/4)` and with the next ratio `L⁻²`. If the coupling ratio of `w` is `Lprev⁻²` with
`Lprev ≥ 1` and `640 Lprev ≤ L`, then at the crossing the strength `|κ| |𝐚|` of the wave lies
between `(e⁻¹/4) scale^(1/4)` and `18 e³ scale^(1/4) L²`. These are the strength bounds of (7.3)
in Theorem 7.1, with constants that do not depend on the step; they are the input for the choice
of the wave after this one (`InductiveEulerTip.SelectedLaterInput.strength_at_crossing`). The
proof inserts `(ε ε₊)^(-1/2) = Lprev L` into the bounds (2.14) of the crossing and uses
`1 ≤ Lprev L ≤ L²`. -/
theorem GrowingCrossing.strength_bounds_for_next
    {Lprev L : ℝ} (hscale : 0 < scale) (hLprev : 1 ≤ Lprev) (hstep : 640 * Lprev ≤ L)
    (hratio : w.ratio = couplingRatioOfGain Lprev)
    (d : w.GrowingCrossing T scale (scale ^ (-(3 / 4 : ℝ))) (couplingRatioOfGain L)) :
    (Real.exp (-1) / 4) * scale ^ (1 / 4 : ℝ) ≤
      ‖d.waveVector d.crossing‖ * ‖d.amplitude d.crossing‖ ∧
    ‖d.waveVector d.crossing‖ * ‖d.amplitude d.crossing‖ ≤
      (18 * Real.exp 3) * scale ^ (1 / 4 : ℝ) * L ^ 2 := by
  have hLprev₀ : 0 < Lprev := zero_lt_one.trans_le hLprev
  have hL : 1 ≤ L := by linarith
  have hgain : (Real.sqrt (w.ratio * couplingRatioOfGain L))⁻¹ = Lprev * L := by
    rw [hratio, Real.sqrt_eq_rpow, ← Real.rpow_neg (by unfold couplingRatioOfGain; positivity)]
    simpa only [neg_div] using (couplingRatioOfGain_step hLprev₀ hstep).2.2.1
  have hb := GrowingCrossing.strength_at_induction_peak w hscale d
  rw [hgain] at hb
  have hpos : 0 < scale ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hscale _
  have hlprod : 1 ≤ Lprev * L := one_le_mul_of_one_le_of_one_le hLprev hL
  constructor
  · calc
      _ ≤ (Real.exp (-1) / 4 * (Lprev * L)) * scale ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) hlprod) hpos.le
      _ ≤ _ := by simpa only [mul_comm ‖d.waveVector d.crossing‖ ‖d.amplitude d.crossing‖]
        using (le_div_iff₀ hpos).mp hb.1
  · calc
      ‖d.waveVector d.crossing‖ * ‖d.amplitude d.crossing‖ ≤
          (18 * Real.exp 3 * (Lprev * L)) * scale ^ (1 / 4 : ℝ) := by
        simpa only [mul_comm ‖d.waveVector d.crossing‖ ‖d.amplitude d.crossing‖]
          using (div_le_iff₀ hpos).mp hb.2
      _ ≤ (18 * Real.exp 3 * L ^ 2) * scale ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (couplingRatioOfGain_step hLprev₀ hstep).2.2.2
            (by positivity)) hpos.le
      _ = _ := by ring

end MovingWaveVector.PhysicalAmplification

open MovingWaveVector (frame entry)

/-- The first wave obeys the same loose strength constants as all later
crossings once the next scheduled gain is at least one. -/
theorem FirstWaveOrigin.strength_bounds_for_next {s T freq L : ℝ} (d : FirstWaveOrigin s T freq)
    (hfreq : 0 < freq) (hL : 1 ≤ L) (hsmall : T * ‖stationaryShearGradient s‖ ≤ 1 / 8) :
    (Real.exp (-1) / 4) * freq ^ (1 / 4 : ℝ) ≤ ‖d.covector 0‖ * ‖d.amplitude 0‖ ∧
    ‖d.covector 0‖ * ‖d.amplitude 0‖ ≤ (18 * Real.exp 3) * freq ^ (1 / 4 : ℝ) * L ^ 2 := by
  obtain ⟨hlo, hhi⟩ := d.initial_strength hfreq hsmall
  have hpow : 0 ≤ freq ^ (1 / 4 : ℝ) := Real.rpow_nonneg hfreq.le _
  have helo : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hehi : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
  constructor
  · exact (show (Real.exp (-1) / 4) * freq ^ (1 / 4 : ℝ) ≤ freq ^ (1 / 4 : ℝ) / 2 by
      linarith only [mul_le_mul_of_nonneg_right helo hpow, hpow]).trans hlo
  · calc
      _ ≤ freq ^ (1 / 4 : ℝ) := hhi
      _ ≤ (18 * Real.exp 3) * freq ^ (1 / 4 : ℝ) :=
        le_mul_of_one_le_left hpow (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)

/-- The actual central velocity gradient inherits the old-frequency bounds
on any later closed time interval in the parent slab. Its time derivative
is taken on the original parent slab and restricted to that interval. -/
theorem older_central_gradient_raw_bounds_of_derivedLowBounds
    {u : Velocity} {T l r old : ℝ}
    (hT : 0 < T) (hl : 0 ≤ l) (hr : r ≤ T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hLow : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (u t) (0 : Vec3)‖ ≤ old ^ 9 ∧
      ‖derivWithin (fun s => fderiv ℝ (u s) (0 : Vec3)) (Icc 0 T) t‖ ≤ old ^ 18) :
    let B := fun t => fderiv ℝ (u t) (0 : Vec3)
    let Bt := fun t => derivWithin B (Icc 0 T) t
    ∀ t ∈ Icc l r, HasDerivWithinAt B (Bt t) (Icc l r) t ∧
      ‖B t‖ ≤ old ^ 9 ∧ ‖Bt t‖ ≤ old ^ 18 := by
  let B (t : ℝ) := fderiv ℝ (u t) (0 : Vec3)
  have hF : ContDiffOn ℝ 1 (fun z : ℝ × Vec3 => fderiv ℝ (u z.1) z.2)
      (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    contDiffOn_spatialDerivative_of_joint_contDiff (uniqueDiffOn_Icc hT) (by
      convert hu using 1
      norm_num)
  have hSlice : ContDiffOn ℝ 1 (fun t : ℝ => (t, (0 : Vec3))) (Icc 0 T) :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hMaps : MapsTo (fun t : ℝ => (t, (0 : Vec3))) (Icc 0 T)
      (Icc 0 T ×ˢ (univ : Set Vec3)) := fun _ ht => ⟨ht, mem_univ _⟩
  have hB : ContDiffOn ℝ 1 B (Icc 0 T) := hF.comp hSlice hMaps
  have hsub : Icc l r ⊆ Icc 0 T := Icc_subset_Icc hl hr
  dsimp only
  intro t ht
  have ht' := hsub ht
  exact ⟨((hB.differentiableOn (by simp) t ht').hasDerivWithinAt).mono hsub,
    hLow t ht'⟩

/-- The closed-slab projected momentum of the actual parent determines
the torus lifts of its advection and residual. The Fourier cutoff bounds
the older velocity gradient, its time derivative, and the gradient of
the same residual at every physical point.

There are `N ≥ 1` and `K ≥ 0` with the following property. Let `T > 0`, `old ≥ N` and `μ ≥ 1`.
Let `U(t)` be continuous fields on the torus whose lift `u` is smooth on `[0, T] × ℝ³` and
divergence free, with `|U(t)| ≤ old` and Fourier coefficients that vanish above `2 old⁵`. Let
`R(t) = closedSlabLerayMomentum 0 T u t`, the residual `ℙ(∂ₜu + (u·∇)u)`, satisfy
`|R(t, x)| ≤ μ⁻³`. Then there are a field `A(t)` on the torus that represents the advection
`(u·∇)u` and a continuous field `Rtor(t)` on the torus that represents `R(t)`, with
`‖Rtor(t)‖ ≤ μ⁻³`, such that on `[0, T]`: `∂ₜu = -ℙ A + Rtor`, which is (7.5); the Fourier
coefficients of `Rtor(t)` vanish above `4 old⁵` and `R(t)` is smooth; and at every point
`|∇u| ≤ old⁹`, `|∂ₜ∇u| ≤ old¹⁸` and `|∇R| ≤ K old⁵ μ⁻³`. The second and third bounds are (7.6).

A stage with (T1) and (T2) of Theorem 7.1 satisfies the hypotheses with `old = λ_j` and
`μ = λ_{j+1}`, so its gradient is controlled as a parent and as the older gradient of a later
comparison (`InductiveEulerStage.exists_onSlab_threshold`,
`exists_older_central_gradient_raw_bounds_of_projectedMomentum`). The proof identifies the
residual with a continuous field on the torus, derives the equation from the definition of the
projected momentum, and applies `exists_parentDerivedLowBounds` and Bernstein's inequality. -/
theorem exists_parent_projectedMomentum_bounds :
    ∃ (N K : ℝ), 1 ≤ N ∧ 0 ≤ K ∧
      ∀ {T old μ : ℝ}, 0 < T → N ≤ old → 1 ≤ μ →
        ∀ (U : ℝ → C(UnitAddTorus (Fin 3), Vec3)) (R : Velocity),
          let u : Velocity := fun t x => U t (toUnitTorus x)
          ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Vec3)) →
          (∀ t ∈ Icc 0 T, ‖U t‖ ≤ old ∧ RealTorusFourierBand (2 * old ^ 5) (U t)) →
          (∀ t ∈ Icc 0 T, ∀ x, divergence (u t) x = 0) →
          (∀ t ∈ Icc 0 T, closedSlabLerayMomentum 0 T u t = R t) →
          (∀ t ∈ Icc 0 T, ∀ x, ‖R t x‖ ≤ (μ⁻¹) ^ (3 : ℕ)) →
          ∃ (A : ℝ → HalfHolder (UnitAddTorus (Fin 3)) Vec3)
            (Rtor : ℝ → C(UnitAddTorus (Fin 3), Vec3)),
            (∀ t ∈ Icc 0 T, ∀ x,
              HalfHolder.eval (toUnitTorus x) (A t) = fderiv ℝ (u t) x (u t x)) ∧
            (∀ t ∈ Icc 0 T, ∀ x, Rtor t (toUnitTorus x) = R t x) ∧
            (∀ t ∈ Icc 0 T, ‖Rtor t‖ ≤ μ ^ (-3 : ℝ)) ∧
            (∀ t ∈ Icc 0 T, ∀ x,
              HasDerivWithinAt (fun s => u s x)
                (-HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray (A t)) +
                  Rtor t (toUnitTorus x)) (Icc 0 T) t) ∧
            (∀ t ∈ Icc 0 T, RealTorusFourierBand (4 * old ^ 5) (Rtor t) ∧
              ContDiff ℝ ∞ (R t)) ∧
            (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ old ^ 9 ∧
              ‖derivWithin (fun s => fderiv ℝ (u s) x) (Icc 0 T) t‖ ≤ old ^ 18 ∧
              ‖fderiv ℝ (R t) x‖ ≤ K * old ^ 5 * μ ^ (-3 : ℝ)) := by
  classical
  obtain ⟨N, hN, hLow⟩ := exists_parentDerivedLowBounds
  obtain ⟨K, hK, hBernstein⟩ := exists_bandBernsteinJetBounds
  refine ⟨N, K 1, hN, hK 1, ?_⟩
  intro T old μ hT hOld hμ₁ U R u hSmooth hU hDiv hMom hR
  let I := Icc (0 : ℝ) T
  let Labels := UnitAddTorus (Fin 3)
  let W : Velocity := fun t x => derivWithin (fun s => u s x) I t
  have hPer (t : ℝ) (_ht : t ∈ I) : SpatiallyPeriodic (u t) := fun n x =>
    congrArg (U t) ((toUnitTorus_eq_iff _ _).2 ⟨n, rfl⟩)
  have hSlice {f : Velocity} (h : ContDiffOn ℝ ∞ (Function.uncurry f) (I ×ˢ (univ : Set Vec3)))
      (t : ℝ) (ht : t ∈ I) : ContDiff ℝ ∞ (f t) := by
    let e : Vec3 → ℝ × Vec3 := fun x => (t, x)
    exact h.comp_contDiff (f := e) (contDiff_const.prodMk contDiff_id)
      (fun x => ⟨ht, mem_univ x⟩)
  -- the time derivative `W` of the velocity is smooth
  have hWt : ContDiffOn ℝ ∞ (Function.uncurry W) (I ×ˢ (univ : Set Vec3)) :=
    contDiffOn_sliceTimeDerivWithin_Icc hT hSmooth
  -- the advection `(u·∇)u` at each time, as a half-Hölder field on the torus
  let adv : Velocity := fun t x => fderiv ℝ (u t) x (u t x)
  have hExistsA (t : ℝ) : ∃ a : HalfHolder Labels Vec3,
      t ∈ I → ∀ x, HalfHolder.eval (toUnitTorus x) a = adv t x := by
    by_cases ht : t ∈ I
    · have hUs := hSlice hSmooth t ht
      have hA : ContDiff ℝ ∞ (adv t) := (hUs.fderiv_right (m := ∞) (by simp)).clm_apply hUs
      have hAPer : SpatiallyPeriodic (adv t) := by
        intro n x
        change fderiv ℝ (u t) (x + latticeVector n) (u t (x + latticeVector n)) =
          fderiv ℝ (u t) x (u t x)
        rw [(hPer t ht).fderiv (hUs.differentiable (by simp)) n x, hPer t ht n x]
      obtain ⟨a, ha, _⟩ := exists_halfHolder_of_spatialHolderHalf_zero hAPer
        (spatialHolderHalf_zero_of_contDiff_spatiallyPeriodic (hA.of_le (by simp)) hAPer)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose A hA using hExistsA
  let S : Velocity := fun t x =>
    HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray (A t))
  -- the definition of the projected momentum gives `∂ₜu = R - ℙ((u·∇)u)`
  have hEq (t : ℝ) (ht : t ∈ I) (x : Vec3) :
      HasDerivWithinAt (fun s => u s x) (R t x - S t x) I t := by
    have hU_s := hSlice hSmooth t ht
    have hX := hasDerivWithinAt_of_closedSlabLerayMomentum hT hSmooth hPer hDiv hMom ht x
    have hAdv : momentumTensorDivergence ∘ fderiv ℝ (fun y => momentumTensor (u t y) (u t y)) =
        adv t := momentumTensorDivergence_self_eq_advection (hU_s.differentiable (by simp)) (hDiv t ht)
    have hTor : periodicLerayHolderLift (adv t) = S t := by
      rw [← funext (hA t ht), periodicLerayHolderLift_pullback]
    rwa [hAdv, hTor] at hX
  -- so the residual is continuous and periodic: a field on the torus of norm at most `μ⁻³`
  have hExistsR (t : ℝ) : ∃ z : C(Labels, Vec3), t ∈ I →
      (∀ x, z (toUnitTorus x) = R t x) ∧ ‖z‖ ≤ μ ^ (-3 : ℝ) := by
    by_cases ht : t ∈ I
    · have hWc : Continuous (W t) := (hSlice hWt t ht).continuous
      have hWper : SpatiallyPeriodic (W t) := fun n x =>
        derivWithin_congr (fun s hs => hPer s hs n x) (hPer t ht n x)
      have hSc : Continuous (S t) :=
        (endpointStrongSpatialLeray (A t)).val.1.continuous.comp
          isOpenQuotientMap_toUnitTorus.continuous
      have hSper : SpatiallyPeriodic (S t) := fun n x =>
        congrArg (fun y => HalfHolder.eval y (endpointStrongSpatialLeray (A t)))
          ((toUnitTorus_eq_iff _ _).2 ⟨n, rfl⟩)
      have hRep : R t = W t + S t := by
        funext x
        exact (sub_eq_iff_eq_add.mp ((hEq t ht x).derivWithin
          (uniqueDiffOn_Icc hT t ht)).symm)
      have hSumPer : SpatiallyPeriodic (W t + S t) := by
        intro n x
        change W t (x + latticeVector n) + S t (x + latticeVector n) = W t x + S t x
        rw [hWper n x, hSper n x]
      obtain ⟨z, hz⟩ := hSumPer.exists_continuousTorusFunction (hWc.add hSc)
      have hzR : ∀ x, z (toUnitTorus x) = R t x := fun x =>
        (hz x).trans (congrFun hRep x).symm
      have hPow : (μ⁻¹) ^ (3 : ℕ) = μ ^ (-3 : ℝ) := by
        rw [inv_pow, Real.rpow_neg (zero_le_one.trans hμ₁), Real.rpow_ofNat]
      have hzBound : ‖z‖ ≤ μ ^ (-3 : ℝ) := by
        apply (ContinuousMap.norm_le z (Real.rpow_nonneg (zero_le_one.trans hμ₁) _)).2
        intro a
        obtain ⟨x, rfl⟩ := isOpenQuotientMap_toUnitTorus.surjective a
        rw [hzR, ← hPow]
        exact hR t ht x
      exact ⟨z, fun _ => ⟨hzR, hzBound⟩⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose Rtor hRtor using hExistsR
  have hMomentum (t : ℝ) (ht : t ∈ I) (x : Vec3) :
      HasDerivWithinAt (fun s => u s x)
        (-HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray (A t)) +
          Rtor t (toUnitTorus x)) I t := by
    rw [(hRtor t ht).1 x]
    exact (hEq t ht x).congr_deriv (sub_eq_neg_add _ _)
  have hD : 0 < old ^ 5 := pow_pos (zero_lt_one.trans_le (hN.trans hOld)) _
  -- the residual has frequencies at most `4 old⁵`; Bernstein's inequality bounds its gradient
  have hRband (t : ℝ) (ht : t ∈ I) : RealTorusFourierBand (4 * old ^ 5) (Rtor t) :=
    parentResidualFourierBand_of_projectedMomentum hT hD.le ht U (Rtor t) (A t)
      hSmooth (fun s hs => (hU s hs).2) (hA t ht) (hMomentum t ht)
  have hRjet (t : ℝ) (ht : t ∈ I) :
      ContDiff ℝ ∞ (R t) ∧
        ∀ x, ‖fderiv ℝ (R t) x‖ ≤ K 1 * old ^ 5 * μ ^ (-3 : ℝ) := by
    have hRep : (fun x => Rtor t (toUnitTorus x)) = R t := funext (hRtor t ht).1
    obtain ⟨hRsmooth, hJet⟩ := hBernstein (Rtor t) hD
      (Real.rpow_nonneg (zero_le_one.trans hμ₁) _) (hRtor t ht).2 (hRband t ht)
    rw [hRep] at hRsmooth hJet
    refine ⟨hRsmooth, fun x => ?_⟩
    simpa only [norm_iteratedFDeriv_one, pow_one, mul_right_comm] using hJet 1 x
  refine ⟨A, Rtor, hA, fun t ht => (hRtor t ht).1, fun t ht => (hRtor t ht).2, hMomentum,
    fun t ht => ⟨hRband t ht, (hRjet t ht).1⟩, ?_⟩
  -- the bounds (7.6) for the gradient of the velocity and for its time derivative
  intro t ht x
  obtain ⟨hGrad, hTimeGrad⟩ := hLow hT hOld hμ₁ U Rtor A hSmooth hU
    (fun s hs => (hRtor s hs).2) hA hMomentum t ht x
  exact ⟨hGrad, hTimeGrad, (hRjet t ht).2 x⟩

/-- Recover the older-gradient bounds directly from the closed-slab projected
momentum identity and pointwise residual bound of an actual parent. -/
theorem exists_older_central_gradient_raw_bounds_of_projectedMomentum :
    ∃ N : ℝ, 1 ≤ N ∧
      ∀ {T l r old μ : ℝ}, 0 < T → 0 ≤ l → r ≤ T →
        N ≤ old → 1 ≤ μ →
        ∀ (U : ℝ → C(UnitAddTorus (Fin 3), Vec3)) (R : Velocity),
          let u : Velocity := fun t x => U t (toUnitTorus x)
          ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Vec3)) →
          (∀ t ∈ Icc 0 T, ‖U t‖ ≤ old ∧ RealTorusFourierBand (2 * old ^ 5) (U t)) →
          (∀ t ∈ Icc 0 T, ∀ x, divergence (u t) x = 0) →
          (∀ t ∈ Icc 0 T, closedSlabLerayMomentum 0 T u t = R t) →
          (∀ t ∈ Icc 0 T, ∀ x, ‖R t x‖ ≤ (μ⁻¹) ^ (3 : ℕ)) →
          let B := fun t => fderiv ℝ (u t) (0 : Vec3)
          let Bt := fun t => derivWithin B (Icc 0 T) t
          ∀ t ∈ Icc l r, HasDerivWithinAt B (Bt t) (Icc l r) t ∧
            ‖B t‖ ≤ old ^ 9 ∧ ‖Bt t‖ ≤ old ^ 18 := by
  obtain ⟨N, _, hN, _, hBounds⟩ := exists_parent_projectedMomentum_bounds
  refine ⟨N, hN, ?_⟩
  intro T l r old μ hT hl hr hOld hμ₁ U R u hSmooth hU hDiv hMom hR
  obtain ⟨_, _, _, _, _, _, _, hSpatial⟩ := hBounds hT hOld hμ₁ U R hSmooth hU hDiv hMom hR
  exact older_central_gradient_raw_bounds_of_derivedLowBounds hT hl hr (hSmooth.of_le (by simp))
    (fun t ht => ⟨(hSpatial t ht 0).1, (hSpatial t ht 0).2.1⟩)

open MovingWaveVector (PhysicalAmplification)
open AmplificationCrossing (crossingHorizon)

/-- The two gains for wave (j+2) are three and four frequency indices
ahead of the older velocity (U_j). -/
theorem frequencySchedule_laterWindow_gains
    (b : ℕ) (q : ℕ → ℕ) (B freq : ℕ → ℝ)
    (hb : 1 ≤ b) (hq : q 1 = 1) (hInit : B 1 ≤ freq 0)
    (hbase : 1 < freq 0)
    (hFreq : ∀ i, freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1)))
    (hMax : ∀ i, IsGreatest {s | 1 ≤ s ∧ s ≤ q (i + 1) + 1 ∧ B s ≤ freq i} (q (i + 2)))
    (hBPos : ∀ s, 1 ≤ s → 0 < B s)
    (hFloor : ∀ s, 1 ≤ s → 4 * (frequencyExponent b (s + 1) : ℝ) ^ 3 ≤ Real.log (B s))
    (j : ℕ) :
    let μ := freq (j + 1)
    let L := 4 * Real.log (freq (j + 3))
    let LNext := 4 * Real.log (freq (j + 4))
    1 < μ ∧ Real.log μ ≤ L ∧ 640 * L ≤ LNext ∧ LNext ≤ (Real.log μ) ^ 2 := by
  dsimp only
  let gains := fun i => 4 * Real.log (freq (i + 1))
  have hmono := frequencySchedule_frequency_mono b q freq hb hbase.le hFreq
  have hpositive (i : ℕ) : 1 < freq i := hbase.trans_le (hmono (Nat.zero_le i))
  have hgain := frequencySchedule_gain_ratio b q freq gains (j + 2) hb
    (by simpa [Nat.add_assoc] using (hMax (j + 2)).1.1)
    (by simpa [Nat.add_assoc] using hpositive (j + 3))
    (by simpa [Nat.add_assoc] using hFreq (j + 3)) (fun _ => rfl)
  have hlogs := frequencySchedule_log_bound_of_maxima b q B freq gains hb hq hInit hFreq
    (fun _ => rfl) hMax hBPos hFloor (j + 1)
  have hlogmono : Real.log (freq (j + 1)) ≤ Real.log (freq (j + 3)) :=
    Real.log_le_log (zero_lt_one.trans (hpositive (j + 1))) (hmono (by omega))
  have hlogpos : 0 ≤ Real.log (freq (j + 3)) := (Real.log_pos (hpositive _)).le
  exact ⟨hpositive _, by linarith only [hlogmono, hlogpos],
    by simpa [gains, Nat.add_assoc] using hgain.2,
    by simpa [gains, Nat.add_assoc] using hlogs⟩

/-- The bounds needed by the physical comparison and its crossing. -/
structure ScheduledLaterPhysicalWindowBounds {start finish : ℝ}
    (w : PhysicalAmplification (Icc start finish) start)
    (window halfTime next : ℝ) (C₀ : ℕ) : Prop where
  window_ge : 2 ≤ window
  clock_end : w.clock window = finish
  clock_maps : MapsTo w.clock (Icc 0 window) (Icc start finish)
  comparison_ratio : (C₀ : ℝ) * w.ratio ≤ 1
  comparison_error : (C₀ : ℝ) * window ^ C₀ * w.errorSize ≤ w.ratio
  next_pos : 0 < next
  next_le : next ≤ w.ratio / 32
  horizon_half : crossingHorizon w.ratio next ≤ w.rate * halfTime
  horizon_full : crossingHorizon w.ratio next ≤ window

private theorem laterPhysicalWindow_error_nonneg {start finish : ℝ}
    (w : PhysicalAmplification (Icc start finish) start) : 0 ≤ w.errorSize := by
  have hSup {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) :
      0 ≤ sSup (f '' Icc start finish) := by
    apply Real.sSup_nonneg
    rintro _ ⟨t, _, rfl⟩
    exact hf t
  unfold PhysicalAmplification.errorSize MovingWaveVector.amplificationPhysicalError
  exact add_nonneg (add_nonneg (add_nonneg (hSup (fun _ => abs_nonneg _))
    (hSup (fun _ => abs_nonneg _))) (div_nonneg (hSup (fun _ => norm_nonneg _)) w.rate_pos.le))
    (div_nonneg (hSup (fun _ => norm_nonneg _)) w.first_coupling_positive.le)

private theorem laterPhysicalWindow_clock {start finish halfTime : ℝ}
    (w : PhysicalAmplification (Icc start finish) start)
    (hFinish : finish = start + 2 * halfTime) :
    let window := 2 * w.rate * halfTime
    w.clock window = finish ∧ MapsTo w.clock (Icc 0 window) (Icc start finish) := by
  intro window
  have hclock : w.clock window = finish := by
    change start + (2 * w.rate * halfTime) / w.rate = finish
    rw [show 2 * w.rate * halfTime = (2 * halfTime) * w.rate by ring,
      mul_div_cancel_right₀ _ w.rate_pos.ne']
    exact hFinish.symm
  refine ⟨hclock, ?_⟩
  intro t ht
  have hlow := w.strictMono_clock.monotone ht.1
  have hhigh := w.strictMono_clock.monotone ht.2
  rw [w.clock_zero] at hlow
  rw [hclock] at hhigh
  exact ⟨hlow, hhigh⟩

set_option maxHeartbeats 650000 in
/-- The physical derivative and residual estimate (6.6), with the scheduled
preceding-wave strengths, gives (2.5) uniformly and puts the entire search for
the next crossing in the first half of the actual wave-(j+2) interval.

For every natural number `C₀` and all `c, C > 0` there is `N₀ > 1` with the following property.
Take a schedule of the form (1.14): `b ≥ 1`, orders `q` with `q 1 = 1`, a positive threshold
function `B` with the floor (1.13), and frequencies with `freq (i + 1) = (freq i)^K(q (i + 1))`
and `freq 0 ≥ max (B 1) N₀`. Let `j` be an index and put `μ = freq (j + 1)`,
`L = 4 log (freq (j + 3))`, `L' = 4 log (freq (j + 4))` and `τ = μ^(-1/8) L'³`. Let `w` be a datum
of the comparison on `[start, start + 2 τ]` with coupling ratio `ε = L⁻²`, strength
`c μ^(1/4) ≤ σ ≤ C μ^(1/4) L²`, first coupling `π ≤ ν ≤ 4π`, and error
`δ ≤ 8 (2 τ (Bmax² + Btmax)/(ν ε) + Bmax/r + Emax/ν)` for numbers `0 ≤ Bmax ≤ (freq j)⁹`,
`Btmax ≤ (freq j)¹⁸` and `Emax ≤ μ^(-1/4)`. Then, with the window `T = 2 r τ` and the next ratio
`ε₊ = L'⁻²`: `T ≥ 2`; the clock of the wave maps `[0, T]` into the interval of the datum and
`T` to its right end; `C₀ ε ≤ 1` and `C₀ T^C₀ δ ≤ ε`, which is (2.5); `0 < ε₊ ≤ ε/32`; and the
right end `2 (ε ε₊)^(-1/2)` of the crossing bracket is at most `r τ`, hence at most `T`.

This is the verification of the hypotheses of Lemma 2.5 and Proposition 2.6 in items 2 and 3 of
the proof of Theorem 7.1, uniformly in the step. `exists_frequencySchedule_selectLaterWave` uses
it. The proof bounds `r` between multiples of `μ^(1/8)` and `μ^(1/8) L`, applies
`exists_induction_amplification_step_comparison`, where a negative power of `μ` beats the powers
of the gains because `L' ≤ (log μ)²`, and uses `2 (ε ε₊)^(-1/2) = 2 L L'`. -/
theorem exists_frequencySchedule_laterPhysicalWindow (C₀ : ℕ) (c C : ℝ)
    (hc : 0 < c) (hC : 0 < C) :
    ∃ N₀ : ℝ, 1 < N₀ ∧
      ∀ (b : ℕ) (q : ℕ → ℕ) (B freq : ℕ → ℝ),
        1 ≤ b → q 1 = 1 → B 1 ≤ freq 0 → N₀ ≤ freq 0 →
        (∀ i, freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1))) →
        (∀ i, IsGreatest {s | 1 ≤ s ∧ s ≤ q (i + 1) + 1 ∧ B s ≤ freq i} (q (i + 2))) →
        (∀ s, 1 ≤ s → 0 < B s) →
        (∀ s, 1 ≤ s → 4 * (frequencyExponent b (s + 1) : ℝ) ^ 3 ≤ Real.log (B s)) →
        ∀ (j : ℕ) {start finish Bmax Btmax Emax : ℝ}
          (w : PhysicalAmplification (Icc start finish) start),
        let μ := freq (j + 1)
        let L := 4 * Real.log (freq (j + 3))
        let LNext := 4 * Real.log (freq (j + 4))
        let halfTime := inductionHalfLength freq (j + 1)
        let window := 2 * w.rate * halfTime
        let next := couplingRatioOfGain LNext
        finish = start + 2 * halfTime →
        w.ratio = couplingRatioOfGain L →
        c * μ ^ (1 / 4 : ℝ) ≤ w.initialStrength →
        w.initialStrength ≤ C * μ ^ (1 / 4 : ℝ) * L ^ 2 →
        Real.pi ≤ w.firstCoupling → w.firstCoupling ≤ 4 * Real.pi →
        0 ≤ Bmax → Bmax ≤ freq j ^ 9 → Btmax ≤ freq j ^ 18 → Emax ≤ μ ^ (-1 / 4 : ℝ) →
        w.errorSize ≤ 8 * (2 * halfTime * (Bmax ^ 2 + Btmax) /
          (w.firstCoupling * w.ratio) + Bmax / w.rate + Emax / w.firstCoupling) →
        ScheduledLaterPhysicalWindowBounds w window halfTime next C₀ := by
  -- the constants in the two-sided bound for the growth rate
  let cRate := Real.sqrt (2 * c * Real.pi)
  let CRate := Real.sqrt (8 * C * Real.pi)
  have hcRate : 0 < cRate := by dsimp [cRate]; positivity [Real.pi_pos]
  have hCRate : 0 < CRate := by dsimp [CRate]; positivity [Real.pi_pos]
  obtain ⟨N, hN, hSmall⟩ :=
    exists_induction_amplification_step_comparison C₀ 8 cRate CRate (by norm_num) hcRate hCRate.le
  let top := max N (Real.exp (1 + 2 / cRate))
  refine ⟨top, hN.trans_le (le_max_left _ _), ?_⟩
  intro b q B freq hb hq hInit hbase hFreq hMax hBPos hFloor j start finish Bmax Btmax Emax w
    μ L LNext halfTime window next hFinish hRatio hσLo hσHi hνLo hνHi hB₀ hB hBt hE hError
  have hbase' : 1 < freq 0 := hN.trans_le ((le_max_left _ _).trans hbase)
  have hmono := frequencySchedule_frequency_mono b q freq hb hbase'.le hFreq
  -- the gains of the schedule: `log μ ≤ L`, `640 L ≤ LNext` and `LNext ≤ (log μ)²`
  obtain ⟨hμ, hlogL, hstep, hUpper⟩ :=
    frequencySchedule_laterWindow_gains b q B freq hb hq hInit hbase' hFreq hMax hBPos hFloor j
  have hμpos : 0 < μ := zero_lt_one.trans hμ
  have hL : 0 < L := (Real.log_pos hμ).trans_le hlogL
  have hLNext : 0 < LNext := (mul_pos (by norm_num : 0 < (640 : ℝ)) hL).trans_le hstep
  have hLmono : L ≤ LNext := by linarith only [hstep, hL]
  have hμlarge : top ≤ μ := hbase.trans (hmono (Nat.zero_le _))
  have hloglarge : 1 + 2 / cRate ≤ Real.log μ := by
    have hlog := Real.log_le_log (Real.exp_pos (1 + 2 / cRate))
      ((le_max_right N (Real.exp (1 + 2 / cRate))).trans hμlarge)
    rwa [Real.log_exp] at hlog
  have hLNextLarge : 2 / cRate ≤ LNext := by linarith only [hloglarge, hlogL, hLmono]
  have hδ₀ : 0 ≤ w.errorSize := laterPhysicalWindow_error_nonneg w
  have hν : 1 ≤ w.firstCoupling := (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ Real.pi).trans hνLo
  -- the growth rate lies between multiples of `μ^(1/8)` and of `μ^(1/8) L`
  obtain ⟨hrLo, hrHi⟩ := activationGrowthRate_bounds hμpos hL.le hc hC hσLo hσHi hνLo hνHi
  have hhalf : halfTime = μ ^ (-1 / 8 : ℝ) * LNext ^ 3 := rfl
  have hhalf₀ : 0 ≤ halfTime := by rw [hhalf]; positivity
  have hRec : μ = freq j ^ frequencyExponent b (q (j + 1)) := hFreq j
  have hold : 1 ≤ freq j := hbase'.le.trans (hmono (Nat.zero_le _))
  have hErrActual : w.errorSize ≤ 8 * (2 * (μ ^ (-1 / 8 : ℝ) * LNext ^ 3) * (Bmax ^ 2 + Btmax) /
      (w.firstCoupling * couplingRatioOfGain L) + Bmax / w.rate + Emax / w.firstCoupling) := by
    rwa [← hhalf, ← hRatio]
  -- the window has length at least two, and the smallness (2.5) holds on it
  obtain ⟨hT, hsmallε, hsmallδ⟩ := hSmall (r := w.rate) (μ := μ) (L := L) (LNext := LNext)
    (b := b) (q := q (j + 1)) ((le_max_left _ _).trans hμlarge) hb hold hRec hν
    hrLo hrHi hlogL hLmono hUpper hB₀ hB hBt hE hδ₀ hErrActual
  rw [← hhalf, ← hRatio] at hsmallδ
  rw [← hRatio] at hsmallε
  obtain ⟨hclock, hmap⟩ := laterPhysicalWindow_clock w hFinish
  have hNextPos : 0 < next := inv_pos.mpr (sq_pos_of_pos hLNext)
  have hNextSmall : next ≤ w.ratio / 32 := by
    rw [hRatio]
    exact (couplingRatioOfGain_step hL hstep).2.1
  -- the bracket of the crossing ends in the first half of the time interval
  have hHhalf : crossingHorizon w.ratio next ≤ w.rate * halfTime := by
    have hh := crossingClock_le_endpointHalfLength hμpos hcRate hL hstep hrLo hLNextLarge
    rw [(couplingRatioOfGain_step hL hstep).2.2.1] at hh
    change crossingHorizon w.ratio (couplingRatioOfGain LNext) ≤ w.rate * halfTime
    rw [hRatio, crossingHorizon_eq_of_gains hL hstep, mul_comm w.rate halfTime, hhalf]
    exact (div_le_iff₀ w.rate_pos).mp hh
  have hHalfWin : w.rate * halfTime ≤ window := by
    change w.rate * halfTime ≤ 2 * w.rate * halfTime
    nlinarith only [mul_nonneg w.rate_pos.le hhalf₀]
  have hT' : 2 ≤ window := by
    change 2 ≤ 2 * w.rate * halfTime
    rw [hhalf]
    exact hT
  exact ⟨hT', hclock, hmap, hsmallε, hsmallδ, hNextPos, hNextSmall, hHhalf, hHhalf.trans hHalfWin⟩

end TorusEuler

namespace TorusEuler.MovingWaveVector.PhysicalAmplification

/-- The positively normalized growing seed at activation has frequency `scale`
and the two initial directions prescribed in §6.2. -/
theorem GrowingCrossing.launch_geometry
    {I : Set ℝ} {t₀ T scale Ustar next : ℝ} {w : PhysicalAmplification I t₀}
    (d : w.GrowingCrossing T scale Ustar next) (hscale : 0 < scale) :
    d.waveVector t₀ = scale • w.basis t₀ 2 ∧
    ‖d.waveVector t₀‖ = scale ∧
    ∃ (c : ℝ), 0 < c ∧ d.amplitude t₀ = c • ((-w.shear⁻¹) • w.basis t₀ 0 + w.basis t₀ 1) := by
  have h := w.preceding_data t₀ w.activation
  have hw : Orthonormal ℝ (w.basis t₀) :=
    orthonormal_movingFrame h.1 h.2.1 h.2.2
  refine ⟨d.initial_waveVector, ?_, d.seedFactor, d.seedFactor_pos, d.initial_amplitude⟩
  rw [d.initial_waveVector, norm_smul, Real.norm_of_nonneg hscale.le, hw.norm_eq_one 2, mul_one]

/-- For the same selected crossing, the label covector in §6.2 is nonzero and
its actual transport by the parent matches the Eulerian wave-vector solution
on the closed activation slab, including its left endpoint.

Let `d` be a growing wave of frequency `scale` over a datum `w` with window `T`. Let `U` be a
velocity that is of class `C²` on `[0, finish] × ℝ³`, periodic and odd at each time, with label
flow `X`, and let `0 ≤ t₀ ≤ finish`, `finish > 0`. Suppose the window of the datum ends at
`finish` and the gradient of the datum equals `∇U(t, 0)` on `[t₀, finish]`. Then the vector
`k = scale (D_aX(t₀, 0))ᵀ E₃(t₀)` is not zero, and its transport `(D_aX(t, 0))⁻ᵀ k` along the
particle at the origin equals the wave vector of `d` on `[t₀, finish]`.

This is the choice of `k_*` in Subsection 6.2: the localized wave of the next step is built from
the label covector `k`, and at the origin its wave vector is the one of the comparison. The
later-wave selection of the induction uses the theorem. The proof: both functions solve
`κ' = -(∇U(t, 0))ᵀ κ` on `[t₀, finish]` with the same value at `t₀`
(`IsLabelFlowOn.center_coframe_covector_eq`), and the odd flow fixes the origin. -/
theorem GrowingCrossing.transport_launch_covector
    {I : Set ℝ} {t₀ T scale Ustar next finish : ℝ} {w : PhysicalAmplification I t₀}
    (d : w.GrowingCrossing T scale Ustar next)
    {U : Velocity} {X : ℝ → Velocity}
    (hX : IsLabelFlowOn U X (Icc 0 finish)) (hfinish : 0 < finish)
    (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 finish ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 finish, SpatiallyPeriodic (U t))
    (hodd : ∀ t ∈ Icc 0 finish, Function.Odd (U t))
    (h₀ : t₀ ∈ Icc 0 finish) (hclock : w.clock T = finish)
    (hGrad : EqOn w.gradient (fun t => fderiv ℝ (U t) (0 : Vec3)) (Icc t₀ finish)) :
    let k := scale • (fderiv ℝ (X 0 t₀) (0 : Vec3)).adjoint (w.basis t₀ 2)
    k ≠ 0 ∧ EqOn (labelWaveVector X 0 0 k) d.waveVector (Icc t₀ finish) := by
  let k := scale • (fderiv ℝ (X 0 t₀) (0 : Vec3)).adjoint (w.basis t₀ 2)
  have hslab : w.activeSlab T = Icc t₀ finish := by
    rw [PhysicalAmplification.activeSlab, hclock]
  have hv (t : ℝ) (ht : t ∈ Icc t₀ finish) :
      HasDerivWithinAt d.waveVector
        (-((fderiv ℝ (U t) (0 : Vec3)).adjoint (d.waveVector t))) (Icc t₀ finish) t := by
    have hd := d.waveVector_derivative t (hslab.symm ▸ ht)
    rw [hslab, hGrad ht] at hd
    exact hd
  have hlaunch : (fderiv ℝ (X 0 t₀) (0 : Vec3)).adjoint (d.waveVector t₀) = k := by
    rw [d.initial_waveVector, map_smul]
  have htransport := hX.center_coframe_covector_eq hfinish hU hper hodd h₀ hv
  dsimp only at htransport
  rw [hlaunch] at htransport
  have ht₀ : t₀ ∈ w.activeSlab T := hslab.symm ▸ left_mem_Icc.mpr h₀.2
  have h0T : (0 : ℝ) ∈ Icc 0 finish := left_mem_Icc.mpr hfinish.le
  obtain ⟨L, hL⟩ := exists_lipschitzWith_of_contDiffOn_periodic hfinish (hU.of_le (by norm_num)) hper
  refine ⟨htransport.1 (d.transverse t₀ ht₀).1, ?_⟩
  intro t ht
  have hp : t ∈ Icc 0 finish := ⟨h₀.1.trans ht.1, ht.2⟩
  have hfix : X 0 t (0 : Vec3) = 0 := by
    have heq := hX.odd hL hodd h0T hp (0 : Vec3)
    rw [neg_zero] at heq
    have hDouble : (2 : ℝ) • X 0 t (0 : Vec3) = 0 := by
      rw [two_smul]
      nth_rw 1 [heq]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp hDouble).resolve_left (by norm_num)
  rw [labelWaveVector, hfix]
  exact htransport.2 t ht


end TorusEuler.MovingWaveVector.PhysicalAmplification

namespace TorusEuler.MovingWaveVector

open AmplificationCrossing (crossingHorizon)
open LocalizedAmplitude (CenterWaveOn)

/-- The later wave, its actual scale and the comparison estimates for that
same physical trajectory.

For a parent velocity, a datum `w` of the comparison on `[t₀, finish]`, a natural number `C₀`
and numbers `half`, `scale`, `LNext`, `D`, the record holds: the length `window = 2 r half` of
the time interval in the clock of the wave, with `window ≥ 2` and the clock reaching `finish` at
`window`; the smallness (2.5), `C₀ ε ≤ 1` and `C₀ window^C₀ δ ≤ ε`; a growing wave `crossing` of
frequency `scale`, with maximum `scale^(-3/4)`, and its first crossing of the ratio `LNext⁻²`;
the facts that this crossing is after `t₀` and at most `half` after `t₀`; and the two conditions
(5.5) at the origin, `CenterWaveOn`, for the gradient `∇parent(t, 0)`, the wave vector and the
amplitude of the wave, on `[t₀, finish]` with the constant `D`. It is what the induction takes
from the amplification at the origin: the wave of the next step, the next activation time and
the bounds that the expansion of Section 5 needs. `exists_frequencySchedule_selectLaterWave`
constructs it. -/
structure LaterWaveSelection {t₀ finish : ℝ}
    (parent : Velocity) (w : PhysicalAmplification (Icc t₀ finish) t₀)
    (C₀ : ℕ) (half scale LNext D : ℝ) where
  window : ℝ
  window_eq : window = 2 * w.rate * half
  window_ge : 2 ≤ window
  clock_eq : w.clock window = finish
  comparison_ratio : (C₀ : ℝ) * w.ratio ≤ 1
  comparison_error : (C₀ : ℝ) * window ^ C₀ * w.errorSize ≤ w.ratio
  crossing : w.GrowingCrossing window scale (scale ^ (-3 / 4 : ℝ)) (couplingRatioOfGain LNext)
  crossing_after_start : t₀ < crossing.crossing
  crossing_in_first_half : crossing.crossing - t₀ ≤ half
  center : CenterWaveOn (fun t => fderiv ℝ (parent t) 0)
    crossing.waveVector crossing.amplitude t₀ finish D

set_option maxHeartbeats 600000 in
/-- The scheduled comparison hypotheses construct the later wave over the
actual parent gradient. The window, first crossing, prescribed peak and
center bounds all refer to the same physical path.

For all `c, C > 0` there are a natural number `C₀ ≥ 240` and a number `N₀ > 1` with the
following property. Take a schedule of the form (1.14), as in
`exists_frequencySchedule_laterPhysicalWindow`, with `freq 0 ≥ max (B 1) N₀`. Let `j` be an
index, `μ = freq (j + 1)`, `L = 4 log (freq (j + 3))`, `LNext = 4 log (freq (j + 4))` and
`half = μ^(-1/8) LNext³`. Let `p` be a `LaterPhysicalWindow` over `older` and `parent` on
`[start, start + 2 half]` whose datum has coupling ratio `ε = L⁻²`, strength
`c μ^(1/4) ≤ σ ≤ C μ^(1/4) L²` and first coupling `π ≤ ν ≤ 4π`. Suppose that on this interval
`t ↦ ∇older(t, 0)` has a time derivative `Bt`, with `‖∇older(t, 0)‖ ≤ (freq j)⁹`,
`‖Bt‖ ≤ (freq j)¹⁸` and `‖E‖ ≤ μ^(-1/4)`. Then there is a
`LaterWaveSelection parent w C₀ half (freq (j + 2)) LNext (μ⁹)`: a growing wave of frequency
`freq (j + 2)` with maximum `(freq (j + 2))^(-3/4)`, whose first crossing of the ratio `LNext⁻²`
lies after `start` and in the first half of the interval, and which satisfies the two
conditions (5.5) with `D = μ⁹` for the gradient of the parent at the origin.

These are items 2 and 3 of the proof of Theorem 7.1 for a later wave, in the setting of
Subsection 6.2. The induction applies the theorem to its stages
(`exists_inductiveEulerTip_laterWave_threshold`). The proof bounds `δ` by
`errorSize_le_of_older_gradient`, checks the hypotheses of the comparison by
`exists_frequencySchedule_laterPhysicalWindow`, takes the growing wave with its first crossing
from `PhysicalAmplification.exists_growingCrossing`, and gets the two conditions from
`LocalizedAmplitude.exists_laterWave_centerWaveOn_threshold` and `exists_later_center_bounds`. -/
theorem exists_frequencySchedule_selectLaterWave (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ (C₀ : ℕ) (N₀ : ℝ), 240 ≤ C₀ ∧ 1 < N₀ ∧
      ∀ (b : ℕ) (q : ℕ → ℕ) (B freq : ℕ → ℝ),
        1 ≤ b → q 1 = 1 → B 1 ≤ freq 0 → N₀ ≤ freq 0 →
        (∀ i, freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1))) →
        (∀ i, IsGreatest {s | 1 ≤ s ∧ s ≤ q (i + 1) + 1 ∧ B s ≤ freq i} (q (i + 2))) →
        (∀ s, 1 ≤ s → 0 < B s) →
        (∀ s, 1 ≤ s → 4 * (frequencyExponent b (s + 1) : ℝ) ^ 3 ≤ Real.log (B s)) →
        ∀ (j : ℕ) {older parent : Velocity} {kp ap : ℝ → Space}
          {E : ℝ → Space →L[ℝ] Space} {start finish : ℝ}
          (p : LaterPhysicalWindow older parent kp ap E start finish)
          (Bt : ℝ → Space →L[ℝ] Space),
        let w := p.physical
        let μ := freq (j + 1)
        let L := 4 * Real.log (freq (j + 3))
        let LNext := 4 * Real.log (freq (j + 4))
        let half := inductionHalfLength freq (j + 1)
        finish = start + 2 * half →
        w.ratio = couplingRatioOfGain L →
        c * μ ^ (1 / 4 : ℝ) ≤ w.initialStrength →
        w.initialStrength ≤ C * μ ^ (1 / 4 : ℝ) * L ^ 2 →
        Real.pi ≤ w.firstCoupling → w.firstCoupling ≤ 4 * Real.pi →
        (∀ t ∈ Icc start finish,
          HasDerivWithinAt (fun u => fderiv ℝ (older u) 0) (Bt t) (Icc start finish) t) →
        (∀ t ∈ Icc start finish, ‖fderiv ℝ (older t) 0‖ ≤ freq j ^ 9) →
        (∀ t ∈ Icc start finish, ‖Bt t‖ ≤ freq j ^ 18) →
        (∀ t ∈ Icc start finish, ‖E t‖ ≤ μ ^ (-1 / 4 : ℝ)) →
        Nonempty (LaterWaveSelection parent w C₀ half (freq (j + 2)) LNext (μ ^ 9)) := by
  -- the thresholds of the crossing, of the two conditions, of the smallness and of the constants
  obtain ⟨Ncross, hNcross, hExists⟩ := PhysicalAmplification.exists_growingCrossing
  obtain ⟨Ncenter, _, hCenter⟩ := LocalizedAmplitude.exists_laterWave_centerWaveOn_threshold
  let C₀ := max Ncross Ncenter
  obtain ⟨Nsmall, hNsmall, hSchedule⟩ := exists_frequencySchedule_laterPhysicalWindow C₀ c C hc hC
  obtain ⟨Nparams, hNparams, hParams⟩ := PhysicalAmplification.exists_later_center_bounds C hC
  let N := max (max Nsmall Nparams) (Real.exp 1)
  have hSmallN : Nsmall ≤ N := (le_max_left Nsmall Nparams).trans (le_max_left _ _)
  have hParamsN : Nparams ≤ N := (le_max_right Nsmall Nparams).trans (le_max_left _ _)
  refine ⟨C₀, N, hNcross.trans (le_max_left _ _), hNsmall.trans_le hSmallN, ?_⟩
  intro b q B freq hb hq hInit hbase hFreq hMax hBpos hFloor j older parent kp ap E start finish p Bt
    w μ L LNext half hFinish hRatio hσlo hσhi hνlo hνhi hBd hB hBt hE
  have hbase₁ : 1 < freq 0 := hNsmall.trans_le (hSmallN.trans hbase)
  have hMono := frequencySchedule_frequency_mono b q freq hb hbase₁.le hFreq
  have hμlarge : N ≤ μ := hbase.trans (hMono (Nat.zero_le _))
  obtain ⟨hμ, hLogL, hStep, hUpper⟩ :=
    frequencySchedule_laterWindow_gains b q B freq hb hq hInit hbase₁ hFreq hMax hBpos hFloor j
  have hL : 0 < L := (Real.log_pos hμ).trans_le hLogL
  have hLNext : L ≤ LNext := by linarith only [hStep, hL]
  have hLone : 1 ≤ L := by
    have hs := Real.log_le_log (Real.exp_pos 1)
      ((le_max_right (max Nsmall Nparams) (Real.exp 1)).trans hμlarge)
    rw [Real.log_exp] at hs
    exact hs.trans hLogL
  have hEps : w.ratio ≤ 1 := by
    rw [hRatio, couplingRatioOfGain, ← one_div, div_le_iff₀ (sq_pos_of_pos hL)]
    simpa only [one_mul] using (one_le_pow₀ hLone : 1 ≤ L ^ (2 : ℕ))
  -- the error `δ` by (6.6), from the bounds on the older gradient and on `E`
  have hG : ∀ t ∈ Icc start finish, HasDerivWithinAt w.B (Bt t) (Icc start finish) t := by
    change ∀ t ∈ Icc start finish, HasDerivWithinAt p.physical.B (Bt t) (Icc start finish) t
    rwa [p.older_gradient_eq]
  have hGnorm : ∀ t ∈ Icc start finish, ‖w.B t‖ ≤ freq j ^ 9 := by
    change ∀ t ∈ Icc start finish, ‖p.physical.B t‖ ≤ freq j ^ 9
    rwa [p.older_gradient_eq]
  have hEnorm : ∀ t ∈ Icc start finish, ‖w.E t‖ ≤ μ ^ (-1 / 4 : ℝ) := by
    change ∀ t ∈ Icc start finish, ‖p.physical.E t‖ ≤ μ ^ (-1 / 4 : ℝ)
    rwa [p.error_eq]
  have hη : w.thirdCoupling = w.firstCoupling * w.ratio := by
    calc
      _ = (w.thirdCoupling / w.firstCoupling) * w.firstCoupling :=
        (div_mul_cancel₀ _ w.first_coupling_positive.ne').symm
      _ = _ := mul_comm _ _
  have hTime : finish - start = 2 * half := by linarith only [hFinish]
  have hError := (w.errorSize_le_of_older_gradient hEps Bt hG hGnorm hBt hEnorm).2
  rw [hTime, hη] at hError
  have hB₀ : 0 ≤ freq j ^ 9 :=
    pow_nonneg (zero_le_one.trans (hbase₁.le.trans (hMono (Nat.zero_le _)))) _
  -- the hypotheses of the comparison and of the crossing hold on this window
  obtain ⟨hT, hClock, hMap, hSmallε, hSmallδ, hNext, hNextSmall, hHorizonHalf, hHorizon⟩ :=
    hSchedule b q B freq hb hq hInit (hSmallN.trans hbase) hFreq hMax hBpos hFloor j w
      hFinish hRatio hσlo hσhi hνlo hνhi hB₀ le_rfl le_rfl le_rfl hError
  let T := 2 * w.rate * half
  let scale := freq (j + 2)
  let next := couplingRatioOfGain LNext
  have hscale : 0 < scale := zero_lt_one.trans_le (hbase₁.le.trans (hMono (Nat.zero_le _)))
  have hPeak : 0 < scale ^ (-3 / 4 : ℝ) := Real.rpow_pos_of_pos hscale _
  -- the growing wave with maximum `scale^(-3/4)` and its first crossing
  obtain ⟨d⟩ := hExists (le_max_left Ncross Ncenter) w hT hscale hPeak hMap
    hSmallε hSmallδ hNext hNextSmall hHorizon
  -- the two conditions (5.5) at the origin, with `D = μ⁹`
  have hRate := (activationGrowthRate_bounds (zero_lt_one.trans hμ) hL.le hc hC
    hσlo hσhi hνlo hνhi).2
  obtain ⟨hGrowth, hInvCoupling⟩ := hParams w (hParamsN.trans hμlarge) hL
    (hLNext.trans hUpper) hνlo hRatio hRate
  have hCenterActual := hCenter (le_max_right Ncross Ncenter) w d hT hscale.ne'
    hSmallε hSmallδ (μ ^ 9) hGrowth hInvCoupling
  have hCenterOn : CenterWaveOn w.gradient d.waveVector d.amplitude start finish (μ ^ 9) := by
    change CenterWaveOn w.gradient d.waveVector d.amplitude start (w.clock T) (μ ^ 9)
      at hCenterActual
    rw [hClock] at hCenterActual
    exact hCenterActual
  -- the crossing lies in the first half of the interval and after the activation time
  have hFirstHalf : d.crossing - start ≤ half :=
    d.delay_bounds.2.trans ((div_le_iff₀ w.rate_pos).mpr (by
      simpa only [mul_comm half] using hHorizonHalf))
  have hStartCross : start < d.crossing := by
    have h := d.crossing_after_switch
    unfold PhysicalAmplification.clock at h
    linarith only [h, one_div_pos.mpr w.rate_pos]
  exact ⟨⟨T, rfl, hT, hClock, hSmallε, hSmallδ, d, hStartCross, hFirstHalf,
    hCenterOn.congr_gradient p.parent_gradient_eq⟩⟩

end TorusEuler.MovingWaveVector
