/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Mean.Physical.FiberClasses

/-!
# Mean corrections on an open slow domain

Several mean correction operators of Section 8 act fiberwise in the slow variable: the
zero-Haar-mean inverse `N⁻¹` of the auxiliary-time derivative (Lemma 8.6), the desired increment
built from it, and the axial stream potential `Ψ` of (8.14) in Proposition 8.3. Restricted to the
strip `slowDomain U` over an open set `U` of slow parameters, they preserve smoothness on the strip,
and division by the radius and the stream potential preserve the local mean classes `Mα` of
Definition 6.4 built from `localStripData`.

The first section describes the positive-time normalized rank domain of `MeanRankUpdate` through
`normalizedSlowDomain` and proves that it is open.

## Main definitions

* `normalizedSlowDomain`: the slow parameters of positive time with similarity coordinate `q` in
  a given open interval.

## Main results

* `temporalInverse_contDiffOn`: smoothness of the temporal inverse on the slow strip.
* `meanClass_divideRadius`, `meanClass_streamPotential`: preservation of the class `Mα`.
* `desiredIncrement_zeroMean_on`: the desired increment has zero auxiliary average.
-/

noncomputable section

namespace NavierStokes.PhysicalMeanDomain

open Set Function MeasureTheory Filter
open scoped ContDiff Topology Interval BigOperators
open WeightedClasses WeightedRadialPrimitive

variable {S V : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [CompleteSpace V]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

open RadialPullback

/-! ## The positive-time normalized rank domain -/

/-- The slow parameters `(t, x)` with `t > 0` whose similarity coordinate
`q = coordinateQ coord (t, x)` lies in the open interval `(qlo, qhi)`. -/
noncomputable def normalizedSlowDomain (coord qlo qhi : ℝ) : Set Plane :=
  {s | 0 < s.1 ∧ SimilarityCoordinates.coordinateQ coord (s.1, s.2) ∈ Ioo qlo qhi}

/-- The chart coordinate `q` of `MeanRankUpdate` is the similarity coordinate of the slow part of
the chart point. -/
theorem chartQ_eq_slow (coord : ℝ) (p : MeanRankUpdate.ChartPoint) :
    MeanRankUpdate.chartQ coord p = SimilarityCoordinates.coordinateQ coord
      (p.2.1.1, p.2.1.2) := rfl

/-- For `0 < coord < 1` the normalized slow domain is open. -/
theorem normalizedSlowDomain_open {coord : ℝ} (hc : 0 < coord) (hc1 : coord < 1)
    (qlo qhi : ℝ) : IsOpen (normalizedSlowDomain coord qlo qhi) := by
  have h := (MeanRankUpdate.normalizedDomain_isOpen hc hc1 qlo qhi (-1) 1).preimage
    (show Continuous (fun s : Plane ↦ ((0 : ℝ), (s, (0 : Plane)))) from
      continuous_const.prodMk (continuous_id.prodMk continuous_const))
  convert! h using 1
  ext s
  simp [normalizedSlowDomain, MeanRankUpdate.normalizedDomain, chartQ_eq_slow,
    PhysicalCoordinateBounds.positiveTime, MeanRankUpdate.chartInput_apply]

section TemporalClasses

variable [FiniteDimensional ℝ S]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] in
/-- The temporal inverse `N⁻¹` of Lemma 8.6 acts fiberwise: its value over a slow point depends only
on the input over that slow point. -/
theorem temporalInverse_fiberLocal : FiberLocal (S := S) TemporalMeanUpdate.temporalInverse := by
  intro f g s he r Y
  have hslice : SmoothFamilyTorusInverse.slice (TemporalMeanUpdate.sourceToFamily f) (r, s) =
      SmoothFamilyTorusInverse.slice (TemporalMeanUpdate.sourceToFamily g) (r, s) := by
    funext Z
    exact congrArg Complex.ofReal (he r Z)
  have hcoeff : SmoothFamilyTorusInverse.coefficient (TemporalMeanUpdate.sourceToFamily f) (r, s) =
      SmoothFamilyTorusInverse.coefficient (TemporalMeanUpdate.sourceToFamily g) (r, s) := by
    funext k
    unfold SmoothFamilyTorusInverse.coefficient
    rw [hslice]
  dsimp only [TemporalMeanUpdate.temporalInverse, SmoothFamilyTorusInverse.inverse]
  rw [hcoeff]

/-- The temporal inverse of a function that is smooth and periodic on the slow strip is smooth on
the strip. -/
theorem temporalInverse_contDiffOn {U : Set S} (hU : IsOpen U)
    {f : PressureStream.Lift S → ℝ} (hf : ContDiffOn ℝ ∞ f (slowDomain U))
    (hp : PeriodicOn U f) :
    ContDiffOn ℝ ∞ (TemporalMeanUpdate.temporalInverse f) (slowDomain U) :=
  temporalInverse_fiberLocal.contDiffOn_of_periodic
    (fun _ h hp ↦ TemporalMeanUpdate.temporalInverse_smooth h hp) hU hf hp

omit [FiniteDimensional ℝ S] in
omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The desired increment operator acts fiberwise in the slow variable. -/
theorem desiredIncrement_fiberLocal (h : ℝ) (n : ℕ) :
    FiberLocal (S := S) (TemporalMeanUpdate.desiredIncrement h n) := by
  intro f g s he r Y
  exact congrArg (fun x : ℝ ↦ -TemporalMeanUpdate.chartPrefactor h n * x)
    (temporalInverse_fiberLocal _ _ s (centered_fiberLocal f g s he) r Y)

end TemporalClasses

omit [CompleteSpace V] in
/-- The jets of the total radial integral over `[a, b]` at `p` are bounded by `C (b - a)` when the
jets of the integrand over the fiber of `p` are bounded by `C` on the band. -/
theorem totalIntegral_jet_bound_fiber {a b M : ℝ} (hab : a ≤ b) (v : Plane)
    {f : PressureStream.Lift S → V} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) (j : ℕ)
    (p : PressureStream.Lift S) (C : ℝ)
    (hb : ∀ R ∈ Icc a b, ∀ Y, ‖iteratedFDeriv ℝ j f (R, (p.2.1, Y))‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), v) f) p‖ ≤ C * (b - a) := by
  rw [TransportPrimitive.iteratedFDeriv_totalIntegral hf hs]
  have he := TransportPrimitive.totalIntegral_norm_le (M := M) (v := ((0 : S), v)) hab
    (freezeSlow_continuous (TransportPrimitive.iteratedFDeriv_contDiff hf j).continuous p.2.1)
    (freezeSlow_supported (TransportPrimitive.iteratedFDeriv_supported hs j) p.2.1)
    (fun R hR Y ↦ hb R hR Y.2) p
  simp only [totalIntegral_freeze] at he
  exact he

section FinalStreamClasses

variable [FiniteDimensional ℝ S]

omit [FiniteDimensional ℝ S] in
/-- Division by the radius `R` preserves the local mean class `Mα`. -/
private theorem meanClass_divideRadius {a b cL cR : ℝ}
    (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (U : Set S) (hU : IsOpen U) {α : ℝ} {f : ℕ → PressureStream.Lift S → ℝ}
    (hclass : MeanClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) α f) :
    MeanClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) α
      (fun n ↦ PressureStream.divideRadius (f n)) := by
  let φ : ℝ → ℝ := fun r ↦ (positiveRadius (a / 4) r)⁻¹
  have hφ : ContDiff ℝ ∞ φ := (positiveRadius_contDiff (a / 4)).inv
    (fun r ↦ (positiveRadius_pos (by positivity) r).ne')
  apply MeanRankUpdate.meanClass_congr_on
    (meanClass_radialMultiply ha hcL hcR ε L hε hεone hL U hU hclass hφ)
  intro n p hp
  dsimp [PressureStream.divideRadius, φ]
  rw [positiveRadius_eq_self (show 0 < a / 4 by positivity) (by linarith [hp.1.1])]
  simp only [div_eq_mul_inv, mul_comm]

/-- The axial stream potential `Ψ` of (8.14) of a desired increment in `Mα` lies in `Mα`. -/
theorem meanClass_streamPotential {a b d cL cR : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (U : Set S) (hU : IsOpen U) {α : ℝ} {f : ℕ → PressureStream.Lift S → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (slowDomain U))
    (hs : ∀ n, SupportedOn a b U (f n))
    (hclass : MeanClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) α f)
    (M : ℕ → ℝ) (v : ℕ → Plane) :
    MeanClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) α
      (fun n ↦ PressureStream.streamPotential d a b (M n) ((0 : S), v n) (f n)) := by
  have hw := meanClass_radialMultiply ha hcL hcR ε L hε hεone hL U hU hclass (φ := id) contDiff_id
  have hi := meanClass_physicalCompact ha hab hd hcL hcR ε L hε hεone hL U hU α M v
    (fun n ↦ PressureStream.weightedSource (f n))
    (fun n ↦ contDiffOn_fst.mul (hf n))
    (fun n p hp hn ↦ hs n p hp (right_ne_zero_of_mul hn)) hw
  exact meanClass_divideRadius ha hcL hcR ε L hε hεone hL U hU hi

end FinalStreamClasses

section TemporalUpdate

variable [FiniteDimensional ℝ S]

/-- On the slow strip the desired increment has zero auxiliary average at each point. -/
theorem desiredIncrement_zeroMean_on (h : ℝ) (n : ℕ) {U : Set S} (hU : IsOpen U)
    {f : PressureStream.Lift S → ℝ} (hf : ContDiffOn ℝ ∞ f (slowDomain U))
    (hper : PeriodicOn U f) (p : ℝ × S) (hp : p.2 ∈ U) :
    PressureStream.torusAverage (TemporalMeanUpdate.desiredIncrement h n f) p = 0 := by
  obtain ⟨c, _, hcs, hcf, he⟩ := exists_fiber_localization hU hp hf
  have hfg := ((desiredIncrement_fiberLocal h n).germ he).self_of_nhds
  rw [← PressureStream.torusAverage_congr_slice p (hfg p.1)]
  exact TemporalMeanUpdate.desiredIncrement_zeroMean h n hcf (localize_periodic hcs hper) p

end TemporalUpdate

end NavierStokes.PhysicalMeanDomain
