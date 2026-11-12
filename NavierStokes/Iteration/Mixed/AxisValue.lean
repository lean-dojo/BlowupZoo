/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Physical.Sum
import NavierStokes.Iteration.Diagonal.Solenoidal

/-!
# Preservation of the axis value under annular corrections

The local velocity of Proposition 9.9 is `velocitySum scales q A`, the curl of the potential
sum `∑ⱼ χ(scalesⱼ · q) Aⱼ` with shrinking cutoffs in the similarity variable `q`. The
correction potentials `Aⱼ` for `j ≥ 1` vanish near every axis point with `t < 1`, and only
finitely many cutoffs are active near a point with `q > 0`. Hence near such a point the
summed velocity equals the curl of the zeroth potential. No uniform support radius in the stage
number is needed. The physical coordinate `q = physicalQ h` satisfies
`q(t, 0) = 1 - t`, so that `q > 0` on the axis before the singular time.

## Main results

* `potentialSum_eq_first_near`: the cut potential sum agrees with its zeroth stage near `w`.
* `velocitySum_eq_first`: the summed velocity at `w` is the curl of the zeroth potential.
* `physicalQ_origin_tendsto`: `q(t, 0) = 1 - t` tends to `0` as `t ↑ 1`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.9, Step 2: the sum (9.21), whose annular representatives vanish near
  the axis at each `t < 1`.
-/
namespace NavierStokes.AxisPreservation

noncomputable section

open Set Filter Function ProblemStatement PhysicalWaveSum SolenoidalDiagonal
open scoped Topology BigOperators

/-- Near a point `w` with `q w > 0`, if every stage `Aⱼ` with `j ≠ 0` vanishes near `w`, the
cut potential sum agrees with its zeroth cut stage. Only finitely many cutoffs are nonzero
near `w`, so only finitely many vanishing germs are intersected. -/
theorem potentialSum_eq_first_near {scales : ℕ → ℝ}
    (hscales : Tendsto scales atTop atTop) {q : SpaceTime → ℝ}
    {A : ℕ → VelocityField} {w : SpaceTime}
    (hq : ContinuousAt q w) (hpos : 0 < q w)
    (hzero : ∀ j : ℕ, j ≠ 0 → A j =ᶠ[𝓝 w] fun _ ↦ 0) :
    potentialSum scales q A =ᶠ[𝓝 w] cutStage scales q A 0 := by
  classical
  obtain ⟨N, hN⟩ := eventually_zero_tail hscales hq hpos A
  have hfinite : ∀ᶠ y in 𝓝 w, ∀ j ∈ (Finset.range N).erase 0, A j y = 0 :=
    (eventually_all_finset _).2 (fun j hj ↦ hzero j (Finset.mem_erase.mp hj).1)
  filter_upwards [hN, hfinite] with y hlate hearly
  apply tsum_eq_single 0
  intro j hj
  by_cases hjN : j < N
  · have hjzero := hearly j (Finset.mem_erase.mpr ⟨hj, Finset.mem_range.mpr hjN⟩)
    simp only [cutStage, hjzero, smul_zero]
  · exact hlate j (Nat.le_of_not_gt hjN)

/-- Under the hypotheses of `potentialSum_eq_first_near`, and if the zeroth cutoff equals one
at `w` (that is, `|scales₀ · q w| < 1/2`), the summed velocity at `w` is `curl A₀ (w)`. -/
theorem velocitySum_eq_first {scales : ℕ → ℝ}
    (hscales : Tendsto scales atTop atTop) {q : SpaceTime → ℝ}
    {A : ℕ → VelocityField} {w : SpaceTime}
    (hq : ContinuousAt q w) (hpos : 0 < q w)
    (hzero : ∀ j : ℕ, j ≠ 0 → A j =ᶠ[𝓝 w] fun _ ↦ 0)
    (hsmall : |scales 0 * q w| < 1 / 2) :
    velocitySum scales q A w = SpatialCurl.spatialCurl (A 0) w := by
  have hfirst : cutStage scales q A 0 =ᶠ[𝓝 w] A 0 := by
    have hc := (SmoothCutoffs.scaledCutoff_eventually_one hsmall).comp_tendsto hq
    filter_upwards [hc] with y hy
    change SmoothCutoffs.scaledCutoff (scales 0) (q y) = 1 at hy
    simp only [cutStage, hy, one_smul]
  exact SpatialCurl.spatialCurl_eq_of_eventuallyEq
    ((potentialSum_eq_first_near hscales hq hpos hzero).trans hfirst)

/-- On the axis the physical similarity coordinate is the time to blowup: `q(t, 0) = 1 - t`. -/
private theorem physicalQ_origin {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {t : ℝ} (ht : t < 1) : physicalQ h (t, 0) = 1 - t := by
  change SimilarityCoordinates.coordinateQ (2 * h) (1 - t, 0) = 1 - t
  have hq := SimilarityCoordinates.coordinateQ_spec
    (by linarith : 0 < 2 * h) (by linarith : 2 * h < 1)
    (p := (1 - t, 0)) (by simpa using sub_pos.mpr ht)
  simpa only [SimilarityCoordinates.forwardScalar, zero_pow (by norm_num : 2 ≠ 0),
    zero_mul, sub_zero] using hq.2

/-- `q(t, 0) → 0` as `t ↑ 1`. -/
theorem physicalQ_origin_tendsto {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) :
    Tendsto (fun t : ℝ ↦ physicalQ h (t, 0)) (𝓝[<] 1) (𝓝 0) := by
  have hl : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ 1 - t) (1 : ℝ) :=
      continuousAt_const.sub continuousAt_id
    simpa using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Iio 1))
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1)] with t ht
  exact (physicalQ_origin hh hh1 ht).symm

end

end NavierStokes.AxisPreservation
