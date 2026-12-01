/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PDE.Analysis.Calculus.CompactCurry

public import NavierStokes.Mean.Updates.IntegratedMeanBalances

/-!
# The compact signed-stress primitive

A positive normalized bump is constructed in a chosen interior slow patch. Subtracting its exact
weighted moment makes the negative radial primitive compact. The physical construction is
normalized by the physical scale. This is the compactly supported radial inverse of Lemma 8.2
of the paper for the weights `e = 1, 2`, which solves `(D_r + e / R) σ = -f` for the
tangential stresses of Corollary 8.5 and the mean equations (8.3). The subtracted bump carries
the weighted moment of the source, so the corrected source has zero `R^e` moment.

## Main definitions

* `Patch`: a radial patch `a < left < right < b` for the bump.
* `density`, `cutoff`, `momentDensity`: the bump, its radial cutoff and its `r^e` normalization.
* `adjusted`, `primitive`, `sigma`: the moment-free source, its compact primitive and the stress.
* `physicalSigma`: the stress primitive in physical radius.

## Main results

* `primitive_supported`: the compact primitive is supported in `[a, b]`.
* `sigma_eq_negative_primitive`: the stress primitive is `-r^(-e) ∫_0^r s^e` of the source.
* `physicalSigma_eq_negative_primitive`: the same in physical radius.
* `physical_radialDivergence`: the weight-`e` radial divergence of the physical primitive.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 8.2 and the proof of Proposition 9.6, Step 2: the compactly supported stresses `σ_e`
  for `e = 1, 2`.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators

namespace NavierStokes.SignedStressPrimitive

/-- A radial patch `a < left < right < b` with `a > 0`.  The bump lives in
`[left, right]` and every source lives in `[a, b]`. -/
structure Patch where
  /-- The inner endpoint of the source interval `[a, b]`. -/
  a : ℝ
  /-- The outer endpoint of the source interval `[a, b]`. -/
  b : ℝ
  /-- The left endpoint of the bump interval `[left, right]`. -/
  left : ℝ
  /-- The right endpoint of the bump interval `[left, right]`. -/
  right : ℝ
  /-- The source interval begins at positive radius. -/
  a_pos : 0 < a
  /-- The bump interval begins strictly inside the source interval. -/
  a_lt_left : a < left
  /-- The bump interval has strictly ordered endpoints. -/
  left_lt_right : left < right
  /-- The bump interval ends strictly inside the source interval. -/
  right_lt_b : right < b

/-- The outer endpoints of a patch are ordered. -/
theorem Patch.a_lt_b (P : Patch) : P.a < P.b :=
  P.a_lt_left.trans (P.left_lt_right.trans P.right_lt_b)

/-- The inner bump endpoint is positive. -/
theorem Patch.left_pos (P : Patch) : 0 < P.left := P.a_pos.trans P.a_lt_left

/-- The normalized bump density on `[left, right]`. -/
noncomputable def density (P : Patch) : ℝ → ℝ :=
  PressureStream.rho P.left P.right P.left_lt_right

/-- The bump density is smooth. -/
private theorem density_contDiff (P : Patch) : ContDiff ℝ ∞ (density P) :=
  PressureStream.rho_contDiff _ _ _

/-- The bump density is supported in `[left, right]`. -/
private theorem density_support (P : Patch) : support (density P) ⊆ Icc P.left P.right :=
  PressureStream.rho_support _ _ _

/-- The bump density as a function of the radial and slow variables. -/
noncomputable def densityLift (P : Patch) (z : ℝ × ℝ) : ℝ := density P z.1

/-- The lifted density is smooth. -/
private theorem densityLift_contDiff (P : Patch) : ContDiff ℝ ∞ (densityLift P) :=
  (density_contDiff P).comp contDiff_fst

/-- The lifted density is radially supported in `[left, right]`. -/
private theorem densityLift_supported (P : Patch) :
    RadialAlias.RadiallySupported P.left P.right (densityLift P) :=
  fun _ h ↦ density_support P h

/-- The radial cutoff `∫_0^r density`, zero before the bump and one after it. -/
noncomputable def cutoff (P : Patch) (r : ℝ) : ℝ :=
  TransportPrimitive.pastIntegral 0 (0 : ℝ) (densityLift P) (r, 0)

/-- The radial cutoff is smooth. -/
theorem cutoff_contDiff (P : Patch) : ContDiff ℝ ∞ (cutoff P) :=
  (TransportPrimitive.pastIntegral_contDiff (densityLift_contDiff P) (densityLift_supported P)).comp
    (contDiff_id.prodMk contDiff_const)

/-- The total integral of the lifted density is one at every point. -/
private theorem cutoff_total (P : Patch) (r : ℝ) :
    TransportPrimitive.totalIntegral 0 (0 : ℝ) (densityLift P) (r, 0) = 1 := by
  rw [TransportPrimitive.totalIntegral_eq_radialInterval
    (densityLift_contDiff P).continuous (densityLift_supported P)]
  simp only [densityLift]
  have h := IntegratedMeanBalances.radialMoment_eq_interval
    (densityLift_contDiff P).continuous (densityLift_supported P) 0 0
  simp only [IntegratedMeanBalances.radialMoment, IntegratedMeanBalances.moment,
    densityLift, pow_zero, one_mul] at h
  exact h.symm.trans (PressureStream.rho_integral _ _ _)

/-- The cutoff vanishes for `r ≤ left`. -/
theorem cutoff_zero (P : Patch) {r : ℝ} (hr : r ≤ P.left) : cutoff P r = 0 :=
  TransportPrimitive.pastIntegral_eq_zero_of_le
    (densityLift_contDiff P).continuous (densityLift_supported P) (r, 0) hr

/-- The cutoff equals one for `r ≥ right`. -/
theorem cutoff_one (P : Patch) {r : ℝ} (hr : P.right ≤ r) : cutoff P r = 1 := by
  change TransportPrimitive.pastIntegral 0 (0 : ℝ) (densityLift P) (r, 0) = 1
  rw [TransportPrimitive.pastIntegral_eq_total_of_ge (densityLift_supported P) (r, 0) hr,
    cutoff_total]

/-- A smooth version of `r^(-e)`, which agrees with `r^(-e)` for `r ≥ a`. -/
noncomputable def inversePower (P : Patch) (e : ℕ) (r : ℝ) : ℝ :=
  ((RadialPullback.positiveRadius (P.a / 4) r) ^ e)⁻¹

/-- The smoothed inverse power is smooth. -/
theorem inversePower_contDiff (P : Patch) (e : ℕ) : ContDiff ℝ ∞ (inversePower P e) :=
  ((RadialPullback.positiveRadius_contDiff _).pow e).inv
    (fun r ↦ pow_ne_zero _ (RadialPullback.positiveRadius_pos (by linarith [P.a_pos]) r).ne')

/-- The smoothed inverse power equals `(r ^ e)⁻¹` on `r ≥ a`. -/
private theorem inversePower_eq (P : Patch) (e : ℕ) {r : ℝ} (hr : P.a ≤ r) :
    inversePower P e r = (r ^ e)⁻¹ := by
  unfold inversePower
  rw [RadialPullback.positiveRadius_eq_self (by linarith [P.a_pos]) (by linarith [P.a_pos])]

/-- The bump divided by `r^e`, so that its `r^e` moment is one. -/
noncomputable def momentDensity (P : Patch) (e : ℕ) (r : ℝ) : ℝ := inversePower P e r * density P r

/-- The moment density is smooth. -/
private theorem momentDensity_contDiff (P : Patch) (e : ℕ) : ContDiff ℝ ∞ (momentDensity P e) :=
  (inversePower_contDiff P e).mul (density_contDiff P)

/-- Multiplying the moment density by `r^e` returns the bump density. -/
private theorem weighted_momentDensity (P : Patch) (e : ℕ) (r : ℝ) :
    r ^ e * momentDensity P e r = density P r := by
  by_cases h : density P r = 0
  · simp [momentDensity, h]
  have hr := density_support P h
  have hr0 : 0 < r := P.left_pos.trans_le hr.1
  rw [momentDensity, inversePower_eq P e (P.a_lt_left.le.trans hr.1)]
  field_simp [hr0.ne']

section Primitive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weighted source `r^e F`. -/
noncomputable def weightedSource (e : ℕ) (F : ℝ × E → ℝ) (z : ℝ × E) : ℝ := z.1 ^ e * F z
/-- The `r^e` radial moment of a source at each slow point. -/
noncomputable def mass (e : ℕ) (F : ℝ × E → ℝ) : E → ℝ := IntegratedMeanBalances.radialMoment e F
/-- The bump carrying the full `r^e` moment of the source. -/
noncomputable def bumpCorrection (P : Patch) (e : ℕ) (F : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  momentDensity P e z.1 * mass e F z.2
/-- The source minus its moment bump.  Its `r^e` moment vanishes. -/
noncomputable def adjusted (P : Patch) (e : ℕ) (F : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  F z - bumpCorrection P e F z
/-- The compact radial primitive of `r^e F`, with the total moment removed by the
cutoff. -/
noncomputable def primitive (P : Patch) (e : ℕ) (F : ℝ × E → ℝ) : ℝ × E → ℝ :=
  TransportPrimitive.compactIntegral (cutoff P) 0 0 (weightedSource e F)
/-- The stress primitive `-r^(-e)` times the compact primitive. -/
noncomputable def sigma (P : Patch) (e : ℕ) (F : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  -inversePower P e z.1 * primitive P e F z

omit [NormedSpace ℝ E] in
/-- The weighted source is continuous when the source is. -/
private theorem weightedSource_continuous (e : ℕ) {F : ℝ × E → ℝ} (hF : Continuous F) :
    Continuous (weightedSource e F) := (continuous_fst.pow e).mul hF

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The weighted source keeps the radial support of the source. -/
private theorem weightedSource_supported (e : ℕ) {P : Patch} {F : ℝ × E → ℝ}
    (hF : RadialAlias.RadiallySupported P.a P.b F) :
    RadialAlias.RadiallySupported P.a P.b (weightedSource e F) :=
  fun _ h ↦ hF (right_ne_zero_of_mul h)

/-- The compact primitive is radially supported in `[a, b]`. -/
private theorem primitive_supported (P : Patch) (e : ℕ) {F : ℝ × E → ℝ} (hF : Continuous F)
    (hs : RadialAlias.RadiallySupported P.a P.b F) :
    RadialAlias.RadiallySupported P.a P.b (primitive P e F) :=
  TransportPrimitive.compactIntegral_supported ((continuous_fst.pow e).mul hF)
    (weightedSource_supported e hs)
    (fun _ hr ↦ cutoff_zero P (hr.trans P.a_lt_left.le))
    (fun _ hr ↦ cutoff_one P (P.right_lt_b.le.trans hr))

/-- The stress primitive is smooth. -/
theorem sigma_contDiff (P : Patch) (e : ℕ) {F : ℝ × E → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : RadialAlias.RadiallySupported P.a P.b F) : ContDiff ℝ ∞ (sigma P e F) :=
  (((inversePower_contDiff P e).comp contDiff_fst).neg).mul
    (TransportPrimitive.compactIntegral_contDiff (cutoff_contDiff P)
      ((contDiff_fst.pow e).mul hF) (weightedSource_supported e hs))

/-- The total radial integral of the weighted source is its moment. -/
private theorem total_weightedSource (P : Patch) (e : ℕ) {F : ℝ × E → ℝ} (hF : Continuous F)
    (hs : RadialAlias.RadiallySupported P.a P.b F) (z : ℝ × E) :
    TransportPrimitive.totalIntegral 0 (0 : E) (weightedSource e F) z = mass e F z.2 := by
  rw [TransportPrimitive.totalIntegral_eq_radialInterval
    (weightedSource_continuous e hF) (weightedSource_supported e hs)]
  simp only [zero_mul, zero_smul, add_zero, weightedSource]
  exact (IntegratedMeanBalances.radialMoment_eq_interval hF hs e z.2).symm

/-- For sources supported in `r ≥ a ≥ 0`, the past integral from zero is the
interval integral over `[0, r]`. -/
private theorem past_zero_eq_integral {a b : ℝ} (ha : 0 ≤ a) {F : ℝ × E → ℝ} (hF : Continuous F)
    (hs : RadialAlias.RadiallySupported a b F) (z : ℝ × E) :
    TransportPrimitive.pastIntegral 0 (0 : E) F z = ∫ r in (0 : ℝ)..z.1, F (r, z.2) := by
  have hs0 : RadialAlias.RadiallySupported 0 b F := fun y hy ↦ ⟨ha.trans (hs hy).1, (hs hy).2⟩
  simpa only [zero_mul, zero_smul, add_zero] using
    TransportPrimitive.pastIntegral_eq_radialInterval (M := 0) (v := (0 : E)) hF hs0 z

/-- The compact primitive is the interval integral of `r^e` times the adjusted
source. -/
private theorem primitive_eq_integral (P : Patch) (e : ℕ) {F : ℝ × E → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : RadialAlias.RadiallySupported P.a P.b F) (z : ℝ × E) :
    primitive P e F z = ∫ r in (0 : ℝ)..z.1, r ^ e * adjusted P e F (r, z.2) := by
  have hiF : IntervalIntegrable (fun r ↦ r ^ e * F (r, z.2)) volume 0 z.1 :=
    ((continuous_id.pow e).mul
        (hF.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  have hiD : IntervalIntegrable (fun r ↦ density P r * mass e F z.2) volume 0 z.1 :=
    ((density_contDiff P).continuous.mul continuous_const).intervalIntegrable _ _
  have heq : (fun r ↦ r ^ e * adjusted P e F (r, z.2)) =
      fun r ↦ r ^ e * F (r, z.2) - density P r * mass e F z.2 := by
    funext r
    dsimp [adjusted, bumpCorrection]
    rw [mul_sub, ← mul_assoc, weighted_momentDensity]
  rw [heq, intervalIntegral.integral_sub hiF hiD, intervalIntegral.integral_mul_const]
  unfold primitive TransportPrimitive.compactIntegral
  rw [past_zero_eq_integral P.a_pos.le (weightedSource_continuous e hF.continuous)
    (weightedSource_supported e hs), total_weightedSource P e hF.continuous hs,
    cutoff, past_zero_eq_integral P.left_pos.le (densityLift_contDiff P).continuous
      (densityLift_supported P) (z.1, 0)]
  rfl

/-- The stress primitive is `-r^(-e) ∫_0^r s^e (adjusted source)`. -/
private theorem sigma_eq_negative_primitive (P : Patch) (e : ℕ) {F : ℝ × E → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : RadialAlias.RadiallySupported P.a P.b F) (z : ℝ × E) :
    sigma P e F z = -(∫ r in (0 : ℝ)..z.1, r ^ e * adjusted P e F (r, z.2)) / z.1 ^ e := by
  rw [← primitive_eq_integral P e hF hs]
  by_cases h : primitive P e F z = 0
  · simp [sigma, h]
  rw [sigma, inversePower_eq P e (primitive_supported P e hF.continuous hs h).1]
  ring

/-- The constructed interior bump carries the full edge weight, because its
support lies in a fixed compact subset of the active annulus. -/
theorem momentDensity_meanClass (P : Patch) (e : ℕ) {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR)
    (ε slow : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1) (hslow : ∀ n, 1 ≤ slow n) :
    WeightedClasses.MeanClass
      (WeightedRadialPrimitive.logStripData P.a P.b cL cR P.a_pos hcL hcR ε slow hε hε1 hslow)
      0 (fun _ (z : ℝ × E) ↦ momentDensity P e z.1) := by
  let s :=
    WeightedRadialPrimitive.logStripData (E := E) P.a P.b cL cR P.a_pos hcL hcR ε slow hε hε1 hslow
  have hmem : ∀ r ∈ Icc P.left P.right, (r, (0 : E)) ∈ s.domain := by
    intro r hr
    exact ⟨P.a_lt_left.trans_le hr.1, hr.2.trans_lt P.right_lt_b⟩
  have hc : ContinuousOn (fun r ↦ s.zeta (r, (0 : E))) (Icc P.left P.right) :=
    s.zeta_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmem
  have hp : ∀ r ∈ Icc P.left P.right, 0 < s.zeta (r, (0 : E)) := by
    intro r hr
    exact WeightedRadialPrimitive.zeta_pos cL cR
      (WeightedRadialPrimitive.logPosition_mem P.a_pos (hmem r hr))
  obtain ⟨D, hD, hDb⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) isCompact_Icc hc hp
  have hs : RadialAlias.RadiallySupported P.left P.right (fun z : ℝ × E ↦ momentDensity P e z.1) :=
    fun _ hz ↦ density_support P (right_ne_zero_of_mul hz)
  refine ⟨fun _ z hz ↦ s.zeta_nonneg z hz,
    fun _ ↦ ((momentDensity_contDiff P e).comp contDiff_fst).contDiffOn, ?_⟩
  intro m
  obtain ⟨C, hC, hCb⟩ := WeightedRadialPrimitive.cutoff_finiteJet_bound (E := E)
    P.a P.b (momentDensity P e) (momentDensity_contDiff P e) m
  refine ⟨C / D, div_nonneg hC hD.le, 0, ?_⟩
  intro n z hz j hj
  change ‖iteratedFDeriv ℝ j (fun z : ℝ × E ↦ momentDensity P e z.1) z‖ ≤
    WeightedClasses.majorant s (fun _ y ↦ s.zeta y) 0 (C / D) 0 n z
  simp only [WeightedClasses.majorant, Real.rpow_zero, pow_zero, mul_one]
  by_cases hi : z.1 ∈ Icc P.left P.right
  · have hd : D ≤ s.zeta z := hDb z.1 hi
    calc
      _ ≤ C := hCb j hj z ⟨hz.1.le, hz.2.le⟩
      _ = (C / D) * D := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (div_nonneg hC hD.le)
  · have hzj : iteratedFDeriv ℝ j (fun z : ℝ × E ↦ momentDensity P e z.1) z = 0 := by
      by_contra hn
      exact hi (TransportPrimitive.iteratedFDeriv_supported hs j hn)
    rw [hzj, norm_zero]
    exact mul_nonneg (div_nonneg hC hD.le) (s.zeta_nonneg z hz)

/-- The stress primitive of the torus average. -/
noncomputable def barSigma (P : Patch) (e : ℕ) (F : PressureStream.Lift E → ℝ) : ℝ × E → ℝ :=
  sigma P e (PressureStream.torusAverage F)

/-- Slow coefficients are constant along the ordinary radial integration. -/
theorem sigma_slow_mul (P : Patch) (e : ℕ) (k : E → ℝ) (F : ℝ × E → ℝ) (z : ℝ × E) :
    sigma P e (fun y ↦ k y.2 * F y) z = k z.2 * sigma P e F z := by
  have hp : TransportPrimitive.pastIntegral 0 (0 : E) (weightedSource e (fun y ↦ k y.2 * F y)) z =
      k z.2 * TransportPrimitive.pastIntegral 0 (0 : E) (weightedSource e F) z := by
    unfold TransportPrimitive.pastIntegral
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall
        (fun u ↦ by simp [weightedSource, TransportPrimitive.shift]; ring)
  have ht : TransportPrimitive.totalIntegral 0 (0 : E) (weightedSource e (fun y ↦ k y.2 * F y)) z =
      k z.2 * TransportPrimitive.totalIntegral 0 (0 : E) (weightedSource e F) z := by
    unfold TransportPrimitive.totalIntegral
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall
        (fun u ↦ by simp [weightedSource, TransportPrimitive.shift]; ring)
  unfold sigma primitive TransportPrimitive.compactIntegral
  rw [hp, ht]
  simp only [smul_eq_mul]
  ring

end Primitive

section Physical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The physical radial length `√q`, as in the chart `R = r / √Q`. -/
noncomputable def lengthScale (q : E → ℝ) (p : E) : ℝ := Real.sqrt (q p)
/-- The source read in the native radial variable `R`, so that `r = √q R`. -/
noncomputable def nativeSource (q : E → ℝ) (F : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  F (lengthScale q z.2 * z.1, z.2)
/-- The moment density transported to physical radius, normalized so that its
`r^e` moment is still one. -/
noncomputable def physicalDensity (P : Patch) (e : ℕ) (q : E → ℝ) (z : ℝ × E) : ℝ :=
  momentDensity P e (z.1 / lengthScale q z.2) / lengthScale q z.2 ^ (e + 1)
/-- The physical moment bump carrying the `r^e` moment of the source. -/
noncomputable def physicalBump (P : Patch) (e : ℕ) (q : E → ℝ) (F : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  physicalDensity P e q z * mass e F z.2
/-- The physical source minus its physical moment bump. -/
noncomputable def physicalAdjusted (P : Patch) (e : ℕ) (q : E → ℝ) (F : ℝ × E → ℝ)
    (z : ℝ × E) : ℝ :=
  F z - physicalBump P e q F z
/-- The physical stress primitive: the native primitive of the native source,
rescaled by the length `√q`. -/
noncomputable def physicalSigma (P : Patch) (e : ℕ) (q : E → ℝ) (F : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  lengthScale q z.2 * sigma P e (nativeSource q F) (z.1 / lengthScale q z.2, z.2)

/-- Radial support stated directly using the physical q, with no band index. -/
def PhysicalSupport (P : Patch) (q : E → ℝ) (F : ℝ × E → ℝ) : Prop :=
  ∀ z, F z ≠ 0 → z.1 / lengthScale q z.2 ∈ Icc P.a P.b

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The physical length is positive. -/
private theorem lengthScale_pos {q : E → ℝ} (hq : ∀ p, 0 < q p) (p : E) : 0 < lengthScale q p :=
  Real.sqrt_pos.mpr (hq p)

/-- The physical length is smooth. -/
private theorem lengthScale_contDiff {q : E → ℝ} (hq : ContDiff ℝ ∞ q) (hpos : ∀ p, 0 < q p) :
    ContDiff ℝ ∞ (lengthScale q) := hq.sqrt (fun p ↦ (hpos p).ne')

/-- The native source is smooth. -/
private theorem nativeSource_contDiff {q : E → ℝ} (hq : ContDiff ℝ ∞ q) (hpos : ∀ p, 0 < q p)
    {F : ℝ × E → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (nativeSource q F) :=
  hF.comp ((((lengthScale_contDiff hq hpos).comp contDiff_snd).mul contDiff_fst).prodMk
      contDiff_snd)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Physical support makes the native source radially supported in `[a, b]`. -/
private theorem nativeSource_supported (P : Patch) {q : E → ℝ} (hq : ∀ p, 0 < q p)
    {F : ℝ × E → ℝ} (hs : PhysicalSupport P q F) :
    RadialAlias.RadiallySupported P.a P.b (nativeSource q F) := by
  intro z hz
  have h := hs (lengthScale q z.2 * z.1, z.2) hz
  simp only [mul_div_cancel_left₀ _ (lengthScale_pos hq z.2).ne'] at h
  exact h

/-- Dilating the radial variable by `s > 0` divides the `r^e` moment by
`s^(e + 1)`. -/
theorem integral_dilate_weighted (e : ℕ) (f : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ r, r ^ e * f (s * r)) = (∫ r, r ^ e * f r) / s ^ (e + 1) := by
  have he : (fun r ↦ r ^ e * f (s * r)) =
      fun r ↦ (s ^ e)⁻¹ * ((s * r) ^ e * f (s * r)) := by
    funext r
    rw [mul_pow]
    field_simp [hs.ne']
  rw [he, integral_const_mul, Measure.integral_comp_mul_left (fun r ↦ r ^ e * f r) s]
  rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul, pow_succ]
  field_simp [hs.ne']

/-- The interval form of the weighted dilation identity. -/
private theorem interval_dilate_weighted (e : ℕ) (f : ℝ → ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (∫ r in (0 : ℝ)..x, r ^ e * f (s * r)) =
      (∫ r in (0 : ℝ)..(s * x), r ^ e * f r) / s ^ (e + 1) := by
  have he : (fun r ↦ r ^ e * f (s * r)) =
      fun r ↦ (s ^ e)⁻¹ * ((s * r) ^ e * f (s * r)) := by
    funext r
    rw [mul_pow]
    field_simp [hs.ne']
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun r ↦ r ^ e * f r) hs.ne']
  rw [mul_zero, smul_eq_mul, pow_succ]
  field_simp [hs.ne']

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The native moment is the physical moment divided by `√q^(e + 1)`. -/
private theorem nativeSource_mass (e : ℕ) {q : E → ℝ} (hq : ∀ p, 0 < q p)
    (F : ℝ × E → ℝ) (p : E) :
    mass e (nativeSource q F) p = mass e F p / lengthScale q p ^ (e + 1) :=
  integral_dilate_weighted e (fun r ↦ F (r, p)) (lengthScale_pos hq p)

/-- The physical density is smooth. -/
private theorem physicalDensity_contDiff (P : Patch) (e : ℕ) {q : E → ℝ}
    (hq : ContDiff ℝ ∞ q) (hpos : ∀ p, 0 < q p) : ContDiff ℝ ∞ (physicalDensity P e q) := by
  have hs := (lengthScale_contDiff hq hpos).comp (contDiff_snd (E := ℝ))
  exact ((momentDensity_contDiff P e).comp
    (contDiff_fst.div hs (fun z ↦ (lengthScale_pos hpos z.2).ne'))).div (hs.pow (e + 1))
      (fun z ↦ pow_ne_zero _ (lengthScale_pos hpos z.2).ne')

/-- The physical moment is smooth in the slow variable. -/
private theorem physical_mass_contDiff (P : Patch) (e : ℕ) {q : E → ℝ}
    (hq : ContDiff ℝ ∞ q) (hpos : ∀ p, 0 < q p) {F : ℝ × E → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : PhysicalSupport P q F) : ContDiff ℝ ∞ (mass e F) := by
  have hn := IntegratedMeanBalances.radialMoment_smooth (nativeSource_contDiff hq hpos hF)
    (nativeSource_supported P hpos hs) e
  have he : mass e F = fun p ↦ lengthScale q p ^ (e + 1) * mass e (nativeSource q F) p := by
    funext p
    rw [nativeSource_mass e hpos]
    field_simp [(lengthScale_pos hpos p).ne']
  rw [he]
  exact ((lengthScale_contDiff hq hpos).pow (e + 1)).mul hn

/-- The physical stress primitive is smooth. -/
private theorem physicalSigma_contDiff (P : Patch) (e : ℕ) {q : E → ℝ}
    (hq : ContDiff ℝ ∞ q) (hpos : ∀ p, 0 < q p) {F : ℝ × E → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : PhysicalSupport P q F) : ContDiff ℝ ∞ (physicalSigma P e q F) := by
  have hl : ContDiff ℝ ∞ (fun z : ℝ × E ↦ lengthScale q z.2) :=
    (lengthScale_contDiff hq hpos).comp contDiff_snd
  exact hl.mul ((sigma_contDiff P e (nativeSource_contDiff hq hpos hF)
    (nativeSource_supported P hpos hs)).comp
      ((contDiff_fst.div hl (fun z ↦ (lengthScale_pos hpos z.2).ne')).prodMk contDiff_snd))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Adjusting the native source is the native form of the physical adjustment. -/
private theorem native_adjusted_eq (P : Patch) (e : ℕ) {q : E → ℝ} (hq : ∀ p, 0 < q p)
    (F : ℝ × E → ℝ) (z : ℝ × E) :
    adjusted P e (nativeSource q F) z =
      physicalAdjusted P e q F (lengthScale q z.2 * z.1, z.2) := by
  simp only [adjusted, bumpCorrection, nativeSource, physicalAdjusted, physicalBump,
      physicalDensity,
    nativeSource_mass e hq, mul_div_cancel_left₀ _ (lengthScale_pos hq z.2).ne']
  ring

/-- The physical sigma is exactly the requested negative primitive from zero.
No fixed-Q chart enters this definition or identity. -/
private theorem physicalSigma_eq_negative_primitive (P : Patch) (e : ℕ) {q : E → ℝ}
    (hq : ContDiff ℝ ∞ q) (hpos : ∀ p, 0 < q p) {F : ℝ × E → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : PhysicalSupport P q F) (z : ℝ × E) :
    physicalSigma P e q F z =
      -(∫ r in (0 : ℝ)..z.1, r ^ e * physicalAdjusted P e q F (r, z.2)) / z.1 ^ e := by
  have hl := lengthScale_pos hpos z.2
  unfold physicalSigma
  rw [sigma_eq_negative_primitive P e (nativeSource_contDiff hq hpos hF)
      (nativeSource_supported P hpos hs)]
  simp_rw [native_adjusted_eq P e hpos]
  rw [interval_dilate_weighted e (fun r ↦ physicalAdjusted P e q F (r, z.2)) hl,
    mul_div_cancel₀ z.1 hl.ne']
  rw [div_pow, pow_succ]
  by_cases hr : z.1 = 0
  · simp [hr]
  · field_simp [hl.ne', hr]

/-- The weight-`e` radial divergence of the physical stress primitive is minus
the physical adjusted source: `(D_r + e / r) σ = -f`. -/
private theorem physical_radialDivergence (P : Patch) (e : ℕ) {q : E → ℝ}
    (hq : ContDiff ℝ ∞ q) (hpos : ∀ p, 0 < q p) {F : ℝ × E → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : PhysicalSupport P q F) (p : E) {r : ℝ} :
    IntegratedMeanBalances.radialDivergence e (fun t ↦ physicalSigma P e q F (t, p)) r =
      -physicalAdjusted P e q F (r, p) := by
  rcases eq_or_ne r 0 with rfl | hr
  · -- near the axis both the adjusted source and the primitive vanish
    have hl := lengthScale_pos hpos p
    have hδ : 0 < P.a * lengthScale q p := mul_pos P.a_pos hl
    have hadj : ∀ t < P.a * lengthScale q p, physicalAdjusted P e q F (t, p) = 0 := by
      intro t ht
      have htl : t / lengthScale q p < P.a := by rwa [div_lt_iff₀ hl]
      have hF0 : F (t, p) = 0 := by
        by_contra h
        exact absurd (hs (t, p) h).1 (not_le.2 htl)
      have hd0 : density P (t / lengthScale q p) = 0 := by
        by_contra h
        exact absurd (density_support P (Function.mem_support.2 h)).1
          (not_le.2 (htl.trans P.a_lt_left))
      simp [physicalAdjusted, physicalBump, physicalDensity, momentDensity, hF0, hd0]
    have hσ : (fun t ↦ physicalSigma P e q F (t, p)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hδ] with t ht
      have ht' : t < P.a * lengthScale q p := ht
      have hi : ∫ u in (0 : ℝ)..t, u ^ e * physicalAdjusted P e q F (u, p) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_,
          intervalIntegral.integral_zero]
        intro u hu
        have hu' : u < P.a * lengthScale q p :=
          (Set.mem_uIcc.1 hu).elim (fun h ↦ h.2.trans_lt ht') (fun h ↦ h.2.trans_lt hδ)
        simp [hadj u hu']
      change physicalSigma P e q F (t, p) = 0
      rw [physicalSigma_eq_negative_primitive P e hq hpos hF hs]
      simp [hi]
    simp [IntegratedMeanBalances.radialDivergence, hσ.deriv_eq, hadj 0 hδ]
  have hc : Continuous (fun t ↦ t ^ e * physicalAdjusted P e q F (t, p)) :=
    (continuous_id.pow e).mul ((hF.sub ((physicalDensity_contDiff P e hq hpos).mul
      ((physical_mass_contDiff P e hq hpos hF hs).comp contDiff_snd))).continuous.comp
        (continuous_id.prodMk continuous_const))
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).neg
  have hw : (fun t ↦ t ^ e * physicalSigma P e q F (t, p)) =
      -fun t ↦ ∫ u in (0 : ℝ)..t, u ^ e * physicalAdjusted P e q F (u, p) := by
    funext t
    rw [Pi.neg_apply, physicalSigma_eq_negative_primitive P e hq hpos hF hs]
    by_cases ht : t = 0
    · subst t
      simp
    · field_simp
  rw [← hw] at hd
  have hσ := (((physicalSigma_contDiff P e hq hpos hF hs).prod_left_slice p).differentiable
    (by simp) r).hasDerivAt
  have he := ((hasDerivAt_pow e r).mul hσ).unique hd
  apply mul_left_cancel₀ (pow_ne_zero e hr)
  dsimp only [IntegratedMeanBalances.radialDivergence]
  rcases e with _ | k
  · simpa using he
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at he
    rw [pow_succ] at he ⊢
    have hk : r ^ k * r * ((↑(k + 1) : ℝ) / r) = (↑k + 1) * r ^ k := by
      push_cast
      field_simp
    linear_combination he + physicalSigma P (k + 1) q F (r, p) * hk

/-- The weight-two radial divergence of the physical stress primitive is minus
the physical adjusted source. -/
theorem physical_angular_divergence (P : Patch) {q : E → ℝ}
    (hq : ContDiff ℝ ∞ q) (hpos : ∀ p, 0 < q p) {F : ℝ × E → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : PhysicalSupport P q F) (p : E) {r : ℝ} :
    IntegratedMeanBalances.radialDivergence 2 (fun t ↦ physicalSigma P 2 q F (t, p)) r =
      -physicalAdjusted P 2 q F (r, p) := by
  exact_mod_cast physical_radialDivergence P 2 hq hpos hF hs p (r := r)

/-- The weight-one radial divergence of the physical stress primitive is minus
the physical adjusted source. -/
theorem physical_axial_divergence (P : Patch) {q : E → ℝ}
    (hq : ContDiff ℝ ∞ q) (hpos : ∀ p, 0 < q p) {F : ℝ × E → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : PhysicalSupport P q F) (p : E) {r : ℝ} :
    IntegratedMeanBalances.radialDivergence 1 (fun t ↦ physicalSigma P 1 q F (t, p)) r =
      -physicalAdjusted P 1 q F (r, p) := by
  exact_mod_cast physical_radialDivergence P 1 hq hpos hF hs p (r := r)

/-- The physical stress primitive of the torus average. -/
noncomputable def physicalBarSigma (P : Patch) (e : ℕ) (q : E → ℝ)
    (F : PressureStream.Lift E → ℝ) : ℝ × E → ℝ :=
  physicalSigma P e q (PressureStream.torusAverage F)

end Physical

end NavierStokes.SignedStressPrimitive
