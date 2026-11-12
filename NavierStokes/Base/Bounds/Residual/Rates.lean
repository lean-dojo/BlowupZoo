/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Natural.Core
import NavierStokes.Iteration.Diagonal.Residual
import NavierStokes.Profiles.Modulated.Parametric
import NavierStokes.Analysis.Parametric.Extension.RadialExtension
import NavierStokes.Profiles.Annulus.Weight
import NavierStokes.Base.Axis.Tail
import NavierStokes.Base.Slow.Residual.FirstOrderEdge
import PDE.Solution.Singularity.FiniteTime.Riccati.Explicit

/-!
# Axis values and rates of the summed slow base

The slow base is the locally finite series of `SlowBorelBase`, with the radial streams summed before
their Cartesian curl is taken (Lemma 5.4 of the paper). The axis values of the sum are computed, the
jets of physical and Cartesian monomials are bounded, and the difference between the summed
potential, velocity and pressure and a fixed uncut prefix has finite jet rates. These rates give the
bound (5.35) of Lemma 5.4 along any physical approach to `q = 0`.

## Main definitions

* `PhysicalApproach`: a filter on space-time staying in a compact set before time `1`, with the
  radial chart coordinate in a fixed window and the chart scale tending to zero.
* `prefixPotential`, `prefixVelocity`, `prefixPressure`: the fields of the uncut prefix of
  length `J`.
* `summedPotential`: the vector potential of the summed base.

## Main results

* `baseVelocity_axis_tendsto_atTop`: the summed base keeps the leading axial blow-up.
* `cartesian_finite_monomials_bound`: jets of finite sums of Cartesian monomials lose one power
  of `q` per derivative.
* `velocity_prefix_rate`, `pressure_prefix_rate`: the base velocity and pressure differ from
  their uncut prefix by a finite jet rate increasing with the prefix length.
* `prefixVelocity_growth`: the prefix velocity itself has finite rate `-A - (M + 1)`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 5.4: the locally finite sum (5.34) and the comparison (5.35) with an uncut truncation.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.BaseResidual

open SlowBorelBase

section Axis

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Zero positive-order coefficient values are preserved by the sum,
irrespective of the cutoff schedule. -/
theorem slowSum_eq_leading_of_positive_zero (a : ℕ → ℕ) (h q : ℝ)
    {f : ℕ → Inner → V} {w : Inner} (hz : ∀ j, 0 < j → f j w = 0) :
    slowSum a h f (q, w) = f 0 w := by
  have hs : ∀ j, slowStage a h f j (q, w) = 0 := by
    intro j
    by_cases hj : j = 0
    · subst j; simp
    · rw [slowStage_eq hj]
      simp [powerStage, powerCoefficient, hz j (Nat.pos_of_ne_zero hj)]
  change f 0 w + ∑' j, slowStage a h f j (q, w) = f 0 w
  simp [hs]

/-- If the positive-order axial coefficients vanish on the axis, the summed base velocity at the
origin is the leading axial value `(1 - t) ^ (-A) * axial 0 (0, 0)` along the `z` axis. -/
theorem baseVelocity_at_origin {a : ℕ → ℕ} (ha : StrictMono a) {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d : Coefficients}
    (hd : SmoothCoefficients d) (C : ℝ)
    (hz : ∀ j, 0 < j → d.axial j (0, 0) = 0) {t : ℝ} (ht : t < 1) :
    baseVelocity a h C d (t, 0) =
      ((1 - t) ^ (-CoordinateAlgebra.A h) * d.axial 0 (0, 0)) •
        ProblemStatement.coordinateVector 2 := by
  have hp : (AxisymmetricFields.profilePoint t (0 : ℝ^3)).1 < 1 := ht
  have hH := (physicalProfile_smoothAt ha hh hh1
    (bundleComponent_smooth hd C 0) (-CoordinateAlgebra.A h) hp).differentiableAt (by simp)
  have hK := (physicalProfile_smoothAt ha hh hh1
    (bundleComponent_smooth hd C 1) (1 / 2 - CoordinateAlgebra.A h) hp).differentiableAt (by simp)
  change AxisymmetricFields.velocity (streamFactor a h C d) (swirlPotential a h C d)
    (t, 0) = _
  unfold streamFactor swirlPotential
  rw [AxisymmetricFields.velocity_on_axis _ _ t 0 hH hK (by simp) (by simp)]
  change (physicalProfile a h (-CoordinateAlgebra.A h) (bundleComponent C d 0)
    (t, (0, 0))) • _ = _
  have hchart : physicalChart h (t, (0, 0)) = (1 - t, (0, 0)) := by
    change (NaturalCore.physicalQ h (t, (0, 0)),
      (0 / NaturalCore.physicalQ h (t, (0, 0)), NaturalCore.physicalEta h (t, (0, 0)))) = _
    rw [NaturalCore.physicalQ_at_zero_z hh hh1 ht 0, NaturalCore.physicalEta_at_zero_z h t 0,
      zero_div]
  unfold physicalProfile
  rw [hchart, slowSum_eq_leading_of_positive_zero a h (1 - t)]
  · change ((1 - t) ^ (-CoordinateAlgebra.A h) *
      ProfileHistories.average (d.axial 0) (0, 0)) • _ = _
    rw [ProfileHistories.average_at_axis]
  · intro j hj
    change ProfileHistories.average (d.axial j) (0, 0) = 0
    rw [ProfileHistories.average_at_axis]
    exact hz j hj

/-- If the positive-order axial coefficients vanish on the axis and the leading one is positive,
the summed base velocity at the origin blows up as `t → 1⁻`. -/
theorem baseVelocity_axis_tendsto_atTop {a : ℕ → ℕ} (ha : StrictMono a) {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d : Coefficients}
    (hd : SmoothCoefficients d) (C : ℝ)
    (hz : ∀ j, 0 < j → d.axial j (0, 0) = 0) (h0 : 0 < d.axial 0 (0, 0)) :
    Tendsto (fun t : ℝ ↦ ‖baseVelocity a h C d (t, 0)‖) (𝓝[<] 1) atTop := by
  have hA : 0 < CoordinateAlgebra.A h := by dsimp [CoordinateAlgebra.A]; linarith
  have ht := (BlowupImplication.negative_power_tendsto_atTop hA
    (PDE.Solution.Singularity.FiniteTime.Riccati.tendsto_const_sub_nhdsLT_nhdsGT 1)).atTop_mul_pos
      h0 tendsto_const_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [baseVelocity_at_origin ha hh hh1 hd C hz ht, norm_smul]
  simp only [ProblemStatement.coordinateVector, PiLp.norm_single, norm_one,
    mul_one, Real.norm_eq_abs]
  exact (abs_of_pos (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht) _) h0)).symm

end Axis

section Monomials

open PhysicalCoordinateBounds

/-- The homogeneous lift is defined before solving the implicit coordinate
equation. This makes its degree an exact scaling identity. -/
private noncomputable def monomialLift (a b : ℝ) (f : Inner → ℝ) (y : Chart) : ℝ :=
  powerLift b y * f (xLift y, etaLift a y)

/-- Every smooth inner monomial has physical jets with a loss of one
power per derivative. The constant is derived by compactness and scaling. -/
private theorem physical_monomial_bound {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {f : Inner → ℝ} (hf : ContDiff ℝ ∞ f) (b lo hi qbig : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Chart, p.1 < 1 → (physicalChart h p).1 ≤ qbig →
      (physicalChart h p).2.1 ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ m (SimilarityProfile.pullback h b f) p‖ ≤
        C * (physicalChart h p).1 ^ (b - m) := by
  obtain ⟨C, hC, hb⟩ := homogeneous_derivative_bound
    (a := 2 * h) (by linarith) (by linarith) ((powerLift_contDiffOn b).mul
      (hf.comp_contDiffOn (xLift_contDiffOn.prodMk (etaLift_contDiffOn (2 * h)))))
    (fun r hr y hy ↦ show monomialLift (2 * h) b f (dilation (2 * h) r y) =
        r ^ b * monomialLift (2 * h) b f y by
      simp only [monomialLift, powerLift_homogeneous (2 * h) b hr hy,
        xLift_homogeneous (2 * h) hr, etaLift_homogeneous (2 * h) hr hy, Real.rpow_zero,
        one_mul]
      ring) lo hi qbig m
  refine ⟨C, hC, fun p hp hq hX ↦ ?_⟩
  -- The similarity pullback factors through the homogeneous monomial lift.
  rw [show SimilarityProfile.pullback h b f =
      (monomialLift (2 * h) b f ∘ inverseCoordinates (2 * h)) ∘ timeShift from rfl,
    norm_iteratedFDeriv_timeShift]
  exact hb (timeShift p) (sub_pos.mpr hp) hq hX

/-- A coefficient smooth on an open set `U` agrees near a compact `K ⊆ U` with a globally smooth
function. -/
private theorem exists_local_coefficient_extension {U K : Set Inner} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {f : Inner → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ F : Inner → ℝ, ContDiff ℝ ∞ F ∧ ∀ w ∈ K, f =ᶠ[𝓝 w] F := by
  obtain ⟨χ⟩ := ParametricModulation.exists_compactCutoff K U hK hU hKU
  let F : Inner → ℝ := fun w ↦ χ.value w * f w
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro w
    by_cases hw : w ∈ U
    · exact χ.smooth.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hw))
    · have he : F =ᶠ[𝓝 w] (fun _ ↦ 0) := by
        filter_upwards [χ.zero_near w hw] with v hv
        simp [F, hv]
      exact contDiffAt_const.congr_of_eventuallyEq he
  refine ⟨F, hF, fun w hw ↦ ?_⟩
  filter_upwards [χ.open_neighborhood.mem_nhds (χ.contains hw)] with v hv
  simp [F, χ.one_on v hv]

end Monomials

section CartesianMonomials

open ProblemStatement

/-- The similarity pullback of `f` with weight `b`, as a space-time field. -/
noncomputable def cartesianMonomial (h b : ℝ) (f : Inner → ℝ) (z : SpaceTime) : ℝ :=
  SimilarityProfile.pullback h b f (AxisymmetricFields.profilePoint z.1 z.2)

/-- The Cartesian monomial is smooth wherever its profile is smooth at the chart point. -/
theorem cartesianMonomial_smoothAt {h b : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {f : Inner → ℝ} {z : SpaceTime} (ht : z.1 < 1)
    (hf : ContDiffAt ℝ ∞ f (cartesianChart h z).2) :
    ContDiffAt ℝ ∞ (cartesianMonomial h b f) z :=
  (SimilarityProfile.pullback_smoothAt hh hh1 ht hf).comp z
    AxisymmetricFields.contDiff_profilePoint.contDiffAt

/-- Finitely many constants `A 0, ..., A M` have a common positive upper bound. -/
theorem exists_pos_forall_le (A : ℕ → ℝ) (M : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ m ≤ M, A m ≤ C := by
  obtain ⟨C, hC⟩ := ((Finset.range (M + 1)).image A).exists_le
  exact ⟨max C 1, lt_max_of_lt_right one_pos, fun m hm ↦
    (hC _ (Finset.mem_image_of_mem A (Finset.mem_range.2 (by omega)))).trans (le_max_left _ _)⟩

/-- On a radial band with `q ≤ 1`, the jets of the pullback up to order `M` are `O(q ^ (b - M))`. -/
private theorem physical_monomial_finite_bound {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {f : Inner → ℝ} (hf : ContDiff ℝ ∞ f) (b lo hi : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Chart, p.1 < 1 → (physicalChart h p).1 ≤ 1 →
      (physicalChart h p).2.1 ∈ Icc lo hi → ∀ m ≤ M,
      ‖iteratedFDeriv ℝ m (SimilarityProfile.pullback h b f) p‖ ≤
        C * (physicalChart h p).1 ^ (b - M) := by
  choose A _ hAb using fun m ↦ physical_monomial_bound hh hh1 hf b lo hi 1 m
  obtain ⟨C, hC, hAC⟩ := exists_pos_forall_le A M
  refine ⟨C, hC, fun p hp hq hX m hm ↦ ?_⟩
  have hqm := Real.rpow_le_rpow_of_exponent_ge (physicalChart_positive hh hh1 hp) hq
    (show b - (M : ℝ) ≤ b - m by exact sub_le_sub_left (by exact_mod_cast hm) b)
  exact (hAb m p hp hq hX).trans (mul_le_mul (hAC m hm) hqm
    (Real.rpow_nonneg (physicalChart_positive hh hh1 hp).le _) hC.le)

/-- Jets of a chart field read at the profile point are bounded on a compact set of space-time
by `m! * A * D ^ m`, where `A` bounds the chart jets up to order `m`. -/
theorem profilePoint_jet_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set SpaceTime} (hK : IsCompact K) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ F : Chart → V, (∀ p : Chart, p.1 < 1 → ContDiffAt ℝ ∞ F p) →
      ∀ z ∈ K, z.1 < 1 → ∀ A : ℝ,
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i F (AxisymmetricFields.profilePoint z.1 z.2)‖ ≤ A) →
      ‖iteratedFDeriv ℝ m (fun y : SpaceTime ↦ F (AxisymmetricFields.profilePoint y.1 y.2)) z‖ ≤
        m.factorial * A * D ^ m := by
  let G : SpaceTime → Chart := fun z ↦ AxisymmetricFields.profilePoint z.1 z.2
  have hG : ContDiff ℝ ∞ G := AxisymmetricFields.contDiff_profilePoint
  obtain ⟨D, hD, hDb⟩ := compact_map_finite_bound hG hK m
  refine ⟨D, zero_lt_one.trans_le hD, fun F hF z hz ht A hA ↦ ?_⟩
  have hU : IsOpen {p : Chart | p.1 < 1} := isOpen_lt continuous_fst continuous_const
  have hS : IsOpen {p : SpaceTime | p.1 < 1} := isOpen_lt continuous_fst continuous_const
  have hF' : ContDiffOn ℝ ∞ F {p | p.1 < 1} := fun p hp ↦ (hF p hp).contDiffWithinAt
  have hc :=
      norm_iteratedFDerivWithin_comp_le hF' hG.contDiffOn
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl m) hU.uniqueDiffOn
    hS.uniqueDiffOn (show MapsTo G {p | p.1 < 1} {p | p.1 < 1} from fun _ hp ↦ hp) ht
    (C := A) (D := D)
    (fun i hi ↦ by
      rw [iteratedFDerivWithin_of_isOpen i hU ht]
      exact hA i hi)
    (fun i hi him ↦ by
      rw [iteratedFDerivWithin_of_isOpen i hS ht]
      exact hDb z hz i hi him)
  rwa [iteratedFDerivWithin_of_isOpen m hS ht] at hc

/-- On a fixed compact Cartesian set, polynomial reconstruction from squared
radius adds a constant but no further loss of powers. -/
theorem cartesian_monomial_bound {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {f : Inner → ℝ} (hf : ContDiff ℝ ∞ f) (b lo hi : ℝ)
    {K : Set SpaceTime} (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, z.1 < 1 → (cartesianChart h z).1 ≤ 1 →
      (cartesianChart h z).2.1 ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ m (cartesianMonomial h b f) z‖ ≤
        C * (cartesianChart h z).1 ^ (b - m) := by
  obtain ⟨A, hA, hAb⟩ := physical_monomial_finite_bound hh hh1 hf b lo hi m
  obtain ⟨D, hD, hDb⟩ := profilePoint_jet_bound (V := ℝ) hK m
  refine ⟨(m.factorial : ℝ) * A * D ^ m, by positivity, fun z hz ht hq hX ↦ ?_⟩
  exact (hDb _ (fun p hp ↦ SimilarityProfile.pullback_smoothAt hh hh1 hp hf.contDiffAt) z hz ht
    (A * (cartesianChart h z).1 ^ (b - m)) (fun i hi ↦ hAb _ ht hq hX i hi)).trans_eq (by ring)

/-- On a compact set with chart points in `K`, the `m`-th jet of a Cartesian monomial is
`O(q ^ (b - m))`. -/
theorem cartesian_monomial_bound_on {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {U K : Set Inner} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : Inner → ℝ} (hf : ContDiffOn ℝ ∞ f U) (b lo hi : ℝ)
    {B : Set SpaceTime} (hB : IsCompact B) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ B, z.1 < 1 → (cartesianChart h z).1 ≤ 1 →
      (cartesianChart h z).2.1 ∈ Icc lo hi → (cartesianChart h z).2 ∈ K →
      ‖iteratedFDeriv ℝ m (cartesianMonomial h b f) z‖ ≤
        C * (cartesianChart h z).1 ^ (b - m) := by
  obtain ⟨F, hF, hFe⟩ := exists_local_coefficient_extension hU hK hKU hf
  obtain ⟨C, hC, hb⟩ := cartesian_monomial_bound hh hh1 hF b lo hi hB m
  refine ⟨C, hC, fun z hz ht hq hX hw ↦ ?_⟩
  have he : cartesianMonomial h b f =ᶠ[𝓝 z] cartesianMonomial h b F := by
    have hg := (physicalChart_smoothAt hh hh1 ht).snd.comp z
      AxisymmetricFields.contDiff_profilePoint.contDiffAt
    filter_upwards [(hFe _ hw).comp_tendsto hg.continuousAt] with y hy
    exact congrArg (fun v ↦ (cartesianChart h y).1 ^ b * v) hy
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he m).self_of_nhds]
  exact hb z hz ht hq hX

/-- The jet of a finite sum is bounded by the sum of the jets. -/
private theorem norm_jet_sum_le {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} (s : Finset ι)
    (f : ι → D → V) {x : D} (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y ↦ ∑ i ∈ s, f i y) x‖ ≤
      ∑ i ∈ s, ‖iteratedFDeriv ℝ m (f i) x‖ := by
  have hs : ∀ i ∈ s, ContDiffWithinAt ℝ m (f i) univ x :=
    fun i hi ↦ ((hf i hi).of_le (by simp)).contDiffWithinAt
  have he := iteratedFDerivWithin_fun_sum_apply uniqueDiffOn_univ (mem_univ x) hs
  simp only [iteratedFDerivWithin_univ] at he
  rw [he]
  exact norm_sum_le _ _

/-- A finite family of local coefficient functions yields the
expected power bound for every Cartesian jet of its sum. -/
theorem cartesian_finite_monomials_bound {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {U K : Set Inner} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ι : Type*} [Fintype ι] (f : ι → Inner → ℝ) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (b : ι → ℝ) (bmin lo hi : ℝ) (hmin : ∀ i, bmin ≤ b i)
    {B : Set SpaceTime} (hB : IsCompact B) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ B, z.1 < 1 → (cartesianChart h z).1 ≤ 1 →
      (cartesianChart h z).2.1 ∈ Icc lo hi → (cartesianChart h z).2 ∈ K →
      ‖iteratedFDeriv ℝ m (fun y ↦ ∑ i, cartesianMonomial h (b i) (f i) y) z‖ ≤
        C * (cartesianChart h z).1 ^ (bmin - m) := by
  classical
  choose A hA hAb using fun i ↦ cartesian_monomial_bound_on hh hh1 hU hK hKU
    (hf i) (b i) lo hi hB m
  refine ⟨1 + ∑ i, A i, add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun i _ ↦ (hA i).le)), ?_⟩
  intro z hz ht hq hX hw
  have hqp : 0 < (cartesianChart h z).1 := physicalChart_positive hh hh1 ht
  calc
    _ ≤ ∑ i, ‖iteratedFDeriv ℝ m (cartesianMonomial h (b i) (f i)) z‖ :=
      norm_jet_sum_le Finset.univ _ (fun i _ ↦ cartesianMonomial_smoothAt hh hh1 ht
        ((hf i).contDiffAt (hU.mem_nhds (hKU hw)))) m
    _ ≤ ∑ i, A i * (cartesianChart h z).1 ^ (bmin - m) := by
      apply Finset.sum_le_sum
      intro i _
      exact (hAb i z hz ht hq hX hw).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hqp hq (sub_le_sub_right (hmin i) _)) (hA i).le)
    _ = (∑ i, A i) * (cartesianChart h z).1 ^ (bmin - m) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hqp.le _)

end CartesianMonomials

section FixedPrefixRates

open ProblemStatement DiagonalResidual

/-- A physical approach to `q = 0`. The filter carries only geometric information: bounded
physical coordinates, a fixed inner radial window, and scale tending to zero. -/
structure PhysicalApproach (l : Filter SpaceTime) (h lo hi : ℝ) where
  /-- A compact set of space-time that eventually contains the filter. -/
  carrier : Set SpaceTime
  /-- The carrier is compact. -/
  compact : IsCompact carrier
  /-- The filter eventually lies in the carrier. -/
  in_carrier : ∀ᶠ z in l, z ∈ carrier
  /-- The filter eventually lies before time `1`. -/
  past : ∀ᶠ z in l, z.1 < 1
  /-- The radial chart coordinate eventually lies in `[lo, hi]`. -/
  radial : ∀ᶠ z in l, (cartesianChart h z).2.1 ∈ Icc lo hi
  /-- The chart scale `q` tends to zero along the filter. -/
  scale : Tendsto (fun z ↦ (cartesianChart h z).1) l (𝓝 0)

/-- Along a physical approach the chart scale eventually drops below any `δ > 0`. -/
theorem PhysicalApproach.small {l : Filter SpaceTime} {h lo hi : ℝ}
    (A : PhysicalApproach l h lo hi) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in l, (cartesianChart h z).1 < δ :=
  A.scale.eventually (gt_mem_nhds hδ)

/-- Along a physical approach the chart scale eventually lies in `(0, 1]`. -/
theorem PhysicalApproach.positive_small {l : Filter SpaceTime} {h lo hi : ℝ}
    (A : PhysicalApproach l h lo hi) (hh : 0 < h) (hh1 : h < 1 / 2) :
    ∀ᶠ z in l, 0 < (cartesianChart h z).1 ∧ (cartesianChart h z).1 ≤ 1 := by
  filter_upwards [A.past, A.small zero_lt_one] with z ht hq
  exact ⟨physicalChart_positive hh hh1 ht, hq.le⟩

/-- Near `q = 0` on a compact set, jets up to order `J + 3` of the tail beyond a fixed
prefix are bounded. -/
private theorem cartesian_fixed_prefix_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : ℕ → ℕ} {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (lo hi b : ℝ)
    (ha : AdmissibleScales h f (innerBox lo hi) a)
    {K : Set SpaceTime} (hK : IsCompact K) (J m : ℕ) (hm : m ≤ J + 3) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ z ∈ K, z.1 < 1 →
      (cartesianChart h z).1 < δ → (cartesianChart h z).2.1 ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ m
        (fun y ↦ cartesianProfile a h b f y - cartesianUncutPrefix h b f J y) z‖ ≤
          C * (cartesianChart h z).1 ^ (h * (J + 1) + b - 2 * m) := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := powered_fixed_prefix_bound hh hh1 hf lo hi b ha J m hm
  obtain ⟨D, hD, hDb⟩ := profilePoint_jet_bound (V := V) hK m
  refine ⟨δ, (m.factorial : ℝ) * C * D ^ m, hδ, by positivity, fun z hz ht hq hX ↦ ?_⟩
  exact (hDb (fun p ↦ physicalProfile a h b f p - physicalUncutPrefix h b f J p)
    (fun p hp ↦ (physicalProfile_smoothAt ha.strictMono hh hh1 hf b hp).sub
      (physicalUncutPrefix_smoothAt hh hh1 hf b J hp)) z hz ht
    (C * (cartesianChart h z).1 ^ (h * (J + 1) + b - 2 * m))
    (fun i hi ↦ hb i hi _ ht hq hX)).trans_eq (by ring)

/-- The Cartesian profile minus its uncut prefix has a finite jet rate along a physical approach. -/
theorem cartesian_prefix_finiteJetRate
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter SpaceTime} {a : ℕ → ℕ} {h lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi)
    {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (b : ℝ)
    (ha : AdmissibleScales h f (innerBox lo hi) a)
    (J M : ℕ) (hM : M ≤ J + 3) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ cartesianProfile a h b f z - cartesianUncutPrefix h b f J z)
      M (h * (J + 1) + b - 2 * M) := by
  apply finiteJetRate_of_jetRate ((A.positive_small hh hh1).mono (fun _ hx ↦ hx.1))
  intro m hm
  obtain ⟨δ, C, hδ, hC, hb⟩ := cartesian_fixed_prefix_bound hh hh1 hf lo hi b ha A.compact
    J m (hm.trans hM)
  have hr : JetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ cartesianProfile a h b f z - cartesianUncutPrefix h b f J z)
      m (h * (J + 1) + b - 2 * m) := by
    refine ⟨C, hC.le, ?_⟩
    filter_upwards [A.in_carrier, A.past, A.radial, A.small hδ] with z hz ht hX hq
    exact hb z hz ht hq hX
  apply hr.weaken (A.positive_small hh hh1)
  have hmR : (m : ℝ) ≤ M := by exact_mod_cast hm
  linarith

end FixedPrefixRates

section RateAlgebra

open DiagonalResidual

variable {D E F G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A finite jet rate gives the jet rate at each order up to `M`. -/
theorem finiteRate_at {l : Filter D} {q : D → ℝ} {f : D → E} {M m : ℕ} {r : ℝ}
    (hf : FiniteJetRate l q f M r) (hm : m ≤ M) : JetRate l q f m r := by
  obtain ⟨C, hC, hb⟩ := hf
  exact ⟨C, hC, hb.mono (fun _ hx ↦ hx m hm)⟩

/-- A finite jet rate weakens to any smaller exponent when `q ≤ 1`. -/
theorem finiteRate_weaken {l : Filter D} {q : D → ℝ} {f : D → E} {M : ℕ} {r s : ℝ}
    (hf : FiniteJetRate l q f M r) (hq : ∀ᶠ x in l, 0 < q x ∧ q x ≤ 1) (hsr : s ≤ r) :
    FiniteJetRate l q f M s := by
  apply finiteJetRate_of_jetRate (hq.mono (fun _ hx ↦ hx.1))
  intro m hm
  exact (finiteRate_at hf hm).weaken hq hsr

/-- A finite jet rate passes to a function agreeing on an open set eventually containing
the filter. -/
theorem finiteRate_congr_on {l : Filter D} {q : D → ℝ} {f g : D → E} {M : ℕ} {r : ℝ}
    {U : Set D} (hf : FiniteJetRate l q f M r) (hU : IsOpen U)
    (hlU : ∀ᶠ x in l, x ∈ U) (hfg : EqOn f g U) : FiniteJetRate l q g M r := by
  obtain ⟨C, hC, hb⟩ := hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [hlU, hb] with x hx hbx
  intro m hm
  rw [← ResidualStability.iteratedFDeriv_eqOn hU hfg m hx]
  exact hbx m hm

/-- A continuous linear map keeps the finite jet rate. -/
theorem finiteRate_linear {l : Filter D} {q : D → ℝ} {f : D → E} {M : ℕ} {r : ℝ}
    {U : Set D} (hf : FiniteJetRate l q f M r) (hU : IsOpen U)
    (hlU : ∀ᶠ x in l, x ∈ U) (hs : ContDiffOn ℝ ∞ f U) (L : E →L[ℝ] F) :
    FiniteJetRate l q (fun x ↦ L (f x)) M r := by
  obtain ⟨C, hC, hb⟩ := hf
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  filter_upwards [hlU, hb] with x hx hbx
  intro m hm
  exact (ResidualStability.norm_jet_linear_map L hU hs hx m).trans
    ((mul_le_mul_of_nonneg_left (hbx m hm) (norm_nonneg L)).trans_eq (by ring))

/-- A sum keeps a common finite jet rate. -/
theorem finiteRate_add {l : Filter D} {q : D → ℝ} {f g : D → E} {M : ℕ} {r : ℝ}
    {U : Set D} (hf : FiniteJetRate l q f M r) (hg : FiniteJetRate l q g M r)
    (hU : IsOpen U) (hlU : ∀ᶠ x in l, x ∈ U)
    (hsf : ContDiffOn ℝ ∞ f U) (hsg : ContDiffOn ℝ ∞ g U) :
    FiniteJetRate l q (fun x ↦ f x + g x) M r := by
  obtain ⟨A, hA, ha⟩ := hf
  obtain ⟨B, hB, hb⟩ := hg
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  filter_upwards [hlU, ha, hb] with x hx hax hbx
  intro m hm
  exact (ResidualStability.norm_jet_add_le hU hsf hsg hx m).trans
    ((add_le_add (hax m hm) (hbx m hm)).trans_eq (by ring))

/-- A continuous bilinear map adds the finite jet rates. -/
theorem finiteRate_bilinear {l : Filter D} {q : D → ℝ} {f : D → E} {g : D → F}
    {M : ℕ} {r s : ℝ} {U : Set D}
    (hf : FiniteJetRate l q f M r) (hg : FiniteJetRate l q g M s)
    (hU : IsOpen U) (hlU : ∀ᶠ x in l, x ∈ U) (hq : ∀ᶠ x in l, 0 < q x)
    (hsf : ContDiffOn ℝ ∞ f U) (hsg : ContDiffOn ℝ ∞ g U)
    (L : E →L[ℝ] F →L[ℝ] G) :
    FiniteJetRate l q (fun x ↦ L (f x) (g x)) M (r + s) := by
  obtain ⟨A, hA, ha⟩ := hf
  obtain ⟨B, hB, hb⟩ := hg
  refine ⟨‖L‖ * (2 : ℝ) ^ M * A * B, by positivity, ?_⟩
  filter_upwards [hlU, hq, ha, hb] with x hx hqx hax hbx
  intro m hm
  calc
    _ ≤ ‖L‖ * (2 : ℝ) ^ M * (A * q x ^ r) * (B * q x ^ s) :=
      L.norm_iteratedFDeriv_le_of_bilinear_of_bounds (hsf.contDiffAt (hU.mem_nhds hx))
        (hsg.contDiffAt (hU.mem_nhds hx)) (Core.natCast_le_infty m) hm hax hbx
    _ = (‖L‖ * (2 : ℝ) ^ M * A * B) * q x ^ (r + s) := by
      rw [Real.rpow_add hqx]
      ring

/-- The derivative has a finite jet rate one order lower. -/
private theorem finiteRate_fderiv {l : Filter D} {q : D → ℝ} {f : D → E} {M : ℕ} {r : ℝ}
    (hf : FiniteJetRate l q f (M + 1) r) :
    FiniteJetRate l q (fderiv ℝ f) M r := by
  obtain ⟨C, hC, hb⟩ := hf
  refine ⟨C, hC, hb.mono ?_⟩
  intro x hx m hm
  rw [norm_iteratedFDeriv_fderiv]
  exact hx (m + 1) (Nat.add_le_add_right hm 1)

/-- A smooth function on a compact set has finite jet rate `0`. -/
theorem finiteRate_compact {l : Filter D} {q : D → ℝ} {f : D → E}
    {K : Set D} (hf : ContDiff ℝ ∞ f) (hK : IsCompact K)
    (hlK : ∀ᶠ x in l, x ∈ K) (M : ℕ) : FiniteJetRate l q f M 0 := by
  classical
  have hb0 (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ m f x‖ ≤ C :=
    (JetBounds.compact_jet_bound isOpen_univ hf.contDiffOn hK (subset_univ K) m).imp
      fun _ hC ↦ ⟨hC.1, hC.2 m le_rfl⟩
  choose A hA hAb using hb0
  let C := ∑ i ∈ Finset.range (M + 1), A i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ ↦ zero_le_one.trans (hA i))
  refine ⟨C, hC, hlK.mono ?_⟩
  intro x hx m hm
  simp only [Real.rpow_zero, mul_one]
  exact (hAb m x hx).trans (Finset.single_le_sum
    (fun i (_ : i ∈ Finset.range (M + 1)) ↦ zero_le_one.trans (hA i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

end RateAlgebra

section PotentialRates

open ProblemStatement DiagonalResidual

/-- Space-time before time `1`. -/
noncomputable def past : Set SpaceTime := Iio 1 ×ˢ univ
/-- Chart points before time `1`. -/
noncomputable def profilePast : Set Chart := Iio 1 ×ˢ univ

/-- The past is open. -/
theorem past_isOpen : IsOpen past := isOpen_Iio.prod isOpen_univ
/-- The chart past is open. -/
theorem profilePast_isOpen : IsOpen profilePast := isOpen_Iio.prod isOpen_univ

/-- The vector potential `(-y H / 2, x H / 2, K)` built from two scalars. -/
noncomputable def potentialFromScalars (H K : SpaceTime → ℝ) (z : SpaceTime) : ℝ^3 :=
  (-(1 / 2 : ℝ) * z.2 1 * H z) • coordinateVector 0 +
    ((1 / 2 : ℝ) * z.2 0 * H z) • coordinateVector 1 + K z • coordinateVector 2

/-- The injection of a scalar along the `i`-th coordinate axis. -/
noncomputable def basisInjection (i : Fin 3) : ℝ →L[ℝ] ℝ^3 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (coordinateVector i)

/-- The potential of smooth scalars is smooth. -/
theorem potentialFromScalars_smooth {H K : SpaceTime → ℝ} {U : Set SpaceTime}
    (hH : ContDiffOn ℝ ∞ H U) (hK : ContDiffOn ℝ ∞ K U) :
    ContDiffOn ℝ ∞ (potentialFromScalars H K) U := by
  have h0 : ContDiff ℝ ∞ (fun z : SpaceTime ↦ (-(1 / 2 : ℝ)) * z.2 1) :=
    contDiff_const.mul ((AxisymmetricFields.projection 1).contDiff.comp contDiff_snd)
  have h1 : ContDiff ℝ ∞ (fun z : SpaceTime ↦ (1 / 2 : ℝ) * z.2 0) :=
    contDiff_const.mul ((AxisymmetricFields.projection 0).contDiff.comp contDiff_snd)
  exact (((h0.contDiffOn.mul hH).smul contDiffOn_const).add
    ((h1.contDiffOn.mul hH).smul contDiffOn_const)).add (hK.smul contDiffOn_const)

/-- The potential is additive in its scalars. -/
private theorem potentialFromScalars_sub (H K H' K' : SpaceTime → ℝ) :
    (fun z ↦ potentialFromScalars H K z - potentialFromScalars H' K' z) =
      potentialFromScalars (fun z ↦ H z - H' z) (fun z ↦ K z - K' z) := by
  funext z
  simp only [potentialFromScalars, mul_sub, sub_smul]
  abel

/-- The axisymmetric potential is the potential of the lifted scalars. -/
theorem potential_eq_scalars (H K : Chart → ℝ) :
    AxisymmetricFields.potential H K =
      potentialFromScalars (fun z ↦ H (AxisymmetricFields.profilePoint z.1 z.2))
        (fun z ↦ K (AxisymmetricFields.profilePoint z.1 z.2)) := by
  funext z
  simp only [AxisymmetricFields.potential, potentialFromScalars, mul_assoc]

/-- The potential inherits a common finite rate of its scalars on a compact set. -/
theorem potentialFromScalars_rate {l : Filter SpaceTime} {q : SpaceTime → ℝ}
    {H K : SpaceTime → ℝ} {U B : Set SpaceTime} {M : ℕ} {r : ℝ}
    (hU : IsOpen U) (hlU : ∀ᶠ z in l, z ∈ U) (hq : ∀ᶠ z in l, 0 < q z)
    (hB : IsCompact B) (hlB : ∀ᶠ z in l, z ∈ B)
    (hH : ContDiffOn ℝ ∞ H U) (hK : ContDiffOn ℝ ∞ K U)
    (hrH : FiniteJetRate l q H M r) (hrK : FiniteJetRate l q K M r) :
    FiniteJetRate l q (potentialFromScalars H K) M r := by
  let c0 : SpaceTime → ℝ := fun z ↦ (-(1 / 2 : ℝ)) * z.2 1
  let c1 : SpaceTime → ℝ := fun z ↦ (1 / 2 : ℝ) * z.2 0
  have hc0 : ContDiff ℝ ∞ c0 :=
    contDiff_const.mul ((AxisymmetricFields.projection 1).contDiff.comp contDiff_snd)
  have hc1 : ContDiff ℝ ∞ c1 :=
    contDiff_const.mul ((AxisymmetricFields.projection 0).contDiff.comp contDiff_snd)
  have hr0 := finiteRate_bilinear (finiteRate_compact (q := q) hc0 hB hlB M) hrH
    hU hlU hq hc0.contDiffOn hH (ContinuousLinearMap.mul ℝ ℝ)
  have hr1 := finiteRate_bilinear (finiteRate_compact (q := q) hc1 hB hlB M) hrH
    hU hlU hq hc1.contDiffOn hH (ContinuousLinearMap.mul ℝ ℝ)
  simp only [zero_add] at hr0 hr1
  have ha := finiteRate_linear hr0 hU hlU (hc0.contDiffOn.mul hH) (basisInjection 0)
  have hb := finiteRate_linear hr1 hU hlU (hc1.contDiffOn.mul hH) (basisInjection 1)
  have hc := finiteRate_linear hrK hU hlU hK (basisInjection 2)
  exact finiteRate_add (finiteRate_add ha hb hU hlU
    ((hc0.contDiffOn.mul hH).smul contDiffOn_const)
    ((hc1.contDiffOn.mul hH).smul contDiffOn_const)) hc hU hlU
    (((hc0.contDiffOn.mul hH).smul contDiffOn_const).add
      ((hc1.contDiffOn.mul hH).smul contDiffOn_const)) (hK.smul contDiffOn_const)

/-- The stream coefficient of the uncut prefix of length `J`. -/
noncomputable def prefixStream (J : ℕ) (h C : ℝ) (d : Coefficients) : Chart → ℝ :=
  physicalUncutPrefix h (-CoordinateAlgebra.A h) (bundleComponent C d 0) J

/-- The swirl coefficient of the uncut prefix of length `J`. -/
noncomputable def prefixSwirl (J : ℕ) (h C : ℝ) (d : Coefficients) : Chart → ℝ :=
  physicalUncutPrefix h (1 / 2 - CoordinateAlgebra.A h) (bundleComponent C d 1) J

/-- The vector potential of the uncut prefix. -/
noncomputable def prefixPotential (J : ℕ) (h C : ℝ) (d : Coefficients) : VelocityField :=
  AxisymmetricFields.potential (prefixStream J h C d) (prefixSwirl J h C d)

/-- The vector potential of the summed base. -/
noncomputable def summedPotential (a : ℕ → ℕ) (h C : ℝ) (d : Coefficients) : VelocityField :=
  AxisymmetricFields.potential (streamFactor a h C d) (swirlPotential a h C d)

/-- The velocity of the uncut prefix, the curl of its potential. -/
noncomputable def prefixVelocity (J : ℕ) (h C : ℝ) (d : Coefficients) : VelocityField :=
  SpatialCurl.spatialCurl (prefixPotential J h C d)

/-- The pressure of the uncut prefix. -/
noncomputable def prefixPressure (J : ℕ) (h C : ℝ) (d : Coefficients) : PressureField :=
  cartesianUncutPrefix h (-2 * CoordinateAlgebra.A h) (bundleComponent C d 2) J

/-- The Cartesian profile of smooth coefficients is smooth before time `1`. -/
theorem cartesianProfile_smooth {a : ℕ → ℕ} (ha : StrictMono a) {h b : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {f : ℕ → Inner → ℝ}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) : ContDiffOn ℝ ∞ (cartesianProfile a h b f) past := by
  intro z hz
  exact ((physicalProfile_smoothAt ha hh hh1 hf b
    (p := AxisymmetricFields.profilePoint z.1 z.2) hz.1).comp z
    AxisymmetricFields.contDiff_profilePoint.contDiffAt).contDiffWithinAt

/-- The uncut Cartesian prefix of smooth coefficients is smooth before time `1`. -/
theorem cartesianUncutPrefix_smooth {h b : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {f : ℕ → Inner → ℝ}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (J : ℕ) :
    ContDiffOn ℝ ∞ (cartesianUncutPrefix h b f J) past := by
  intro z hz
  exact ((physicalUncutPrefix_smoothAt hh hh1 hf b J
    (p := AxisymmetricFields.profilePoint z.1 z.2) hz.1).comp z
    AxisymmetricFields.contDiff_profilePoint.contDiffAt).contDiffWithinAt

/-- The summed potential is smooth before time `1`. -/
private theorem summedPotential_smooth {a : ℕ → ℕ} (ha : StrictMono a) {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d : Coefficients} (hd : SmoothCoefficients d) (C : ℝ) :
    ContDiffOn ℝ ∞ (summedPotential a h C d) past := by
  rw [summedPotential, potential_eq_scalars]
  exact potentialFromScalars_smooth
    (cartesianProfile_smooth (b := -CoordinateAlgebra.A h) ha hh hh1
        (bundleComponent_smooth hd C 0))
    (cartesianProfile_smooth (b := 1 / 2 - CoordinateAlgebra.A h) ha hh hh1
      (bundleComponent_smooth hd C 1))

/-- The prefix potential is smooth before time `1`. -/
private theorem prefixPotential_smooth {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {d : Coefficients} (hd : SmoothCoefficients d) (J : ℕ) (C : ℝ) :
    ContDiffOn ℝ ∞ (prefixPotential J h C d) past := by
  rw [prefixPotential, potential_eq_scalars]
  exact potentialFromScalars_smooth
    (cartesianUncutPrefix_smooth (b := -CoordinateAlgebra.A h) hh hh1
        (bundleComponent_smooth hd C 0) J)
    (cartesianUncutPrefix_smooth (b := 1 / 2 - CoordinateAlgebra.A h) hh hh1
      (bundleComponent_smooth hd C 1) J)

/-- Both potentials share the same derived cutoff schedule. Their difference
from a fixed prefix has a finite order increasing with the prefix. -/
private theorem potential_prefix_rate {l : Filter SpaceTime} {a : ℕ → ℕ} {h C lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi)
    {d : Coefficients} (hd : SmoothCoefficients d)
    (ha : AdmissibleScales h (coefficientBundle C d) (innerBox lo hi) a)
    (J M : ℕ) (hM : M ≤ J + 3) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ summedPotential a h C d z - prefixPotential J h C d z)
      M (h * (J + 1) - CoordinateAlgebra.A h - 2 * M) := by
  have hq := A.positive_small hh hh1
  have hp : ∀ᶠ z in l, z ∈ past := A.past.mono (fun z hz ↦ ⟨hz, mem_univ _⟩)
  have hH := cartesian_prefix_finiteJetRate hh hh1 A (bundleComponent_smooth hd C 0)
    (-CoordinateAlgebra.A h) (admissible_component hd ha 0) J M hM
  have hK := cartesian_prefix_finiteJetRate hh hh1 A (bundleComponent_smooth hd C 1)
    (1 / 2 - CoordinateAlgebra.A h) (admissible_component hd ha 1) J M hM
  have hHs := (cartesianProfile_smooth (b := -CoordinateAlgebra.A h) ha.strictMono hh hh1
    (bundleComponent_smooth hd C 0)).sub
    (cartesianUncutPrefix_smooth (b := -CoordinateAlgebra.A h) hh hh1
        (bundleComponent_smooth hd C 0) J)
  have hKs := (cartesianProfile_smooth (b := 1 / 2 - CoordinateAlgebra.A h) ha.strictMono hh hh1
    (bundleComponent_smooth hd C 1)).sub
    (cartesianUncutPrefix_smooth (b := 1 / 2 - CoordinateAlgebra.A h) hh hh1
      (bundleComponent_smooth hd C 1) J)
  have hr := potentialFromScalars_rate past_isOpen hp (hq.mono (fun _ hz ↦ hz.1))
    A.compact A.in_carrier hHs hKs hH
    (finiteRate_weaken hK hq (show h * (J + 1) + -CoordinateAlgebra.A h - 2 * M ≤
      h * (J + 1) + (1 / 2 - CoordinateAlgebra.A h) - 2 * M by linarith))
  have he : (fun z ↦ summedPotential a h C d z - prefixPotential J h C d z) =
      potentialFromScalars
        (fun z ↦ cartesianProfile a h (-CoordinateAlgebra.A h) (bundleComponent C d 0) z -
          cartesianUncutPrefix h (-CoordinateAlgebra.A h) (bundleComponent C d 0) J z)
        (fun z ↦ cartesianProfile a h (1 / 2 - CoordinateAlgebra.A h) (bundleComponent C d 1) z -
          cartesianUncutPrefix h (1 / 2 - CoordinateAlgebra.A h) (bundleComponent C d 1) J z) := by
    simp only [summedPotential, prefixPotential, potential_eq_scalars]
    exact potentialFromScalars_sub _ _ _ _
  rw [he]
  simpa only [sub_eq_add_neg] using hr

end PotentialRates

section CurlRates

open ProblemStatement DiagonalResidual ResidualStability

/-- The spatial curl in terms of the full space-time derivative. -/
private theorem spatialCurl_eq_full {F : VelocityField} {z : SpaceTime}
    (hF : DifferentiableAt ℝ F z) :
    SpatialCurl.spatialCurl F z =
      (Core.SpatialCurl.curlLinear.comp (spaceRestriction ℝ^3)) (fderiv ℝ F z) := by
  unfold SpatialCurl.spatialCurl Core.SpatialCurl.curl
  rw [space_fderiv_eq_full hF]
  rfl

/-- The spatial curl is additive. -/
theorem spatialCurl_sub {F G : VelocityField} {z : SpaceTime}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    SpatialCurl.spatialCurl (fun y ↦ F y - G y) z =
      SpatialCurl.spatialCurl F z - SpatialCurl.spatialCurl G z := by
  rw [spatialCurl_eq_full (hF.fun_sub hG), spatialCurl_eq_full hF, spatialCurl_eq_full hG,
    fderiv_fun_sub hF hG, map_sub]

/-- The spatial curl has a finite jet rate one order lower. -/
private theorem spatialCurl_finiteRate {l : Filter SpaceTime} {q : SpaceTime → ℝ}
    {F : VelocityField} {U : Set SpaceTime} {M : ℕ} {r : ℝ}
    (hU : IsOpen U) (hlU : ∀ᶠ z in l, z ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hr : FiniteJetRate l q F (M + 1) r) :
    FiniteJetRate l q (SpatialCurl.spatialCurl F) M r := by
  have hd := finiteRate_linear (finiteRate_fderiv hr) hU hlU
    (hF.fderiv_of_isOpen hU (by simp)) (Core.SpatialCurl.curlLinear.comp (spaceRestriction ℝ^3))
  apply finiteRate_congr_on hd hU hlU
  intro z hz
  exact (spatialCurl_eq_full ((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))).symm

/-- The prefix velocity is smooth before time `1`. -/
theorem prefixVelocity_smooth {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {d : Coefficients} (hd : SmoothCoefficients d) (J : ℕ) (C : ℝ) :
    ContDiffOn ℝ ∞ (prefixVelocity J h C d) past :=
  SpatialCurl.contDiffOn_spatialCurl (prefixPotential_smooth hh hh1 hd J C) (by simp)

/-- The base velocity minus its prefix has finite rate `h (J + 1) - A - 2 (M + 1)`. -/
theorem velocity_prefix_rate {l : Filter SpaceTime} {a : ℕ → ℕ} {h C lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi)
    {d : Coefficients} (hd : SmoothCoefficients d)
    (ha : AdmissibleScales h (coefficientBundle C d) (innerBox lo hi) a)
    (J M : ℕ) (hM : M + 1 ≤ J + 3) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ baseVelocity a h C d z - prefixVelocity J h C d z)
      M (h * (J + 1) - CoordinateAlgebra.A h - 2 * (M + 1)) := by
  have hp : ∀ᶠ z in l, z ∈ past := A.past.mono (fun _ hz ↦ ⟨hz, mem_univ _⟩)
  have hs := summedPotential_smooth ha.strictMono hh hh1 hd C
  have hJ := prefixPotential_smooth hh hh1 hd J C
  have hr := spatialCurl_finiteRate past_isOpen hp (hs.sub hJ)
    (potential_prefix_rate hh hh1 A hd ha J (M + 1) hM)
  simp only [Nat.cast_add, Nat.cast_one] at hr
  apply finiteRate_congr_on hr past_isOpen hp
  intro z hz
  exact spatialCurl_sub ((hs.contDiffAt (past_isOpen.mem_nhds hz)).differentiableAt (by simp))
    ((hJ.contDiffAt (past_isOpen.mem_nhds hz)).differentiableAt (by simp))

/-- The base pressure minus its prefix has finite rate `h (J + 1) - 2A - 2M`. -/
theorem pressure_prefix_rate {l : Filter SpaceTime} {a : ℕ → ℕ} {h C lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi)
    {d : Coefficients} (hd : SmoothCoefficients d)
    (ha : AdmissibleScales h (coefficientBundle C d) (innerBox lo hi) a)
    (J M : ℕ) (hM : M ≤ J + 3) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ basePressure a h C d z - prefixPressure J h C d z)
      M (h * (J + 1) - 2 * CoordinateAlgebra.A h - 2 * M) := by
  simpa only [basePressure, prefixPressure, cartesianProfile, sub_eq_add_neg, neg_mul] using
    cartesian_prefix_finiteJetRate hh hh1 A (bundleComponent_smooth hd C 2)
      (-2 * CoordinateAlgebra.A h) (admissible_component hd ha 2) J M hM

end CurlRates

section PrefixGrowth

open ProblemStatement DiagonalResidual SlowExpansionResidual

/-- The uncut Cartesian prefix is a finite sum of Cartesian monomials. -/
private theorem cartesianUncutPrefix_eq_sum {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (b : ℝ) (f : ℕ → Inner → ℝ) (J : ℕ) {z : SpaceTime} (ht : z.1 < 1) :
    cartesianUncutPrefix h b f J z =
      ∑ i : Fin (J + 1), cartesianMonomial h (b + slowOrder h i) (f i) z := by
  unfold cartesianUncutPrefix
  rw [physicalUncutPrefix_eq_finiteProfile hh hh1 b f J ht]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

/-- The uncut Cartesian prefix has finite rate `b - M`. -/
private theorem cartesian_prefix_growth {l : Filter SpaceTime} {h lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi)
    {f : ℕ → Inner → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (b : ℝ) (J M : ℕ) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1) (cartesianUncutPrefix h b f J)
      M (b - M) := by
  have hq := A.positive_small hh hh1
  apply finiteJetRate_of_jetRate (hq.mono (fun _ hz ↦ hz.1))
  intro m hm
  obtain ⟨C, hC, hb⟩ := cartesian_finite_monomials_bound hh hh1 isOpen_univ
    (innerBox_isCompact lo hi) (subset_univ _) (fun i : Fin (J + 1) ↦ f i)
    (fun i ↦ (hf i).contDiffOn) (fun i ↦ b + slowOrder h i) b lo hi
    (fun i ↦ le_add_of_nonneg_right (by unfold slowOrder; positivity)) A.compact m
  have hr : JetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ ∑ i : Fin (J + 1), cartesianMonomial h (b + slowOrder h i) (f i) z)
      m (b - m) := by
    refine ⟨C, hC.le, ?_⟩
    filter_upwards [A.in_carrier, A.past, A.radial, hq] with z hz ht hX hqz
    exact hb z hz ht hqz.2 hX (physicalChart_inner_mem hh hh1 ht hX)
  have he := hr.congr_on past_isOpen
    (A.past.mono (fun _ ht ↦ ⟨ht, mem_univ _⟩))
    (fun z hz ↦ (cartesianUncutPrefix_eq_sum hh hh1 b f J hz.1).symm)
  exact he.weaken hq (sub_le_sub_left (by exact_mod_cast hm) b)

/-- The prefix potential has finite rate `-A - M`. -/
private theorem prefixPotential_growth {l : Filter SpaceTime} {h C lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi)
    {d : Coefficients} (hd : SmoothCoefficients d) (J M : ℕ) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1) (prefixPotential J h C d)
      M (-CoordinateAlgebra.A h - M) := by
  have hq := A.positive_small hh hh1
  have hp : ∀ᶠ z in l, z ∈ past := A.past.mono (fun _ ht ↦ ⟨ht, mem_univ _⟩)
  have hrH := cartesian_prefix_growth hh hh1 A (bundleComponent_smooth hd C 0)
    (-CoordinateAlgebra.A h) J M
  have hrK := cartesian_prefix_growth hh hh1 A (bundleComponent_smooth hd C 1)
    (1 / 2 - CoordinateAlgebra.A h) J M
  have hr := potentialFromScalars_rate past_isOpen hp (hq.mono (fun _ hz ↦ hz.1))
    A.compact A.in_carrier
    (cartesianUncutPrefix_smooth (b := -CoordinateAlgebra.A h) hh hh1
        (bundleComponent_smooth hd C 0) J)
    (cartesianUncutPrefix_smooth (b := 1 / 2 - CoordinateAlgebra.A h) hh hh1
      (bundleComponent_smooth hd C 1) J) hrH (finiteRate_weaken hrK hq (by linarith))
  simp only [prefixPotential, potential_eq_scalars] at hr ⊢
  exact hr

/-- The prefix velocity has finite rate `-A - (M + 1)`. -/
theorem prefixVelocity_growth {l : Filter SpaceTime} {h C lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi)
    {d : Coefficients} (hd : SmoothCoefficients d) (J M : ℕ) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1) (prefixVelocity J h C d)
      M (-CoordinateAlgebra.A h - (M + 1)) := by
  have hp : ∀ᶠ z in l, z ∈ past := A.past.mono (fun _ ht ↦ ⟨ht, mem_univ _⟩)
  have hr := prefixPotential_growth (C := C) hh hh1 A hd J (M + 1)
  simp only [Nat.cast_add, Nat.cast_one] at hr
  exact spatialCurl_finiteRate past_isOpen hp (prefixPotential_smooth hh hh1 hd J C) hr

end PrefixGrowth

end NavierStokes.BaseResidual
