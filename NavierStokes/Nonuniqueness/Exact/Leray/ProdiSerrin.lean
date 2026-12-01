/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import NavierStokes.Nonuniqueness.Exact.Leray.Conclusion
public import NavierStokes.Nonuniqueness.Exact.SelfSimilar.Perturbation
public import NavierStokes.Nonuniqueness.LerayHopfFamily
public import PDE.Analysis.MeasureTheory.Lp.Composition.DilationOrbit
public import PDE.Analysis.MeasureTheory.Lp.IntermediateExponent
public import PDE.Fluid.NavierStokes.Nonuniqueness.SpaceTimeIntegrability
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.AncientFamily

/-!
# The solutions miss the condition of Prodi and Serrin

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Theorem 1, p. 1, last sentence,
and (1.3), p. 2:

> The solutions are `L^s([0, 1]; L^q(ℝ³))`, for any `q ⩾ 2`, `3/q + 2/s > 1`, and smooth for
> positive times. They just miss the Prodi–Serrin condition that guarantees a unique solution,
> see (1.3).
>
> `u ∈ L^s_loc([0, T); L^q(ℝ³))`, `3 < q < ∞`, `2 < s < ∞`, `3/q + 2/s ⩽ 1`. (1.3)

## Motivation

The paper gives no argument for the last sentence. It follows from the uniqueness theorem of
Prodi and Serrin that the sentence cites: a solution with (1.3) would be the only one. That
theorem is not used here. Can the sentence be proved for the solutions that are constructed,
without it?

## The idea

Yes, by a direct computation. Near `t = 0` the solution is the self-similar field
`t^{-1/2} Ũ(x/√t)` up to two smaller terms, so
`‖u(t)‖_{L^q} = t^{-(1 - 3/q)/2} ‖W(log t)‖_{L^q}` with `W(τ) = Ũ + U_cut(τ) + U_cor(τ)`. For
`q > 3` the cutoff part and the correction tend to zero in `L^q` as `τ → -∞`: the first is a
heat flow of the remainder `w ∈ L^q`, rescaled, and the second tends to zero in `H³` (for a
fixed point it decays like `e^{ητ}`).
So `‖W(τ)‖_{L^q} ≥ ½ ‖Ũ‖_{L^q}` for `τ` below some `τ₀`, and
`‖u(t)‖_{L^q} ≥ ½ ‖Ũ‖_{L^q} t^{-(1 - 3/q)/2}` for small `t`. The power `t^{-(1 - 3/q) s/2}` is
integrable at zero exactly when `(1 - 3/q) s/2 < 1`, that is `3/q + 2/s > 1`. In the range
(1.3) the time integral is infinite, on every interval `(0, T')`.

The lower bound needs `Ũ ≠ 0`. That holds for every unstable profile, and more: `Ũ` is not
square integrable. If it were, the
near-field hypothesis would put the datum `|x|⁻¹ A` in `L²`, and a function that is homogeneous
of degree `-1` on `ℝ³` and square integrable is zero (Remark 2). Then the localized datum
would be zero, the energy equality from the datum would force every solution
`physicalVelocity D R s` of PDEAtlas's family at its threshold radius to vanish at `t = 1`, and
those with `s = 0` and `s = 1` would coincide there, which they do not.

## Main results

All for **all** unstable profiles `D` of PDEAtlas. The statements about the cutoff part are for
**all** localizations `L` of the far field of `D`, and those about the solution for all paths
`U_cor` in vector `H³` that tend to zero as `τ → -∞`. The fixed points of (2.30) are such paths.

* `exists_eLpNorm_cutoffField_le`, `memLp_profile` (`3 < q < ∞`): the cutoff part in `L^q`, and
  `Ũ ∈ L^q`.
* `eventually_le_eLpNorm_similarityVelocity`: `‖W(τ)‖_{L^q} ≥ ½ ‖Ũ‖_{L^q}` for `τ → -∞`.
* `not_memLp_profile`, `profile_ne_zero`, `not_memLp_selfSimilarVelocity`: `Ũ` is not square
  integrable, in particular not zero, and the self-similar field `t^{-1/2} Ũ(x/√t)` is not in
  `L²` at any time. This is Remark 2 for the solution.
* `eLpNorm_eLpNorm_velocitySlice_eq_top` (`q > 3`, `3/q + 2/r ≤ 1`, every `T' > 0`): the norm
  of `u` in `L^r((0, T'); L^q(ℝ³))` is infinite.
* `not_isProdiSerrin_of_tendsto` (every `T > 0`): `u` does not satisfy (1.3) on `[0, T)`, in
  the form `IsProdiSerrin` of level 8.

## Readings

* The paper gives no argument for this half of the sentence. The sentence cites the uniqueness
  theorem, from which it follows: that argument is `Exact.not_isProdiSerrin_of_lerayHopfFamily`,
  with the uniqueness theorem `Exact.prodiSerrinUniqueness`. Here (1.3) is shown to fail by
  computation, and the uniqueness theorem is not used.

## Relations

Uses the staged `eLpNorm_velocitySlice_physicalVelocity`, `exists_eLpNorm_correctionField_le`,
`memLp_remainder` and `profile_add_cutoffField` of `UnstableProfile.Localization`, and
PDEAtlas's `eLpNorm_iteratedFDeriv_gaussianFlow_le`. It is the converse side of
`physical_memLp_LsLq` (`3/q + 2/r > 1`). `not_isProdiSerrin_of_tendsto` restates it with the
predicate `IsProdiSerrin` of level 8. `Exact.not_isProdiSerrin_physicalVelocity` is the case of
PDEAtlas's family, and `IsLocalization.not_isProdiSerrin_velocity` the case of the fixed points
of every dichotomy and every localization.

## What stays open

Nothing for the last sentence of Theorem 1. For every sequence with level 8's `LerayHopfFamily` it
is `Exact.not_isProdiSerrin_of_lerayHopfFamily`, by the uniqueness theorem of Prodi and Serrin
(`Exact.prodiSerrinUniqueness`). For the sequence that level 8's proof constructs it is also
`Exact.exists_lerayHopfFamily_not_isProdiSerrin`, and for the fixed points of all unstable modes
with the cutoff of the paper it is `IsLocalization.not_isProdiSerrin_velocity`, by this computation.
For a correction that does not tend to zero in `H³` as `τ → -∞` the computation does not apply; if
its velocities form a sequence with `LerayHopfFamily`, the uniqueness theorem does.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology HeatEquation.WholeSpace IncompressibleFlow PDE.Common
open PDE.Analysis.Evolution SobolevSpace.GraphSpace
open scoped NNReal ENNReal Sobolev

open NavierStokes.Nonuniqueness.UnstableProfile

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable {D : Nonuniqueness.UnstableProfile}

section Cutoff

variable (L : D.Localization)

/-- **The cutoff part in `L^q`, `3 < q < ∞`**: `‖U_cut(τ)‖_{L^q} ≤ C e^{(τ/2)(1 - 3/q)}` for
all `τ`. In physical variables it is `-e^{tΔ} w`, bounded in `L^q` by a multiple of
`‖w‖_{L^q}`, and the scaling contributes the exponential. -/
theorem exists_eLpNorm_cutoffField_le {q : ℝ≥0∞} (hq3 : 3 < q) (hqtop : q ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ τ : ℝ, eLpNorm (L.cutoffField τ) q volume ≤
      ENNReal.ofReal (Real.exp (τ / 2 * (1 - 3 * q⁻¹.toReal))) * C := by
  have hq1 : (1 : ℝ≥0∞) ≤ q := le_of_lt (lt_of_le_of_lt (by norm_num) hq3)
  have hw : MemLp L.remainder q volume := L.memLp_remainder hq3 hqtop
  obtain ⟨C₀, hC₀, hbound⟩ := eLpNorm_iteratedFDeriv_gaussianFlow_le (n := 3) (E := ℝ^3) 0 hq1
    (le_refl q)
  refine ⟨C₀ * eLpNorm L.remainder q volume,
    ENNReal.mul_ne_top hC₀ hw.eLpNorm_ne_top, fun τ ↦ ?_⟩
  have hcd := contDiff_gaussianFlow (Real.exp_pos τ) hq1 hw
  have hheat : eLpNorm (gaussianFlow (Real.exp τ)
      L.remainder) q volume ≤
      C₀ * eLpNorm L.remainder q volume := by
    have h := hbound (Real.exp_pos τ) hw
    rw [eLpNorm_congr_norm_ae
      (hcd.continuous_iteratedFDeriv (m := 0) (by simp)).aestronglyMeasurable
      hcd.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ norm_iteratedFDeriv_zero)] at h
    simpa using h
  have hfun : L.cutoffField τ = -fun ξ ↦ Real.exp (τ / 2) • gaussianFlow (Real.exp τ)
      L.remainder (Real.exp (τ / 2) • ξ) := rfl
  rw [hfun, eLpNorm_neg, eLpNorm_dilate hcd.continuous.aestronglyMeasurable,
    finrank_euclideanSpace_fin, Nat.cast_ofNat]
  exact mul_le_mul_right hheat _

/-- The cutoff part lies in `L^q` for `3 < q < ∞`. -/
theorem memLp_cutoffField {q : ℝ≥0∞} (hq3 : 3 < q) (hqtop : q ≠ ⊤) (τ : ℝ) :
    MemLp (L.cutoffField τ) q volume := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_cutoffField_le L hq3 hqtop
  exact (h τ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC.lt_top)

end Cutoff

/-- **The profile lies in `L^q` for `3 < q < ∞`**: it decays like `|ξ|⁻¹`. -/
theorem memLp_profile (D : Nonuniqueness.UnstableProfile) {q : ℝ≥0∞} (hq3 : 3 < q)
    (hqtop : q ≠ ⊤) : MemLp D.U q volume := by
  have hq2 : (2 : ℝ≥0∞) ≤ q := le_of_lt (lt_of_le_of_lt (by norm_num) hq3)
  have hsum : MemLp (D.U + (D.explicitLocalization 1 one_pos).cutoffField 0) q volume := by
    rw [Localization.profile_add_cutoffField]
    exact (D.memLp_sub_gaussianFlow_farField.1.of_le_exponent_of_memLp_top
      D.memLp_sub_gaussianFlow_farField.2 two_ne_zero hq2).add
      (Localization.memLp_gaussianFlow_localizedDatum _ hq2 0)
  have h := hsum.sub (memLp_cutoffField (D.explicitLocalization 1 one_pos) hq3 hqtop 0)
  rwa [add_sub_cancel_right] at h

section Lower

variable (L : D.Localization) (Uc : ℝ → VectorH 3 3)

/-- **The profile dominates as `τ → -∞`**, for every localization and every path `U_cor` that
tends to zero in `H³` as `τ → -∞`: for `3 < q < ∞`,
`‖Ũ + U_cut(τ) + U_cor(τ)‖_{L^q} ≥ ½ ‖Ũ‖_{L^q}` for all `τ` below some `τ₀`. -/
theorem eventually_le_eLpNorm_similarityVelocity (hU0 : Tendsto (fun τ ↦ ‖Uc τ‖) atBot (𝓝 0))
    {q : ℝ≥0∞} (hq3 : 3 < q) (hqtop : q ≠ ⊤) :
    ∀ᶠ τ in atBot, eLpNorm D.U q volume / 2 ≤ eLpNorm (L.similarityVelocity Uc τ) q volume := by
  have hq1 : (1 : ℝ≥0∞) ≤ q := le_of_lt (lt_of_le_of_lt (by norm_num) hq3)
  have hq2 : (2 : ℝ≥0∞) ≤ q := le_of_lt (lt_of_le_of_lt (by norm_num) hq3)
  rcases eq_or_ne (eLpNorm D.U q volume) 0 with hm | hm
  · simp [hm]
  have hmtop : eLpNorm D.U q volume ≠ ⊤ := (memLp_profile D hq3 hqtop).eLpNorm_ne_top
  obtain ⟨C, hC, hcut⟩ := exists_eLpNorm_cutoffField_le L hq3 hqtop
  obtain ⟨K, -, hK⟩ := Localization.exists_eLpNorm_correctionField_le
  -- the two small terms tend to zero
  have hinv : q⁻¹.toReal < 1 / 3 := by
    have h3 : q⁻¹ < (3 : ℝ≥0∞)⁻¹ := ENNReal.inv_lt_inv.mpr hq3
    have h4 := (ENNReal.toReal_lt_toReal (ne_top_of_lt h3) (by simp)).mpr h3
    simpa using h4
  have hpos : 0 < 1 - 3 * q⁻¹.toReal := by linarith
  have h1 : Tendsto (fun τ : ℝ ↦ ENNReal.ofReal (Real.exp (τ / 2 * (1 - 3 * q⁻¹.toReal))) * C)
      atBot (𝓝 (ENNReal.ofReal 0 * C)) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp
      ((tendsto_id.atBot_div_const two_pos).atBot_mul_const hpos))) (Or.inr hC)
  have h2 : Tendsto (fun τ : ℝ ↦ ENNReal.ofReal (K * ‖Uc τ‖)) atBot
      (𝓝 (ENNReal.ofReal (K * 0))) :=
    ENNReal.tendsto_ofReal (hU0.const_mul K)
  have hlim : ENNReal.ofReal 0 * C + ENNReal.ofReal (K * 0) < eLpNorm D.U q volume / 2 := by
    simpa using ENNReal.half_pos hm
  have hsmall := (h1.add h2).eventually (Iic_mem_nhds hlim)
  filter_upwards [hsmall] with τ hτ
  have hsplit : D.U = L.similarityVelocity Uc τ + -L.cutoffField τ +
      -Localization.correctionField Uc τ := by
    rw [Localization.similarityVelocity]
    abel
  have hcor : eLpNorm (Localization.correctionField Uc τ) q volume ≤
      ENNReal.ofReal (K * ‖Uc τ‖) := (hK Uc hq2 τ τ).2.1
  have hle : eLpNorm D.U q volume ≤ eLpNorm (L.similarityVelocity Uc τ) q volume +
      eLpNorm D.U q volume / 2 := by
    calc eLpNorm D.U q volume
        = eLpNorm (L.similarityVelocity Uc τ + -L.cutoffField τ +
            -Localization.correctionField Uc τ) q volume := by rw [← hsplit]
      _ ≤ eLpNorm (L.similarityVelocity Uc τ) q volume + eLpNorm (L.cutoffField τ) q volume +
            eLpNorm (Localization.correctionField Uc τ) q volume := by
          refine (eLpNorm_add_le hq1).trans ?_
          rw [eLpNorm_neg]
          refine add_le_add ((eLpNorm_add_le hq1).trans ?_) le_rfl
          rw [eLpNorm_neg]
      _ ≤ eLpNorm (L.similarityVelocity Uc τ) q volume + eLpNorm D.U q volume / 2 := by
          rw [add_assoc]
          exact add_le_add le_rfl ((add_le_add (hcut τ) hcor).trans hτ)
  rw [← ENNReal.sub_half hmtop]
  exact tsub_le_iff_right.mpr hle

end Lower

/-! ### The profile is not zero -/

section Profile

variable (D)

/-- If the profile were square integrable, so would be the scale-invariant datum: near the
origin it is the localized datum, and away from it the near-field hypothesis applies. -/
theorem memLp_datum_of_memLp_profile (hU : MemLp D.U 2 volume) :
    MemLp (fun x ↦ ‖x‖⁻¹ • D.A x) 2 volume := by
  set u : ℝ^3 → ℝ^3 := fun x ↦ ‖x‖⁻¹ • D.A x with hu
  have hfar : MemLp (fun ξ ↦ (1 - unitCutoff ξ) • u ξ) 2 volume := by
    have h := hU.sub D.nearField_memLp
    have he : (D.U - fun ξ ↦ D.U ξ - (1 - unitCutoff ξ) • (‖ξ‖⁻¹ • D.A ξ)) =
        fun ξ ↦ (1 - unitCutoff ξ) • u ξ := by
      funext ξ
      simp [hu]
    rwa [he] at h
  have hloc : MemLp (localizedDatum u 3) 2 volume :=
    D.memLp_localizedDatum (by norm_num) (by norm_num)
  have hsplit : u = (Metric.ball (0 : ℝ^3) 3).indicator (localizedDatum u 3) +
      (Metric.ball (0 : ℝ^3) 3)ᶜ.indicator fun ξ ↦ (1 - unitCutoff ξ) • u ξ := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : ℝ^3) 3
    · have hx' : ‖x‖ < 3 := by simpa using hx
      simp [hx, localizedDatum_of_norm_lt (by norm_num : (0 : ℝ) < 3) hx']
    · have hx' : 2 ≤ ‖x‖ := by
        have h3 : ¬‖x‖ < 3 := by simpa using hx
        linarith
      simp [hx, unitCutoff_of_two_le_norm hx']
  rw [hsplit]
  have hb : MeasurableSet (Metric.ball (0 : ℝ^3) 3) := Metric.isOpen_ball.measurableSet
  exact (hloc.indicator hb.nullMeasurableSet).add (hfar.indicator hb.compl.nullMeasurableSet)

/-- **Remark 2 for the profile: `Ũ` is not square integrable.** Otherwise the datum `|x|⁻¹ A`
would be square integrable, hence zero by its homogeneity. The solutions `physicalVelocity D R s`
of PDEAtlas's family at its threshold radius would then have zero energy at `t = 1` and coincide
there, but those with `s = 0` and `s = 1` differ at `t = 1`. -/
theorem not_memLp_profile : ¬MemLp D.U 2 volume := by
  intro hU2
  have hu0 : (fun x ↦ ‖x‖⁻¹ • D.A x) =ᵐ[volume] 0 := by
    by_contra hne
    exact not_memLp_scaleInvariantDatum D.A_homogeneous hne (memLp_datum_of_memLp_profile D hU2)
  have hR : D.ancientThreshold ≤ D.ancientThreshold := le_rfl
  have hR0 : 0 < D.ancientThreshold := lt_of_lt_of_le one_pos D.one_le_ancientThreshold
  have hloc0 : localizedDatum (fun x ↦ ‖x‖⁻¹ • D.A x) D.ancientThreshold =ᵐ[volume] 0 := by
    filter_upwards [hu0] with x hx
    have hx' : ‖x‖⁻¹ • D.A x = 0 := hx
    simp [localizedDatum, localizationCorrection, hx']
  have hu₀ : DistributionallyDivergenceFree
      (localizedDatum (fun x ↦ ‖x‖⁻¹ • D.A x) D.ancientThreshold) :=
    (D.explicitLocalization D.ancientThreshold hR0).divergenceFree_datum
  -- the energy at time one vanishes for every parameter
  have hzero : ∀ s ∈ Icc (0 : ℝ) 1,
      velocitySlice (physicalVelocity D D.ancientThreshold s) 1 =ᵐ[volume] 0 := by
    intro s hs
    have hE := energy_equality_initial (Localization.isCorrection_ancientCorrection D hR hs)
      hu₀ (t := 1) ⟨zero_le_one, le_rfl⟩
    rw [Localization.physicalVelocity_explicitLocalization] at hE
    change _ = initialKineticEnergy (unforcedProblem
      (localizedDatum (fun x ↦ ‖x‖⁻¹ • D.A x) D.ancientThreshold) hu₀) at hE
    have hinit : initialKineticEnergy (unforcedProblem
        (localizedDatum (fun x ↦ ‖x‖⁻¹ • D.A x) D.ancientThreshold) hu₀) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hloc0] with x hx
      have hx' : localizedDatum (fun x ↦ ‖x‖⁻¹ • D.A x) D.ancientThreshold x = 0 := hx
      simp [initialKineticEnergyDensity, specificKineticEnergy, unforcedProblem, hx']
    have hdiss : 0 ≤ ∫ r in Icc (0 : ℝ) 1, weakGradientDissipation
        (sliceGradient (physicalVelocity D D.ancientThreshold s)) r :=
      setIntegral_nonneg measurableSet_Icc fun r _ ↦ integral_nonneg fun x ↦ sq_nonneg _
    have hint := integrable_kineticEnergyDensity_of_memLp
      (memLp_velocitySlice_physicalVelocity D s hR0 le_rfl one_pos)
    have hnn : 0 ≤ᵐ[volume] kineticEnergyDensity (physicalVelocity D D.ancientThreshold s) 1 :=
      ae_of_all _ fun x ↦ mul_nonneg (by norm_num) (sq_nonneg _)
    have hk0 : kineticEnergy (physicalVelocity D D.ancientThreshold s) 1 = 0 :=
      le_antisymm (by linarith) (integral_nonneg_of_ae hnn)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hk0] with x hx
    have hx' : (1 / 2 : ℝ) * ‖velocitySlice (physicalVelocity D D.ancientThreshold s) 1 x‖ ^ 2 =
        0 := hx
    have hn : ‖velocitySlice (physicalVelocity D D.ancientThreshold s) 1 x‖ = 0 := by
      have h2 : ‖velocitySlice (physicalVelocity D D.ancientThreshold s) 1 x‖ ^ 2 = 0 := by
        linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
    exact norm_eq_zero.mp hn
  have h01 : (0 : ℝ) = 1 := eq_of_velocitySlice_physicalVelocity_one_ae_eq hR
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    ((hzero 0 ⟨le_rfl, zero_le_one⟩).trans (hzero 1 ⟨zero_le_one, le_rfl⟩).symm)
  exact zero_ne_one h01

/-- **The profile of an unstable self-similar solution is not zero.** -/
theorem profile_ne_zero : ¬D.U =ᵐ[volume] 0 := fun h0 ↦
  not_memLp_profile D ((memLp_congr_ae h0).mpr MemLp.zero)

/-- **Remark 2 for the solution**: "the solution is not in `L²` and thus not a Leray–Hopf
solution". The self-similar field `t^{-1/2} Ũ(x/√t)` of an unstable profile is not square
integrable at any time `t > 0`. -/
theorem not_memLp_selfSimilarVelocity {t : ℝ} (ht : 0 < t) :
    ¬MemLp (selfSimilarVelocity D.U t) 2 volume := by
  intro h
  have he := eLpNorm_selfSimilarVelocity (U := D.U)
    D.contDiff_U.continuous.aestronglyMeasurable ht
  have hne : ENNReal.ofReal (t ^ (1 / 4 : ℝ)) * eLpNorm D.U 2 volume ≠ ⊤ :=
    he ▸ h.eLpNorm_ne_top
  exact not_memLp_profile D (ENNReal.lt_top_of_mul_ne_top_right hne
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht _)).ne')

end Profile

/-! ### The time integral in the range (1.3) -/

variable (L : D.Localization) (Uc : ℝ → VectorH 3 3)

/-- **The solutions miss the condition (1.3) of Prodi and Serrin**, for every localization and
every path `U_cor` that tends to zero in `H³` as `τ → -∞`. For finite `q > 3` and
`r > 0` with `3/q + 2/r ≤ 1` (so `r > 2`; both exponents finite, as in (1.3)), and every
`T' > 0`, the norm of the solution in
`L^r((0, T'); L^q(ℝ³))` is infinite: near `t = 0`,
`‖u(t)‖_{L^q} ≥ ½ ‖Ũ‖_{L^q} t^{-(1 - 3/q)/2}`, and this power is not `r`-integrable at zero. -/
theorem eLpNorm_eLpNorm_velocitySlice_eq_top (hU0 : Tendsto (fun τ ↦ ‖Uc τ‖) atBot (𝓝 0))
    {q r : ℝ} (hq : 3 < q) (hr : 0 < r) (hqr : 3 / q + 2 / r ≤ 1) {T' : ℝ} (hT' : 0 < T') :
    eLpNorm (fun t ↦ eLpNorm (velocitySlice (L.physicalVelocity Uc) t) (ENNReal.ofReal q)
      volume) (ENNReal.ofReal r) (volume.restrict (Ioo 0 T')) = ⊤ := by
  have hU := profile_ne_zero D
  have hq0 : 0 < q := by linarith
  have hQ3 : (3 : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat 3]
    exact (ENNReal.ofReal_lt_ofReal_iff hq0).mpr hq
  have hQinv : (ENNReal.ofReal q)⁻¹.toReal = q⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hq0.le]
  have hm0 : eLpNorm D.U (ENNReal.ofReal q) volume / 2 ≠ 0 := by
    have h : eLpNorm D.U (ENNReal.ofReal q) volume ≠ 0 := fun h ↦
      hU ((eLpNorm_eq_zero_iff (lt_trans (by norm_num) hQ3).ne').mp h)
    exact (ENNReal.half_pos h).ne'
  obtain ⟨τ₀, hτ₀⟩ := eventually_atBot.mp
    (eventually_le_eLpNorm_similarityVelocity L Uc hU0 hQ3 ENNReal.ofReal_ne_top)
  -- the exponent
  set a : ℝ := (1 - 3 * q⁻¹) / 2 with ha
  have har : 1 ≤ a * r := by
    have h1 : 2 / r ≤ 1 - 3 / q := by linarith
    have h2 := (div_le_iff₀ hr).mp h1
    rw [ha, div_eq_mul_inv 3 q] at *
    linarith
  set t₁ := min T' (Real.exp τ₀) with ht₁
  have ht₁0 : 0 < t₁ := lt_min hT' (Real.exp_pos τ₀)
  -- the lower bound of the inner norm on `(0, t₁)`
  set g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-a)) *
    (eLpNorm D.U (ENNReal.ofReal q) volume / 2) with hg
  have hgm : Measurable g :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-a))).mul_const _
  have hlow : ∀ t ∈ Ioo 0 t₁, g t ≤
      eLpNorm (velocitySlice (L.physicalVelocity Uc) t) (ENNReal.ofReal q) volume := by
    intro t ht
    have hlog : Real.log t ≤ τ₀ := by
      rw [← Real.log_exp τ₀]
      exact Real.log_le_log ht.1 (ht.2.le.trans (min_le_right _ _))
    rw [L.eLpNorm_velocitySlice_physicalVelocity Uc ht.1, hQinv, hg]
    have he : Real.exp (-Real.log t / 2 * (1 - 3 * q⁻¹)) = t ^ (-a) := by
      rw [Real.rpow_def_of_pos ht.1, ha]
      congr 1
      ring
    rw [he]
    exact mul_le_mul_right (hτ₀ _ hlog) _
  -- reduce to the explicit power
  refine top_le_iff.mp ?_
  have hmono : eLpNorm g (ENNReal.ofReal r) (volume.restrict (Ioo 0 t₁)) ≤
      eLpNorm (fun t ↦ eLpNorm (velocitySlice (L.physicalVelocity Uc) t) (ENNReal.ofReal q)
        volume) (ENNReal.ofReal r) (volume.restrict (Ioo 0 T')) :=
    (eLpNorm_mono_eNorm_ae hgm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
        simpa only [eNorm_eq_self] using hlow t ht)).trans
      (eLpNorm_mono_measure _ (Measure.restrict_mono (Ioo_subset_Ioo_right (min_le_left _ _))
        le_rfl))
  refine le_trans (le_of_eq ?_) hmono
  -- the integral of the power is infinite
  have hint : ∫⁻ t in Ioo 0 t₁, ENNReal.ofReal (t ^ (-(a * r))) = ⊤ := by
    by_contra hne
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-(a * r)))
        (volume.restrict (Ioo 0 t₁)) := (measurable_id.pow_const _).aestronglyMeasurable
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 t₁)] fun t : ℝ ↦ t ^ (-(a * r)) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _
    have hI := (lintegral_ofReal_ne_top_iff_integrable hmeas hnn).mp hne
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff ht₁0).mp hI
    linarith
  have hpow : ∀ t ∈ Ioo 0 t₁, ‖g t‖ₑ ^ (ENNReal.ofReal r).toReal =
      ENNReal.ofReal (t ^ (-(a * r))) *
        (eLpNorm D.U (ENNReal.ofReal q) volume / 2) ^ r := by
    intro t ht
    rw [eNorm_eq_self, ENNReal.toReal_ofReal hr.le, hg, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht.1.le _) hr.le,
      ← Real.rpow_mul ht.1.le, neg_mul]
  have hpm : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(a * r))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top hgm.aestronglyMeasurable, setLIntegral_congr_fun measurableSet_Ioo hpow,
    lintegral_mul_const _ hpm, hint,
    ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hm0)
      (ENNReal.div_ne_top (memLp_profile D hQ3 ENNReal.ofReal_ne_top).eLpNorm_ne_top
        (by norm_num))).ne', ENNReal.toReal_ofReal hr.le,
    ENNReal.top_rpow_of_pos (one_div_pos.mpr hr)]

/-- **"They just miss the Prodi–Serrin condition"** (Theorem 1, last sentence, the half "they
miss (1.3)"), for every localization and every path `U_cor` that tends to zero in `H³` as
`τ → -∞`. The velocity `u = ũ + u_cut + u_cor` does not satisfy (1.3) on `[0, T)`, for any
`T > 0`: for all finite `q > 3`, `r > 2` with `3/q + 2/r ≤ 1` its norm in
`L^r((0, T/2); L^q(ℝ³))` is infinite. The infinite value is a divergent integral: the slices at
positive times are in `L^q`. No uniqueness theorem is used. -/
theorem not_isProdiSerrin_of_tendsto {Uc : ℝ → VectorH 3 3}
    (hU0 : Tendsto (fun τ ↦ ‖Uc τ‖) atBot (𝓝 0)) {T : ℝ} (hT : 0 < T) :
    ¬IsProdiSerrin T fun t x ↦ L.physicalVelocity Uc (timeSpaceCons t x) := by
  rintro ⟨q, r, hq, hr, hqr, h⟩
  have h1 := h (T / 2) ⟨by positivity, by linarith⟩
  exact h1.ne (eLpNorm_eLpNorm_velocitySlice_eq_top L Uc hU0 hq (by linarith) hqr
    (by positivity))

end NavierStokes.Nonuniqueness.Exact
