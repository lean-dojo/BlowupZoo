/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsShell
public import NavierStokes.Unforced.Torus.FreqTrSeries
public import NavierStokes.Unforced.Torus.CoefCalculus
public import NavierStokes.Unforced.Torus.Basic
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Discrete

/-!
# Transplanting a compactly supported field into the cell: smoothness and the norm in `V`

A field `g` on `ℝ³` supported in the ball of radius `b` is transplanted to the torus at the scale
`μ`, with `√μ b ≤ 1/8`, as `x ↦ g((wrap x - center)/√μ)/√μ`. `Breakdown.Periodic.transplantSmooth`
shows that for smooth divergence-free `g` this field is smooth, periodic and divergence free, and
`Breakdown.Periodic.transplantNorm` that
`‖μ^(1/4) toV (transplantField μ g)‖² = ∫ |∇g|² + μ ∫ |g|²`. `NavierStokes.Unforced.Torus.Main`
passes them to `Breakdown.Periodic.torusFactor`, `Breakdown.Periodic.torusLiftExists`,
`Breakdown.Periodic.approxClose` and `Breakdown.Periodic.comparisonSmall`, among others.

## Motivation

Test fields and approximants live on `ℝ³` in self-similar variables, and the construction on
the torus needs them as periodic fields at the scale `μ` of a step. Is the transplanted field
admissible, and what is its norm in `V`? (question `unforced`) The module serves the chain
`torus`.

## The idea

The transplanted field is `x ↦ g((wrap x - center)/√μ)/√μ`. If the support of `g` lies in
the ball of radius `b` and `√μ b ≤ 1/8`, the rescaled copy of `g` lies well inside the cell.
Near every point the field equals one translate of this copy, so it is smooth, periodic and
divergence free, and near the centre it is the rescaled `g`. The squared norm in `V` is the
sum over the lattice of `weight k` times the squared coefficients, which by Parseval's
identity is `∫ |F|² + ∫ |∇F|²` over the cell. The change of variables gives
`μ^(1/2) ∫ |g|²` and `μ^(-1/2) ∫ |∇g|²`, and the factor `μ^(1/4)` squared restores the scale.

## Main results

* **all** `Breakdown.Periodic.transplantSmooth`: the proposition `TransplantSmooth`: for every
  smooth divergence-free `g` with support in the ball of radius `b` and every shell scale
  `(μ, b)`, the field `transplantField μ g` is smooth, periodic and divergence free, and it
  equals `g((x - center)/√μ)/√μ` for `|x - center| ≤ 1/4`.
* **all** `Breakdown.Periodic.transplantNorm`: the proposition `TransplantNorm`: under the
  same conditions, `‖μ^(1/4) toV (transplantField μ g)‖² = ∫ |∇g|² + μ ∫ |g|²`. Hypothesis:
  `TransplantSmooth`.
* **general lemma** `Breakdown.Periodic.Transplant.Internal.transplant_eq`,
  `Breakdown.Periodic.Transplant.Internal.transplant_eventually`: the transplanted field
  equals a lattice translate of the rescaled copy near each point.
* **general lemma** `Breakdown.Periodic.Transplant.Internal.norm_toV_sq`: for a smooth, periodic,
  divergence-free `F`, `‖toV F‖² = ∫_cell |F|² + ∑ᵢ ∫_cell |∂ᵢF|²`.

And about twenty-five further lemmas.

## Relations

The module uses the definitions of `NavierStokes.Unforced.Torus.ShellDefs` and the calculus
of coefficients of `NavierStokes.Unforced.Torus.FreqTrSeries` and
`NavierStokes.Unforced.Torus.CoefCalculus`. The propositions are defined in
`NavierStokes.Unforced.Torus.StatementsShell`. `NavierStokes.Unforced.Torus.Main` uses both
theorems in many places: the factorization, the lift, the approximate pieces and the
comparison. `NavierStokes.Unforced.Torus.ApproxLinks` uses the lemmas on `wrap`.

The module uses the shared lemma `Breakdown.Periodic.wrap_add_unit` of
`NavierStokes.Unforced.Torus.ShellDefs`.

## What stays open

Nothing: both statements are proved for all fields and scales of the class named.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace Transplant.Internal

def profile (μ : ℝ) (g : Space → Space) (y : Space) : Space :=
  (Real.sqrt μ)⁻¹ • g ((Real.sqrt μ)⁻¹ • (y - center))

variable {μ b : ℝ} {g : Space → Space}

theorem coord_near_tsupport (hμ : IsShellScale μ b) (hsupp : tsupport g ⊆ Metric.closedBall 0 b)
    {v : Space} (hv : (Real.sqrt μ)⁻¹ • (v - center) ∈ tsupport g) (j : Fin 3) :
    |v j - 1 / 2| ≤ 1 / 8 := by
  obtain ⟨h0, -, -, hb⟩ := hμ
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr h0
  have hm := hsupp hv
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos hs, inv_mul_le_iff₀ hs] at hm
  have := coord_abs_le (v - center) j
  rw [PiLp.sub_apply, center_coord] at this
  linarith

theorem coord_near (hμ : IsShellScale μ b) (hsupp : tsupport g ⊆ Metric.closedBall 0 b) {v : Space}
    (hv : profile μ g v ≠ 0) (j : Fin 3) : |v j - 1 / 2| ≤ 1 / 8 :=
  coord_near_tsupport hμ hsupp (subset_tsupport g fun h => hv (by simp [profile, h])) j

theorem transplant_eq (hμ : IsShellScale μ b) (hsupp : tsupport g ⊆ Metric.closedBall 0 b) (y : Space)
    (n : Lattice) (hn : ∀ j, |y j - n j - 1 / 2| < 7 / 8) :
    transplantField μ g y = profile μ g (y - freq n) := by
  change profile μ g (wrap y) = _
  have hw : (∀ j, round (y j - 1 / 2) = n j) → wrap y = y - freq n := by
    intro h
    ext j
    rw [wrap_apply, PiLp.sub_apply, freq_coord, h j]
  by_cases h1 : profile μ g (wrap y) = 0
  · by_cases h2 : profile μ g (y - freq n) = 0
    · rw [h1, h2]
    · rw [hw fun j => ?_]
      have a1 := coord_near hμ hsupp h2 j
      have a2 := abs_sub_round (y j - 1 / 2)
      rw [PiLp.sub_apply, freq_coord] at a1
      refine eq_of_abs_intCast_sub_lt_one ?_
      rw [abs_le] at a1 a2
      rw [abs_lt]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · rw [hw fun j => ?_]
    have a1 := coord_near hμ hsupp h1 j
    have a2 := hn j
    rw [wrap_apply] at a1
    refine eq_of_abs_intCast_sub_lt_one ?_
    rw [abs_le] at a1
    rw [abs_lt] at a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]


theorem contDiff_profile (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (profile μ g) :=
  (hg.comp ((contDiff_id.sub contDiff_const).const_smul _)).const_smul _

theorem hasFDerivAt_profile (hg : Differentiable ℝ g) (y : Space) :
    HasFDerivAt (profile μ g) ((Real.sqrt μ)⁻¹ • ((fderiv ℝ g ((Real.sqrt μ)⁻¹ • (y - center))).comp
      ((Real.sqrt μ)⁻¹ • ContinuousLinearMap.id ℝ Space))) y := by
  have h1 : HasFDerivAt (fun y : Space => (Real.sqrt μ)⁻¹ • (y - center))
      ((Real.sqrt μ)⁻¹ • ContinuousLinearMap.id ℝ Space) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const center).const_smul ((Real.sqrt μ)⁻¹ : ℝ)
  exact ((hg _).hasFDerivAt.comp y h1).const_smul ((Real.sqrt μ)⁻¹ : ℝ)

theorem fderiv_profile_apply (hg : Differentiable ℝ g) (y v : Space) :
    fderiv ℝ (profile μ g) y v =
      ((Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹) • fderiv ℝ g ((Real.sqrt μ)⁻¹ • (y - center)) v := by
  rw [(hasFDerivAt_profile hg y).fderiv]
  simp [smul_smul]

theorem divergence_profile (hg : Differentiable ℝ g) (hdiv : ∀ x, divergenceAt g x = 0) (y : Space) :
    ∑ i : Fin 3, (fderiv ℝ (profile μ g) y (unitVector i)) i = 0 := by
  have h := hdiv ((Real.sqrt μ)⁻¹ • (y - center))
  simp only [divergenceAt] at h
  simp only [fderiv_profile_apply hg, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, h, mul_zero]

theorem transplant_eventually (hμ : IsShellScale μ b) (hsupp : tsupport g ⊆ Metric.closedBall 0 b)
    (x : Space) :
    transplantField μ g =ᶠ[𝓝 x] fun y => profile μ g (y - freq (fun j => round (x j - 1 / 2))) := by
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
  refine transplant_eq hμ hsupp y _ fun j => ?_
  have h1 := coord_abs_le (y - x) j
  rw [PiLp.sub_apply] at h1
  have h2 := abs_sub_round (x j - 1 / 2)
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rw [abs_le] at h1 h2
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Transplant.Internal

open Transplant.Internal

/-- For a smooth divergence-free `g` supported in the ball of radius `b` and a shell scale `μ`,
`transplantField μ g` is smooth, periodic and divergence free. It equals `g((x - center)/√μ)/√μ` for
`|x - center| ≤ 1/4`. This is the proposition `TransplantSmooth`, where a shell scale means
`IsShellScale μ b`. -/
theorem transplantSmooth : TransplantSmooth := by
  intro g μ b hg hdiv hμ hsupp
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact contDiff_iff_contDiffAt.mpr fun x =>
      ((contDiff_profile hg).comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
        (transplant_eventually hμ hsupp x)
  · intro i x
    show profile μ g (wrap (x + unitVector i)) = profile μ g (wrap x)
    rw [wrap_add_unit]
  · intro x
    have e := (transplant_eventually hμ hsupp x).fderiv_eq (𝕜 := ℝ)
    simp only [divergenceAt, e, fderiv_comp_sub (f := profile μ g)]
    exact divergence_profile hgd hdiv _
  · intro x hx
    rw [transplant_eq hμ hsupp x 0 fun j => ?_]
    · simp [profile, freq]
    · have h1 := coord_abs_le (x - center) j
      rw [PiLp.sub_apply, center_coord] at h1
      rw [dist_eq_norm] at hx
      simp only [Pi.zero_apply, Int.cast_zero, sub_zero]
      linarith

namespace Transplant.Internal

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {μ b : ℝ} {g : Space → Space}

theorem hasSum_sq_freqTrCoef {G : Space → Space} (hG : Continuous G) (hp : IsPeriodic G) :
    HasSum (fun k => ‖freqTrCoef G k‖ ^ 2) (∫ x in cell, ‖G x‖ ^ 2) := by
  let h := fun j => FreqTrSeries.Internal.compMap hG hp j
  have hj : ∀ j, HasSum (fun k => ‖(freqTrCoef G k).ofLp j‖ ^ 2) (∫ t, ‖h j t‖ ^ 2) := by
    intro j
    have hs := UnitAddTorus.hasSum_sq_mFourierCoeff ((h j).toLp 2 volume ℂ)
    simp only [UnitAddTorus.mFourierCoeff_toLp, h, FreqTrSeries.Internal.mFreqTrCoeff_compMap] at hs
    have hae := ContinuousMap.coeFn_toLp (p := 2) (μ := (volume : Measure (UnitAddTorus (Fin 3))))
      (𝕜 := ℂ) (h j)
    have e := integral_congr_ae (hae.fun_comp fun z : ℂ => ‖z‖ ^ 2)
    simp only [Function.comp_def] at e
    rwa [e] at hs
  have hsum := hasSum_sum (s := Finset.univ) fun j _ => hj j
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin 3)), Integrable (fun t => ‖h j t‖ ^ 2) := fun j _ =>
    ((h j).continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ hint] at hsum
  have hG' : Continuous fun x => ‖G x‖ ^ 2 • unitVector 0 := (hG.norm.pow 2).smul continuous_const
  have hp' : IsPeriodic fun x => ‖G x‖ ^ 2 • unitVector 0 := fun i x => by simp only [hp i x]
  have key := FreqTrSeries.Internal.mFreqTrCoeff_compMap hG' hp' 0 0
  rw [UnitAddTorus.mFourierCoeff, FreqTrSeries.Internal.freqTrCoef_apply hG'] at key
  simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul] at key
  have e1 : ∀ t, FreqTrSeries.Internal.compMap hG' hp' 0 t = ((∑ i, ‖h i t‖ ^ 2 : ℝ) : ℂ) := by
    intro t
    simp only [h, FreqTrSeries.Internal.compMap, ContinuousMap.coe_mk, FreqTrSeries.Internal.compFun]
    simp [EuclideanSpace.norm_sq_eq, unitVector, Complex.norm_real, sq_abs]
  have e2 : ∀ x, character 0 x * (((‖G x‖ ^ 2 • unitVector 0 : Space)).ofLp 0 : ℂ) =
      ((‖G x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    simp [character, freq, unitVector]
  have k2 : ((∫ t, ∑ i, ‖h i t‖ ^ 2 : ℝ) : ℂ) = ((∫ x in cell, ‖G x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    simpa only [e1, e2] using key
  rw [Complex.ofReal_injective k2] at hsum
  convert hsum using 1
  funext k
  exact EuclideanSpace.norm_sq_eq _


theorem hasSum_weight {F : Space → Space} (hF : ContDiff ℝ ∞ F) (hp : IsPeriodic F) :
    HasSum (fun k => weight k * ‖freqTrCoef F k‖ ^ 2)
      ((∫ x in cell, ‖F x‖ ^ 2) + ∑ i : Fin 3, ∫ x in cell, ‖fderiv ℝ F x (unitVector i)‖ ^ 2) := by
  have h0 := hasSum_sq_freqTrCoef hF.continuous hp
  have hi : ∀ i : Fin 3, HasSum (fun k => ‖freqTrCoef (fun x => fderiv ℝ F x (unitVector i)) k‖ ^ 2)
      (∫ x in cell, ‖fderiv ℝ F x (unitVector i)‖ ^ 2) := fun i =>
    hasSum_sq_freqTrCoef (FreqTrSeries.Internal.contDiff_partialD i hF).continuous
      (FreqTrSeries.Internal.isPeriodic_partialD i hp)
  convert h0.add (hasSum_sum fun i _ => hi i) using 1
  funext k
  have hd : ∀ i : Fin 3, ‖freqTrCoef (fun x => fderiv ℝ F x (unitVector i)) k‖ ^ 2 =
      4 * π ^ 2 * ((k i : ℤ) : ℝ) ^ 2 * ‖freqTrCoef F k‖ ^ 2 := by
    intro i
    rw [coefDeriv F (contDiff_one hF) hp i k, norm_smul, mul_pow]
    congr 1
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs,
      abs_of_pos pi_pos, mul_one, mul_pow, sq_abs]
    norm_num
  simp only [hd, weight, Internal.norm_freq_sq, Fin.sum_univ_three]
  ring

/-- For a smooth, periodic, divergence-free `F`, `‖toV F‖² = ∫_cell |F|² + ∑ᵢ ∫_cell |∂ᵢF|²`. -/
theorem norm_toV_sq {F : Space → Space} (hF : ContDiff ℝ ∞ F) (hp : IsPeriodic F)
    (hdiv : ∀ x, divergenceAt F x = 0) :
    ‖toV F‖ ^ 2 = (∫ x in cell, ‖F x‖ ^ 2) + ∑ i : Fin 3, ∫ x in cell, ‖fderiv ℝ F x (unitVector i)‖ ^ 2 := by
  rw [norm_sq_eq_tsum]
  simp only [(freqTrSeriesSpec coefDeriv F hF hp hdiv).1]
  exact (hasSum_weight hF hp).tsum_eq

theorem integral_rescale (f : Space → ℝ) :
    ∫ x, f ((Real.sqrt μ)⁻¹ • (x - center)) = Real.sqrt μ ^ 3 * ∫ y, f y := by
  have e := integral_sub_right_eq_self (μ := (volume : Measure Space))
    (fun x => f ((Real.sqrt μ)⁻¹ • x)) center
  rw [e, Measure.integral_comp_inv_smul_of_nonneg volume f (Real.sqrt_nonneg μ),
    finrank_euclideanSpace_fin, smul_eq_mul]

theorem coord_far {x : Space} (hx : x ∉ cell) : ∃ j, 1 / 2 < |x j - 1 / 2| := by
  simp only [cell, Set.mem_ofPred_eq, not_forall, Set.mem_Icc, not_and_or, not_le] at hx
  obtain ⟨j, hj⟩ := hx
  refine ⟨j, ?_⟩
  rcases hj with hj | hj
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith

theorem profile_off (hμ : IsShellScale μ b) (hsupp : tsupport g ⊆ Metric.closedBall 0 b) {x : Space}
    (hx : x ∉ cell) : profile μ g x = 0 := by
  by_contra h
  obtain ⟨j, hj⟩ := coord_far hx
  linarith [coord_near hμ hsupp h j]

theorem fderiv_profile_off (hμ : IsShellScale μ b) (hsupp : tsupport g ⊆ Metric.closedBall 0 b)
    (hgd : Differentiable ℝ g) {x : Space} (hx : x ∉ cell) (v : Space) :
    fderiv ℝ (profile μ g) x v = 0 := by
  rw [fderiv_profile_apply hgd]
  have h0 : fderiv ℝ g ((Real.sqrt μ)⁻¹ • (x - center)) = 0 := by
    by_contra h
    have hm := support_fderiv_subset ℝ (f := g) (Function.mem_support.mpr h)
    obtain ⟨j, hj⟩ := coord_far hx
    linarith [coord_near_tsupport hμ hsupp hm j]
  simp [h0]

theorem eventually_cell (hμ : IsShellScale μ b) (hsupp : tsupport g ⊆ Metric.closedBall 0 b)
    {x : Space} (hx : x ∈ cell) : transplantField μ g =ᶠ[𝓝 x] profile μ g := by
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
  rw [transplant_eq hμ hsupp y 0 fun j => ?_, freq_zero, sub_zero]
  have h1 := coord_abs_le (y - x) j
  rw [PiLp.sub_apply] at h1
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h2 := hx j
  rw [abs_le] at h1
  simp only [Pi.zero_apply, Int.cast_zero, sub_zero]
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem integral_value (hμ : IsShellScale μ b) (hsupp : tsupport g ⊆ Metric.closedBall 0 b) :
    ∫ x in cell, ‖transplantField μ g x‖ ^ 2 =
      ((Real.sqrt μ)⁻¹) ^ 2 * (Real.sqrt μ ^ 3 * ∫ y, ‖g y‖ ^ 2) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ.1
  rw [setIntegral_congr_fun measurableSet_cell fun x hx => by
      rw [(eventually_cell hμ hsupp hx).self_of_nhds],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [profile_off hμ hsupp hx]; simp,
    ← integral_rescale (μ := μ) (fun y => ‖g y‖ ^ 2), ← integral_const_mul]
  congr 1
  funext x
  rw [profile, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, abs_of_pos hs]

theorem integral_deriv (hμ : IsShellScale μ b) (hsupp : tsupport g ⊆ Metric.closedBall 0 b)
    (hg : ContDiff ℝ ∞ g) (hF : ContDiff ℝ ∞ (transplantField μ g)) :
    ∑ i : Fin 3, ∫ x in cell, ‖fderiv ℝ (transplantField μ g) x (unitVector i)‖ ^ 2 =
      ((Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹) ^ 2 *
        (Real.sqrt μ ^ 3 * ∫ y, ∑ i : Fin 3, ‖fderiv ℝ g y (unitVector i)‖ ^ 2) := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => ‖fderiv ℝ (transplantField μ g) x (unitVector i)‖ ^ 2) (volume.restrict cell) :=
    fun i _ => ((FreqTrSeries.Internal.contDiff_partialD i hF).continuous.norm.pow 2).continuousOn.integrableOn_compact
      isCompact_cell
  rw [← integral_finsetSum _ hint,
    setIntegral_congr_fun
      (g := fun x => ∑ i : Fin 3, ‖fderiv ℝ (profile μ g) x (unitVector i)‖ ^ 2) measurableSet_cell
      fun x hx => by simp only [(eventually_cell hμ hsupp hx).fderiv_eq],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [fderiv_profile_off hμ hsupp hgd hx],
    ← integral_rescale (μ := μ) (fun y => ∑ i : Fin 3, ‖fderiv ℝ g y (unitVector i)‖ ^ 2),
    ← integral_const_mul]
  congr 1
  funext x
  simp only [fderiv_profile_apply hgd, norm_smul, mul_pow, Finset.mul_sum, Real.norm_eq_abs, sq_abs]

end Transplant.Internal

open Transplant.Internal in
/-- With the factor `μ^(1/4)`, the transplanted field has the squared norm `∫ |∇g|² + μ ∫ |g|²` in
`V`. This is `TransplantNorm`, from `TransplantSmooth`: for every smooth divergence-free `g` with
support in the ball of radius `b` and `IsShellScale μ b`, `‖μ^(1/4) toV (transplantField μ g)‖² = ∫
∑ᵢ |∂ᵢg|² + μ ∫ |g|²`. The proof applies Parseval's identity
`Breakdown.Periodic.Transplant.Internal.norm_toV_sq` to the transplanted field and changes variables
with `Breakdown.Periodic.Transplant.Internal.integral_value` and
`Breakdown.Periodic.Transplant.Internal.integral_deriv`, which give `√μ ∫ |g|²` and
`(√μ)⁻¹ ∫ ∑ᵢ |∂ᵢg|²`. -/
theorem transplantNorm (hS : TransplantSmooth) : TransplantNorm := by
  intro g μ b hg hdiv hμ hsupp
  obtain ⟨hF, hp, hFdiv, -⟩ := hS g μ b hg hdiv hμ hsupp
  have h0 := hμ.1
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr h0
  have hq : (μ ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt μ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, Real.sqrt_eq_rpow]
    norm_num
  have hμs : μ = Real.sqrt μ ^ 2 := (Real.sq_sqrt h0.le).symm
  rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0.le _), hq,
    norm_toV_sq hF hp hFdiv, integral_value hμ hsupp, integral_deriv hμ hsupp hg hF]
  set s := Real.sqrt μ
  rw [hμs]
  field_simp
  ring

end Breakdown.Periodic
