/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StRealize
public import NavierStokes.Unforced.FreqTr.Realization
public import PDE.Analysis.Complex.Definitions

/-!
# The bilinear term at a test field: a formula and compactness

## Motivation

The spectral dichotomy behind the transfer theorem needs that `K τ f` is a compact operator
for `f` in a dense set. This module proves it for the fractional bilinear term, with `f` in
the span of the embeddings of test fields. It serves the realization of the fractional
equations, in the analogue with fractional dissipation (question `unforced`).

## The idea

For a test field `φ` and `v` in `X`, `fracBilinX α τ (embedX φ) v` is `-½` times
`fracHeatSolenoidal α τ` applied to the field
`advectTest φ v = ∑ⱼ (φⱼ ∂ⱼv + vⱼ ∂ⱼφ)`. This field is bounded in `L²` by `C ‖v‖` and vanishes
outside the support of `φ`. So it remains to show that the multiplier
`φ_τ(ξ) = 2π|ξ| e^{-τ(2π|ξ|)^{2α}}` maps the Fourier transforms of the `L²` fields of norm at
most `C` supported in a compact set `K` to a totally bounded set. For `|ξ| ≥ R ≥ 1` the
multiplier is at most `1/(τR)`, which makes the high frequencies small uniformly. On the
ball `|ξ| ≤ R` the transforms of such fields form a relatively compact family of continuous
functions, and the multiplier is bounded by `2π + 1/τ`.

## Main results

* **all** `Breakdown.Freq.fracBilinTestFormula`: for `α > 1`, `FracBilinExists α` implies
  `FracBilinTestFormula α`: for a test field `φ`, `τ > 0` and `v` in `X`,
  `fracBilinX α τ (embedX φ) v = -½ • fracHeatSolenoidal α τ (advectTest φ v)`.
* **all** `Breakdown.Freq.fracBilinCompact`: for `α > 1`, `FracBilinTestFormula α` implies
  `FracBilinCompact α`: for `x` in `testSpan` and `τ > 0`, `fracBilinX α τ x` is a compact
  operator. The hypothesis `FracBilinBound α` of the theorem is not used.
* **all** `Breakdown.FracInternal.fracHeatProject_inner`: for `α > 1`, `τ > 0`, `g` in `L²`
  and `ψ` in `X`, `⟨fracHeatSolenoidal α τ g, ψ⟩ = ⟨g, fracPhiX α τ ψ⟩`.
* **definition** `Breakdown.FracInternal.fracPhiMul`: multiplication by `fracPhiFactor α τ` as
  an operator on `L²` (`Breakdown.FracInternal.fracPhiMul_ae`).
* **general lemma** `Breakdown.FracInternal.fracPhiFactor_tail`,
  `Breakdown.FracInternal.fracPhiFactor_le`: for `α > 1` and `τ > 0`, the multiplier is at
  most `1/(τR)` on `‖ξ‖ ≥ R ≥ 1`, and at most `2π + 1/τ` everywhere.
* **all** `Breakdown.FracInternal.fracTotallyBounded_image`: for `α > 1`, `τ > 0`, a compact
  `K` and `C ≥ 0`, the image of `supSet K C` under the Fourier transform followed by the
  multiplier is totally bounded in `L²`.

The other 17 public declarations are inner products under complexification and the Fourier
transform, the specification of `fracBilinX`, and the steps of the total boundedness: the
extension of a continuous function on the ball times the multiplier, its `L²` class, a
Lipschitz bound and the tail estimate.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StRealize`; the compactness
argument reuses `NavierStokes.Unforced.FreqTr.Realization` and its lemmas on fields supported
in a compact set. The end theorems are used by `NavierStokes.Unforced.Frac.RExports`;
`fracHeatProject_inner` by `NavierStokes.Unforced.Frac.TorusShellR3`; `fracPhiMul` and
`fracBilinX_spec` by `NavierStokes.Unforced.FracCert.MildBilinPairing`.

## What stays open

Nothing beyond `Breakdown.Freq.FracBilinExists`, which `Breakdown.Freq.fracBilin_holds`
proves.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace Breakdown.FracInternal

open Breakdown.Freq Breakdown.Freq.Internal.BilinCompact

theorem fracPhiFactor_tail {α τ R : ℝ} (hα : 1 < α) (hτ : 0 < τ) (hR : 1 ≤ R) {ξ : Space}
    (hξ : R ≤ ‖ξ‖) : fracPhiFactor α τ ξ ≤ 1 / (τ * R) := by
  unfold fracPhiFactor
  set s := 2 * π * ‖ξ‖ with hs
  have hs1 : R ≤ s := by
    have : ‖ξ‖ ≤ 2 * π * ‖ξ‖ := by nlinarith [Real.pi_gt_three, norm_nonneg ξ]
    linarith
  have hs0 : 1 ≤ s := hR.trans hs1
  have hpow : s ^ 2 ≤ s ^ (2 * α) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs0 (by norm_num; linarith)
  have hE := Real.add_one_le_exp (τ * s ^ (2 * α))
  have hpos := Real.exp_pos (τ * s ^ (2 * α))
  have hτR : 0 < τ * R := by positivity
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hpos hτR]
  have h0 : 0 ≤ τ * s := by positivity
  calc s * (τ * R) = (τ * s) * R := by ring
    _ ≤ (τ * s) * s := mul_le_mul_of_nonneg_left hs1 h0
    _ = τ * s ^ 2 := by ring
    _ ≤ τ * s ^ (2 * α) := mul_le_mul_of_nonneg_left hpow hτ.le
    _ ≤ 1 * Real.exp (τ * s ^ (2 * α)) := by linarith

theorem fracPhiFactor_le {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (ξ : Space) :
    fracPhiFactor α τ ξ ≤ 2 * π + 1 / τ := by
  rcases le_or_gt 1 ‖ξ‖ with h | h
  · have := fracPhiFactor_tail hα hτ le_rfl h
    rw [mul_one] at this
    linarith [Real.pi_pos]
  · unfold fracPhiFactor
    have h1 : Real.exp (-(τ * (2 * π * ‖ξ‖) ^ (2 * α))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ τ * (2 * π * ‖ξ‖) ^ (2 * α) := by positivity
      linarith
    have h2 : 0 < 1 / τ := by positivity
    have h3 : 2 * π * ‖ξ‖ ≤ 2 * π := by
      have := norm_nonneg ξ; nlinarith [Real.pi_pos]
    calc 2 * π * ‖ξ‖ * Real.exp (-(τ * (2 * π * ‖ξ‖) ^ (2 * α))) ≤ 2 * π * ‖ξ‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 * π + 1 / τ := by linarith

def fracPhiMul (α τ : ℝ) : L2C →L[ℝ] L2C :=
  fieldOp id (fun ξ => fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef)

theorem norm_fracPhiFactor_smul_le {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (ξ : Space) :
    ‖fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef‖ ≤ 2 * π + 1 / τ := by
  refine (norm_smul_le _ _).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Freq.fracPhiFactor_nonneg α τ ξ)]
  calc fracPhiFactor α τ ξ * ‖ContinuousLinearMap.id ℝ Coef‖ ≤ fracPhiFactor α τ ξ * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Freq.fracPhiFactor_nonneg α τ ξ)
    _ ≤ _ := by rw [mul_one]; exact fracPhiFactor_le hα hτ ξ

theorem fracPhiMul_ae {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (u : L2C) :
    (fracPhiMul α τ u : Space → Coef) =ᵐ[volume]
      fun ξ => fracPhiFactor α τ ξ • (u : Space → Coef) ξ := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : Space => fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef) volume :=
    ((Freq.continuous_factor hα τ).smul continuous_const).aestronglyMeasurable
  have := Breakdown.Freq.fieldOpRealized (ContinuousLinearEquiv.refl ℝ Space) _ _ hmeas
    (norm_fracPhiFactor_smul_le hα hτ) u
  simpa [fracPhiMul] using this

theorem fracHeatProject_inner {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (g : L2R) (ψ : X) :
    inner ℝ (fracHeatSolenoidal α τ g) ψ = inner ℝ g (fracPhiX α τ ψ) := by
  have hsa : ∀ a b : L2C, inner ℝ (fracPhiMul α τ a) b = inner ℝ a (fracPhiMul α τ b) := by
    intro a b
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [fracPhiMul_ae hα hτ a, fracPhiMul_ae hα hτ b] with x ha hb
    rw [ha, hb, real_inner_smul_left, real_inner_smul_right]
  have hproj : ∀ w : L2C, inner ℝ (projX w) ψ = inner ℝ w (ψ : L2C) := fun w =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right ψ w
  show inner ℝ (projX (fracPhiMul α τ (freqTrR (complexify g)))) ψ =
    inner ℝ g (realPart (freqTrInvR (fracPhiMul α τ ψ)))
  rw [hproj, hsa, Freq.Internal.BilinH1.inner_freqTrR, Freq.inner_complexify]

theorem fracBilinX_spec {α τ : ℝ} (h1 : FracBilinExists α) (hτ : 0 < τ) :
    FracBilinSpec α τ (fracBilinX α τ) := by
  have h : 0 < τ ∧ ∃ B, FracBilinSpec α τ B := ⟨hτ, h1 τ hτ⟩
  unfold fracBilinX
  rw [dite_eq_left h]
  exact h.2.choose_spec

end Breakdown.FracInternal

namespace Breakdown.Freq

theorem fracBilinTestFormula (α : ℝ) (hα : 1 < α) (h1 : FracBilinExists α) :
    FracBilinTestFormula α := by
  intro φ hφ τ hτ v
  apply ext_inner_right ℝ
  intro ψ
  rw [FracInternal.fracBilinX_spec h1 hτ, real_inner_smul_left,
    FracInternal.fracHeatProject_inner hα hτ, fracBilinForm,
    Internal.BilinTestFormula.trilinear_sum velocity_holds Breakdown.Freq.fieldOpRealized hφ v]

end Breakdown.Freq

namespace Breakdown.FracInternal

open Breakdown.Freq Breakdown.Freq.Internal.BilinCompact
open scoped BoundedContinuousFunction Classical

def fracExtend (α τ R : ℝ) (f : ballR R →ᵇ Coef) : Space → Coef :=
  fun ξ => if h : ξ ∈ ballR R then fracPhiFactor α τ ξ • f ⟨ξ, h⟩ else 0

theorem fracExtend_eq (α τ R : ℝ) (f : ballR R →ᵇ Coef) :
    fracExtend α τ R f = (ballR R).indicator (fracExtend α τ R f) := by
  funext ξ
  by_cases h : ξ ∈ ballR R
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]; simp [fracExtend, h]

theorem continuousOn_fracExtend {α : ℝ} (hα : 1 < α) (τ R : ℝ) (f : ballR R →ᵇ Coef) :
    ContinuousOn (fracExtend α τ R f) (ballR R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (ballR R).domRestrict (fracExtend α τ R f) =
      fun x : ballR R => fracPhiFactor α τ x • f x := by
    funext x; simp [fracExtend, x.2]
  rw [this]
  exact ((Freq.continuous_factor hα τ).comp continuous_subtype_val).smul f.continuous

theorem norm_fracExtend_le {α τ R : ℝ} (hα : 1 < α) (hτ : 0 < τ) (f : ballR R →ᵇ Coef)
    (ξ : Space) : ‖fracExtend α τ R f ξ‖ ≤ (2 * π + 1 / τ) * ‖f‖ := by
  unfold fracExtend
  split_ifs with h
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Freq.fracPhiFactor_nonneg _ _ _)]
    exact mul_le_mul (fracPhiFactor_le hα hτ ξ) (f.norm_coe_le_norm _) (norm_nonneg _)
      (by positivity)
  · rw [norm_zero]; positivity

theorem memLp_fracExtend {α τ R : ℝ} (hα : 1 < α) (hτ : 0 < τ) (f : ballR R →ᵇ Coef) :
    MemLp (fracExtend α τ R f) 2 volume := by
  rw [fracExtend_eq, memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict (ballR R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  exact MemLp.of_bound ((continuousOn_fracExtend hα τ R f).aestronglyMeasurable
    measurableSet_closedBall) _ (Filter.Eventually.of_forall (norm_fracExtend_le hα hτ f))

def fracCutLp (α τ R : ℝ) (f : ballR R →ᵇ Coef) : L2C := toLpOrZero 2 (fracExtend α τ R f)

theorem fracCutLp_ae {α τ R : ℝ} (hα : 1 < α) (hτ : 0 < τ) (f : ballR R →ᵇ Coef) :
    (fracCutLp α τ R f : Space → Coef) =ᵐ[volume] fracExtend α τ R f := by
  unfold fracCutLp toLpOrZero
  rw [dite_eq_left (memLp_fracExtend hα hτ f)]
  exact (memLp_fracExtend hα hτ f).coeFn_toLp

theorem dist_fracCutLp_le {α τ R : ℝ} (hα : 1 < α) (hτ : 0 < τ) :
    ∃ c : ℝ, ∀ f f' : ballR R →ᵇ Coef,
      dist (fracCutLp α τ R f) (fracCutLp α τ R f') ≤ c * dist f f' := by
  have hχ : MemLp ((ballR R).indicator (fun _ => (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_closedBall_lt_top.ne)
  refine ⟨(2 * π + 1 / τ) * ‖hχ.toLp _‖, fun f f' => ?_⟩
  rw [dist_eq_norm]
  have key : ‖fracCutLp α τ R f - fracCutLp α τ R f'‖ ≤
      ((2 * π + 1 / τ) * dist f f') * ‖hχ.toLp _‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (fracCutLp α τ R f) (fracCutLp α τ R f'), fracCutLp_ae hα hτ f,
      fracCutLp_ae hα hτ f', hχ.coeFn_toLp] with ξ h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
    by_cases h : ξ ∈ ballR R
    · rw [indicator_of_mem h, norm_one, mul_one]
      simp only [fracExtend, dite_eq_left h]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Freq.fracPhiFactor_nonneg _ _ _)]
      have hd : ‖f ⟨ξ, h⟩ - f' ⟨ξ, h⟩‖ ≤ dist f f' := by
        rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist _
      exact mul_le_mul (fracPhiFactor_le hα hτ ξ) hd (norm_nonneg _) (by positivity)
    · simp only [fracExtend, dite_eq_right h, indicator_of_notMem h, sub_zero, norm_zero, mul_zero,
        le_refl]
  exact key.trans (le_of_eq (by ring))

theorem fracTail_le {α τ R : ℝ} (hα : 1 < α) (hτ : 0 < τ) (hR : 1 ≤ R)
    {K : Set Space} (hK : IsCompact K) {g : L2R}
    (hg : ∀ᵐ x ∂volume, x ∉ K → (g : Space → Space) x = 0) :
    ‖fracPhiMul α τ (freqTrR (complexify g)) - fracCutLp α τ R (fcut hK R g)‖ ≤
      1 / (τ * R) * ‖freqTrR (complexify g)‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (fracPhiMul α τ (freqTrR (complexify g)))
      (fracCutLp α τ R (fcut hK R g)),
    fracPhiMul_ae hα hτ (freqTrR (complexify g)), fracCutLp_ae hα hτ (fcut hK R g),
    freqTrR_complexify_ae freqTrL1L2.1 hK hg] with ξ h1 h3 h5 h6
  rw [h1, Pi.sub_apply, h3, h5]
  by_cases h : ξ ∈ ballR R
  · simp only [fracExtend, dite_eq_left h]
    rw [fcut_apply, ← h6, sub_self, norm_zero]
    have : 0 < τ * R := by positivity
    positivity
  · simp only [fracExtend, dite_eq_right h, sub_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Freq.fracPhiFactor_nonneg _ _ _)]
    have hξ : R ≤ ‖ξ‖ := by
      simp only [ballR, Metric.mem_closedBall, dist_zero_right, not_le] at h
      exact h.le
    exact mul_le_mul_of_nonneg_right (fracPhiFactor_tail hα hτ hR hξ) (norm_nonneg _)

theorem fracTotallyBounded_image {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ)
    {K : Set Space} (hK : IsCompact K) {C : ℝ} (hC : 0 ≤ C) :
    TotallyBounded ((fun g : L2R => fracPhiMul α τ (freqTrR (complexify g))) '' supSet K C) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hD : 0 ≤ ‖complexify‖ * C := by positivity
  obtain ⟨R, hR, htail⟩ : ∃ R : ℝ, 1 ≤ R ∧ 1 / (τ * R) * (‖complexify‖ * C) < ε / 2 := by
    refine ⟨4 * (‖complexify‖ * C) / (τ * ε) + 1, by
      have : 0 ≤ 4 * (‖complexify‖ * C) / (τ * ε) := by positivity
      linarith, ?_⟩
    have hRe : τ * (4 * (‖complexify‖ * C) / (τ * ε) + 1) * ε =
        4 * (‖complexify‖ * C) + τ * ε := by
      field_simp
    have hRpos : 0 < 4 * (‖complexify‖ * C) / (τ * ε) + 1 := by positivity
    rw [one_div, inv_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos hτ hε]
  obtain ⟨c, hc⟩ := dist_fracCutLp_le (R := R) hα hτ
  have hcomp : IsCompact (fracCutLp α τ R '' closure (fcut hK R '' supSet K C)) :=
    (isCompact_closure_fcut hK R C).image (LipschitzWith.of_dist_le' hc).continuous
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hcomp.totallyBounded (ε / 2) (by positivity)
  refine ⟨t, ht, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hm : fracCutLp α τ R (fcut hK R g) ∈ fracCutLp α τ R '' closure (fcut hK R '' supSet K C) :=
    ⟨_, subset_closure ⟨g, hg, rfl⟩, rfl⟩
  obtain ⟨y, hy, hdist⟩ := mem_iUnion₂.1 (hcov hm)
  refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
  rw [Metric.mem_ball] at hdist ⊢
  have hu : ‖freqTrR (complexify g)‖ ≤ ‖complexify‖ * C := by
    have : ‖freqTrR (complexify g)‖ = ‖complexify g‖ := freqTrL2.norm_map (complexify g)
    rw [this]
    exact (complexify.le_opNorm g).trans (mul_le_mul_of_nonneg_left hg.1 (norm_nonneg _))
  have ht' := fracTail_le hα hτ hR hK hg.2
  have hRpos : 0 < τ * R := by positivity
  have hfirst : dist (fracPhiMul α τ (freqTrR (complexify g))) (fracCutLp α τ R (fcut hK R g)) <
      ε / 2 := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (ht'.trans (mul_le_mul_of_nonneg_left hu (by positivity))) htail
  calc dist (fracPhiMul α τ (freqTrR (complexify g))) y
      ≤ dist (fracPhiMul α τ (freqTrR (complexify g))) (fracCutLp α τ R (fcut hK R g)) +
        dist (fracCutLp α τ R (fcut hK R g)) y := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfirst hdist
    _ = ε := by ring

end Breakdown.FracInternal

namespace Breakdown.Freq

theorem fracBilinCompact (α : ℝ) (hα : 1 < α) (h1 : FracBilinTestFormula α)
    (_h2 : FracBilinBound α) : FracBilinCompact α := by
  intro x hx τ hτ
  obtain ⟨φ, hφ, rfl⟩ := testSpan_holds x hx
  have hfun : ⇑(fracBilinX α τ (embedX φ)) = fun v =>
      (-(1 / 2 : ℝ)) • projX (FracInternal.fracPhiMul α τ (freqTrR (complexify (advectTest φ v)))) := by
    funext v
    rw [h1 φ hφ τ hτ v]
    rfl
  rw [hfun, isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
  obtain ⟨C, hC, hmem⟩ := Internal.BilinCompact.advect_mem hφ
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have htb := FracInternal.fracTotallyBounded_image hα hτ hK hC
  refine ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds 0 one_pos,
    (fun y => (-(1 / 2 : ℝ)) • projX y) ''
      closure ((fun g : L2R => FracInternal.fracPhiMul α τ (freqTrR (complexify g))) ''
        Internal.BilinCompact.supSet (tsupport φ) C),
    (htb.closure.isCompact_of_isClosed isClosed_closure).image
      (by fun_prop), ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨_, subset_closure ⟨_, hmem v (mem_closedBall_zero_iff.1 hv), rfl⟩, rfl⟩

end Breakdown.Freq
