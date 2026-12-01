/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.HeatComparisonStatements
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# The comparison of the source heat flows, from lattice sums and Fourier integrals

The last step of the source comparison: the shell data are a lattice sum on the torus and a Fourier
integral on `ℝ³` of one density, and lattice sums converge to integrals. The main result is
`Breakdown.Periodic.heatDivFreeComparison_of`: `PartitionSumBound`, `TorusSourceSeries`,
`R3ValueFormula`, `SourceDensityBounds` and `SourceDensitySlope` together give
`HeatDivFreeComparison`. `NavierStokes.Unforced.Torus.HeatComparison` applies it to the theorems
that prove these five statements.

## Motivation

Given that the shell data of the source heat flow are a lattice sum on the torus and a Fourier
integral on `ℝ³` of one density, and that lattice sums converge to integrals, how does the
comparison in the norms of shell data follow? This module does this last step and proves the
proposition `Breakdown.Periodic.HeatDivFreeComparison` from five propositions. It serves the
comparison step of the torus chain (question `unforced`).

## The idea

Fix the radii `b`, `b'` and `ε > 0`. For sources `A` that vanish outside the ball of radius
`b'` with `‖A‖_{L^(3/2)} ≤ 1`, points `|y| ≤ b` and times `τ ∈ [ε, 1/ε]`, the densities of
the value and of the three gradient components form one family with a common decay bound and
common Lipschitz bounds on annuli. The lattice sum bound gives a mesh `h₀` below which every
lattice sum of the family is within `δ'` of its integral. For `√μ < h₀` the two shell data
therefore differ pointwise by at most `δ'` on the ball, and the `L²` and `L⁶` norms on the
ball are at most `δ' max(1, vol)`. The general case follows because both sides are linear in
`A`: divide `A` by its `L^(3/2)` norm.

## Main results

* **all** `Breakdown.Periodic.heatDivFreeComparison_of`: the propositions
  `PartitionSumBound`, `TorusSourceSeries`, `R3ValueFormula`, `SourceDensityBounds` and
  `SourceDensitySlope` together give `HeatDivFreeComparison`.
* **all** `Breakdown.Periodic.SourceComparison.Internal.comparison_of_normalized`: the same
  with the bound `δ` for sources with `‖A‖_{L^(3/2)} ≤ 1`.
* **general lemma** `Breakdown.Periodic.SourceComparison.Internal.component_norm_le`: two `L^p`
  functions that are, on the ball, the real parts of `L` and `I` with `|L - I| ≤ δ'` there,
  and zero outside, differ by at most `δ` in norm when `δ' max(1, vol) ≤ δ`.
* **general lemma** `Breakdown.Periodic.SourceComparison.Internal.continuous_latticeSum`: the
  lattice sum of `ξ ↦ e^(2πi ξ·y) w(ξ)` is continuous in `y`.
* **all** `Breakdown.Periodic.SourceComparison.Internal.difference_smul`: the difference of
  the two shell data is homogeneous in the source.
* **definition** `Breakdown.Periodic.SourceComparison.Internal.familyDensity`: the density of
  the value or of one gradient component, for a triple of source, point and time.
* **general lemma** `Breakdown.Periodic.SourceComparison.Internal.integral_bound`: if
  `|G(ξ)| ≤ K (1 + |ξ|)^(-4)`, then `|∫ G| ≤ K ∫ (1 + |ξ|)^(-4)`.
* and 6 further lemmas.

## Relations

The five hypotheses are defined in `NavierStokes.Unforced.Torus.HeatComparisonStatements` and
proved by `Breakdown.Periodic.partitionSumBound_of_step`,
`Breakdown.Periodic.torusSourceSeries_of`, `Breakdown.Periodic.r3ValueFormula_of`,
`Breakdown.Periodic.sourceDensityBounds` and `Breakdown.Periodic.sourceDensitySlope`.
`NavierStokes.Unforced.Torus.HeatComparison` composes them. The fractional analogue
`NavierStokes.Unforced.Frac.TorusHeatCompareAssembly` reuses the internal lemmas.

## What stays open

Nothing inside the module: the implication is proved as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace SourceComparison.Internal

/-- If two functions are almost everywhere the real parts of `L` and `I` on the closed ball of
radius `b` and zero outside, they differ by at most `δ` in `L^p`. It assumes `1 ≤ p < ∞`, `L`
continuous and bounded on the ball, `‖L y - I y‖ ≤ δ'` there with `δ' ≥ 0`, and
`δ' max(1, vol) ≤ δ`, where `vol` is the volume of the ball. -/
theorem component_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) {b δ δ' C : ℝ} (hδ' : 0 ≤ δ')
    (hδ : δ' * max 1 (volume (Metric.closedBall (0 : Space) b)).toReal ≤ δ)
    {F : Space → Space} {u : Lp Space p (volume : Measure Space)} {L I : Space → Coef} (hL : Continuous L)
    (hC : ∀ y ∈ Metric.closedBall (0 : Space) b, ‖L y‖ ≤ C)
    (hLI : ∀ y ∈ Metric.closedBall (0 : Space) b, ‖L y - I y‖ ≤ δ')
    (hF : F =ᵐ[volume] (Metric.closedBall (0 : Space) b).indicator (fun y => Freq.realVec (L y)))
    (hu : (u : Space → Space) =ᵐ[volume]
      (Metric.closedBall (0 : Space) b).indicator (fun y => Freq.realVec (I y))) :
    ‖Freq.toLpOrZero p F - u‖ ≤ δ := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hs : MeasurableSet (Metric.closedBall (0 : Space) b) := measurableSet_closedBall
  have hfin : volume (Metric.closedBall (0 : Space) b) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hM : MemLp ((Metric.closedBall (0 : Space) b).indicator (fun y => Freq.realVec (L y))) p volume := by
    rw [memLp_indicator_iff_restrict hs.nullMeasurableSet]
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Space) b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    refine MemLp.of_bound (Freq.realVec.continuous.comp hL).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem hs] with y hy
    exact (Freq.norm_realVec_le _).trans (hC y hy)
  have hMF : MemLp F p volume := hM.ae_eq hF.symm
  have h1 : (Freq.toLpOrZero p F : Space → Space) =ᵐ[volume] F := by
    unfold Freq.toLpOrZero
    rw [dite_eq_left hMF]
    exact hMF.coeFn_toLp
  have hd : ∀ᵐ y ∂volume, ‖((Freq.toLpOrZero p F - u : Lp Space p (volume : Measure Space)) : Space → Space) y‖ ≤
      (Metric.closedBall (0 : Space) b).indicator (fun _ => δ') y := by
    filter_upwards [Lp.coeFn_sub (Freq.toLpOrZero p F) u, h1, hF, hu] with y hsub h1y hFy huy
    rw [hsub, Pi.sub_apply, h1y, hFy, huy]
    by_cases hy : y ∈ Metric.closedBall (0 : Space) b
    · simp only [indicator_of_mem hy]
      rw [← map_sub]
      exact (Freq.norm_realVec_le _).trans (hLI y hy)
    · simp [indicator_of_notMem hy]
  have he := eLpNorm_mono_ae_real (p := p) (Lp.aestronglyMeasurable _) hd
  rw [eLpNorm_indicator_const hs.nullMeasurableSet hp0 hpt, Real.eNorm_of_nonneg hδ'] at he
  set W := (volume (Metric.closedBall (0 : Space) b)).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hpr : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp1
    simpa using this
  have he0 : 0 ≤ 1 / p.toReal := by positivity
  have he1 : 1 / p.toReal ≤ 1 := by rw [div_le_one (by linarith)]; exact hpr
  have hV : volume (Metric.closedBall (0 : Space) b) = ENNReal.ofReal W := (ENNReal.ofReal_toReal hfin).symm
  rw [hV, ENNReal.ofReal_rpow_of_nonneg hW0 he0, ← ENNReal.ofReal_mul hδ'] at he
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal ((mul_nonneg hδ' (le_trans zero_le_one (le_max_left _ _))).trans hδ)
    (he.trans (ENNReal.ofReal_le_ofReal ?_))
  exact (mul_le_mul_of_nonneg_left (rpow_le_max_one_self hW0 he0 he1) hδ').trans hδ

theorem continuous_expChar (ξ : Space) : Continuous fun y => expChar y ξ := by
  unfold expChar
  fun_prop

/-- The lattice sum of `ξ ↦ e^(2πi ξ·y) w(ξ)` is continuous in `y`. -/
theorem continuous_latticeSum (h : ℝ) (w : Space → Coef) :
    Continuous fun y => latticeSum h (fun ξ => expChar y ξ • w ξ) := by
  unfold latticeSum
  suffices hT : Continuous fun y => ∑' k : Lattice, expChar y (h • freq k) • w (h • freq k) from
    hT.const_smul (h ^ 3)
  by_cases hs : Summable (fun k : Lattice => ‖w (h • freq k)‖)
  · exact continuous_tsum (fun k => (continuous_expChar _).smul continuous_const) hs
      (fun k y => by rw [norm_smul, norm_expChar, one_mul])
  · have hz : (fun y => ∑' k : Lattice, expChar y (h • freq k) • w (h • freq k)) = fun _ => 0 := by
      funext y
      apply tsum_eq_zero_of_not_summable
      intro hs'
      apply hs
      exact (summable_norm_iff.2 hs').congr (fun k => by rw [norm_smul, norm_expChar, one_mul])
    rw [hz]
    exact continuous_const

theorem gradDensity_eq (j : Fin 3) (τ : ℝ) (A : Space → Space) (y : Space) :
    gradDensity j τ A y = fun ξ => expChar y ξ •
      ((2 * π * Complex.I * ((ξ j : ℝ) : ℂ)) • (Freq.heatFactor τ ξ • divFreeVec ξ (freqTrVec A ξ))) := by
  funext ξ
  simp only [gradDensity, valueDensity, smul_smul, mul_comm]

theorem continuous_value (h τ : ℝ) (A : Space → Space) :
    Continuous fun y => latticeSum h (valueDensity τ A y) :=
  continuous_latticeSum h _

theorem continuous_grad (h τ : ℝ) (A : Space → Space) (j : Fin 3) :
    Continuous fun y => latticeSum h (gradDensity j τ A y) := by
  have e : (fun y => latticeSum h (gradDensity j τ A y)) = fun y => latticeSum h (fun ξ => expChar y ξ •
      ((2 * π * Complex.I * ((ξ j : ℝ) : ℂ)) • (Freq.heatFactor τ ξ • divFreeVec ξ (freqTrVec A ξ)))) :=
    funext fun y => by rw [gradDensity_eq]
  rw [e]
  exact continuous_latticeSum h _

/-- The density of the value or of one gradient component, for a triple `q = (A, y, τ)` of source,
point and time. It is `valueDensity τ A y` at `none` and `gradDensity j τ A y` at `some j`. -/
def familyDensity (q : Freq.L2R × Space × ℝ) : Option (Fin 3) → Space → Coef
  | none => valueDensity q.2.2 (⇑q.1) q.2.1
  | some j => gradDensity j q.2.2 (⇑q.1) q.2.1

theorem restrictTorus_apply (μ b : ℝ) (z : V) : restrictTorus μ b z = restrictTorusFun μ b z := rfl

/-- If `|G(ξ)| ≤ K (1 + |ξ|)^(-4)`, then `|∫ G| ≤ K ∫ (1 + |ξ|)^(-4)`. -/
theorem integral_bound {G : Space → Coef} {K : ℝ} (hG : ∀ ξ, ‖G ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-4 : ℝ)) :
    ‖∫ ξ, G ξ‖ ≤ K * ∫ ξ : Space, (1 + ‖ξ‖) ^ (-4 : ℝ) := by
  have hi : Integrable (fun ξ : Space => (1 + ‖ξ‖) ^ (-4 : ℝ)) volume := by
    apply integrable_one_add_norm
    rw [finrank_euclideanSpace_fin]
    norm_num
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul K) (Filter.Eventually.of_forall hG)

/-- The difference of the shell data on the torus and on `ℝ³` is homogeneous in the source `A`. For
every real `c`, `restrictTorus μ b (μ^(-1/4) • sourceOp μ τ (c • A)) - restrictR3 b
(Freq.heatDivFree τ (c • A))` is `c` times the same difference for `A`. -/
theorem difference_smul (μ b τ c : ℝ) (A : Freq.L2R) :
    restrictTorus μ b ((μ ^ (-(1 / 4 : ℝ))) • sourceOp μ τ (c • A)) - restrictR3 b (Freq.heatDivFree τ (c • A)) =
      c • (restrictTorus μ b ((μ ^ (-(1 / 4 : ℝ))) • sourceOp μ τ A) - restrictR3 b (Freq.heatDivFree τ A)) := by
  have e1 : sourceOp μ τ (c • A) = c • sourceOp μ τ A := map_smul _ _ _
  have e2 : Freq.heatDivFree τ (c • A) = c • Freq.heatDivFree τ A := map_smul _ _ _
  have e3 : (μ ^ (-(1 / 4 : ℝ))) • (c • sourceOp μ τ A) = c • ((μ ^ (-(1 / 4 : ℝ))) • sourceOp μ τ A) := by
    rw [smul_smul, smul_smul, mul_comm]
  have e4 : restrictTorus μ b (c • ((μ ^ (-(1 / 4 : ℝ))) • sourceOp μ τ A)) =
      c • restrictTorus μ b ((μ ^ (-(1 / 4 : ℝ))) • sourceOp μ τ A) := map_smul _ _ _
  have e5 : restrictR3 b (c • Freq.heatDivFree τ A) = c • restrictR3 b (Freq.heatDivFree τ A) := map_smul _ _ _
  rw [e1, e2, e3]
  exact (congrArg₂ (· - ·) e4 e5).trans (smul_sub _ _ _).symm

set_option maxHeartbeats 1000000 in
/-- If five propositions on lattice sums and densities hold, the two shell data of a source with
`‖A‖_{L^(3/2)} ≤ 1` differ by at most `δ` for small `μ`. The hypotheses are `PartitionSumBound`,
`TorusSourceSeries`, `R3ValueFormula`, `SourceDensityBounds` and `SourceDensitySlope`. For
`b, b', ε, δ > 0` there is `μ₀ > 0` such that for `0 < μ < μ₀`, `τ ∈ [ε, 1/ε]` and every `A` in `L²`
that vanishes almost everywhere outside the ball of radius `b'` with `‖A‖_{L^(3/2)} ≤ 1`,
`‖restrictTorus μ b (μ^(-1/4) • sourceOp μ τ A) - restrictR3 b (Freq.heatDivFree τ A)‖ ≤ δ`. -/
theorem comparison_of_normalized (h1 : PartitionSumBound) (h2 : TorusSourceSeries) (h3 : R3ValueFormula)
    (h4 : SourceDensityBounds) (h5 : SourceDensitySlope) {b b' ε δ : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (hε : 0 < ε) (hδ : 0 < δ) : ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ < μ₀ →
    ∀ τ ∈ Icc ε ε⁻¹, ∀ A : Freq.L2R, (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) →
      (eLpNorm (A : Space → Space) (3 / 2) volume).toReal ≤ 1 →
      ‖restrictTorus μ b ((μ ^ (-(1 / 4 : ℝ))) • sourceOp μ τ A) - restrictR3 b (Freq.heatDivFree τ A)‖ ≤ δ := by
  obtain ⟨K, hK⟩ := h4 b b' ε hε
  set W := (volume (Metric.closedBall (0 : Space) b)).toReal with hW
  have hM1 : 0 < max 1 W := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set δ' := δ / max 1 W with hδ'
  have hδ'0 : 0 < δ' := div_pos hδ hM1
  have hδ'M : δ' * max 1 W ≤ δ := by rw [hδ', div_mul_cancel₀ δ hM1.ne']
  obtain ⟨h₀, hh₀, hR⟩ := h1 {q : (Freq.L2R × Space × ℝ) × Option (Fin 3) //
      (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → (q.1.1 : Space → Space) y = 0) ∧
      (eLpNorm (q.1.1 : Space → Space) (3 / 2) volume).toReal ≤ 1 ∧ ‖q.1.2.1‖ ≤ b ∧ q.1.2.2 ∈ Icc ε ε⁻¹}
    (fun i => familyDensity i.1.1 i.1.2) K
    (by
      rintro ⟨⟨⟨A, y, τ⟩, o⟩, hA, hA1, hy, hτ⟩ ξ
      cases o with
      | none => exact (hK A hA hA1 y hy τ hτ ξ).1
      | some j => exact (hK A hA hA1 y hy τ hτ ξ).2 j)
    (by
      intro r R hr
      obtain ⟨L, hL⟩ := h5 b b' ε r R hε hr
      refine ⟨L, ?_⟩
      rintro ⟨⟨⟨A, y, τ⟩, o⟩, hA, hA1, hy, hτ⟩ ξ ξ' hξ1 hξ2 hξ3 hξ4
      cases o with
      | none => exact (hL A hA hA1 y hy τ hτ ξ ξ' hξ1 hξ2 hξ3 hξ4).1
      | some j => exact (hL A hA hA1 y hy τ hτ ξ ξ' hξ1 hξ2 hξ3 hξ4).2 j)
    δ' hδ'0
  refine ⟨min (min 1 (h₀ ^ 2)) (min ((1 / (8 * b)) ^ 2) ((1 / (4 * b')) ^ 2)), by positivity, ?_⟩
  intro μ hμ hμ₀ τ hτ A hA hA1
  have hμ1 : μ < 1 := lt_of_lt_of_le hμ₀ ((min_le_left _ _).trans (min_le_left _ _))
  have hμh : μ < h₀ ^ 2 := lt_of_lt_of_le hμ₀ ((min_le_left _ _).trans (min_le_right _ _))
  have hμb : μ < (1 / (8 * b)) ^ 2 := lt_of_lt_of_le hμ₀ ((min_le_right _ _).trans (min_le_left _ _))
  have hμb' : μ < (1 / (4 * b')) ^ 2 := lt_of_lt_of_le hμ₀ ((min_le_right _ _).trans (min_le_right _ _))
  have hsh : Real.sqrt μ < h₀ := (Real.sqrt_lt' hh₀).2 hμh
  have hsb : Real.sqrt μ * (8 * b) < 1 := by
    have := (Real.sqrt_lt' (by positivity : (0 : ℝ) < 1 / (8 * b))).2 hμb
    rwa [lt_div_iff₀ (by positivity)] at this
  have hsb' : Real.sqrt μ * (4 * b') < 1 := by
    have := (Real.sqrt_lt' (by positivity : (0 : ℝ) < 1 / (4 * b'))).2 hμb'
    rwa [lt_div_iff₀ (by positivity)] at this
  have hsqpos : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hshell : IsShellScale μ b := by
    refine ⟨hμ, hμ1.le, hb, ?_⟩
    have e : Real.sqrt μ * b = (Real.sqrt μ * (8 * b)) / 8 := by ring
    rw [e]
    linarith
  have hsc' : Real.sqrt μ * b' ≤ 1 / 4 := by
    have e : Real.sqrt μ * b' = (Real.sqrt μ * (4 * b')) / 4 := by ring
    rw [e]
    linarith
  have hτ0 : 0 < τ := lt_of_lt_of_le hε hτ.1
  obtain ⟨hv, hg⟩ := h2 b b' μ τ hshell hsc' hτ0 A hA
  obtain ⟨hv3, hg3⟩ := h3 b' τ hτ0 A hA
  have hRg : ∀ (j : Fin 3) (y : Space), ‖y‖ ≤ b →
      ‖latticeSum (Real.sqrt μ) (gradDensity j τ (⇑A) y) - ∫ ξ, gradDensity j τ (⇑A) y ξ‖ ≤ δ' :=
    fun j y hy => hR (Real.sqrt μ) hsqpos hsh ⟨((A, y, τ), some j), hA, hA1, hy, hτ⟩
  have hRv : ∀ y : Space, ‖y‖ ≤ b →
      ‖latticeSum (Real.sqrt μ) (valueDensity τ (⇑A) y) - ∫ ξ, valueDensity τ (⇑A) y ξ‖ ≤ δ' :=
    fun y hy => hR (Real.sqrt μ) hsqpos hsh ⟨((A, y, τ), none), hA, hA1, hy, hτ⟩
  have hs : MeasurableSet (Metric.closedBall (0 : Space) b) := measurableSet_closedBall
  set C0 := ∫ ξ : Space, (1 + ‖ξ‖) ^ (-4 : ℝ) with hC0
  set z := (μ ^ (-(1 / 4 : ℝ))) • sourceOp μ τ A with hz
  have hgrad : ∀ j : Fin 3, ‖Freq.toLpOrZero 2 ((Metric.closedBall (0 : Space) b).indicator
        (fun y => (μ ^ (3 / 4 : ℝ)) •
          Freq.realVec (torusSeries 2 (gradCoef j z) (center + Real.sqrt μ • y)))) -
      cutLp 2 b (Freq.partialX j (Freq.heatDivFree τ A))‖ ≤ δ := by
    intro j
    refine component_norm_le (p := 2) (C := δ' + K * C0)
      (L := fun y => latticeSum (Real.sqrt μ) (gradDensity j τ (⇑A) y))
      (I := fun y => ∫ ξ, gradDensity j τ (⇑A) y ξ) (by norm_num) hδ'0.le hδ'M
      (continuous_grad _ _ _ j) ?_ (fun y hy => hRg j y (mem_closedBall_zero_iff.1 hy)) ?_ ?_
    · intro y hy
      have hy' := mem_closedBall_zero_iff.1 hy
      have e1 := hRg j y hy'
      have e2 := integral_bound (fun ξ => (hK A hA hA1 y hy' τ hτ ξ).2 j)
      have e3 := norm_sub_norm_le (latticeSum (Real.sqrt μ) (gradDensity j τ (⇑A) y))
        (∫ ξ, gradDensity j τ (⇑A) y ξ)
      linarith
    · refine (ae_eq_restrict_iff_indicator_ae_eq hs).1 ?_
      filter_upwards [hg j] with y hy
      rw [← map_smul]
      exact congrArg _ hy
    · exact (cutLp_apply 2 b _).trans ((ae_eq_restrict_iff_indicator_ae_eq hs).1 (ae_restrict_of_ae (hg3 j)))
  have hval : ‖Freq.toLpOrZero 6 ((Metric.closedBall (0 : Space) b).indicator
        (fun y => (μ ^ (1 / 4 : ℝ)) •
          Freq.realVec (torusSeries 6 (coeff z) (center + Real.sqrt μ • y)))) -
      cutLp 6 b (Freq.velocity (Freq.heatDivFree τ A))‖ ≤ δ := by
    refine component_norm_le (p := 6) (C := δ' + K * C0)
      (L := fun y => latticeSum (Real.sqrt μ) (valueDensity τ (⇑A) y))
      (I := fun y => ∫ ξ, valueDensity τ (⇑A) y ξ) (by norm_num) hδ'0.le hδ'M
      (continuous_value _ _ _) ?_ (fun y hy => hRv y (mem_closedBall_zero_iff.1 hy)) ?_ ?_
    · intro y hy
      have hy' := mem_closedBall_zero_iff.1 hy
      have e1 := hRv y hy'
      have e2 := integral_bound (fun ξ => (hK A hA hA1 y hy' τ hτ ξ).1)
      have e3 := norm_sub_norm_le (latticeSum (Real.sqrt μ) (valueDensity τ (⇑A) y))
        (∫ ξ, valueDensity τ (⇑A) y ξ)
      linarith
    · refine (ae_eq_restrict_iff_indicator_ae_eq hs).1 ?_
      filter_upwards [hv] with y hy
      rw [← map_smul]
      exact congrArg _ hy
    · exact (cutLp_apply 6 b _).trans ((ae_eq_restrict_iff_indicator_ae_eq hs).1 (ae_restrict_of_ae hv3))
  rw [norm_prod_le_iff]
  simp only [restrictTorus_apply, restrictTorusFun, ite_eq_left hshell, restrictR3_apply, Prod.fst_sub,
    Prod.snd_sub]
  refine ⟨(pi_norm_le_iff_of_nonneg hδ.le).2 fun j => ?_, hval⟩
  rw [Pi.sub_apply]
  exact hgrad j

end SourceComparison.Internal

/-- Five statements on lattice sums, integrals and densities together give `HeatDivFreeComparison`.
The hypotheses are `PartitionSumBound`, `TorusSourceSeries`, `R3ValueFormula`, `SourceDensityBounds`
and `SourceDensitySlope`. The proof applies
`Breakdown.Periodic.SourceComparison.Internal.comparison_of_normalized`, the bound `δ` for sources
with `‖A‖_{L^(3/2)} ≤ 1`, to `A` divided by its `L^(3/2)` norm, since both shell data are linear in
`A`, and when that norm is zero it divides by an arbitrarily small `t > 0` instead. -/
theorem heatDivFreeComparison_of (h1 : PartitionSumBound) (h2 : TorusSourceSeries) (h3 : R3ValueFormula)
    (h4 : SourceDensityBounds) (h5 : SourceDensitySlope) : HeatDivFreeComparison := by
  intro b b' ε δ hb hb' hε hδ
  obtain ⟨μ₀, hμ₀, hunit⟩ := SourceComparison.Internal.comparison_of_normalized h1 h2 h3 h4 h5 hb hb' hε hδ
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ₀ τ hτ A hA => ?_⟩
  set s := (eLpNorm (A : Space → Space) (3 / 2) volume).toReal with hs
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hc : ∀ t : ℝ, 0 < t → s ≤ t →
      ‖restrictTorus μ b ((μ ^ (-(1 / 4 : ℝ))) • sourceOp μ τ A) - restrictR3 b (Freq.heatDivFree τ A)‖ ≤
        δ * t := by
    intro t ht hst
    have hA' : ∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' →
        ((t⁻¹ • A : Freq.L2R) : Space → Space) y = 0 := by
      filter_upwards [hA, Lp.coeFn_smul t⁻¹ A] with y hy hsm hyn
      rw [hsm, Pi.smul_apply, hy hyn, smul_zero]
    have hn' : (eLpNorm ((t⁻¹ • A : Freq.L2R) : Space → Space) (3 / 2) volume).toReal ≤ 1 := by
      rw [eLpNorm_congr_ae (Lp.coeFn_smul t⁻¹ A), eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
        ← hs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht)]
      calc t⁻¹ * s ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left hst (inv_pos.2 ht).le
        _ = 1 := inv_mul_cancel₀ ht.ne'
    have key := hunit μ hμ hμμ₀ τ hτ _ hA' hn'
    have e := SourceComparison.Internal.difference_smul μ b τ t (t⁻¹ • A)
    have hAeq : t • (t⁻¹ • A) = A := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [hAeq] at e
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_comm δ]
    exact mul_le_mul_of_nonneg_left key ht.le
  rcases hs0.lt_or_eq with hpos | hzero
  · exact hc s hpos le_rfl
  · rw [← hzero, mul_zero]
    refine le_of_forall_pos_le_add fun η hη => ?_
    have := hc (η / δ) (div_pos hη hδ) (by rw [← hzero]; exact (div_pos hη hδ).le)
    rw [mul_div_cancel₀ η hδ.ne'] at this
    linarith

end Breakdown.Periodic
