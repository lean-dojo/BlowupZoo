/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.AdjointAssemblyMeasure
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
import PDE.Analysis.Scalar.Powers

/-!
# Bounds and continuity of the terms of the adjoint transport

The assembly of the clause `adjoint_defect` pairs a perturbation with fields built from an adjoint
field `ζ` and pieces of the profile, and each pairing needs measurability and a decay bound.
`Breakdown.AdjointDefect.Internal.norm_advectionShift_le` bounds the shift `(∇δ)ᵀζ - (δ·∇)ζ` of `ζ`
by a flow piece `δ` by `4 D C/(1 + ‖y‖)^γ`. `Breakdown.AdjointDefect.Internal.gradientNorm_le`
bounds the `L²` norm of the gradient of a perturbation over a period by `√E/√w₀`, with `E` the
weighted energy. `Breakdown.AdjointDefect.adjointDefectBridge_of_parts` uses these bounds.

## Motivation

The assembly of the clause `adjoint_defect` pairs a perturbation with several fields that are
built from an adjoint field `ζ` and from pieces of the profile. Each pairing needs
measurability and a decay bound of the field. This module supplies them. It serves the cell
chain, in the step from a cell system to an extended certificate (question `unforced`).

## The idea

For a flow piece `δ` with constant `D` and an adjoint field `ζ` with constants `C` and `γ`, the
shift `(∇δ)ᵀζ - (δ·∇)ζ` (`advectionShift`) is continuous and at most `4 D C/(1 + |y|)^γ`. So
the fitted residual, the shift minus `c ∂σζ`, is a residual field with zero flux and constant
`(4 D + |c|) C`. For a perturbation with gradient `G`, the `L²` norm of `G` over a period is at
most `√E/√w₀`, where `E` is the weighted energy `∫₀¹ ∫ |Δv|² + w₀ |∇v|²`; this turns bounds by
the gradient norm into bounds by the energy. The antisymmetric gradient `∇g - (∇g)ᵀ` of a
generator `g` of pin data is continuous and at most `B/(1 + |y|)²`, because `g` has support in
a ball; the gradients of the generators take the place of the pins, the matrix fields of the
certificate.

## Main results

* **general lemma** `Breakdown.AdjointDefect.Internal.continuous_advectionShift`,
  `Breakdown.AdjointDefect.Internal.norm_advectionShift_le`: continuity of the shift for jointly
  `C¹` fields, and the bound `4 D C/(1 + ‖y‖)^γ` for a flow piece and an adjoint field.
* **general lemma** `Breakdown.AdjointDefect.Internal.fittedField`: for a flow piece `f`, an adjoint
  field `ζ` and a real `c`, the field `shift of ζ by f - c ∂σζ` with the zero flux is a
  residual field with constants `(4 D + |c|) C` and `γ`.
* **all** `Breakdown.AdjointDefect.Internal.gradientNorm_le`: for every perturbation and every
  `w₀ > 0`, `gradientNorm G ≤ √(weightedEnergy w₀ G H)/√w₀`.
* **general lemma** `Breakdown.AdjointDefect.Internal.generatorFlux_bound`: for pin data, there is
  `B` with `‖∇g_l - (∇g_l)ᵀ‖ ≤ B/(1 + ‖y‖)²`, and this matrix field is continuous in `(σ, y)`.

and 5 further lemmas.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.AdjointAssemblyMeasure` and uses the
classes of `NavierStokes.Unforced.CellReduction.AdjointEntryDefs`.
`Breakdown.AdjointDefect.adjointDefectBridge_of_parts` uses the five results listed above.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory

noncomputable section

namespace Breakdown

namespace AdjointDefect

namespace Internal

theorem continuous_transposeApply :
    Continuous (fun p : (Space →L[ℝ] Space) × Space => transposeApply p.1 p.2) := by
  unfold transposeApply
  fun_prop

theorem continuous_advectionShift {δ ζ : ℝ → Space → Space}
    (hδ : ContDiff ℝ 1 (fun z : ℝ × Space => δ z.1 z.2)) (hζ : ContDiff ℝ 1 (fun z : ℝ × Space => ζ z.1 z.2)) :
    Continuous (fun z : ℝ × Space => advectionShift δ ζ z.1 z.2) := by
  unfold advectionShift
  exact (continuous_transposeApply.comp ((joint_fderiv_continuous hδ).prodMk hζ.continuous)).sub
    ((joint_fderiv_continuous hζ).clm_apply hδ.continuous)

theorem norm_advectionShift_le {δ ζ : ℝ → Space → Space} {D C γ : ℝ} (hδ : IsFlowPiece δ D)
    (hζ : IsAdjointField ζ C γ) (σ : ℝ) (y : Space) :
    ‖advectionShift δ ζ σ y‖ ≤ 4 * D * C / (1 + ‖y‖) ^ γ := by
  have hD := flow_D_nonneg hδ
  have hC := field_C_nonneg hζ
  obtain ⟨d1, d2⟩ := hδ.decay σ y
  obtain ⟨z1, -, z3⟩ := hζ.decay σ y
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hw : 0 < (1 + ‖y‖) ^ γ := by positivity
  set a := C / (1 + ‖y‖) ^ γ with ha
  have ha0 : 0 ≤ a := div_nonneg hC hw.le
  have e1 : D / (1 + ‖y‖) ≤ D := div_le_self hD (by linarith)
  have t1 : ‖transposeApply (fderiv ℝ (δ σ) y) (ζ σ y)‖ ≤ 3 * D * a := by
    refine (norm_transposeApply_le _ _).trans ?_
    have := mul_le_mul (d2.trans e1) z1 (norm_nonneg _) hD
    nlinarith
  have t2 : ‖fderiv ℝ (ζ σ) y (δ σ y)‖ ≤ D * a := by
    refine ((fderiv ℝ (ζ σ) y).le_opNorm _).trans ?_
    have := mul_le_mul (z3.trans (div_one_add_rpow_add_one_le hy hC)) d1 (norm_nonneg _) ha0
    linarith
  have e : 4 * D * C / (1 + ‖y‖) ^ γ = 4 * D * a := by rw [ha, mul_div_assoc]
  rw [e]
  unfold advectionShift
  refine (norm_sub_le _ _).trans ?_
  linarith

theorem norm_fittedResidual_le {f ζ : ℝ → Space → Space} {D C γ : ℝ} (c : ℝ) (hf : IsFlowPiece f D)
    (hζ : IsAdjointField ζ C γ) (σ : ℝ) (y : Space) :
    ‖advectionShift f ζ σ y - c • timeDerivative ζ σ y‖ ≤ (4 * D + |c|) * C / (1 + ‖y‖) ^ γ := by
  have hadv := norm_advectionShift_le hf hζ σ y
  obtain ⟨-, z2, -⟩ := hζ.decay σ y
  have t : ‖c • timeDerivative ζ σ y‖ ≤ |c| * (C / (1 + ‖y‖) ^ γ) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left z2 (abs_nonneg _)
  have e : (4 * D + |c|) * C / (1 + ‖y‖) ^ γ = 4 * D * C / (1 + ‖y‖) ^ γ + |c| * (C / (1 + ‖y‖) ^ γ) := by
    ring
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add hadv t)

theorem matrixDivergence_zero : matrixDivergence (fun _ : Space => (0 : Space →L[ℝ] Space)) = fun _ => 0 := by
  funext y
  simp [matrixDivergence]

/-- For a flow piece `f`, an adjoint field `ζ` and a real `c`, the field
`advectionShift f ζ - c ∂σζ` with the zero flux is a residual field. Its constants are
`(4 D + |c|) C` and `γ`, where `IsFlowPiece f D` and `IsAdjointField ζ C γ`. -/
theorem fittedField {f ζ : ℝ → Space → Space} {D C γ : ℝ} (c : ℝ) (hf : IsFlowPiece f D)
    (hζ : IsAdjointField ζ C γ) :
    IsResidualField (fun σ y => advectionShift f ζ σ y - c • timeDerivative ζ σ y) (fun _ _ => 0)
      ((4 * D + |c|) * C) γ := by
  have hD := flow_D_nonneg hf
  have hC := field_C_nonneg hζ
  have hK : 0 ≤ (4 * D + |c|) * C := mul_nonneg (by positivity) hC
  refine ⟨hζ.rate_gt, ?_, aestronglyMeasurable_const, fun σ => ?_, fun σ y => ⟨?_, ?_⟩, fun σ => ?_⟩
  · have h1 := continuous_advectionShift hf.smooth hζ.smooth
    have h0 := time_deriv_continuous hζ.smooth
    have h2 : Continuous (fun z : ℝ × Space => c • timeDerivative ζ z.1 z.2) := by fun_prop
    exact (h1.sub h2).aestronglyMeasurable
  · rw [matrixDivergence_zero]
    exact ⟨locallyIntegrable_zero, locallyIntegrable_zero, fun φ _ c => by simp⟩
  · exact norm_fittedResidual_le c hf hζ σ y
  · simp only [norm_zero]
    positivity
  · refine Filter.Eventually.of_forall fun y => ?_
    rw [matrixDivergence_zero, norm_zero]
    positivity

/-- For every perturbation `(v, G, H, g)` and every `w₀ > 0`,
`gradientNorm G ≤ √(weightedEnergy w₀ G H)/√w₀`, with the constant weight `w₀`. -/
theorem gradientNorm_le {Γ : Set Symmetry} {P : ℝ} {v g : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hp : IsPerturbation Γ P v G H g) {w₀ : ℝ} (hw : 0 < w₀) :
    gradientNorm G ≤ Real.sqrt (weightedEnergy (fun _ => w₀) G H) / Real.sqrt w₀ := by
  have hmG : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (matSq (G z.1 z.2))) periodMeasure :=
    (continuous_entrySq.comp_aestronglyMeasurable (aesm_period hp.measurable_gradient)).aemeasurable.ennreal_ofReal
  have hmH : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (‖secondDerivTrace (H z.1 z.2)‖ ^ 2)) periodMeasure := by
    have h1 : Continuous (fun A : Space →L[ℝ] Space →L[ℝ] Space => ‖secondDerivTrace A‖ ^ 2) := by
      unfold secondDerivTrace
      fun_prop
    exact (h1.comp_aestronglyMeasurable (aesm_period hp.measurable_secondDeriv)).aemeasurable.ennreal_ofReal
  have eG : periodLIntegral (fun σ y => matSq (G σ y)) =
      ∫⁻ z, ENNReal.ofReal (matSq (G z.1 z.2)) ∂periodMeasure := periodL_eq hmG
  have eH : periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2) =
      ∫⁻ z, ENNReal.ofReal (‖secondDerivTrace (H z.1 z.2)‖ ^ 2) ∂periodMeasure := periodL_eq hmH
  have hsum : AEMeasurable (fun z : ℝ × Space =>
      ENNReal.ofReal (‖secondDerivTrace (H z.1 z.2)‖ ^ 2 + w₀ * matSq (G z.1 z.2))) periodMeasure := by
    have h1 : Continuous (fun p : (Space →L[ℝ] Space →L[ℝ] Space) × (Space →L[ℝ] Space) =>
        ‖secondDerivTrace p.1‖ ^ 2 + w₀ * matSq p.2) := by
      unfold secondDerivTrace matSq
      fun_prop
    have hHG : AEStronglyMeasurable (fun z : ℝ × Space => (H z.1 z.2, G z.1 z.2)) periodMeasure :=
      AEStronglyMeasurable.prodMk (aesm_period hp.measurable_secondDeriv) (aesm_period hp.measurable_gradient)
    exact (h1.comp_aestronglyMeasurable hHG).aemeasurable.ennreal_ofReal
  have eE : periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w₀ * matSq (G σ y)) =
      ∫⁻ z, ENNReal.ofReal (‖secondDerivTrace (H z.1 z.2)‖ ^ 2 + w₀ * matSq (G z.1 z.2)) ∂periodMeasure :=
    periodL_eq hsum
  have split : ∫⁻ z, ENNReal.ofReal (‖secondDerivTrace (H z.1 z.2)‖ ^ 2 + w₀ * matSq (G z.1 z.2)) ∂periodMeasure =
      (∫⁻ z, ENNReal.ofReal (‖secondDerivTrace (H z.1 z.2)‖ ^ 2) ∂periodMeasure)
        + ENNReal.ofReal w₀ * ∫⁻ z, ENNReal.ofReal (matSq (G z.1 z.2)) ∂periodMeasure := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hmH]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hw.le (matSq_nonneg _)), ENNReal.ofReal_mul hw.le]
  have hLG : ∫⁻ z, ENNReal.ofReal (matSq (G z.1 z.2)) ∂periodMeasure < ⊤ := eG ▸ hp.gradient_finite
  have hLH : ∫⁻ z, ENNReal.ofReal (‖secondDerivTrace (H z.1 z.2)‖ ^ 2) ∂periodMeasure < ⊤ := eH ▸ hp.sumSecondPartials_finite
  have hE : weightedEnergy (fun _ => w₀) G H =
      (∫⁻ z, ENNReal.ofReal (‖secondDerivTrace (H z.1 z.2)‖ ^ 2) ∂periodMeasure).toReal
        + w₀ * (∫⁻ z, ENNReal.ofReal (matSq (G z.1 z.2)) ∂periodMeasure).toReal := by
    unfold weightedEnergy
    rw [eE, split, ENNReal.toReal_add hLH.ne (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLG).ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le]
  have hgn : gradientNorm G = Real.sqrt (∫⁻ z, ENNReal.ofReal (matSq (G z.1 z.2)) ∂periodMeasure).toReal := by
    unfold gradientNorm
    rw [eG]
  rw [hgn, hE, le_div_iff₀ (Real.sqrt_pos.2 hw), ← Real.sqrt_mul ENNReal.toReal_nonneg]
  apply Real.sqrt_le_sqrt
  have := (ENNReal.toReal_nonneg : 0 ≤ (∫⁻ z, ENNReal.ofReal (‖secondDerivTrace (H z.1 z.2)‖ ^ 2) ∂periodMeasure).toReal)
  nlinarith

/-- For pin data `pd` and every `l`, there is `B` with `‖∇g_l - (∇g_l)ᵀ‖ ≤ B/(1 + ‖y‖)²`, where
`g_l = pd.generator l`. This matrix field is continuous in `(σ, y)`. -/
theorem generatorFlux_bound {k : ℕ} {χ : Fin k → ℝ → Space → (Space →L[ℝ] Space)} {pd : PinData k} {C R₀ : ℝ}
    (h : IsPinData χ pd C R₀) (l : Fin k) :
    ∃ B, (∀ σ y, ‖fderiv ℝ (pd.generator l σ) y - ContinuousLinearMap.adjoint (fderiv ℝ (pd.generator l σ) y)‖
        ≤ B / (1 + ‖y‖) ^ (2 : ℝ)) ∧
      Continuous (fun z : ℝ × Space => fderiv ℝ (pd.generator l z.1) z.2
        - ContinuousLinearMap.adjoint (fderiv ℝ (pd.generator l z.1) z.2)) := by
  have hsm := h.generator_smooth l
  have hc := joint_fderiv_continuous hsm
  have hper : IsTimePeriodic (fun σ y => fderiv ℝ (pd.generator l σ) y) := by
    intro σ y
    have e : pd.generator l (σ + 1) = pd.generator l σ := funext fun y => h.generator_periodic l σ y
    simp only [e]
  have hzero : ∀ σ y, R₀ < ‖y‖ → fderiv ℝ (pd.generator l σ) y = 0 := by
    intro σ y hy
    have hev : pd.generator l σ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with x hx
      exact h.generator_support l σ x hx.le
    rw [hev.fderiv_eq]
    simp
  obtain ⟨B₀, hB₀, hB⟩ := bounded_of_periodic hc hper hzero
  have hadjc : Continuous (fun A : Space →L[ℝ] Space => ContinuousLinearMap.adjoint A) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).continuous
  refine ⟨2 * B₀ * (1 + |R₀|) ^ (2 : ℝ), fun σ y => ?_, hc.sub (hadjc.comp hc)⟩
  have hnorm : ‖fderiv ℝ (pd.generator l σ) y - ContinuousLinearMap.adjoint (fderiv ℝ (pd.generator l σ) y)‖
      ≤ 2 * B₀ := by
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    linarith [hB σ y]
  have hp : 0 < (1 + ‖y‖) ^ (2 : ℝ) := by positivity
  rcases lt_or_ge R₀ ‖y‖ with hy | hy
  · rw [hzero σ y hy, ContinuousLinearMap.adjoint.map_zero, sub_zero, norm_zero]
    positivity
  · rw [le_div_iff₀ hp]
    have h1 : (1 + ‖y‖) ^ (2 : ℝ) ≤ (1 + |R₀|) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith [le_abs_self R₀]) (by norm_num)
    have h2 : 0 ≤ ‖fderiv ℝ (pd.generator l σ) y - ContinuousLinearMap.adjoint (fderiv ℝ (pd.generator l σ) y)‖ :=
      norm_nonneg _
    exact mul_le_mul hnorm h1 hp.le (by positivity)

end Internal

end AdjointDefect

end Breakdown
